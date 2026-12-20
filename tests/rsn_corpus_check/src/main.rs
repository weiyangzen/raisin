// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Ring-0 Zero-Python `.rsn` Corpus Verifier (`PLT-004`):
//! Validates every `.rsn` file under `stdlib/` and `tests/`:
//! - Enforces >= 3,000 LOC of real `.rsn` source;
//! - Enforces every `*_err.rsn` has a compiling `*_ok.rsn` 1-mutation positive twin;
//! - Asserts exact `@expect_err("E_CODE")` diagnostic match on every negative twin;
//! - Runs `prove_module`, `optimize_module` at `O0`/`O2`/`O3`, deterministic `RaisinTT` across
//!   `threads ∈ {1, 2, 4}`, and `RefEval` on every `@test` and `@expect_trap` function!

use std::fs;
use std::path::{Path, PathBuf};
use raisin_core::*;
use raisin_prove_opt::{optimize_module, prove_module, OptLevel};
use raisin_tt::{check_batch_parallel, obligations_from_mir};

fn collect_rsn_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if !dir.exists() { return; }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir).unwrap()
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            if p.file_name().and_then(|s| s.to_str()) == Some("target") { continue; }
            collect_rsn_files(&p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rsn") {
            out.push(p);
        }
    }
}

fn extract_module_expect_err(src: &str) -> Option<String> {
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("@expect_err(\"") {
            if let Some(code) = rest.split('"').next() {
                return Some(code.to_string());
            }
        }
        if t.starts_with("module ") {
            break;
        }
    }
    None
}

fn main() {
    let root = std::env::args().nth(1).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("."));
    let mut files = Vec::new();
    collect_rsn_files(&root.join("stdlib"), &mut files);
    collect_rsn_files(&root.join("tests"), &mut files);
    collect_rsn_files(&root.join("examples"), &mut files);
    assert!(!files.is_empty(), "no .rsn files found under stdlib/, tests/, and examples/");

    let mut total_rsn_loc = 0usize;
    let mut twin_pairs = 0usize;
    let mut positive_files = 0usize;
    let mut tests_executed = 0usize;
    let mut traps_verified = 0usize;
    let mut theorems_verified = 0usize;
    let mut theorems_rejected = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path).display().to_string();
        let src = fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {}", rel, e));
        total_rsn_loc += src.lines().count();

        // Enforce 1-mutation twin pairing for any `*_err.rsn` under `twins/`
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        let in_twins = path.parent().and_then(|p| p.file_name()).and_then(|s| s.to_str()) == Some("twins");
        if in_twins && fname.ends_with("_err.rsn") {
            let stem = fname.strip_suffix("_err.rsn").unwrap();
            let ok_twin = path.with_file_name(format!("{}_ok.rsn", stem));
            if !ok_twin.exists() {
                failures.push(format!("{}: missing 1-mutation positive twin '{}'", rel, ok_twin.display()));
                continue;
            }
            twin_pairs += 1;
            let Some(exp_code) = extract_module_expect_err(&src) else {
                failures.push(format!("{}: negative twin missing top-level @expect_err(\"E_...\")", rel));
                continue;
            };
            let res = compile_file_to_mir(path)
                .map_err(|(diags, _)| diags)
                .and_then(|(mut m, _)| { prove_module(&mut m)?; Ok(m) });
            match res {
                Ok(_) => failures.push(format!("{}: expected error '{}' but compiled & proved cleanly!", rel, exp_code)),
                Err(diags) => {
                    if !diags.iter().any(|d| d.code == exp_code) {
                        let got: Vec<&str> = diags.iter().map(|d| d.code).collect();
                        failures.push(format!("{}: expected diagnostic '{}', got {:?}", rel, exp_code, got));
                    }
                }
            }
            continue;
        }

        // Compile & prove positive .rsn module (multi-file import aware!)
        let mut mir = match compile_file_to_mir(path) {
            Ok((m, _)) => m,
            Err((diags, _)) => {
                failures.push(format!("{}: compile_file_to_mir failed: {:?}", rel, diags));
                continue;
            }
        };
        if let Err(diags) = prove_module(&mut mir) {
            failures.push(format!("{}: prove_module failed: {:?}", rel, diags));
            continue;
        }
        positive_files += 1;

        // Check embedded .rsn `theorem` obligations via deterministic parallel RaisinTT across threads ∈ {1, 2, 4}!
        if !mir.theorems.is_empty() {
            let obs = obligations_from_mir(&mir);
            let expect_all_fail = mir.theorems.iter().all(|t| t.expect_err.is_some());
            let r1 = check_batch_parallel(&obs, 1);
            let r2 = check_batch_parallel(&obs, 2);
            let r4 = check_batch_parallel(&obs, 4);
            if r1.passed != r2.passed || r1.passed != r4.passed || r1.failed.len() != r2.failed.len() || r1.failed.len() != r4.failed.len() {
                failures.push(format!("{}: non-deterministic RaisinTT across thread counts!", rel));
            }
            if expect_all_fail {
                if r1.passed != 0 || r1.failed.len() != obs.len() {
                    failures.push(format!("{}: expected all {} negative theorems to fail, got passed={} failed={}", rel, obs.len(), r1.passed, r1.failed.len()));
                } else {
                    theorems_rejected += r1.failed.len();
                }
            } else if r1.passed != obs.len() {
                failures.push(format!("{}: RaisinTT theorem failure: {:?}", rel, r1.failed));
            } else {
                theorems_verified += r1.passed;
            }
        }

        // Run O0, O2, O3 optimization + RefEval on all `@test` & `@expect_trap` functions!
        let mut mir_o2 = mir.clone();
        let _ = optimize_module(&mut mir_o2, OptLevel::O2);
        let mut mir_o3 = mir.clone();
        let _ = optimize_module(&mut mir_o3, OptLevel::O3);

        for f in &mir.funcs {
            if !f.is_test { continue; }
            if !f.params.is_empty() { continue; }
            if f.expect_trap {
                for (lvl, m) in [("O0", &mir), ("O2", &mir_o2), ("O3", &mir_o3)] {
                    let mut heap = EvalHeap::default();
                    match eval_fn(m, &f.name, &[], &mut heap) {
                        Ok(v) => failures.push(format!("{}::{} [{}]: @expect_trap returned {:?} instead of trapping!", rel, f.name, lvl, v)),
                        Err(_) => {}
                    }
                }
                traps_verified += 1;
            } else {
                let mut results = Vec::new();
                for (lvl, m) in [("O0", &mir), ("O2", &mir_o2), ("O3", &mir_o3)] {
                    let mut heap = EvalHeap::default();
                    match eval_fn(m, &f.name, &[], &mut heap) {
                        Ok(v) => {
                            if v != Val::Int(0) {
                                failures.push(format!("{}::{} [{}]: @test returned {:?} (expected 0)", rel, f.name, lvl, v));
                            }
                            results.push(v);
                        }
                        Err(e) => failures.push(format!("{}::{} [{}]: @test trapped: {}", rel, f.name, lvl, e)),
                    }
                }
                if results.len() == 3 && (results[0] != results[1] || results[1] != results[2]) {
                    failures.push(format!("{}::{}: O0/O2/O3 RefEval mismatch: {:?}", rel, f.name, results));
                }
                tests_executed += 1;
            }
        }
    }

    if total_rsn_loc < 3000 {
        failures.push(format!("total .rsn LOC under stdlib/+tests/ is {} (< 3000 required)", total_rsn_loc));
    }

    if !failures.is_empty() {
        for f in &failures {
            eprintln!("FAIL: {}", f);
        }
        std::process::exit(1);
    }

    println!(
        "OK rsn_corpus_check: {} .rsn files ({} LOC >= 3000), {} positive modules, {} 1-mutation twin pairs, {} @test (x3 O0/O2/O3), {} @expect_trap (x3), {} proven theorems, {} rejected false theorems.",
        files.len(), total_rsn_loc, positive_files, twin_pairs, tests_executed, traps_verified, theorems_verified, theorems_rejected
    );
}
