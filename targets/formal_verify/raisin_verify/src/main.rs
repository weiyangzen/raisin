// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-Python Ring-0 Formal Verification CLI (`raisin-verify`):
//!   - `raisin-verify coverage [--self-test] [--formal-dir DIR] [--json-out PATH]`
//!   - `raisin-verify conformance [--formal-dir DIR] [--json-out PATH]`
//!   - `raisin-verify witness <file.rsn|dir>...`
//!   - `raisin-verify regression [--id K] [--tests-dir DIR] [--json-out PATH]`
//!   - `raisin-verify mutate [--repo-root DIR] [--json-out PATH]`
//!   - `raisin-verify score [--repo-root DIR] [--skip-lean] [--json-out PATH]`
//!   - `raisin-verify fuzz [--seed N] [--iters N] [--native-bin PATH] [--json-out PATH]`

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use raisin_verify::conformance::{conformance_to_json, run_conformance, run_witness};
use raisin_verify::coverage::{
    parse_json, run_coverage_check, run_coverage_self_test, summary_to_json,
};
use raisin_verify::fuzz_oracle::{fuzz_report_to_json, run_fuzz_oracle};
use raisin_verify::mutate::{mutate_to_json, run_formal_score, run_pass_mutation_suite};
use raisin_verify::regression::{regression_to_json, run_regression};

fn default_repo_root() -> PathBuf {
    let cwd = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    if cwd.join("formal/coverage_obligations.json").exists() {
        return cwd;
    }
    let up3 = cwd.join("../../..");
    if up3.join("formal/coverage_obligations.json").exists() {
        return up3;
    }
    cwd
}

fn default_formal_dir() -> PathBuf {
    default_repo_root().join("formal")
}

fn split_flag<'a>(arg: &'a str) -> (&'a str, Option<&'a str>) {
    match arg.split_once('=') {
        Some((k, v)) => (k, Some(v)),
        None => (arg, None),
    }
}

fn take_val<'a>(
    args: &'a [String],
    i: &mut usize,
    inline: Option<&'a str>,
    flag: &str,
) -> Result<&'a str, String> {
    if let Some(v) = inline {
        if v.is_empty() {
            return Err(format!("flag {} requires non-empty value", flag));
        }
        return Ok(v);
    }
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .filter(|v| !v.is_empty())
        .ok_or_else(|| format!("missing value for {}", flag))
}

fn write_optional_json(json_out: &Option<String>, payload: &str) {
    if let Some(ref p) = json_out {
        if let Some(parent) = Path::new(p).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        fs::write(p, payload).unwrap_or_else(|e| {
            eprintln!("FAIL: write {}: {}", p, e);
            std::process::exit(1);
        });
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  raisin-verify coverage [--self-test] [--formal-dir DIR] [--json-out PATH]\n  raisin-verify conformance [--formal-dir DIR] [--json-out PATH]\n  raisin-verify witness <file.rsn|dir>...\n  raisin-verify regression [--id K] [--tests-dir DIR] [--json-out PATH]\n  raisin-verify mutate [--repo-root DIR] [--json-out PATH]\n  raisin-verify score [--repo-root DIR] [--skip-lean] [--json-out PATH]"
        );
        std::process::exit(2);
    }
    match args[1].as_str() {
        "coverage" => cmd_coverage(&args[2..]),
        "conformance" => cmd_conformance(&args[2..]),
        "witness" => cmd_witness(&args[2..]),
        "regression" => cmd_regression(&args[2..]),
        "mutate" => cmd_mutate(&args[2..]),
        "score" => cmd_score(&args[2..]),
        "fuzz" => cmd_fuzz(&args[2..]),
        other => {
            eprintln!("Unknown raisin-verify subcommand: {}", other);
            std::process::exit(2);
        }
    }
}

fn cmd_regression(args: &[String]) {
    let mut id_filter: Option<String> = None;
    let mut tests_dir = default_repo_root().join("tests");
    let mut json_out: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--id" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                id_filter = Some(v.to_string());
            }
            "--tests-dir" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                tests_dir = PathBuf::from(v);
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `regression`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let td_opt = if tests_dir.is_dir() { Some(tests_dir.as_path()) } else { None };
    let rep = run_regression(id_filter.as_deref(), td_opt).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let js = regression_to_json(&rep);
    write_optional_json(&json_out, &js);
    print!("{}", js);
    let ok = rep.results.iter().all(|r| r.killed) && rep.disk_twins.iter().all(|t| t.passed);
    if !ok {
        std::process::exit(1);
    }
}

fn cmd_mutate(args: &[String]) {
    let mut repo_root = default_repo_root();
    let mut json_out: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--repo-root" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                repo_root = PathBuf::from(v);
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `mutate`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let rep = run_pass_mutation_suite(&repo_root).unwrap_or_else(|e| {
        eprintln!("FAIL: {}", e);
        std::process::exit(1);
    });
    let js = mutate_to_json(&rep);
    write_optional_json(&json_out, &js);
    print!("{}", js);
    if rep.survivors > 0 {
        std::process::exit(1);
    }
}

fn cmd_score(args: &[String]) {
    let mut repo_root = default_repo_root();
    let mut skip_lean = false;
    let mut json_out: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--repo-root" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                repo_root = PathBuf::from(v);
            }
            "--skip-lean" => {
                if inline.is_some() {
                    eprintln!("--skip-lean takes no value");
                    std::process::exit(2);
                }
                skip_lean = true;
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `score`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let js = run_formal_score(&repo_root, skip_lean).unwrap_or_else(|e| {
        eprintln!("FAIL: {}", e);
        std::process::exit(1);
    });
    write_optional_json(&json_out, &js);
    print!("{}", js);
    if !js.contains("\"oracle_passed\": true") {
        std::process::exit(1);
    }
}

fn cmd_conformance(args: &[String]) {
    let mut formal_dir = default_formal_dir();
    let mut json_out: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--formal-dir" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                formal_dir = PathBuf::from(v);
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `conformance`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }
    let rep = run_conformance(&formal_dir).unwrap_or_else(|e| {
        eprintln!("FAIL: {}", e);
        std::process::exit(1);
    });
    let js = conformance_to_json(&rep);
    write_optional_json(&json_out, &js);
    print!("{}", js);
    if !rep.mismatches.is_empty() {
        std::process::exit(1);
    }
}

fn cmd_witness(args: &[String]) {
    let mut paths: Vec<PathBuf> = Vec::new();
    for a in args {
        if a.starts_with('-') {
            eprintln!("unknown flag for `witness`: {}", a);
            std::process::exit(2);
        }
        paths.push(PathBuf::from(a));
    }
    if paths.is_empty() {
        eprintln!("missing .rsn file or directory for `witness`");
        std::process::exit(2);
    }
    let rep = run_witness(&paths).unwrap_or_else(|e| {
        eprintln!("FAIL: {}", e);
        std::process::exit(1);
    });
    println!(
        "{{\"status\":\"{}\",\"files_checked\":{},\"fn_witnesses_verified\":{},\"multiblock_fn_witnesses\":{},\"theorems_verified\":{},\"failures\":{}}}",
        if rep.failures.is_empty() { "PASS" } else { "FAIL" },
        rep.files_checked, rep.fn_witnesses_verified, rep.multiblock_fn_witnesses,
        rep.theorems_verified, rep.failures.len()
    );
    for f in &rep.failures {
        eprintln!("FAIL: {}", f);
    }
    if !rep.failures.is_empty() {
        std::process::exit(1);
    }
}

fn cmd_coverage(args: &[String]) {
    let mut self_test = false;
    let mut formal_dir = default_formal_dir();
    let mut json_out: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--self-test" => {
                if inline.is_some() {
                    eprintln!("--self-test takes no value");
                    std::process::exit(2);
                }
                self_test = true;
            }
            "--formal-dir" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                formal_dir = PathBuf::from(v);
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `coverage`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let manifest_path = formal_dir.join("coverage_obligations.json");
    let raw = fs::read_to_string(&manifest_path).unwrap_or_else(|e| {
        eprintln!("FAIL: read {}: {}", manifest_path.display(), e);
        std::process::exit(1);
    });
    let manifest_val = parse_json(&raw).unwrap_or_else(|e| {
        eprintln!("FAIL: parse JSON {}: {}", manifest_path.display(), e);
        std::process::exit(1);
    });

    let summary = run_coverage_check(&formal_dir, &manifest_val, true, false).unwrap_or_else(|e| {
        eprintln!("FAIL: {}", e);
        std::process::exit(1);
    });

    let self_tests = if self_test {
        run_coverage_self_test(&formal_dir, &manifest_val).unwrap_or_else(|e| {
            eprintln!("FAIL: {}", e);
            std::process::exit(1);
        })
    } else {
        Vec::new()
    };

    let js = summary_to_json(&summary, &self_tests);
    write_optional_json(&json_out, &js);
    print!("{}", js);
}

fn cmd_fuzz(args: &[String]) {
    let mut seed: u64 = 0x5253_4E5F_5632_3601;
    let mut iters: usize = 64;
    let mut native_bin: Option<PathBuf> = None;
    let mut json_out: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--seed" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                seed = v.parse().unwrap_or_else(|_| { eprintln!("bad --seed: {}", v); std::process::exit(2); });
            }
            "--iters" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                iters = v.parse().unwrap_or_else(|_| { eprintln!("bad --iters: {}", v); std::process::exit(2); });
            }
            "--native-bin" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                native_bin = Some(PathBuf::from(v));
            }
            "--json-out" => {
                let v = take_val(args, &mut i, inline, flag)
                    .unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                json_out = Some(v.to_string());
            }
            _ => {
                eprintln!("unknown flag for `fuzz`: {}", args[i]);
                std::process::exit(2);
            }
        }
        i += 1;
    }
    let rep = run_fuzz_oracle(seed, iters, native_bin.as_deref());
    let js = fuzz_report_to_json(&rep);
    write_optional_json(&json_out, &js);
    print!("{}", js);
    if !rep.passed() {
        std::process::exit(1);
    }
}
