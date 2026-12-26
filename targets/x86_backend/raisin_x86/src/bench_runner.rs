// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Ring-0 Native Silicon Benchmark Driver (`raisin bench`):
//! Replaces legacy Python `run_bench.py` with zero external crates:
//! - Compiles `.rsn` workloads (`B2`..`B6`) directly to `ET_REL` `.o` + proves inline `.rsn` theorems via `RaisinTT`
//! - Collects compile X-Ray, `objdump --no-show-raw-insn` disasm X-Ray, and optional `perf stat` X-Ray
//! - Links & executes `driver.c` (P1-03 NaN-safe + full-column + odd-tail + ABBA/BAAB) + `rust_peers.rs`
//! - Executes `B1` compile speed suite (`small_300loc`, `med_2000loc` cold/incremental + ELF64 exit parity)
//! - Executes `B7` `RaisinTT` 1,000-theorem parallel check + **FAIL-CLOSED** Lean 4.29 verification
//! - Optionally writes structured Markdown X-Ray summary (`--xray-md`)

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::grand_table::{parse_json, JsonVal};

#[derive(Debug, Clone)]
pub struct BenchOpts {
    pub repo_root: PathBuf,
    pub cpu: String,
    pub out_json: Option<PathBuf>,
    pub xray_md: Option<PathBuf>,
    pub tag: String,
    pub suite: String,
    pub threads: usize,
}

fn split_flag<'a>(arg: &'a str) -> (&'a str, Option<&'a str>) {
    match arg.split_once('=') {
        Some((k, v)) => (k, Some(v)),
        None => (arg, None),
    }
}

fn take_val<'a>(args: &'a [String], i: &mut usize, inline: Option<&'a str>, flag: &str) -> Result<&'a str, String> {
    if let Some(v) = inline {
        if v.is_empty() {
            return Err(format!("flag {} requires a non-empty value", flag));
        }
        return Ok(v);
    }
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .filter(|v| !v.is_empty())
        .ok_or_else(|| format!("missing value for flag {}", flag))
}

fn detect_cpu_flag() -> String {
    let (target, _) = crate::asm_x86::CpuFeatures::detect_host();
    match target {
        crate::asm_x86::CpuTarget::Avx512 => "avx512".into(),
        crate::asm_x86::CpuTarget::Avx2 => "avx2".into(),
        crate::asm_x86::CpuTarget::Scalar => "scalar".into(),
    }
}

pub fn parse_bench_args(args: &[String]) -> Result<BenchOpts, String> {
    let mut repo_root = PathBuf::from(".");
    let mut cpu = String::from("auto");
    let mut out_json = None;
    let mut xray_md = None;
    let mut tag = String::from("r4");
    let mut suite = String::from("all");
    let mut threads = std::thread::available_parallelism()
        .map(|n| n.get().min(16))
        .unwrap_or(8);

    let mut i = 0usize;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--repo-root" => {
                repo_root = PathBuf::from(take_val(args, &mut i, inline, flag)?);
            }
            "--cpu" => {
                let v = take_val(args, &mut i, inline, flag)?;
                if !matches!(v, "auto" | "avx512" | "avx2" | "scalar") {
                    return Err(format!("invalid --cpu `{}` (expected auto|avx512|avx2|scalar)", v));
                }
                cpu = v.to_string();
            }
            "--out-json" => {
                out_json = Some(PathBuf::from(take_val(args, &mut i, inline, flag)?));
            }
            "--xray-md" => {
                xray_md = Some(PathBuf::from(take_val(args, &mut i, inline, flag)?));
            }
            "--tag" => {
                tag = take_val(args, &mut i, inline, flag)?.to_string();
            }
            "--suite" => {
                let v = take_val(args, &mut i, inline, flag)?;
                if !matches!(v, "all" | "b1" | "exec" | "b7") {
                    return Err(format!("invalid --suite `{}` (expected all|b1|exec|b7)", v));
                }
                suite = v.to_string();
            }
            "--threads" => {
                let v = take_val(args, &mut i, inline, flag)?;
                let t: usize = v.parse().map_err(|_| format!("invalid --threads `{}`", v))?;
                if t == 0 {
                    return Err("--threads must be >= 1".into());
                }
                threads = t;
            }
            other => return Err(format!("unknown flag or argument for `bench`: {}", other)),
        }
        i += 1;
    }

    // v0.10 (A8): Keep `"auto"` passed through to `raisin build --cpu auto` so Skylake-X / Cascade Lake
    // preserves exact host `CpuFeatures` (`-sha,-vpclmul`) instead of flattening to coarse `"avx512"`!
    let _ = detect_cpu_flag;
    Ok(BenchOpts {
        repo_root,
        cpu,
        out_json,
        xray_md,
        tag,
        suite,
        threads,
    })
}

fn run_checked(program: &str, args: &[&str]) -> Result<String, String> {
    let out = Command::new(program)
        .args(args)
        .output()
        .map_err(|e| format!("spawn {} {:?}: {}", program, args, e))?;
    if !out.status.success() {
        return Err(format!(
            "command `{} {:?}` exited with {:?}:\nstdout: {}\nstderr: {}",
            program,
            args,
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn median_f64(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.total_cmp(b));
    let n = xs.len();
    if n == 0 {
        return 0.0;
    }
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        0.5 * (xs[n / 2 - 1] + xs[n / 2])
    }
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn round2(v: f64) -> f64 {
    (v * 100.0).round() / 100.0
}

fn time_cmd_ms(program: &str, args: &[&str], repeats: usize) -> Result<f64, String> {
    let mut times = Vec::with_capacity(repeats);
    for _ in 0..repeats {
        let t0 = Instant::now();
        run_checked(program, args)?;
        times.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    Ok(round3(median_f64(times)))
}

fn gen_synthetic_sources(tmpdir: &Path, n_funcs: usize) -> Result<(PathBuf, PathBuf, PathBuf), String> {
    let mut rsn = String::from("module bench_compile;\n");
    let mut rs = String::new();
    let mut c = String::from("#include <stdint.h>\n");

    for i in 0..n_funcs {
        rsn.push_str(&format!(
            "fn f_{i}(x: u64, y: u64) -> u64 effect(pure) {{\n    let a = (x +% {p1}u64) ^ (y *% 3u64);\n    let b = (a << 2u64) +% (x >> 1u64);\n    return (a ^ b) +% {p2}u64;\n}}\n",
            i = i,
            p1 = i + 1,
            p2 = i * 7 + 5
        ));
        rs.push_str(&format!(
            "#[inline(never)] fn f_{i}(x: u64, y: u64) -> u64 {{\n    let a = x.wrapping_add({p1}) ^ y.wrapping_mul(3);\n    let b = (a << 2).wrapping_add(x >> 1);\n    (a ^ b).wrapping_add({p2})\n}}\n",
            i = i,
            p1 = i + 1,
            p2 = i * 7 + 5
        ));
        c.push_str(&format!(
            "__attribute__((noinline)) uint64_t f_{i}(uint64_t x, uint64_t y) {{\n    uint64_t a = (x + {p1}ULL) ^ (y * 3ULL);\n    uint64_t b = (a << 2) + (x >> 1);\n    return (a ^ b) + {p2}ULL;\n}}\n",
            i = i,
            p1 = i + 1,
            p2 = i * 7 + 5
        ));
    }

    rsn.push_str("fn main() -> u64 effect(pure) {\n    let mut s: u64 = 0u64;\n");
    rs.push_str("fn main() {\n    let mut s: u64 = 0;\n");
    c.push_str("int main(void) {\n    uint64_t s = 0;\n");
    for i in 0..n_funcs {
        rsn.push_str(&format!("    s = s +% f_{i}(s, {i}u64);\n"));
        rs.push_str(&format!("    s = s.wrapping_add(f_{i}(s, {i}));\n"));
        c.push_str(&format!("    s += f_{i}(s, {i}ULL);\n"));
    }
    rsn.push_str("    return s & 127u64;\n}\n");
    rs.push_str("    std::process::exit((s & 127) as i32);\n}\n");
    c.push_str("    return (int)(s & 127);\n}\n");

    let p_rsn = tmpdir.join(format!("syn_{}.rsn", n_funcs));
    let p_rs = tmpdir.join(format!("syn_{}.rs", n_funcs));
    let p_c = tmpdir.join(format!("syn_{}.c", n_funcs));
    fs::write(&p_rsn, rsn).map_err(|e| format!("write {}: {}", p_rsn.display(), e))?;
    fs::write(&p_rs, rs).map_err(|e| format!("write {}: {}", p_rs.display(), e))?;
    fs::write(&p_c, c).map_err(|e| format!("write {}: {}", p_c.display(), e))?;
    Ok((p_rsn, p_rs, p_c))
}

fn bench_compile_b1(raisin_bin: &str, cpu_flag: &str, tmpdir: &Path) -> Result<String, String> {
    let mut entries = Vec::new();
    for (label, n_funcs) in [("small_300loc", 40usize), ("med_2000loc", 300usize)] {
        let (p_rsn, p_rs, p_c) = gen_synthetic_sources(tmpdir, n_funcs)?;
        let cache_dir = tmpdir.join(format!("cache_{}", label));
        fs::create_dir_all(&cache_dir).map_err(|e| format!("mkdir cache: {}", e))?;

        let r_inc_out = tmpdir.join(format!("r_inc_{}.elf", label));
        let r_o0_out = tmpdir.join(format!("r_o0_{}.elf", label));
        let r_o3_out = tmpdir.join(format!("r_o3_{}.elf", label));
        let r_x_out = tmpdir.join(format!("r_x_{}.elf", label));
        let rs_o0_out = tmpdir.join(format!("rs_o0_{}.elf", label));
        let rs_o3_out = tmpdir.join(format!("rs_o3_{}.elf", label));
        let c_o0_out = tmpdir.join(format!("c_o0_{}.elf", label));
        let c_o3_out = tmpdir.join(format!("c_o3_{}.elf", label));

        let p_rsn_s = p_rsn.to_string_lossy();
        let p_rs_s = p_rs.to_string_lossy();
        let p_c_s = p_c.to_string_lossy();
        let cache_s = cache_dir.to_string_lossy();

        // Warm authenticated incremental cache once
        run_checked(
            raisin_bin,
            &["build", &p_rsn_s, "-o", &r_inc_out.to_string_lossy(), "--opt", "O3", "--cpu", cpu_flag, "--cache-dir", &cache_s],
        )?;
        let r_inc = time_cmd_ms(
            raisin_bin,
            &["build", &p_rsn_s, "-o", &r_inc_out.to_string_lossy(), "--opt", "O3", "--cpu", cpu_flag, "--cache-dir", &cache_s],
            9,
        )?;
        let r_o0 = time_cmd_ms(
            raisin_bin,
            &["build", &p_rsn_s, "-o", &r_o0_out.to_string_lossy(), "--opt", "O0", "--cpu", cpu_flag],
            9,
        )?;
        let r_o3 = time_cmd_ms(
            raisin_bin,
            &["build", &p_rsn_s, "-o", &r_o3_out.to_string_lossy(), "--opt", "O3", "--cpu", cpu_flag],
            9,
        )?;

        run_checked("gcc", &["-O0", &p_c_s, "-o", &c_o0_out.to_string_lossy()])?;
        let ec_r = Command::new(&r_o3_out)
            .status()
            .map_err(|e| format!("exec {}: {}", r_o3_out.display(), e))?
            .code()
            .unwrap_or(-1);
        let ec_c = Command::new(&c_o0_out)
            .status()
            .map_err(|e| format!("exec {}: {}", c_o0_out.display(), e))?
            .code()
            .unwrap_or(-1);
        if ec_r != ec_c {
            return Err(format!("B1 ELF64 parity mismatch on {}: raisin={} vs gcc={}", label, ec_r, ec_c));
        }

        let xray_raw = run_checked(
            raisin_bin,
            &["build", &p_rsn_s, "-o", &r_x_out.to_string_lossy(), "--opt", "O3", "--cpu", cpu_flag, "--xray"],
        )?;
        let xray_trimmed = xray_raw.trim();

        let rustc_o0 = time_cmd_ms("rustc", &["-C", "opt-level=0", &p_rs_s, "-o", &rs_o0_out.to_string_lossy()], 5)?;
        let rustc_o3 = time_cmd_ms(
            "rustc",
            &["-C", "opt-level=3", "-C", "target-cpu=native", &p_rs_s, "-o", &rs_o3_out.to_string_lossy()],
            5,
        )?;
        let gcc_o0 = time_cmd_ms("gcc", &["-O0", &p_c_s, "-o", &c_o0_out.to_string_lossy()], 5)?;
        let gcc_o3 = time_cmd_ms("gcc", &["-O3", "-march=native", &p_c_s, "-o", &c_o3_out.to_string_lossy()], 5)?;

        let sp_rustc = round2(rustc_o0 / r_o0.max(0.01));
        let sp_rattle_10x = round2((rustc_o0 / 10.0) / r_o0.max(0.01));
        let sp_rattle_inc = round2(100.0 / r_inc.max(0.01));

        entries.push(format!(
            "    \"{}\": {{\n      \"raisin_inc_ms\": {:.3},\n      \"raisin_o0_ms\": {:.3},\n      \"raisin_o3_ms\": {:.3},\n      \"rustc_o0_ms\": {:.3},\n      \"rustc_o3_ms\": {:.3},\n      \"gcc_o0_ms\": {:.3},\n      \"gcc_o3_ms\": {:.3},\n      \"speedup_vs_rustc_o0\": {:.2},\n      \"speedup_vs_rattle_10x_goal\": {:.2},\n      \"speedup_vs_rattle_100ms_inc\": {:.2},\n      \"elf_exit_code\": {},\n      \"xray\": {}\n    }}",
            label, r_inc, r_o0, r_o3, rustc_o0, rustc_o3, gcc_o0, gcc_o3, sp_rustc, sp_rattle_10x, sp_rattle_inc, ec_r, xray_trimmed
        ));
    }
    Ok(format!("{{\n{}\n  }}", entries.join(",\n")))
}

fn find_lean_binary() -> Option<String> {
    if let Ok(home) = env::var("HOME") {
        let p = PathBuf::from(home).join(".elan/bin/lean");
        if p.exists() {
            return Some(p.to_string_lossy().into_owned());
        }
    }
    if Command::new("lean").arg("--version").output().map(|o| o.status.success()).unwrap_or(false) {
        return Some("lean".into());
    }
    None
}

fn bench_proof_b7(raisin_bin: &str, tmpdir: &Path, threads: usize) -> Result<String, String> {
    let lean_file = tmpdir.join("b7_1000_theorems.lean");
    let lean_s = lean_file.to_string_lossy().into_owned();
    let thr_s = threads.to_string();

    let mut tt_times = Vec::with_capacity(9);
    let mut last_stdout = String::new();
    for _ in 0..9 {
        let t0 = Instant::now();
        last_stdout = run_checked(
            raisin_bin,
            &["prove", "--bench", "1000", "--threads", &thr_s, "--export-lean", &lean_s],
        )?;
        tt_times.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    let tt_wall_ms = round3(median_f64(tt_times));
    let detail_trim = last_stdout.trim();
    let detail_json = parse_json(detail_trim)?;
    let elapsed_us = detail_json.get("elapsed_us").and_then(|v| v.as_f64()).unwrap_or(0.0);
    let passed = detail_json.get("passed").and_then(|v| v.as_f64()).unwrap_or(0.0) as usize;
    let failed = detail_json.get("failed").and_then(|v| v.as_f64()).unwrap_or(0.0) as usize;
    if passed != 1000 || failed != 0 {
        return Err(format!("B7 RaisinTT check failed: passed={} failed={}", passed, failed));
    }
    let tt_kernel_ms = round3(elapsed_us / 1000.0);

    // X86-004: Fail-CLOSED Lean 4.29 verification whenever `lean` binary is installed on host!
    let (lean_ms_json, speedup_json) = if let Some(lean_bin) = find_lean_binary() {
        let mut ltimes = Vec::with_capacity(3);
        for _ in 0..3 {
            let t0 = Instant::now();
            run_checked(&lean_bin, &[&lean_s])?;
            ltimes.push(t0.elapsed().as_secs_f64() * 1000.0);
        }
        let lms = round2(median_f64(ltimes));
        let sp = round2(lms / tt_wall_ms.max(0.01));
        (format!("{:.2}", lms), format!("{:.2}", sp))
    } else {
        ("null".to_string(), "null".to_string())
    };

    Ok(format!(
        "{{\n    \"theorems\": 1000,\n    \"threads\": {},\n    \"raisintt_kernel_ms\": {:.3},\n    \"raisintt_wall_ms\": {:.3},\n    \"lean4_wall_ms\": {},\n    \"speedup_vs_lean4\": {},\n    \"detail\": {}\n  }}",
        threads, tt_kernel_ms, tt_wall_ms, lean_ms_json, speedup_json, detail_trim
    ))
}

#[derive(Debug, Default)]
struct DisasmStats {
    insts: usize,
    stack_spills: usize,
    loop_spills: usize,
    spill_pct: f64,
    simd_ops: usize,
    branches: usize,
}

fn collect_disasm_xray(obj_path: &Path) -> DisasmStats {
    let out = match Command::new("objdump")
        .args(["-d", "-M", "intel", "--no-show-raw-insn"])
        .arg(obj_path)
        .output()
    {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).into_owned(),
        _ => return DisasmStats::default(),
    };
    let mut s = DisasmStats::default();
    let mut insns: Vec<(u64, String)> = Vec::new();
    let mut loop_lo = u64::MAX;
    let mut loop_hi = 0u64;
    for line in out.lines() {
        let Some((addr, rhs)) = line.split_once('\t') else {
            continue;
        };
        let addr_t = addr.trim();
        let Some(hex_addr) = addr_t.strip_suffix(':') else {
            continue;
        };
        let pc = u64::from_str_radix(hex_addr, 16).unwrap_or(0);
        let asm = rhs.trim().to_ascii_lowercase();
        if asm.is_empty() || asm.starts_with("nop") || asm.starts_with("data16 nop") {
            continue;
        }
        s.insts += 1;
        if asm.contains("[rbp-") || asm.contains("[rbp -") || asm.contains("[rbp+") || asm.contains("[rbp +") {
            s.stack_spills += 1;
        }
        if asm.contains("zmm")
            || asm.contains("ymm")
            || asm.contains("{k")
            || asm.contains("pclmul")
            || asm.starts_with("vfmadd")
            || asm.starts_with("vfmsub")
            || asm.starts_with("vaddps")
            || asm.starts_with("vmulps")
        {
            s.simd_ops += 1;
        }
        if asm.starts_with('j') || asm.starts_with("cmov") {
            s.branches += 1;
        }
        if asm.starts_with('j') {
            let mut toks = asm.split_whitespace();
            let _mnem = toks.next();
            if let Some(tgt_s) = toks.next() {
                let clean = tgt_s.trim_start_matches("0x");
                if let Ok(tgt) = u64::from_str_radix(clean, 16) {
                    if tgt < pc {
                        loop_lo = loop_lo.min(tgt);
                        loop_hi = loop_hi.max(pc);
                    }
                }
            }
        }
        insns.push((pc, asm));
    }
    if loop_lo < loop_hi {
        s.loop_spills = insns
            .iter()
            .filter(|(pc, asm)| {
                *pc >= loop_lo
                    && *pc <= loop_hi
                    && (asm.contains("[rbp-") || asm.contains("[rbp -"))
            })
            .count();
    }
    s.spill_pct = (1000.0 * s.stack_spills as f64 / s.insts.max(1) as f64).round() / 10.0;
    s
}

fn bench_selfhost_b10(raisin_bin: &str, root: &Path, tmpdir: &Path) -> Result<String, String> {
    let entry = root.join("bootstrap/raisin_self/main.rsn");
    if !entry.exists() || !(cfg!(target_os = "linux") && cfg!(target_arch = "x86_64")) {
        return Ok("{}".into());
    }
    let s1 = tmpdir.join("raisin-stage1");
    let s2 = tmpdir.join("raisin-stage2");
    let s3 = tmpdir.join("raisin-stage3");
    let entry_s = entry.to_string_lossy().into_owned();
    let s1_s = s1.to_string_lossy().into_owned();
    let s2_s = s2.to_string_lossy().into_owned();
    let s3_s = s3.to_string_lossy().into_owned();

    // Stage-0 -> Stage-1
    let t0_s0 = Instant::now();
    run_checked(raisin_bin, &["build", &entry_s, "-o", &s1_s, "--emit", "elf", "--opt", "O3", "--cpu", "avx2"])?;
    let s0_to_s1_ms = round3(t0_s0.elapsed().as_secs_f64() * 1000.0);
    run_checked("chmod", &["+x", &s1_s])?;

    // Stage-1 -> Stage-2 (5 repeats median)
    let mut times = Vec::with_capacity(5);
    for _ in 0..5 {
        let t0 = Instant::now();
        run_checked(&s1_s, &["build", &entry_s, "-o", &s2_s])?;
        times.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    let s1_to_s2_ms = round3(median_f64(times));
    run_checked("chmod", &["+x", &s2_s])?;

    // Stage-2 -> Stage-3
    let t0_s2 = Instant::now();
    run_checked(&s2_s, &["build", &entry_s, "-o", &s3_s])?;
    let s2_to_s3_ms = round3(t0_s2.elapsed().as_secs_f64() * 1000.0);

    let b2 = fs::read(&s2).map_err(|e| format!("read stage2: {}", e))?;
    let b3 = fs::read(&s3).map_err(|e| format!("read stage3: {}", e))?;
    if b2 != b3 {
        return Err("B10 self-host bootstrap fixed-point FAILED: Stage-2 != Stage-3".into());
    }
    let sha_out = run_checked("sha256sum", &[&s2_s, &s3_s])?;
    let mut hashes = sha_out.lines().filter_map(|l| l.split_whitespace().next());
    let h2 = hashes.next().unwrap_or("unknown");
    let h3 = hashes.next().unwrap_or("unknown");
    Ok(format!(
        "{{\"stage0_to_stage1_ms\": {:.3}, \"stage1_to_stage2_ms\": {:.3}, \"stage2_to_stage3_ms\": {:.3}, \"stage2_bytes\": {}, \"stage2_sha256\": \"{}\", \"stage3_sha256\": \"{}\", \"fixedpoint_equal\": {}}}",
        s0_to_s1_ms, s1_to_s2_ms, s2_to_s3_ms, b2.len(), h2, h3, h2 == h3
    ))
}

fn collect_perf_stat(driver_bin: &Path, which: &str) -> String {
    let res = match Command::new("perf")
        .args([
            "stat",
            "-x,",
            "-e",
            "cycles,instructions,branches,branch-misses,L1-dcache-load-misses",
            "taskset",
            "-c",
            "0",
        ])
        .arg(driver_bin)
        .arg(which)
        .output()
    {
        Ok(o) => o,
        Err(_) => return "{}".into(),
    };
    let stderr = String::from_utf8_lossy(&res.stderr);
    let mut kvs: Vec<(String, u64)> = Vec::new();
    for line in stderr.lines() {
        let parts: Vec<&str> = line.split(',').collect();
        if parts.len() >= 3 {
            let val = parts[0].trim();
            let ev = parts[2].trim();
            if let Ok(n) = val.parse::<u64>() {
                kvs.push((ev.to_string(), n));
            }
        }
    }
    if kvs.is_empty() {
        return "{}".into();
    }
    let find = |name: &str| kvs.iter().find(|(k, _)| k.starts_with(name)).map(|(_, v)| *v);
    let mut fields: Vec<String> = kvs
        .iter()
        .map(|(k, v)| format!("\"{}\": {}", k, v))
        .collect();
    if let (Some(cyc), Some(ins)) = (find("cycles"), find("instructions")) {
        if cyc > 0 {
            fields.push(format!("\"ipc\": {:.3}", ins as f64 / cyc as f64));
        }
    }
    if let (Some(br), Some(bm)) = (find("branches"), find("branch-misses")) {
        if br > 0 {
            fields.push(format!("\"branch_miss_pct\": {:.3}", 100.0 * bm as f64 / br as f64));
        }
    }
    format!("{{{}}}", fields.join(", "))
}

fn detect_host_info(cpu_flag: &str, tag: &str) -> (String, String, String) {
    let hostname = Command::new("hostname")
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|_| "unknown".into());
    let mut cpu_model = String::from("unknown");
    if let Ok(o) = Command::new("lscpu").output() {
        for line in String::from_utf8_lossy(&o.stdout).lines() {
            if line.contains("Model name") || line.contains("型号名称") {
                if let Some((_, rhs)) = line.split_once(':').or_else(|| line.split_once('：')) {
                    cpu_model = rhs.trim().to_string();
                    break;
                }
            }
        }
    } else if let Ok(o) = Command::new("sysctl").args(["-n", "machdep.cpu.brand_string"]).output() {
        let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
        if !s.is_empty() {
            cpu_model = s;
        }
    }
    let escape = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let json = format!(
        "{{\n    \"hostname\": \"{}\",\n    \"cpu_model\": \"{}\",\n    \"cpu_flag\": \"{}\",\n    \"tag\": \"{}\"\n  }}",
        escape(&hostname),
        escape(&cpu_model),
        escape(cpu_flag),
        escape(tag)
    );
    (hostname, cpu_model, json)
}

fn write_xray_markdown(
    path: &Path,
    hostname: &str,
    cpu_model: &str,
    cpu_flag: &str,
    tag: &str,
    workload_xrays: &[(String, String)],
    disasm_xrays: &[(String, DisasmStats)],
    exec_json: Option<&JsonVal>,
) -> Result<(), String> {
    let mut md = format!(
        "# Wave-3 Zero-Python Silicon X-Ray (`{}` / `{}`)\n\n- **Host**: `{}` (`{}`)\n- **Target ISA**: `{}`\n- **Driver Verification**: P1-03 NaN-safe (`!isfinite`), full-column untouched-region checks, canary tails, odd remainder sizes (`513`, `65537`, `131075`, `524288`), ABBA/BAAB interleaved ordering, plus `B6-Rand`, `B8` (4 MiB JSON), `B9` (262K HashMap), and `B10` (3-Stage Self-Host).\n\n## Workload Compile & Disassembly X-Ray (`O3`, `ET_REL`)\n\n| Workload | Compile (µs) | Code (B) | Static Proven Mem Ops | Vec Loops | Disasm Insts | Loop Spills | Total Stack Ops (%) | SIMD Ops | Branches |\n| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        tag, cpu_flag, hostname, cpu_model, cpu_flag
    );
    for ((name, cx_raw), (_, dx)) in workload_xrays.iter().zip(disasm_xrays.iter()) {
        let cx = parse_json(cx_raw).ok();
        let get_u = |k: &str| cx.as_ref().and_then(|j| j.get(k)).and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
        md.push_str(&format!(
            "| `{}` | `{}` | `{}` | `{}/{}` | `{}` | `{}` | `{}` | `{} ({:.1}%)` | `{}` | `{}` |\n",
            name,
            get_u("total_us"),
            get_u("code_bytes"),
            get_u("static_proven_ops"),
            get_u("total_mem_ops"),
            get_u("vectorized_loops"),
            dx.insts,
            dx.loop_spills,
            dx.stack_spills,
            dx.spill_pct,
            dx.simd_ops,
            dx.branches
        ));
    }
    if let Some(ex) = exec_json {
        md.push_str("\n## Roofline Bandwidth & Parity Summary\n\n");
        if let Some(b2) = ex.get("b2_physics") {
            md.push_str(&format!(
                "- **B2 SoA Physics**: `{:.2} µs` (`{:.2} GB/s`, AI `{:.4}`, parity max_err `{:.2e}` across `[513, 65536, 65537]`)\n",
                b2.get("raisin_us").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b2.get("raisin_bw_gbs").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b2.get("arith_intensity").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b2.get("parity_max_err").and_then(|v| v.as_f64()).unwrap_or(0.0),
            ));
        }
        if let Some(b3) = ex.get("b3_checksum") {
            md.push_str(&format!(
                "- **B3 CRC32C**: `4 KiB = {:.3} µs`, `4 MiB = {:.2} µs` (`{:.2} GB/s`, bit-exact parity across 12 lengths `0..524288`)\n",
                b3.get("raisin_4k_us").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b3.get("raisin_4m_us").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b3.get("raisin_4m_bw_gbs").and_then(|v| v.as_f64()).unwrap_or(0.0),
            ));
        }
        if let Some(b5) = ex.get("b5_raytrace") {
            md.push_str(&format!(
                "- **B5 Ray-Sphere**: `{:.2} µs` (`{:.2} GB/s`, AI `0.6500`, parity max_err `{:.2e}` across `[513, 65536, 65537]`)\n",
                b5.get("raisin_us").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b5.get("raisin_bw_gbs").and_then(|v| v.as_f64()).unwrap_or(0.0),
                b5.get("parity_max_err").and_then(|v| v.as_f64()).unwrap_or(0.0),
            ));
        }
    }
    if let Some(p) = path.parent() {
        let _ = fs::create_dir_all(p);
    }
    fs::write(path, md).map_err(|e| format!("write {}: {}", path.display(), e))
}

pub fn cmd_bench(args: &[String]) {
    let opts = parse_bench_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let raisin_bin = env::current_exe()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| "raisin".into());
    let root = fs::canonicalize(&opts.repo_root).unwrap_or_else(|_| opts.repo_root.clone());
    let bench_dir = root.join("targets/x86_backend/bench_suite");
    let wl_dir = root.join("benchmarks/workloads");

    let tmpdir = env::temp_dir().join(format!("raisin_bench_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmpdir);
    fs::create_dir_all(&tmpdir).unwrap_or_else(|e| {
        eprintln!("mkdir {}: {}", tmpdir.display(), e);
        std::process::exit(1);
    });

    let res = run_bench_inner(&opts, &raisin_bin, &root, &bench_dir, &wl_dir, &tmpdir);
    let _ = fs::remove_dir_all(&tmpdir);
    match res {
        Ok(report) => {
            if let Some(ref out_p) = opts.out_json {
                if let Some(parent) = out_p.parent() {
                    if !parent.as_os_str().is_empty() {
                        let _ = fs::create_dir_all(parent);
                    }
                }
                fs::write(out_p, &report).unwrap_or_else(|e| {
                    eprintln!("write {}: {}", out_p.display(), e);
                    std::process::exit(1);
                });
            }
            println!("{}", report);
        }
        Err(e) => {
            eprintln!("BENCH FAIL: {}", e);
            std::process::exit(1);
        }
    }
}

fn run_bench_inner(
    opts: &BenchOpts,
    raisin_bin: &str,
    root: &Path,
    bench_dir: &Path,
    wl_dir: &Path,
    tmpdir: &Path,
) -> Result<String, String> {
    let (hostname, cpu_model, host_json) = detect_host_info(&opts.cpu, &opts.tag);

    // Always verify inline `.rsn` theorems inside `benchmarks/workloads/` via `raisin prove`!
    if wl_dir.is_dir() {
        let prove_out = run_checked(raisin_bin, &["prove", &wl_dir.to_string_lossy()])?;
        let pj = parse_json(prove_out.trim())?;
        if pj.get("failed").and_then(|v| v.as_f64()).unwrap_or(1.0) != 0.0 {
            return Err(format!("workload .rsn theorem proof failed: {}", prove_out));
        }
    }

    if opts.suite == "b7" {
        let b7_json = bench_proof_b7(raisin_bin, tmpdir, opts.threads)?;
        return Ok(format!(
            "{{\n  \"host\": {},\n  \"b7_proof\": {}\n}}\n",
            host_json, b7_json
        ));
    }

    let workloads = [
        "b2_physics",
        "b3_checksum",
        "b4_arena_lz",
        "b5_raytrace",
        "b6_exprc",
        "b8_json_scan",
        "b9_hashmap",
    ];
    let mut objs = Vec::new();
    let mut workload_xrays: Vec<(String, String)> = Vec::new();
    let mut disasm_xrays: Vec<(String, DisasmStats)> = Vec::new();

    for name in workloads {
        let src = wl_dir.join(format!("{}.rsn", name));
        let obj = tmpdir.join(format!("{}.o", name));
        let xray = run_checked(
            raisin_bin,
            &[
                "build",
                &src.to_string_lossy(),
                "-o",
                &obj.to_string_lossy(),
                "--emit",
                "obj",
                "--opt",
                "O3",
                "--cpu",
                &opts.cpu,
                "--xray",
            ],
        )?;
        let dx = collect_disasm_xray(&obj);
        workload_xrays.push((name.to_string(), xray.trim().to_string()));
        disasm_xrays.push((name.to_string(), dx));
        objs.push(obj);
    }

    let mut exec_raw = String::from("{}");
    let mut perf_entries = Vec::new();
    if opts.suite == "all" || opts.suite == "exec" {
        if !(cfg!(target_os = "linux") && cfg!(target_arch = "x86_64")) {
            return Err("`raisin bench --suite all|exec` requires Linux x86-64 hardware (use `--suite b7` on macOS)".into());
        }
        let rust_lib = tmpdir.join("librust_peers.a");
        run_checked(
            "rustc",
            &[
                "--crate-type=staticlib",
                "-C",
                "opt-level=3",
                "-C",
                "target-cpu=native",
                &bench_dir.join("rust_peers.rs").to_string_lossy(),
                "-o",
                &rust_lib.to_string_lossy(),
            ],
        )?;

        let driver_bin = tmpdir.join("bench_driver");
        let driver_c = bench_dir.join("driver.c").to_string_lossy().into_owned();
        let rust_lib_s = rust_lib.to_string_lossy().into_owned();
        let driver_bin_s = driver_bin.to_string_lossy().into_owned();
        let obj_strs: Vec<String> = objs.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        let mut gcc_args: Vec<&str> = vec!["-O3", "-march=native", &driver_c];
        for o in &obj_strs {
            gcc_args.push(o.as_str());
        }
        gcc_args.extend(["-o", &driver_bin_s, &rust_lib_s, "-lm", "-ldl", "-lpthread"]);
        run_checked("gcc", &gcc_args)?;

        exec_raw = run_checked("taskset", &["-c", "0", &driver_bin_s, "all"])?.trim().to_string();
        let _ = parse_json(&exec_raw)?;

        for k in ["b2", "b3", "b4", "b5", "b6", "b8", "b9"] {
            perf_entries.push(format!("    \"{}\": {}", k, collect_perf_stat(&driver_bin, k)));
        }
    }

    let b1_json = if opts.suite == "all" || opts.suite == "b1" {
        if !(cfg!(target_os = "linux") && cfg!(target_arch = "x86_64")) {
            return Err("`raisin bench --suite all|b1` requires Linux x86-64 hardware".into());
        }
        bench_compile_b1(raisin_bin, &opts.cpu, tmpdir)?
    } else {
        "{}".into()
    };

    let b10_json = if opts.suite == "all" || opts.suite == "b1" {
        bench_selfhost_b10(raisin_bin, root, tmpdir)?
    } else {
        "{}".into()
    };

    let b7_json = bench_proof_b7(raisin_bin, tmpdir, opts.threads)?;

    if let Some(ref xmd) = opts.xray_md {
        let ex_parsed = parse_json(&exec_raw).ok();
        write_xray_markdown(
            xmd,
            &hostname,
            &cpu_model,
            &opts.cpu,
            &opts.tag,
            &workload_xrays,
            &disasm_xrays,
            ex_parsed.as_ref(),
        )?;
    }

    let wl_xray_json = workload_xrays
        .iter()
        .map(|(k, v)| format!("    \"{}\": {}", k, v))
        .collect::<Vec<_>>()
        .join(",\n");
    let dx_xray_json = disasm_xrays
        .iter()
        .map(|(k, d)| {
            format!(
                "    \"{}\": {{\"insts\": {}, \"stack_spills\": {}, \"loop_spills\": {}, \"spill_pct\": {:.1}, \"simd_ops\": {}, \"branches\": {}}}",
                k, d.insts, d.stack_spills, d.loop_spills, d.spill_pct, d.simd_ops, d.branches
            )
        })
        .collect::<Vec<_>>()
        .join(",\n");
    let perf_json = if perf_entries.is_empty() {
        "{}".into()
    } else {
        format!("{{\n{}\n  }}", perf_entries.join(",\n"))
    };

    Ok(format!(
        "{{\n  \"host\": {},\n  \"b1_compile\": {},\n  \"exec\": {},\n  \"b7_proof\": {},\n  \"b10_selfhost\": {},\n  \"workload_compile_xray\": {{\n{}\n  }},\n  \"disasm_xray\": {{\n{}\n  }},\n  \"perf_xray\": {}\n}}\n",
        host_json, b1_json, exec_raw, b7_json, b10_json, wl_xray_json, dx_xray_json, perf_json
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bench_cli_rejects_unknown_flags() {
        assert!(parse_bench_args(&["--bogus".into()]).is_err());
        assert!(parse_bench_args(&["--cpu=neon".into()]).is_err());
        let ok = parse_bench_args(&["--cpu=avx2".into(), "--suite=b7".into(), "--tag=test".into()]).unwrap();
        assert_eq!(ok.cpu, "avx2");
        assert_eq!(ok.suite, "b7");
        assert_eq!(ok.tag, "test");
    }
}
