// SPDX-License-Identifier: Apache-2.0
//! `raisin` CLI — Ring-0 Verified Systems Compiler + `RaisinTT` Better-Lean Proof Kernel.

pub mod asm_x86;
pub mod crc_fold;
pub mod elf64;
pub mod lower_x86;

use std::env;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use asm_x86::CpuTarget;
use elf64::{emit_elf64_exec, emit_elf64_obj};
use lower_x86::compile_module_x86;
use raisin_core::{lex, lower_module, parse};
use raisin_prove_opt::{optimize_module, prove_module, sha256_hex, IncrementalCache, OptLevel};
use raisin_tt::{check_batch_parallel, export_to_lean4, generate_benchmark_suite};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage:\n  raisin check <file.rsn> [--json]\n  raisin build <file.rsn> -o <out> [--opt O0|O2|O3] [--cpu avx512|avx2|scalar] [--emit elf|obj] [--cache-dir DIR] [--xray]\n  raisin prove [--bench N] [--threads T] [--export-lean PATH]");
        std::process::exit(2);
    }

    match args[1].as_str() {
        "check" => cmd_check(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "prove" => cmd_prove(&args[2..]),
        other => {
            eprintln!("Unknown subcommand: {}", other);
            std::process::exit(2);
        }
    }
}

fn cmd_check(args: &[String]) {
    let Some(file) = args.first() else { eprintln!("missing input file"); std::process::exit(2); };
    let json = args.iter().any(|a| a == "--json");
    let src = fs::read_to_string(file).unwrap_or_else(|e| { eprintln!("read {}: {}", file, e); std::process::exit(1); });
    let t0 = Instant::now();
    let toks = match lex(&src) { Ok(t) => t, Err(es) => exit_diags(&es, json) };
    let ast = match parse(&src, &toks) { Ok(a) => a, Err(es) => exit_diags(&es, json) };
    let mut mir = match lower_module(&ast) { Ok(m) => m, Err(es) => exit_diags(&es, json) };
    let sum = match prove_module(&mut mir) { Ok(s) => s, Err(es) => exit_diags(&es, json) };
    let total_us = t0.elapsed().as_micros();
    if json {
        println!(
            "{{\"status\":\"ok\",\"total_us\":{},\"prove_us\":{},\"total_mem_ops\":{},\"static_proven_ops\":{},\"aligned64_ops\":{}}}",
            total_us, sum.elapsed_us, sum.total_mem_ops, sum.static_proven_ops, sum.aligned64_ops
        );
    } else {
        println!("OK {} ({} us, {}/{} mem ops statically proven, {} 64B-aligned)",
            file, total_us, sum.static_proven_ops, sum.total_mem_ops, sum.aligned64_ops);
    }
}

fn cmd_build(args: &[String]) {
    let mut input: Option<String> = None;
    let mut output: Option<String> = None;
    let mut opt = OptLevel::O3;
    let mut cpu = CpuTarget::Avx512;
    let mut emit_obj = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut xray = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => { i += 1; output = args.get(i).cloned(); }
            "--opt" => {
                i += 1;
                opt = match args.get(i).map(String::as_str) {
                    Some("O0") | Some("0") => OptLevel::O0,
                    Some("O2") | Some("2") => OptLevel::O2,
                    _ => OptLevel::O3,
                };
            }
            "--cpu" => {
                i += 1;
                cpu = match args.get(i).map(String::as_str) {
                    Some("scalar") => CpuTarget::Scalar,
                    Some("avx2") => CpuTarget::Avx2,
                    _ => CpuTarget::Avx512,
                };
            }
            "--emit" => {
                i += 1;
                emit_obj = matches!(args.get(i).map(String::as_str), Some("obj"));
            }
            "--cache-dir" => { i += 1; cache_dir = args.get(i).map(PathBuf::from); }
            "--xray" => { xray = true; }
            s if !s.starts_with('-') => { input = Some(s.to_string()); }
            _ => {}
        }
        i += 1;
    }

    let file = input.unwrap_or_else(|| { eprintln!("missing input .rsn file"); std::process::exit(2); });
    let out_path = output.unwrap_or_else(|| if emit_obj { "out.o".into() } else { "a.out".into() });
    let src = fs::read_to_string(&file).unwrap_or_else(|e| { eprintln!("read {}: {}", file, e); std::process::exit(1); });

    let t_total = Instant::now();
    let cache_key = sha256_hex(format!("{:?}|{:?}|{}|{}", opt, cpu, emit_obj, src).as_bytes());
    if let Some(ref cdir) = cache_dir {
        let cache = IncrementalCache::open(cdir);
        if let Some(cached_bytes) = cache.get(&cache_key) {
            write_output(&out_path, &cached_bytes, !emit_obj);
            let total_us = t_total.elapsed().as_micros();
            if xray {
                println!("{{\"cache_hit\":true,\"total_us\":{},\"out_bytes\":{}}}", total_us, cached_bytes.len());
            }
            return;
        }
    }

    let t0 = Instant::now();
    let toks = match lex(&src) { Ok(t) => t, Err(es) => exit_diags(&es, true) };
    let lex_us = t0.elapsed().as_micros();

    let t1 = Instant::now();
    let ast = match parse(&src, &toks) { Ok(a) => a, Err(es) => exit_diags(&es, true) };
    let parse_us = t1.elapsed().as_micros();

    let t2 = Instant::now();
    let mut mir = match lower_module(&ast) { Ok(m) => m, Err(es) => exit_diags(&es, true) };
    let mir_us = t2.elapsed().as_micros();

    let t3 = Instant::now();
    let proof_sum = match prove_module(&mut mir) { Ok(s) => s, Err(es) => exit_diags(&es, true) };
    let prove_us = t3.elapsed().as_micros();

    let t4 = Instant::now();
    let opt_stats = optimize_module(&mut mir, opt);
    let opt_us = t4.elapsed().as_micros();

    let t5 = Instant::now();
    let compiled = compile_module_x86(&mir, cpu, opt).unwrap_or_else(|e| { eprintln!("codegen error: {}", e); std::process::exit(1); });
    let codegen_us = t5.elapsed().as_micros();

    let t6 = Instant::now();
    let out_bytes = if emit_obj { emit_elf64_obj(&compiled) } else { emit_elf64_exec(&compiled) };
    write_output(&out_path, &out_bytes, !emit_obj);
    if let Some(ref cdir) = cache_dir {
        let cache = IncrementalCache::open(cdir);
        cache.put(&cache_key, &out_bytes);
    }
    let elf_us = t6.elapsed().as_micros();
    let total_us = t_total.elapsed().as_micros();

    let vec_loops: usize = compiled.funcs.iter().map(|f| f.vectorized_loops).sum();
    if xray {
        println!(
            "{{\"cache_hit\":false,\"lex_us\":{},\"parse_us\":{},\"mir_us\":{},\"prove_us\":{},\"opt_us\":{},\"codegen_us\":{},\"elf_us\":{},\"total_us\":{},\"code_bytes\":{},\"out_bytes\":{},\"static_proven_ops\":{},\"total_mem_ops\":{},\"strength_reduced\":{},\"vectorized_loops\":{}}}",
            lex_us, parse_us, mir_us, prove_us, opt_us, codegen_us, elf_us, total_us,
            compiled.code.len(), out_bytes.len(), proof_sum.static_proven_ops, proof_sum.total_mem_ops,
            opt_stats.strength_reduced, vec_loops
        );
    }
}

fn cmd_prove(args: &[String]) {
    let mut bench_n = 1000usize;
    let mut threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let mut export_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--bench" => { i += 1; if let Some(v) = args.get(i) { bench_n = v.parse().unwrap_or(1000); } }
            "--threads" => { i += 1; if let Some(v) = args.get(i) { threads = v.parse().unwrap_or(threads); } }
            "--export-lean" => { i += 1; export_path = args.get(i).cloned(); }
            _ => {}
        }
        i += 1;
    }

    let obs = generate_benchmark_suite(bench_n);
    let res = check_batch_parallel(&obs, threads);
    if let Some(ep) = export_path {
        let lean_src = export_to_lean4("RaisinTTExport", &obs);
        fs::write(&ep, lean_src).unwrap_or_else(|e| { eprintln!("write {}: {}", ep, e); std::process::exit(1); });
    }
    println!(
        "{{\"checked\":{},\"passed\":{},\"failed\":{},\"elapsed_us\":{},\"threads\":{}}}",
        res.checked, res.passed, res.failed.len(), res.elapsed_us, res.threads_used
    );
    if !res.failed.is_empty() {
        std::process::exit(1);
    }
}

fn write_output(path: &str, bytes: &[u8], make_exec: bool) {
    fs::write(path, bytes).unwrap_or_else(|e| { eprintln!("write {}: {}", path, e); std::process::exit(1); });
    #[cfg(unix)]
    if make_exec {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o755));
    }
}

fn exit_diags(diags: &[raisin_core::Diagnostic], json: bool) -> ! {
    for d in diags {
        if json { eprintln!("{}", d.to_json()); }
        else { eprintln!("{}:{}:{}: {}", d.code, d.span.line, d.span.col, d.message); }
    }
    std::process::exit(1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_elf64_exec_and_obj_with_avx512() {
        let src = r#"
module smoke;
struct Particle { x: f32, vx: f32 }
fn step_avx(n: u64, dt: f32, p: inout Table<Particle>) -> void
    effect(pure)
    requires(p.len >= n)
{
    for i in 0..n {
        p[i].x = p[i].x + p[i].vx * dt;
    }
}
fn main() -> u64 effect(pure) {
    let a: u64 = 20;
    let b: u64 = 22;
    return a +% b;
}
"#;
        let toks = lex(src).unwrap();
        let ast = parse(src, &toks).unwrap();
        let mut mir = lower_module(&ast).unwrap();
        let psum = prove_module(&mut mir).unwrap();
        assert_eq!(psum.static_proven_ops, 3);
        optimize_module(&mut mir, OptLevel::O3);
        let compiled = compile_module_x86(&mir, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(compiled.funcs[0].vectorized_loops, 1);
        assert!(compiled.funcs[0].used_avx);
        let exec = emit_elf64_exec(&compiled);
        assert_eq!(&exec[0..4], b"\x7fELF");
        assert_eq!(exec[16], 2); // ET_EXEC
        let obj = emit_elf64_obj(&compiled);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[16], 1); // ET_REL
    }
}
