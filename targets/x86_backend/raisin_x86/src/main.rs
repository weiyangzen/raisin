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
    // R3-5: Salt incremental cache key with compiler semantic version to prevent stale cross-version artifacts!
    let cache_key = sha256_hex(format!("raisin-v3.3-r3|{:?}|{:?}|{}|{}", opt, cpu, emit_obj, src).as_bytes());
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
    let out_bytes = if emit_obj {
        emit_elf64_obj(&compiled)
    } else {
        emit_elf64_exec(&compiled).unwrap_or_else(|e| { eprintln!("elf64 error: {}", e); std::process::exit(1); })
    };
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
        let exec = emit_elf64_exec(&compiled).unwrap();
        assert_eq!(&exec[0..4], b"\x7fELF");
        assert_eq!(exec[16], 2); // ET_EXEC
        let obj = emit_elf64_obj(&compiled);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[16], 1); // ET_REL
    }

    #[test]
    fn round3_backend_reloc_overflow_width_cast_and_simd_soundness() {
        use raisin_core::compile_to_mir;

        // R3-4 (F21): External call produces `.rela.text` R_X86_64_PLT32 relocation in ET_REL and is rejected in static ET_EXEC!
        let src_ext = r#"
module m_ext;
extern fn ext_add(x: u64) -> u64 effect(io);
fn caller(x: u64) -> u64 effect(io) {
    return ext_add(x);
}
"#;
        let mut mir_ext = compile_to_mir(src_ext).unwrap();
        prove_module(&mut mir_ext).unwrap();
        let comp_ext = compile_module_x86(&mir_ext, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_ext.reloc_calls.len(), 1);
        assert_eq!(comp_ext.reloc_calls[0].1, "ext_add");
        assert!(emit_elf64_exec(&comp_ext).is_err(), "F21 static ET_EXEC must reject unresolved external calls");
        let obj_ext = emit_elf64_obj(&comp_ext);
        let e_shnum = u16::from_le_bytes([obj_ext[60], obj_ext[61]]);
        assert_eq!(e_shnum, 7, "ET_REL with extern call must include .rela.text section");
        assert!(obj_ext.windows(10).any(|w| w == b".rela.text"), "ET_REL must contain .rela.text header name");
        assert!(obj_ext.windows(7).any(|w| w == b"ext_add"), "ET_REL must contain SHN_UNDEF ext_add symbol");

        // R3-4 (F20): ArenaAllocSlice emits pre-scale `u64::MAX / 4` overflow check (`0x3fff_ffff_ffff_ffff`)
        let src_alloc = r#"
module m_alloc;
fn alloc_f32(a: inout Arena, n: u64) -> u64 effect(pure) {
    let s = a.alloc_slice::<f32>(n);
    return s.len;
}
"#;
        let mut mir_alloc = compile_to_mir(src_alloc).unwrap();
        prove_module(&mut mir_alloc).unwrap();
        let comp_alloc = compile_module_x86(&mir_alloc, CpuTarget::Avx512, OptLevel::O3).unwrap();
        let max_f32_len_bytes = (u64::MAX / 4).to_le_bytes();
        assert!(
            comp_alloc.code.windows(8).any(|w| w == max_f32_len_bytes),
            "F20 ArenaAllocSlice must check len <= u64::MAX / elem_bytes before scaling"
        );

        // R3-4 (F15.a): Literal-bound vectorized loop (`0..16`) materializes end=16 via read_gpr cleanly
        let src_litloop = r#"
module m_litloop;
fn scale16(s: inout MutSlice<f32>, k: f32) -> void effect(pure) requires(s.len >= 16) {
    for i in 0..16 {
        s[i] = s[i] * k;
    }
}
"#;
        let mut mir_ll = compile_to_mir(src_litloop).unwrap();
        prove_module(&mut mir_ll).unwrap();
        let comp_ll = compile_module_x86(&mir_ll, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_ll.funcs[0].vectorized_loops, 1);

        // Turn-4 F06: Hand-crafted MIR with SIMD Call return or malformed Store/SimdReduce operand MUST fail backend lowering!
        {
            use raisin_core::mir::{MirInst, MirType, PrimType, SimdType};
            let mut bad_call = mir_ext.clone();
            let simd16 = MirType::Simd(SimdType { elem: PrimType::F32, lanes: 16 });
            let rv = bad_call.funcs[0].vreg_types.len() as u32;
            bad_call.funcs[0].vreg_types.push(simd16.clone());
            bad_call.funcs[0].blocks[0].insts.insert(0, MirInst::Call {
                dst: Some(rv),
                callee: "ext_simd".into(),
                args: vec![],
                ret_ty: simd16,
                is_extern: true,
                span: raisin_core::diag::Span::default(),
            });
            assert!(
                compile_module_x86(&bad_call, CpuTarget::Avx512, OptLevel::O0).is_err(),
                "Turn-4 F06: x86 backend must reject SIMD Call return in MIR"
            );
        }

        // R3-4 (F15): Unproven scalar Store MUST be rejected at backend boundary
        let src_store = r#"
module m_store;
fn bad_store(s: inout MutSlice<u32>, i: u64) -> void effect(pure) {
    s[i] = 1u32;
}
"#;
        let mir_store = compile_to_mir(src_store).unwrap();
        assert!(compile_module_x86(&mir_store, CpuTarget::Avx512, OptLevel::O3).is_err(), "F15 must reject Unproven Store");

        // R3-5 (F24.a + Cast + U8 + Scalar SIMD rejection):
        let src_width = r#"
module m_width;
fn cmp_and_cast(a: i32, b: i32, c: u8, f: f32) -> f64 effect(pure) {
    let mut r: i64 = 0i64;
    if a < b {
        r = a as i64;
    } else {
        r = b as i64;
    }
    let _not_c: u8 = ~c;
    let d: f64 = f as f64;
    return d + (r as f64);
}
"#;
        let mut mir_w = compile_to_mir(src_width).unwrap();
        prove_module(&mut mir_w).unwrap();
        let comp_w = compile_module_x86(&mir_w, CpuTarget::Avx512, OptLevel::O3).unwrap();
        // Verify movsxd (`48 63`) and cvtss2sd (`F3 0F 5A`) were actually emitted!
        assert!(comp_w.code.windows(2).any(|w| w == [0x48, 0x63]), "Cast I32->I64 must emit movsxd");
        assert!(comp_w.code.windows(3).any(|w| w == [0xF3, 0x0F, 0x5A]), "Cast F32->F64 must emit cvtss2sd");

        // R3-5: Scalar CPU target MUST reject SIMD Copy/Load instead of emitting AVX-512 ZMM instructions!
        let src_simd_scalar = r#"
module m_ss;
fn vcopy(s: Slice<f32>) -> f32 effect(pure) requires(s.len >= 16) {
    let v: v16f32 = simd::load(s, 0u64);
    let v2: v16f32 = v;
    return simd::hsum(v2);
}
"#;
        let mut mir_ss = compile_to_mir(src_simd_scalar).unwrap();
        prove_module(&mut mir_ss).unwrap();
        assert!(compile_module_x86(&mir_ss, CpuTarget::Scalar, OptLevel::O3).is_err(), "Scalar target must reject SIMD ops");
        assert!(compile_module_x86(&mir_ss, CpuTarget::Avx512, OptLevel::O3).is_ok());

        // Turn-5 P0-2 / F06: Loop-carried scalar recurrence (`y = s[i] + y; s[i] = y; return y;`) MUST NOT be vectorized!
        let src_rec = r#"
module m_rec;
fn prefix_sum(s: inout MutSlice<f32>) -> f32 effect(pure) {
    let mut y: f32 = 0.0f32;
    for i in 0..s.len {
        y = s[i] + y;
        s[i] = y;
    }
    return y;
}
"#;
        let mut mir_rec = compile_to_mir(src_rec).unwrap();
        prove_module(&mut mir_rec).unwrap();
        let comp_rec = compile_module_x86(&mir_rec, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_rec.funcs[0].vectorized_loops, 0, "P0-2: recurrence + live-out loop MUST NOT vectorize");
        // Verify RefEval produces exact prefix sum 16.0 on sixteen 1.0f32 elements!
        let mut heap = raisin_core::EvalHeap::default();
        let mut bytes = Vec::with_capacity(16 * 4);
        for _ in 0..16 { bytes.extend_from_slice(&1.0f32.to_le_bytes()); }
        let slice_val = heap.alloc_slice_from_bytes(raisin_core::PrimType::F32, bytes);
        let res = raisin_core::eval_fn(&mir_rec, "prefix_sum", &[slice_val], &mut heap).unwrap();
        assert_eq!(res, raisin_core::Val::F32(16.0), "P0-2: prefix_sum must return 16.0");

        // Turn-5 P0-5: Repeated assembler label binding MUST fail finalize()!
        let mut bad_asm = asm_x86::X86Asm::new();
        let l0 = bad_asm.new_label();
        bad_asm.bind_label(l0);
        bad_asm.bind_label(l0);
        assert!(bad_asm.finalize().is_err(), "P0-5: repeated bind_label must return Err from finalize()");

        // Turn-5 P0-4: Hand-crafted SliceLen on scalar (missing len_slot) MUST fail backend lowering!
        let mut bad_len = compile_to_mir("module m_bl; fn f(x: u64) -> u64 effect(pure) { return x; }").unwrap();
        let dst_v = bad_len.funcs[0].vreg_types.len() as u32;
        bad_len.funcs[0].vreg_types.push(raisin_core::MirType::Prim(raisin_core::PrimType::U64));
        bad_len.funcs[0].blocks[0].insts.insert(0, raisin_core::MirInst::SliceLen { dst: dst_v, slice: 0 });
        assert!(compile_module_x86(&bad_len, CpuTarget::Avx512, OptLevel::O0).is_err(), "P0-4: SliceLen missing len_slot must Err");
    }

    #[test]
    fn backend_soundness_rejects_unlowered_and_bad_abi() {
        use raisin_core::compile_to_mir;
        // F22: >6 GPR call-site argument overflow rejected explicitly (never silently dropped!)
        let src_abi = r#"
module m_abi;
fn many(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) -> u64 effect(pure) { return g; }
fn caller() -> u64 effect(pure) { return many(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64); }
"#;
        let mir_abi = compile_to_mir(src_abi).unwrap();
        assert!(compile_module_x86(&mir_abi, CpuTarget::Avx512, OptLevel::O3).is_err(), "F22 must reject >6 GPR call-site args");

        // F20: Local ArenaInit rejected explicitly instead of silent zero
        let src_arena = r#"
module m_arena;
fn local_a() -> u64 effect(pure) {
    arena tmp(4096) {
        let s = tmp.alloc_slice::<u32>(4);
        return s.len;
    }
}
"#;
        let mut mir_arena = compile_to_mir(src_arena).unwrap();
        prove_module(&mut mir_arena).unwrap();
        assert!(compile_module_x86(&mir_arena, CpuTarget::Avx512, OptLevel::O3).is_err(), "F20 must reject unlowered ArenaInit");

        // F21: Unresolved call target rejected explicitly at backend boundary (never silent nop!)
        let src_call = r#"
module m_call;
fn helper(x: u64) -> u64 effect(pure) { return x; }
fn bad_call() -> u64 effect(pure) { return helper(1u64); }
"#;
        let mut mir_call = compile_to_mir(src_call).unwrap();
        for inst in &mut mir_call.funcs[1].blocks[0].insts {
            if let raisin_core::MirInst::Call { callee, .. } = inst {
                *callee = "nonexistent_fn".into();
            }
        }
        assert!(compile_module_x86(&mir_call, CpuTarget::Avx512, OptLevel::O3).is_err(), "F21 must reject unresolved call");

        // F15: Unproven SIMD load rejected at backend boundary
        let src_simd = r#"
module m_simd;
fn bad_simd(s: Slice<f32>, i: u64) -> f32 effect(pure) {
    let v: v16f32 = simd::load(s, i);
    return simd::hsum(v);
}
"#;
        let mir_simd = compile_to_mir(src_simd).unwrap();
        assert!(compile_module_x86(&mir_simd, CpuTarget::Avx512, OptLevel::O3).is_err(), "F15 must reject Unproven SIMD load");

        // F24: f64 comparisons lower cleanly on both AVX-512 and AVX2 (using ucomisd + PF NaN check)
        let src_f64 = r#"
module m_f64;
fn cmp_f64(a: f64, b: f64) -> bool effect(pure) {
    return a < b;
}
"#;
        let mut mir_f64 = compile_to_mir(src_f64).unwrap();
        prove_module(&mut mir_f64).unwrap();
        assert!(compile_module_x86(&mir_f64, CpuTarget::Avx512, OptLevel::O3).is_ok());
        assert!(compile_module_x86(&mir_f64, CpuTarget::Avx2, OptLevel::O3).is_ok());
    }
}
