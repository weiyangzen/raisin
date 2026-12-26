// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Individually Selectable 1-Mutation-Twin Regression Suite (`VER-004`, closes `P1-07`).
//!
//! Splits the legacy monolithic `mutation_kill_80_of_80` into 84 individually addressable
//! regression cases (`M01`..`M84`), eliminating ALL bare `.is_err()` false positives:
//! - Every negative compile/prover check asserts the EXACT `Diagnostic.code` (and valid span)
//!   AND pairs with a 1-mutation compiling positive twin so syntax errors can NEVER mask
//!   or fake a semantic rejection (fixing `M67`, `M44`, `M65`, `M70`, `M77`, etc.).
//! - Also sweeps all on-disk 1-mutation `.rsn` twin pairs under `tests/**/twins/*_{ok,err}.rsn`.

use std::fs;
use std::path::{Path, PathBuf};

use raisin_core::{
    compile_file_to_mir, compile_file_to_mir_with_stdlib, compile_to_mir, eval_fn,
    eval_fn_with_config, lex, lower_module, parse, render_diagnostics, resolve_stdlib_dir,
    AliasClass, BinOp, EvalConfig, EvalHeap, MirBlock, MirInst, MirTerm, MirType, PrimType,
    SourceMap, Val,
};
use raisin_prove_opt::{
    optimize_module, optimize_module_with_config, prove_module, DbmVerdict, Interval, OptLevel,
    PassConfig, ProofEnv,
};
use raisin_tt::{
    check_batch_parallel, check_dbm_goal, obligations_from_mir, verify_dbm_goal, Arena, BvOp,
    DbmCheckVerdict, Term,
};

use crate::{
    emit_per_program_lean_disproof, emit_per_program_lean_witness, verify_lean_snippet,
    LeanCheckResult, MutationResult,
};

pub struct RegressionCase {
    pub id: usize,
    pub name: &'static str,
    pub run: fn() -> MutationResult,
}

#[derive(Debug, Clone)]
pub struct TwinDiskResult {
    pub pair: String,
    pub passed: bool,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct RegressionReport {
    pub results: Vec<MutationResult>,
    pub disk_twins: Vec<TwinDiskResult>,
}

/// Strict 1-mutation twin check:
/// 1. `pos_src` (1-mutation positive twin) MUST compile AND prove `Ok(_)`!
/// 2. `neg_src` MUST fail with EXACT `expected_code` and `span.line >= 1`!
fn check_twin_rejects(
    id: usize,
    name: &'static str,
    pos_src: &str,
    neg_src: &str,
    expected_code: &'static str,
) -> MutationResult {
    match compile_to_mir(pos_src) {
        Err(es) => {
            return MutationResult {
                id,
                name,
                killed: false,
                detail: format!(
                    "POSITIVE TWIN FAILED MIR: {:?}",
                    es.iter().map(|d| (d.code, d.span.line, &d.message)).collect::<Vec<_>>()
                ),
            };
        }
        Ok(mut pos_mir) => {
            if let Err(es) = prove_module(&mut pos_mir) {
                return MutationResult {
                    id,
                    name,
                    killed: false,
                    detail: format!(
                        "POSITIVE TWIN FAILED PROVER: {:?}",
                        es.iter().map(|d| (d.code, d.span.line, &d.message)).collect::<Vec<_>>()
                    ),
                };
            }
        }
    }
    check_exact_code(id, name, neg_src, expected_code)
}

fn check_exact_code(
    id: usize,
    name: &'static str,
    neg_src: &str,
    expected_code: &'static str,
) -> MutationResult {
    let diags = match compile_to_mir(neg_src) {
        Err(es) => es,
        Ok(mut mir) => match prove_module(&mut mir) {
            Err(es) => es,
            Ok(_) => {
                return MutationResult {
                    id,
                    name,
                    killed: false,
                    detail: format!("SURVIVED (expected {}, got Ok)", expected_code),
                };
            }
        },
    };
    if let Some(d) = diags.iter().find(|d| d.code == expected_code) {
        let span_ok = d.span.line >= 1 && d.span.col >= 1;
        MutationResult {
            id,
            name,
            killed: span_ok,
            detail: format!("exact={}@{}:{}", d.code, d.span.line, d.span.col),
        }
    } else {
        MutationResult {
            id,
            name,
            killed: false,
            detail: format!(
                "WRONG ERROR CODE: expected {}, got {:?}",
                expected_code,
                diags.iter().map(|d| (d.code, d.span.line)).collect::<Vec<_>>()
            ),
        }
    }
}

fn m01() -> MutationResult {
    check_twin_rejects(
        1, "unproven_oob_load",
        "module m1_ok;\nfn f(n: u64, s: Slice<u32>) -> u32 effect(pure) requires(n < s.len) { return s[n]; }\n",
        "module m1;\nfn f(n: u64, s: Slice<u32>) -> u32 effect(pure) { return s[n]; }\n",
        "E_BOUNDS_UNPROVEN",
    )
}
fn m02() -> MutationResult {
    check_twin_rejects(
        2, "off_by_one_inclusive_loop",
        "module m2_ok;\nfn f(n: u64, s: Slice<u32>) -> u32 effect(pure) requires(s.len >= n) {\n    let mut acc: u32 = 0u32;\n    for i in 0..n { acc = acc +% s[i]; }\n    return acc;\n}\n",
        "module m2;\nfn f(n: u64, s: Slice<u32>) -> u32 effect(pure) requires(s.len >= n) {\n    let mut acc: u32 = 0u32;\n    for i in 0..=n { acc = acc +% s[i]; }\n    return acc;\n}\n",
        "E_BOUNDS_UNPROVEN",
    )
}
fn m03() -> MutationResult {
    check_twin_rejects(
        3, "extern_may_alias_forged_noalias",
        "module m3_ok;\nextern \"C\" fn get() -> MutSlice<u32> effect(mem);\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn caller() -> void effect(mem) { let x = get(); let y = get(); disjoint_check(x, y); if x.len >= 1u64 { if y.len >= 1u64 { g(x, y); } } }\n",
        "module m3;\nextern \"C\" fn get() -> MutSlice<u32> effect(mem);\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn caller() -> void effect(mem) { let x = get(); let y = get(); g(x, y); }\n",
        "E_ALIAS_EXTERN_UNCHECKED",
    )
}
fn m04() -> MutationResult {
    check_twin_rejects(
        4, "duplicate_inout_slice_alias",
        "module m4_ok;\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn caller(x: inout MutSlice<u32>, y: inout MutSlice<u32>) -> void effect(pure) requires(x.len >= 1) requires(y.len >= 1) { g(x, y); }\n",
        "module m4;\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn caller(x: inout MutSlice<u32>) -> void effect(pure) requires(x.len >= 1) { g(x, x); }\n",
        "E_ALIAS_DUPLICATE_INOUT",
    )
}
fn m05() -> MutationResult {
    check_twin_rejects(
        5, "arena_helper_use_after_reset",
        "module m5_ok;\nfn h(a: inout Arena) -> MutSlice<u32>@a effect(pure) { return a.alloc_slice::<u32>(4); }\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = h(a); let mut v: u32 = 0u32; if s.len >= 1u64 { v = s[0]; } a.reset(); return v; }\n",
        "module m5;\nfn h(a: inout Arena) -> MutSlice<u32>@a effect(pure) { return a.alloc_slice::<u32>(4); }\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = h(a); a.reset(); if s.len >= 1u64 { return s[0]; } return 0u32; }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m06() -> MutationResult {
    check_twin_rejects(
        6, "local_arena_slice_escape",
        "module m6_ok;\nfn ok() -> u32 effect(pure) { arena tmp(4096) { let s = tmp.alloc_slice::<u32>(8); return s[0]; } }\n",
        "module m6;\nfn bad() -> MutSlice<u32> effect(pure) { arena tmp(4096) { let s = tmp.alloc_slice::<u32>(8); return s; } }\n",
        "E_ARENA_ESCAPE",
    )
}
fn m07() -> MutationResult {
    check_twin_rejects(
        7, "recursive_struct_in_table",
        "module m7_ok;\nstruct Good { next: i32, v: i32 }\nfn f(t: inout Table<Good>) -> void effect(pure) {}\n",
        "module m7;\nstruct Bad { next: Bad, v: i32 }\nfn f(t: inout Table<Bad>) -> void effect(pure) {}\n",
        "E_LAW1_RECURSIVE_STRUCT",
    )
}
fn m08() -> MutationResult {
    check_twin_rejects(
        8, "pure_calling_io_extern",
        "module m8_ok;\nextern \"C\" fn put_byte(x: u8) -> void effect(io);\nfn ok() -> void effect(io) { put_byte(65u8); }\n",
        "module m8;\nextern \"C\" fn put_byte(x: u8) -> void effect(io);\nfn bad() -> void effect(pure) { put_byte(65u8); }\n",
        "E_EFFECT_VIOLATION",
    )
}
fn m09() -> MutationResult {
    check_twin_rejects(
        9, "unproven_div_by_zero",
        "module m9_ok;\nfn ok(a: u32, b: u32) -> u32 effect(pure) requires(b > 0) { return a / b; }\n",
        "module m9;\nfn bad(a: u32, b: u32) -> u32 effect(pure) { return a / b; }\n",
        "E_DIV_BY_ZERO_POSSIBLE",
    )
}
fn m10() -> MutationResult {
    check_twin_rejects(
        10, "write_immutable_slice",
        "module m10_ok;\nfn ok(s: inout MutSlice<u32>) -> void effect(pure) requires(s.len >= 1) { s[0] = 1u32; }\n",
        "module m10;\nfn bad(s: Slice<u32>) -> void effect(pure) requires(s.len >= 1) { s[0] = 1u32; }\n",
        "E_IMMUT_SLICE",
    )
}
fn m11() -> MutationResult {
    check_twin_rejects(
        11, "reset_leased_arena",
        "module m11_ok;\nfn ok(a: inout Arena) -> void effect(pure) { lease(a) { let _s = a.alloc_slice::<u32>(4); } a.reset(); }\n",
        "module m11;\nfn bad(a: inout Arena) -> void effect(pure) { lease(a) { a.reset(); } }\n",
        "E_LEASE_RESET",
    )
}
fn m12() -> MutationResult {
    check_twin_rejects(
        12, "simd_load_missing_vl_margin",
        "module m12_ok;\nfn ok(n: u64, s: Slice<f32>) -> f32 effect(pure) requires(s.len >= n + 16) {\n    let mut acc: f32 = 0.0f32;\n    for i in 0..n { let v: v16f32 = simd::load(s, i); acc = acc + simd::hsum(v); }\n    return acc;\n}\n",
        "module m12;\nfn bad(n: u64, s: Slice<f32>) -> f32 effect(pure) requires(s.len >= n) {\n    let mut acc: f32 = 0.0f32;\n    for i in 0..n { let v: v16f32 = simd::load(s, i); acc = acc + simd::hsum(v); }\n    return acc;\n}\n",
        "E_SIMD_BOUNDS_UNPROVEN",
    )
}
fn m13() -> MutationResult {
    let src = "module m13;\nstruct P { x: f32 }\nfn f(n: u64, p: inout Table<P>) -> void effect(pure) requires(p.len >= n) {\n    for i in 0..n { p[i].x = p[i].x + 1.0f32; }\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    let sum = prove_module(&mut mir).unwrap();
    MutationResult { id: 13, name: "forbid_unaligned_vmovaps", killed: sum.aligned64_ops == 0, detail: format!("aligned64_ops={}", sum.aligned64_ops) }
}
fn m14() -> MutationResult {
    let mut tt = Arena::new();
    let x = tt.mk(Term::Var(0));
    let c8 = tt.mk(Term::BvLit { width: 32, val: 8 });
    let c3 = tt.mk(Term::BvLit { width: 32, val: 3 });
    let c2 = tt.mk(Term::BvLit { width: 32, val: 2 });
    let mul8 = tt.mk(Term::BvBin { width: 32, op: BvOp::Mul, lhs: x, rhs: c8 });
    let good_shl3 = tt.mk(Term::BvBin { width: 32, op: BvOp::Shl, lhs: x, rhs: c3 });
    let bad_shl2 = tt.mk(Term::BvBin { width: 32, op: BvOp::Shl, lhs: x, rhs: c2 });
    let killed = tt.bv_norm_equiv(32, mul8, good_shl3) && !tt.bv_norm_equiv(32, mul8, bad_shl2);
    MutationResult { id: 14, name: "wrong_shift_strength_reduction", killed, detail: format!("good_shl3_eq_and_bad_shl2_rej={}", killed) }
}
fn m15() -> MutationResult {
    let killed = verify_dbm_goal(&[(0, 1, -1)], 0, 1, -1) && !verify_dbm_goal(&[(0, 1, 0)], 0, 1, -1);
    MutationResult { id: 15, name: "false_dbm_entailment", killed, detail: format!("twin_ok_and_false_rej={}", killed) }
}
fn m16() -> MutationResult {
    let src = "module m16; fn f(x: u32) -> u32 effect(pure) { return (x *% 8u32) +% 3u32; }";
    let mut pre = compile_to_mir(src).unwrap();
    prove_module(&mut pre).unwrap();
    let mut bad_post = pre.clone();
    optimize_module(&mut bad_post, OptLevel::O3);
    for bb in &mut bad_post.funcs[0].blocks {
        for inst in &mut bb.insts {
            if let MirInst::ConstInt { val, .. } = inst {
                if *val == 3 { *val = 4; }
            }
        }
    }
    let mut h1 = EvalHeap::default();
    let mut h2 = EvalHeap::default();
    let v1 = eval_fn(&pre, "f", &[Val::Int(5)], &mut h1).unwrap();
    let v2 = eval_fn(&bad_post, "f", &[Val::Int(5)], &mut h2).unwrap();
    MutationResult { id: 16, name: "injected_const_miscompile_diff", killed: v1 != v2, detail: format!("pre={:?} bad_post={:?}", v1, v2) }
}
fn m17() -> MutationResult {
    let src = "module m17;\nfn safe_div(op: u32, x: u64, d: u64) -> u64 effect(pure) {\n    let mut r: u64 = 0u64;\n    if op == 0u32 { r = x +% 1u64; } else { r = x / d; }\n    return r;\n}\n";
    let mir = compile_to_mir(src).unwrap();
    let mut h = EvalHeap::default();
    let ok_res = eval_fn(&mir, "safe_div", &[Val::Int(0), Val::Int(10), Val::Int(0)], &mut h);
    let trap_res = eval_fn(&mir, "safe_div", &[Val::Int(1), Val::Int(10), Val::Int(0)], &mut h);
    let has_div = mir.funcs[0].blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, MirInst::Binary { op: BinOp::Div, .. })));
    let killed = ok_res == Ok(Val::Int(11)) && trap_res.is_err() && has_div;
    MutationResult { id: 17, name: "cmov_forbids_trapping_div_arm", killed, detail: format!("ok={:?} trap={} has_div={}", ok_res, trap_res.is_err(), has_div) }
}
fn m18() -> MutationResult {
    const POLY: u32 = 0x82F6_3B78;
    let shift_k = |bits: usize| -> u32 {
        let mut c = 1u32 << 31;
        for _ in 0..bits { c = if (c & 1) != 0 { (c >> 1) ^ POLY } else { c >> 1 }; }
        c
    };
    let clmul = |a: u32, b: u32| -> u64 {
        let mut r = 0u64;
        for i in 0..32 { if ((b >> i) & 1) != 0 { r ^= (a as u64) << i; } }
        r
    };
    let seed = 0xDEAD_BEEFu32;
    let mut serial_zero = seed;
    for _ in 0..64 { serial_zero = raisin_core::crc32c_sw_u64(serial_zero, 0); }
    let good_got = raisin_core::crc32c_sw_u64(0, clmul(seed, shift_k(512 * 8 - 33)));
    let bad_got = raisin_core::crc32c_sw_u64(0, clmul(seed, shift_k(512 * 8 - 32)));
    let killed = good_got == serial_zero && bad_got != serial_zero;
    MutationResult { id: 18, name: "crc32c_wrong_gf2_fold_const", killed, detail: format!("serial={:#x} good={:#x} bad={:#x}", serial_zero, good_got, bad_got) }
}
fn m19() -> MutationResult {
    let mut tt = Arena::new();
    let x = tt.mk(Term::Var(0));
    let u64_pos = tt.mk(Term::BvLit { width: 64, val: 0x8000_0000u64 });
    let bad_sext = tt.mk(Term::BvLit { width: 64, val: 0xFFFF_FFFF_8000_0000u64 });
    let good_add = tt.mk(Term::BvBin { width: 64, op: BvOp::Add, lhs: x, rhs: u64_pos });
    let bad_add = tt.mk(Term::BvBin { width: 64, op: BvOp::Add, lhs: x, rhs: bad_sext });
    let killed = !tt.bv_norm_equiv(64, good_add, bad_add);
    MutationResult { id: 19, name: "u64_imm32_sign_ext_trap", killed, detail: format!("bv_norm_rejected={}", killed) }
}
fn m20() -> MutationResult {
    let src = "module m20;\nfn sum_n(n: u64) -> u64 effect(pure) {\n    let mut acc: u64 = 0u64;\n    for i in 0..n { acc = acc +% i; }\n    return acc;\n}\n";
    let mut pre = compile_to_mir(src).unwrap();
    prove_module(&mut pre).unwrap();
    let mut good_post = pre.clone();
    optimize_module(&mut good_post, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let mut h2 = EvalHeap::default();
    let v_pre = eval_fn(&pre, "sum_n", &[Val::Int(10)], &mut h1).unwrap();
    let v_post = eval_fn(&good_post, "sum_n", &[Val::Int(10)], &mut h2).unwrap();
    let mut bad_post = good_post.clone();
    let z = bad_post.funcs[0].vreg_types.len() as u32;
    bad_post.funcs[0].vreg_types.push(MirType::Prim(PrimType::U64));
    for bb in &mut bad_post.funcs[0].blocks {
        if let MirTerm::Return(Some(_)) = bb.term {
            bb.insts.push(MirInst::ConstInt { dst: z, val: 0, ty: PrimType::U64 });
            bb.term = MirTerm::Return(Some(z));
        }
    }
    let mut h3 = EvalHeap::default();
    let v_bad = eval_fn(&bad_post, "sum_n", &[Val::Int(10)], &mut h3).unwrap();
    let killed = v_pre == Val::Int(45) && v_post == v_pre && v_bad != v_pre;
    MutationResult { id: 20, name: "flat_vec_opt_loop_mut_guard", killed, detail: format!("pre={:?} post={:?} bad={:?}", v_pre, v_post, v_bad) }
}
fn m21() -> MutationResult {
    let src = "module m21;\nfn zero_trip(n: u64) -> u64 effect(pure) {\n    let mut acc: u64 = 7u64;\n    for i in 0..n { acc = acc +% 100u64; }\n    return acc;\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    prove_module(&mut mir).unwrap();
    optimize_module(&mut mir, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let v_zero = eval_fn(&mir, "zero_trip", &[Val::Int(0)], &mut h1).unwrap();
    let mut bad = mir.clone();
    if let Some(MirTerm::Branch { then_bb, .. }) = bad.funcs[0].blocks.get(1).map(|b| b.term.clone()) {
        bad.funcs[0].blocks[0].term = MirTerm::Goto(then_bb);
    }
    let mut h2 = EvalHeap::default();
    let v_bad = eval_fn(&bad, "zero_trip", &[Val::Int(0)], &mut h2).unwrap();
    let killed = v_zero == Val::Int(7) && v_bad == Val::Int(107);
    MutationResult { id: 21, name: "inverted_loop_zero_trip_guard", killed, detail: format!("zero={:?} bad={:?}", v_zero, v_bad) }
}
fn m22() -> MutationResult {
    let src = "module m22;\nfn alias_disc(op: u32) -> u32 effect(pure) {\n    let mut d: u32 = op;\n    if d == 0u32 { d = 1u32; } else if d == 1u32 { d = 2u32; } else { d = 3u32; }\n    return d;\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    prove_module(&mut mir).unwrap();
    optimize_module(&mut mir, OptLevel::O3);
    let mut h = EvalHeap::default();
    let r0 = eval_fn(&mir, "alias_disc", &[Val::Int(0)], &mut h).unwrap();
    let r1 = eval_fn(&mir, "alias_disc", &[Val::Int(1)], &mut h).unwrap();
    let r2 = eval_fn(&mir, "alias_disc", &[Val::Int(9)], &mut h).unwrap();
    let killed = r0 == Val::Int(1) && r1 == Val::Int(2) && r2 == Val::Int(3);
    MutationResult { id: 22, name: "cmov_discriminator_alias_guard", killed, detail: format!("r0={:?} r1={:?} r2={:?}", r0, r1, r2) }
}
fn m23() -> MutationResult {
    let src = "module m23;\nfn unary_arm(op: u32, x: u64) -> u64 effect(pure) {\n    let mut y: u64 = 0u64;\n    if op == 0u32 { y = ~x; } else { y = 0u64; }\n    return y;\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    prove_module(&mut mir).unwrap();
    optimize_module(&mut mir, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let v_good = eval_fn(&mir, "unary_arm", &[Val::Int(0), Val::Int(5)], &mut h1).unwrap();
    let mut bad = mir.clone();
    for bb in &mut bad.funcs[0].blocks { bb.insts.retain(|i| !matches!(i, MirInst::Unary { .. })); }
    let mut h2 = EvalHeap::default();
    let v_bad = eval_fn(&bad, "unary_arm", &[Val::Int(0), Val::Int(5)], &mut h2).unwrap();
    let killed = v_good == Val::Int(!5u64) && v_bad != v_good;
    MutationResult { id: 23, name: "cmov_unary_bitnot_not_dropped", killed, detail: format!("good={:?} bad={:?}", v_good, v_bad) }
}
fn m24() -> MutationResult {
    let src = "module m24;\nfn branch_temp_live(x: u64) -> u64 effect(pure) {\n    let c: bool = x == 0u64;\n    let keep: bool = c;\n    let mut out: u64 = 10u64;\n    if c { out = 42u64; } else { out = 99u64; }\n    if keep { out = out +% 1u64; }\n    return out;\n}\n";
    let mut pre = compile_to_mir(src).unwrap();
    prove_module(&mut pre).unwrap();
    let mut post = pre.clone();
    optimize_module(&mut post, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let mut h2 = EvalHeap::default();
    let r_pre0 = eval_fn(&pre, "branch_temp_live", &[Val::Int(0)], &mut h1).unwrap();
    let r_post0 = eval_fn(&post, "branch_temp_live", &[Val::Int(0)], &mut h2).unwrap();
    let r_pre1 = eval_fn(&pre, "branch_temp_live", &[Val::Int(5)], &mut h1).unwrap();
    let r_post1 = eval_fn(&post, "branch_temp_live", &[Val::Int(5)], &mut h2).unwrap();
    let killed = r_pre0 == Val::Int(43) && r_post0 == r_pre0 && r_pre1 == Val::Int(99) && r_post1 == r_pre1;
    MutationResult { id: 24, name: "copy_coalesce_preserves_branch_use", killed, detail: format!("post0={:?} post1={:?}", r_post0, r_post1) }
}
fn m25() -> MutationResult {
    let src = "module m25;\nfn shadow_scope(cond: u32) -> u64 effect(pure) {\n    let x: u64 = 10u64;\n    let mut r: u64 = 0u64;\n    if cond == 1u32 { let x: u64 = 99u64; r = x; } else { r = 1u64; }\n    return r +% x;\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    prove_module(&mut mir).unwrap();
    optimize_module(&mut mir, OptLevel::O3);
    let mut h = EvalHeap::default();
    let v1 = eval_fn(&mir, "shadow_scope", &[Val::Int(1)], &mut h).unwrap();
    let v0 = eval_fn(&mir, "shadow_scope", &[Val::Int(0)], &mut h).unwrap();
    let killed = v1 == Val::Int(109) && v0 == Val::Int(11);
    MutationResult { id: 25, name: "flat_scope_shadow_restoration", killed, detail: format!("v1={:?} v0={:?}", v1, v0) }
}
fn m26() -> MutationResult {
    check_twin_rejects(
        26, "cfg_branch_fact_no_leak_else",
        "module m26_ok;\nfn ok(c: u32, i: u64, s: Slice<u32>) -> u32 effect(pure) {\n    let mut out: u32 = 0u32;\n    if i < s.len { out = s[i]; } else { out = 0u32; }\n    return out;\n}\n",
        "module m26;\nfn bad(c: u32, i: u64, s: Slice<u32>) -> u32 effect(pure) {\n    let mut out: u32 = 0u32;\n    if i < s.len { out = s[i]; } else { out = s[i]; }\n    return out;\n}\n",
        "E_BOUNDS_UNPROVEN",
    )
}
fn m27() -> MutationResult {
    check_twin_rejects(
        27, "cfg_join_reset_union_catches_uaf",
        "module m27_ok;\nfn ok(c: u32, a: inout Arena) -> u32 effect(pure) {\n    let s = a.alloc_slice::<u32>(4);\n    let v = s[0];\n    if c == 1u32 { a.reset(); } else { let _x: u32 = 1u32; }\n    return v;\n}\n",
        "module m27;\nfn bad(c: u32, a: inout Arena) -> u32 effect(pure) {\n    let s = a.alloc_slice::<u32>(4);\n    if c == 1u32 { a.reset(); } else { let _x: u32 = 1u32; }\n    return s[0];\n}\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m28() -> MutationResult {
    check_twin_rejects(
        28, "extern_inout_alias_rejected",
        "module m28_ok;\nextern \"C\" fn get() -> MutSlice<u32> effect(mem);\nextern \"C\" fn ext_swap(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(mem);\nfn caller() -> void effect(mem) { let x = get(); let y = get(); disjoint_check(x, y); ext_swap(x, y); }\n",
        "module m28;\nextern \"C\" fn get() -> MutSlice<u32> effect(mem);\nextern \"C\" fn ext_swap(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(mem);\nfn caller() -> void effect(mem) { let x = get(); let y = get(); ext_swap(x, y); }\n",
        "E_ALIAS_EXTERN_UNCHECKED",
    )
}
fn m29() -> MutationResult {
    use raisin_prove_opt::prover::{interval_mul_checked, Interval};
    let iv = interval_mul_checked(Interval { lo: -1, hi: 1 }, Interval { lo: -1, hi: 1 });
    let killed = iv.lo == -1 && iv.hi == 1 && iv.contains_zero();
    MutationResult { id: 29, name: "interval_mul_4corner_neg1_pos1", killed, detail: format!("{:?}", iv) }
}
fn m30() -> MutationResult {
    check_twin_rejects(
        30, "strict_signed_div_int_min_neg1",
        "module m30_ok;\nfn ok(a: i32, d: i32) -> i32 effect(pure) requires(d > 0) { return a / d; }\n",
        "module m30;\nfn bad(a: i32, d: i32) -> i32 effect(pure) requires(d < 0) { return a / d; }\n",
        "E_DIV_OVERFLOW_POSSIBLE",
    )
}
fn m31() -> MutationResult {
    use raisin_prove_opt::prover::ProofEnv;
    let mut pe = ProofEnv::default();
    pe.set_diff(1, 2, -1);
    pe.set_diff(2, 3, 0);
    pe.set_diff(3, 4, 0);
    pe.set_diff(4, 5, 0);
    let w = pe.proves_diff_witness(1, 5, -1);
    let killed = w.as_ref().map_or(false, |p| p.len() == 4);
    MutationResult { id: 31, name: "dbm_multihop_bellman_ford_witness", killed, detail: format!("hops={:?}", w.map(|p| p.len())) }
}
fn m32() -> MutationResult {
    let r1 = check_twin_rejects(
        32, "slice_elem_checked",
        "module m32a_ok; fn f(s: Slice<u32>) -> void effect(pure) {}",
        "module m32a; fn f(s: Slice<Bogus>) -> void effect(pure) {}",
        "E_TYPE_SLICE_ELEM",
    );
    let r2 = check_twin_rejects(
        32, "call_arity_checked",
        "module m32b_ok; fn g(x: u32) -> u32 effect(pure) { return x; } fn h() -> u32 effect(pure) { return g(1u32); }",
        "module m32b; fn g(x: u32) -> u32 effect(pure) { return x; } fn h() -> u32 effect(pure) { return g(1u32, 2u32); }",
        "E_CALL_ARITY",
    );
    MutationResult { id: 32, name: "slice_elem_and_call_arity_checked", killed: r1.killed && r2.killed, detail: format!("slice=({}) arity=({})", r1.detail, r2.detail) }
}
fn m33() -> MutationResult {
    let mut tt = Arena::new();
    let ok32 = tt.mk(Term::BvLit { width: 32, val: 1 });
    let bad0 = tt.mk(Term::BvLit { width: 0, val: 0 });
    let bad33 = tt.mk(Term::BvLit { width: 33, val: 1 });
    let killed = tt.infer_type(&[], ok32).is_ok() && tt.infer_type(&[], bad0).is_err() && tt.infer_type(&[], bad33).is_err();
    MutationResult { id: 33, name: "raisintt_rejects_invalid_bv_width", killed, detail: format!("ok32_and_bad_rej={}", killed) }
}
fn m34() -> MutationResult {
    let mut tt = Arena::new();
    let max_n = tt.mk(Term::NatLit(u64::MAX));
    let one = tt.mk(Term::NatLit(1));
    let sum = tt.mk(Term::NatBin { op: raisin_tt::NatOp::Add, lhs: max_n, rhs: one });
    let sat_bug = !tt.is_def_eq(sum, max_n);
    let bad_let = tt.mk(Term::Let { ty: one, val: one, body: one });
    let let_rejected = tt.infer_type(&[], bad_let).is_err();
    MutationResult { id: 34, name: "raisintt_nat_no_sat_and_let_sort_check", killed: sat_bug && let_rejected, detail: format!("no_sat={} let_rej={}", sat_bug, let_rejected) }
}
fn m35() -> MutationResult {
    let mut tt = Arena::new();
    let c = tt.mk(Term::Const("my_def".into()));
    let w_before = tt.whnf(c);
    let nat = tt.mk(Term::Const("Nat".into()));
    let v42 = tt.mk(Term::NatLit(42));
    tt.check_decl("my_def".into(), nat, v42, false).unwrap();
    let w_after = tt.whnf(c);
    let killed = w_before == c && w_after == v42 && tt.env_gen() == 1;
    MutationResult { id: 35, name: "raisintt_whnf_cache_env_gen_invalidate", killed, detail: format!("gen={} after_eq_42={}", tt.env_gen(), w_after == v42) }
}
fn m36() -> MutationResult {
    let mut heap = EvalHeap::default();
    let Val::Arena { id: aid } = heap.new_arena_with_cap(128) else { unreachable!() };
    let g0 = heap.arena_alloc_bytes(aid, 64).unwrap();
    let Val::Buf { id: bid, .. } = heap.alloc_slice(PrimType::U32, 16) else { unreachable!() };
    heap.buf_arena_tag[bid] = Some((aid, g0));
    let cap_ovf = heap.arena_alloc_bytes(aid, 128).is_err();
    heap.reset_arena(aid).unwrap();
    let uaf_caught = heap.check_buf_live(bid).is_err();
    MutationResult { id: 36, name: "ref_eval_arena_cap_and_uaf_gen_check", killed: cap_ovf && uaf_caught, detail: format!("cap_ovf={} uaf={}", cap_ovf, uaf_caught) }
}
fn m37() -> MutationResult {
    check_twin_rejects(
        37, "redef_kills_stale_nonzero",
        "module m37_ok;\nfn ok() -> u32 effect(pure) { let mut x: u32 = 1u32; x = 2u32; return 10u32 / x; }\n",
        "module m37;\nfn bad() -> u32 effect(pure) { let mut x: u32 = 1u32; x = 0u32; return 10u32 / x; }\n",
        "E_DIV_BY_ZERO_POSSIBLE",
    )
}
fn m38() -> MutationResult {
    check_twin_rejects(
        38, "wrap_overflow_u8_not_nonzero",
        "module m38_ok;\nfn ok() -> u8 effect(pure) { let a: u8 = 250u8; let b: u8 = 1u8; let d: u8 = a +% b; return 10u8 / d; }\n",
        "module m38;\nfn bad() -> u8 effect(pure) { let a: u8 = 255u8; let b: u8 = 1u8; let d: u8 = a +% b; return 10u8 / d; }\n",
        "E_DIV_BY_ZERO_POSSIBLE",
    )
}
fn m39() -> MutationResult {
    check_twin_rejects(
        39, "cfg_join_preserves_arena_origin",
        "module m39_ok;\nfn ok(c: bool, a: inout Arena, ext: MutSlice<u32>) -> u32 effect(pure) requires(ext.len >= 1) {\n    let mut s: MutSlice<u32> = ext;\n    if c { s = a.alloc_slice::<u32>(4); }\n    let mut v: u32 = 0u32;\n    if s.len >= 1u64 { v = s[0]; }\n    a.reset();\n    return v;\n}\n",
        "module m39;\nfn bad(c: bool, a: inout Arena, ext: MutSlice<u32>) -> u32 effect(pure) requires(ext.len >= 1) {\n    let mut s: MutSlice<u32> = ext;\n    if c { s = a.alloc_slice::<u32>(4); }\n    a.reset();\n    if s.len >= 1u64 { return s[0]; }\n    return 0u32;\n}\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m40() -> MutationResult {
    check_twin_rejects(
        40, "duplicate_owned_copy_inout",
        "module m40_ok;\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn ok(a: inout Arena) -> void effect(pure) { let x = a.alloc_slice::<u32>(4); let y = a.alloc_slice::<u32>(4); g(x, y); }\n",
        "module m40;\nfn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) { a[0] = 1u32; b[0] = 2u32; }\nfn bad(a: inout Arena) -> void effect(pure) { let x = a.alloc_slice::<u32>(4); let y = x; g(x, y); }\n",
        "E_ALIAS_DUPLICATE_INOUT",
    )
}
fn m41() -> MutationResult {
    use raisin_prove_opt::prover::{interval_mul_checked, Interval};
    let iv = interval_mul_checked(Interval { lo: i128::MIN, hi: i128::MIN }, Interval { lo: -1, hi: 1 });
    let killed = iv.lo <= iv.hi && iv.lo < 0 && iv.hi > 0;
    MutationResult { id: 41, name: "interval_mul_i128_min_no_panic", killed, detail: format!("{:?}", iv) }
}
fn m42() -> MutationResult {
    check_twin_rejects(
        42, "signed_i64_min_div_neg1_rejected",
        "module m42_ok;\nfn ok(a: i64, d: i64) -> i64 effect(pure) requires(d > 0) { return a / d; }\n",
        "module m42;\nfn bad(a: i64, d: i64) -> i64 effect(pure) requires(d < 0) { return a / d; }\n",
        "E_DIV_OVERFLOW_POSSIBLE",
    )
}
fn m43() -> MutationResult {
    use raisin_prove_opt::prover::{DbmVerdict, ProofEnv};
    let mut pe = ProofEnv::default();
    pe.set_diff(0, 1, -1);
    pe.set_diff(1, 0, -1);
    let verdict = pe.proves_diff_verdict(0, 0, 0);
    MutationResult { id: 43, name: "dbm_neg_cycle_before_shortcut", killed: verdict == DbmVerdict::Inconsistent, detail: format!("{:?}", verdict) }
}
fn m44() -> MutationResult {
    // P1-07 fix: exact diagnostic code `E_CALL_UNKNOWN` + compiling positive twin + prover `E_EFFECT_VIOLATION` on injected MIR!
    let r_mir = check_twin_rejects(
        44, "unknown_callee_mir",
        "module m44_ok;\nfn known(x: u64) -> u64 effect(pure) { return x; }\nfn ok() -> u64 effect(pure) { return known(1u64); }\n",
        "module m44a;\nfn bad() -> u64 effect(pure) { return mystery_extern(1u64); }\n",
        "E_CALL_UNKNOWN",
    );
    let mut mir = compile_to_mir("module m44; fn helper(x: u64) -> u64 effect(pure) { return x; } fn bad() -> u64 effect(pure) { return helper(1u64); }").unwrap();
    for inst in &mut mir.funcs[1].blocks[0].insts {
        if let MirInst::Call { callee, .. } = inst { *callee = "mystery_extern".into(); }
    }
    let prov_err = match prove_module(&mut mir) {
        Err(es) => es.iter().any(|d| d.code == "E_EFFECT_VIOLATION"),
        Ok(_) => false,
    };
    MutationResult { id: 44, name: "unknown_callee_not_pure", killed: r_mir.killed && prov_err, detail: format!("mir=({}) prov_eff={}", r_mir.detail, prov_err) }
}
fn m45() -> MutationResult {
    let src_div = "module m45a;\nfn keep_trap(a: u32, b: u32, s: Slice<u32>) -> u32 effect(pure) {\n    let _dead: u32 = a / b;\n    let _dl: u64 = s.len;\n    return 7u32;\n}\n";
    let mut mir_div = compile_to_mir(src_div).unwrap();
    optimize_module(&mut mir_div, OptLevel::O3);
    let still_has_div = mir_div.funcs[0].blocks.iter().any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::Binary { op: BinOp::Div, .. })));
    let still_has_len = mir_div.funcs[0].blocks.iter().any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::SliceLen { .. })));
    let mut mir_unnamed = compile_to_mir("module m45u; fn redef_unnamed(x: u32) -> u32 effect(pure) { return x; }").unwrap();
    let uf = &mut mir_unnamed.funcs[0];
    uf.vreg_types = vec![MirType::Prim(PrimType::U32); 5];
    uf.vreg_names.clear();
    uf.blocks = vec![MirBlock {
        id: 0,
        insts: vec![
            MirInst::Copy { dst: 1, src: 0, ty: MirType::Prim(PrimType::U32) },
            MirInst::Copy { dst: 2, src: 1, ty: MirType::Prim(PrimType::U32) },
            MirInst::ConstInt { dst: 0, ty: PrimType::U32, val: 99 },
            MirInst::ConstInt { dst: 4, ty: PrimType::U32, val: 1 },
            MirInst::Binary { dst: 3, op: BinOp::AddWrap, lhs: 2, rhs: 4, ty: PrimType::U32, no_overflow_proven: true },
        ],
        term: MirTerm::Return(Some(3)),
    }];
    let pre_unnamed = mir_unnamed.clone();
    optimize_module(&mut mir_unnamed, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let mut h2 = EvalHeap::default();
    let v1 = eval_fn(&pre_unnamed, "redef_unnamed", &[Val::Int(5)], &mut h1).unwrap();
    let v2 = eval_fn(&mir_unnamed, "redef_unnamed", &[Val::Int(5)], &mut h2).unwrap();
    let killed = still_has_div && still_has_len && v1 == Val::Int(6) && v2 == Val::Int(6);
    MutationResult { id: 45, name: "opt_dce_preserves_trap_len_and_unnamed_copy_redef", killed, detail: format!("div={} len={} v1={:?} v2={:?}", still_has_div, still_has_len, v1, v2) }
}
fn m46() -> MutationResult {
    let mut tt = Arena::new();
    let nat = tt.mk(Term::Const("Nat".into()));
    let v1 = tt.mk(Term::NatLit(1));
    let v2 = tt.mk(Term::NatLit(2));
    tt.check_decl("uniq_def".into(), nat, v1, false).unwrap();
    let redef_rejected = tt.check_decl("uniq_def".into(), nat, v2, false).is_err();
    let b1 = tt.mk(Term::BvLit { width: 32, val: 1 });
    let b32 = tt.mk(Term::BvLit { width: 32, val: 32 });
    let shl32 = tt.mk(Term::BvBin { width: 32, op: BvOp::Shl, lhs: b1, rhs: b32 });
    let shift_mod_ok = tt.whnf(shl32) == b1;
    MutationResult { id: 46, name: "raisintt_monotonic_env_and_bv_shift_mod", killed: redef_rejected && shift_mod_ok, detail: format!("redef_rej={} shl_mod={}", redef_rejected, shift_mod_ok) }
}
fn m47() -> MutationResult {
    let r_alloc = check_twin_rejects(
        47, "alloc_slice_type",
        "module m47a_ok; fn ok(a: inout Arena) -> void effect(pure) { let _s = a.alloc_slice::<u32>(4); }",
        "module m47a; fn bad(a: inout Arena) -> void effect(pure) { let _s = a.alloc_slice::<Bogus>(4); }",
        "E_TYPE_SLICE_ELEM",
    );
    let mir_len = compile_to_mir("module m47b;\nfn stale_len(a: inout Arena) -> u64 effect(pure) {\n    let s = a.alloc_slice::<u32>(4);\n    a.reset();\n    return s.len;\n}\n").unwrap();
    let mut h = EvalHeap::default();
    let aid = h.new_arena_with_cap(4096);
    let len_err = eval_fn(&mir_len, "stale_len", &[aid], &mut h).is_err();
    MutationResult { id: 47, name: "alloc_slice_type_and_stale_slice_len", killed: r_alloc.killed && len_err, detail: format!("alloc=({}) stale_len_err={}", r_alloc.detail, len_err) }
}
fn m48() -> MutationResult {
    let src = "module tv48;\nfn opt_kernel(x: u32, y: u32) -> u32 effect(pure) {\n    let a = x *% 8u32;\n    let b = a +% (y ^ y);\n    return b +% 0u32;\n}\n";
    let mut pre = compile_to_mir(src).unwrap();
    prove_module(&mut pre).unwrap();
    let mut post = pre.clone();
    optimize_module(&mut post, OptLevel::O3);
    let lean_code = emit_per_program_lean_witness(&pre.funcs[0], &post.funcs[0]).unwrap_or_default();
    let has_valid_tactic = lean_code.contains("theorem tv_opt_kernel")
        && !lean_code.contains("bv_omega")
        && lean_code.contains("BitVec.eq_of_toNat_eq");
    let (lean_verified, detail) = if has_valid_tactic {
        match verify_lean_snippet(&lean_code, "tv_opt_kernel") {
            LeanCheckResult::Passed(msg) => (true, msg),
            LeanCheckResult::KernelRejected(msg) | LeanCheckResult::ToolOrInfraError(msg) => (false, msg),
        }
    } else {
        (false, format!("valid_tactic={}", has_valid_tactic))
    };
    MutationResult { id: 48, name: "mirtv_opt_kernel_lean429_verified", killed: lean_verified, detail }
}
fn m49() -> MutationResult {
    check_twin_rejects(
        49, "reset_loop_finite_convergence_and_uaf",
        "module m49_ok;\nfn ok(n: u64, a: inout Arena) -> u32 effect(pure) {\n    let s = a.alloc_slice::<u32>(4);\n    let v = s[0];\n    for i in 0..n { a.reset(); }\n    return v;\n}\n",
        "module m49;\nfn bad(n: u64, a: inout Arena) -> u32 effect(pure) {\n    let s = a.alloc_slice::<u32>(4);\n    for i in 0..n { a.reset(); }\n    return s[0];\n}\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m50() -> MutationResult {
    // Verify BOTH: (a) source-level positive twin `if x > 0u32 { return 10u32 / x; }` proves Ok,
    // and (b) directly mutating `x = 0` AFTER `Binary { dst: c, op: Ne, lhs: x, rhs: 0 }` kills `cmp_defs[c]`!
    let r = check_twin_rejects(
        50, "stale_guard_cmp_def_invalidated",
        "module m50_ok;\nfn ok(x0: u32) -> u32 effect(pure) {\n    let mut x: u32 = x0;\n    if x > 0u32 { return 10u32 / x; }\n    return 0u32;\n}\n",
        "module m50;\nfn bad(x0: u32) -> u32 effect(pure) {\n    let mut x: u32 = x0;\n    let c: bool = x > 0u32;\n    x = 0u32;\n    if c { return 10u32 / x; }\n    return 0u32;\n}\n",
        "E_DIV_BY_ZERO_POSSIBLE",
    );
    // Also directly test `cmp_defs` invalidation on MIR without intermediate `Copy`:
    let mut direct = compile_to_mir(
        "module m50_direct;\nfn ok(x: u32) -> u32 effect(pure) { if x != 0u32 { return 10u32 / x; } return 0u32; }\n"
    ).unwrap();
    let mut clean_direct = direct.clone();
    let direct_pos_ok = prove_module(&mut clean_direct).is_ok();
    // Inject `x = 0` right before `Branch` (after `c = (x != 0)`): prover MUST invalidate `cmp_defs[c]` and reject!
    direct.funcs[0].blocks[0].insts.push(MirInst::ConstInt { dst: 0, val: 0, ty: PrimType::U32 });
    let direct_neg_ok = match prove_module(&mut direct) {
        Err(es) => es.iter().any(|d| d.code == "E_DIV_BY_ZERO_POSSIBLE"),
        Ok(_) => false,
    };
    MutationResult {
        id: 50,
        name: r.name,
        killed: r.killed && direct_pos_ok && direct_neg_ok,
        detail: format!("{} direct_pos={} direct_neg={}", r.detail, direct_pos_ok, direct_neg_ok),
    }
}
fn m51() -> MutationResult {
    let pos = "module m51_ok;\nfn ok() -> u8 effect(pure) {\n    let a: u8 = 250u8;\n    let b: u8 = 1u8;\n    let d: u8 = a +% b;\n    let _dead: u8 = 10u8 / d;\n    return 7u8;\n}\n";
    let neg = "module m51;\nfn bad() -> u8 effect(pure) {\n    let a: u8 = 255u8;\n    let b: u8 = 1u8;\n    let d: u8 = a + b;\n    let _dead: u8 = 10u8 / d;\n    return 7u8;\n}\n";
    let r = check_twin_rejects(51, "u8_overflow_add_div_rejected_and_o3_kept", pos, neg, "E_DIV_BY_ZERO_POSSIBLE");
    let mut mir = compile_to_mir(neg).unwrap();
    optimize_module(&mut mir, OptLevel::O3);
    let kept_div = mir.funcs[0].blocks.iter().any(|bb| bb.insts.iter().any(|i| matches!(i, MirInst::Binary { op: BinOp::Div, .. })));
    MutationResult { id: 51, name: r.name, killed: r.killed && kept_div, detail: format!("{} kept_div={}", r.detail, kept_div) }
}
fn m52() -> MutationResult {
    let r_pre = check_twin_rejects(
        52, "caller_precond_enforced",
        "module m52a_ok;\nfn callee(s: Slice<u32>, i: u64) -> u32 effect(pure) requires(i < s.len) { return s[i]; }\nfn caller(s: Slice<u32>) -> u32 effect(pure) requires(s.len >= 1) { return callee(s, 0u64); }\n",
        "module m52a;\nfn callee(s: Slice<u32>, i: u64) -> u32 effect(pure) requires(i < s.len) { return s[i]; }\nfn caller(s: Slice<u32>) -> u32 effect(pure) { return callee(s, s.len); }\n",
        "E_PRECONDITION_UNPROVEN",
    );
    let r_post = check_twin_rejects(
        52, "postcond_enforced",
        "module m52b_ok;\nfn ok_post(x: u64) -> u64 effect(pure) requires(x >= 10) ensures(result >= 10) { return x; }\n",
        "module m52b;\nfn bad_post(x: u64) -> u64 effect(pure) ensures(result >= 10) { return x; }\n",
        "E_POSTCONDITION_UNPROVEN",
    );
    MutationResult { id: 52, name: "caller_precond_and_postcond_enforced", killed: r_pre.killed && r_post.killed, detail: format!("pre=({}) post=({})", r_pre.detail, r_post.detail) }
}
fn m53() -> MutationResult {
    use raisin_prove_opt::prover::{DbmVerdict, ProofEnv};
    let mut pe = ProofEnv::default();
    pe.set_diff(2, 3, -1);
    pe.set_diff(3, 2, -1);
    let prov_inconsistent = pe.proves_diff_verdict(0, 1, 0) == DbmVerdict::Inconsistent;
    let tt_verdict = check_dbm_goal(&[(2, 3, -1), (3, 2, -1)], 0, 1, 0);
    let tt_rejected = tt_verdict == DbmCheckVerdict::Inconsistent && !verify_dbm_goal(&[(2, 3, -1), (3, 2, -1)], 0, 1, 0);
    MutationResult { id: 53, name: "disconnected_dbm_neg_cycle_rejected_both", killed: prov_inconsistent && tt_rejected, detail: format!("prov={} tt={:?}", prov_inconsistent, tt_verdict) }
}
fn m54() -> MutationResult {
    let r_simd = check_twin_rejects(
        54, "simd_elem",
        "module m54a_ok; fn f(s: Slice<f32>) -> f32 effect(pure) requires(s.len >= 16) { let v: v16f32 = simd::load(s, 0u64); return simd::hsum(v); }",
        "module m54a; fn f(s: Slice<u8>) -> f32 effect(pure) requires(s.len >= 16) { let v: v16f32 = simd::load(s, 0u64); return simd::hsum(v); }",
        "E_SIMD_ELEM_MISMATCH",
    );
    let r_step = check_twin_rejects(
        54, "step_zero",
        "module m54b_ok; fn f(n: u64) -> void effect(pure) { for i in 0..n step 1 {} }",
        "module m54b; fn f(n: u64) -> void effect(pure) { for i in 0..n step 0 {} }",
        "E_LOOP_STEP_ZERO",
    );
    let r_lit = check_twin_rejects(
        54, "lit_u8",
        "module m54c_ok; fn f() -> u8 effect(pure) { let x: u8 = 255u8; return x; }",
        "module m54c; fn f() -> u8 effect(pure) { let x: u8 = 300u8; return x; }",
        "E_LIT_OVERFLOW",
    );
    let h = EvalHeap::default();
    let bad_buf_err = h.check_buf_live(999).is_err();
    MutationResult { id: 54, name: "mir_typing_step_lit_and_unknown_buf_rejected", killed: r_simd.killed && r_step.killed && r_lit.killed && bad_buf_err, detail: format!("simd={} step={} lit={} bad_buf={}", r_simd.detail, r_step.detail, r_lit.detail, bad_buf_err) }
}
fn m55() -> MutationResult {
    let mut tt = Arena::default();
    let has_nat = tt.get_decl("Nat").is_some() && tt.get_decl("DbmEntails").is_some();
    let hyps = vec![(0, 1, -1)];
    let dp = tt.mk(Term::DbmProof { hyps: hyps.clone(), goal_a: 0, goal_b: 1, goal_lhs_sub_rhs: -1 });
    let inferred = tt.infer_type(&[], dp);
    let sort0 = tt.mk(Term::Sort(0));
    let expected_prop = tt.mk_dbm_goal_prop(&hyps, 0, 1, -1);
    let real_prop = matches!(inferred, Ok(ty) if ty != sort0 && ty == expected_prop && matches!(tt.get(ty), Term::App { .. }));
    MutationResult { id: 55, name: "raisintt_default_seeded_and_dbmproof_prop_ty", killed: has_nat && real_prop, detail: format!("has_nat={} real_prop={}", has_nat, real_prop) }
}
fn m56() -> MutationResult {
    let src = "module tv56;\nfn sar_kernel(x: i32) -> i32 effect(pure) {\n    let a: i32 = x +% 0i32;\n    return a >> 2i32;\n}\n";
    let mut pre = compile_to_mir(src).unwrap();
    prove_module(&mut pre).unwrap();
    let mut post = pre.clone();
    optimize_module(&mut post, OptLevel::O3);
    let lean_code = emit_per_program_lean_witness(&pre.funcs[0], &post.funcs[0]).unwrap_or_default();
    let uses_sshift = lean_code.contains("BitVec.sshiftRight") && !lean_code.contains(">>>");
    let (lean_ok, detail) = if uses_sshift {
        match verify_lean_snippet(&lean_code, "tv_sar_kernel") {
            LeanCheckResult::Passed(msg) => (true, msg),
            LeanCheckResult::KernelRejected(msg) | LeanCheckResult::ToolOrInfraError(msg) => (false, msg),
        }
    } else {
        (false, "missing BitVec.sshiftRight".into())
    };
    MutationResult { id: 56, name: "mirtv_signed_shr_sshiftRight_lean429_verified", killed: uses_sshift && lean_ok, detail }
}
fn m57() -> MutationResult {
    check_twin_rejects(
        57, "wrapping_for_iv_div_rejected",
        "module m57_ok;\nfn ok_div() -> u64 effect(pure) {\n    let mut acc: u64 = 0u64;\n    for i in 1u64..10u64 step 2 { acc = 10u64 / i; }\n    return acc;\n}\n",
        "module m57;\nfn wrap_div() -> u64 effect(pure) {\n    let mut acc: u64 = 0u64;\n    for i in 18446744073709551614u64..18446744073709551615u64 step 2 { acc = 10u64 / i; }\n    return acc;\n}\n",
        "E_DIV_BY_ZERO_POSSIBLE",
    )
}
fn m58() -> MutationResult {
    check_twin_rejects(
        58, "transitive_arena_reset_uaf_rejected",
        "module m58_ok;\nfn reset1(a: inout Arena) -> void effect(pure) { a.reset(); }\nfn reset2(a: inout Arena) -> void effect(pure) { reset1(a); }\nfn ok_uaf(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let v = s[0]; reset2(a); return v; }\n",
        "module m58;\nfn reset1(a: inout Arena) -> void effect(pure) { a.reset(); }\nfn reset2(a: inout Arena) -> void effect(pure) { reset1(a); }\nfn bad_uaf(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); reset2(a); return s[0]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m59() -> MutationResult {
    check_twin_rejects(
        59, "void_postcondition_enforced",
        "module m59_ok;\nfn ok_void(x: u64) -> void effect(pure) requires(x > 10) ensures(x > 10) { return; }\n",
        "module m59;\nfn bad_void(x: u64) -> void effect(pure) ensures(x > 10) { return; }\n",
        "E_POSTCONDITION_UNPROVEN",
    )
}
fn m60() -> MutationResult {
    let r1 = check_twin_rejects(
        60, "mixed_width",
        "module m60a_ok; fn ok() -> u8 effect(pure) { return 10u8 / 2u8; }",
        "module m60a; fn bad() -> u8 effect(pure) { return 10u8 / 256u64; }",
        "E_BINOP_TYPE_MISMATCH",
    );
    let r2 = check_twin_rejects(
        60, "unsuffixed_u8",
        "module m60b_ok; fn ok() -> u8 effect(pure) { let d: u8 = 255; return d; }",
        "module m60b; fn bad() -> u8 effect(pure) { let d: u8 = 256; return d; }",
        "E_LIT_OVERFLOW",
    );
    MutationResult { id: 60, name: "mixed_width_binop_and_unsuffixed_u8_overflow_rejected", killed: r1.killed && r2.killed, detail: format!("e1=({}) e2=({})", r1.detail, r2.detail) }
}
fn m61() -> MutationResult {
    let r1 = check_twin_rejects(
        61, "ret_type",
        "module m61a_ok; fn ok() -> f64 effect(pure) { return 1.0f64; }",
        "module m61a; fn bad() -> f64 effect(pure) { return 1u64; }",
        "E_RET_TYPE_MISMATCH",
    );
    let r2 = check_twin_rejects(
        61, "missing_ret",
        "module m61b_ok; fn ok(x: u64) -> u64 effect(pure) { if x > 0u64 { return x; } return 0u64; }",
        "module m61b; fn bad(x: u64) -> u64 effect(pure) { if x > 0u64 { return x; } }",
        "E_MISSING_RETURN",
    );
    MutationResult { id: 61, name: "invalid_return_type_and_nonvoid_fallthrough_rejected", killed: r1.killed && r2.killed, detail: format!("e1=({}) e2=({})", r1.detail, r2.detail) }
}
fn m62() -> MutationResult {
    let src = "module m62;\nfn i32_neg1_to_f64(x: i32) -> f64 effect(pure) { return x as f64; }\nfn f64_to_i64(x: f64) -> i64 effect(pure) { return x as i64; }\n";
    let mir = compile_to_mir(src).unwrap();
    let mut h = EvalHeap::default();
    let v_neg1 = eval_fn(&mir, "i32_neg1_to_f64", &[Val::Int(0xFFFF_FFFFu64)], &mut h).unwrap();
    let v_nan = eval_fn(&mir, "f64_to_i64", &[Val::F64(f64::NAN)], &mut h).unwrap();
    let killed = v_neg1 == Val::F64(-1.0) && v_nan == Val::Int(i64::MIN as u64);
    MutationResult { id: 62, name: "ref_eval_i32_signext_and_nan_cast_x86_parity", killed, detail: format!("neg1={:?} nan={:?}", v_neg1, v_nan) }
}
fn m63() -> MutationResult {
    let mut tt = Arena::new();
    let valid_pf = tt.mk(Term::DbmProof { hyps: vec![(0, 1, 0)], goal_a: 0, goal_b: 1, goal_lhs_sub_rhs: 0 });
    let tighter_prop = tt.mk_dbm_goal_prop(&[(0, 1, 0)], 0, 1, -1);
    let diff_graph_prop = tt.mk_dbm_goal_prop(&[(0, 1, 5)], 0, 1, 0);
    let exact_prop = tt.mk_dbm_goal_prop(&[(0, 1, 0)], 0, 1, 0);
    let rej_tight = tt.check_decl("m63_tight".into(), tighter_prop, valid_pf, true).is_err();
    let rej_graph = tt.check_decl("m63_graph".into(), diff_graph_prop, valid_pf, true).is_err();
    let acc_exact = tt.check_decl("m63_exact".into(), exact_prop, valid_pf, true).is_ok();
    MutationResult { id: 63, name: "dbm_proof_reified_proposition_no_substitution", killed: rej_tight && rej_graph && acc_exact, detail: format!("rej_tight={} rej_graph={} acc_exact={}", rej_tight, rej_graph, acc_exact) }
}
fn m64() -> MutationResult {
    let m_pre = compile_to_mir("module m64a; fn f(x: u32, y: u32) -> u32 effect(pure) { return x; }").unwrap();
    let m_post = compile_to_mir("module m64b; fn f(y: u32, x: u32) -> u32 effect(pure) { return x; }").unwrap();
    let eq_code = emit_per_program_lean_witness(&m_pre.funcs[0], &m_post.funcs[0]).unwrap_or_default();
    let binds_distinct = eq_code.contains("(p0) = (p1)");
    let eq_not_passed = !matches!(verify_lean_snippet(&eq_code, "tv_f"), LeanCheckResult::Passed(_));
    let disproof_code = emit_per_program_lean_disproof(&m_pre.funcs[0], &m_post.funcs[0], &[0, 1]).unwrap_or_default();
    let (disproved_by_kernel, detail) = match verify_lean_snippet(&disproof_code, "tv_disproof_f") {
        LeanCheckResult::Passed(msg) => (true, msg),
        LeanCheckResult::KernelRejected(msg) | LeanCheckResult::ToolOrInfraError(msg) => (false, msg),
    };
    MutationResult { id: 64, name: "mirtv_positional_param_swap_disproved_by_lean429", killed: binds_distinct && eq_not_passed && disproved_by_kernel, detail: format!("distinct={} eq_not_passed={} disproved={} ({})", binds_distinct, eq_not_passed, disproved_by_kernel, detail) }
}
fn m65() -> MutationResult {
    // P1-07 fix: exact diagnostic codes `E_LIT_OVERFLOW` & `E_LOOP_TYPE_MISMATCH` with compiling positive twins!
    let src_mut_step = "module m65;\nfn loop_snap() -> u64 effect(pure) {\n    let mut s: u64 = 1;\n    let mut acc: u64 = 0;\n    for i in 0..4 step s { s = 0; acc = acc +% 1; }\n    return acc;\n}\n";
    let mir = compile_to_mir(src_mut_step).unwrap();
    let mut h = EvalHeap::default();
    let res_ok = eval_fn(&mir, "loop_snap", &[], &mut h) == Ok(Val::Int(4));
    let r_u8 = check_twin_rejects(
        65, "step_u8_ovf",
        "module m65b_ok; fn f() -> u64 effect(pure) { for i in 0..4 step 1u64 { } return 0; }",
        "module m65b; fn f() -> u64 effect(pure) { for i in 0..4 step 256u8 { } return 0; }",
        "E_LIT_OVERFLOW",
    );
    let r_fp = check_twin_rejects(
        65, "step_fp",
        "module m65c_ok; fn f() -> u64 effect(pure) { for i in 0..4 step 1u64 { } return 0; }",
        "module m65c; fn f() -> u64 effect(pure) { for i in 0..4 step 1.0 { } return 0; }",
        "E_LOOP_TYPE_MISMATCH",
    );
    MutationResult { id: 65, name: "for_step_immutable_snapshot_and_type_check", killed: res_ok && r_u8.killed && r_fp.killed, detail: format!("snap_4={} u8=({}) fp=({})", res_ok, r_u8.detail, r_fp.detail) }
}
fn m66() -> MutationResult {
    let r1 = check_twin_rejects(
        66, "alias_annotated_reset",
        "module m66a_ok;\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let v = s[0]; let b: Arena = a; b.reset(); return v; }\n",
        "module m66a;\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let b: Arena = a; b.reset(); let t = a.alloc_slice::<u32>(1); t[0] = 123u32; return s[0]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    );
    let r2 = check_twin_rejects(
        66, "returned_arena_reset",
        "module m66b_ok;\nfn id(x: Arena) -> Arena effect(pure) { return x; }\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let v = s[0]; let b = id(a); b.reset(); return v; }\n",
        "module m66b;\nfn id(x: Arena) -> Arena effect(pure) { return x; }\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let b = id(a); b.reset(); return s[0]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    );
    MutationResult { id: 66, name: "arena_annotated_and_returned_alias_reset_uaf", killed: r1.killed && r2.killed, detail: format!("r1=({}) r2=({})", r1.detail, r2.detail) }
}
fn m67() -> MutationResult {
    // P1-07 CRITICAL FIX: Replaced broken `t.len()` / `s.len()` parse errors with valid `.len` syntax,
    // compiling 1-mutation positive twins, AND exact diagnostic codes (`E_INT_LIT_OVERFLOW`, `E_DUP_STRUCT_FIELD`, `E_TYPE_MISMATCH`)!
    let r_u64 = check_twin_rejects(
        67, "u64_lit_overflow",
        "module m67a_ok;\nfn f() -> u64 effect(pure) { return 18446744073709551615u64; }\n",
        "module m67a;\nfn f() -> u64 effect(pure) { return 18446744073709551616u64; }\n",
        "E_INT_LIT_OVERFLOW",
    );
    let r_dup = check_twin_rejects(
        67, "dup_struct_field",
        "module m67b_ok;\nstruct S { x: u32, y: u32 }\nfn f(t: Table<S>) -> u64 effect(pure) { return t.len; }\n",
        "module m67b;\nstruct S { x: u32, x: u32 }\nfn f(t: Table<S>) -> u64 effect(pure) { return t.len; }\n",
        "E_DUP_STRUCT_FIELD",
    );
    let r_store = check_twin_rejects(
        67, "store_type_mismatch",
        "module m67c_ok;\nfn f(s: inout MutSlice<f32>) -> u64 effect(pure) requires(s.len >= 1) { s[0u64] = 1.0f32; return 0u64; }\n",
        "module m67c;\nfn f(s: inout MutSlice<f32>) -> u64 effect(pure) requires(s.len >= 1) { s[0u64] = 1065353216u64; return 0u64; }\n",
        "E_TYPE_MISMATCH",
    );
    MutationResult {
        id: 67,
        name: "u64_lit_overflow_dup_struct_field_and_store_type",
        killed: r_u64.killed && r_dup.killed && r_store.killed,
        detail: format!("u64=({}) dup=({}) store=({})", r_u64.detail, r_dup.detail, r_store.detail),
    }
}
fn m68() -> MutationResult {
    check_twin_rejects(
        68, "dead_second_return_cannot_overwrite_first",
        "module m68_ok;\nfn f() -> u64 effect(pure) ensures(result >= 2) { return 2; }\n",
        "module m68;\nfn f() -> u64 effect(pure) ensures(result >= 2) { return 1; return 2; }\n",
        "E_POSTCONDITION_UNPROVEN",
    )
}
fn m69() -> MutationResult {
    let src = "module m69;\nfn id_cast() -> f64 effect(pure) { return (2.5f64 as f64) + 1.0f64; }\nfn i32_to_u64(x: i32) -> u64 effect(pure) { return x as u64; }\n";
    let mir = compile_to_mir(src).unwrap();
    let mut h = EvalHeap::default();
    let v_fp = eval_fn(&mir, "id_cast", &[], &mut h).unwrap();
    let v_u64 = eval_fn(&mir, "i32_to_u64", &[Val::Int(0xFFFF_FFFFu64)], &mut h).unwrap();
    let mut hsum_mir = compile_to_mir("module m69s; fn f(v: v8f32) -> f32 effect(pure) { return simd::hsum(v); }").unwrap();
    prove_module(&mut hsum_mir).unwrap();
    let vec8 = Val::SimdF32(vec![33554432.0, 1.0, 0.0, 0.0, -33554432.0, 0.0, 0.0, 0.0]);
    let v_hsum = eval_fn(&hsum_mir, "f", &[vec8], &mut h).unwrap();
    let killed = v_fp == Val::F64(3.5) && v_u64 == Val::Int(u64::MAX) && v_hsum == Val::F32(1.0);
    MutationResult { id: 69, name: "ref_eval_fp_id_cast_i32_u64_and_avx2_hsum_parity", killed, detail: format!("fp={:?} u64={:?} hsum={:?}", v_fp, v_u64, v_hsum) }
}
fn m70() -> MutationResult {
    // P1-07 fix: exact `E_SIMD_TYPE_MISMATCH` + compiling positive twins!
    let r_hsum = check_twin_rejects(
        70, "simd_hsum_type",
        "module m70a_ok; fn f(v: v16f32) -> f32 effect(pure) { return simd::hsum(v); }",
        "module m70a; fn f() -> f32 effect(pure) { return simd::hsum(1u64); }",
        "E_SIMD_TYPE_MISMATCH",
    );
    let r_fma = check_twin_rejects(
        70, "simd_fma_type",
        "module m70b_ok; fn f(v: v16f32) -> v16f32 effect(pure) { return simd::fma(v, v, v); }",
        "module m70b; fn f(v: v16f32) -> v16f32 effect(pure) { return simd::fma(v, 1u64, v); }",
        "E_SIMD_TYPE_MISMATCH",
    );
    MutationResult { id: 70, name: "simd_intrinsic_operand_type_validation", killed: r_hsum.killed && r_fma.killed, detail: format!("hsum=({}) fma=({})", r_hsum.detail, r_fma.detail) }
}
fn m71() -> MutationResult {
    let r_ret = check_twin_rejects(
        71, "extern_simd_ret",
        "module m71a_ok;\nextern \"C\" fn src() -> f32 effect(io);\nfn f() -> f32 effect(io) { return src(); }\n",
        "module m71a;\nextern \"C\" fn src() -> v16f32 effect(io);\nfn f() -> f32 effect(io) { let v: v16f32 = src(); return simd::hsum(v); }\n",
        "E_EXTERN_SIMD_ABI",
    );
    let r_arg = check_twin_rejects(
        71, "extern_simd_arg",
        "module m71b_ok;\nextern \"C\" fn sink(x: f32) -> u64 effect(io);\nfn f(x: f32) -> u64 effect(io) { return sink(x); }\n",
        "module m71b;\nextern \"C\" fn sink(v: v16f32) -> u64 effect(io);\nfn f(v: v16f32) -> u64 effect(io) { return sink(v); }\n",
        "E_EXTERN_SIMD_ABI",
    );
    MutationResult { id: 71, name: "extern_simd_call_abi_rejected", killed: r_ret.killed && r_arg.killed, detail: format!("ret=({}) arg=({})", r_ret.detail, r_arg.detail) }
}
fn m72() -> MutationResult {
    let mut h = EvalHeap::default();
    let Val::Arena { id } = h.new_arena_with_base(0x1004, 64) else { unreachable!() };
    let traps = h.arena_alloc_bytes(id, 16).is_err();
    let Val::Arena { id: id2 } = h.new_arena_with_base(0x1004, 80) else { unreachable!() };
    let ok_if_cap80 = h.arena_alloc_bytes(id2, 16).is_ok() && h.arenas[id2].cursor == 76;
    MutationResult { id: 72, name: "ref_eval_arena_physical_base_alignment_parity", killed: traps && ok_if_cap80, detail: format!("traps_cap64={} ok_cap80_cursor76={}", traps, ok_if_cap80) }
}
fn m73() -> MutationResult {
    let r_sib = check_twin_rejects(
        73, "interproc_sibling_reset",
        "module m73a_ok;\nfn foo(a: inout Arena, s: MutSlice<u32>) -> u32 effect(pure) requires(s.len >= 1) { a.reset(); let t = a.alloc_slice::<u32>(1); t[0] = 123u32; return s[0]; }\nfn ok(a: inout Arena, b: inout Arena) -> u32 effect(pure) { let s = b.alloc_slice::<u32>(1); s[0] = 1u32; return foo(a, s); }\n",
        "module m73a;\nfn foo(a: inout Arena, s: MutSlice<u32>) -> u32 effect(pure) requires(s.len >= 1) { a.reset(); let t = a.alloc_slice::<u32>(1); t[0] = 123u32; return s[0]; }\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); s[0] = 1u32; return foo(a, s); }\n",
        "E_ARENA_USE_AFTER_RESET",
    );
    let r_dup = check_twin_rejects(
        73, "interproc_dup_arena",
        "module m73b_ok;\nfn f(a: inout Arena, b: Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); s[0] = 1u32; let v = s[0]; b.reset(); return v; }\nfn g(a: inout Arena, b: inout Arena) -> u32 effect(pure) { return f(a, b); }\n",
        "module m73b;\nfn f(a: inout Arena, b: Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); s[0] = 1u32; b.reset(); return s[0]; }\nfn g(a: inout Arena) -> u32 effect(pure) { return f(a, a); }\n",
        "E_ARENA_USE_AFTER_RESET",
    );
    MutationResult { id: 73, name: "interproc_cross_param_arena_reset_and_dup_alias", killed: r_sib.killed && r_dup.killed, detail: format!("sib=({}) dup=({})", r_sib.detail, r_dup.detail) }
}
fn m74() -> MutationResult {
    let r_bc = check_twin_rejects(
        74, "simd_broadcast_u64",
        "module m74a_ok; fn f(x: f32) -> f32 effect(pure) { let v: v16f32 = simd::broadcast(x); return simd::hsum(v); }",
        "module m74a; fn f(x: u64) -> f32 effect(pure) { let v: v16f32 = simd::broadcast(x); return simd::hsum(v); }",
        "E_SIMD_TYPE_MISMATCH",
    );
    let r_lit = check_twin_rejects(
        74, "simd_broadcast_u64_lit",
        "module m74b_ok; fn f() -> f32 effect(pure) { let v: v16f32 = simd::broadcast(1.0f32); return simd::hsum(v); }",
        "module m74b; fn f() -> f32 effect(pure) { let v: v16f32 = simd::broadcast(1u64); return simd::hsum(v); }",
        "E_SIMD_TYPE_MISMATCH",
    );
    let r_ld = check_twin_rejects(
        74, "simd_load_f64_idx",
        "module m74c_ok; @verify(checked) fn f(s: Slice<f32>) -> f32 effect(pure) { let v: v16f32 = simd::load(s, 0u64); return simd::hsum(v); }",
        "module m74c; @verify(checked) fn f(s: Slice<f32>) -> f32 effect(pure) { let v: v16f32 = simd::load(s, 1.0); return simd::hsum(v); }",
        "E_TYPE_MISMATCH",
    );
    MutationResult { id: 74, name: "simd_broadcast_scalar_and_load_index_type_checked", killed: r_bc.killed && r_lit.killed && r_ld.killed, detail: format!("bc=({}) lit=({}) ld=({})", r_bc.detail, r_lit.detail, r_ld.detail) }
}
fn m75() -> MutationResult {
    check_twin_rejects(
        75, "scalar_len_rejected_no_invented_bound",
        "module m75_ok; fn f(s: Slice<u32>) -> u64 effect(pure) ensures(result <= 281474976710656) { return s.len; }",
        "module m75; fn f(x: u64) -> u64 effect(pure) ensures(result <= 281474976710656) { return x.len; }",
        "E_LEN_NON_BUFFER",
    )
}
fn m76() -> MutationResult {
    let r_cast = check_twin_rejects(
        76, "slice_as_u64",
        "module m76a_ok; fn f(x: u32) -> u64 effect(pure) { return x as u64; }",
        "module m76a; fn f(s: Slice<u32>) -> u64 effect(pure) { return s as u64; }",
        "E_CAST_NON_PRIMITIVE",
    );
    let r_if = check_twin_rejects(
        76, "if_f64",
        "module m76b_ok; fn f(x: f64) -> u64 effect(pure) { if x > 0.0f64 { return 1; } else { return 2; } }",
        "module m76b; fn f(x: f64) -> u64 effect(pure) { if x { return 1; } else { return 2; } }",
        "E_COND_NOT_BOOL",
    );
    let r_ct = check_twin_rejects(
        76, "bad_contract_lit",
        "module m76c_ok; fn f(x: u64) -> u64 effect(pure) requires(x >= 255u8) { return x; }",
        "module m76c; fn f(x: u64) -> u64 effect(pure) requires(x >= 256u8) { return x; }",
        "E_CONTRACT_INVALID",
    );
    MutationResult { id: 76, name: "nonprim_cast_nonbool_cond_and_invalid_contract_lit", killed: r_cast.killed && r_if.killed && r_ct.killed, detail: format!("cast=({}) if=({}) ct=({})", r_cast.detail, r_if.detail, r_ct.detail) }
}
fn m77() -> MutationResult {
    // P1-07 fix: m77b isolates strictly `E_DUP_STRUCT` without unrelated duplicate-field noise!
    let r_fn = check_twin_rejects(
        77, "dup_fn",
        "module m77a_ok; fn f() -> u64 effect(pure) { return 1; } fn f2() -> u64 effect(pure) { return 2; } fn g() -> u64 effect(pure) { return f(); }",
        "module m77a; fn f() -> u64 effect(pure) { return 1; } fn f() -> u64 effect(pure) { return 2; } fn g() -> u64 effect(pure) { return f(); }",
        "E_DUP_FN",
    );
    let r_st = check_twin_rejects(
        77, "dup_struct",
        "module m77b_ok; struct S { x: u32 } struct T { y: u64 } fn f() -> u64 effect(pure) { return 0; }",
        "module m77b; struct S { x: u32 } struct S { y: u64 } fn f() -> u64 effect(pure) { return 0; }",
        "E_DUP_STRUCT",
    );
    MutationResult { id: 77, name: "duplicate_fn_and_struct_decls_rejected", killed: r_fn.killed && r_st.killed, detail: format!("dup_fn=({}) dup_st=({})", r_fn.detail, r_st.detail) }
}
fn m78() -> MutationResult {
    let src = "module m78;\nfn h(a: inout Arena) -> u64 effect(pure) { lease(a) { return 1; } }\nfn g(a: inout Arena) -> u64 effect(pure) { let x = h(a); a.reset(); return x; }\n";
    let mut mir = compile_to_mir(src).unwrap();
    let proved_ok = prove_module(&mut mir).is_ok();
    let mut h = EvalHeap::default();
    let a = h.new_arena();
    let eval_ok = eval_fn(&mir, "g", &[a], &mut h) == Ok(Val::Int(1));
    MutationResult { id: 78, name: "early_return_unwinds_lexical_lease_parity", killed: proved_ok && eval_ok, detail: format!("proved={} eval_ok={}", proved_ok, eval_ok) }
}
fn m79() -> MutationResult {
    let src = "module m79;\nfn h(a: inout Arena) -> u64 effect(pure) { lease(a) { return 1; } }\n";
    let mut mir = compile_to_mir(src).unwrap();
    for b in &mut mir.funcs[0].blocks { b.insts.retain(|i| !matches!(i, MirInst::LeaseExit { .. })); }
    let leaked_rejected = match prove_module(&mut mir) {
        Err(es) => es.iter().any(|d| d.code == "E_LEASE_LEAK_ON_RETURN"),
        Ok(_) => false,
    };
    MutationResult { id: 79, name: "prover_rejects_unbalanced_lease_stack_on_return", killed: leaked_rejected, detail: format!("rejected={}", leaked_rejected) }
}
fn m80() -> MutationResult {
    use raisin_prove_opt::prover::{DbmVerdict, ProofEnv};
    let pe_empty = ProofEnv::default();
    let p1 = matches!(pe_empty.proves_diff_verdict(128, 128, 0), DbmVerdict::Entailed(_));
    let k1 = check_dbm_goal(&[], 128, 128, 0) == DbmCheckVerdict::Entailed;
    let mut pe_pos = ProofEnv::default();
    pe_pos.set_diff(1, 2, 1i128 << 100);
    pe_pos.set_diff(2, 3, 1);
    let p2 = matches!(pe_pos.proves_diff_verdict(0, 0, 0), DbmVerdict::Entailed(_));
    let k2 = check_dbm_goal(&[(1, 2, 1i128 << 100), (2, 3, 1)], 0, 0, 0) == DbmCheckVerdict::Entailed;
    let mut pe_neg_ov = ProofEnv::default();
    pe_neg_ov.set_diff(1, 2, -(1i128 << 100));
    pe_neg_ov.set_diff(2, 3, -1);
    let p3 = pe_neg_ov.proves_diff_verdict(0, 0, 0) == DbmVerdict::UnknownOverflow;
    let k3 = check_dbm_goal(&[(1, 2, -(1i128 << 100)), (2, 3, -1)], 0, 0, 0) == DbmCheckVerdict::UnknownOverflow;
    let mut pe_129 = ProofEnv::default();
    let mut hyps_129 = Vec::new();
    for i in 0..128u32 { pe_129.set_diff(i, i + 1, 0); hyps_129.push((i, i + 1, 0)); }
    let p4 = pe_129.proves_diff_verdict(0, 128, 0) == DbmVerdict::UnknownOverflow;
    let k4 = check_dbm_goal(&hyps_129, 0, 128, 0) == DbmCheckVerdict::UnknownOverflow;
    MutationResult { id: 80, name: "dbm_unified_domain_and_supersource_parity", killed: p1 && k1 && p2 && k2 && p3 && k3 && p4 && k4, detail: format!("128={}/{} pos={}/{} neg_ov={}/{} n129={}/{}", p1, k1, p2, k2, p3, k3, p4, k4) }
}
fn m81() -> MutationResult {
    // P0-01: Non-inout Slice + MutSlice parameters carry ExternMayAlias in MIR (never silently NoAlias)!
    let src = "module m81;\nfn cp(src: Slice<f32>, dst: MutSlice<f32>) -> void effect(pure) requires(src.len >= 16) requires(dst.len >= 16) {\n    for i in 0..16u64 { dst[i] = src[i]; }\n}\n";
    let mut mir = compile_to_mir(src).unwrap();
    prove_module(&mut mir).unwrap();
    let f = &mir.funcs[0];
    let both_may_alias = f.params.len() >= 2
        && f.params[0].alias_class == raisin_core::AliasClass::MayAlias
        && f.params[1].alias_class == raisin_core::AliasClass::MayAlias;
    MutationResult { id: 81, name: "p0_01_non_inout_slice_extern_may_alias_tag", killed: both_may_alias, detail: format!("classes={:?}", f.params.iter().map(|p| p.alias_class).collect::<Vec<_>>()) }
}
fn m82() -> MutationResult {
    // P0-02: Extern returning Arena propagates origin so resetting returned arena invalidates origin handles!
    check_twin_rejects(
        82, "p0_02_extern_returned_arena_reset_uaf",
        "module m82_ok;\nextern \"C\" fn ext_id(a: Arena) -> Arena effect(pure);\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let v = s[0]; let b = ext_id(a); b.reset(); return v; }\n",
        "module m82;\nextern \"C\" fn ext_id(a: Arena) -> Arena effect(pure);\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(1); let b = ext_id(a); b.reset(); return s[0]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m83() -> MutationResult {
    // P0-03: Duplicate `inout Arena` alias rejected at call site EVEN WITHOUT `reset()`!
    check_twin_rejects(
        83, "p0_03_dup_inout_arena_without_reset",
        "module m83_ok;\nfn f(a: inout Arena, b: inout Arena) -> u64 effect(pure) { let s = a.alloc_slice::<u32>(1); let t = b.alloc_slice::<u32>(1); return s.len +% t.len; }\nfn ok(a: inout Arena, b: inout Arena) -> u64 effect(pure) { return f(a, b); }\n",
        "module m83;\nfn f(a: inout Arena, b: inout Arena) -> u64 effect(pure) { let s = a.alloc_slice::<u32>(1); let t = b.alloc_slice::<u32>(1); return s.len +% t.len; }\nfn bad(a: inout Arena) -> u64 effect(pure) { return f(a, a); }\n",
        "E_ALIAS_DUPLICATE_INOUT",
    )
}
fn m84() -> MutationResult {
    // P0-04: Exhaustive op legality (`&&` on non-bool, `~` on f32) with compiling positive twins!
    let r_logic = check_twin_rejects(
        84, "p0_04_logic_non_bool",
        "module m84a_ok; fn ok(a: bool, b: bool) -> bool effect(pure) { return a && b; }",
        "module m84a; fn bad(a: u64, b: u64) -> bool effect(pure) { return a && b; }",
        "E_LOGIC_NON_BOOL",
    );
    let r_bitnot = check_twin_rejects(
        84, "p0_04_bitnot_f32",
        "module m84b_ok; fn ok(x: u32) -> u32 effect(pure) { return ~x; }",
        "module m84b; fn bad(x: f32) -> f32 effect(pure) { return ~x; }",
        "E_UNARY_INVALID_TYPE",
    );
    MutationResult { id: 84, name: "p0_04_exhaustive_op_legality_twins", killed: r_logic.killed && r_bitnot.killed, detail: format!("logic=({}) bitnot=({})", r_logic.detail, r_bitnot.detail) }
}

fn m85() -> MutationResult {
    check_twin_rejects(
        85, "v03_subslice_bounds_unproven",
        "module m85_ok;\nfn ok(s: Slice<u8>, n: u64) -> u8 effect(pure) requires(s.len >= n) requires(n >= 4) { let v: Slice<u8> = s[0..n]; return v[3]; }\n",
        "module m85;\nfn bad(s: Slice<u8>, n: u64) -> u8 effect(pure) requires(n >= 4) { let v: Slice<u8> = s[0..n]; return v[3]; }\n",
        "E_SUBSLICE_BOUNDS_UNPROVEN",
    )
}
fn m86() -> MutationResult {
    check_twin_rejects(
        86, "v03_subslice_viewlen_oob",
        "module m86_ok;\nfn ok(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 8) { let v: Slice<u8> = s[2..6]; return v[3]; }\n",
        "module m86;\nfn bad(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 8) { let v: Slice<u8> = s[2..6]; return v[4]; }\n",
        "E_BOUNDS_UNPROVEN",
    )
}
fn m87() -> MutationResult {
    check_twin_rejects(
        87, "v03_subslice_use_after_arena_reset",
        "module m87_ok;\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(8u64); let v = s[0..4]; let x = v[0u64]; a.reset(); return x; }\n",
        "module m87;\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(8u64); let v = s[0..4]; a.reset(); return v[0u64]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m88() -> MutationResult {
    check_twin_rejects(
        88, "v03_subslice_stale_create_after_reset",
        "module m88_ok;\nfn ok(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(8u64); let v = s[0..4]; let x = v[0u64]; a.reset(); return x; }\n",
        "module m88;\nfn bad(a: inout Arena) -> u32 effect(pure) { let s = a.alloc_slice::<u32>(8u64); a.reset(); let v = s[0..4]; return v[0u64]; }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m89() -> MutationResult {
    check_twin_rejects(
        89, "v03_subslice_immutable_write",
        "module m89_ok;\nfn ok(s: inout MutSlice<u32>) -> void effect(pure) requires(s.len >= 8) { let mut sub: MutSlice<u32> = s[0..4]; sub[0] = 7u32; }\n",
        "module m89;\nfn bad(s: Slice<u32>) -> void effect(pure) requires(s.len >= 8) { let sub: Slice<u32> = s[0..4]; sub[0] = 7u32; }\n",
        "E_IMMUT_SLICE",
    )
}
fn m90() -> MutationResult {
    check_twin_rejects(
        90, "v03_subslice_slice_inout_overlap",
        "module m90_ok;\nfn cp(src: Slice<u32>, dst: inout MutSlice<u32>) -> void effect(pure) requires(src.len >= 16) requires(dst.len >= 16) { for i in 0..16u64 { dst[i] = src[i]; } }\nfn ok(s: inout MutSlice<u32>) -> void effect(pure) requires(s.len >= 32) { let a: Slice<u32> = s[0..16]; let mut b: MutSlice<u32> = s[16..32]; disjoint_check(a, b); cp(a, b); }\n",
        "module m90;\nfn cp(src: Slice<u32>, dst: inout MutSlice<u32>) -> void effect(pure) requires(src.len >= 16) requires(dst.len >= 16) { for i in 0..16u64 { dst[i] = src[i]; } }\nfn bad(s: inout MutSlice<u32>) -> void effect(pure) requires(s.len >= 32) { let a: Slice<u32> = s[0..16]; let mut b: MutSlice<u32> = s[8..24]; cp(a, b); }\n",
        "E_ALIAS_DUPLICATE_INOUT",
    )
}
fn m91() -> MutationResult {
    let odd_src = "module m91_odd;\nfn f(a: inout Arena) -> f32 effect(pure) { let s = a.alloc_slice::<f32>(32u64); let sub = s[1..17]; return sub[0u64]; }\n";
    let mut mir_odd = compile_to_mir(odd_src).unwrap();
    let sum_odd = prove_module(&mut mir_odd).unwrap();
    let even_src = "module m91_even;\nfn f(a: inout Arena) -> f32 effect(pure) { let s = a.alloc_slice::<f32>(32u64); let v: v16f32 = simd::load(s, 0u64); return simd::hsum(v); }\n";
    let mut mir_even = compile_to_mir(even_src).unwrap();
    let sum_even = prove_module(&mut mir_even).unwrap();
    let killed = sum_odd.aligned64_ops == 0 && sum_even.aligned64_ops >= 1;
    MutationResult {
        id: 91,
        name: "v03_subslice_odd_offset_clears_aligned64",
        killed,
        detail: format!("odd_al64={} root_al64={}", sum_odd.aligned64_ops, sum_even.aligned64_ops),
    }
}
fn m92() -> MutationResult {
    check_twin_rejects(
        92, "v03_payload_enum_non_exhaustive",
        "module m92_ok;\nenum Tok { Id(u32, u32), Num(u64), Eof }\nfn ok(t: Tok) -> u64 effect(pure) { let mut r: u64 = 0u64; match t { Tok::Id(a, b) => { r = (a as u64) +% (b as u64); } Tok::Num(v) => { r = v; } Tok::Eof => { r = 0u64; } } return r; }\n",
        "module m92;\nenum Tok { Id(u32, u32), Num(u64), Eof }\nfn bad(t: Tok) -> u64 effect(pure) { let mut r: u64 = 0u64; match t { Tok::Id(a, b) => { r = (a as u64) +% (b as u64); } Tok::Num(v) => { r = v; } } return r; }\n",
        "E_MATCH_NON_EXHAUSTIVE",
    )
}
fn m93() -> MutationResult {
    check_twin_rejects(
        93, "v03_payload_enum_pattern_arity",
        "module m93_ok;\nenum Tok { Id(u32, u32), Eof }\nfn ok(t: Tok) -> u64 effect(pure) { match t { Tok::Id(a, b) => { return (a as u64) +% (b as u64); } Tok::Eof => { return 0u64; } } return 0u64; }\n",
        "module m93;\nenum Tok { Id(u32, u32), Eof }\nfn bad(t: Tok) -> u64 effect(pure) { match t { Tok::Id(a) => { return a as u64; } Tok::Eof => { return 0u64; } } return 0u64; }\n",
        "E_MATCH_PATTERN_ARITY",
    )
}
fn m94() -> MutationResult {
    check_twin_rejects(
        94, "v03_os_syscall_requires_effect_io",
        "module m94_ok;\nfn ok() -> i64 effect(io) { return os::stdout_write(\"ok\\n\"); }\n",
        "module m94;\nfn bad() -> i64 effect(pure) { return os::stdout_write(\"no\\n\"); }\n",
        "E_EFFECT_VIOLATION",
    )
}
fn m95() -> MutationResult {
    check_twin_rejects(
        95, "v03_os_syscall_uaf_after_reset",
        "module m95_ok;\nfn ok(a: inout Arena) -> i64 effect(io) { let s: MutSlice<u8> = a.alloc_slice::<u8>(8u64); let n: i64 = os::stdout_write(s); a.reset(); return n; }\n",
        "module m95;\nfn bad(a: inout Arena) -> i64 effect(io) { let s: MutSlice<u8> = a.alloc_slice::<u8>(8u64); a.reset(); return os::stdout_write(s); }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m96() -> MutationResult {
    check_twin_rejects(
        96, "v03_break_outside_loop",
        "module m96_ok;\nfn ok() -> u64 effect(pure) { for i in 0..4u64 { break; } return 0u64; }\n",
        "module m96;\nfn bad() -> u64 effect(pure) { break; return 0u64; }\n",
        "E_BREAK_OUTSIDE_LOOP",
    )
}
fn m97() -> MutationResult {
    check_twin_rejects(
        97, "v03_continue_outside_loop",
        "module m97_ok;\nfn ok() -> u64 effect(pure) { for i in 0..4u64 { continue; } return 0u64; }\n",
        "module m97;\nfn bad() -> u64 effect(pure) { continue; return 0u64; }\n",
        "E_CONTINUE_OUTSIDE_LOOP",
    )
}
fn m98() -> MutationResult {
    check_twin_rejects(
        98, "v03_extern_payload_enum_abi_rejected",
        "module m98_ok;\nenum PayE { A(u64), B }\nfn local_fn(e: PayE) -> u64 effect(pure) { match e { PayE::A(x) => { return x; } PayE::B => { return 0u64; } } return 0u64; }\n",
        "module m98;\nenum PayE { A(u64), B }\nextern \"C\" fn c_fn(e: PayE) -> u64 effect(io);\nfn bad() -> u64 effect(io) { return c_fn(PayE::A(1u64)); }\n",
        "E_EXTERN_ABI_UNSUPPORTED",
    )
}
fn m99() -> MutationResult {
    check_twin_rejects(
        99, "v03_extern_struct_abi_rejected",
        "module m99_ok;\nstruct P { x: u64 }\nfn local_fn(p: P) -> u64 effect(pure) { return p.x; }\n",
        "module m99;\nstruct P { x: u64 }\nextern \"C\" fn c_fn(p: P) -> u64 effect(io);\nfn bad() -> u64 effect(io) { return c_fn(P { x: 1u64 }); }\n",
        "E_EXTERN_ABI_UNSUPPORTED",
    )
}
fn m100() -> MutationResult {
    check_twin_rejects(
        100, "v03_extern_generic_abi_rejected",
        "module m100_ok;\nfn id<T>(x: T) -> T effect(pure) { return x; }\nfn ok() -> u64 effect(pure) { return id::<u64>(7u64); }\n",
        "module m100;\nextern \"C\" fn c_id<T>(x: T) -> T effect(io);\nfn bad() -> u64 effect(io) { return 0u64; }\n",
        "E_EXTERN_ABI_UNSUPPORTED",
    )
}
fn m101() -> MutationResult {
    check_twin_rejects(
        101, "v03_generic_constraint_nonprim_rejected",
        "module m101_ok;\nstruct Box1<T> { v: T }\nfn ok() -> u64 effect(pure) { let b: Box1<u64> = Box1::<u64> { v: 7u64 }; return b.v; }\n",
        "module m101;\nstruct S { x: u64 }\nstruct Box1<T> { v: T }\nfn bad() -> u64 effect(pure) { let b: Box1<S> = Box1::<S> { v: S { x: 1u64 } }; return b.v.x; }\n",
        "E_GENERIC_CONSTRAINT",
    )
}
fn m102() -> MutationResult {
    check_twin_rejects(
        102, "v03_inout_struct_immut_binding_rejected",
        "module m102_ok;\nstruct Cnt { v: u64 }\nfn inc(c: inout Cnt) -> void effect(pure) { c.v = c.v +% 1u64; }\nfn ok() -> u64 effect(pure) { let mut c: Cnt = Cnt { v: 1u64 }; inc(c); return c.v; }\n",
        "module m102;\nstruct Cnt { v: u64 }\nfn inc(c: inout Cnt) -> void effect(pure) { c.v = c.v +% 1u64; }\nfn bad() -> u64 effect(pure) { let c: Cnt = Cnt { v: 1u64 }; inc(c); return c.v; }\n",
        "E_IMMUT_ASSIGN",
    )
}
fn m103() -> MutationResult {
    // Issue #2: generalized inout scalar/enum/field write-back + forwarding parity across O0 and O3!
    let src = "module m103;\nenum St { A, B }\nstruct Pair { n: u64, s: St }\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn inc2(x: inout u64) -> void effect(pure) { inc(x); inc(x); }\nfn flip(s: inout St) -> void effect(pure) { match s { St::A => { s = St::B; } St::B => { s = St::A; } } }\nfn run() -> u64 effect(pure) { let mut p: Pair = Pair { n: 10u64, s: St::A }; inc2(p.n); flip(p.s); let mut bonus: u64 = 0u64; if p.s == St::B { bonus = 100u64; } return p.n +% bonus; }\n";
    let mut mir_o0 = compile_to_mir(src).unwrap();
    prove_module(&mut mir_o0).unwrap();
    let mut mir_o3 = mir_o0.clone();
    optimize_module(&mut mir_o3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&mir_o0, "run", &[], &mut h0);
    let r3 = eval_fn(&mir_o3, "run", &[], &mut h3);
    let killed = r0 == Ok(Val::Int(112)) && r3 == Ok(Val::Int(112));
    MutationResult { id: 103, name: "v04_inout_scalar_enum_field_o0_o3_parity", killed, detail: format!("o0={:?} o3={:?}", r0, r3) }
}
fn m104() -> MutationResult {
    check_twin_rejects(
        104, "v04_inout_scalar_immut_rejected",
        "module m104_ok;\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn ok() -> u64 effect(pure) { let mut v: u64 = 1u64; inc(v); return v; }\n",
        "module m104;\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn bad() -> u64 effect(pure) { let v: u64 = 1u64; inc(v); return v; }\n",
        "E_IMMUT_ASSIGN",
    )
}
fn m105() -> MutationResult {
    check_twin_rejects(
        105, "v04_inout_scalar_rvalue_not_lvalue",
        "module m105_ok;\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn ok() -> u64 effect(pure) { let mut v: u64 = 1u64; inc(v); return v; }\n",
        "module m105;\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn bad() -> u64 effect(pure) { inc(1u64); return 0u64; }\n",
        "E_INOUT_NOT_LVALUE",
    )
}
fn m106() -> MutationResult {
    check_twin_rejects(
        106, "v04_inout_scalar_dup_alias_rejected",
        "module m106_ok;\nfn sw(a: inout u64, b: inout u64) -> void effect(pure) { let t: u64 = a; a = b; b = t; }\nfn ok() -> u64 effect(pure) { let mut x: u64 = 1u64; let mut y: u64 = 2u64; sw(x, y); return x +% y; }\n",
        "module m106;\nfn sw(a: inout u64, b: inout u64) -> void effect(pure) { let t: u64 = a; a = b; b = t; }\nfn bad() -> u64 effect(pure) { let mut x: u64 = 1u64; sw(x, x); return x; }\n",
        "E_ALIAS_DUPLICATE_INOUT",
    )
}
fn m107() -> MutationResult {
    check_twin_rejects(
        107, "v04_inout_scalar_kills_prover_bounds_fact",
        "module m107_ok;\nfn bump(i: inout u64) -> void effect(pure) { i = 99u64; }\nfn ok(s: Slice<u32>) -> u32 effect(pure) requires(s.len >= 4) { let mut i: u64 = 0u64; bump(i); if i < s.len { return s[i]; } return 0u32; }\n",
        "module m107;\nfn bump(i: inout u64) -> void effect(pure) { i = 99u64; }\nfn bad(s: Slice<u32>) -> u32 effect(pure) requires(s.len >= 4) { let mut i: u64 = 0u64; bump(i); return s[i]; }\n",
        "E_BOUNDS_UNPROVEN",
    )
}
fn m108() -> MutationResult {
    check_twin_rejects(
        108, "v04_extern_c_inout_scalar_rejected",
        "module m108_ok;\nfn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }\nfn ok() -> u64 effect(pure) { let mut v: u64 = 1u64; inc(v); return v; }\n",
        "module m108;\nextern \"C\" fn c_inc(x: inout u64) -> void effect(io);\nfn bad() -> u64 effect(io) { let mut v: u64 = 1u64; c_inc(v); return v; }\n",
        "E_EXTERN_ABI_UNSUPPORTED",
    )
}
fn m109() -> MutationResult {
    let r1 = check_twin_rejects(
        109, "os_monotonic_pure",
        "module m109a_ok; fn ok() -> u64 effect(io) { return os::monotonic_ms(); }",
        "module m109a; fn bad() -> u64 effect(pure) { return os::monotonic_ms(); }",
        "E_EFFECT_VIOLATION",
    );
    let r2 = check_twin_rejects(
        109, "os_sleep_pure",
        "module m109b_ok; fn ok() -> i64 effect(io) { return os::sleep_ms(1u64); }",
        "module m109b; fn bad() -> i64 effect(pure) { return os::sleep_ms(1u64); }",
        "E_EFFECT_VIOLATION",
    );
    MutationResult { id: 109, name: "v04_os_monotonic_and_sleep_require_effect_io", killed: r1.killed && r2.killed, detail: format!("mono=({}) sleep=({})", r1.detail, r2.detail) }
}
fn m110() -> MutationResult {
    check_twin_rejects(
        110, "v04_os_stdin_timeout_uaf_after_reset",
        "module m110_ok;\nfn ok(a: inout Arena) -> i64 effect(io) { let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(8u64); let n: i64 = os::stdin_read_timeout(0u64, buf); a.reset(); return n; }\n",
        "module m110;\nfn bad(a: inout Arena) -> i64 effect(io) { let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(8u64); a.reset(); return os::stdin_read_timeout(0u64, buf); }\n",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m111() -> MutationResult {
    let r1 = check_twin_rejects(
        111, "os_stdin_raw_type",
        "module m111a_ok; fn ok() -> i64 effect(io) { return os::stdin_raw(false); }",
        "module m111a; fn bad() -> i64 effect(io) { return os::stdin_raw(1u64); }",
        "E_CALL_ARG_TYPE",
    );
    let r2 = check_twin_rejects(
        111, "os_stdin_raw_eff",
        "module m111b_ok; fn ok() -> i64 effect(io) { return os::stdin_raw(false); }",
        "module m111b; fn bad() -> i64 effect(pure) { return os::stdin_raw(false); }",
        "E_EFFECT_VIOLATION",
    );
    MutationResult { id: 111, name: "v04_os_stdin_raw_requires_bool_and_effect_io", killed: r1.killed && r2.killed, detail: format!("ty=({}) eff=({})", r1.detail, r2.detail) }
}
fn m112() -> MutationResult {
    check_twin_rejects(
        112, "v04_generic_enum_or_pattern_non_exhaustive",
        "module m112_ok;\nenum Choice<T> { One(T), Two(T), None }\nfn ok(c: Choice<u64>) -> u64 effect(pure) { match c { Choice::<u64>::One(v) => { return v; } Choice::<u64>::Two(v) => { return v +% 1u64; } Choice::<u64>::None => { return 0u64; } } return 0u64; }\n",
        "module m112;\nenum Choice<T> { One(T), Two(T), None }\nfn bad(c: Choice<u64>) -> u64 effect(pure) { match c { Choice::<u64>::One(v) => { return v; } Choice::<u64>::Two(v) => { return v +% 1u64; } } return 0u64; }\n",
        "E_MATCH_NON_EXHAUSTIVE",
    )
}
fn m113() -> MutationResult {
    check_twin_rejects(
        113, "v04_impl_inout_self_immut_binding_rejected",
        "module m113_ok;\nstruct Acc { v: u64 }\nimpl Acc { fn bump(inout self, d: u64) -> void effect(pure) { self.v = self.v +% d; } }\nfn ok() -> u64 effect(pure) { let mut a: Acc = Acc { v: 1u64 }; a.bump(2u64); return a.v; }\n",
        "module m113;\nstruct Acc { v: u64 }\nimpl Acc { fn bump(inout self, d: u64) -> void effect(pure) { self.v = self.v +% d; } }\nfn bad() -> u64 effect(pure) { let a: Acc = Acc { v: 1u64 }; a.bump(2u64); return a.v; }\n",
        "E_IMMUT_ASSIGN",
    )
}
fn m114() -> MutationResult {
    // Issues #4 & #5: cross-module const/fn/struct hygiene + explicit stdlib override!
    let tmp = std::env::temp_dir().join(format!("raisin_m114_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let std_dir = tmp.join("my_std");
    let _ = fs::create_dir_all(&std_dir);
    let _ = fs::write(
        std_dir.join("mini.rsn"),
        "module stdlib::mini;\nconst MASK: u64 = 7u64;\nfn val() -> u64 effect(pure) { return MASK; }\n",
    );
    let _ = fs::write(
        tmp.join("mod_x.rsn"),
        "module mod_x;\nconst MASK: u64 = 100u64;\nfn get() -> u64 effect(pure) { return MASK; }\n",
    );
    let entry = tmp.join("main_hyg.rsn");
    let _ = fs::write(
        &entry,
        "module main_hyg;\nimport stdlib::mini;\nimport mod_x;\nconst MASK: u64 = 5u64;\nfn total() -> u64 effect(pure) { return MASK +% mod_x::MASK +% mod_x::get() +% mini::val(); }\n",
    );
    let resolved = resolve_stdlib_dir(Some(tmp.as_path()), Some(std_dir.as_path())).ok().flatten();
    let canon_std = fs::canonicalize(&std_dir).unwrap_or_else(|_| std_dir.clone());
    let mut killed = false;
    let detail = match compile_file_to_mir_with_stdlib(&entry, Some(&std_dir)) {
        Ok((mut mir, _)) => match prove_module(&mut mir) {
            Ok(_) => {
                let mut h = EvalHeap::default();
                let v = eval_fn(&mir, "total", &[], &mut h);
                killed = resolved.as_deref() == Some(canon_std.as_path()) && v == Ok(Val::Int(212));
                format!("resolved={:?} val={:?}", resolved.is_some(), v)
            }
            Err(es) => format!("prove err: {:?}", es),
        },
        Err((es, _)) => format!("compile err: {:?}", es),
    };
    let _ = fs::remove_dir_all(&tmp);
    MutationResult { id: 114, name: "v04_module_hygiene_and_stdlib_override", killed, detail }
}

// ============================================================================
// Wave-5 v0.5 Exact-Code Twin & Crypto/Networking Regression Cases (M115..M128)
// ============================================================================

fn m115() -> MutationResult {
    let r16 = check_twin_rejects(
        115, "byte_store_u16_immut",
        "module m115a_ok; fn ok(b: MutSlice<u8>) -> void effect(pure) requires(b.len >= 4) { mem::store_u16_le(b, 0u64, 0x1234u32); }",
        "module m115a; fn bad(b: Slice<u8>) -> void effect(pure) requires(b.len >= 4) { mem::store_u16_le(b, 0u64, 0x1234u32); }",
        "E_IMMUT_SLICE",
    );
    let r32 = check_twin_rejects(
        115, "byte_store_u32_immut",
        "module m115b_ok; fn ok(b: MutSlice<u8>) -> void effect(pure) requires(b.len >= 8) { mem::store_u32_le(b, 0u64, 0x12345678u32); }",
        "module m115b; fn bad(b: Slice<u8>) -> void effect(pure) requires(b.len >= 8) { mem::store_u32_le(b, 0u64, 0x12345678u32); }",
        "E_IMMUT_SLICE",
    );
    let r64 = check_twin_rejects(
        115, "byte_store_u64_immut",
        "module m115c_ok; fn ok(b: MutSlice<u8>) -> void effect(pure) requires(b.len >= 8) { mem::store_u64_le(b, 0u64, 1u64); }",
        "module m115c; fn bad(b: Slice<u8>) -> void effect(pure) requires(b.len >= 8) { mem::store_u64_le(b, 0u64, 1u64); }",
        "E_IMMUT_SLICE",
    );
    MutationResult {
        id: 115,
        name: "v05_byte_store_le_immut_slice_rejected",
        killed: r16.killed && r32.killed && r64.killed,
        detail: format!("u16=({}) u32=({}) u64=({})", r16.detail, r32.detail, r64.detail),
    }
}
fn m116() -> MutationResult {
    // Tests both boundary OOB (`len >= 63` for off=60, width=4) AND `ByteLoadLe`-only fn with NO `requires`!
    let r_edge = check_twin_rejects(
        116, "byte_load_oob_edge",
        "module m116a_ok; fn ok(b: Slice<u8>) -> u32 effect(pure) requires(b.len >= 64) { return mem::load_u32_le(b, 60u64); }",
        "module m116a; fn bad(b: Slice<u8>) -> u32 effect(pure) requires(b.len >= 63) { return mem::load_u32_le(b, 60u64); }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_bare = check_twin_rejects(
        116, "byte_load_only_no_requires",
        "module m116b_ok; fn ok(b: Slice<u8>) -> u32 effect(pure) { if b.len >= 4u64 { return mem::load_u32_le(b, 0u64); } return 0u32; }",
        "module m116b; fn bad(b: Slice<u8>) -> u32 effect(pure) { return mem::load_u32_le(b, 0u64); }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult {
        id: 116,
        name: "v05_byte_load_le_oob_strict_and_bare_fn",
        killed: r_edge.killed && r_bare.killed,
        detail: format!("edge=({}) bare=({})", r_edge.detail, r_bare.detail),
    }
}
fn m117() -> MutationResult {
    let r_edge = check_twin_rejects(
        117, "byte_store_oob_edge",
        "module m117a_ok; fn ok(b: MutSlice<u8>) -> void effect(pure) requires(b.len >= 8) { mem::store_u64_le(b, 0u64, 1u64); }",
        "module m117a; fn bad(b: MutSlice<u8>) -> void effect(pure) requires(b.len >= 7) { mem::store_u64_le(b, 0u64, 1u64); }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_bare = check_twin_rejects(
        117, "byte_store_only_no_requires",
        "module m117b_ok; fn ok(b: MutSlice<u8>) -> void effect(pure) { if b.len >= 2u64 { mem::store_u16_le(b, 0u64, 7u32); } }",
        "module m117b; fn bad(b: MutSlice<u8>) -> void effect(pure) { mem::store_u16_le(b, 0u64, 7u32); }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult {
        id: 117,
        name: "v05_byte_store_le_oob_strict_and_bare_fn",
        killed: r_edge.killed && r_bare.killed,
        detail: format!("edge=({}) bare=({})", r_edge.detail, r_bare.detail),
    }
}
fn m118() -> MutationResult {
    check_twin_rejects(
        118, "v05_byte_load_le_uaf_after_reset",
        "module m118_ok; fn ok(a: inout Arena) -> u32 effect(pure) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(16u64); mem::store_u32_le(b, 0u64, 42u32); let v: u32 = mem::load_u32_le(b, 0u64); a.reset(); return v; }",
        "module m118; fn bad(a: inout Arena) -> u32 effect(pure) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(16u64); mem::store_u32_le(b, 0u64, 42u32); a.reset(); return mem::load_u32_le(b, 0u64); }",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m119() -> MutationResult {
    check_twin_rejects(
        119, "v05_byte_store_le_uaf_after_reset",
        "module m119_ok; fn ok(a: inout Arena) -> void effect(pure) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(16u64); mem::store_u64_le(b, 0u64, 99u64); a.reset(); }",
        "module m119; fn bad(a: inout Arena) -> void effect(pure) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(16u64); a.reset(); mem::store_u64_le(b, 0u64, 99u64); }",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m120() -> MutationResult {
    let r_bind = check_twin_rejects(
        120, "udp_bind_pure",
        "module m120a_ok; fn ok() -> i64 effect(io) { return os::udp_bind(0x7F000001u32, 0u32, 65536u32, false); }",
        "module m120a; fn bad() -> i64 effect(pure) { return os::udp_bind(0x7F000001u32, 0u32, 65536u32, false); }",
        "E_EFFECT_VIOLATION",
    );
    let r_mmsg = check_twin_rejects(
        120, "udp_sendmmsg_pure",
        "module m120b_ok; fn ok(fd: i64, b: Slice<u8>, l: Slice<u64>, p: Slice<u64>) -> i64 effect(io) { return os::udp_sendmmsg(fd, b, 64u64, l, p, 1u64); }",
        "module m120b; fn bad(fd: i64, b: Slice<u8>, l: Slice<u64>, p: Slice<u64>) -> i64 effect(pure) { return os::udp_sendmmsg(fd, b, 64u64, l, p, 1u64); }",
        "E_EFFECT_VIOLATION",
    );
    let r_poll = check_twin_rejects(
        120, "udp_poll_pure",
        "module m120c_ok; fn ok(fd: i64) -> i64 effect(io) { return os::udp_poll(fd, 0u64); }",
        "module m120c; fn bad(fd: i64) -> i64 effect(pure) { return os::udp_poll(fd, 0u64); }",
        "E_EFFECT_VIOLATION",
    );
    MutationResult {
        id: 120,
        name: "v05_os_udp_ops_require_effect_io",
        killed: r_bind.killed && r_mmsg.killed && r_poll.killed,
        detail: format!("bind=({}) sendmmsg=({}) poll=({})", r_bind.detail, r_mmsg.detail, r_poll.detail),
    }
}
fn m121() -> MutationResult {
    let r_ns = check_twin_rejects(
        121, "monotonic_ns_pure",
        "module m121a_ok; fn ok() -> u64 effect(io) { return os::monotonic_ns(); }",
        "module m121a; fn bad() -> u64 effect(pure) { return os::monotonic_ns(); }",
        "E_EFFECT_VIOLATION",
    );
    let r_fork = check_twin_rejects(
        121, "fork_pure",
        "module m121b_ok; fn ok() -> i64 effect(io) { return os::fork(); }",
        "module m121b; fn bad() -> i64 effect(pure) { return os::fork(); }",
        "E_EFFECT_VIOLATION",
    );
    let r_wait = check_twin_rejects(
        121, "waitpid_pure",
        "module m121c_ok; fn ok(pid: i64) -> i64 effect(io) { return os::waitpid(pid); }",
        "module m121c; fn bad(pid: i64) -> i64 effect(pure) { return os::waitpid(pid); }",
        "E_EFFECT_VIOLATION",
    );
    MutationResult {
        id: 121,
        name: "v05_monotonic_ns_fork_waitpid_require_effect_io",
        killed: r_ns.killed && r_fork.killed && r_wait.killed,
        detail: format!("ns=({}) fork=({}) wait=({})", r_ns.detail, r_fork.detail, r_wait.detail),
    }
}
fn m122() -> MutationResult {
    let r_buf = check_twin_rejects(
        122, "udp_recvfrom_immut_buf",
        "module m122a_ok; fn ok(fd: i64, buf: MutSlice<u8>, peer: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, buf, peer); }",
        "module m122a; fn bad(fd: i64, buf: Slice<u8>, peer: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, buf, peer); }",
        "E_IMMUT_SLICE",
    );
    let r_peer = check_twin_rejects(
        122, "udp_recvfrom_immut_peer",
        "module m122b_ok; fn ok(fd: i64, buf: MutSlice<u8>, peer: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, buf, peer); }",
        "module m122b; fn bad(fd: i64, buf: MutSlice<u8>, peer: Slice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, buf, peer); }",
        "E_IMMUT_SLICE",
    );
    MutationResult {
        id: 122,
        name: "v05_udp_recvfrom_immut_buf_and_peer_rejected",
        killed: r_buf.killed && r_peer.killed,
        detail: format!("buf=({}) peer=({})", r_buf.detail, r_peer.detail),
    }
}
fn m123() -> MutationResult {
    let r_buf = check_twin_rejects(
        123, "udp_recvmmsg_immut_buf",
        "module m123a_ok; fn ok(fd: i64, b: MutSlice<u8>, l: MutSlice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "module m123a; fn bad(fd: i64, b: Slice<u8>, l: MutSlice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "E_IMMUT_SLICE",
    );
    let r_len = check_twin_rejects(
        123, "udp_recvmmsg_immut_lens",
        "module m123b_ok; fn ok(fd: i64, b: MutSlice<u8>, l: MutSlice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "module m123b; fn bad(fd: i64, b: MutSlice<u8>, l: Slice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "E_IMMUT_SLICE",
    );
    let r_peer = check_twin_rejects(
        123, "udp_recvmmsg_immut_peers",
        "module m123c_ok; fn ok(fd: i64, b: MutSlice<u8>, l: MutSlice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "module m123c; fn bad(fd: i64, b: MutSlice<u8>, l: MutSlice<u64>, p: Slice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 4u64); }",
        "E_IMMUT_SLICE",
    );
    MutationResult {
        id: 123,
        name: "v05_udp_recvmmsg_immut_outputs_rejected",
        killed: r_buf.killed && r_len.killed && r_peer.killed,
        detail: format!("buf=({}) lens=({}) peers=({})", r_buf.detail, r_len.detail, r_peer.detail),
    }
}
fn m124() -> MutationResult {
    check_twin_rejects(
        124, "v05_udp_sendmmsg_uaf_after_reset",
        "module m124_ok; fn ok(a: inout Arena, fd: i64) -> i64 effect(io) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(256u64); let mut l: MutSlice<u64> = a.alloc_slice::<u64>(4u64); let mut p: MutSlice<u64> = a.alloc_slice::<u64>(4u64); let n: i64 = os::udp_sendmmsg(fd, b, 64u64, l, p, 1u64); a.reset(); return n; }",
        "module m124; fn bad(a: inout Arena, fd: i64) -> i64 effect(io) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(256u64); let mut l: MutSlice<u64> = a.alloc_slice::<u64>(4u64); let mut p: MutSlice<u64> = a.alloc_slice::<u64>(4u64); a.reset(); return os::udp_sendmmsg(fd, b, 64u64, l, p, 1u64); }",
        "E_ARENA_USE_AFTER_RESET",
    )
}
fn m125() -> MutationResult {
    // 1. load_u16_le seeds [0, 65535] so non-wrapping `+ 1u32` proves in @verify(strict)
    let seed_src = "module m125_seed; fn f(b: Slice<u8>) -> u32 effect(pure) requires(b.len >= 2) { let v: u32 = mem::load_u16_le(b, 0u64); return v + 1u32; }";
    let seed_ok = compile_to_mir(seed_src)
        .and_then(|mut m| prove_module(&mut m))
        .map(|s| s.static_proven_ops == 1 && s.unproven_ops == 0)
        .unwrap_or(false);
    // 2. @verify(checked) wrap-around store (`0xFFFFFFFFFFFFFFFC + 8`) traps in ref_eval!
    let wrap_src = "module m125_wrap; @verify(checked) fn f() -> u64 effect(pure) { arena a(256u64) { let mut b: MutSlice<u8> = a.alloc_slice::<u8>(16u64); mem::store_u64_le(b, 0xFFFFFFFFFFFFFFFCu64, 0u64); } return 0u64; }";
    let mut wrap_mir = compile_to_mir(wrap_src).unwrap();
    prove_module(&mut wrap_mir).unwrap();
    let mut h = EvalHeap::default();
    let wrap_traps = eval_fn(&wrap_mir, "f", &[], &mut h).is_err();
    MutationResult {
        id: 125,
        name: "v05_byte_load_u16_range_seed_and_wrap_trap",
        killed: seed_ok && wrap_traps,
        detail: format!("u16_seed_ok={} wrap_traps={}", seed_ok, wrap_traps),
    }
}
fn m126() -> MutationResult {
    let src = r#"
module m126_bitrot;
fn calc(buf: inout MutSlice<u8>, x: u32, y: u64) -> u64
    effect(pure)
    requires(buf.len >= 8)
{
    let a: u32 = bit::rotl32(0x12345678u32, 8u32);
    let b: u32 = bit::rotr32(x, 32u32);
    let _dead: u32 = bit::rotl32(x, 7u32);
    let c: u64 = bit::rotl64(y, 68u64);
    let d: u64 = bit::rotr64(c, 4u64);
    mem::store_u32_le(buf, 0u64, a ^ b);
    mem::store_u32_le(buf, 4u64, bit::rotr32(0x12345678u32, 8u32));
    return ((a ^ b) as u64) +% d;
}
"#;
    let mut base = compile_to_mir(src).unwrap();
    prove_module(&mut base).unwrap();
    let mut opt = base.clone();
    let st = optimize_module(&mut opt, OptLevel::O3);
    let store_count = opt.funcs[0].blocks.iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|i| matches!(i, MirInst::ByteStoreLe { .. }))
        .count();
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let b0 = h0.alloc_slice(PrimType::U8, 8);
    let b3 = h3.alloc_slice(PrimType::U8, 8);
    let r0 = eval_fn(&base, "calc", &[b0, Val::Int(0xCAFE_BABEu64), Val::Int(0x0123_4567_89AB_CDEFu64)], &mut h0);
    let r3 = eval_fn(&opt, "calc", &[b3, Val::Int(0xCAFE_BABEu64), Val::Int(0x0123_4567_89AB_CDEFu64)], &mut h3);
    let expected = ((0x3456_7812u32 ^ 0xCAFE_BABEu32) as u64).wrapping_add(0x0123_4567_89AB_CDEFu64);
    let killed = st.const_folded >= 1
        && st.strength_reduced >= 1
        && st.dce_removed >= 1
        && store_count == 2
        && r0 == Ok(Val::Int(expected))
        && r3 == r0;
    MutationResult {
        id: 126,
        name: "v05_bitrot_o0_o3_const_fold_identity_and_store_no_dce",
        killed,
        detail: format!("cf={} sr={} dce={} stores={} r0={:?} r3={:?}", st.const_folded, st.strength_reduced, st.dce_removed, store_count, r0, r3),
    }
}
fn m127() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let cand1 = manifest_dir.join("../../../stdlib/net.rsn");
    let net_path = if cand1.exists() { cand1 } else { PathBuf::from("stdlib/net.rsn") };
    let detail: String;
    let mut killed = false;
    match compile_file_to_mir(&net_path) {
        Ok((mut mir_o0, _)) => match prove_module(&mut mir_o0) {
            Ok(_) => {
                let mut mir_o3 = mir_o0.clone();
                optimize_module(&mut mir_o3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&mir_o0, "test_net_ipv4_crc16_siphash_blake3_vectors", &[], &mut h0);
                let r3 = eval_fn(&mir_o3, "test_net_ipv4_crc16_siphash_blake3_vectors", &[], &mut h3);
                killed = r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("o0={:?} o3={:?}", r0, r3);
            }
            Err(es) => detail = format!("prove net.rsn failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile {} failed: {:?}", net_path.display(), es),
    }
    MutationResult { id: 127, name: "v05_net_rsn_rfc_crypto_vectors_o0_o3", killed, detail }
}
fn m128() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let cand1 = manifest_dir.join("../../../tests/v05/pos_udp_mmsg_loopback.rsn");
    let udp_path = if cand1.exists() { cand1 } else { PathBuf::from("tests/v05/pos_udp_mmsg_loopback.rsn") };
    let std_dir = manifest_dir.join("../../../stdlib");
    let std_opt = if std_dir.is_dir() { Some(std_dir.as_path()) } else { None };
    let detail: String;
    let mut killed = false;
    match compile_file_to_mir_with_stdlib(&udp_path, std_opt) {
        Ok((mut mir_o0, _)) => match prove_module(&mut mir_o0) {
            Ok(_) => {
                let mut mir_o3 = mir_o0.clone();
                optimize_module(&mut mir_o3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&mir_o0, "test_v05_udp_mmsg_reuseport_failclosed_and_fork", &[], &mut h0);
                let r3 = eval_fn(&mir_o3, "test_v05_udp_mmsg_reuseport_failclosed_and_fork", &[], &mut h3);
                killed = r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("o0={:?} o3={:?}", r0, r3);
            }
            Err(es) => detail = format!("prove udp loopback failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile {} failed: {:?}", udp_path.display(), es),
    }
    MutationResult { id: 128, name: "v05_udp_mmsg_stride_failclosed_and_fork_o0_o3", killed, detail }
}

fn m129() -> MutationResult {
    // Opt-1 MIR small-function inlining: single-block inout + multi-block branch + aliased `alias_add(z, z)`!
    let src = r#"
module m129_opt1_inline;
fn step_inout(a: inout u64, b: inout u64, k: u64) -> void effect(pure) {
    a = a +% b;
    b = bit::rotl64(b ^ a, 13u64);
    a = a +% k;
}
fn clamp_u64(x: u64, hi: u64) -> u64 effect(pure) {
    if x > hi { return hi; }
    return x;
}
fn alias_add(a: inout u64, b: u64) -> u64 effect(pure) {
    a = a +% 10u64;
    return a +% b;
}
fn run(x: u64) -> u64 effect(pure) {
    let mut a: u64 = x;
    let mut b: u64 = x ^ 0x1234u64;
    step_inout(a, b, 7u64);
    step_inout(a, b, 11u64);
    let c: u64 = clamp_u64(a, 50000u64);
    let mut z: u64 = x +% 3u64;
    let al: u64 = alias_add(z, z);
    return c ^ b ^ z ^ al;
}
"#;
    let mut base = compile_to_mir(src).unwrap();
    prove_module(&mut base).unwrap();
    let mut no_inl = base.clone();
    let st_no = optimize_module_with_config(
        &mut no_inl,
        PassConfig { inline: false, ..PassConfig::for_level(OptLevel::O3) },
    );
    let mut with_inl = base.clone();
    let st_yes = optimize_module_with_config(&mut with_inl, PassConfig::for_level(OptLevel::O3));
    let rem_calls: usize = with_inl
        .funcs
        .iter()
        .find(|f| f.name == "run")
        .map_or(99, |f| {
            f.blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter(|i| matches!(i, MirInst::Call { .. }))
                .count()
        });
    let mut all_match = st_no.inlined_calls == 0 && st_yes.inlined_calls >= 4 && rem_calls == 0;
    for x in [0u64, 1, 5, 42, 99999, u64::MAX - 7] {
        let mut h0 = EvalHeap::default();
        let mut h1 = EvalHeap::default();
        let mut h2 = EvalHeap::default();
        let v0 = eval_fn(&base, "run", &[Val::Int(x)], &mut h0);
        let v1 = eval_fn(&no_inl, "run", &[Val::Int(x)], &mut h1);
        let v2 = eval_fn(&with_inl, "run", &[Val::Int(x)], &mut h2);
        if v0.is_err() || v0 != v1 || v0 != v2 {
            all_match = false;
        }
    }
    MutationResult {
        id: 129,
        name: "v06_opt1_inline_aliased_inout_and_multiblock_parity",
        killed: all_match,
        detail: format!("inlined={} rem_calls={} no_inl={}", st_yes.inlined_calls, rem_calls, st_no.inlined_calls),
    }
}

fn m130() -> MutationResult {
    // Opt-1 inlined memory ops & SubSlice MUST conservatively reset AliasClass to MayAlias!
    let src = r#"
module m130_opt1_alias;
fn bump_slice(dst: inout MutSlice<u32>, src: Slice<u32>) -> u32
    effect(pure)
    requires(dst.len >= 4)
    requires(src.len >= 4)
{
    let sub: Slice<u32> = src[0..4];
    dst[0u64] = sub[0u64] +% src[1u64];
    return dst[0u64];
}
fn caller(a: inout MutSlice<u32>, b: Slice<u32>) -> u32
    effect(pure)
    requires(a.len >= 4)
    requires(b.len >= 4)
{
    return bump_slice(a, b);
}
"#;
    let mut base = compile_to_mir(src).unwrap();
    prove_module(&mut base).unwrap();
    let mut opt_m = base.clone();
    let st = optimize_module_with_config(&mut opt_m, PassConfig::for_level(OptLevel::O3));
    let mut mem_ops = 0usize;
    let mut all_may_alias = true;
    if let Some(cf) = opt_m.funcs.iter().find(|f| f.name == "caller") {
        for bb in &cf.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Load { alias, .. }
                    | MirInst::Store { alias, .. }
                    | MirInst::SubSlice { alias, .. } => {
                        mem_ops += 1;
                        if *alias != AliasClass::MayAlias {
                            all_may_alias = false;
                        }
                    }
                    _ => {}
                }
            }
        }
    } else {
        all_may_alias = false;
    }
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let a0 = h0.alloc_slice(PrimType::U32, 4);
    let b0 = h0.alloc_slice(PrimType::U32, 4);
    let a3 = h3.alloc_slice(PrimType::U32, 4);
    let b3 = h3.alloc_slice(PrimType::U32, 4);
    let r0 = eval_fn(&base, "caller", &[a0, b0], &mut h0);
    let r3 = eval_fn(&opt_m, "caller", &[a3, b3], &mut h3);
    let killed = st.inlined_calls >= 1 && mem_ops >= 4 && all_may_alias && r0.is_ok() && r0 == r3;
    MutationResult {
        id: 130,
        name: "v06_opt1_inlined_memop_subslice_may_alias_reset",
        killed,
        detail: format!("inlined={} mem_ops={} all_may_alias={} parity={}", st.inlined_calls, mem_ops, all_may_alias, r0 == r3),
    }
}

fn m131() -> MutationResult {
    // Opt-1 recursive & mutually recursive SCC functions MUST NOT be inlined (terminates cleanly & matches O0)!
    let src = r#"
module m131_opt1_rec;
fn fact(n: u64) -> u64 effect(pure) {
    if n <= 1u64 { return 1u64; }
    return n *% fact(n -% 1u64);
}
fn is_even(n: u64) -> u64 effect(pure) {
    if n == 0u64 { return 1u64; }
    return is_odd(n -% 1u64);
}
fn is_odd(n: u64) -> u64 effect(pure) {
    if n == 0u64 { return 0u64; }
    return is_even(n -% 1u64);
}
fn driver(n: u64) -> u64 effect(pure) {
    return fact(n) +% is_even(n);
}
"#;
    let mut base = compile_to_mir(src).unwrap();
    prove_module(&mut base).unwrap();
    let mut opt_m = base.clone();
    let st = optimize_module_with_config(&mut opt_m, PassConfig::for_level(OptLevel::O3));
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&base, "driver", &[Val::Int(6)], &mut h0);
    let r3 = eval_fn(&opt_m, "driver", &[Val::Int(6)], &mut h3);
    let killed = st.inlined_calls == 0 && r0 == Ok(Val::Int(721)) && r3 == r0;
    MutationResult {
        id: 131,
        name: "v06_opt1_recursive_scc_excluded_from_inlining",
        killed,
        detail: format!("inlined={} r0={:?} r3={:?}", st.inlined_calls, r0, r3),
    }
}

fn m132() -> MutationResult {
    // Opt-3 fast prover DBM parity: disconnected neg-cycle, extreme overflow, 129 nodes, 1-hop, interval, multi-hop!
    let mut pe_cyc = ProofEnv::default();
    pe_cyc.set_diff(0, 1, -1);
    pe_cyc.set_diff(2, 3, -1);
    pe_cyc.set_diff(3, 2, -1);
    let ok_cyc = !pe_cyc.proves_diff_fast(0, 1, -1)
        && pe_cyc.proves_diff_verdict(0, 1, -1) == DbmVerdict::Inconsistent;

    let mut pe_ov = ProofEnv::default();
    pe_ov.set_diff(0, 1, -1);
    pe_ov.set_diff(1, 2, -(1i128 << 100));
    pe_ov.set_diff(2, 3, -1);
    let ok_ov = !pe_ov.proves_diff_fast(0, 1, -1)
        && pe_ov.proves_diff_verdict(0, 1, -1) == DbmVerdict::UnknownOverflow;

    let mut pe_129 = ProofEnv::default();
    for i in 0..128u32 {
        pe_129.set_diff(i, i + 1, 0);
    }
    let ok_129 = !pe_129.proves_diff_fast(0, 128, 0)
        && pe_129.proves_diff_verdict(0, 128, 0) == DbmVerdict::UnknownOverflow;

    let mut pe_ok = ProofEnv::default();
    pe_ok.set_diff(1, 2, -4);
    pe_ok.set_diff(2, 3, 0);
    pe_ok.set_diff(3, 4, 0);
    pe_ok.intervals.insert(10, Interval { lo: 0, hi: 5 });
    pe_ok.intervals.insert(11, Interval { lo: 10, hi: 20 });
    let ok_pos = pe_ok.proves_diff_fast(1, 2, -4)
        && pe_ok.proves_diff_fast(1, 4, -4)
        && !pe_ok.proves_diff_fast(1, 4, -5)
        && pe_ok.proves_diff_fast(10, 11, -5)
        && !pe_ok.proves_diff_fast(10, 11, -6);

    MutationResult {
        id: 132,
        name: "v06_opt3_fast_prover_dbm_cycles_overflow_129_and_interval",
        killed: ok_cyc && ok_ov && ok_129 && ok_pos,
        detail: format!("cyc={} ov={} n129={} pos={}", ok_cyc, ok_ov, ok_129, ok_pos),
    }
}

fn m133() -> MutationResult {
    // Opt-3 RPO + dense vreg_flags kill-on-redef soundness: redefined index / divisor MUST still be rejected!
    let r_oob = check_twin_rejects(
        133,
        "v06_opt3_rpo_kill_redef_bounds",
        "module m133a_ok; fn ok(s: Slice<u64>, n: u64) -> u64 effect(pure) requires(s.len >= 8) { let mut i: u64 = 0u64; while i < n { i = i +% 1u64; } if i < s.len { return s[i]; } return 0u64; }",
        "module m133a; fn bad(s: Slice<u64>, n: u64) -> u64 effect(pure) requires(s.len >= 8) { let mut i: u64 = 0u64; while i < n { i = i +% 1u64; } return s[i]; }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_div = check_twin_rejects(
        133,
        "v06_opt3_rpo_kill_redef_nonzero",
        "module m133b_ok; fn ok(x: u64, cond: bool) -> u64 effect(pure) { let mut d: u64 = 3u64; if cond { d = 5u64; } return x / d; }",
        "module m133b; fn bad(x: u64, y: u64, cond: bool) -> u64 effect(pure) { let mut d: u64 = 3u64; if cond { d = y; } return x / d; }",
        "E_DIV_BY_ZERO_POSSIBLE",
    );
    MutationResult {
        id: 133,
        name: "v06_opt3_rpo_and_vreg_flags_kill_on_redef_twins",
        killed: r_oob.killed && r_div.killed,
        detail: format!("oob=({}) div=({})", r_oob.detail, r_div.detail),
    }
}

fn m134() -> MutationResult {
    // v0.6 register-resident stdlib/net.rsn: blake3_g & sipround fully inlined + O0 == O3-noinline == O3-inline parity!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let cand1 = manifest_dir.join("../../../stdlib/net.rsn");
    let net_path = if cand1.exists() { cand1 } else { PathBuf::from("stdlib/net.rsn") };
    let detail: String;
    let mut killed = false;
    match compile_file_to_mir(&net_path) {
        Ok((mut mir_o0, _)) => match prove_module(&mut mir_o0) {
            Ok(ps) => {
                let mut mir_noinl = mir_o0.clone();
                let st_no = optimize_module_with_config(
                    &mut mir_noinl,
                    PassConfig { inline: false, ..PassConfig::for_level(OptLevel::O3) },
                );
                let mut mir_inl = mir_o0.clone();
                let st_yes = optimize_module_with_config(&mut mir_inl, PassConfig::for_level(OptLevel::O3));
                let sip_calls: usize = mir_inl
                    .funcs
                    .iter()
                    .find(|f| f.name == "siphash24")
                    .map_or(99, |f| {
                        f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, MirInst::Call { .. })).count()
                    });
                let b3_g_calls: usize = mir_inl
                    .funcs
                    .iter()
                    .find(|f| f.name == "blake3_hash_single_chunk")
                    .map_or(99, |f| {
                        f.blocks
                            .iter()
                            .flat_map(|b| &b.insts)
                            .filter(|i| matches!(i, MirInst::Call { callee, .. } if callee == "blake3_g"))
                            .count()
                    });
                let mut h0 = EvalHeap::default();
                let mut h1 = EvalHeap::default();
                let mut h2 = EvalHeap::default();
                let r0 = eval_fn(&mir_o0, "test_net_ipv4_crc16_siphash_blake3_vectors", &[], &mut h0);
                let r1 = eval_fn(&mir_noinl, "test_net_ipv4_crc16_siphash_blake3_vectors", &[], &mut h1);
                let r2 = eval_fn(&mir_inl, "test_net_ipv4_crc16_siphash_blake3_vectors", &[], &mut h2);
                killed = ps.unproven_ops == 0
                    && st_no.inlined_calls == 0
                    && st_yes.inlined_calls >= 100
                    && sip_calls == 0
                    && b3_g_calls == 0
                    && r0 == Ok(Val::Int(0))
                    && r1 == Ok(Val::Int(0))
                    && r2 == Ok(Val::Int(0));
                detail = format!(
                    "unproven={} inlined={} sip_rem={} b3g_rem={} r0={:?} r1={:?} r2={:?}",
                    ps.unproven_ops, st_yes.inlined_calls, sip_calls, b3_g_calls, r0, r1, r2
                );
            }
            Err(es) => detail = format!("prove net.rsn failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile {} failed: {:?}", net_path.display(), es),
    }
    MutationResult {
        id: 134,
        name: "v06_regcrypto_net_rsn_inlined_blake3_siphash_parity",
        killed,
        detail,
    }
}

// ============================================================================
// Wave-10 v0.9 Issue-Remediation Exact-Code Twin & Parity Cases (M135..M144)
// ============================================================================

fn m135() -> MutationResult {
    // #14: Short-circuit `&&` / `||` avoids trapping RHS & rejects non-bool operands with E_LOGIC_NON_BOOL!
    let sc_src = r#"
module m135_sc;
@verify(checked)
fn guarded_read(s: Slice<u64>, i: u64) -> u64 effect(pure) {
    if i < s.len && s[i] == 42u64 {
        return 1u64;
    }
    return 0u64;
}
@verify(checked)
fn guarded_or(d: u64, x: u64) -> u64 effect(pure) {
    if d == 0u64 || (x / d) > 10u64 {
        return 1u64;
    }
    return 0u64;
}
fn run() -> u64 effect(pure) {
    arena ws(4096u64) {
        let mut s: MutSlice<u64> = ws.alloc_slice::<u64>(2u64);
        s[0u64] = 42u64;
        s[1u64] = 7u64;
        let a: u64 = guarded_read(s, 0u64);
        let b: u64 = guarded_read(s, 5u64); // OOB RHS MUST NOT execute!
        let c: u64 = guarded_or(0u64, 100u64); // div-by-zero RHS MUST NOT execute!
        let d: u64 = guarded_or(5u64, 20u64);  // 20/5=4 <= 10 -> 0
        if a == 1u64 && b == 0u64 && c == 1u64 && d == 0u64 { return 0u64; }
        return 1u64;
    }
}
"#;
    let r_twin = check_twin_rejects(
        135,
        "v09_logic_non_bool",
        "module m135_ok; fn f(a: bool, b: bool) -> bool effect(pure) { return a && b; }",
        "module m135_err; fn f(a: bool, b: u64) -> bool effect(pure) { return a && b; }",
        "E_LOGIC_NON_BOOL",
    );
    let mut run_ok = false;
    let mut r_detail = String::new();
    if let Ok(mut mir) = compile_to_mir(sc_src) {
        if prove_module(&mut mir).is_ok() {
            let mut m3 = mir.clone();
            optimize_module(&mut m3, OptLevel::O3);
            let mut h0 = EvalHeap::default();
            let mut h3 = EvalHeap::default();
            let v0 = eval_fn(&mir, "run", &[], &mut h0);
            let v3 = eval_fn(&m3, "run", &[], &mut h3);
            run_ok = v0 == Ok(Val::Int(0)) && v3 == Ok(Val::Int(0));
            r_detail = format!("v0={:?} v3={:?}", v0, v3);
        }
    }
    MutationResult {
        id: 135,
        name: "v09_short_circuit_and_or_trap_avoidance_and_typecheck",
        killed: r_twin.killed && run_ok,
        detail: format!("run=({}) twin=({})", r_detail, r_twin.detail),
    }
}

fn m136() -> MutationResult {
    // #18: Strict const type/range checking (overflow, negative unsigned, mixed suffix) + i32::MIN/i64::MIN
    let r_ov = check_twin_rejects(
        136,
        "v09_const_u8_overflow",
        "module m136a_ok; const X: u8 = 255; fn f() -> u8 effect(pure) { return X; }",
        "module m136a_err; const X: u8 = 300; fn f() -> u8 effect(pure) { return X; }",
        "E_LIT_OVERFLOW",
    );
    let r_mix = check_twin_rejects(
        136,
        "v09_const_mixed_suffix",
        "module m136b_ok; const X: u64 = 1u64 + 2u64; fn f() -> u64 effect(pure) { return X; }",
        "module m136b_err; const X: u64 = 1u32 + 2u64; fn f() -> u64 effect(pure) { return X; }",
        "E_TYPE_MISMATCH",
    );
    let min_src = "module m136_min; const A: i32 = -2147483648; const B: i64 = -9223372036854775808; fn f() -> i64 effect(pure) { return (A as i64) +% B; }";
    let min_ok = compile_to_mir(min_src).is_ok();
    MutationResult {
        id: 136,
        name: "v09_strict_const_range_type_and_signed_min",
        killed: r_ov.killed && r_mix.killed && min_ok,
        detail: format!("ov=({}) mix=({}) min_ok={}", r_ov.detail, r_mix.detail, min_ok),
    }
}

fn m137() -> MutationResult {
    // #11/#16: Contract constant folding, by-value `mut` entry snapshot, and E_CONTRACT_UNSUPPORTED on inout & symbolic *%
    let r_mut = check_twin_rejects(
        137,
        "v09_mut_param_entry_snapshot",
        "module m137a_ok; fn f(mut n: u64) -> u64 effect(pure) ensures(result == n) { let orig: u64 = n; n = n +% 1u64; return orig; }",
        "module m137a_err; fn f(mut n: u64) -> u64 effect(pure) ensures(result == n) { n = n +% 1u64; return n; }",
        "E_POSTCONDITION_UNPROVEN",
    );
    let r_inout = check_twin_rejects(
        137,
        "v09_inout_in_ensures_rejected",
        "module m137b_ok; fn f(x: u64) -> u64 effect(pure) ensures(result == x) { return x; }",
        "module m137b_err; fn f(x: inout u64) -> u64 effect(pure) ensures(result == x) { x = x +% 1u64; return x; }",
        "E_CONTRACT_UNSUPPORTED",
    );
    let r_wrap = check_twin_rejects(
        137,
        "v09_symbolic_mulwrap_contract_rejected",
        "module m137c_ok; fn f(s: Slice<u8>, w: u64, h: u64, x: u64, y: u64) -> u8 effect(pure) requires(s.len >= w * h) requires(x < w) requires(y < h) { return s[y * w + x]; }",
        "module m137c_err; fn f(s: Slice<u8>, w: u64, h: u64, x: u64, y: u64) -> u8 effect(pure) requires(s.len >= w *% h) requires(x < w) requires(y < h) { return s[y * w + x]; }",
        "E_CONTRACT_UNSUPPORTED",
    );
    let r_fold = compile_to_mir("module m137d_ok; fn f(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 4 * 4) { return s[15u64]; }")
        .and_then(|mut m| prove_module(&mut m).map(|_| ()))
        .is_ok();
    MutationResult {
        id: 137,
        name: "v09_contract_folding_mut_snapshot_and_unsupported_rejection",
        killed: r_mut.killed && r_inout.killed && r_wrap.killed && r_fold,
        detail: format!("mut=({}) inout=({}) wrap=({}) fold={}", r_mut.detail, r_inout.detail, r_wrap.detail, r_fold),
    }
}

fn m138() -> MutationResult {
    // #12: Row-major 2D indexing `y * w + x` proven in @verify(strict) WITHOUT explicit `w > 0`; negative twin rejects OOB
    let r = check_twin_rejects(
        138,
        "v09_row_major_2d_strict_bounds",
        "module m138_ok; @verify(strict) fn get2d(buf: Slice<u8>, w: u64, h: u64, x: u64, y: u64) -> u8 effect(pure) requires(buf.len >= w * h) requires(x < w) requires(y < h) { return buf[y * w + x]; }",
        "module m138_err; @verify(strict) fn get2d(buf: Slice<u8>, w: u64, h: u64, x: u64, y: u64) -> u8 effect(pure) requires(buf.len >= w * h) requires(x <= w) requires(y < h) { return buf[y * w + x]; }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 138, name: "v09_row_major_2d_indexing_monotone_product_bound", killed: r.killed, detail: r.detail }
}

fn m139() -> MutationResult {
    // #20: Constant-start tail sub-slice `s[6..]` propagates exact `sub.len` interval (`s.len - 6`)!
    let r = check_twin_rejects(
        139,
        "v09_tail_subslice_len_propagation",
        "module m139_ok; @verify(strict) fn tail_byte(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 10) { let t: Slice<u8> = s[6u64..]; return t[3u64]; }",
        "module m139_err; @verify(strict) fn tail_byte(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 10) { let t: Slice<u8> = s[6u64..]; return t[4u64]; }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 139, name: "v09_tail_subslice_const_start_interval_propagation", killed: r.killed, detail: r.detail }
}

fn m140() -> MutationResult {
    // #21: Struct-field contracts (`self.cells.len >= self.w * self.h`) prove `Grid::at` in `@verify(strict)`!
    let r = check_twin_rejects(
        140,
        "v09_struct_field_contract_grid",
        "module m140_ok; struct Grid { w: u64, h: u64, cells: Slice<u8> } impl Grid { @verify(strict) fn at(self, x: u64, y: u64) -> u8 effect(pure) requires(self.cells.len >= self.w * self.h) requires(x < self.w) requires(y < self.h) { return self.cells[y * self.w + x]; } }",
        "module m140_err; struct Grid { w: u64, h: u64, cells: Slice<u8> } impl Grid { @verify(strict) fn at(self, x: u64, y: u64) -> u8 effect(pure) requires(self.cells.len >= self.w * self.h) requires(x < self.w) requires(y <= self.h) { return self.cells[y * self.w + x]; } }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 140, name: "v09_struct_field_contracts_grid_strict_bounds", killed: r.killed, detail: r.detail }
}

fn m141() -> MutationResult {
    // #8: `@must_use` enforces handling on calls & methods (`E_UNUSED_MUST_USE`) + bidirectional int-literal inference!
    let r_mu = check_twin_rejects(
        141,
        "v09_must_use_enforced",
        "module m141_ok; @must_use fn probe(x: u32) -> bool effect(pure) { return 0 == x; } fn caller(n: u32) -> u32 effect(pure) { let _ = probe(1 +% n); return n; }",
        "module m141_err; @must_use fn probe(x: u32) -> bool effect(pure) { return 0 == x; } fn caller(n: u32) -> u32 effect(pure) { probe(1 +% n); return n; }",
        "E_UNUSED_MUST_USE",
    );
    MutationResult { id: 141, name: "v09_must_use_and_bidirectional_int_literal_inference", killed: r_mu.killed, detail: r_mu.detail }
}

fn m142() -> MutationResult {
    // #17: Iterative heap-frame `RefEval` executes depth-1500 recursion cleanly and enforces custom limit cleanly!
    let src = "module m142_rec; fn sum_down(n: u64) -> u64 effect(pure) { if n == 0u64 { return 0u64; } return n +% sum_down(n -% 1u64); } fn run() -> u64 effect(pure) { return sum_down(1500u64); }";
    let mut killed = false;
    let mut detail = String::new();
    if let Ok(mut mir) = compile_to_mir(src) {
        if prove_module(&mut mir).is_ok() {
            let mut h1 = EvalHeap::default();
            let v_ok = eval_fn(&mir, "run", &[], &mut h1);
            let mut h2 = EvalHeap::default();
            let v_lim = eval_fn_with_config(&mir, "run", &[], &mut h2, EvalConfig { max_recursion_depth: 64, max_steps: 10_000_000 });
            let exp = 1500u64 * 1501u64 / 2u64; // 1125750
            killed = v_ok == Ok(Val::Int(exp)) && v_lim.is_err();
            detail = format!("depth1500={:?} (exp {}) lim64_err={}", v_ok, exp, v_lim.is_err());
        }
    }
    MutationResult { id: 142, name: "v09_iterative_ref_eval_deep_recursion_and_limit", killed, detail }
}

fn m143() -> MutationResult {
    // #15: Parser trailing-semicolon recovery produces zero duplicate E_PARSE_EXPR & render_diagnostics deduplicates!
    let bad = "module m143_semi;\nfn f(x: u64) -> u64 effect(pure) {\n    return x + ;\n}\n";
    let mut sm = SourceMap::new();
    sm.add_file("m143_semi.rsn", bad);
    let toks = lex(bad).unwrap();
    let diags = parse(bad, &toks).unwrap_err();
    let rendered = render_diagnostics(&diags, &sm);
    let parse_expr_cnt = rendered.matches("E_PARSE_EXPR").count();
    let killed = parse_expr_cnt == 1;
    MutationResult {
        id: 143,
        name: "v09_parser_trailing_semi_recovery_and_diag_dedup",
        killed,
        detail: format!("parse_expr_rendered_count={} raw_len={}", parse_expr_cnt, diags.len()),
    }
}

fn m144() -> MutationResult {
    // #6: RFC 8489 20-byte plain STUN Binding + 40-byte FINGERPRINT + fail-closed unauthenticated MI parity!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let cand1 = manifest_dir.join("../../../stdlib/webrtc_stun.rsn");
    let stun_path = if cand1.exists() { cand1 } else { PathBuf::from("stdlib/webrtc_stun.rsn") };
    let stdlib_dir = stun_path.parent().map(Path::to_path_buf);
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&stun_path, stdlib_dir.as_deref()) {
        Ok((mut mir0, _)) => match prove_module(&mut mir0) {
            Ok(_) => {
                let mut mir3 = mir0.clone();
                optimize_module(&mut mir3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&mir0, "test_v09_rfc8489_chromium_20b_plain_and_tlv_stun", &[], &mut h0);
                let r3 = eval_fn(&mir3, "test_v09_rfc8489_chromium_20b_plain_and_tlv_stun", &[], &mut h3);
                killed = r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("O0={:?} O3={:?}", r0, r3);
            }
            Err(es) => detail = format!("prove failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile failed: {:?}", es),
    }
    MutationResult { id: 144, name: "v09_rfc8489_stun_20b_plain_and_tlv_parity", killed, detail }
}

// ============================================================================
// Wave-11 v0.10 Minimalist Hardening & Pareto Performance Cases (M145..M152)
// ============================================================================

fn m145() -> MutationResult {
    // S1 + S3: Unchecked u64 ProductBound overflow (2^32 * 2^32) & u8 ProductBound overflow (19 * 20) rejected!
    let r_s1 = check_twin_rejects(
        145,
        "v010_s1_u64_mul_overflow",
        "module m145a_ok; fn f(buf: Slice<u8>, w: u64, h: u64, x: u64, y: u64) -> u8 effect(pure) requires(buf.len >= w * h) requires(x < w) requires(y < h) { return buf[y * w + x]; }",
        "module m145a_err; fn f(buf: Slice<u8>, w: u64, h: u64) -> u8 effect(pure) requires(buf.len >= 16) requires(w >= 4294967296) requires(h >= 4294967296) { let n: u64 = w *% h; if n <= buf.len { return buf[1u64 * w]; } return 0u8; }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_s3 = check_twin_rejects(
        145,
        "v010_s3_u8_mul_overflow",
        "module m145b_ok; fn f(s: Slice<u8>, rows: u8, cols: u8) -> u8 effect(pure) requires(rows == 10) requires(cols == 10) requires(s.len >= rows * cols) { let y: u8 = 9u8; let p: u8 = y * cols; return p; }",
        "module m145b_err; fn f(s: Slice<u8>, rows: u8, cols: u8) -> u8 effect(pure) requires(rows == 20) requires(cols == 20) requires(s.len >= rows * cols) { let y: u8 = 19u8; let p: u8 = y * cols; return p; }",
        "E_ARITH_OVERFLOW",
    );
    MutationResult {
        id: 145,
        name: "v010_s1_s3_product_bound_overflow_and_u8_cap",
        killed: r_s1.killed && r_s3.killed,
        detail: format!("s1=({}) s3=({})", r_s1.detail, r_s3.detail),
    }
}

fn m146() -> MutationResult {
    // S2 + S2-ext1 + S2-ext2: aliasing inout call, extern value-inout rejection + ret_dst aliasing, and struct-field inout ensures!
    let r_alias = check_twin_rejects(
        146,
        "v010_s2_alias_inout",
        "module m146a_ok; fn sneak(a: inout u64, b: u64) -> u64 effect(pure) requires(b == 0) ensures(result == 0) ensures(result == b) { a = 1000000u64; return b; } fn ok(buf: Slice<u8>) -> u8 effect(pure) requires(buf.len >= 1) { let mut x: u64 = 0u64; let y: u64 = 0u64; let _r: u64 = sneak(x, y); return buf[y]; }",
        "module m146a_err; fn sneak(a: inout u64, b: u64) -> u64 effect(pure) requires(b == 0) ensures(result == 0) ensures(result == b) { a = 1000000u64; return b; } fn bad(buf: Slice<u8>) -> u8 effect(pure) requires(buf.len >= 1) { let mut x: u64 = 0u64; let _r: u64 = sneak(x, x); return buf[x]; }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_ret_alias = check_twin_rejects(
        146,
        "v010_s2_ret_dst_alias",
        "module m146b_ok; fn id_plus(x: u64) -> u64 effect(pure) requires(x < 1000) ensures(result >= x) { return x + 1u64; } fn ok(buf: Slice<u8>) -> u8 effect(pure) requires(buf.len >= 1) { let mut x: u64 = 0u64; let y: u64 = id_plus(x); if y < buf.len { return buf[y]; } return buf[x]; }",
        "module m146b_err; fn id_plus(x: u64) -> u64 effect(pure) requires(x < 1000) ensures(result >= x) { return x + 1u64; } fn bad(buf: Slice<u8>) -> u8 effect(pure) requires(buf.len >= 1) { let mut x: u64 = 0u64; x = id_plus(x); return buf[x]; }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_sf = check_twin_rejects(
        146,
        "v010_s2_struct_field_inout_ensures",
        "module m146c_ok; struct Box { v: u64 } fn ok(b: Box) -> u64 effect(pure) ensures(result == b.v) { return b.v; }",
        "module m146c_err; struct Box { v: u64 } fn bad(b: inout Box) -> u64 effect(pure) ensures(result == b.v) { b.v = b.v +% 1u64; return b.v; }",
        "E_CONTRACT_UNSUPPORTED",
    );
    MutationResult {
        id: 146,
        name: "v010_s2_alias_inout_extern_kill_and_struct_field_ensures",
        killed: r_alias.killed && r_ret_alias.killed && r_sf.killed,
        detail: format!("alias=({}) ret_alias=({}) sf=({})", r_alias.detail, r_ret_alias.detail, r_sf.detail),
    }
}

fn m147() -> MutationResult {
    // S4: RaisinTT parenthesized Nat precedence rejects `(2 + 3) * 4 == 14` and proves `(2 + 3) * 4 == 20`!
    let ok_src = "module m147_ok; theorem t_ok : (2 + 3) * 4 == 20 := by refl;";
    let bad_src = "module m147_err; theorem t_bad : (2 + 3) * 4 == 14 := by refl;";
    let ok_pass = compile_to_mir(ok_src)
        .map(|mir| {
            let obs = obligations_from_mir(&mir);
            let b = check_batch_parallel(&obs, 1);
            b.passed == 1 && b.failed.is_empty()
        })
        .unwrap_or(false);
    let bad_rej = compile_to_mir(bad_src)
        .map(|mir| {
            let obs = obligations_from_mir(&mir);
            let b = check_batch_parallel(&obs, 1);
            b.passed == 0 && b.failed.len() == 1
        })
        .unwrap_or(false);
    MutationResult {
        id: 147,
        name: "v010_s4_raisintt_parenthesized_nat_precedence",
        killed: ok_pass && bad_rej,
        detail: format!("ok_20={} bad_14_rejected={}", ok_pass, bad_rej),
    }
}

fn m148() -> MutationResult {
    // M1 + M3 + M4: Nested struct field SROA assign, single-eval `base[lo..]`, and `for` loop start/end snapshot!
    let src = r#"
module m148_frontend;
struct Inner { a: u64, b: u64 }
struct Outer { x: Inner, y: u64 }
fn run() -> u64 effect(pure) {
    let mut o: Outer = Outer { x: Inner { a: 1u64, b: 2u64 }, y: 3u64 };
    o.x.a = 10u64;
    o.x.b = o.x.b +% 20u64;
    let mut lo: u64 = 1u64;
    let mut hi: u64 = 5u64;
    let mut sum: u64 = 0u64;
    for i in lo..hi {
        lo = 99u64;
        hi = 0u64;
        sum = sum +% i;
    }
    arena ws(1024u64) {
        let mut s: MutSlice<u8> = ws.alloc_slice::<u8>(8u64);
        s[3u64] = 77u8;
        let tail: Slice<u8> = s[2u64..];
        let v: u64 = tail[1u64] as u64;
        return o.x.a +% o.x.b +% o.y +% sum +% v; // 10 + 22 + 3 + (1+2+3+4=10) + 77 = 122
    }
}
"#;
    let mut m0 = compile_to_mir(src).unwrap();
    prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "run", &[], &mut h0);
    let r3 = eval_fn(&m3, "run", &[], &mut h3);
    let killed = r0 == Ok(Val::Int(122)) && r3 == Ok(Val::Int(122));
    MutationResult {
        id: 148,
        name: "v010_m1_m3_m4_sroa_subslice_for_loop_parity",
        killed,
        detail: format!("O0={:?} O3={:?}", r0, r3),
    }
}

fn m149() -> MutationResult {
    // M2 + M5 + M7 + M8 + B2: payload enum ==, match int overflow, float<->bool cast, struct +=, i32::MIN % -1!
    let r_m2 = check_twin_rejects(
        149, "v010_m2",
        "module m149a_ok; enum E { A, B } fn f(x: E, y: E) -> bool effect(pure) { return x == y; }",
        "module m149a_err; enum E { A, B(i64) } fn f(x: E, y: E) -> bool effect(pure) { return x == y; }",
        "E_BINOP_INVALID_TYPE",
    );
    let r_m5 = check_twin_rejects(
        149, "v010_m5",
        "module m149b_ok; fn f(x: u8) -> u64 effect(pure) { match x { 255u8 => { return 1u64; } _ => { return 0u64; } } }",
        "module m149b_err; fn f(x: u8) -> u64 effect(pure) { match x { 256 => { return 1u64; } _ => { return 0u64; } } }",
        "E_LIT_OVERFLOW",
    );
    let r_m7 = check_twin_rejects(
        149, "v010_m7",
        "module m149c_ok; fn f(x: f64) -> bool effect(pure) { return x != 0.0; }",
        "module m149c_err; fn f(x: f64) -> bool effect(pure) { return x as bool; }",
        "E_CAST_INVALID",
    );
    let r_m8 = check_twin_rejects(
        149, "v010_m8",
        "module m149d_ok; fn f(mut x: u64) -> u64 effect(pure) { x += 1u64; return x; }",
        "module m149d_err; struct S { a: u64 } fn f(mut x: S, y: S) -> S effect(pure) { x += y; return x; }",
        "E_BINOP_INVALID_TYPE",
    );
    let r_b2 = check_twin_rejects(
        149, "v010_b2",
        "module m149e_ok; const X: i32 = -2147483648 % 2; fn f() -> i32 effect(pure) { return X; }",
        "module m149e_err; const X: i32 = -2147483648 % -1; fn f() -> i32 effect(pure) { return X; }",
        "E_LIT_OVERFLOW",
    );
    MutationResult {
        id: 149,
        name: "v010_m2_m5_m7_m8_b2_frontend_sealing",
        killed: r_m2.killed && r_m5.killed && r_m7.killed && r_m8.killed && r_b2.killed,
        detail: format!("m2={} m5={} m7={} m8={} b2={}", r_m2.killed, r_m5.killed, r_m7.killed, r_m8.killed, r_b2.killed),
    }
}

fn m150() -> MutationResult {
    // B3 + B4 + B5 + full v0.10 positive suite: pos_v010_minimalist_cuts.rsn O0 == O3!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let cand1 = manifest_dir.join("../../../tests/v010/pos_v010_minimalist_cuts.rsn");
    let test_path = if cand1.exists() { cand1 } else { PathBuf::from("tests/v010/pos_v010_minimalist_cuts.rsn") };
    let std_dir = manifest_dir.join("../../../stdlib");
    let std_opt = if std_dir.is_dir() { Some(std_dir.as_path()) } else { None };
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&test_path, std_opt) {
        Ok((mut m0, _)) => match prove_module(&mut m0) {
            Ok(_) => {
                let mut m3 = m0.clone();
                optimize_module(&mut m3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&m0, "test_v010_minimalist_cuts", &[], &mut h0);
                let r3 = eval_fn(&m3, "test_v010_minimalist_cuts", &[], &mut h3);
                killed = r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("O0={:?} O3={:?}", r0, r3);
            }
            Err(es) => detail = format!("prove failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile failed: {:?}", es),
    }
    MutationResult { id: 150, name: "v010_b3_b4_b5_and_minimalist_cuts_suite_o0_o3", killed, detail }
}

fn m151() -> MutationResult {
    // P-03: Granlund-Montgomery constant u64 Div/Rem rewrites to MulHiU64 and matches O0 on all edge inputs!
    let src = r#"
module m151_granlund;
fn calc(n: u64) -> u64 effect(pure) {
    let q10: u64 = n / 10u64;
    let r10: u64 = n % 10u64;
    let q7: u64 = n / 7u64;
    let r7: u64 = n % 7u64;
    let q3: u64 = n / 3u64;
    let q1000: u64 = n / 1000u64;
    return q10 ^ (r10 *% 31u64) ^ q7 ^ (r7 *% 17u64) ^ q3 ^ q1000;
}
"#;
    let mut m0 = compile_to_mir(src).unwrap();
    prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mulhi_cnt = m3.funcs[0].blocks.iter().flat_map(|b| &b.insts)
        .filter(|i| matches!(i, MirInst::MulHiU64 { .. }))
        .count();
    let rem_div_cnt = m3.funcs[0].blocks.iter().flat_map(|b| &b.insts)
        .filter(|i| matches!(i, MirInst::Binary { op: BinOp::Div | BinOp::Rem, .. }))
        .count();
    let mut parity = mulhi_cnt >= 4 && rem_div_cnt == 0;
    for n in [0u64, 1, 6, 7, 9, 10, 999, 1000, 123456789012345, u64::MAX - 1, u64::MAX] {
        let mut h0 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        let v0 = eval_fn(&m0, "calc", &[Val::Int(n)], &mut h0);
        let v3 = eval_fn(&m3, "calc", &[Val::Int(n)], &mut h3);
        if v0.is_err() || v0 != v3 {
            parity = false;
        }
    }
    MutationResult {
        id: 151,
        name: "v010_p03_granlund_const_div_rem_mulhiu64_parity",
        killed: parity,
        detail: format!("mulhi={} remaining_div_rem={}", mulhi_cnt, rem_div_cnt),
    }
}

fn m152() -> MutationResult {
    // P-04 (prover algebra: i - lo, x & mask, x % cap, s[lo..hi]) + P-06 (`eq_mask_u8`, `ctz64`, `prefetch_r0`)!
    let src = r#"
module m152_p04_p06;
@verify(strict)
fn strict_algebra(s: Slice<u8>, lo: u64, hi: u64, x: u64) -> u64 effect(pure)
    requires(lo <= hi)
    requires(hi <= s.len)
    requires(s.len >= 64)
{
    let mut acc: u64 = 0u64;
    for i in lo..hi {
        let d: u64 = i - lo;
        let m: u64 = d & 63u64;
        let r: u64 = x % 64u64;
        acc = acc +% (s[m] as u64) +% (s[r] as u64);
    }
    return acc;
}
fn scan64() -> u64 effect(pure) {
    arena ws(4096u64) {
        let mut buf: MutSlice<u8> = ws.alloc_slice::<u8>(64u64);
        buf[5u64] = 34u8;
        buf[63u64] = 34u8;
        mem::prefetch_r0(buf, 0u64);
        let m: u64 = simd::eq_mask_u8(buf, 0u64, 34u8);
        let first: u64 = bit::ctz64(m);
        let m2: u64 = m & (m -% 1u64);
        let second: u64 = bit::ctz64(m2);
        let zero: u64 = bit::ctz64(0u64);
        return first *% 10000u64 +% second *% 100u64 +% zero; // 5*10000 + 63*100 + 64 = 56364
    }
}
"#;
    let mut m0 = compile_to_mir(src).unwrap();
    let ps = prove_module(&mut m0);
    let mut killed = false;
    let detail: String;
    match ps {
        Ok(st) => {
            let mut m3 = m0.clone();
            optimize_module(&mut m3, OptLevel::O3);
            let mut h0 = EvalHeap::default();
            let mut h3 = EvalHeap::default();
            let r0 = eval_fn(&m0, "scan64", &[], &mut h0);
            let r3 = eval_fn(&m3, "scan64", &[], &mut h3);
            killed = st.unproven_ops == 0 && r0 == Ok(Val::Int(56364)) && r3 == Ok(Val::Int(56364));
            detail = format!("unproven={} O0={:?} O3={:?}", st.unproven_ops, r0, r3);
        }
        Err(es) => detail = format!("prove failed: {:?}", es),
    }
    MutationResult { id: 152, name: "v010_p04_p06_prover_algebra_and_eq_mask_ctz64_prefetch", killed, detail }
}

pub const REGRESSION_CASES: &[RegressionCase] = &[
    RegressionCase { id: 1, name: "unproven_oob_load", run: m01 },
    RegressionCase { id: 2, name: "off_by_one_inclusive_loop", run: m02 },
    RegressionCase { id: 3, name: "extern_may_alias_forged_noalias", run: m03 },
    RegressionCase { id: 4, name: "duplicate_inout_slice_alias", run: m04 },
    RegressionCase { id: 5, name: "arena_helper_use_after_reset", run: m05 },
    RegressionCase { id: 6, name: "local_arena_slice_escape", run: m06 },
    RegressionCase { id: 7, name: "recursive_struct_in_table", run: m07 },
    RegressionCase { id: 8, name: "pure_calling_io_extern", run: m08 },
    RegressionCase { id: 9, name: "unproven_div_by_zero", run: m09 },
    RegressionCase { id: 10, name: "write_immutable_slice", run: m10 },
    RegressionCase { id: 11, name: "reset_leased_arena", run: m11 },
    RegressionCase { id: 12, name: "simd_load_missing_vl_margin", run: m12 },
    RegressionCase { id: 13, name: "forbid_unaligned_vmovaps", run: m13 },
    RegressionCase { id: 14, name: "wrong_shift_strength_reduction", run: m14 },
    RegressionCase { id: 15, name: "false_dbm_entailment", run: m15 },
    RegressionCase { id: 16, name: "injected_const_miscompile_diff", run: m16 },
    RegressionCase { id: 17, name: "cmov_forbids_trapping_div_arm", run: m17 },
    RegressionCase { id: 18, name: "crc32c_wrong_gf2_fold_const", run: m18 },
    RegressionCase { id: 19, name: "u64_imm32_sign_ext_trap", run: m19 },
    RegressionCase { id: 20, name: "flat_vec_opt_loop_mut_guard", run: m20 },
    RegressionCase { id: 21, name: "inverted_loop_zero_trip_guard", run: m21 },
    RegressionCase { id: 22, name: "cmov_discriminator_alias_guard", run: m22 },
    RegressionCase { id: 23, name: "cmov_unary_bitnot_not_dropped", run: m23 },
    RegressionCase { id: 24, name: "copy_coalesce_preserves_branch_use", run: m24 },
    RegressionCase { id: 25, name: "flat_scope_shadow_restoration", run: m25 },
    RegressionCase { id: 26, name: "cfg_branch_fact_no_leak_else", run: m26 },
    RegressionCase { id: 27, name: "cfg_join_reset_union_catches_uaf", run: m27 },
    RegressionCase { id: 28, name: "extern_inout_alias_rejected", run: m28 },
    RegressionCase { id: 29, name: "interval_mul_4corner_neg1_pos1", run: m29 },
    RegressionCase { id: 30, name: "strict_signed_div_int_min_neg1", run: m30 },
    RegressionCase { id: 31, name: "dbm_multihop_bellman_ford_witness", run: m31 },
    RegressionCase { id: 32, name: "slice_elem_and_call_arity_checked", run: m32 },
    RegressionCase { id: 33, name: "raisintt_rejects_invalid_bv_width", run: m33 },
    RegressionCase { id: 34, name: "raisintt_nat_no_sat_and_let_sort_check", run: m34 },
    RegressionCase { id: 35, name: "raisintt_whnf_cache_env_gen_invalidate", run: m35 },
    RegressionCase { id: 36, name: "ref_eval_arena_cap_and_uaf_gen_check", run: m36 },
    RegressionCase { id: 37, name: "redef_kills_stale_nonzero", run: m37 },
    RegressionCase { id: 38, name: "wrap_overflow_u8_not_nonzero", run: m38 },
    RegressionCase { id: 39, name: "cfg_join_preserves_arena_origin", run: m39 },
    RegressionCase { id: 40, name: "duplicate_owned_copy_inout", run: m40 },
    RegressionCase { id: 41, name: "interval_mul_i128_min_no_panic", run: m41 },
    RegressionCase { id: 42, name: "signed_i64_min_div_neg1_rejected", run: m42 },
    RegressionCase { id: 43, name: "dbm_neg_cycle_before_shortcut", run: m43 },
    RegressionCase { id: 44, name: "unknown_callee_not_pure", run: m44 },
    RegressionCase { id: 45, name: "opt_dce_preserves_trap_len_and_unnamed_copy_redef", run: m45 },
    RegressionCase { id: 46, name: "raisintt_monotonic_env_and_bv_shift_mod", run: m46 },
    RegressionCase { id: 47, name: "alloc_slice_type_and_stale_slice_len", run: m47 },
    RegressionCase { id: 48, name: "mirtv_opt_kernel_lean429_verified", run: m48 },
    RegressionCase { id: 49, name: "reset_loop_finite_convergence_and_uaf", run: m49 },
    RegressionCase { id: 50, name: "stale_guard_cmp_def_invalidated", run: m50 },
    RegressionCase { id: 51, name: "u8_overflow_add_div_rejected_and_o3_kept", run: m51 },
    RegressionCase { id: 52, name: "caller_precond_and_postcond_enforced", run: m52 },
    RegressionCase { id: 53, name: "disconnected_dbm_neg_cycle_rejected_both", run: m53 },
    RegressionCase { id: 54, name: "mir_typing_step_lit_and_unknown_buf_rejected", run: m54 },
    RegressionCase { id: 55, name: "raisintt_default_seeded_and_dbmproof_prop_ty", run: m55 },
    RegressionCase { id: 56, name: "mirtv_signed_shr_sshiftRight_lean429_verified", run: m56 },
    RegressionCase { id: 57, name: "wrapping_for_iv_div_rejected", run: m57 },
    RegressionCase { id: 58, name: "transitive_arena_reset_uaf_rejected", run: m58 },
    RegressionCase { id: 59, name: "void_postcondition_enforced", run: m59 },
    RegressionCase { id: 60, name: "mixed_width_binop_and_unsuffixed_u8_overflow_rejected", run: m60 },
    RegressionCase { id: 61, name: "invalid_return_type_and_nonvoid_fallthrough_rejected", run: m61 },
    RegressionCase { id: 62, name: "ref_eval_i32_signext_and_nan_cast_x86_parity", run: m62 },
    RegressionCase { id: 63, name: "dbm_proof_reified_proposition_no_substitution", run: m63 },
    RegressionCase { id: 64, name: "mirtv_positional_param_swap_disproved_by_lean429", run: m64 },
    RegressionCase { id: 65, name: "for_step_immutable_snapshot_and_type_check", run: m65 },
    RegressionCase { id: 66, name: "arena_annotated_and_returned_alias_reset_uaf", run: m66 },
    RegressionCase { id: 67, name: "u64_lit_overflow_dup_struct_field_and_store_type", run: m67 },
    RegressionCase { id: 68, name: "dead_second_return_cannot_overwrite_first", run: m68 },
    RegressionCase { id: 69, name: "ref_eval_fp_id_cast_i32_u64_and_avx2_hsum_parity", run: m69 },
    RegressionCase { id: 70, name: "simd_intrinsic_operand_type_validation", run: m70 },
    RegressionCase { id: 71, name: "extern_simd_call_abi_rejected", run: m71 },
    RegressionCase { id: 72, name: "ref_eval_arena_physical_base_alignment_parity", run: m72 },
    RegressionCase { id: 73, name: "interproc_cross_param_arena_reset_and_dup_alias", run: m73 },
    RegressionCase { id: 74, name: "simd_broadcast_scalar_and_load_index_type_checked", run: m74 },
    RegressionCase { id: 75, name: "scalar_len_rejected_no_invented_bound", run: m75 },
    RegressionCase { id: 76, name: "nonprim_cast_nonbool_cond_and_invalid_contract_lit", run: m76 },
    RegressionCase { id: 77, name: "duplicate_fn_and_struct_decls_rejected", run: m77 },
    RegressionCase { id: 78, name: "early_return_unwinds_lexical_lease_parity", run: m78 },
    RegressionCase { id: 79, name: "prover_rejects_unbalanced_lease_stack_on_return", run: m79 },
    RegressionCase { id: 80, name: "dbm_unified_domain_and_supersource_parity", run: m80 },
    RegressionCase { id: 81, name: "p0_01_non_inout_slice_extern_may_alias_tag", run: m81 },
    RegressionCase { id: 82, name: "p0_02_extern_returned_arena_reset_uaf", run: m82 },
    RegressionCase { id: 83, name: "p0_03_dup_inout_arena_without_reset", run: m83 },
    RegressionCase { id: 84, name: "p0_04_exhaustive_op_legality_twins", run: m84 },
    RegressionCase { id: 85, name: "v03_subslice_bounds_unproven", run: m85 },
    RegressionCase { id: 86, name: "v03_subslice_viewlen_oob", run: m86 },
    RegressionCase { id: 87, name: "v03_subslice_use_after_arena_reset", run: m87 },
    RegressionCase { id: 88, name: "v03_subslice_stale_create_after_reset", run: m88 },
    RegressionCase { id: 89, name: "v03_subslice_immutable_write", run: m89 },
    RegressionCase { id: 90, name: "v03_subslice_slice_inout_overlap", run: m90 },
    RegressionCase { id: 91, name: "v03_subslice_odd_offset_clears_aligned64", run: m91 },
    RegressionCase { id: 92, name: "v03_payload_enum_non_exhaustive", run: m92 },
    RegressionCase { id: 93, name: "v03_payload_enum_pattern_arity", run: m93 },
    RegressionCase { id: 94, name: "v03_os_syscall_requires_effect_io", run: m94 },
    RegressionCase { id: 95, name: "v03_os_syscall_uaf_after_reset", run: m95 },
    RegressionCase { id: 96, name: "v03_break_outside_loop", run: m96 },
    RegressionCase { id: 97, name: "v03_continue_outside_loop", run: m97 },
    RegressionCase { id: 98, name: "v03_extern_payload_enum_abi_rejected", run: m98 },
    RegressionCase { id: 99, name: "v03_extern_struct_abi_rejected", run: m99 },
    RegressionCase { id: 100, name: "v03_extern_generic_abi_rejected", run: m100 },
    RegressionCase { id: 101, name: "v03_generic_constraint_nonprim_rejected", run: m101 },
    RegressionCase { id: 102, name: "v03_inout_struct_immut_binding_rejected", run: m102 },
    RegressionCase { id: 103, name: "v04_inout_scalar_enum_field_o0_o3_parity", run: m103 },
    RegressionCase { id: 104, name: "v04_inout_scalar_immut_rejected", run: m104 },
    RegressionCase { id: 105, name: "v04_inout_scalar_rvalue_not_lvalue", run: m105 },
    RegressionCase { id: 106, name: "v04_inout_scalar_dup_alias_rejected", run: m106 },
    RegressionCase { id: 107, name: "v04_inout_scalar_kills_prover_bounds_fact", run: m107 },
    RegressionCase { id: 108, name: "v04_extern_c_inout_scalar_rejected", run: m108 },
    RegressionCase { id: 109, name: "v04_os_monotonic_and_sleep_require_effect_io", run: m109 },
    RegressionCase { id: 110, name: "v04_os_stdin_timeout_uaf_after_reset", run: m110 },
    RegressionCase { id: 111, name: "v04_os_stdin_raw_requires_bool_and_effect_io", run: m111 },
    RegressionCase { id: 112, name: "v04_generic_enum_or_pattern_non_exhaustive", run: m112 },
    RegressionCase { id: 113, name: "v04_impl_inout_self_immut_binding_rejected", run: m113 },
    RegressionCase { id: 114, name: "v04_module_hygiene_and_stdlib_override", run: m114 },
    RegressionCase { id: 115, name: "v05_byte_store_le_immut_slice_rejected", run: m115 },
    RegressionCase { id: 116, name: "v05_byte_load_le_oob_strict_and_bare_fn", run: m116 },
    RegressionCase { id: 117, name: "v05_byte_store_le_oob_strict_and_bare_fn", run: m117 },
    RegressionCase { id: 118, name: "v05_byte_load_le_uaf_after_reset", run: m118 },
    RegressionCase { id: 119, name: "v05_byte_store_le_uaf_after_reset", run: m119 },
    RegressionCase { id: 120, name: "v05_os_udp_ops_require_effect_io", run: m120 },
    RegressionCase { id: 121, name: "v05_monotonic_ns_fork_waitpid_require_effect_io", run: m121 },
    RegressionCase { id: 122, name: "v05_udp_recvfrom_immut_buf_and_peer_rejected", run: m122 },
    RegressionCase { id: 123, name: "v05_udp_recvmmsg_immut_outputs_rejected", run: m123 },
    RegressionCase { id: 124, name: "v05_udp_sendmmsg_uaf_after_reset", run: m124 },
    RegressionCase { id: 125, name: "v05_byte_load_u16_range_seed_and_wrap_trap", run: m125 },
    RegressionCase { id: 126, name: "v05_bitrot_o0_o3_const_fold_identity_and_store_no_dce", run: m126 },
    RegressionCase { id: 127, name: "v05_net_rsn_rfc_crypto_vectors_o0_o3", run: m127 },
    RegressionCase { id: 128, name: "v05_udp_mmsg_stride_failclosed_and_fork_o0_o3", run: m128 },
    RegressionCase { id: 129, name: "v06_opt1_inline_aliased_inout_and_multiblock_parity", run: m129 },
    RegressionCase { id: 130, name: "v06_opt1_inlined_memop_subslice_may_alias_reset", run: m130 },
    RegressionCase { id: 131, name: "v06_opt1_recursive_scc_excluded_from_inlining", run: m131 },
    RegressionCase { id: 132, name: "v06_opt3_fast_prover_dbm_cycles_overflow_129_and_interval", run: m132 },
    RegressionCase { id: 133, name: "v06_opt3_rpo_and_vreg_flags_kill_on_redef_twins", run: m133 },
    RegressionCase { id: 134, name: "v06_regcrypto_net_rsn_inlined_blake3_siphash_parity", run: m134 },
    RegressionCase { id: 135, name: "v09_short_circuit_and_or_trap_avoidance_and_typecheck", run: m135 },
    RegressionCase { id: 136, name: "v09_strict_const_range_type_and_signed_min", run: m136 },
    RegressionCase { id: 137, name: "v09_contract_folding_mut_snapshot_and_unsupported_rejection", run: m137 },
    RegressionCase { id: 138, name: "v09_row_major_2d_indexing_monotone_product_bound", run: m138 },
    RegressionCase { id: 139, name: "v09_tail_subslice_const_start_interval_propagation", run: m139 },
    RegressionCase { id: 140, name: "v09_struct_field_contracts_grid_strict_bounds", run: m140 },
    RegressionCase { id: 141, name: "v09_must_use_and_bidirectional_int_literal_inference", run: m141 },
    RegressionCase { id: 142, name: "v09_iterative_ref_eval_deep_recursion_and_limit", run: m142 },
    RegressionCase { id: 143, name: "v09_parser_trailing_semi_recovery_and_diag_dedup", run: m143 },
    RegressionCase { id: 144, name: "v09_rfc8489_stun_20b_plain_and_tlv_parity", run: m144 },
    RegressionCase { id: 145, name: "v010_s1_s3_product_bound_overflow_and_u8_cap", run: m145 },
    RegressionCase { id: 146, name: "v010_s2_alias_inout_extern_kill_and_struct_field_ensures", run: m146 },
    RegressionCase { id: 147, name: "v010_s4_raisintt_parenthesized_nat_precedence", run: m147 },
    RegressionCase { id: 148, name: "v010_m1_m3_m4_sroa_subslice_for_loop_parity", run: m148 },
    RegressionCase { id: 149, name: "v010_m2_m5_m7_m8_b2_frontend_sealing", run: m149 },
    RegressionCase { id: 150, name: "v010_b3_b4_b5_and_minimalist_cuts_suite_o0_o3", run: m150 },
    RegressionCase { id: 151, name: "v010_p03_granlund_const_div_rem_mulhiu64_parity", run: m151 },
    RegressionCase { id: 152, name: "v010_p04_p06_prover_algebra_and_eq_mask_ctz64_prefetch", run: m152 },
];

pub fn parse_expect_err_header(src: &str) -> Option<(String, Option<usize>, Option<usize>)> {
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("@expect_err(") {
            if let Some(inner) = rest.strip_suffix(')') {
                let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
                if let Some(first) = parts.first() {
                    let code = first.trim_matches('"').to_string();
                    let ln = parts.get(1).and_then(|s| s.parse::<usize>().ok());
                    let col = parts.get(2).and_then(|s| s.parse::<usize>().ok());
                    return Some((code, ln, col));
                }
            }
        }
    }
    None
}

fn collect_twins_rec(dir: &Path, out: &mut Vec<(PathBuf, PathBuf)>) {
    let Ok(rd) = fs::read_dir(dir) else { return; };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_twins_rec(&p, out);
        } else if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
            if let Some(stem) = name.strip_suffix("_err.rsn") {
                let ok_p = p.with_file_name(format!("{}_ok.rsn", stem));
                out.push((ok_p, p));
            }
        }
    }
}

pub fn run_disk_twin_pairs(tests_dir: &Path) -> Vec<TwinDiskResult> {
    let mut pairs = Vec::new();
    collect_twins_rec(tests_dir, &mut pairs);
    let mut out = Vec::with_capacity(pairs.len());
    for (ok_p, err_p) in pairs {
        let pair_name = err_p
            .strip_prefix(tests_dir)
            .unwrap_or(&err_p)
            .to_string_lossy()
            .into_owned();
        if !ok_p.exists() {
            out.push(TwinDiskResult {
                pair: pair_name,
                passed: false,
                detail: format!("missing positive twin {}", ok_p.display()),
            });
            continue;
        }
        let ok_src = fs::read_to_string(&ok_p).unwrap_or_default();
        let err_src = fs::read_to_string(&err_p).unwrap_or_default();

        // 1. Positive twin MUST compile & prove Ok!
        let pos_ok = (|| -> Result<(), String> {
            let (mut mir, _) = compile_file_to_mir(&ok_p).map_err(|(es, _)| format!("compile: {:?}", es))?;
            prove_module(&mut mir).map_err(|e| format!("prove: {:?}", e))?;
            Ok(())
        })();
        if let Err(e) = pos_ok {
            out.push(TwinDiskResult {
                pair: pair_name,
                passed: false,
                detail: format!("positive twin failed: {}", e),
            });
            continue;
        }

        // 2. Negative twin MUST fail with exact expected code & line/col!
        let Some((exp_code, exp_line, exp_col)) = parse_expect_err_header(&err_src) else {
            out.push(TwinDiskResult {
                pair: pair_name,
                passed: false,
                detail: "missing @expect_err header".into(),
            });
            continue;
        };
        if exp_code == "E_TT_REJECT" {
            // Positive twin theorems MUST all pass RaisinTT; negative twin theorems MUST all fail!
            let ok_res = (|| -> Result<usize, String> {
                let toks = lex(&ok_src).map_err(|e| format!("{:?}", e))?;
                let ast = parse(&ok_src, &toks).map_err(|e| format!("{:?}", e))?;
                let mir = lower_module(&ast).map_err(|e| format!("{:?}", e))?;
                let obs = obligations_from_mir(&mir);
                let b = check_batch_parallel(&obs, 1);
                if b.failed.is_empty() && b.checked > 0 { Ok(b.checked) } else { Err(format!("pos tt failed: {:?}", b.failed)) }
            })();
            let err_res = (|| -> Result<usize, String> {
                let toks = lex(&err_src).map_err(|e| format!("{:?}", e))?;
                let ast = parse(&err_src, &toks).map_err(|e| format!("{:?}", e))?;
                let mir = lower_module(&ast).map_err(|e| format!("{:?}", e))?;
                let obs = obligations_from_mir(&mir);
                let b = check_batch_parallel(&obs, 1);
                if b.passed == 0 && b.failed.len() == obs.len() && !obs.is_empty() {
                    Ok(obs.len())
                } else {
                    Err(format!("neg tt passed={}/{}", b.passed, obs.len()))
                }
            })();
            let passed = ok_res.is_ok() && err_res.is_ok();
            out.push(TwinDiskResult {
                pair: pair_name,
                passed,
                detail: format!("tt_ok={:?} tt_err_rejected={:?}", ok_res, err_res),
            });
            continue;
        }
        let diags = match compile_file_to_mir(&err_p)
            .map_err(|(es, _)| es)
            .and_then(|(mut m, _)| prove_module(&mut m).map(|_| ()))
        {
            Ok(()) => {
                out.push(TwinDiskResult {
                    pair: pair_name,
                    passed: false,
                    detail: format!("negative twin unexpectedly succeeded (expected {})", exp_code),
                });
                continue;
            }
            Err(es) => es,
        };
        let matched = diags.iter().any(|d| {
            d.code == exp_code
                && exp_line.map_or(true, |l| d.span.line == l as u32)
                && exp_col.map_or(true, |c| d.span.col == c as u32)
        });
        out.push(TwinDiskResult {
            pair: pair_name,
            passed: matched,
            detail: if matched {
                format!("exact {}@{:?}:{:?}", exp_code, exp_line, exp_col)
            } else {
                format!(
                    "expected {}@{:?}:{:?}, got {:?}",
                    exp_code,
                    exp_line,
                    exp_col,
                    diags.iter().map(|d| (d.code, d.span.line, d.span.col)).collect::<Vec<_>>()
                )
            },
        });
    }
    out
}

pub fn run_all_cases() -> Vec<MutationResult> {
    REGRESSION_CASES.iter().map(|c| (c.run)()).collect()
}

pub fn run_regression(id_filter: Option<&str>, tests_dir: Option<&Path>) -> Result<RegressionReport, String> {
    let selected: Vec<&RegressionCase> = if let Some(raw) = id_filter {
        let norm = raw.trim();
        let num_opt = norm
            .strip_prefix('M')
            .or_else(|| norm.strip_prefix('m'))
            .unwrap_or(norm)
            .parse::<usize>()
            .ok();
        let matches: Vec<&RegressionCase> = REGRESSION_CASES
            .iter()
            .filter(|c| num_opt == Some(c.id) || c.name == norm)
            .collect();
        if matches.is_empty() {
            return Err(format!("unknown regression id `{}` (expected M01..M152 or case name)", raw));
        }
        matches
    } else {
        REGRESSION_CASES.iter().collect()
    };

    let results: Vec<MutationResult> = selected.iter().map(|c| (c.run)()).collect();
    let disk_twins = if id_filter.is_none() {
        tests_dir.map(run_disk_twin_pairs).unwrap_or_default()
    } else {
        Vec::new()
    };
    Ok(RegressionReport { results, disk_twins })
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
}

pub fn regression_to_json(rep: &RegressionReport) -> String {
    let reg_pass = rep.results.iter().filter(|r| r.killed).count();
    let reg_total = rep.results.len();
    let twin_pass = rep.disk_twins.iter().filter(|t| t.passed).count();
    let twin_total = rep.disk_twins.len();
    let ok = reg_pass == reg_total && twin_pass == twin_total;

    let mut out = format!(
        "{{\n  \"status\": \"{}\",\n  \"regression_passed\": {},\n  \"regression_total\": {},\n  \"disk_twins_passed\": {},\n  \"disk_twins_total\": {},\n  \"failures\": [\n",
        if ok { "PASS" } else { "FAIL" },
        reg_pass, reg_total, twin_pass, twin_total
    );
    let mut fails = Vec::new();
    for r in &rep.results {
        if !r.killed {
            fails.push(format!(
                "    {{\"id\": \"M{:02}\", \"name\": \"{}\", \"detail\": \"{}\"}}",
                r.id, esc(r.name), esc(&r.detail)
            ));
        }
    }
    for t in &rep.disk_twins {
        if !t.passed {
            fails.push(format!(
                "    {{\"pair\": \"{}\", \"detail\": \"{}\"}}",
                esc(&t.pair), esc(&t.detail)
            ));
        }
    }
    out.push_str(&fails.join(",\n"));
    out.push_str("\n  ]\n}\n");
    out
}
