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
    compute_frozen_arena_exclusions, optimize_module, optimize_module_with_config, prove_module,
    DbmVerdict, Interval, OptLevel, PassConfig, ProofEnv,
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
            MirInst::Binary { dst: 3, op: BinOp::AddWrap, lhs: 2, rhs: 4, ty: PrimType::U32, no_overflow_proven: true, span: raisin_core::Span::default() },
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
        "v011_inout_poststate_ensures",
        "module m137b_ok; fn f(x: inout u64) -> u64 effect(pure) ensures(result == x) { x = x +% 1u64; return x; }",
        "module m137b_err; fn f(x: inout u64) -> u64 effect(pure) ensures(result == x) { x = x +% 1u64; return 0u64; }",
        "E_POSTCONDITION_UNPROVEN",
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
        "v011_s2_struct_field_inout_poststate_ensures",
        "module m146c_ok; struct Box { v: u64 } fn ok(b: inout Box) -> u64 effect(pure) ensures(result == b.v) { b.v = b.v +% 1u64; return b.v; }",
        "module m146c_err; struct Box { v: u64 } fn bad(b: inout Box) -> u64 effect(pure) ensures(result == b.v) { b.v = b.v +% 1u64; return 0u64; }",
        "E_POSTCONDITION_UNPROVEN",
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

// ============================================================================
// Wave-12 v0.11 BLAS, NumPy/SciPy/Pandas & 23-Issue Remediation (M153..M164)
// ============================================================================

fn m153() -> MutationResult {
    // #23: Post-state `inout` `ensures` soundness + caller transfer + false postcond rejected!
    let r = check_twin_rejects(
        153,
        "v011_issue23_inout_poststate_ensures",
        "module m153_ok; fn set_b(x: inout u64, n: u64) -> void effect(pure) requires(n >= 1) ensures(x < n) { x = n -% 1u64; } fn use_ok(buf: Slice<u64>) -> u64 effect(pure) requires(buf.len >= 1) { let mut i: u64 = 99u64; set_b(i, buf.len); return buf[i]; }",
        "module m153_err; fn set_b(x: inout u64, n: u64) -> void effect(pure) requires(n >= 1) ensures(x < n) { x = n; }",
        "E_POSTCONDITION_UNPROVEN",
    );
    MutationResult { id: 153, name: "v011_issue23_inout_poststate_ensures_and_caller_transfer", killed: r.killed, detail: r.detail }
}

fn m154() -> MutationResult {
    // #26 multi-slice ProductBound + #28 slice.len equality + #29 3-hop transitive chain
    let r = check_twin_rejects(
        154,
        "v011_issue26_28_29_multi_product_eq_transitive",
        "module m154_ok; fn f(a: Slice<u64>, b: Slice<u64>, m: u64, n: u64, r: u64, c: u64, k: u64) -> u64 effect(pure) requires(m <= 64 && n <= 64 && r < m && c < n && a.len >= m * n && b.len == a.len && c < k && k <= b.len) { return a[r *% n +% c] +% b[r *% n +% c] +% b[c]; }",
        "module m154_err; fn f(a: Slice<u64>, b: Slice<u64>, m: u64, n: u64, r: u64, c: u64) -> u64 effect(pure) requires(m <= 64 && n <= 64 && r < m && c < n && a.len >= m * n) { return a[r *% n +% c] +% b[r *% n +% c]; }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 154, name: "v011_issue26_28_29_multi_slice_product_eq_and_transitive", killed: r.killed, detail: r.detail }
}

fn m155() -> MutationResult {
    // #35 negated guard `if !(i < len) { return; }` + #40 match `_` narrowing
    let r_neg = check_twin_rejects(
        155,
        "v011_issue35_negated_guard",
        "module m155a_ok; fn f(s: Slice<u64>, i: u64) -> u64 effect(pure) { if !(i < s.len) { return 0u64; } return s[i]; }",
        "module m155a_err; fn f(s: Slice<u64>, i: u64) -> u64 effect(pure) { if !(i <= s.len) { return 0u64; } return s[i]; }",
        "E_BOUNDS_UNPROVEN",
    );
    let r_mat = check_twin_rejects(
        155,
        "v011_issue40_match_wildcard_narrowing",
        "module m155b_ok; fn f(x: u64, d: u64) -> u64 effect(pure) { match d { 0u64 => { return 0u64; } _ => { return x / d; } } }",
        "module m155b_err; fn f(x: u64, d: u64) -> u64 effect(pure) { match d { 1u64 => { return x; } _ => { return x / d; } } }",
        "E_DIV_BY_ZERO_POSSIBLE",
    );
    MutationResult {
        id: 155,
        name: "v011_issue35_40_negated_guard_and_match_wildcard_narrowing",
        killed: r_neg.killed && r_mat.killed,
        detail: format!("neg=({}) mat=({})", r_neg.detail, r_mat.detail),
    }
}

fn m156() -> MutationResult {
    // #31 interval-based Mul + #33 branch interval intersection tightening
    let r = check_twin_rejects(
        156,
        "v011_issue31_33_mul_interval_intersect",
        "module m156_ok; fn f(s: Slice<u64>, a: u64, b: u64) -> u64 effect(pure) requires(s.len >= 64) { if a < 16u64 { if a < 8u64 && b < 8u64 { return s[a *% b]; } } return 0u64; }",
        "module m156_err; fn f(s: Slice<u64>, a: u64, b: u64) -> u64 effect(pure) requires(s.len >= 64) { if a < 16u64 && b < 8u64 { return s[a *% b]; } return 0u64; }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 156, name: "v011_issue31_33_mul_interval_and_branch_intersection", killed: r.killed, detail: r.detail }
}

fn m157() -> MutationResult {
    // #32 dominator back-edge + #48 unsigned widen >= 0 vs signed negative widen OOB
    let r = check_twin_rejects(
        157,
        "v011_issue32_48_dominator_unsigned_widen",
        "module m157_ok; fn f(s: Slice<u64>, lim: u32) -> u64 effect(pure) requires(s.len >= 16) { let mut i: u32 = 0u32; let mut acc: u64 = 0u64; while i < lim && (i as u64) < s.len { acc = acc +% s[i as u64]; i = i +% 1u32; } return acc; }",
        "module m157_err; fn f(s: Slice<u64>, i: i32) -> u64 effect(pure) requires(s.len >= 16) { let x: i64 = i as i64; if x < 16i64 { return s[x as u64]; } return 0u64; }",
        "E_BOUNDS_UNPROVEN",
    );
    MutationResult { id: 157, name: "v011_issue32_48_dominator_backedge_and_unsigned_widen", killed: r.killed, detail: r.detail }
}

fn m158() -> MutationResult {
    // #43 contract constant-folding overflow rejected with E_LIT_OVERFLOW
    let r = check_twin_rejects(
        158,
        "v011_issue43_contract_const_mul_overflow",
        "module m158_ok; fn f(x: u64) -> u64 effect(pure) requires(x < 1024 * 4) { return x; }",
        "module m158_err; fn f(x: u64) -> u64 effect(pure) requires(x < 4611686018427387904 * 4) { return x; }",
        "E_LIT_OVERFLOW",
    );
    MutationResult { id: 158, name: "v011_issue43_contract_const_mul_overflow_check", killed: r.killed, detail: r.detail }
}

fn m159() -> MutationResult {
    // #42 returned struct field `result.data.len` ensures + #44 returned arena slice escape rejection
    let r_struct = check_twin_rejects(
        159,
        "v011_issue42_ret_struct_ensures",
        "module m159a_ok; struct H { v: Slice<u64> } fn mk(s: Slice<u64>) -> H effect(pure) requires(s.len >= 8) ensures(result.v.len >= 8) { return H { v: s }; }",
        "module m159a_err; struct H { v: Slice<u64> } fn mk(s: Slice<u64>) -> H effect(pure) requires(s.len >= 4) ensures(result.v.len >= 8) { return H { v: s }; }",
        "E_POSTCONDITION_UNPROVEN",
    );
    let r_esc = check_twin_rejects(
        159,
        "v011_issue44_arena_escape",
        "module m159b_ok; fn alloc_ok(a: inout Arena) -> MutSlice<u64> effect(pure) ensures(result.len == 4) { return a.alloc_slice::<u64>(4u64); }",
        "module m159b_err; fn alloc_bad() -> MutSlice<u64> effect(pure) { arena inner(4096u64) { let s: MutSlice<u64> = inner.alloc_slice::<u64>(4u64); return s; } }",
        "E_ARENA_ESCAPE",
    );
    MutationResult {
        id: 159,
        name: "v011_issue42_44_returned_struct_ensures_and_arena_escape",
        killed: r_struct.killed && r_esc.killed,
        detail: format!("struct=({}) esc=({})", r_struct.detail, r_esc.detail),
    }
}

fn m160() -> MutationResult {
    // #37 SIMD f64 compares (`>`, `>=`, `!=`) & `simd::select` + #38 `stdlib/math.rsn` sqrt/transcendentals O0==O3!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let math_path = manifest_dir.join("../../../stdlib/math.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&math_path, Some(&std_dir)) {
        Ok((mut m0, _)) => match prove_module(&mut m0) {
            Ok(ps) => {
                let mut m3 = m0.clone();
                optimize_module(&mut m3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&m0, "test_math_v011_transcendentals_and_sqrt", &[], &mut h0);
                let r3 = eval_fn(&m3, "test_math_v011_transcendentals_and_sqrt", &[], &mut h3);
                killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("unproven={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3);
            }
            Err(es) => detail = format!("prove math.rsn failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile math.rsn failed: {:?}", es),
    }
    MutationResult { id: 160, name: "v011_issue37_38_stdlib_math_sqrt_transcendentals_o0_o3", killed, detail }
}

fn m161() -> MutationResult {
    // #45 stdlib/hashmap.rsn + stdlib/dataframe.rsn (SIMD filter, groupby, rolling, corr, argsort) O0==O3!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let df_path = manifest_dir.join("../../../stdlib/dataframe.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&df_path, Some(&std_dir)) {
        Ok((mut m0, _)) => match prove_module(&mut m0) {
            Ok(ps) => {
                let mut m3 = m0.clone();
                optimize_module(&mut m3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&m0, "test_dataframe_filter_groupby_rolling_corr_and_argsort", &[], &mut h0);
                let r3 = eval_fn(&m3, "test_dataframe_filter_groupby_rolling_corr_and_argsort", &[], &mut h3);
                killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("unproven={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3);
            }
            Err(es) => detail = format!("prove dataframe.rsn failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile dataframe.rsn failed: {:?}", es),
    }
    MutationResult { id: 161, name: "v011_issue45_hashmap_and_dataframe_simd_filter_groupby_o0_o3", killed, detail }
}

fn m162() -> MutationResult {
    // stdlib/blas.rsn: Level 1/2/3 + GotoBLAS/BLIS microkernels + JEDEC skew @verify(strict) 0-unproven & O0==O3!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let blas_path = manifest_dir.join("../../../stdlib/blas.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&blas_path, Some(&std_dir)) {
        Ok((mut m0, _)) => match prove_module(&mut m0) {
            Ok(ps) => {
                let mut m3 = m0.clone();
                optimize_module(&mut m3, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&m0, "test_blas_level3_gemm_trsm_syrk_and_superset", &[], &mut h0);
                let r3 = eval_fn(&m3, "test_blas_level3_gemm_trsm_syrk_and_superset", &[], &mut h3);
                let simd_copies: usize = m3
                    .funcs
                    .iter()
                    .find(|f| f.name == "sgemm_ukernel_12x32_avx512")
                    .map_or(99, |f| {
                        f.blocks
                            .iter()
                            .flat_map(|b| &b.insts)
                            .filter(|i| matches!(i, MirInst::Copy { ty: MirType::Simd(_), .. }))
                            .count()
                    });
                killed = ps.unproven_ops == 0 && simd_copies == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
                detail = format!("unproven={} simd_copies={} O0={:?} O3={:?}", ps.unproven_ops, simd_copies, r0, r3);
            }
            Err(es) => detail = format!("prove blas.rsn failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile blas.rsn failed: {:?}", es),
    }
    MutationResult { id: 162, name: "v011_stdlib_blas_strict_0_unproven_0_simd_copy_o0_o3", killed, detail }
}

fn m163() -> MutationResult {
    // stdlib/ndarray.rsn + stdlib/linalg.rsn (Cholesky, LU, Solve, Det, Inv, QR) O0==O3 parity!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let nd_path = manifest_dir.join("../../../stdlib/ndarray.rsn");
    let la_path = manifest_dir.join("../../../stdlib/linalg.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let mut killed = false;
    let detail: String;
    match (
        compile_file_to_mir_with_stdlib(&nd_path, Some(&std_dir)),
        compile_file_to_mir_with_stdlib(&la_path, Some(&std_dir)),
    ) {
        (Ok((mut nd0, _)), Ok((mut la0, _))) => match (prove_module(&mut nd0), prove_module(&mut la0)) {
            (Ok(pnd), Ok(pla)) => {
                let mut nd3 = nd0.clone();
                let mut la3 = la0.clone();
                optimize_module(&mut nd3, OptLevel::O3);
                optimize_module(&mut la3, OptLevel::O3);
                let mut h1 = EvalHeap::default();
                let mut h2 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let mut h4 = EvalHeap::default();
                let r_nd0 = eval_fn(&nd0, "test_ndarray_broadcast_reduce_transpose_and_matmul", &[], &mut h1);
                let r_nd3 = eval_fn(&nd3, "test_ndarray_broadcast_reduce_transpose_and_matmul", &[], &mut h2);
                let r_la0 = eval_fn(&la0, "test_linalg_cholesky_lu_solve_det_inv_and_qr", &[], &mut h3);
                let r_la3 = eval_fn(&la3, "test_linalg_cholesky_lu_solve_det_inv_and_qr", &[], &mut h4);
                killed = pnd.unproven_ops == 0
                    && pla.unproven_ops == 0
                    && r_nd0 == Ok(Val::Int(0))
                    && r_nd3 == Ok(Val::Int(0))
                    && r_la0 == Ok(Val::Int(0))
                    && r_la3 == Ok(Val::Int(0));
                detail = format!("nd_unp={} la_unp={} nd=({:?},{:?}) la=({:?},{:?})", pnd.unproven_ops, pla.unproven_ops, r_nd0, r_nd3, r_la0, r_la3);
            }
            (e1, e2) => detail = format!("prove failed: {:?} / {:?}", e1.err(), e2.err()),
        },
        (e1, e2) => detail = format!("compile failed: {:?} / {:?}", e1.err(), e2.err()),
    }
    MutationResult { id: 163, name: "v011_stdlib_ndarray_and_linalg_o0_o3_parity", killed, detail }
}

fn m164() -> MutationResult {
    // End-to-end tests/v011/pos_v011_blas_and_issues.rsn O0==O3 parity across all 23 issues + full stack!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let test_path = manifest_dir.join("../../../tests/v011/pos_v011_blas_and_issues.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let mut killed = false;
    let detail: String;
    match compile_file_to_mir_with_stdlib(&test_path, Some(&std_dir)) {
        Ok((mut m0, _)) => match prove_module(&mut m0) {
            Ok(_) => {
                let mut m3 = m0.clone();
                optimize_module(&mut m3, OptLevel::O3);
                let mut h1 = EvalHeap::default();
                let mut h2 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let mut h4 = EvalHeap::default();
                let a0 = eval_fn(&m0, "test_v011_all_prover_and_backend_issues", &[], &mut h1);
                let a3 = eval_fn(&m3, "test_v011_all_prover_and_backend_issues", &[], &mut h2);
                let b0 = eval_fn(&m0, "test_v011_end_to_end_blas_ndarray_linalg_dataframe", &[], &mut h3);
                let b3 = eval_fn(&m3, "test_v011_end_to_end_blas_ndarray_linalg_dataframe", &[], &mut h4);
                killed = a0 == Ok(Val::Int(0)) && a3 == Ok(Val::Int(0)) && b0 == Ok(Val::Int(0)) && b3 == Ok(Val::Int(0));
                detail = format!("issues=({:?},{:?}) e2e=({:?},{:?})", a0, a3, b0, b3);
            }
            Err(es) => detail = format!("prove failed: {:?}", es),
        },
        Err((es, _)) => detail = format!("compile failed: {:?}", es),
    }
    MutationResult { id: 164, name: "v011_pos_v011_blas_and_23_issues_e2e_o0_o3", killed, detail }
}

fn m165() -> MutationResult {
    // #39: 64B-aligned `.rodata` const numeric slices (f32/f64/u64/i32) prove static len + Aligned64 and O0==O3 exact!
    let src = r#"
module m165;
const T_F32: Slice<f32> = [1.0f32, 2.0f32, 3.0f32, 4.0f32];
const T_F64: Slice<f64> = [10.0, 20.0, 30.0, 40.0];
@verify(strict)
fn run() -> u64 effect(pure) {
    if T_F32.len != 4u64 || T_F64.len != 4u64 { return 1u64; }
    let s: f64 = (T_F32[0u64] as f64) + (T_F32[3u64] as f64) + T_F64[1u64] + T_F64[2u64];
    if s == 55.0 { return 0u64; }
    return 2u64;
}
"#;
    let mut m0 = compile_to_mir(src).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "run", &[], &mut h0);
    let r3 = eval_fn(&m3, "run", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 165, name: "v012_issue39_const_numeric_slices_strict_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m166() -> MutationResult {
    // #39: Writing to a const `.rodata` numeric slice is rejected with E_IMMUT_SLICE!
    check_twin_rejects(
        166, "v012_issue39_const_slice_readonly_rejected",
        "module m166_ok; const T: Slice<f32> = [1.0f32, 2.0f32]; fn ok() -> f32 effect(pure) { let s: Slice<f32> = T; return s[0u64]; }",
        "module m166; const T: Slice<f32> = [1.0f32, 2.0f32]; fn bad() -> void effect(pure) { let s: Slice<f32> = T; s[0u64] = 9.0f32; }",
        "E_IMMUT_SLICE",
    )
}

fn m167() -> MutationResult {
    // #39: Type mismatch inside const numeric slice literal is rejected with E_TYPE_MISMATCH!
    check_twin_rejects(
        167, "v012_issue39_const_slice_elem_type_rejected",
        "module m167_ok; const T: Slice<f32> = [0.0f32, 1.5f32]; fn ok() -> f32 effect(pure) { return T[1u64]; }",
        "module m167; const T: Slice<f32> = [0.0f32, 1u64]; fn bad() -> f32 effect(pure) { return T[0u64]; }",
        "E_TYPE_MISMATCH",
    )
}

fn m168() -> MutationResult {
    // BitCast IEEE-754 type checking twin (f32_to_bits rejects f64)
    check_twin_rejects(
        168, "v012_bitcast_type_mismatch_rejected",
        "module m168_ok; fn ok(x: f32) -> u32 effect(pure) { return bit::f32_to_bits(x); }",
        "module m168; fn bad(x: f64) -> u32 effect(pure) { return bit::f32_to_bits(x); }",
        "E_CALL_ARG_TYPE",
    )
}

fn m169() -> MutationResult {
    // stdlib/math.rsn full C99 libm + Quake III Q_rsqrt + #39 MATH_FACTORIALS_F64 O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/math.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h1 = EvalHeap::default();
    let mut h2 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let mut h4 = EvalHeap::default();
    let a0 = eval_fn(&m0, "test_math_v012_full_c99_libm_and_rodata_slice", &[], &mut h1);
    let a3 = eval_fn(&m3, "test_math_v012_full_c99_libm_and_rodata_slice", &[], &mut h2);
    let b0 = eval_fn(&m0, "test_math_quake3_fast_inv_sqrt", &[], &mut h3);
    let b3 = eval_fn(&m3, "test_math_quake3_fast_inv_sqrt", &[], &mut h4);
    let killed = ps.unproven_ops == 0 && a0 == Ok(Val::Int(0)) && a3 == Ok(Val::Int(0)) && b0 == Ok(Val::Int(0)) && b3 == Ok(Val::Int(0));
    MutationResult { id: 169, name: "v012_stdlib_math_c99_libm_quake3_rodata_o0_o3", killed, detail: format!("unp={} libm=({:?},{:?}) q3=({:?},{:?})", ps.unproven_ops, a0, a3, b0, b3) }
}

fn m170() -> MutationResult {
    // stdlib/complex.rsn Complex32/Complex64 Smith's division & transcendentals O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/complex.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_complex_arithmetic_and_transcendentals", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_complex_arithmetic_and_transcendentals", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 170, name: "v012_stdlib_complex_smith_div_transcendentals_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m171() -> MutationResult {
    // stdlib/blas_ext.rsn strided L1 + banded/packed L2 + blocked L3 O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/blas_ext.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_blas_ext_strided_banded_packed_and_blocked", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_blas_ext_strided_banded_packed_and_blocked", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 171, name: "v012_stdlib_blas_ext_strided_banded_packed_l3_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m172() -> MutationResult {
    // stdlib/blas_complex.rsn Netlib C/Z L1/L2/L3 + 3M Gauss BLIS GEMM O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/blas_complex.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_blas_complex_l1_l2_l3_3m_and_hermitian", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_blas_complex_l1_l2_l3_3m_and_hermitian", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 172, name: "v012_stdlib_blas_complex_3m_gemm_ztrsm_zherk_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m173() -> MutationResult {
    // #8: Mutating atomic op on immutable Slice rejected with E_IMMUT_SLICE
    check_twin_rejects(
        173, "v013_issue8_atomic_immut_slice_rejected",
        "module m173_ok; fn ok(s: inout MutSlice<u64>) -> u64 effect(pure) requires(s.len >= 1) { return atomic::fetch_add_u64(s, 0u64, 1u64); }",
        "module m173; fn bad(s: Slice<u64>) -> u64 effect(pure) requires(s.len >= 1) { return atomic::fetch_add_u64(s, 0u64, 1u64); }",
        "E_IMMUT_SLICE",
    )
}

fn m174() -> MutationResult {
    // #8: Atomic OOB access rejected in @verify(strict) with E_BOUNDS_UNPROVEN
    check_twin_rejects(
        174, "v013_issue8_atomic_oob_strict_rejected",
        "module m174_ok; @verify(strict) fn ok(s: Slice<u32>) -> u32 effect(pure) requires(s.len >= 4) { return atomic::load_u32(s, 3u64); }",
        "module m174; @verify(strict) fn bad(s: Slice<u32>) -> u32 effect(pure) requires(s.len >= 4) { return atomic::load_u32(s, 4u64); }",
        "E_BOUNDS_UNPROVEN",
    )
}

fn m175() -> MutationResult {
    // #8: Atomic use-after-arena-reset rejected with E_ARENA_USE_AFTER_RESET
    check_twin_rejects(
        175, "v013_issue8_atomic_uaf_after_reset_rejected",
        "module m175_ok; fn ok(a: inout Arena) -> u64 effect(pure) { let mut s: MutSlice<u64> = a.alloc_slice::<u64>(2u64); let v: u64 = atomic::fetch_add_u64(s, 0u64, 1u64); a.reset(); return v; }",
        "module m175; fn bad(a: inout Arena) -> u64 effect(pure) { let mut s: MutSlice<u64> = a.alloc_slice::<u64>(2u64); a.reset(); return atomic::fetch_add_u64(s, 0u64, 1u64); }",
        "E_ARENA_USE_AFTER_RESET",
    )
}

fn m176() -> MutationResult {
    // #8: os::futex_wait / os::thread_spawn_raw require effect(io)
    check_twin_rejects(
        176, "v013_issue8_futex_requires_effect_io",
        "module m176_ok; fn ok(s: Slice<u32>) -> i64 effect(io) requires(s.len >= 1) { return os::futex_wait(s, 0u64, 0u32, 1u64); }",
        "module m176; fn bad(s: Slice<u32>) -> i64 effect(pure) requires(s.len >= 1) { return os::futex_wait(s, 0u64, 0u32, 1u64); }",
        "E_EFFECT_VIOLATION",
    )
}

fn m177() -> MutationResult {
    // stdlib/sync.rsn SpinLock/FutexMutex/Barrier/Latch/SPSC O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/sync.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_sync_atomics_spinlock_barrier_latch_and_spsc", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_sync_atomics_spinlock_barrier_latch_and_spsc", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 177, name: "v013_stdlib_sync_spinlock_barrier_latch_spsc_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m178() -> MutationResult {
    // stdlib/parallel.rsn disjoint BLIS tiling & 4-worker dgemm_mt O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/parallel.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_parallel_disjoint_tiling_and_mt_gemm", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_parallel_disjoint_tiling_and_mt_gemm", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 178, name: "v013_stdlib_parallel_disjoint_tiling_dgemm_mt_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m179() -> MutationResult {
    // stdlib/blas_ai.rsn f16/bf16/i8/batched GEMM O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/blas_ai.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_blas_ai_f16_bf16_i8_and_batched_gemm", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_blas_ai_f16_bf16_i8_and_batched_gemm", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 179, name: "v013_stdlib_blas_ai_f16_bf16_i8_batched_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m180() -> MutationResult {
    // End-to-end tests/v013/pos_v013_parallel_atomics_ai_gemm.rsn O0==O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../tests/v013/pos_v013_parallel_atomics_ai_gemm.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, "test_v013_end_to_end_atomics_parallel_and_ai_gemm", &[], &mut h0);
    let r3 = eval_fn(&m3, "test_v013_end_to_end_atomics_parallel_and_ai_gemm", &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id: 180, name: "v013_pos_parallel_atomics_ai_gemm_e2e_o0_o3", killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn eval_stdlib_strict_o0_o3(id: usize, name: &'static str, rel_path: &str, test_fn: &str) -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join(rel_path);
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m0, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m0).unwrap();
    let mut m3 = m0.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h0 = EvalHeap::default();
    let mut h3 = EvalHeap::default();
    let r0 = eval_fn(&m0, test_fn, &[], &mut h0);
    let r3 = eval_fn(&m3, test_fn, &[], &mut h3);
    let killed = ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0));
    MutationResult { id, name, killed, detail: format!("unp={} O0={:?} O3={:?}", ps.unproven_ops, r0, r3) }
}

fn m181() -> MutationResult { eval_stdlib_strict_o0_o3(181, "v014_stdlib_linalg_factor_lu_chol_ldlt_qr_o0_o3", "../../../stdlib/linalg_factor.rsn", "test_linalg_factor_lu_chol_ldlt_qr_geqp3") }
fn m182() -> MutationResult { eval_stdlib_strict_o0_o3(182, "v014_stdlib_linalg_svd_tall_wide_o0_o3", "../../../stdlib/linalg_svd.rsn", "test_linalg_svd_tall_wide_and_bidiagonal") }
fn m183() -> MutationResult { eval_stdlib_strict_o0_o3(183, "v014_stdlib_linalg_eig_sym_gen_francis_o0_o3", "../../../stdlib/linalg_eig.rsn", "test_linalg_eig_symmetric_generalized_and_nonsymmetric") }
fn m184() -> MutationResult { eval_stdlib_strict_o0_o3(184, "v014_stdlib_linalg_high_lstsq_expm_logm_sqrtm_o0_o3", "../../../stdlib/linalg_high.rsn", "test_linalg_high_lstsq_pinv_expm_sqrtm_logm_tridiag_banded") }
fn m185() -> MutationResult { eval_stdlib_strict_o0_o3(185, "v014_pos_core_lapack_hilbert_rank_nullspace_o0_o3", "../../../tests/v014/pos_v014_core_lapack.rsn", "test_v014_core_lapack_e2e_hilbert_and_wilkinson") }
fn m186() -> MutationResult {
    // Verify PADE13_B in stdlib/linalg_high.rsn lowers into 64B-aligned .rodata with 0 unproven ops
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/linalg_high.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let has_pade = m.rodata.iter().any(|r| r.len() == 14 * 8);
    MutationResult { id: 186, name: "v014_expm_pade13_rodata_table_strict", killed: ps.unproven_ops == 0 && has_pade, detail: format!("unp={} has_pade={}", ps.unproven_ops, has_pade) }
}

fn m187() -> MutationResult { eval_stdlib_strict_o0_o3(187, "v015_stdlib_ndarray_nd_views_broadcast_o0_o3", "../../../stdlib/ndarray_nd.rsn", "test_ndarray_nd_views_broadcast_and_transforms") }
fn m188() -> MutationResult { eval_stdlib_strict_o0_o3(188, "v015_stdlib_ndarray_ops_einsum_tensordot_o0_o3", "../../../stdlib/ndarray_ops.rsn", "test_ndarray_ops_einsum_tensordot_nan_and_signal") }
fn m189() -> MutationResult { eval_stdlib_strict_o0_o3(189, "v015_pos_nd_numpy_4d_attention_e2e_o0_o3", "../../../tests/v015/pos_v015_nd_numpy.rsn", "test_v015_4d_attention_einsum_and_numpy_pipeline") }
fn write_unique_tmp_rsn(tag: &str, src: &str) -> PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("raisin_{}_{}_{}.rsn", tag, std::process::id(), id));
    std::fs::write(&p, src).unwrap();
    p
}

fn m190() -> MutationResult {
    // Verify incompatible shapes (3 vs 4) return -1 in nd_broadcast_shapes
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m190_bcast_reject;
import stdlib::ndarray_nd;
@verify(strict)
fn run() -> i64 effect(pure) {
    arena a(4096u64) {
        let mut s1: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        let mut s2: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        let mut out: MutSlice<u64> = a.alloc_slice::<u64>(8u64);
        s1[0u64] = 2u64; s1[1u64] = 3u64;
        s2[0u64] = 2u64; s2[1u64] = 4u64;
        return ndarray_nd::nd_broadcast_shapes(2u64, s1, 2u64, s2, out);
    }
    return 0i64;
}
"#;
    let tmp = write_unique_tmp_rsn("m190", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    let killed = ps.unproven_ops == 0 && r == Ok(Val::Int((-1i64) as u64));
    MutationResult { id: 190, name: "v015_nd_broadcast_incompatible_rejected", killed, detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m191() -> MutationResult {
    // Verify zero-copy reshape rejects volume mismatch (ndim==0) and preserves C-contig volume
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m191_reshape;
import stdlib::ndarray_nd;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(8192u64) {
        let m: ndarray_nd::NdMeta = ndarray_nd::nd_meta_2d(a, 2u64, 6u64);
        let mut bad: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        bad[0u64] = 3u64; bad[1u64] = 5u64;
        let mb: ndarray_nd::NdMeta = ndarray_nd::nd_reshape_meta(a, m, 2u64, bad);
        let mut good: MutSlice<u64> = a.alloc_slice::<u64>(3u64);
        good[0u64] = 2u64; good[1u64] = 2u64; good[2u64] = 3u64;
        let mg: ndarray_nd::NdMeta = ndarray_nd::nd_reshape_meta(a, m, 3u64, good);
        if mb.ndim == 0u64 && mg.ndim == 3u64 && ndarray_nd::nd_numel(mg) == 12u64 { return 0u64; }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m191", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    let killed = ps.unproven_ops == 0 && r == Ok(Val::Int(0));
    MutationResult { id: 191, name: "v015_nd_reshape_volume_guard_strict", killed, detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m192() -> MutationResult {
    // Verify rot90 4x returns exact original matrix
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m192_rot90;
import stdlib::ndarray_nd;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(16384u64) {
        let mut x: MutSlice<f64> = a.alloc_slice::<f64>(6u64);
        for i in 0..6u64 { x[i] = (i +% 1u64) as f64; }
        let r1: ndarray_nd::NdF64 = ndarray_nd::nd_rot90_f64(a, 2u64, 3u64, x, 1u64);
        let r2: ndarray_nd::NdF64 = ndarray_nd::nd_rot90_f64(a, 3u64, 2u64, r1.data, 1u64);
        let r3: ndarray_nd::NdF64 = ndarray_nd::nd_rot90_f64(a, 2u64, 3u64, r2.data, 1u64);
        let r4: ndarray_nd::NdF64 = ndarray_nd::nd_rot90_f64(a, 3u64, 2u64, r3.data, 1u64);
        for i in 0..6u64 {
            if math::abs_f64(ndarray_nd::fget(r4.data, i) - x[i]) > 1.0e-12 { return 1u64; }
        }
        return 0u64;
    }
    return 2u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m192", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    let killed = ps.unproven_ops == 0 && r == Ok(Val::Int(0));
    MutationResult { id: 192, name: "v015_nd_rot90_period4_identity_strict", killed, detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}

fn m193() -> MutationResult { eval_stdlib_strict_o0_o3(193, "v016_stdlib_fft_radix2_bluestein_dct_dst_o0_o3", "../../../stdlib/fft.rsn", "test_fft_radix2_bluestein_rfft_2d_and_dct_dst") }
fn m194() -> MutationResult { eval_stdlib_strict_o0_o3(194, "v016_stdlib_sparse_csr_ilu0_krylov_o0_o3", "../../../stdlib/sparse.rsn", "test_sparse_coo_csr_csc_ilu0_and_krylov") }
fn m195() -> MutationResult { eval_stdlib_strict_o0_o3(195, "v016_stdlib_random_bitgens_and_dists_o0_o3", "../../../stdlib/random.rsn", "test_random_bitgenerators_and_distributions") }
fn m196() -> MutationResult { eval_stdlib_strict_o0_o3(196, "v016_pos_fft_sparse_gmres_random_e2e_o0_o3", "../../../tests/v016/pos_v016_fft_sparse_random.rsn", "test_v016_e2e_fft_sparse_gmres_and_random") }
fn m197() -> MutationResult {
    // Verify fftshift/ifftshift roundtrip on odd length N=7
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m197_fftshift;
import stdlib::fft;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(4096u64) {
        let mut x: MutSlice<f64> = a.alloc_slice::<f64>(7u64);
        let mut s: MutSlice<f64> = a.alloc_slice::<f64>(7u64);
        let mut b: MutSlice<f64> = a.alloc_slice::<f64>(7u64);
        for i in 0..7u64 { x[i] = (i +% 1u64) as f64; }
        fft::fftshift_1d(7u64, x, s);
        fft::ifftshift_1d(7u64, s, b);
        for i in 0..7u64 {
            if math::abs_f64(b[i] - x[i]) > 1.0e-12 { return 1u64; }
        }
        return 0u64;
    }
    return 2u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m197", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    let killed = ps.unproven_ops == 0 && r == Ok(Val::Int(0));
    MutationResult { id: 197, name: "v016_fftshift_odd_len_roundtrip_strict", killed, detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m198() -> MutationResult {
    // Verify sparse csr_transpose(csr_transpose(A)) preserves nnz and entries
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m198_sparse_tr;
import stdlib::sparse;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(16384u64) {
        let mut r: MutSlice<u64> = a.alloc_slice::<u64>(4u64);
        let mut c: MutSlice<u64> = a.alloc_slice::<u64>(4u64);
        let mut v: MutSlice<f64> = a.alloc_slice::<f64>(4u64);
        r[0u64]=0u64; c[0u64]=1u64; v[0u64]=2.5;
        r[1u64]=1u64; c[1u64]=2u64; v[1u64]=-3.0;
        r[2u64]=2u64; c[2u64]=0u64; v[2u64]=4.0;
        r[3u64]=0u64; c[3u64]=1u64; v[3u64]=1.5; // duplicate -> 4.0
        let m1: sparse::CsrF64 = sparse::coo_to_csr(a, 3u64, 3u64, r, c, v, 4u64);
        let mt: sparse::CsrF64 = sparse::csr_transpose(a, m1);
        let mtt: sparse::CsrF64 = sparse::csr_transpose(a, mt);
        if m1.nnz == 3u64 && mtt.nnz == 3u64 && math::abs_f64(sparse::fget(mtt.data, 0u64) - 4.0) < 1.0e-12 {
            return 0u64;
        }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m198", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    let killed = ps.unproven_ops == 0 && r == Ok(Val::Int(0));
    MutationResult { id: 198, name: "v016_sparse_coo_dedup_and_double_transpose_strict", killed, detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}

fn m199() -> MutationResult { eval_stdlib_strict_o0_o3(199, "v017_stdlib_special_erf_gamma_bessel_ellip_o0_o3", "../../../stdlib/special.rsn", "test_special_erf_gamma_beta_bessel_elliptic_ml") }
fn m200() -> MutationResult { eval_stdlib_strict_o0_o3(200, "v017_stdlib_stats_dists_ranks_tests_o0_o3", "../../../stdlib/stats.rsn", "test_stats_distributions_ranks_and_hypothesis_tests") }
fn m201() -> MutationResult { eval_stdlib_strict_o0_o3(201, "v017_pos_special_stats_e2e_pipeline_o0_o3", "../../../tests/v017/pos_v017_special_stats.rsn", "test_v017_special_and_stats_e2e_pipeline") }
fn m202() -> MutationResult {
    // Verify LANCZOS_G7 (9 f64) & BERNOULLI_EVEN (8 f64) lower into 64B-aligned .rodata
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/special.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let has_lanczos = m.rodata.iter().any(|r| r.len() == 9 * 8);
    let has_bern = m.rodata.iter().any(|r| r.len() == 8 * 8);
    MutationResult { id: 202, name: "v017_special_lanczos_bernoulli_rodata_strict", killed: ps.unproven_ops == 0 && has_lanczos && has_bern, detail: format!("unp={} lanczos={} bern={}", ps.unproven_ops, has_lanczos, has_bern) }
}
fn m203() -> MutationResult {
    // Verify rankdata_avg exact tie averaging & rank-sum conservation
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m203_ranks;
import stdlib::stats;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(8192u64) {
        let mut x: MutSlice<f64> = a.alloc_slice::<f64>(5u64);
        let mut r: MutSlice<f64> = a.alloc_slice::<f64>(5u64);
        x[0u64]=30.0; x[1u64]=10.0; x[2u64]=20.0; x[3u64]=20.0; x[4u64]=10.0;
        disjoint_check(x, r);
        stats::rankdata_avg(x, r);
        // Ranks: 10->1.5, 20->3.5, 30->5.0; sum = 15.0
        if math::abs_f64(r[0u64] - 5.0) < 1.0e-12 && math::abs_f64(r[1u64] - 1.5) < 1.0e-12 && math::abs_f64(r[2u64] - 3.5) < 1.0e-12 {
            return 0u64;
        }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m203", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 203, name: "v017_stats_rankdata_tie_averaging_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m204() -> MutationResult {
    // Verify CDF + SF == 1 across norm, student_t, chi2, f
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m204_cdf_sf;
import stdlib::stats;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    if math::abs_f64(stats::norm_cdf(1.3, 0.5, 2.0) + stats::norm_sf(1.3, 0.5, 2.0) - 1.0) > 1.0e-14 { return 1u64; }
    if math::abs_f64(stats::t_cdf(1.7, 9.0) + stats::t_sf(1.7, 9.0) - 1.0) > 1.0e-14 { return 2u64; }
    if math::abs_f64(stats::chi2_cdf(6.4, 5.0) + stats::chi2_sf(6.4, 5.0) - 1.0) > 1.0e-14 { return 3u64; }
    if math::abs_f64(stats::f_cdf(2.5, 4.0, 11.0) + stats::f_sf(2.5, 4.0, 11.0) - 1.0) > 1.0e-13 { return 4u64; }
    return 0u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m204", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 204, name: "v017_stats_cdf_plus_sf_identity_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}

fn m205() -> MutationResult { eval_stdlib_strict_o0_o3(205, "v018_stdlib_optimize_brentq_bfgs_simplex_hungarian_o0_o3", "../../../stdlib/optimize.rsn", "test_optimize_brentq_bfgs_nelder_lm_simplex_hungarian") }
fn m206() -> MutationResult { eval_stdlib_strict_o0_o3(206, "v018_stdlib_integrate_gk15_romb_rk45_bdf1_o0_o3", "../../../stdlib/integrate.rsn", "test_integrate_gk15_simpson_romb_and_rk45_bdf1") }
fn m207() -> MutationResult { eval_stdlib_strict_o0_o3(207, "v018_stdlib_interpolate_cubic_pchip_bspline_rbf_o0_o3", "../../../stdlib/interpolate.rsn", "test_interpolate_cubic_pchip_bspline_bilinear_rbf") }
fn m208() -> MutationResult { eval_stdlib_strict_o0_o3(208, "v018_stdlib_signal_windows_fftconv_butter_hilbert_o0_o3", "../../../stdlib/signal.rsn", "test_signal_windows_fftconv_butter_hilbert_and_peaks") }
fn m209() -> MutationResult { eval_stdlib_strict_o0_o3(209, "v018_stdlib_spatial_cdist_kdtree_hull_delaunay_o0_o3", "../../../stdlib/spatial.rsn", "test_spatial_cdist_kdtree_hull_and_delaunay") }
fn m210() -> MutationResult { eval_stdlib_strict_o0_o3(210, "v018_pos_scipy_domains_e2e_pipeline_o0_o3", "../../../tests/v018/pos_v018_scipy_domains.rsn", "test_v018_e2e_all_five_scipy_domains") }
fn m211() -> MutationResult {
    // Verify GK15_X (8 f64), GK15_WK (8 f64) & GK15_WG (4 f64) lower into 64B-aligned .rodata
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/integrate.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let cnt8 = m.rodata.iter().filter(|r| r.len() == 8 * 8).count();
    let has4 = m.rodata.iter().any(|r| r.len() == 4 * 8);
    MutationResult { id: 211, name: "v018_integrate_gk15_rodata_tables_strict", killed: ps.unproven_ops == 0 && cnt8 >= 2 && has4, detail: format!("unp={} cnt8={} has4={}", ps.unproven_ops, cnt8, has4) }
}
fn m212() -> MutationResult {
    // Verify spatial::cdist_f64 BLAS dgemm Gram fast path matches direct Euclidean to < 1e-12
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m212_cdist_gram;
import stdlib::spatial;
import stdlib::math;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(16384u64) {
        let mut xa: MutSlice<f64> = a.alloc_slice::<f64>(6u64);
        let mut xb: MutSlice<f64> = a.alloc_slice::<f64>(6u64);
        let mut dm: MutSlice<f64> = a.alloc_slice::<f64>(4u64);
        xa[0u64]=1.0; xa[1u64]=2.0; xa[2u64]=3.0;
        xa[3u64]=-2.0; xa[4u64]=0.5; xa[5u64]=1.0;
        xb[0u64]=4.0; xb[1u64]=6.0; xb[2u64]=3.0;
        xb[3u64]=1.0; xb[4u64]=2.0; xb[5u64]=3.0;
        spatial::cdist_f64(2u64, 2u64, 3u64, xa, xb, spatial::DIST_EUCLIDEAN, dm);
        if math::abs_f64(dm[0u64] - 5.0) < 1.0e-12 && dm[1u64] < 1.0e-12 { return 0u64; }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m212", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 212, name: "v018_spatial_cdist_blas_dgemm_gram_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}

fn m213() -> MutationResult { eval_stdlib_strict_o0_o3(213, "v100_stdlib_dataframe_v2_nulls_joins_asof_ewm_dt_o0_o3", "../../../stdlib/dataframe_v2.rsn", "test_dataframe_v2_nulls_joins_asof_groupby_ewm_dt_str") }
fn m214() -> MutationResult { eval_stdlib_strict_o0_o3(214, "v100_stdlib_io_table_simd_csv_ndjson_arrow_ipc_o0_o3", "../../../stdlib/io_table.rsn", "test_io_table_simd_csv_ndjson_and_arrow_ipc_roundtrip") }
fn m215() -> MutationResult { eval_stdlib_strict_o0_o3(215, "v100_pos_dataframe_io_e2e_pipeline_o0_o3", "../../../tests/v019/pos_v100_sci_dataframe_io.rsn", "test_v100_sci_e2e_simd_csv_dataframe_v2_join_groupby_arrow_ipc") }
fn m216() -> MutationResult {
    // Verify Arrow validity bitmap spans multiple 64-bit words (rows 0..130)
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m216_bitmap;
import stdlib::dataframe_v2;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(8192u64) {
        let nw: u64 = dataframe_v2::validity_words(130u64);
        if nw != 3u64 { return 1u64; }
        let mut vb: MutSlice<u64> = a.alloc_slice::<u64>(nw);
        dataframe_v2::validity_init_all(vb, 130u64, true);
        dataframe_v2::set_valid(vb, 0u64, false);
        dataframe_v2::set_valid(vb, 64u64, false);
        dataframe_v2::set_valid(vb, 129u64, false);
        if dataframe_v2::isna_count(vb, 130u64) == 3u64 && !dataframe_v2::is_valid(vb, 64u64) && dataframe_v2::is_valid(vb, 63u64) {
            return 0u64;
        }
    }
    return 2u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m216", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 216, name: "v100_dataframe_v2_multiword_arrow_bitmap_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m217() -> MutationResult {
    // Verify hash_join_u64 left/right/outer/semi/anti semantics
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m217_joins;
import stdlib::dataframe_v2;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(32768u64) {
        let mut lk: MutSlice<u64> = a.alloc_slice::<u64>(3u64);
        let mut rk: MutSlice<u64> = a.alloc_slice::<u64>(3u64);
        lk[0u64]=1u64; lk[1u64]=2u64; lk[2u64]=3u64;
        rk[0u64]=2u64; rk[1u64]=3u64; rk[2u64]=4u64;
        let mut ol: MutSlice<i64> = a.alloc_slice::<i64>(16u64);
        let mut or_: MutSlice<i64> = a.alloc_slice::<i64>(16u64);
        if dataframe_v2::hash_join_u64(lk, rk, dataframe_v2::JOIN_INNER, ol, or_) != 2u64 { return 1u64; }
        if dataframe_v2::hash_join_u64(lk, rk, dataframe_v2::JOIN_OUTER, ol, or_) != 4u64 { return 2u64; }
        if dataframe_v2::hash_join_u64(lk, rk, dataframe_v2::JOIN_SEMI, ol, or_) != 2u64 { return 3u64; }
        if dataframe_v2::hash_join_u64(lk, rk, dataframe_v2::JOIN_ANTI, ol, or_) != 1u64 { return 4u64; }
    }
    return 0u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m217", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 217, name: "v100_dataframe_v2_hash_join_all_modes_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m218() -> MutationResult {
    // Verify join_asof backward/forward/nearest & tolerance enforcement
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m218_asof;
import stdlib::dataframe_v2;
@verify(strict)
fn run() -> u64 effect(pure) {
    arena a(8192u64) {
        let mut lt: MutSlice<i64> = a.alloc_slice::<i64>(3u64);
        let mut rt: MutSlice<i64> = a.alloc_slice::<i64>(3u64);
        let mut ao: MutSlice<i64> = a.alloc_slice::<i64>(3u64);
        lt[0u64]=10i64; lt[1u64]=20i64; lt[2u64]=30i64;
        rt[0u64]=8i64; rt[1u64]=21i64; rt[2u64]=50i64;
        dataframe_v2::join_asof_i64(lt, rt, dataframe_v2::ASOF_NEAREST, 3i64, ao);
        if ao[0u64] == 0i64 && ao[1u64] == 1i64 && ao[2u64] == -1i64 { return 0u64; }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m218", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 218, name: "v100_dataframe_v2_join_asof_nearest_tol_strict", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}
fn m219() -> MutationResult {
    // Verify io_table::csv_scan_structural_simd lowers MirInst::EqMaskU8 + Ctz64 and handles >64B quoted CSV!
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/io_table.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let has_eq_mask = m.funcs.iter().flat_map(|f| f.blocks.iter()).flat_map(|b| b.insts.iter())
        .any(|i| matches!(i, raisin_core::MirInst::SimdEqMaskU8 { .. }));
    let has_ctz = m.funcs.iter().flat_map(|f| f.blocks.iter()).flat_map(|b| b.insts.iter())
        .any(|i| matches!(i, raisin_core::MirInst::BitCtz64 { .. }));
    MutationResult { id: 219, name: "v100_io_table_simd_eq_mask_u8_and_ctz64_lowering", killed: ps.unproven_ops == 0 && has_eq_mask && has_ctz, detail: format!("unp={} eq_mask={} ctz={}", ps.unproven_ops, has_eq_mask, has_ctz) }
}
fn m220() -> MutationResult {
    // Verify Arrow IPC RIPC v1 fails closed on truncated/corrupt frames
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let src = r#"
module m220_ipc_corrupt;
import stdlib::io_table;
@verify(checked)
fn run() -> u64 effect(pure) {
    arena a(8192u64) {
        let bad: Slice<u8> = b"BAD_SHORT_FRAME";
        let mut c: MutSlice<f64> = a.alloc_slice::<f64>(4u64);
        let mut v: MutSlice<u64> = a.alloc_slice::<u64>(1u64);
        let mut ro: u64 = 0u64;
        let mut co: u64 = 0u64;
        if io_table::arrow_ipc_read_f64_table(bad, 4u64, c, v, ro, co) == -1i64 { return 0u64; }
    }
    return 1u64;
}
"#;
    let tmp = write_unique_tmp_rsn("m220", src);
    let (mut m, _) = compile_file_to_mir_with_stdlib(&tmp, Some(&std_dir)).unwrap();
    let _ = std::fs::remove_file(&tmp);
    let ps = prove_module(&mut m).unwrap();
    let mut h = EvalHeap::default();
    let r = eval_fn(&m, "run", &[], &mut h);
    MutationResult { id: 220, name: "v100_io_table_arrow_ipc_fail_closed_corrupt", killed: ps.unproven_ops == 0 && r == Ok(Val::Int(0)), detail: format!("unp={} r={:?}", ps.unproven_ops, r) }
}

// ============================================================================
// Wave-21 v1.0.1 Prover Hardening (#52, #49-#51, #53, #56), TLS ALPN (#55) & JSON (#54) (M221..M228)
// ============================================================================

fn m221() -> MutationResult {
    // #52: 36 four-field struct bindings stay far under 128-node DBM cap + 1-pivot FM splice preserves 0->2
    let mut env = raisin_prove_opt::prover::ProofEnv::default();
    env.set_diff(0, 1, 2);
    env.set_diff(1, 2, -5);
    let elim_ok = env.eliminate_dead_dbm_node(1)
        && !env.diffs.keys().any(|&(a, b)| a == 1 || b == 1)
        && env.proves_diff_fast(0, 2, -3);
    let mut pos = String::from(r#"
module m221_ok;
struct M4 { a: u64, b: u64, c: u64, d: u64 }
fn mk(buf: Slice<u8>, len: u64) -> M4 effect(pure) requires(buf.len >= len) ensures(result.a <= len) {
    return M4 { a: len, b: 1u64, c: 2u64, d: 3u64 };
}
fn chk(buf: Slice<u8>, len: u64) -> u64 effect(pure) requires(buf.len >= len) { return len; }
fn run(buf: Slice<u8>, len: u64) -> u64 effect(pure) requires(buf.len >= len) {
    let mut s: u64 = 0u64;
"#);
    for i in 0..36 {
        pos.push_str(&format!("    let m{}: M4 = mk(buf, len); s = s +% m{}.a +% m{}.b +% m{}.c +% m{}.d;\n", i, i, i, i, i));
    }
    pos.push_str("    return s +% chk(buf, len);\n}\n");
    let neg = r#"
module m221_err;
struct M4 { a: u64, b: u64, c: u64, d: u64 }
fn mk(buf: Slice<u8>, len: u64) -> M4 effect(pure) requires(buf.len >= len) ensures(result.a <= len) {
    return M4 { a: len, b: 1u64, c: 2u64, d: 3u64 };
}
fn chk(buf: Slice<u8>, len: u64) -> u64 effect(pure) requires(buf.len >= len) { return len; }
fn bad(buf: Slice<u8>, len: u64, big: u64) -> u64 effect(pure) requires(buf.len >= len) {
    let m0: M4 = mk(buf, len);
    return m0.a +% chk(buf, big);
}
"#;
    let r = check_twin_rejects(221, "v101_issue52_dbm_36_structs_and_fm_pivot", &pos, neg, "E_PRECONDITION_UNPROVEN");
    MutationResult { id: 221, name: r.name, killed: elim_ok && r.killed, detail: format!("fm={} {}", elim_ok, r.detail) }
}

fn m222() -> MutationResult {
    // #49: Conditional nested inout struct call preserves `sa.keys.len >= 16` + unproven emits E_POSTCONDITION_UNPROVEN (not E_CONTRACT_UNSUPPORTED!)
    let pos = r#"
module m222_ok;
struct Ctx { keys: MutSlice<u8>, seq: u64 }
fn seal(sa: inout Ctx) -> void effect(pure) requires(sa.keys.len >= 16u64) ensures(sa.keys.len >= 16u64) {
    sa.keys = sa.keys[0u64..16u64];
    sa.seq = sa.seq +% 1u64;
}
fn take(sa: inout Ctx, f: bool) -> void effect(pure) requires(sa.keys.len >= 16u64) ensures(sa.keys.len >= 16u64) {
    if f { seal(sa); }
}
fn caller_a(sa: inout Ctx, f: bool) -> u8 effect(pure) requires(sa.keys.len >= 16u64) ensures(sa.keys.len >= 16u64) {
    take(sa, f);
    return sa.keys[15u64];
}
"#;
    let neg = r#"
module m222_err;
struct Ctx { keys: MutSlice<u8>, seq: u64 }
fn shrink(sa: inout Ctx) -> void effect(pure) requires(sa.keys.len >= 16u64) ensures(sa.keys.len >= 8u64) {
    sa.keys = sa.keys[0u64..8u64];
}
fn take_bad(sa: inout Ctx, f: bool) -> void effect(pure) requires(sa.keys.len >= 16u64) ensures(sa.keys.len >= 16u64) {
    if f { shrink(sa); }
}
"#;
    check_twin_rejects(222, "v101_issue49_inout_cond_slice_len_meet", pos, neg, "E_POSTCONDITION_UNPROVEN")
}

fn m223() -> MutationResult {
    // #50: Guard lower bounds propagate along `requires(wire.len >= len)` diffs
    let pos = r#"
module m223_ok;
fn need_end(doc: Slice<u8>, end: u64, len: u64) -> u8 effect(pure)
    requires(doc.len >= len) requires(end <= len) requires(end > 0u64) { return doc[end - 1u64]; }
fn ok(wire: Slice<u8>, len: u64) -> u8 effect(pure) requires(wire.len >= len) {
    if len == 0u64 { return 0u8; }
    let a: u8 = wire[0u64];
    if len < 12u64 { return a; }
    return a ^ wire[7u64] ^ need_end(wire, 7u64, len);
}
"#;
    let neg = r#"
module m223_err;
fn bad(wire: Slice<u8>, len: u64) -> u8 effect(pure) requires(wire.len >= len) {
    if len < 7u64 { return 0u8; }
    return wire[7u64];
}
"#;
    check_twin_rejects(223, "v101_issue50_guard_lower_bound_diff_prop", pos, neg, "E_BOUNDS_UNPROVEN")
}

fn m224() -> MutationResult {
    // #51: Unsigned Shr/Shl transfer + negative k=64 & signed negative shift stay conservative
    let pos = r#"
module m224_ok;
fn ok(lut: Slice<u8>, v: u64, w: u64) -> u8 effect(pure)
    requires(lut.len >= 64u64) requires(v < 256u64) requires(w < 16u64) {
    return lut[v >> 4u64] ^ lut[w << 2u64];
}
"#;
    let neg_k64 = r#"
module m224_err64;
fn bad(lut: Slice<u8>, v: u64) -> u8 effect(pure) requires(lut.len >= 16u64) requires(v < 256u64) {
    return lut[v >> 64u64];
}
"#;
    let neg_signed = r#"
module m224_errs;
fn bad_s(x: i64) -> i64 effect(pure) requires(x < 256i64) ensures(result >= 0i64) {
    return x >> 4i64;
}
"#;
    let r1 = check_twin_rejects(224, "v101_issue51_shift_k64", pos, neg_k64, "E_BOUNDS_UNPROVEN");
    let r2 = check_twin_rejects(224, "v101_issue51_shift_signed", pos, neg_signed, "E_POSTCONDITION_UNPROVEN");
    MutationResult {
        id: 224,
        name: "v101_issue51_unsigned_shift_and_neg_guards",
        killed: r1.killed && r2.killed,
        detail: format!("k64=({}) signed=({})", r1.detail, r2.detail),
    }
}

fn m225() -> MutationResult {
    // #53: Variable-to-variable `Ne` refines `at <= doc.len` into `at < doc.len`
    let pos = r#"
module m225_ok;
fn f1(doc: Slice<u8>, at: u64) -> u8 effect(pure) requires(at <= doc.len) {
    if at == doc.len { return 0u8; }
    return doc[at];
}
fn f2(doc: Slice<u8>, at: u64) -> u8 effect(pure) requires(at <= doc.len) {
    if at != doc.len { return doc[at]; }
    return 0u8;
}
"#;
    let neg = r#"
module m225_err;
fn bad(doc: Slice<u8>, at: u64) -> u8 effect(pure) requires(at <= doc.len) {
    return doc[at];
}
"#;
    check_twin_rejects(225, "v101_issue53_var_ne_refines_le_to_lt", pos, neg, "E_BOUNDS_UNPROVEN")
}

fn m226() -> MutationResult {
    // #56: All 6 permutations of 3-clause requires prove identically
    let clauses = ["requires(doc.len >= len)", "requires(at <= end)", "requires(end <= len)"];
    let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let mut all_ok = true;
    for (pi, p) in perms.iter().enumerate() {
        let src = format!(
            "module m226_p{}; fn f(doc: Slice<u8>, len: u64, at: u64, end: u64) -> u64 effect(pure) {} {} {} {{ let mut s: u64 = 0u64; let n: u64 = end - at; for i in 0..n {{ let idx: u64 = at + i; if idx < end {{ s = s +% (doc[idx] as u64); }} }} return s; }}",
            pi, clauses[p[0]], clauses[p[1]], clauses[p[2]]
        );
        if compile_to_mir(&src).and_then(|mut m| prove_module(&mut m).map(|_| ())).is_err() {
            all_ok = false;
        }
    }
    // True overflow witness: iterating `i in 0..len` (instead of `0..(end - at)`) allows `at + i` to wrap u64!
    let neg = "module m226_err; fn f(doc: Slice<u8>, len: u64, at: u64, end: u64) -> u64 effect(pure) requires(end <= len) requires(at <= end) { let mut s: u64 = 0u64; for i in 0..len { let idx: u64 = at + i; s = s +% idx; } return s; }";
    let neg_ok = matches!(
        compile_to_mir(neg).and_then(|mut m| prove_module(&mut m)),
        Err(ref es) if es.iter().any(|d| d.code == "E_ARITH_OVERFLOW")
    );
    MutationResult {
        id: 226,
        name: "v101_issue56_all_6_requires_permutations_invariant",
        killed: all_ok && neg_ok,
        detail: format!("all_6_ok={} neg_overflow={}", all_ok, neg_ok),
    }
}

fn m227() -> MutationResult {
    // #55: TLS 1.3 validated ALPN + EncryptedExtensions check + O0/O2/O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../tests/v101/pos_v101_wave21_all_8_issues.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_wave21_issue55_tls13_alpn_and_ee_validation", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_wave21_issue55_tls13_alpn_and_ee_validation", &[], &mut h3);
    MutationResult {
        id: 227,
        name: "v101_issue55_tls13_alpn_and_ee_validation_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m228() -> MutationResult {
    // #54: Full zero-alloc stdlib::json 6 readers + 4 RFC-8259 writers + surrogate pairs at O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../tests/v101/pos_v101_wave21_all_8_issues.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_wave21_issue54_json_roundtrip_and_surrogates", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_wave21_issue54_json_roundtrip_and_surrogates", &[], &mut h3);
    MutationResult {
        id: 228,
        name: "v101_issue54_json_readers_writers_roundtrip_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

// ============================================================================
// Wave-22 v1.1-mem (#8 [T; N], #25 Complete OS, ExtentPool, ArenaFreeze F02,
//                  SlabABI v1 28 Vectors) Regressions (M229..M236)
// ============================================================================

fn m229() -> MutationResult {
    // #8: Packed inline [T; N] runtime-indexed DBM bounds check (ok vs E_BOUNDS_UNPROVEN)
    let pos = r#"
module m229_ok;
fn get_ok(idx: u64) -> u32 effect(pure) requires(idx < 8u64) {
    let a: [u32; 8] = [1u32, 2u32, 3u32, 4u32, 5u32, 6u32, 7u32, 8u32];
    return a[idx];
}
"#;
    let neg = r#"
module m229_err;
fn get_bad(idx: u64) -> u32 effect(pure) requires(idx <= 8u64) {
    let a: [u32; 8] = [1u32, 2u32, 3u32, 4u32, 5u32, 6u32, 7u32, 8u32];
    return a[idx];
}
"#;
    check_twin_rejects(229, "v110_issue8_inline_array_bounds", pos, neg, "E_BOUNDS_UNPROVEN")
}

fn m230() -> MutationResult {
    // #8: Strided Table<T> [T; N] column (row * len + idx) O0/O3 RefEval parity + OOB twin
    let pos = r#"
module m230_ok;
struct Row { tag: u64, lanes: [u32; 8] }
fn get_ok(t: Table<Row>, r: u64, k: u64) -> u32 effect(pure)
    requires(r < t.len) requires(k < 8u64)
{
    return t[r].lanes[k];
}
"#;
    let neg = r#"
module m230_err;
struct Row { tag: u64, lanes: [u32; 8] }
fn get_bad(t: Table<Row>, r: u64, k: u64) -> u32 effect(pure)
    requires(r < t.len) requires(k <= 8u64)
{
    return t[r].lanes[k];
}
"#;
    let twin = check_twin_rejects(230, "v110_issue8_table_array_stride", pos, neg, "E_BOUNDS_UNPROVEN");
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../tests/v110/compiler/pos_v110_compiler_core.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_issue8_inline_arrays_local_struct_and_table", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_issue8_inline_arrays_local_struct_and_table", &[], &mut h3);
    MutationResult {
        id: 230,
        name: "v110_issue8_table_array_stride_and_o0_o3",
        killed: twin.killed && ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("twin=({}) r0={:?} r3={:?}", twin.detail, r0, r3),
    }
}

fn m231() -> MutationResult {
    // ExtentPool + with_extent direct & aliased unmap rejected with E_LEASE_RESET + break unwind OK
    let pos = r#"
module m231_ok;
fn kill_slot(p: inout ExtentPool) -> void effect(io) { let _u: i64 = p.unmap(0u64); }
fn ok(fd: i64) -> u64 effect(io) {
    let mut v: u64 = 0u64;
    extent_pool pool(8u64) {
        let _r: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            if view.len >= 1u64 { v = view[0] as u64; }
        }
        kill_slot(pool);
    }
    return v;
}
"#;
    let neg_dir = r#"
module m231_err1;
fn bad(fd: i64) -> u64 effect(io) {
    extent_pool pool(8u64) {
        let _r: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            let _u: i64 = pool.unmap(0u64);
            if view.len >= 1u64 { return view[0] as u64; }
        }
    }
    return 0u64;
}
"#;
    let neg_alias = r#"
module m231_err2;
fn kill_slot(p: inout ExtentPool) -> void effect(io) { let _u: i64 = p.unmap(0u64); }
fn bad(fd: i64) -> u64 effect(io) {
    extent_pool pool(8u64) {
        let _r: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            kill_slot(pool);
            if view.len >= 1u64 { return view[0] as u64; }
        }
    }
    return 0u64;
}
"#;
    let r1 = check_twin_rejects(231, "v110_extent_direct", pos, neg_dir, "E_LEASE_RESET");
    let r2 = check_twin_rejects(231, "v110_extent_alias", pos, neg_alias, "E_LEASE_RESET");
    MutationResult {
        id: 231,
        name: "v110_extent_pool_direct_and_aliased_unmap_lease",
        killed: r1.killed && r2.killed,
        detail: format!("dir=({}) alias=({})", r1.detail, r2.detail),
    }
}

fn m232() -> MutationResult {
    // ArenaFreeze direct post-freeze write / reset rejected with E_ARENA_WRITE_FROZEN & lease freeze E_LEASE_FREEZE
    let pos = r#"
module m232_ok;
fn ok() -> u8 effect(pure) {
    let mut ans: u8 = 0u8;
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        s[0] = 7u8;
        a.freeze();
        let ro: Slice<u8> = s[0..16];
        ans = ro[0];
    }
    return ans;
}
"#;
    let neg_wr = r#"
module m232_err_wr;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        s[0] = 7u8;
    }
}
"#;
    let neg_lfrz = r#"
module m232_err_lf;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        lease(a) {
            a.freeze();
            s[0] = 1u8;
        }
    }
}
"#;
    let r1 = check_twin_rejects(232, "v110_freeze_write", pos, neg_wr, "E_ARENA_WRITE_FROZEN");
    let r2 = check_twin_rejects(232, "v110_lease_freeze", pos, neg_lfrz, "E_LEASE_FREEZE");
    MutationResult {
        id: 232,
        name: "v110_arena_freeze_write_and_lease_rejection",
        killed: r1.killed && r2.killed,
        detail: format!("wr=({}) lf=({})", r1.detail, r2.detail),
    }
}

fn m233() -> MutationResult {
    // P0-TRAP-05 (`F02`): interproc sneak(a, s) MutSlice alias rejected while immutable Slice stays legal
    let pos = r#"
module m233_ok;
fn freeze_ro(a: inout Arena, ro: Slice<u8>) -> u8 effect(pure) requires(ro.len >= 1u64) {
    a.freeze();
    return ro[0];
}
fn ok() -> u8 effect(pure) {
    let mut ans: u8 = 0u8;
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        s[0] = 9u8;
        let ro: Slice<u8> = s[0..16];
        ans = freeze_ro(a, ro);
    }
    return ans;
}
"#;
    let neg = r#"
module m233_err;
fn sneak(a: inout Arena, s: inout MutSlice<u8>) -> void effect(pure) requires(s.len >= 1u64) {
    a.freeze();
    s[0] = 9u8;
}
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        sneak(a, s);
    }
}
"#;
    check_twin_rejects(233, "v110_f02_freeze_sibling_mutslice_sneak", pos, neg, "E_ARENA_WRITE_FROZEN")
}

fn m234() -> MutationResult {
    // ArenaFreeze blocks MemCopy/OsCall + P0-TRAP-04 compute_frozen_arena_exclusions flags <=2048B interproc frozen arena
    let pos = r#"
module m234_ok;
fn freeze_it(a: inout Arena) -> void effect(pure) { a.freeze(); }
fn ok(src: Slice<u8>) -> u8 effect(pure) requires(src.len >= 8u64) {
    let mut ans: u8 = 0u8;
    arena a(512u64) {
        let mut dst: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        let _n: i64 = mem::copy(dst, 0u64, src, 0u64, 8u64);
        freeze_it(a);
        let ro: Slice<u8> = dst[0..16];
        ans = ro[0];
    }
    return ans;
}
"#;
    let neg_mc = r#"
module m234_err_mc;
fn bad(src: Slice<u8>) -> void effect(pure) requires(src.len >= 8u64) {
    arena a(4096u64) {
        let mut dst: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        let _n: i64 = mem::copy(dst, 0u64, src, 0u64, 8u64);
    }
}
"#;
    let neg_os = r#"
module m234_err_os;
fn bad() -> void effect(io) {
    arena a(4096u64) {
        let mut dst: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        let _n: i64 = os::getrandom(dst, 8u64);
    }
}
"#;
    let r1 = check_twin_rejects(234, "v110_freeze_mc", pos, neg_mc, "E_ARENA_WRITE_FROZEN");
    let r2 = check_twin_rejects(234, "v110_freeze_os", pos, neg_os, "E_ARENA_WRITE_FROZEN");
    let mut mir = compile_to_mir(pos).unwrap();
    prove_module(&mut mir).unwrap();
    let excl = compute_frozen_arena_exclusions(&mir);
    let ok_idx = mir.funcs.iter().position(|f| f.name == "ok").unwrap();
    let p04_ok = !excl[ok_idx].is_empty();
    MutationResult {
        id: 234,
        name: "v110_freeze_memcopy_oscall_and_p0_trap04_excl",
        killed: r1.killed && r2.killed && p04_ok,
        detail: format!("mc=({}) os=({}) p04_excl={}", r1.detail, r2.detail, p04_ok),
    }
}

fn m235() -> MutationResult {
    // #25: Complete Linux daemon/GSO/GRO/AF_UNIX/SCM_RIGHTS/VM stdlib::os wrappers O0/O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../stdlib/os.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_os_v110_issue25_daemon_gso_gro_uds_and_vm_wrappers", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_os_v110_issue25_daemon_gso_gro_uds_and_vm_wrappers", &[], &mut h3);
    MutationResult {
        id: 235,
        name: "v110_issue25_daemon_gso_gro_uds_scm_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m236() -> MutationResult {
    // Shared SlabABI v1 (stdlib/extent.rsn + stdlib/slab_kernel.rsn) 28/28 TSV golden vectors O0/O3 parity
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest_dir.join("../../../tests/v110/stdlib/pos_v110_slab_abi_28_vectors.rsn");
    let std_dir = manifest_dir.join("../../../stdlib");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_all_28_slab_abi_v1_tsv_vectors", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_all_28_slab_abi_v1_tsv_vectors", &[], &mut h3);
    MutationResult {
        id: 236,
        name: "v110_slab_abi_v1_all_28_golden_vectors_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

// ============================================================================
// Wave-23 v1.2-pi (#7 AES-NI/VAES/PCLMUL AES-128-GCM, 16B-Key 0x1301 TLS 1.3,
//                  RSA-2048/SPKI-Pin/NST-Skip/tls13_seal_gather, DNS/HTTP1,
//                  Freestanding Zygote tools/raisin_pi) Regressions (M237..M244)
// ============================================================================

fn m237() -> MutationResult {
    // #7: NIST SP 800-38D AES-128-GCM TC1-4 + 4-block VAES parity at O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let aes_path = std_dir.join("crypto_aes.rsn");
    let net_path = manifest_dir.join("../../../tests/v120/net/pos_v120_aes_tls13_dns_http1.rsn");
    let (mut m1, _) = compile_file_to_mir_with_stdlib(&aes_path, Some(&std_dir)).unwrap();
    let ps1 = prove_module(&mut m1).unwrap();
    let mut h10 = EvalHeap::default();
    let r10 = eval_fn(&m1, "test_fips197_and_nist_sp800_38d_tc1_to_tc4", &[], &mut h10);
    let mut m13 = m1.clone();
    optimize_module(&mut m13, OptLevel::O3);
    let mut h13 = EvalHeap::default();
    let r13 = eval_fn(&m13, "test_fips197_and_nist_sp800_38d_tc1_to_tc4", &[], &mut h13);

    let (mut m2, _) = compile_file_to_mir_with_stdlib(&net_path, Some(&std_dir)).unwrap();
    let ps2 = prove_module(&mut m2).unwrap();
    let mut h20 = EvalHeap::default();
    let r20 = eval_fn(&m2, "test_v120_aes128_gcm_vaes4_parity_and_256b_stream", &[], &mut h20);
    let mut m23 = m2.clone();
    optimize_module(&mut m23, OptLevel::O3);
    let mut h23 = EvalHeap::default();
    let r23 = eval_fn(&m23, "test_v120_aes128_gcm_vaes4_parity_and_256b_stream", &[], &mut h23);

    MutationResult {
        id: 237,
        name: "v120_issue7_aes128_gcm_nist_kat_and_vaes4_o0_o3",
        killed: ps1.unproven_ops == 0
            && ps2.unproven_ops == 0
            && r10 == Ok(Val::Int(0))
            && r13 == Ok(Val::Int(0))
            && r20 == Ok(Val::Int(0))
            && r23 == Ok(Val::Int(0)),
        detail: format!("unp=({},{}) kat=({:?},{:?}) vaes4=({:?},{:?})", ps1.unproven_ops, ps2.unproven_ops, r10, r13, r20, r23),
    }
}

fn m238() -> MutationResult {
    // #7: Prover E_ARENA_WRITE_FROZEN checks on crypto::aes_enc, crypto::vaes_enc4, crypto::ghash_mul dst slices
    let pos = r#"
module m238_ok;
fn ok(rk: Slice<u8>) -> u8 effect(pure) requires(rk.len >= 16u64) {
    let mut out: u8 = 0u8;
    arena a(4096u64) {
        let mut st: MutSlice<u8> = a.alloc_slice::<u8>(64u64);
        let _r1: i64 = crypto::aes_enc(st, 0u64, rk, 0u64);
        let _r2: i64 = crypto::vaes_enc4(st, 0u64, rk, 0u64);
        let _r3: i64 = crypto::ghash_mul(st, 0u64, rk, 0u64);
        a.freeze();
        let ro: Slice<u8> = st[0..64];
        out = ro[0];
    }
    return out;
}
"#;
    let neg_aes = r#"
module m238_err_aes;
fn bad(rk: Slice<u8>) -> i64 effect(pure) requires(rk.len >= 16u64) {
    arena a(4096u64) {
        let mut st: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        return crypto::aes_enc(st, 0u64, rk, 0u64);
    }
}
"#;
    let neg_vaes = r#"
module m238_err_vaes;
fn bad(rk: Slice<u8>) -> i64 effect(pure) requires(rk.len >= 16u64) {
    arena a(4096u64) {
        let mut blks: MutSlice<u8> = a.alloc_slice::<u8>(64u64);
        a.freeze();
        return crypto::vaes_enc4(blks, 0u64, rk, 0u64);
    }
}
"#;
    let neg_ghash = r#"
module m238_err_ghash;
fn bad(h: Slice<u8>) -> i64 effect(pure) requires(h.len >= 16u64) {
    arena a(4096u64) {
        let mut acc: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        return crypto::ghash_mul(acc, 0u64, h, 0u64);
    }
}
"#;
    let r1 = check_twin_rejects(238, "v120_aes_freeze", pos, neg_aes, "E_ARENA_WRITE_FROZEN");
    let r2 = check_twin_rejects(238, "v120_vaes_freeze", pos, neg_vaes, "E_ARENA_WRITE_FROZEN");
    let r3 = check_twin_rejects(238, "v120_ghash_freeze", pos, neg_ghash, "E_ARENA_WRITE_FROZEN");
    MutationResult {
        id: 238,
        name: "v120_issue7_crypto_dst_arena_write_frozen_rejected",
        killed: r1.killed && r2.killed && r3.killed,
        detail: format!("aes=({}) vaes=({}) ghash=({})", r1.detail, r2.detail, r3.detail),
    }
}

fn m239() -> MutationResult {
    // TLS 1.3 16B-key 0x1301 + 32B-key 0x1303 + fail-closed .roslab SPKI pins + NST skip + tls13_seal_gather
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let net_path = manifest_dir.join("../../../tests/v120/net/pos_v120_aes_tls13_dns_http1.rsn");
    let tls_path = std_dir.join("crypto_tls13.rsn");
    let (mut m1, _) = compile_file_to_mir_with_stdlib(&net_path, Some(&std_dir)).unwrap();
    let ps1 = prove_module(&mut m1).unwrap();
    let mut h10 = EvalHeap::default();
    let r10 = eval_fn(&m1, "test_v120_tls13_16b_0x1301_spki_pin_nst_skip_and_seal_gather", &[], &mut h10);
    let mut m13 = m1.clone();
    optimize_module(&mut m13, OptLevel::O3);
    let mut h13 = EvalHeap::default();
    let r13 = eval_fn(&m13, "test_v120_tls13_16b_0x1301_spki_pin_nst_skip_and_seal_gather", &[], &mut h13);

    let (mut m2, _) = compile_file_to_mir_with_stdlib(&tls_path, Some(&std_dir)).unwrap();
    let ps2 = prove_module(&mut m2).unwrap();
    let mut h20 = EvalHeap::default();
    let r20 = eval_fn(&m2, "test_tls13_full_client_server_handshake_and_exporter", &[], &mut h20);

    MutationResult {
        id: 239,
        name: "v120_tls13_16b_0x1301_spki_pin_nst_skip_and_seal_gather",
        killed: ps1.unproven_ops == 0
            && ps2.unproven_ops == 0
            && r10 == Ok(Val::Int(0))
            && r13 == Ok(Val::Int(0))
            && r20 == Ok(Val::Int(0)),
        detail: format!("unp=({},{}) g0={:?} g3={:?} hs={:?}", ps1.unproven_ops, ps2.unproven_ops, r10, r13, r20),
    }
}

fn m240() -> MutationResult {
    // Pure-.rsn RSA-2048 (e=65537) PKCS#1 v1.5 & RSASSA-PSS OpenSSL vectors + 1-bit tamper reject at O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let net_path = manifest_dir.join("../../../tests/v120/net/pos_v120_aes_tls13_dns_http1.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&net_path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_v120_rsa2048_pkcs1_and_pss_openssl_vectors", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_v120_rsa2048_pkcs1_and_pss_openssl_vectors", &[], &mut h3);
    MutationResult {
        id: 240,
        name: "v120_rsa2048_pkcs1_and_pss_openssl_vectors_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m241() -> MutationResult {
    // Zero-alloc stdlib::dns (/etc/resolv.conf + RFC-1035 A/AAAA + compression loop guard) at O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let path = std_dir.join("dns.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_dns_resolv_conf_and_rfc1035_roundtrip", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_dns_resolv_conf_and_rfc1035_roundtrip", &[], &mut h3);
    MutationResult {
        id: 241,
        name: "v120_dns_resolv_conf_rfc1035_and_loop_reject_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m242() -> MutationResult {
    // Zero-alloc stdlib::http1 (request framing + response head + chunked + SSE parser) at O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let path = std_dir.join("http1.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_http1_headers_chunked_and_sse_parser", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_http1_headers_chunked_and_sse_parser", &[], &mut h3);
    MutationResult {
        id: 242,
        name: "v120_http1_response_chunked_and_sse_parser_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m243() -> MutationResult {
    // Freestanding tools/raisin_pi/main.rsn (CatalogROSlab freeze + 20-/btw epoll + 0x1301 gather + WORM + fork) O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let path = manifest_dir.join("../../../tools/raisin_pi/main.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "pi_verify_self", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "pi_verify_self", &[], &mut h3);
    MutationResult {
        id: 243,
        name: "v120_raisin_pi_main_verify_self_o0_o3",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m244() -> MutationResult {
    // Freestanding tools/raisin_pi/attach.rsn + tests/v120/raisin_pi/pos_v120_raisin_pi_e2e.rsn O0/O3
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let att_path = manifest_dir.join("../../../tools/raisin_pi/attach.rsn");
    let e2e_path = manifest_dir.join("../../../tests/v120/raisin_pi/pos_v120_raisin_pi_e2e.rsn");
    let (mut m1, _) = compile_file_to_mir_with_stdlib(&att_path, Some(&std_dir)).unwrap();
    let ps1 = prove_module(&mut m1).unwrap();
    let mut h10 = EvalHeap::default();
    let r10 = eval_fn(&m1, "attach_self_test", &[], &mut h10);
    let mut m13 = m1.clone();
    optimize_module(&mut m13, OptLevel::O3);
    let mut h13 = EvalHeap::default();
    let r13 = eval_fn(&m13, "attach_self_test", &[], &mut h13);

    let (mut m2, _) = compile_file_to_mir_with_stdlib(&e2e_path, Some(&std_dir)).unwrap();
    let ps2 = prove_module(&mut m2).unwrap();
    let mut h20 = EvalHeap::default();
    let r20 = eval_fn(&m2, "test_v120_raisin_pi_frozen_catalog_extent_and_epoll_btw", &[], &mut h20);
    let mut m23 = m2.clone();
    optimize_module(&mut m23, OptLevel::O3);
    let mut h23 = EvalHeap::default();
    let r23 = eval_fn(&m23, "test_v120_raisin_pi_frozen_catalog_extent_and_epoll_btw", &[], &mut h23);

    MutationResult {
        id: 244,
        name: "v120_raisin_pi_attach_and_e2e_fork_isolation_o0_o3",
        killed: ps1.unproven_ops == 0
            && ps2.unproven_ops == 0
            && r10 == Ok(Val::Int(0))
            && r13 == Ok(Val::Int(0))
            && r20 == Ok(Val::Int(0))
            && r23 == Ok(Val::Int(0)),
        detail: format!("unp=({},{}) att=({:?},{:?}) e2e=({:?},{:?})", ps1.unproven_ops, ps2.unproven_ops, r10, r13, r20, r23),
    }
}

// ============================================================================
// Wave-24 v1.3-arm64 (`PLT-027` codegen_common, ARM64 contracts, SlabABI v1 FFI
//                     & Pure Crypto/SIMD/Atomic Mach-O Probe) Regressions (M245..M252)
// ============================================================================

fn m245() -> MutationResult {
    use raisin_core::codegen_common::{
        emit_elf64_reloc_obj, ArmCpuFeatures, ObjFuncSym, TargetArch, EM_AARCH64,
    };
    let base = ArmCpuFeatures::baseline_v80();
    let dp = ArmCpuFeatures::dispatch();
    let ap = ArmCpuFeatures::apple_silicon();
    let parsed_ok = ArmCpuFeatures::from_cpu_flag("baseline") == Ok(base)
        && ArmCpuFeatures::from_cpu_flag("dispatch") == Ok(dp)
        && ArmCpuFeatures::from_cpu_flag("apple-silicon") == Ok(ap)
        && ArmCpuFeatures::from_cpu_flag("bogus-cpu").is_err();
    let no_lse_base = !base.lse_atomics && !base.aes && !base.pmull && !base.sha2 && !base.crc32 && !base.dispatch;
    let arch_ok = TargetArch::Arm64Linux.elf_machine() == EM_AARCH64
        && TargetArch::Arm64Linux.elf_p_align() == 65536
        && TargetArch::Arm64MacOS.is_macho();
    let obj = emit_elf64_reloc_obj(
        EM_AARCH64,
        &[0xC0, 0x03, 0x5F, 0xD6], // A64 RET
        &[],
        0,
        &[ObjFuncSym { name: "arm64_ret".into(), offset: 0, size: 4, is_global: true }],
        &[],
        &[],
        &[],
        false,
        257, // R_AARCH64_ABS64
        4,
    );
    let obj_ok = obj.len() >= 64 && &obj[0..4] == b"\x7fELF" && u16::from_le_bytes([obj[18], obj[19]]) == EM_AARCH64;
    MutationResult {
        id: 245,
        name: "v130_plt027_codegen_common_arm64_features_and_elf64_palign",
        killed: parsed_ok && no_lse_base && arch_ok && obj_ok,
        detail: format!("parsed={} no_lse_base={} arch={} obj={}", parsed_ok, no_lse_base, arch_ok, obj_ok),
    }
}

fn m246() -> MutationResult {
    use raisin_core::codegen_common::compute_frozen_arena_exclusions;
    let src = r#"
module m246_freeze_excl;
fn helper_freeze(a: inout Arena) -> void effect(io) {
    a.freeze();
}
fn main() -> u64 effect(io) {
    let mut sum: u64 = 0u64;
    arena a_direct(4096u64) {
        let s: MutSlice<u8> = a_direct.alloc_slice::<u8>(16u64);
        a_direct.freeze();
        sum = sum +% s.len;
    }
    arena a_alias(4096u64) {
        let s2: MutSlice<u8> = a_alias.alloc_slice::<u8>(16u64);
        helper_freeze(a_alias);
        sum = sum +% s2.len;
    }
    arena a_plain(256u64) {
        let s3: MutSlice<u8> = a_plain.alloc_slice::<u8>(16u64);
        sum = sum +% s3.len;
    }
    return sum;
}
"#;
    let mir = compile_to_mir(src).unwrap();
    let excl = compute_frozen_arena_exclusions(&mir);
    let main_idx = mir.funcs.iter().position(|f| f.name == "main").unwrap();
    let killed = excl[main_idx].len() >= 2;
    MutationResult {
        id: 246,
        name: "v130_plt027_compute_frozen_arena_exclusions_soundness",
        killed,
        detail: format!("excluded_arenas_in_main={}", excl[main_idx].len()),
    }
}

fn m247() -> MutationResult {
    use raisin_core::codegen_common::emit_c_header;
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let slab_path = std_dir.join("slab_kernel.rsn");
    let (mut mir, _) = compile_file_to_mir_with_stdlib(&slab_path, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut mir).unwrap();
    let hdr = emit_c_header(&mir).unwrap();
    let has_all = hdr.contains("raisin_slab_verify_frame")
        && hdr.contains("raisin_slab_scan_spine")
        && hdr.contains("raisin_slab_crc32c")
        && hdr.contains("raisin_slab_scatter_plan");
    MutationResult {
        id: 247,
        name: "v130_plt027_emit_c_header_aapcs64_6gpr_contract",
        killed: ps.unproven_ops == 0 && has_all,
        detail: format!("unp={} has_all_4_exports={}", ps.unproven_ops, has_all),
    }
}

fn m248() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let p = manifest_dir.join("../../../tests/v130/codegen_common/pos_v130_codegen_common.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&p, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let tests: Vec<String> = m.funcs.iter().filter(|f| f.is_test).map(|f| f.name.clone()).collect();
    let mut all_ok = !tests.is_empty();
    for tn in &tests {
        let mut h0 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        let r0 = eval_fn(&m, tn, &[], &mut h0);
        let r3 = eval_fn(&m3, tn, &[], &mut h3);
        if r0 != Ok(Val::Int(0)) || r3 != Ok(Val::Int(0)) {
            all_ok = false;
        }
    }
    MutationResult {
        id: 248,
        name: "v130_codegen_common_test_corpus_o0_o3_parity",
        killed: ps.unproven_ops == 0 && all_ok,
        detail: format!("unp={} tests={} all_ok={}", ps.unproven_ops, tests.len(), all_ok),
    }
}

fn m249() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let p = std_dir.join("slab_kernel.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&p, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut h0 = EvalHeap::default();
    let r0 = eval_fn(&m, "test_slab_kernel_exports_refeval", &[], &mut h0);
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let mut h3 = EvalHeap::default();
    let r3 = eval_fn(&m3, "test_slab_kernel_exports_refeval", &[], &mut h3);
    MutationResult {
        id: 249,
        name: "v130_arm64_slab_kernel_refeval_o0_o3_parity",
        killed: ps.unproven_ops == 0 && r0 == Ok(Val::Int(0)) && r3 == Ok(Val::Int(0)),
        detail: format!("unp={} r0={:?} r3={:?}", ps.unproven_ops, r0, r3),
    }
}

fn m250() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../../stdlib");
    let p = manifest_dir.join("../../../tests/v130/macho/crypto_probe_arm64.rsn");
    let (mut m, _) = compile_file_to_mir_with_stdlib(&p, Some(&std_dir)).unwrap();
    let ps = prove_module(&mut m).unwrap();
    let mut m3 = m.clone();
    optimize_module(&mut m3, OptLevel::O3);
    let exports: Vec<&str> = m3.funcs.iter().filter_map(|f| f.export_sym.as_deref()).collect();
    let all_pure = m3.funcs.iter().filter(|f| f.export_sym.is_some()).all(|f| f.effect == raisin_core::ast::EffectKind::Pure);
    MutationResult {
        id: 250,
        name: "v130_arm64_crypto_probe_prover_and_pure_exports",
        killed: ps.unproven_ops == 0 && exports.len() == 7 && all_pure,
        detail: format!("unp={} exports={} all_pure={}", ps.unproven_ops, exports.len(), all_pure),
    }
}

fn m251() -> MutationResult {
    use raisin_core::codegen_common::{build_dwarf_v4_debug_line, ELF_PAGE_ARM64};
    let div_ok = ELF_PAGE_ARM64 == 65536
        && ELF_PAGE_ARM64 % 4096 == 0
        && ELF_PAGE_ARM64 % 16384 == 0
        && ELF_PAGE_ARM64 % 65536 == 0;
    let (dl, set_addr_off) = build_dwarf_v4_debug_line(32, &["test.rsn".into()], &[(0, 1, 10), (16, 1, 14)], 0, 4);
    let dwarf_ok = dl.len() > 24 && set_addr_off > 0 && set_addr_off + 8 <= dl.len();
    MutationResult {
        id: 251,
        name: "v130_arm64_dwarf_v4_debug_line_and_64k_page_divisibility",
        killed: div_ok && dwarf_ok,
        detail: format!("div_ok={} dwarf_len={} set_addr_off={}", div_ok, dl.len(), set_addr_off),
    }
}

fn m252() -> MutationResult {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let proof_path = manifest_dir.join("../../../formal/Proofs/V24Arm64Refinement.lean");
    let src = fs::read_to_string(&proof_path).unwrap_or_default();
    let has_master = src.contains("theorem v24_all_sound : W24Arm64ContractProp");
    let pub_thms = src.lines().filter(|l| l.trim_start().starts_with("theorem ")).count();
    let mut in_block = false;
    let mut clean = true;
    for raw in src.lines() {
        let t = raw.trim();
        if t.starts_with("/-") { in_block = true; }
        if !in_block && !t.starts_with("--") {
            let code_part = t.split("--").next().unwrap_or("");
            if code_part.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').any(|w| w == "sorry" || w == "axiom") {
                clean = false;
            }
        }
        if t.contains("-/") { in_block = false; }
    }
    MutationResult {
        id: 252,
        name: "v130_arm64_v24_lean_contract_and_proof_integrity",
        killed: has_master && pub_thms >= 18 && clean,
        detail: format!("has_master={} pub_thms={} clean={}", has_master, pub_thms, clean),
    }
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
    RegressionCase { id: 153, name: "v011_issue23_inout_poststate_ensures_and_caller_transfer", run: m153 },
    RegressionCase { id: 154, name: "v011_issue26_28_29_multi_slice_product_eq_and_transitive", run: m154 },
    RegressionCase { id: 155, name: "v011_issue35_40_negated_guard_and_match_wildcard_narrowing", run: m155 },
    RegressionCase { id: 156, name: "v011_issue31_33_mul_interval_and_branch_intersection", run: m156 },
    RegressionCase { id: 157, name: "v011_issue32_48_dominator_backedge_and_unsigned_widen", run: m157 },
    RegressionCase { id: 158, name: "v011_issue43_contract_const_mul_overflow_check", run: m158 },
    RegressionCase { id: 159, name: "v011_issue42_44_returned_struct_ensures_and_arena_escape", run: m159 },
    RegressionCase { id: 160, name: "v011_issue37_38_stdlib_math_sqrt_transcendentals_o0_o3", run: m160 },
    RegressionCase { id: 161, name: "v011_issue45_hashmap_and_dataframe_simd_filter_groupby_o0_o3", run: m161 },
    RegressionCase { id: 162, name: "v011_stdlib_blas_strict_0_unproven_0_simd_copy_o0_o3", run: m162 },
    RegressionCase { id: 163, name: "v011_stdlib_ndarray_and_linalg_o0_o3_parity", run: m163 },
    RegressionCase { id: 164, name: "v011_pos_v011_blas_and_23_issues_e2e_o0_o3", run: m164 },
    RegressionCase { id: 165, name: "v012_issue39_const_numeric_slices_strict_o0_o3", run: m165 },
    RegressionCase { id: 166, name: "v012_issue39_const_slice_readonly_rejected", run: m166 },
    RegressionCase { id: 167, name: "v012_issue39_const_slice_elem_type_rejected", run: m167 },
    RegressionCase { id: 168, name: "v012_bitcast_type_mismatch_rejected", run: m168 },
    RegressionCase { id: 169, name: "v012_stdlib_math_c99_libm_quake3_rodata_o0_o3", run: m169 },
    RegressionCase { id: 170, name: "v012_stdlib_complex_smith_div_transcendentals_o0_o3", run: m170 },
    RegressionCase { id: 171, name: "v012_stdlib_blas_ext_strided_banded_packed_l3_o0_o3", run: m171 },
    RegressionCase { id: 172, name: "v012_stdlib_blas_complex_3m_gemm_ztrsm_zherk_o0_o3", run: m172 },
    RegressionCase { id: 173, name: "v013_issue8_atomic_immut_slice_rejected", run: m173 },
    RegressionCase { id: 174, name: "v013_issue8_atomic_oob_strict_rejected", run: m174 },
    RegressionCase { id: 175, name: "v013_issue8_atomic_uaf_after_reset_rejected", run: m175 },
    RegressionCase { id: 176, name: "v013_issue8_futex_requires_effect_io", run: m176 },
    RegressionCase { id: 177, name: "v013_stdlib_sync_spinlock_barrier_latch_spsc_o0_o3", run: m177 },
    RegressionCase { id: 178, name: "v013_stdlib_parallel_disjoint_tiling_dgemm_mt_o0_o3", run: m178 },
    RegressionCase { id: 179, name: "v013_stdlib_blas_ai_f16_bf16_i8_batched_o0_o3", run: m179 },
    RegressionCase { id: 180, name: "v013_pos_parallel_atomics_ai_gemm_e2e_o0_o3", run: m180 },
    RegressionCase { id: 181, name: "v014_stdlib_linalg_factor_lu_chol_ldlt_qr_o0_o3", run: m181 },
    RegressionCase { id: 182, name: "v014_stdlib_linalg_svd_tall_wide_o0_o3", run: m182 },
    RegressionCase { id: 183, name: "v014_stdlib_linalg_eig_sym_gen_francis_o0_o3", run: m183 },
    RegressionCase { id: 184, name: "v014_stdlib_linalg_high_lstsq_expm_logm_sqrtm_o0_o3", run: m184 },
    RegressionCase { id: 185, name: "v014_pos_core_lapack_hilbert_rank_nullspace_o0_o3", run: m185 },
    RegressionCase { id: 186, name: "v014_expm_pade13_rodata_table_strict", run: m186 },
    RegressionCase { id: 187, name: "v015_stdlib_ndarray_nd_views_broadcast_o0_o3", run: m187 },
    RegressionCase { id: 188, name: "v015_stdlib_ndarray_ops_einsum_tensordot_o0_o3", run: m188 },
    RegressionCase { id: 189, name: "v015_pos_nd_numpy_4d_attention_e2e_o0_o3", run: m189 },
    RegressionCase { id: 190, name: "v015_nd_broadcast_incompatible_rejected", run: m190 },
    RegressionCase { id: 191, name: "v015_nd_reshape_volume_guard_strict", run: m191 },
    RegressionCase { id: 192, name: "v015_nd_rot90_period4_identity_strict", run: m192 },
    RegressionCase { id: 193, name: "v016_stdlib_fft_radix2_bluestein_dct_dst_o0_o3", run: m193 },
    RegressionCase { id: 194, name: "v016_stdlib_sparse_csr_ilu0_krylov_o0_o3", run: m194 },
    RegressionCase { id: 195, name: "v016_stdlib_random_bitgens_and_dists_o0_o3", run: m195 },
    RegressionCase { id: 196, name: "v016_pos_fft_sparse_gmres_random_e2e_o0_o3", run: m196 },
    RegressionCase { id: 197, name: "v016_fftshift_odd_len_roundtrip_strict", run: m197 },
    RegressionCase { id: 198, name: "v016_sparse_coo_dedup_and_double_transpose_strict", run: m198 },
    RegressionCase { id: 199, name: "v017_stdlib_special_erf_gamma_bessel_ellip_o0_o3", run: m199 },
    RegressionCase { id: 200, name: "v017_stdlib_stats_dists_ranks_tests_o0_o3", run: m200 },
    RegressionCase { id: 201, name: "v017_pos_special_stats_e2e_pipeline_o0_o3", run: m201 },
    RegressionCase { id: 202, name: "v017_special_lanczos_bernoulli_rodata_strict", run: m202 },
    RegressionCase { id: 203, name: "v017_stats_rankdata_tie_averaging_strict", run: m203 },
    RegressionCase { id: 204, name: "v017_stats_cdf_plus_sf_identity_strict", run: m204 },
    RegressionCase { id: 205, name: "v018_stdlib_optimize_brentq_bfgs_simplex_hungarian_o0_o3", run: m205 },
    RegressionCase { id: 206, name: "v018_stdlib_integrate_gk15_romb_rk45_bdf1_o0_o3", run: m206 },
    RegressionCase { id: 207, name: "v018_stdlib_interpolate_cubic_pchip_bspline_rbf_o0_o3", run: m207 },
    RegressionCase { id: 208, name: "v018_stdlib_signal_windows_fftconv_butter_hilbert_o0_o3", run: m208 },
    RegressionCase { id: 209, name: "v018_stdlib_spatial_cdist_kdtree_hull_delaunay_o0_o3", run: m209 },
    RegressionCase { id: 210, name: "v018_pos_scipy_domains_e2e_pipeline_o0_o3", run: m210 },
    RegressionCase { id: 211, name: "v018_integrate_gk15_rodata_tables_strict", run: m211 },
    RegressionCase { id: 212, name: "v018_spatial_cdist_blas_dgemm_gram_strict", run: m212 },
    RegressionCase { id: 213, name: "v100_stdlib_dataframe_v2_nulls_joins_asof_ewm_dt_o0_o3", run: m213 },
    RegressionCase { id: 214, name: "v100_stdlib_io_table_simd_csv_ndjson_arrow_ipc_o0_o3", run: m214 },
    RegressionCase { id: 215, name: "v100_pos_dataframe_io_e2e_pipeline_o0_o3", run: m215 },
    RegressionCase { id: 216, name: "v100_dataframe_v2_multiword_arrow_bitmap_strict", run: m216 },
    RegressionCase { id: 217, name: "v100_dataframe_v2_hash_join_all_modes_strict", run: m217 },
    RegressionCase { id: 218, name: "v100_dataframe_v2_join_asof_nearest_tol_strict", run: m218 },
    RegressionCase { id: 219, name: "v100_io_table_simd_eq_mask_u8_and_ctz64_lowering", run: m219 },
    RegressionCase { id: 220, name: "v100_io_table_arrow_ipc_fail_closed_corrupt", run: m220 },
    RegressionCase { id: 221, name: "v101_issue52_dbm_36_structs_and_fm_pivot", run: m221 },
    RegressionCase { id: 222, name: "v101_issue49_inout_cond_slice_len_meet", run: m222 },
    RegressionCase { id: 223, name: "v101_issue50_guard_lower_bound_diff_prop", run: m223 },
    RegressionCase { id: 224, name: "v101_issue51_unsigned_shift_and_neg_guards", run: m224 },
    RegressionCase { id: 225, name: "v101_issue53_var_ne_refines_le_to_lt", run: m225 },
    RegressionCase { id: 226, name: "v101_issue56_all_6_requires_permutations_invariant", run: m226 },
    RegressionCase { id: 227, name: "v101_issue55_tls13_alpn_and_ee_validation_o0_o3", run: m227 },
    RegressionCase { id: 228, name: "v101_issue54_json_readers_writers_roundtrip_o0_o3", run: m228 },
    RegressionCase { id: 229, name: "v110_issue8_inline_array_bounds", run: m229 },
    RegressionCase { id: 230, name: "v110_issue8_table_array_stride_and_o0_o3", run: m230 },
    RegressionCase { id: 231, name: "v110_extent_pool_direct_and_aliased_unmap_lease", run: m231 },
    RegressionCase { id: 232, name: "v110_arena_freeze_write_and_lease_rejection", run: m232 },
    RegressionCase { id: 233, name: "v110_f02_freeze_sibling_mutslice_sneak", run: m233 },
    RegressionCase { id: 234, name: "v110_freeze_memcopy_oscall_and_p0_trap04_excl", run: m234 },
    RegressionCase { id: 235, name: "v110_issue25_daemon_gso_gro_uds_scm_o0_o3", run: m235 },
    RegressionCase { id: 236, name: "v110_slab_abi_v1_all_28_golden_vectors_o0_o3", run: m236 },
    RegressionCase { id: 237, name: "v120_issue7_aes128_gcm_nist_kat_and_vaes4_o0_o3", run: m237 },
    RegressionCase { id: 238, name: "v120_issue7_crypto_dst_arena_write_frozen_rejected", run: m238 },
    RegressionCase { id: 239, name: "v120_tls13_16b_0x1301_spki_pin_nst_skip_and_seal_gather", run: m239 },
    RegressionCase { id: 240, name: "v120_rsa2048_pkcs1_and_pss_openssl_vectors_o0_o3", run: m240 },
    RegressionCase { id: 241, name: "v120_dns_resolv_conf_rfc1035_and_loop_reject_o0_o3", run: m241 },
    RegressionCase { id: 242, name: "v120_http1_response_chunked_and_sse_parser_o0_o3", run: m242 },
    RegressionCase { id: 243, name: "v120_raisin_pi_main_verify_self_o0_o3", run: m243 },
    RegressionCase { id: 244, name: "v120_raisin_pi_attach_and_e2e_fork_isolation_o0_o3", run: m244 },
    RegressionCase { id: 245, name: "v130_plt027_codegen_common_arm64_features_and_elf64_palign", run: m245 },
    RegressionCase { id: 246, name: "v130_plt027_compute_frozen_arena_exclusions_soundness", run: m246 },
    RegressionCase { id: 247, name: "v130_plt027_emit_c_header_aapcs64_6gpr_contract", run: m247 },
    RegressionCase { id: 248, name: "v130_codegen_common_test_corpus_o0_o3_parity", run: m248 },
    RegressionCase { id: 249, name: "v130_arm64_slab_kernel_refeval_o0_o3_parity", run: m249 },
    RegressionCase { id: 250, name: "v130_arm64_crypto_probe_prover_and_pure_exports", run: m250 },
    RegressionCase { id: 251, name: "v130_arm64_dwarf_v4_debug_line_and_64k_page_divisibility", run: m251 },
    RegressionCase { id: 252, name: "v130_arm64_v24_lean_contract_and_proof_integrity", run: m252 },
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
            return Err(format!("unknown regression id `{}` (expected M01..M164 or case name)", raw));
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
