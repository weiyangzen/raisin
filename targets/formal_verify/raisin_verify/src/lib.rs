// SPDX-License-Identifier: Apache-2.0
//! Per-program Alive2-style Lean 4 Witness Emitter + Mandatory 16/16 Compiler Mutation-Kill Suite.

use std::collections::HashMap;
use std::fmt::Write as _;
use raisin_core::*;
use raisin_prove_opt::{optimize_module, prove_module, OptLevel};
use raisin_tt::{verify_dbm_goal, Arena, BvOp, Term};

/// Lower a pure scalar integer `MirFn` expression into a `BitVec 32` Lean 4 term.
pub fn lower_fn_to_lean_bv32(f: &MirFn) -> Option<String> {
    if f.blocks.len() != 1 { return None; }
    let mut env: HashMap<VReg, String> = HashMap::new();
    for p in &f.params {
        if matches!(p.ty, MirType::Prim(PrimType::I32 | PrimType::U32 | PrimType::U8)) {
            env.insert(p.vreg, format!("v_{}", p.name));
        } else {
            return None;
        }
    }
    for inst in &f.blocks[0].insts {
        match inst {
            MirInst::ConstInt { dst, val, .. } => {
                env.insert(*dst, format!("({}#32)", (*val as u32)));
            }
            MirInst::Copy { dst, src, .. } => {
                let s = env.get(src)?.clone();
                env.insert(*dst, s);
            }
            MirInst::Unary { dst, op, src, .. } => {
                let s = env.get(src)?;
                let e = match op {
                    UnaryOp::Neg => format!("(- {})", s),
                    UnaryOp::BitNot => format!("(~~~ {})", s),
                    UnaryOp::Not => return None,
                };
                env.insert(*dst, e);
            }
            MirInst::Binary { dst, op, lhs, rhs, .. } => {
                let l = env.get(lhs)?;
                let r = env.get(rhs)?;
                let e = match op {
                    BinOp::Add | BinOp::AddWrap => format!("({} + {})", l, r),
                    BinOp::Sub | BinOp::SubWrap => format!("({} - {})", l, r),
                    BinOp::Mul | BinOp::MulWrap => format!("({} * {})", l, r),
                    BinOp::BitAnd => format!("({} &&& {})", l, r),
                    BinOp::BitOr => format!("({} ||| {})", l, r),
                    BinOp::BitXor => format!("({} ^^^ {})", l, r),
                    BinOp::Shl => format!("({} <<< ({}.toNat % 32))", l, r),
                    BinOp::Shr => format!("({} >>> ({}.toNat % 32))", l, r),
                    _ => return None,
                };
                env.insert(*dst, e);
            }
            _ => return None,
        }
    }
    match f.blocks[0].term {
        MirTerm::Return(Some(r)) => env.get(&r).cloned(),
        _ => None,
    }
}

/// Emit a standalone Lean 4.29 per-program translation validation witness for `(pre_fn, post_fn)`.
pub fn emit_per_program_lean_witness(pre_fn: &MirFn, post_fn: &MirFn) -> Option<String> {
    let pre_expr = lower_fn_to_lean_bv32(pre_fn)?;
    let post_expr = lower_fn_to_lean_bv32(post_fn)?;
    let params: String = pre_fn.params.iter()
        .map(|p| format!("(v_{} : BitVec 32) ", p.name))
        .collect();
    let mut out = String::new();
    let _ = writeln!(out, "-- Auto-generated Raisin Per-Program MirTV Witness for `{}`", pre_fn.name);
    let _ = writeln!(out, "theorem tv_{} {}: ({}) = ({}) := by", pre_fn.name, params, pre_expr, post_expr);
    let _ = writeln!(out, "  bv_omega");
    let _ = writeln!(out, "#print axioms tv_{}", pre_fn.name);
    Some(out)
}

#[derive(Debug, Clone)]
pub struct MutationResult {
    pub id: usize,
    pub name: &'static str,
    pub killed: bool,
    pub detail: String,
}

/// Mandatory 16-bug Compiler Mutation-Kill Suite: injects 16 real compiler/prover/optimizer/TT
/// soundness bugs and verifies every single one is CAUGHT (`16/16` killed, `0` survivors).
pub fn run_mutation_kill_suite() -> Vec<MutationResult> {
    let mut results = Vec::with_capacity(16);

    // M01: Unproven OOB array load in @verify(strict) MUST be rejected
    results.push(check_prover_rejects(1, "unproven_oob_load", r#"
module m1;
fn f(n: u64, s: Slice<u32>) -> u32 effect(pure) { return s[n]; }
"#, "E_BOUNDS_UNPROVEN"));

    // M02: Off-by-one `for i in 0..=n` with `requires(s.len >= n)` MUST be rejected
    results.push(check_prover_rejects(2, "off_by_one_inclusive_loop", r#"
module m2;
fn f(n: u64, s: Slice<u32>) -> u32 effect(pure) requires(s.len >= n) {
    let mut acc: u32 = 0u32;
    for i in 0..=n { acc = acc +% s[i]; }
    return acc;
}
"#, "E_BOUNDS_UNPROVEN"));

    // M03: 63a #1 — ExternMayAlias passed to two inout noalias params without disjoint_check
    results.push(check_prover_rejects(3, "extern_may_alias_forged_noalias", r#"
module m3;
extern "C" fn get() -> MutSlice<u32> effect(mem);
fn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) {
    a[0] = 1u32; b[0] = 2u32;
}
fn caller() -> void effect(mem) { let x = get(); let y = get(); g(x, y); }
"#, "E_ALIAS_EXTERN_UNCHECKED"));

    // M04: Duplicate same slice passed to two inout params
    results.push(check_prover_rejects(4, "duplicate_inout_slice_alias", r#"
module m4;
fn g(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void effect(pure) requires(a.len >= 1) requires(b.len >= 1) {
    a[0] = 1u32; b[0] = 2u32;
}
fn caller(x: inout MutSlice<u32>) -> void effect(pure) requires(x.len >= 1) { g(x, x); }
"#, "E_ALIAS_DUPLICATE_INOUT"));

    // M05: 63a #2 — Helper returning `@a` slice used after `a.reset()`
    results.push(check_prover_rejects(5, "arena_helper_use_after_reset", r#"
module m5;
fn h(a: inout Arena) -> MutSlice<u32>@a effect(pure) { return a.alloc_slice::<u32>(4); }
fn bad(a: inout Arena) -> u32 effect(pure) { let s = h(a); a.reset(); return s[0]; }
"#, "E_ARENA_USE_AFTER_RESET"));

    // M06: 63a #2 — Local arena slice escaping via return
    results.push(check_prover_rejects(6, "local_arena_slice_escape", r#"
module m6;
fn bad() -> MutSlice<u32> effect(pure) {
    arena tmp(4096) {
        let s = tmp.alloc_slice::<u32>(8);
        return s;
    }
}
"#, "E_ARENA_ESCAPE"));

    // M07: Law 1 — Recursive struct inside `Table<T>`
    {
        let err = compile_to_mir("module m7; struct Bad { next: Bad, v: i32 } fn f(t: inout Table<Bad>) -> void effect(pure) {}").unwrap_err();
        let killed = err.iter().any(|d| d.code == "E_LAW1_RECURSIVE_STRUCT");
        results.push(MutationResult { id: 7, name: "recursive_struct_in_table", killed, detail: format!("{:?}", err.first().map(|d| d.code)) });
    }

    // M08: Law 4 — `effect(pure)` calling `effect(io)` extern
    results.push(check_prover_rejects(8, "pure_calling_io_extern", r#"
module m8;
extern "C" fn put_byte(x: u8) -> void effect(io);
fn bad() -> void effect(pure) { put_byte(65u8); }
"#, "E_EFFECT_VIOLATION"));

    // M09: Division by unproven-nonzero divisor in `@verify(strict)`
    results.push(check_prover_rejects(9, "unproven_div_by_zero", r#"
module m9;
fn bad(a: u32, b: u32) -> u32 effect(pure) { return a / b; }
"#, "E_DIV_BY_ZERO_POSSIBLE"));

    // M10: Writing through immutable `Slice<u32>`
    {
        let err = compile_to_mir("module m10; fn bad(s: Slice<u32>) -> void effect(pure) requires(s.len >= 1) { s[0] = 1u32; }").unwrap_err();
        let killed = err.iter().any(|d| d.code == "E_IMMUT_SLICE");
        results.push(MutationResult { id: 10, name: "write_immutable_slice", killed, detail: format!("{:?}", err.first().map(|d| d.code)) });
    }

    // M11: Resetting leased arena inside `lease(a)`
    results.push(check_prover_rejects(11, "reset_leased_arena", r#"
module m11;
fn bad(a: inout Arena) -> void effect(pure) {
    lease(a) { a.reset(); }
}
"#, "E_LEASE_RESET"));

    // M12: 63a #3 — SIMD load without `i + 16 <= len` proof MUST fail strict prover
    results.push(check_prover_rejects(12, "simd_load_missing_vl_margin", r#"
module m12;
fn bad(n: u64, s: Slice<f32>) -> f32 effect(pure) requires(s.len >= n) {
    let mut acc: f32 = 0.0f32;
    for i in 0..n {
        let v: v16f32 = simd::load(s, i);
        acc = acc + simd::hsum(v);
    }
    return acc;
}
"#, "E_SIMD_BOUNDS_UNPROVEN"));

    // M13: 63a #4 — Non-multiple-of-16 step MUST NOT get `AlignProof::Aligned64`
    {
        let src = r#"
module m13;
struct P { x: f32 }
fn f(n: u64, p: inout Table<P>) -> void effect(pure) requires(p.len >= n) {
    for i in 0..n { p[i].x = p[i].x + 1.0f32; }
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        let sum = prove_module(&mut mir).unwrap();
        let killed = sum.aligned64_ops == 0;
        results.push(MutationResult { id: 13, name: "forbid_unaligned_vmovaps", killed, detail: format!("aligned64_ops={}", sum.aligned64_ops) });
    }

    // M14: Injected wrong strength-reduction mutation (`x * 8 -> x << 2` instead of `<< 3`) killed by RefEval + RaisinTT bv_norm!
    {
        let mut tt = Arena::new();
        let x = tt.mk(Term::Var(0));
        let c8 = tt.mk(Term::BvLit { width: 32, val: 8 });
        let c2 = tt.mk(Term::BvLit { width: 32, val: 2 });
        let mul8 = tt.mk(Term::BvBin { width: 32, op: BvOp::Mul, lhs: x, rhs: c8 });
        let bad_shl2 = tt.mk(Term::BvBin { width: 32, op: BvOp::Shl, lhs: x, rhs: c2 });
        let killed = !tt.bv_norm_equiv(32, mul8, bad_shl2);
        results.push(MutationResult { id: 14, name: "wrong_shift_strength_reduction", killed, detail: format!("bv_norm_rejected={}", killed) });
    }

    // M15: Injected false DBM entailment (`i - n <= 0` claiming `i - n <= -1`) killed by `RaisinTT` `verify_dbm_goal`!
    {
        let killed = !verify_dbm_goal(&[(0, 1, 0)], 0, 1, -1);
        results.push(MutationResult { id: 15, name: "false_dbm_entailment", killed, detail: format!("dbm_rejected={}", killed) });
    }

    // M16: Injected wrong optimizer rewrite caught by differential `RefEval` pre vs mutated post MIR!
    {
        let src = "module m16; fn f(x: u32) -> u32 effect(pure) { return (x *% 8u32) +% 3u32; }";
        let mut pre = compile_to_mir(src).unwrap();
        prove_module(&mut pre).unwrap();
        let mut bad_post = pre.clone();
        optimize_module(&mut bad_post, OptLevel::O3);
        // Inject miscompilation bug: flip ConstInt 3 -> 4!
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
        let killed = v1 != v2;
        results.push(MutationResult { id: 16, name: "injected_const_miscompile_diff", killed, detail: format!("pre={:?} bad_post={:?}", v1, v2) });
    }

    results
}

fn check_prover_rejects(id: usize, name: &'static str, src: &str, expected_code: &'static str) -> MutationResult {
    match compile_to_mir(src) {
        Err(es) => {
            let killed = es.iter().any(|d| d.code == expected_code);
            MutationResult { id, name, killed, detail: format!("mir_err={:?}", es.iter().map(|d| d.code).collect::<Vec<_>>()) }
        }
        Ok(mut mir) => match prove_module(&mut mir) {
            Err(es) => {
                let killed = es.iter().any(|d| d.code == expected_code);
                MutationResult { id, name, killed, detail: format!("prove_err={:?}", es.iter().map(|d| d.code).collect::<Vec<_>>()) }
            }
            Ok(_) => MutationResult { id, name, killed: false, detail: "SURVIVED (unexpected Ok)".into() },
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mutation_kill_16_of_16() {
        let res = run_mutation_kill_suite();
        assert_eq!(res.len(), 16);
        let killed = res.iter().filter(|r| r.killed).count();
        for r in &res {
            assert!(r.killed, "MUTATION SURVIVED: M{:02} {} ({})", r.id, r.name, r.detail);
        }
        assert_eq!(killed, 16);
    }

    #[test]
    fn emits_per_program_lean_mirtv_witness() {
        let src = r#"
module tv;
fn opt_kernel(x: u32, y: u32) -> u32 effect(pure) {
    let a = x *% 8u32;
    let b = a +% (y ^ y);
    return b +% 0u32;
}
"#;
        let mut pre = compile_to_mir(src).unwrap();
        prove_module(&mut pre).unwrap();
        let mut post = pre.clone();
        optimize_module(&mut post, OptLevel::O3);
        let lean = emit_per_program_lean_witness(&pre.funcs[0], &post.funcs[0]).expect("witness");
        assert!(lean.contains("theorem tv_opt_kernel"));
        assert!(lean.contains("bv_omega"));
    }
}
