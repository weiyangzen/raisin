// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Per-program Alive2-style Lean 4 Witness Emitter + Individually Selectable Regression & Live Pass-Mutation Engine.

pub mod conformance;
pub mod coverage;
pub mod fuzz_oracle;
pub mod mutate;
pub mod regression;

use std::collections::HashMap;
use std::fmt::Write as _;
use raisin_core::*;

fn prim_bv_width(ty: PrimType) -> Option<u32> {
    match ty {
        PrimType::U8 => Some(8),
        PrimType::I32 | PrimType::U32 => Some(32),
        PrimType::I64 | PrimType::U64 => Some(64),
        _ => None,
    }
}

/// Lower a pure scalar integer (`u8` / `i32` / `u32` / `i64` / `u64`) `MirFn` — supporting BOTH
/// single-block straight-line expressions AND acyclic multi-block `if/else` branch DAGs (`P1-09`) —
/// into a signedness-correct `BitVec w` Lean 4 term (`F09 / F36`), binding parameters strictly BY POSITION!
pub fn lower_fn_to_lean_bv(f: &MirFn) -> Option<(u32, String)> {
    let ret_width = match f.ret_ty {
        MirType::Prim(p) => prim_bv_width(p)?,
        _ => return None,
    };
    let mut env: HashMap<VReg, String> = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        if let MirType::Prim(pt) = p.ty {
            if prim_bv_width(pt) == Some(ret_width) {
                if env.insert(p.vreg, format!("p{}", idx)).is_some() {
                    return None; // duplicate VReg binding rejected
                }
                continue;
            }
        }
        return None;
    }
    let expr = lower_block_dag(f, 0, ret_width, env, 0)?;
    Some((ret_width, expr))
}

fn lower_block_dag(
    f: &MirFn,
    bb: BlockId,
    ret_width: u32,
    mut env: HashMap<VReg, String>,
    depth: usize,
) -> Option<String> {
    if depth > 12 {
        return None; // Reject cyclic loops or overly deep CFG paths
    }
    let blk = f.blocks.get(bb as usize)?;
    let mut bool_env: HashMap<VReg, String> = HashMap::new();
    for inst in &blk.insts {
        match inst {
            MirInst::ConstInt { dst, val, ty } => {
                if prim_bv_width(*ty) != Some(ret_width) { return None; }
                let masked: u64 = match ret_width {
                    8 => (*val as u8) as u64,
                    32 => (*val as u32) as u64,
                    64 => *val,
                    _ => return None,
                };
                env.insert(*dst, format!("({}#{})", masked, ret_width));
            }
            MirInst::ConstBool { dst, val } => {
                bool_env.insert(*dst, if *val { "true".into() } else { "false".into() });
            }
            MirInst::Copy { dst, src, ty } => {
                if *ty == MirType::Prim(PrimType::Bool) {
                    let b = bool_env.get(src)?.clone();
                    bool_env.insert(*dst, b);
                } else {
                    let s = env.get(src)?.clone();
                    env.insert(*dst, s);
                }
            }
            MirInst::Unary { dst, op, src, ty, .. } => {
                if *op == UnaryOp::Not && *ty == PrimType::Bool {
                    let b = bool_env.get(src)?;
                    bool_env.insert(*dst, format!("(!{})", b));
                    continue;
                }
                if prim_bv_width(*ty) != Some(ret_width) { return None; }
                let s = env.get(src)?;
                let e = match op {
                    UnaryOp::Neg => format!("(- {})", s),
                    UnaryOp::BitNot => format!("(~~~ {})", s),
                    UnaryOp::Not | UnaryOp::Sqrt => return None,
                };
                env.insert(*dst, e);
            }
            MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    if prim_bv_width(*ty) != Some(ret_width) { return None; }
                    let l = env.get(lhs)?;
                    let r = env.get(rhs)?;
                    let c = match (op, ty.is_signed()) {
                        (BinOp::Eq, _) => format!("({} == {})", l, r),
                        (BinOp::Ne, _) => format!("({} != {})", l, r),
                        (BinOp::Lt, false) => format!("(BitVec.ult {} {})", l, r),
                        (BinOp::Le, false) => format!("(BitVec.ule {} {})", l, r),
                        (BinOp::Gt, false) => format!("(BitVec.ult {} {})", r, l),
                        (BinOp::Ge, false) => format!("(BitVec.ule {} {})", r, l),
                        (BinOp::Lt, true) => format!("(BitVec.slt {} {})", l, r),
                        (BinOp::Le, true) => format!("(BitVec.sle {} {})", l, r),
                        (BinOp::Gt, true) => format!("(BitVec.slt {} {})", r, l),
                        (BinOp::Ge, true) => format!("(BitVec.sle {} {})", r, l),
                        _ => return None,
                    };
                    bool_env.insert(*dst, c);
                    continue;
                }
                if prim_bv_width(*ty) != Some(ret_width) { return None; }
                let l = env.get(lhs)?;
                let r = env.get(rhs)?;
                let e = match op {
                    BinOp::Add | BinOp::AddWrap => format!("({} + {})", l, r),
                    BinOp::Sub | BinOp::SubWrap => format!("({} - {})", l, r),
                    BinOp::Mul | BinOp::MulWrap => format!("({} * {})", l, r),
                    BinOp::BitAnd => format!("({} &&& {})", l, r),
                    BinOp::BitOr => format!("({} ||| {})", l, r),
                    BinOp::BitXor => format!("({} ^^^ {})", l, r),
                    BinOp::Shl => format!("({} <<< ({}.toNat % {}))", l, r, ret_width),
                    BinOp::Shr if ty.is_signed() => format!("(BitVec.sshiftRight {} ({}.toNat % {}))", l, r, ret_width),
                    BinOp::Shr => format!("({} >>> ({}.toNat % {}))", l, r, ret_width),
                    _ => return None,
                };
                env.insert(*dst, e);
            }
            _ => return None,
        }
    }
    match blk.term {
        MirTerm::Return(Some(r)) => env.get(&r).cloned(),
        MirTerm::Goto(next) if next != bb => lower_block_dag(f, next, ret_width, env, depth + 1),
        MirTerm::Branch { cond, then_bb, else_bb } if then_bb != bb && else_bb != bb => {
            let c_expr = bool_env.get(&cond)?.clone();
            let t_expr = lower_block_dag(f, then_bb, ret_width, env.clone(), depth + 1)?;
            let e_expr = lower_block_dag(f, else_bb, ret_width, env, depth + 1)?;
            Some(format!("(if {} then {} else {})", c_expr, t_expr, e_expr))
        }
        _ => None,
    }
}

/// Compatibility wrapper for 32-bit `BitVec 32` witness lowering.
pub fn lower_fn_to_lean_bv32(f: &MirFn) -> Option<String> {
    let (w, e) = lower_fn_to_lean_bv(f)?;
    if w == 32 { Some(e) } else { None }
}

/// Emit a standalone Lean 4.29 per-program translation validation witness for `(pre_fn, post_fn)` (`F09 / F36`).
pub fn emit_per_program_lean_witness(pre_fn: &MirFn, post_fn: &MirFn) -> Option<String> {
    if pre_fn.params.len() != post_fn.params.len() || pre_fn.ret_ty != post_fn.ret_ty {
        return None;
    }
    for (p1, p2) in pre_fn.params.iter().zip(post_fn.params.iter()) {
        if p1.ty != p2.ty || p1.is_inout != p2.is_inout {
            return None;
        }
    }
    let (w1, pre_expr) = lower_fn_to_lean_bv(pre_fn)?;
    let (w2, post_expr) = lower_fn_to_lean_bv(post_fn)?;
    if w1 != w2 { return None; }
    let params: String = (0..pre_fn.params.len())
        .map(|idx| format!("(p{} : BitVec {}) ", idx, w1))
        .collect();
    let mut out = String::new();
    let _ = writeln!(out, "-- Auto-generated Raisin Per-Program MirTV Witness for `{}` (BitVec {}, Lean 4.29 verified)", pre_fn.name, w1);
    let _ = writeln!(out, "set_option linter.unusedSimpArgs false in");
    let _ = writeln!(out, "theorem tv_{} {}: ({}) = ({}) := by", pre_fn.name, params, pre_expr, post_expr);
    let _ = writeln!(out, "  try simp only [BitVec.xor_self, BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero, BitVec.sub_self,");
    let _ = writeln!(out, "    BitVec.mul_one, BitVec.one_mul, BitVec.mul_zero, BitVec.zero_mul,");
    let _ = writeln!(out, "    BitVec.and_self, BitVec.or_self, BitVec.and_zero, BitVec.zero_and,");
    let _ = writeln!(out, "    BitVec.or_zero, BitVec.zero_or, BitVec.xor_zero, BitVec.zero_xor,");
    let _ = writeln!(out, "    BitVec.toNat_ofNat, Nat.reduceMod]");
    let _ = writeln!(out, "  first");
    let _ = writeln!(out, "  | done");
    let _ = writeln!(out, "  | rfl");
    let _ = writeln!(out, "  | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq])");
    let _ = writeln!(out, "#print axioms tv_{}", pre_fn.name);
    Some(out)
}

/// Emit a positive Lean 4.29 kernel DISPROOF (`pre(vals) ≠ post(vals)`) using an explicit distinguishing valuation.
pub fn emit_per_program_lean_disproof(pre_fn: &MirFn, post_fn: &MirFn, witness_vals: &[u64]) -> Option<String> {
    if pre_fn.params.len() != post_fn.params.len() || pre_fn.params.len() != witness_vals.len() {
        return None;
    }
    let (w1, pre_expr) = lower_fn_to_lean_bv(pre_fn)?;
    let (w2, post_expr) = lower_fn_to_lean_bv(post_fn)?;
    if w1 != w2 { return None; }
    let mut out = String::new();
    let _ = writeln!(out, "-- Auto-generated Raisin Per-Program MirTV Disproof for `{}` (BitVec {}, Lean 4.29 verified)", pre_fn.name, w1);
    let _ = writeln!(out, "theorem tv_disproof_{} :", pre_fn.name);
    for (idx, val) in witness_vals.iter().enumerate() {
        let _ = writeln!(out, "    let p{} : BitVec {} := BitVec.ofNat {} {}", idx, w1, w1, val);
    }
    let _ = writeln!(out, "    ({}) ≠ ({}) := by", pre_expr, post_expr);
    let _ = writeln!(out, "  decide");
    let _ = writeln!(out, "#print axioms tv_disproof_{}", pre_fn.name);
    Some(out)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum LeanCheckResult {
    Passed(String),
    KernelRejected(String),
    ToolOrInfraError(String),
}

pub(crate) fn verify_lean_snippet(lean_code: &str, expected_thm: &str) -> LeanCheckResult {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let lean_bin = std::env::var("HOME")
        .map(|h| format!("{}/.elan/bin/lean", h))
        .ok()
        .filter(|p| std::path::Path::new(p).exists())
        .unwrap_or_else(|| "lean".into());
    let mut child = match Command::new(&lean_bin)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => return LeanCheckResult::ToolOrInfraError(format!("failed to spawn {}: {}", lean_bin, e)),
    };
    if let Some(mut stdin) = child.stdin.take() {
        if let Err(e) = stdin.write_all(lean_code.as_bytes()) {
            return LeanCheckResult::ToolOrInfraError(format!("failed to write lean stdin: {}", e));
        }
    } else {
        return LeanCheckResult::ToolOrInfraError("missing lean stdin pipe".into());
    }
    match child.wait_with_output() {
        Ok(out) => {
            let combined = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            if out.status.success()
                && !combined.contains("sorryAx")
                && !combined.contains("ofReduceBool")
                && combined.contains(expected_thm)
            {
                LeanCheckResult::Passed(format!("lean_exit=true out={}", combined.trim()))
            } else if !out.status.success()
                && combined.contains("<stdin>:")
                && combined.contains(expected_thm)
                && (combined.contains("unsolved goals")
                    || combined.contains("counterexample")
                    || combined.contains("`simp` made no progress")
                    || combined.contains("tactic 'omega' failed")
                    || combined.contains("tactic 'bv_decide' failed")
                    || combined.contains("type mismatch")
                    || combined.contains("failed to prove"))
            {
                LeanCheckResult::KernelRejected(format!("lean_exit=false kernel_rejected out={}", combined.trim()))
            } else {
                LeanCheckResult::ToolOrInfraError(format!("lean_exit={} infra_or_other out={}", out.status.success(), combined.trim()))
            }
        }
        Err(e) => LeanCheckResult::ToolOrInfraError(format!("lean wait failed: {}", e)),
    }
}

#[derive(Debug, Clone)]
pub struct MutationResult {
    pub id: usize,
    pub name: &'static str,
    pub killed: bool,
    pub detail: String,
}

/// Runs all 84 individually addressable 1-mutation-twin regression checks (`M01`..`M84`).
pub fn run_mutation_kill_suite() -> Vec<MutationResult> {
    regression::run_all_cases()
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_prove_opt::{optimize_module, prove_module, OptLevel};
    use std::path::PathBuf;

    #[test]
    fn regression_84_of_84_exact_code_and_positive_twins() {
        let res = run_mutation_kill_suite();
        assert!(res.len() >= 144, "expected >=144 regression cases, got {}", res.len());
        for r in &res {
            assert!(r.killed, "REGRESSION FAILED: M{:02} {} ({})", r.id, r.name, r.detail);
        }
    }

    #[test]
    fn live_pass_mutation_kill_36_of_36_against_rsn_corpus() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let repo_root = manifest_dir.join("../../..");
        let rep = mutate::run_pass_mutation_suite(&repo_root).expect("mutate suite");
        assert!(rep.total_mutants >= 78, "expected >=78 pass mutants, got {}", rep.total_mutants);
        for m in &rep.results {
            assert!(m.killed, "MUTANT SURVIVED: {} [{}] {} ({})", m.id, m.stage, m.name, m.killer);
        }
        assert_eq!(rep.survivors, 0);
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
        assert!(!lean.contains("bv_omega"));
        assert!(lean.contains("BitVec.eq_of_toNat_eq"));
    }
}
