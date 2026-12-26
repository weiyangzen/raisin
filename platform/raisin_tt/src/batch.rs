// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Deterministic Parallel Batch Proof Checker, Native `.rsn` Theorem Elaborator, and Standalone Lean 4.29 Certificate Exporter.

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;
use raisin_core::{MirBvExpr, MirModule, MirTheoremKind};
use crate::kernel::*;

#[derive(Debug, Clone)]
pub struct ProofObligation {
    pub name: String,
    pub kind: ObligationKind,
}

#[derive(Debug, Clone)]
pub enum ObligationKind {
    /// Pure dependent-type identity/composition/arithmetic equality checked via kernel `is_def_eq`
    CoreEq { lhs_expr: String, rhs_expr: String, ty_name: String },
    /// `BitVec 32/64` algebraic identity checked via `bv_norm`
    BvIdentity { width: u8, vars: Vec<String>, lhs: BvAst, rhs: BvAst },
    /// Difference-bound contract entailment checked via `dbm_decide`
    DbmEntail { hyps: Vec<(u32, u32, i128)>, goal_a: u32, goal_b: u32, goal_c: i128 },
}

#[derive(Debug, Clone)]
pub enum BvAst {
    Lit(u64),
    Var(u32),
    Bin(BvOp, Box<BvAst>, Box<BvAst>),
}

impl BvAst {
    pub fn from_mir(e: &MirBvExpr) -> Self {
        match e {
            MirBvExpr::Var(i) => BvAst::Var(*i as u32),
            MirBvExpr::Const(v) => BvAst::Lit(*v),
            MirBvExpr::Add(l, r) => BvAst::Bin(BvOp::Add, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Sub(l, r) => BvAst::Bin(BvOp::Sub, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Mul(l, r) => BvAst::Bin(BvOp::Mul, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::And(l, r) => BvAst::Bin(BvOp::And, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Or(l, r) => BvAst::Bin(BvOp::Or, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Xor(l, r) => BvAst::Bin(BvOp::Xor, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Shl(l, r) => BvAst::Bin(BvOp::Shl, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
            MirBvExpr::Shr(l, r) => BvAst::Bin(BvOp::Shr, Box::new(Self::from_mir(l)), Box::new(Self::from_mir(r))),
        }
    }

    pub fn lower(&self, arena: &mut Arena, width: u8) -> TermId {
        match self {
            BvAst::Lit(v) => arena.mk(Term::BvLit { width, val: *v }),
            BvAst::Var(i) => arena.mk(Term::Var(*i)),
            BvAst::Bin(op, l, r) => {
                let lt = l.lower(arena, width);
                let rt = r.lower(arena, width);
                arena.mk(Term::BvBin { width, op: *op, lhs: lt, rhs: rt })
            }
        }
    }

    pub fn to_lean(&self, width: u8, vars: &[String]) -> String {
        match self {
            BvAst::Lit(v) => format!("({}#{})", mask_bv(width, *v), width),
            BvAst::Var(i) => vars.get(*i as usize).cloned().unwrap_or_else(|| format!("v{}", i)),
            BvAst::Bin(op, l, r) => {
                let sym = match op {
                    BvOp::Add => "+", BvOp::Sub => "-", BvOp::Mul => "*",
                    BvOp::And => "&&&", BvOp::Or => "|||", BvOp::Xor => "^^^",
                    BvOp::Shl => "<<<", BvOp::Shr => ">>>",
                };
                if matches!(op, BvOp::Shl | BvOp::Shr) {
                    if let BvAst::Lit(k) = r.as_ref() {
                        return format!("({} {} {})", l.to_lean(width, vars), sym, k % width as u64);
                    }
                    return format!("({} {} ({}.toNat % {}))", l.to_lean(width, vars), sym, r.to_lean(width, vars), width);
                }
                format!("({} {} {})", l.to_lean(width, vars), sym, r.to_lean(width, vars))
            }
        }
    }
}

/// Elaborate native `.rsn` `theorem` declarations from a `MirModule` into `RaisinTT` `ProofObligation`s.
pub fn obligations_from_mir(module: &MirModule) -> Vec<ProofObligation> {
    module.theorems.iter().map(|th| {
        let kind = match &th.kind {
            MirTheoremKind::NatEq { lhs_expr, rhs_expr } => ObligationKind::CoreEq {
                lhs_expr: lhs_expr.clone(),
                rhs_expr: rhs_expr.clone(),
                ty_name: "Nat".into(),
            },
            MirTheoremKind::BvIdentity { width, vars, lhs, rhs } => ObligationKind::BvIdentity {
                width: *width,
                vars: vars.clone(),
                lhs: BvAst::from_mir(lhs),
                rhs: BvAst::from_mir(rhs),
            },
            MirTheoremKind::DbmEntail { hyps, goal_a, goal_b, goal_c } => ObligationKind::DbmEntail {
                hyps: hyps.clone(),
                goal_a: *goal_a,
                goal_b: *goal_b,
                goal_c: *goal_c,
            },
        };
        ProofObligation { name: th.name.clone(), kind }
    }).collect()
}

/// Deduplicate identical theorem obligations across multi-file imported `MirModule`s while preserving order.
pub fn dedup_obligations(obligations: Vec<ProofObligation>) -> Vec<ProofObligation> {
    let mut seen: HashSet<String> = HashSet::with_capacity(obligations.len());
    let mut out = Vec::with_capacity(obligations.len());
    for ob in obligations {
        if seen.insert(ob.name.clone()) {
            out.push(ob);
        }
    }
    out
}

#[derive(Debug, Clone)]
pub struct BatchResult {
    pub checked: usize,
    pub passed: usize,
    pub failed: Vec<(String, String)>,
    pub elapsed_us: u64,
    pub threads_used: usize,
}

/// P1-05: Thread-count-invariant parallel batch checker (`std::thread::scope`).
/// Runs a global declaration-uniqueness pre-pass BEFORE worker sharding so `--threads ∈ {0,1,2,4,N,N+1}`
/// ALWAYS yield bit-identical passed/failed sets and deterministic failure order!
pub fn check_batch_parallel(obligations: &[ProofObligation], threads: usize) -> BatchResult {
    let t0 = std::time::Instant::now();
    let total = obligations.len();
    if total == 0 {
        return BatchResult {
            checked: 0,
            passed: 0,
            failed: Vec::new(),
            elapsed_us: t0.elapsed().as_micros() as u64,
            threads_used: 1,
        };
    }

    // Global uniqueness pre-pass (guarantees duplicate declarations reject identically regardless of thread count!)
    let mut seen_names: HashSet<&str> = HashSet::with_capacity(total);
    let mut outcomes: Vec<Option<Result<(), String>>> = vec![None; total];
    let mut unique_indices: Vec<usize> = Vec::with_capacity(total);
    for (idx, ob) in obligations.iter().enumerate() {
        if !seen_names.insert(ob.name.as_str()) {
            outcomes[idx] = Some(Err(format!("duplicate declaration '{}'", ob.name)));
        } else {
            unique_indices.push(idx);
        }
    }

    let nthreads = threads.max(1).min(unique_indices.len().max(1));
    let chunk_size = (unique_indices.len() + nthreads - 1) / nthreads;

    let mut per_thread: Vec<Vec<(usize, Result<(), String>)>> = Vec::with_capacity(nthreads);
    if !unique_indices.is_empty() {
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(nthreads);
            for chunk in unique_indices.chunks(chunk_size.max(1)) {
                handles.push(s.spawn(move || {
                    let mut arena = Arena::new();
                    let mut local = Vec::with_capacity(chunk.len());
                    for &idx in chunk {
                        local.push((idx, check_one(&mut arena, &obligations[idx])));
                    }
                    local
                }));
            }
            for h in handles {
                per_thread.push(h.join().unwrap());
            }
        });
    }

    for batch_res in per_thread {
        for (idx, r) in batch_res {
            outcomes[idx] = Some(r);
        }
    }

    let mut passed = 0usize;
    let mut failed = Vec::new();
    for (idx, res) in outcomes.into_iter().enumerate() {
        match res.unwrap_or_else(|| Err("internal missing verdict".into())) {
            Ok(()) => passed += 1,
            Err(e) => failed.push((obligations[idx].name.clone(), e)),
        }
    }
    BatchResult {
        checked: total,
        passed,
        failed,
        elapsed_us: t0.elapsed().as_micros() as u64,
        threads_used: nthreads,
    }
}

fn check_one(arena: &mut Arena, ob: &ProofObligation) -> Result<(), String> {
    match &ob.kind {
        ObligationKind::CoreEq { lhs_expr, rhs_expr, ty_name } => {
            let ty = arena.mk(Term::Const(ty_name.clone()));
            let lhs = parse_simple_nat(arena, lhs_expr)?;
            let rhs = parse_simple_nat(arena, rhs_expr)?;
            let goal = arena.mk(Term::Eq { ty, lhs, rhs });
            let pf = arena.mk(Term::Refl { ty, val: lhs });
            arena.check_decl(ob.name.clone(), goal, pf, true)
        }
        ObligationKind::BvIdentity { width, vars, lhs, rhs } => {
            let bv_ty = arena.mk(Term::Const(if *width == 32 { "BitVec32" } else { "BitVec64" }.into()));
            let l = lhs.lower(arena, *width);
            let r = rhs.lower(arena, *width);
            let mut goal = arena.mk(Term::Eq { ty: bv_ty, lhs: l, rhs: r });
            let mut pf = arena.mk(Term::BvNormProof { width: *width, lhs: l, rhs: r });
            for _ in 0..vars.len() {
                goal = arena.mk(Term::Pi { dom: bv_ty, body: goal });
                pf = arena.mk(Term::Lam { dom: bv_ty, body: pf });
            }
            arena.check_decl(ob.name.clone(), goal, pf, true)
        }
        ObligationKind::DbmEntail { hyps, goal_a, goal_b, goal_c } => {
            let pf = arena.mk(Term::DbmProof {
                goal_lhs_sub_rhs: *goal_c,
                hyps: hyps.clone(),
                goal_a: *goal_a,
                goal_b: *goal_b,
            });
            let prop = arena.mk_dbm_goal_prop(hyps, *goal_a, *goal_b, *goal_c);
            arena.check_decl(ob.name.clone(), prop, pf, true)
        }
    }
}

fn parse_simple_nat(arena: &mut Arena, s: &str) -> Result<TermId, String> {
    let bytes = s.as_bytes();
    let mut pos = 0usize;
    let term = parse_nat_add(arena, bytes, &mut pos)?;
    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() { pos += 1; }
    if pos != bytes.len() {
        return Err(format!("trailing tokens in nat expr '{}'", s));
    }
    Ok(term)
}

fn skip_nat_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && b[*pos].is_ascii_whitespace() { *pos += 1; }
}

fn parse_nat_add(arena: &mut Arena, b: &[u8], pos: &mut usize) -> Result<TermId, String> {
    let mut lhs = parse_nat_mul(arena, b, pos)?;
    loop {
        skip_nat_ws(b, pos);
        if *pos < b.len() && b[*pos] == b'+' {
            *pos += 1;
            let rhs = parse_nat_mul(arena, b, pos)?;
            lhs = arena.mk(Term::NatBin { op: NatOp::Add, lhs, rhs });
        } else {
            break;
        }
    }
    Ok(lhs)
}

fn parse_nat_mul(arena: &mut Arena, b: &[u8], pos: &mut usize) -> Result<TermId, String> {
    let mut lhs = parse_nat_atom(arena, b, pos)?;
    loop {
        skip_nat_ws(b, pos);
        if *pos < b.len() && b[*pos] == b'*' {
            *pos += 1;
            let rhs = parse_nat_atom(arena, b, pos)?;
            lhs = arena.mk(Term::NatBin { op: NatOp::Mul, lhs, rhs });
        } else {
            break;
        }
    }
    Ok(lhs)
}

fn parse_nat_atom(arena: &mut Arena, b: &[u8], pos: &mut usize) -> Result<TermId, String> {
    skip_nat_ws(b, pos);
    if *pos < b.len() && b[*pos] == b'(' {
        *pos += 1;
        let inner = parse_nat_add(arena, b, pos)?;
        skip_nat_ws(b, pos);
        if *pos >= b.len() || b[*pos] != b')' {
            return Err("unclosed '(' in nat expr".into());
        }
        *pos += 1;
        return Ok(inner);
    }
    let start = *pos;
    while *pos < b.len() && b[*pos].is_ascii_digit() { *pos += 1; }
    if *pos == start {
        return Err(format!("expected nat literal at pos {}", start));
    }
    let s = std::str::from_utf8(&b[start..*pos]).map_err(|_| "utf8 error")?;
    let v = s.parse::<u64>().map_err(|_| format!("invalid nat expr '{}'", s))?;
    Ok(arena.mk(Term::NatLit(v)))
}

/// Export a batch of checked `RaisinTT` obligations into a standalone Lean 4.29 `.lean` file
/// verifiable with `0 sorry` and standard axioms only (`{propext, Classical.choice, Quot.sound}`).
pub fn export_to_lean4(module_ns: &str, obligations: &[ProofObligation]) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "-- Auto-exported from RaisinTT (0 sorry, standard axioms only)");
    let _ = writeln!(out, "namespace {}\n", module_ns);
    for ob in obligations {
        match &ob.kind {
            ObligationKind::CoreEq { lhs_expr, rhs_expr, ty_name } => {
                let _ = writeln!(out, "theorem {} : ({} : {}) = ({} : {}) := rfl", ob.name, lhs_expr, ty_name, rhs_expr, ty_name);
            }
            ObligationKind::BvIdentity { width, vars, lhs, rhs } => {
                let _ = validate_bv_width(*width);
                let params: String = vars.iter().map(|v| format!("({} : BitVec {}) ", v, width)).collect();
                let l = lhs.to_lean(*width, vars);
                let r = rhs.to_lean(*width, vars);
                let _ = writeln!(out, "theorem {} {}: {} = {} := by", ob.name, params, l, r);
                let _ = writeln!(out, "  try simp [BitVec.add_zero, BitVec.zero_add, BitVec.sub_zero, BitVec.sub_self, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_assoc, BitVec.add_comm, BitVec.mul_comm, BitVec.and_self, BitVec.or_self]");
                let _ = writeln!(out, "  try bv_omega");
            }
            ObligationKind::DbmEntail { hyps, goal_a, goal_b, goal_c } => {
                // P2: Bind ONLY actually occurring sparse node IDs (never 0..=max_v explosion!)
                let mut used_nodes = BTreeSet::new();
                for &(a, b, _) in hyps {
                    used_nodes.insert(a);
                    used_nodes.insert(b);
                }
                used_nodes.insert(*goal_a);
                used_nodes.insert(*goal_b);
                let params: String = used_nodes.iter().map(|i| format!("(x{} : Int) ", i)).collect();
                let hyp_str: String = hyps.iter().enumerate()
                    .map(|(i, (a, b, c))| format!("(h{} : x{} - x{} <= {}) ", i, a, b, c))
                    .collect();
                let _ = writeln!(out, "theorem {} {}{}: x{} - x{} <= {} := by omega", ob.name, params, hyp_str, goal_a, goal_b, goal_c);
            }
        }
    }
    let _ = writeln!(out, "\nend {}", module_ns);
    out
}

/// Generate a deterministic N-theorem mixed benchmark suite (Core Nat + Dependent BV + DBM bounds)
/// for fair head-to-head `RaisinTT vs Lean 4.29` proof-checking speed evaluation (`B7`).
pub fn generate_benchmark_suite(count: usize) -> Vec<ProofObligation> {
    let mut obs = Vec::with_capacity(count);
    for i in 0..count {
        match i % 4 {
            0 => {
                let a = (i as u64 * 17 + 3) % 997;
                let b = (i as u64 * 31 + 5) % 997;
                let c = (i as u64 * 7 + 1) % 97;
                obs.push(ProofObligation {
                    name: format!("thm_nat_{}", i),
                    kind: ObligationKind::CoreEq {
                        lhs_expr: format!("{} * {} + {}", a, c, b),
                        rhs_expr: format!("{}", a * c + b),
                        ty_name: "Nat".into(),
                    },
                });
            }
            1 => {
                // BitVec 32: (x + 0) ^ (y ^ y) = x
                let x = Box::new(BvAst::Var(0));
                let y = Box::new(BvAst::Var(1));
                let lhs = BvAst::Bin(
                    BvOp::Xor,
                    Box::new(BvAst::Bin(BvOp::Add, x.clone(), Box::new(BvAst::Lit(0)))),
                    Box::new(BvAst::Bin(BvOp::Xor, y.clone(), y)),
                );
                obs.push(ProofObligation {
                    name: format!("thm_bv_id_{}", i),
                    kind: ObligationKind::BvIdentity {
                        width: 32,
                        vars: vec!["x".into(), "y".into()],
                        lhs,
                        rhs: *x,
                    },
                });
            }
            2 => {
                // BitVec 64: (x + y) = (y + x) + 0
                let x = Box::new(BvAst::Var(0));
                let y = Box::new(BvAst::Var(1));
                obs.push(ProofObligation {
                    name: format!("thm_bv_comm_{}", i),
                    kind: ObligationKind::BvIdentity {
                        width: 64,
                        vars: vec!["x".into(), "y".into()],
                        lhs: BvAst::Bin(BvOp::Add, x.clone(), y.clone()),
                        rhs: BvAst::Bin(BvOp::Add, Box::new(BvAst::Bin(BvOp::Add, y, x)), Box::new(BvAst::Lit(0))),
                    },
                });
            }
            _ => {
                // 3-hop DBM linear bounds chain: i - n <= -16, n - len <= 0 => i - len <= -16
                let pad = ((i % 16) + 1) as i128;
                obs.push(ProofObligation {
                    name: format!("thm_dbm_{}", i),
                    kind: ObligationKind::DbmEntail {
                        hyps: vec![(0, 1, -pad), (1, 2, 0), (2, 3, -1)],
                        goal_a: 0,
                        goal_b: 3,
                        goal_c: -(pad + 1),
                    },
                });
            }
        }
    }
    obs
}
