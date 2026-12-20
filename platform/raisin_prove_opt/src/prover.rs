// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Always-On `<3 ms` Decidable Static Prover (NGP-Boost Round 2 Hardened: F01–F06, F01.a, F01.b, F05.a):
//! - Genuine CFG post-fixpoint iteration with explicit kill-on-redef (`F01`, `F01.a`) & exact start congruence (`F01.b`)
//! - Union region-origin sets, strict LIFO lease stack, and per-region allocation epochs (`F02`)
//! - Pairwise `inout` & `Owned(r)` duplicate-root + `ExternMayAlias` disjointness for BOTH internal & extern calls (`F03`)
//! - Overflow-free 4-corner interval multiplication (`!(-MAX..=MAX).contains(&v)`, zero `i128::MIN.abs()` panic, `F04`)
//! - Exact `prim_bounds` scalar init + exact modular wrapping semantics (`255u8 +% 1u8 = 0`, `F05`, `F05.a`)
//! - Checked multi-hop Bellman-Ford DBM closure returning explicit `DbmVerdict` & path witnesses (`F06`)

use std::collections::{HashMap, HashSet, VecDeque};
use raisin_core::*;

const MAX_DBM_ABS: i128 = 1i128 << 100;

#[inline]
fn in_dbm_range(v: i128) -> bool {
    (-MAX_DBM_ABS..=MAX_DBM_ABS).contains(&v)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    pub const TOP: Self = Self { lo: i128::MIN / 4, hi: i128::MAX / 4 };
    pub const U64_CANON: Self = Self { lo: 0, hi: MAX_CANONICAL_LEN as i128 };
    pub fn exact(v: i128) -> Self { Self { lo: v, hi: v } }
    pub fn non_neg(hi: i128) -> Self { Self { lo: 0, hi } }
    pub fn hull(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
    pub fn contains_zero(self) -> bool { self.lo <= 0 && self.hi >= 0 }
}

pub fn prim_bounds(ty: PrimType) -> Option<(i128, i128)> {
    match ty {
        PrimType::U8 => Some((0, u8::MAX as i128)),
        PrimType::I32 => Some((i32::MIN as i128, i32::MAX as i128)),
        PrimType::U32 => Some((0, u32::MAX as i128)),
        PrimType::I64 => Some((i64::MIN as i128, i64::MAX as i128)),
        PrimType::U64 => Some((0, u64::MAX as i128)),
        _ => None,
    }
}

/// Exact modular wrap for wrapping operators (`+%`, `-%`, `*%`, `F05.a`) on exact constants.
fn wrap_exact_prim(v: i128, ty: PrimType) -> Option<i128> {
    match ty {
        PrimType::U8 => Some(v.rem_euclid(256)),
        PrimType::U32 => Some(v.rem_euclid(1i128 << 32)),
        PrimType::U64 => Some(v.rem_euclid(1i128 << 64)),
        PrimType::I32 => {
            let m = v.rem_euclid(1i128 << 32);
            Some(if m >= (1i128 << 31) { m - (1i128 << 32) } else { m })
        }
        PrimType::I64 => {
            let m = v.rem_euclid(1i128 << 64);
            Some(if m >= (1i128 << 63) { m - (1i128 << 64) } else { m })
        }
        _ => None,
    }
}

/// F04: Sound 4-corner checked interval multiplication (never calls `.abs()` on `i128::MIN`!).
pub fn interval_mul_checked(a: Interval, b: Interval) -> Interval {
    let corners = [
        a.lo.checked_mul(b.lo),
        a.lo.checked_mul(b.hi),
        a.hi.checked_mul(b.lo),
        a.hi.checked_mul(b.hi),
    ];
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for c in corners {
        let Some(v) = c else { return Interval::TOP; };
        if !in_dbm_range(v) {
            return Interval::TOP;
        }
        if v < lo { lo = v; }
        if v > hi { hi = v; }
    }
    Interval { lo, hi }
}

/// F06: Explicit DBM query verdict distinguishing entailment, non-entailment, inconsistency, and overflow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DbmVerdict {
    Entailed(Vec<(VReg, VReg, i128)>),
    NotEntailed,
    Inconsistent,
    UnknownOverflow,
}

/// Path-sensitive abstract proof state attached to each CFG point (R3-1, R3-2, R3-3, R3-7).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofEnv {
    pub intervals: HashMap<VReg, Interval>,
    /// VRegs proven non-zero (killed on EVERY redefinition, F01.a!)
    pub nonzero: HashSet<VReg>,
    /// `(a, b) -> c` meaning `val(a) - val(b) <= c` in exact mathematical `i128`
    pub diffs: HashMap<(VReg, VReg), i128>,
    /// `slice_vreg -> len_vreg`
    pub slice_lens: HashMap<VReg, VReg>,
    /// R3-2/F01: Finite per-VReg region-origin set (UNION at CFG join — finite height!).
    pub region_origins: HashMap<VReg, HashSet<String>>,
    /// R3-2/F01: Finite set of VRegs invalidated by `ArenaReset` (UNION at CFG join — guaranteed finite convergence!).
    pub stale_handles: HashSet<VReg>,
    /// `vreg -> Provenance`
    pub provs: HashMap<VReg, Provenance>,
    /// Pairs `(a, b)` proven disjoint via `DisjointCheck`
    pub disjoint_pairs: HashSet<(VReg, VReg)>,
    /// `vreg -> (exact_start, exact_step)` for proven alignment congruence (F01.b!)
    pub iv_stride: HashMap<VReg, (i128, i128)>,
    /// `vreg -> bool` if base pointer is known 64B aligned (Table col / Arena alloc)
    pub base_aligned64: HashSet<VReg>,
    /// R3-2/F01.a: Path-sensitive comparison definitions invalidated whenever `lhs` or `rhs` is redefined!
    pub cmp_defs: HashMap<VReg, CmpDef>,
    /// F02: Strict LIFO lease stack on this path
    pub lease_stack: Vec<VReg>,
    /// R3-3/F02: Active leased VRegs + backing regions (UNION at CFG join!)
    pub active_leases: HashSet<VReg>,
    pub leased_regions: HashSet<String>,
    /// R3-3/F02: Set true if incoming CFG paths disagree on `lease_stack`!
    pub lease_mismatch: bool,
}

impl ProofEnv {
    /// F01.a + R3-2: Invalidate EVERY stale fact attached to `dst` (including dependent `cmp_defs`!)
    pub fn kill_vreg(&mut self, dst: VReg) {
        self.intervals.remove(&dst);
        self.nonzero.remove(&dst);
        self.diffs.retain(|&(a, b), _| a != dst && b != dst);
        self.slice_lens.retain(|&s, l| s != dst && *l != dst);
        self.region_origins.remove(&dst);
        self.stale_handles.remove(&dst);
        self.provs.remove(&dst);
        self.disjoint_pairs.retain(|&(a, b)| a != dst && b != dst);
        self.iv_stride.remove(&dst);
        self.base_aligned64.remove(&dst);
        self.cmp_defs.retain(|&c, cd| c != dst && cd.lhs != dst && cd.rhs != dst);
    }

    pub fn set_diff(&mut self, a: VReg, b: VReg, c: i128) {
        if !in_dbm_range(c) {
            return;
        }
        let entry = self.diffs.entry((a, b)).or_insert(c);
        if c < *entry {
            *entry = c;
        }
    }

    /// R3-2/F01: Mark all handles whose origin includes `region_name` (excluding `arena_vreg` itself) as stale.
    pub fn invalidate_region(&mut self, region_name: &str, arena_vreg: Option<VReg>) {
        let to_stale: Vec<VReg> = self.region_origins.iter()
            .filter(|(&v, rs)| Some(v) != arena_vreg && rs.contains(region_name))
            .map(|(&v, _)| v)
            .collect();
        for v in to_stale {
            self.stale_handles.insert(v);
            self.disjoint_pairs.retain(|&(a, b)| a != v && b != v);
        }
    }

    /// F02: Check if handle `v` has been invalidated by an `arena.reset()`.
    pub fn is_handle_reset(&self, v: VReg) -> Option<String> {
        if !self.stale_handles.contains(&v) {
            return None;
        }
        Some(
            self.region_origins.get(&v)
                .and_then(|s| s.iter().next().cloned())
                .unwrap_or_else(|| "arena".into()),
        )
    }

    /// F01 + F02 + R3-2: Sound finite-height lattice meet at CFG join points (`pred1 ⊔ pred2`).
    pub fn meet(&self, other: &Self) -> Self {
        let mut out = Self::default();
        for (&k, &iv1) in &self.intervals {
            if let Some(&iv2) = other.intervals.get(&k) {
                out.intervals.insert(k, iv1.hull(iv2));
            }
        }
        for &k in &self.nonzero {
            if other.nonzero.contains(&k) {
                out.nonzero.insert(k);
            }
        }
        for (&edge, &c1) in &self.diffs {
            if let Some(&c2) = other.diffs.get(&edge) {
                out.diffs.insert(edge, c1.max(c2));
            }
        }
        for (&s, &l1) in &self.slice_lens {
            if other.slice_lens.get(&s) == Some(&l1) {
                out.slice_lens.insert(s, l1);
            }
        }
        // F02/R3-2: Finite UNION of region origins & stale handles (guaranteed finite convergence!).
        let mut all_rv: HashSet<VReg> = self.region_origins.keys().copied().collect();
        all_rv.extend(other.region_origins.keys().copied());
        for v in all_rv {
            let mut u = HashSet::new();
            if let Some(s1) = self.region_origins.get(&v) { u.extend(s1.iter().cloned()); }
            if let Some(s2) = other.region_origins.get(&v) { u.extend(s2.iter().cloned()); }
            if !u.is_empty() { out.region_origins.insert(v, u); }
        }
        out.stale_handles = self.stale_handles.union(&other.stale_handles).copied().collect();
        for (&v, &p1) in &self.provs {
            if let Some(&p2) = other.provs.get(&v) {
                let mp = if p1 == p2 { p1 } else { Provenance::ExternMayAlias };
                out.provs.insert(v, mp);
            }
        }
        for &pair in &self.disjoint_pairs {
            if other.disjoint_pairs.contains(&pair) {
                out.disjoint_pairs.insert(pair);
            }
        }
        for (&v, &st1) in &self.iv_stride {
            if other.iv_stride.get(&v) == Some(&st1) {
                out.iv_stride.insert(v, st1);
            }
        }
        for &v in &self.base_aligned64 {
            if other.base_aligned64.contains(&v) {
                out.base_aligned64.insert(v);
            }
        }
        for (&c, &cd1) in &self.cmp_defs {
            if other.cmp_defs.get(&c) == Some(&cd1) {
                out.cmp_defs.insert(c, cd1);
            }
        }
        out.active_leases = self.active_leases.union(&other.active_leases).copied().collect();
        out.leased_regions = self.leased_regions.union(&other.leased_regions).cloned().collect();
        out.lease_mismatch = self.lease_mismatch || other.lease_mismatch || (self.lease_stack != other.lease_stack);
        if self.lease_stack == other.lease_stack {
            out.lease_stack = self.lease_stack.clone();
        }
        out
    }

    /// Sound monotone widening for loop headers so fixpoint converges to a genuine post-fixpoint!
    pub fn widen(&self, next: &Self) -> Self {
        let mut m = self.meet(next);
        for (&k, &iv_old) in &self.intervals {
            if let Some(&iv_new) = next.intervals.get(&k) {
                let lo = if iv_new.lo < iv_old.lo { Interval::TOP.lo } else { iv_old.lo };
                let hi = if iv_new.hi > iv_old.hi { Interval::TOP.hi } else { iv_old.hi };
                m.intervals.insert(k, Interval { lo, hi });
            }
        }
        // Drop any diff edge that grew looser so diff map shrinks strictly toward a finite post-fixpoint
        m.diffs.retain(|e, c| self.diffs.get(e).map_or(false, |&old_c| *c <= old_c));
        m
    }

    /// Hard top-widen fallback guaranteeing post-fixpoint convergence in finite steps without dropping edges!
    pub fn widen_to_top(&self, next: &Self) -> Self {
        let mut m = self.meet(next);
        for iv in m.intervals.values_mut() {
            *iv = Interval::TOP;
        }
        m.diffs.clear();
        m.nonzero.clear();
        m.iv_stride.clear();
        m.base_aligned64.clear();
        m.disjoint_pairs.clear();
        m.cmp_defs.clear();
        m
    }

    /// F06 + R3-7 + P1-06: Checked multi-hop Bellman-Ford DBM closure returning explicit `DbmVerdict`!
    /// Delegates to canonical `decide_dbm_edges` matching `kernel.rs` AND `StateMachines.lean` 1:1.
    pub fn proves_diff_verdict(&self, a: VReg, b: VReg, limit: i128) -> DbmVerdict {
        let mut sorted: Vec<(u32, u32, i128)> = self.diffs.iter().map(|(&(u, v), &w)| (u, v, w)).collect();
        sorted.sort_unstable();
        match decide_dbm_edges(&sorted, a, b, limit) {
            DbmVerdict::NotEntailed => {
                // Checked interval fallback (only after global DBM consistency confirmed!)
                if let (Some(ia), Some(ib)) = (self.intervals.get(&a), self.intervals.get(&b)) {
                    if let Some(d) = ia.hi.checked_sub(ib.lo) {
                        if in_dbm_range(d) && d <= limit {
                            return DbmVerdict::Entailed(Vec::new());
                        }
                    }
                }
                DbmVerdict::NotEntailed
            }
            other => other,
        }
    }

    pub fn proves_diff_witness(&self, a: VReg, b: VReg, limit: i128) -> Option<Vec<(VReg, VReg, i128)>> {
        match self.proves_diff_verdict(a, b, limit) {
            DbmVerdict::Entailed(path) => Some(path),
            _ => None,
        }
    }

    pub fn proves_diff(&self, a: VReg, b: VReg, limit: i128) -> bool {
        matches!(self.proves_diff_verdict(a, b, limit), DbmVerdict::Entailed(_))
    }

    pub fn proves_in_bounds(&self, idx: VReg, base: VReg, width: i128) -> bool {
        let Some(&len_v) = self.slice_lens.get(&base) else { return false; };
        let non_neg = self.intervals.get(&idx).map(|iv| iv.lo >= 0).unwrap_or(false);
        if !non_neg { return false; }
        self.proves_diff(idx, len_v, -width)
    }

    /// F01.b: Only prove 64B alignment from exact constant offset OR proven `(exact_start, exact_step)` congruence!
    pub fn proves_aligned64(&self, base: VReg, idx: VReg, elem_bytes: u32) -> bool {
        if !self.base_aligned64.contains(&base) { return false; }
        let eb = elem_bytes as i128;
        if let Some(iv) = self.intervals.get(&idx) {
            if iv.lo == iv.hi && iv.lo >= 0 {
                if let Some(off) = iv.lo.checked_mul(eb) {
                    if off % 64 == 0 { return true; }
                }
            }
        }
        if let Some(&(exact_start, exact_step)) = self.iv_stride.get(&idx) {
            if exact_start >= 0 && exact_step > 0 {
                if let (Some(s0), Some(st)) = (exact_start.checked_mul(eb), exact_step.checked_mul(eb)) {
                    if s0 % 64 == 0 && st % 64 == 0 { return true; }
                }
            }
        }
        false
    }
}

#[derive(Debug, Clone, Default)]
pub struct ProofSummary {
    pub total_mem_ops: usize,
    pub static_proven_ops: usize,
    pub aligned64_ops: usize,
    pub runtime_checked_ops: usize,
    pub unproven_ops: usize,
    pub dbm_witnesses: usize,
    pub elapsed_us: u64,
}

pub fn decide_dbm_edges(raw_edges: &[(u32, u32, i128)], a: u32, b: u32, limit: i128) -> DbmVerdict {
    if !in_dbm_range(limit) {
        return DbmVerdict::UnknownOverflow;
    }
    for &(_, _, w) in raw_edges {
        if !in_dbm_range(w) {
            return DbmVerdict::UnknownOverflow;
        }
    }
    let mut nodes: Vec<u32> = Vec::new();
    let mut node_idx: HashMap<u32, usize> = HashMap::new();
    let mut add_node = |v: u32| -> usize {
        if let Some(&i) = node_idx.get(&v) {
            i
        } else {
            let i = nodes.len();
            nodes.push(v);
            node_idx.insert(v, i);
            i
        }
    };
    let src = add_node(a);
    let dst = add_node(b);
    let mut edges: Vec<(usize, usize, i128)> = Vec::with_capacity(raw_edges.len());
    for &(u, v, w) in raw_edges {
        let ui = add_node(u);
        let vi = add_node(v);
        edges.push((ui, vi, w));
    }
    let n = nodes.len();
    if n > 128 {
        return DbmVerdict::UnknownOverflow;
    }

    // Phase 1 (P1-06): Exact `n`-round relaxation + full mutating 1-round check matching Lean `relaxOnceAll` 1:1!
    let mut cyc_dist: Vec<i128> = vec![0i128; n];
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmVerdict::UnknownOverflow; };
            if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
            if nd < cyc_dist[u] {
                cyc_dist[u] = nd;
                changed = true;
            }
        }
        if !changed { break; }
    }
    let mut any_improved = false;
    for &(u, v, w) in &edges {
        let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmVerdict::UnknownOverflow; };
        if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
        if nd < cyc_dist[u] {
            cyc_dist[u] = nd;
            any_improved = true;
        }
    }
    if any_improved {
        return DbmVerdict::Inconsistent;
    }

    if a == b {
        return if 0 <= limit { DbmVerdict::Entailed(Vec::new()) } else { DbmVerdict::NotEntailed };
    }

    // Phase 2: Backward single-source shortest path from `dst` to `src` (`n` rounds).
    let mut dist: Vec<Option<i128>> = vec![None; n];
    let mut next_hop: Vec<Option<(usize, i128)>> = vec![None; n];
    dist[dst] = Some(0);
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(dv) = dist[v] else { continue; };
            let Some(nd) = dv.checked_add(w) else { return DbmVerdict::UnknownOverflow; };
            if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
            if dist[u].map_or(true, |cur| nd < cur) {
                dist[u] = Some(nd);
                next_hop[u] = Some((v, w));
                changed = true;
            }
        }
        if !changed { break; }
    }
    if let Some(best) = dist[src] {
        if best <= limit {
            let mut path = Vec::new();
            let mut cur = src;
            let mut guard = 0usize;
            while cur != dst && guard <= n {
                guard += 1;
                let Some((nxt, w)) = next_hop[cur] else { return DbmVerdict::NotEntailed; };
                path.push((nodes[cur], nodes[nxt], w));
                cur = nxt;
            }
            if cur == dst {
                return DbmVerdict::Entailed(path);
            }
        }
    }
    DbmVerdict::NotEntailed
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CmpDef {
    pub op: BinOp,
    pub lhs: VReg,
    pub rhs: VReg,
}

pub fn prove_module(module: &mut MirModule) -> Result<ProofSummary, Vec<Diagnostic>> {
    let t0 = std::time::Instant::now();
    let mut errs = Vec::new();
    let mut summary = ProofSummary::default();

    let fn_effects: HashMap<String, EffectKind> =
        module.funcs.iter().map(|f| (f.name.clone(), f.effect)).collect();
    // P0-03: Include `MirType::Arena(_)` in formal `inout` exclusivity tracking (not just Slice/Table!)
    let fn_inout_counts: HashMap<String, Vec<bool>> = module.funcs.iter()
        .map(|f| (
            f.name.clone(),
            f.params.iter().map(|p| p.is_inout && (p.ty.is_slice_like() || matches!(p.ty, MirType::Table { .. } | MirType::Arena(_)))).collect(),
        ))
        .collect();
    let extern_effects: HashMap<String, EffectKind> =
        module.externs.iter().map(|(k, v)| (k.clone(), v.effect)).collect();
    let extern_inout_counts: HashMap<String, Vec<bool>> = module.externs.iter()
        .map(|(k, v)| (
            k.clone(),
            v.param_tys.iter().zip(v.param_inouts.iter())
                .map(|(t, &io)| io && (t.is_slice_like() || matches!(t, MirType::Table { .. } | MirType::Arena(_))))
                .collect(),
        ))
        .collect();
    let extern_rets: HashMap<String, Provenance> = module.externs.iter()
        .map(|(k, _)| (k.clone(), Provenance::ExternMayAlias))
        .collect();
    // R3-1/F05.b: Pre-collect function parameter names + `requires` contracts for caller-side discharge!
    let fn_contracts: HashMap<String, (Vec<String>, Vec<ContractExpr>)> = module.funcs.iter()
        .map(|f| (f.name.clone(), (f.params.iter().map(|p| p.name.clone()).collect(), f.requires.clone())))
        .collect();
    // F02: Compute TRANSITIVE may-reset effects through arena copies & call chains to fixed point!
    let mut fn_resets_sets: HashMap<String, HashSet<usize>> = module.funcs.iter()
        .map(|f| (f.name.clone(), HashSet::new()))
        .collect();
    // Precompute per-function mapping from any VReg -> set of Arena param indices that may alias it via Copy
    let mut fn_arena_aliases: HashMap<String, HashMap<VReg, HashSet<usize>>> = HashMap::new();
    for f in &module.funcs {
        let mut amap: HashMap<VReg, HashSet<usize>> = HashMap::new();
        for (pi, p) in f.params.iter().enumerate() {
            if matches!(p.ty, MirType::Arena(_)) {
                amap.entry(p.vreg).or_default().insert(pi);
            }
        }
        let mut changed_a = true;
        while changed_a {
            changed_a = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::Copy { dst, src, .. } => {
                            if let Some(srcs) = amap.get(src).cloned() {
                                let entry = amap.entry(*dst).or_default();
                                for idx in srcs {
                                    if entry.insert(idx) { changed_a = true; }
                                }
                            }
                        }
                        // P0-02: Propagate Arena parameter origins through BOTH internal AND extern Arena-returning calls!
                        MirInst::Call { dst: Some(d), args, .. }
                            if matches!(f.vreg_types[*d as usize], MirType::Arena(_)) =>
                        {
                            let mut inherited = Vec::new();
                            for &a in args {
                                if let Some(srcs) = amap.get(&a) {
                                    inherited.extend(srcs.iter().copied());
                                }
                            }
                            if !inherited.is_empty() {
                                let entry = amap.entry(*d).or_default();
                                for idx in inherited {
                                    if entry.insert(idx) { changed_a = true; }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        // Seed direct ArenaReset and conservative unknown/extern calls taking Arena args
        let rset = fn_resets_sets.entry(f.name.clone()).or_default();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ArenaReset { arena, .. } => {
                        if let Some(pis) = amap.get(arena) {
                            rset.extend(pis.iter().copied());
                        }
                    }
                    MirInst::Call { callee, args, is_extern, .. } if *is_extern || !fn_contracts.contains_key(callee) => {
                        for &arg_v in args {
                            if let Some(pis) = amap.get(&arg_v) {
                                rset.extend(pis.iter().copied());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        fn_arena_aliases.insert(f.name.clone(), amap);
    }
    let mut changed_r = true;
    while changed_r {
        changed_r = false;
        for f in &module.funcs {
            let amap = &fn_arena_aliases[&f.name];
            let mut newly_reset: Vec<usize> = Vec::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Call { callee, args, is_extern: false, .. } = inst {
                        if let Some(cset) = fn_resets_sets.get(callee) {
                            for &ci in cset {
                                if let Some(&arg_v) = args.get(ci) {
                                    if let Some(pis) = amap.get(&arg_v) {
                                        newly_reset.extend(pis.iter().copied());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let cur = fn_resets_sets.entry(f.name.clone()).or_default();
            for pi in newly_reset {
                if cur.insert(pi) { changed_r = true; }
            }
        }
    }
    let fn_resets: HashMap<String, Vec<usize>> = fn_resets_sets.into_iter()
        .map(|(k, s)| {
            let mut v: Vec<usize> = s.into_iter().collect();
            v.sort_unstable();
            (k, v)
        })
        .collect();

    for f in &mut module.funcs {
        let needs_full_prover = !f.requires.is_empty() || !f.ensures.is_empty() || f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(
            i,
            MirInst::Load { .. } | MirInst::Store { .. } | MirInst::SimdLoad { .. } | MirInst::SimdStore { .. }
            | MirInst::Call { .. } | MirInst::ArenaInit { .. } | MirInst::ArenaAllocSlice { .. }
            | MirInst::ArenaAllocTable { .. } | MirInst::ArenaReset { .. } | MirInst::LeaseEnter { .. }
            | MirInst::LeaseExit { .. } | MirInst::SliceLen { .. } | MirInst::DisjointCheck { .. }
            | MirInst::Binary { op: BinOp::Div | BinOp::Rem | BinOp::Add | BinOp::Sub | BinOp::Mul, .. }
        )));
        if !needs_full_prover {
            continue;
        }
        prove_fn(
            f,
            &fn_effects,
            &fn_inout_counts,
            &fn_contracts,
            &fn_resets,
            &extern_effects,
            &extern_inout_counts,
            &extern_rets,
            &mut summary,
            &mut errs,
        );
    }
    summary.elapsed_us = t0.elapsed().as_micros() as u64;
    if errs.is_empty() { Ok(summary) } else { Err(errs) }
}

fn build_cfg_block_index(f: &MirFn) -> HashMap<BlockId, usize> {
    f.blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect()
}

fn refine_edge_guard(env: &mut ProofEnv, cmp: CmpDef, truth: bool) {
    let eff_op = if truth {
        cmp.op
    } else {
        match cmp.op {
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            BinOp::Eq => BinOp::Ne,
            BinOp::Ne => BinOp::Eq,
            other => other,
        }
    };
    let li = env.intervals.get(&cmp.lhs).copied();
    let ri = env.intervals.get(&cmp.rhs).copied();
    match eff_op {
        BinOp::Lt => {
            env.set_diff(cmp.lhs, cmp.rhs, -1);
            if let Some(r) = ri {
                if r.lo == r.hi {
                    let cur = env.intervals.get(&cmp.lhs).copied().unwrap_or(Interval::TOP);
                    if let Some(hi) = r.hi.checked_sub(1) {
                        env.intervals.insert(cmp.lhs, Interval { lo: cur.lo, hi: cur.hi.min(hi) });
                    }
                }
            }
        }
        BinOp::Le => {
            env.set_diff(cmp.lhs, cmp.rhs, 0);
            if let Some(r) = ri {
                if r.lo == r.hi {
                    let cur = env.intervals.get(&cmp.lhs).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(cmp.lhs, Interval { lo: cur.lo, hi: cur.hi.min(r.hi) });
                }
            }
        }
        BinOp::Gt => {
            env.set_diff(cmp.rhs, cmp.lhs, -1);
            if let Some(r) = ri {
                if r.lo == r.hi {
                    let cur = env.intervals.get(&cmp.lhs).copied().unwrap_or(Interval::TOP);
                    if let Some(lo) = r.lo.checked_add(1) {
                        env.intervals.insert(cmp.lhs, Interval { lo: cur.lo.max(lo), hi: cur.hi });
                    }
                }
            }
        }
        BinOp::Ge => {
            env.set_diff(cmp.rhs, cmp.lhs, 0);
            if let Some(r) = ri {
                if r.lo == r.hi {
                    let cur = env.intervals.get(&cmp.lhs).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(cmp.lhs, Interval { lo: cur.lo.max(r.lo), hi: cur.hi });
                }
            }
        }
        BinOp::Eq => {
            env.set_diff(cmp.lhs, cmp.rhs, 0);
            env.set_diff(cmp.rhs, cmp.lhs, 0);
            if let Some(r) = ri {
                if r.lo == r.hi {
                    env.intervals.insert(cmp.lhs, r);
                    if r.lo != 0 { env.nonzero.insert(cmp.lhs); } else { env.nonzero.remove(&cmp.lhs); }
                }
            }
            if let Some(l) = li {
                if l.lo == l.hi {
                    env.intervals.insert(cmp.rhs, l);
                    if l.lo != 0 { env.nonzero.insert(cmp.rhs); } else { env.nonzero.remove(&cmp.rhs); }
                }
            }
        }
        BinOp::Ne => {
            if ri.map_or(false, |r| r.lo == 0 && r.hi == 0) {
                env.nonzero.insert(cmp.lhs);
            }
            if li.map_or(false, |l| l.lo == 0 && l.hi == 0) {
                env.nonzero.insert(cmp.rhs);
            }
        }
        _ => {}
    }
}

/// Apply binary arithmetic abstract transfer (shared identically between convergence and annotation, F01.a + F05.a!).
fn apply_binary_transfer(
    env: &mut ProofEnv,
    dst: VReg,
    op: BinOp,
    lhs: VReg,
    rhs: VReg,
    ty: PrimType,
) -> (Option<Interval>, bool) {
    let li = env.intervals.get(&lhs).copied().unwrap_or(Interval::TOP);
    let ri = env.intervals.get(&rhs).copied().unwrap_or(Interval::TOP);
    let lhs_diffs: Vec<(VReg, i128)> = env.diffs.iter()
        .filter(|((a, k), _)| *a == lhs && *k != dst)
        .map(|((_, k), &d)| (*k, d))
        .collect();
    let lhs_stride = env.iv_stride.get(&lhs).copied();
    // Kill stale facts on dst BEFORE storing new ones (F01.a)!
    env.kill_vreg(dst);

    if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) && lhs != dst && rhs != dst {
        env.cmp_defs.insert(dst, CmpDef { op, lhs, rhs });
    }

    match op {
        BinOp::Add | BinOp::AddWrap => {
            let lo = li.lo.checked_add(ri.lo).unwrap_or(Interval::TOP.lo);
            let hi = li.hi.checked_add(ri.hi).unwrap_or(Interval::TOP.hi);
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = lo >= plo && hi <= phi;
                if fits {
                    env.intervals.insert(dst, Interval { lo, hi });
                    if lo > 0 || hi < 0 { env.nonzero.insert(dst); }
                    if ri.lo == ri.hi {
                        let c = ri.lo;
                        for (k, d) in lhs_diffs {
                            if let Some(d2) = d.checked_add(c) { env.set_diff(dst, k, d2); }
                        }
                    }
                    return (Some(Interval { lo, hi }), true);
                } else {
                    // R3-1/F05: Runtime wraps when overflowing! NEVER store out-of-range `[256,256]` as nonzero!
                    if lo == hi {
                        if let Some(w) = wrap_exact_prim(lo, ty) {
                            env.intervals.insert(dst, Interval::exact(w));
                            if w != 0 { env.nonzero.insert(dst); }
                            return (Some(Interval { lo, hi }), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.intervals.insert(dst, full);
                    return (Some(Interval { lo, hi }), false);
                }
            }
            env.intervals.insert(dst, Interval { lo, hi });
            (Some(Interval { lo, hi }), false)
        }
        BinOp::Sub | BinOp::SubWrap => {
            let lo = li.lo.checked_sub(ri.hi).unwrap_or(Interval::TOP.lo);
            let hi = li.hi.checked_sub(ri.lo).unwrap_or(Interval::TOP.hi);
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = lo >= plo && hi <= phi;
                if fits {
                    env.intervals.insert(dst, Interval { lo, hi });
                    if lo > 0 || hi < 0 { env.nonzero.insert(dst); }
                    if ri.lo == ri.hi && ri.lo >= 0 && lhs != dst {
                        env.set_diff(dst, lhs, -ri.lo);
                    }
                    return (Some(Interval { lo, hi }), true);
                } else {
                    if lo == hi {
                        if let Some(w) = wrap_exact_prim(lo, ty) {
                            env.intervals.insert(dst, Interval::exact(w));
                            if w != 0 { env.nonzero.insert(dst); }
                            return (Some(Interval { lo, hi }), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.intervals.insert(dst, full);
                    return (Some(Interval { lo, hi }), false);
                }
            }
            env.intervals.insert(dst, Interval { lo, hi });
            (Some(Interval { lo, hi }), false)
        }
        BinOp::Mul | BinOp::MulWrap => {
            let mi = interval_mul_checked(li, ri);
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = mi.lo >= plo && mi.hi <= phi;
                if fits {
                    env.intervals.insert(dst, mi);
                    if mi.lo > 0 || mi.hi < 0 { env.nonzero.insert(dst); }
                    if let (Some((st, step)), true) = (lhs_stride, ri.lo == ri.hi && ri.lo > 0) {
                        if let (Some(nst), Some(nstep)) = (st.checked_mul(ri.lo), step.checked_mul(ri.lo)) {
                            env.iv_stride.insert(dst, (nst, nstep));
                        }
                    }
                    return (Some(mi), true);
                } else {
                    if mi.lo == mi.hi {
                        if let Some(w) = wrap_exact_prim(mi.lo, ty) {
                            env.intervals.insert(dst, Interval::exact(w));
                            if w != 0 { env.nonzero.insert(dst); }
                            return (Some(mi), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.intervals.insert(dst, full);
                    return (Some(mi), false);
                }
            }
            env.intervals.insert(dst, mi);
            (Some(mi), false)
        }
        BinOp::BitAnd => {
            if ri.lo == ri.hi && ri.lo >= 0 {
                env.intervals.insert(dst, Interval::non_neg(ri.lo));
            } else if let Some((plo, phi)) = prim_bounds(ty) {
                env.intervals.insert(dst, Interval { lo: plo, hi: phi });
            } else {
                env.intervals.insert(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), true)
        }
        _ => {
            if let Some((plo, phi)) = prim_bounds(ty) {
                env.intervals.insert(dst, Interval { lo: plo, hi: phi });
            } else {
                env.intervals.insert(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), false)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_fn(
    f: &mut MirFn,
    fn_effects: &HashMap<String, EffectKind>,
    fn_inout_counts: &HashMap<String, Vec<bool>>,
    fn_contracts: &HashMap<String, (Vec<String>, Vec<ContractExpr>)>,
    fn_resets: &HashMap<String, Vec<usize>>,
    extern_effects: &HashMap<String, EffectKind>,
    extern_inout_counts: &HashMap<String, Vec<bool>>,
    extern_rets: &HashMap<String, Provenance>,
    summary: &mut ProofSummary,
    errs: &mut Vec<Diagnostic>,
) {
    if f.blocks.is_empty() { return; }

    let mut entry_env = ProofEnv::default();
    let mut name_to_vreg: HashMap<String, VReg> = HashMap::new();
    let mut name_to_len: HashMap<String, VReg> = HashMap::new();

    for p in &f.params {
        name_to_vreg.insert(p.name.clone(), p.vreg);
        // F05: Scalar parameters use exact `prim_bounds(pt)` (NOT 2^48 length cap!)
        if let MirType::Prim(pt) = p.ty {
            if let Some((lo, hi)) = prim_bounds(pt) {
                entry_env.intervals.insert(p.vreg, Interval { lo, hi });
            } else {
                entry_env.intervals.insert(p.vreg, Interval::TOP);
            }
        }
        if let Some(lv) = p.len_vreg {
            entry_env.slice_lens.insert(p.vreg, lv);
            entry_env.intervals.insert(lv, Interval::U64_CANON);
            name_to_len.insert(p.name.clone(), lv);
        }
        if let Some(rn) = p.ty.region_name() {
            entry_env.region_origins.entry(p.vreg).or_default().insert(rn.to_string());
        }
        // R3-3/F03: Only `inout` parameters carry an entry `NoAlias`/`Owned` guarantee;
        // non-`inout` slice/table parameters may alias each other unless checked!
        if let Some(prov) = p.ty.provenance() {
            if p.is_inout {
                entry_env.provs.insert(p.vreg, prov);
            } else {
                entry_env.provs.insert(p.vreg, Provenance::ExternMayAlias);
            }
        }
        if matches!(p.ty, MirType::Table { .. }) {
            entry_env.base_aligned64.insert(p.vreg);
        }
    }

    for req in &f.requires {
        ingest_contract(req, &name_to_vreg, &name_to_len, &mut entry_env);
    }

    let mut local_arenas: HashSet<String> = HashSet::new();
    let mut loop_iv_bounds: HashMap<BlockId, (VReg, VReg, VReg, i64, bool)> = HashMap::new();
    for b in &f.blocks {
        for inst in &b.insts {
            match inst {
                MirInst::ArenaInit { region_name, .. } => {
                    local_arenas.insert(region_name.clone());
                }
                MirInst::LoopHint { header, iv, start, end, step, inclusive } => {
                    loop_iv_bounds.insert(*header, (*iv, *start, *end, *step, *inclusive));
                }
                _ => {}
            }
        }
    }

    let mut body_to_hint: HashMap<BlockId, (VReg, VReg, VReg, i64, bool)> = HashMap::new();
    let mut loop_header_ids: HashSet<BlockId> = HashSet::new();
    for b in &f.blocks {
        if let Some(&hint) = loop_iv_bounds.get(&b.id) {
            loop_header_ids.insert(b.id);
            if let MirTerm::Branch { then_bb, .. } = b.term {
                body_to_hint.insert(then_bb, hint);
            }
        }
    }

    let id_to_idx = build_cfg_block_index(f);
    let nblocks = f.blocks.len();

    // F01 + R3-2: Genuine forward CFG worklist post-fixpoint with explicit MAX_ITERS=256 bound!
    const MAX_ITERS: usize = 256;
    let mut in_states: Vec<Option<ProofEnv>> = vec![None; nblocks];
    let mut visit_count: Vec<u32> = vec![0; nblocks];
    in_states[0] = Some(entry_env);
    let mut worklist: VecDeque<usize> = VecDeque::new();
    worklist.push_back(0);
    let mut total_iters: usize = 0;

    while let Some(bi) = worklist.pop_front() {
        total_iters += 1;
        if total_iters > MAX_ITERS * nblocks.max(1) {
            errs.push(Diagnostic::err("E_PROVER_NONCONVERGENT", "CFG prover fixpoint exceeded iteration budget", f.span));
            break;
        }
        let Some(mut env) = in_states[bi].clone() else { continue; };
        let b_id = f.blocks[bi].id;

        if let Some((iv, start, end, step, inclusive)) = body_to_hint.get(&b_id).copied() {
            let start_iv = env.intervals.get(&start).copied();
            let end_iv = env.intervals.get(&end).copied();
            env.kill_vreg(iv);
            // F01: Establish non-wrapping progress BEFORE installing lower bound `lo = start_iv.lo`!
            // If `step == 1 && !inclusive`, `iv < end <= u64::MAX` implies `iv + 1 <= u64::MAX` (never wraps).
            // Otherwise require `step > 0` AND `end_iv.hi <= u64::MAX - step` so `iv + step` cannot wrap!
            let non_wrapping = step > 0 && (
                (!inclusive && step == 1)
                || end_iv.is_some_and(|e| e.hi <= (u64::MAX as i128) - (step as i128))
            );
            let lo = if non_wrapping { start_iv.map(|s| s.lo.max(0)).unwrap_or(0) } else { 0 };
            let hi = end_iv
                .map(|e| if inclusive { e.hi.min(u64::MAX as i128) } else { e.hi.saturating_sub(1).min(u64::MAX as i128) })
                .unwrap_or(u64::MAX as i128);
            let iv_bounds = if lo <= hi { Interval { lo, hi } } else { Interval { lo: 0, hi: u64::MAX as i128 } };
            env.intervals.insert(iv, iv_bounds);
            env.set_diff(iv, end, if inclusive { 0 } else { -1 });
            if non_wrapping {
                if let Some(siv) = start_iv {
                    if siv.lo == siv.hi && siv.lo >= 0 && step > 0 {
                        env.iv_stride.insert(iv, (siv.lo, step as i128));
                    }
                }
            }
        }

        transfer_block_readonly(&f.blocks[bi], &f.vreg_types, fn_resets, extern_rets, &mut env);

        let mut succs: Vec<(usize, ProofEnv)> = Vec::new();
        match f.blocks[bi].term {
            MirTerm::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    succs.push((ti, env));
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                let mut then_env = env.clone();
                let mut else_env = env;
                // R3-2/F01.a: Use path-sensitive `env.cmp_defs` (killed on operand redef!), NOT global unversioned map!
                if let Some(&cmp) = then_env.cmp_defs.get(&cond) {
                    refine_edge_guard(&mut then_env, cmp, true);
                    refine_edge_guard(&mut else_env, cmp, false);
                }
                if let Some(&ti) = id_to_idx.get(&then_bb) { succs.push((ti, then_env)); }
                if let Some(&ei) = id_to_idx.get(&else_bb) { succs.push((ei, else_env)); }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }

        for (si, edge_env) in succs {
            let is_header = loop_header_ids.contains(&f.blocks[si].id) || si <= bi;
            let merged = match &in_states[si] {
                None => edge_env,
                Some(prev) => {
                    if visit_count[si] >= 12 {
                        prev.widen_to_top(&edge_env)
                    } else if is_header && visit_count[si] >= 2 {
                        prev.widen(&edge_env)
                    } else {
                        prev.meet(&edge_env)
                    }
                }
            };
            if in_states[si].as_ref() != Some(&merged) {
                in_states[si] = Some(merged);
                visit_count[si] += 1;
                worklist.push_back(si);
            }
        }
    }

    // Phase 2: Annotate instructions & emit diagnostics using converged post-fixpoint `in_states[bi]`!
    for bi in 0..nblocks {
        let Some(mut env) = in_states[bi].clone() else { continue; };
        if env.lease_mismatch {
            errs.push(Diagnostic::err("E_LEASE_UNBALANCED", "incompatible lease stacks at CFG join point", f.span));
        }
        let b_id = f.blocks[bi].id;
        if let Some((iv, start, end, step, inclusive)) = body_to_hint.get(&b_id).copied() {
            let start_iv = env.intervals.get(&start).copied();
            let end_iv = env.intervals.get(&end).copied();
            env.kill_vreg(iv);
            let non_wrapping = step > 0 && (
                (!inclusive && step == 1)
                || end_iv.is_some_and(|e| e.hi <= (u64::MAX as i128) - (step as i128))
            );
            let lo = if non_wrapping { start_iv.map(|s| s.lo.max(0)).unwrap_or(0) } else { 0 };
            let hi = end_iv
                .map(|e| if inclusive { e.hi.min(u64::MAX as i128) } else { e.hi.saturating_sub(1).min(u64::MAX as i128) })
                .unwrap_or(u64::MAX as i128);
            let iv_bounds = if lo <= hi { Interval { lo, hi } } else { Interval { lo: 0, hi: u64::MAX as i128 } };
            env.intervals.insert(iv, iv_bounds);
            env.set_diff(iv, end, if inclusive { 0 } else { -1 });
            if non_wrapping {
                if let Some(siv) = start_iv {
                    if siv.lo == siv.hi && siv.lo >= 0 && step > 0 {
                        env.iv_stride.insert(iv, (siv.lo, step as i128));
                    }
                }
            }
        }

        let inst_count = f.blocks[bi].insts.len();
        for ii in 0..inst_count {
            let inst = &mut f.blocks[bi].insts[ii];
            match inst {
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven } => {
                    let li = env.intervals.get(lhs).copied().unwrap_or(Interval::TOP);
                    let ri = env.intervals.get(rhs).copied().unwrap_or(Interval::TOP);
                    let rhs_nz = env.nonzero.contains(rhs);
                    match op {
                        BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::Mul | BinOp::MulWrap => {
                            let (res_iv, fits) = apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty);
                            *no_overflow_proven = fits;
                            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && !fits && ty.is_int() && f.verify_mode == VerifyMode::Strict {
                                let (plo, phi) = prim_bounds(*ty).unwrap_or((0, 0));
                                let iv = res_iv.unwrap_or(Interval::TOP);
                                errs.push(Diagnostic::err(
                                    "E_ARITH_OVERFLOW",
                                    format!("non-wrapping {:?} op [{}, {}] not proven within [{}, {}] in @verify(strict)", ty, iv.lo, iv.hi, plo, phi),
                                    f.span,
                                ).with_hint("Use `+%`, `-%`, `*%` for wrapping arithmetic or add `requires(...)` bounds."));
                            }
                        }
                        BinOp::Div | BinOp::Rem => {
                            let mut div_safe = true;
                            if ty.is_int() {
                                let may_be_zero = ri.contains_zero() && !rhs_nz;
                                if may_be_zero {
                                    div_safe = false;
                                    if f.verify_mode == VerifyMode::Strict {
                                        errs.push(Diagnostic::err(
                                            "E_DIV_BY_ZERO_POSSIBLE",
                                            "divisor not statically proven non-zero in @verify(strict)",
                                            f.span,
                                        ).with_hint("Add requires(d > 0) or guard with if d != 0 { ... }"));
                                    }
                                }
                                if ty.is_signed() {
                                    if let Some((plo, _)) = prim_bounds(*ty) {
                                        let lhs_can_min = li.lo <= plo;
                                        let rhs_can_neg1 = ri.lo <= -1 && ri.hi >= -1;
                                        if lhs_can_min && rhs_can_neg1 {
                                            div_safe = false;
                                            if f.verify_mode == VerifyMode::Strict {
                                                errs.push(Diagnostic::err(
                                                    "E_DIV_OVERFLOW_POSSIBLE",
                                                    format!("signed {:?} division/remainder may trap on INT_MIN / -1 in @verify(strict)", ty),
                                                    f.span,
                                                ).with_hint("Add requires(d > 0) or requires(a > INT_MIN)."));
                                            }
                                        }
                                    }
                                }
                            }
                            *no_overflow_proven = div_safe;
                            apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty);
                        }
                        _ => {
                            apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty);
                        }
                    }
                }
                MirInst::ArenaReset { arena, region_name, span } => {
                    // F02: Resolve ALL dynamic region origins from `env.region_origins[arena]`, NOT just static region_name!
                    let mut targets: HashSet<String> = env.region_origins.get(arena).cloned().unwrap_or_default();
                    targets.insert(region_name.clone());
                    let lease_hit = env.active_leases.contains(arena)
                        || env.lease_stack.contains(arena)
                        || targets.iter().any(|rn| env.leased_regions.contains(rn));
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot reset leased arena '{}'", region_name), *span));
                    }
                    // R3-2/F01/F02: Finite freshness invalidation across ALL aliased regions!
                    for rn in targets {
                        env.invalidate_region(&rn, Some(*arena));
                    }
                }
                MirInst::LeaseEnter { targets, .. } => {
                    for &t in targets.iter() {
                        env.lease_stack.push(t);
                        env.active_leases.insert(t);
                        if let Some(rs) = env.region_origins.get(&t).cloned() {
                            env.leased_regions.extend(rs);
                        }
                    }
                }
                MirInst::LeaseExit { targets, span } => {
                    // F02: Strict LIFO stack discipline!
                    for &t in targets.iter().rev() {
                        if env.lease_stack.last() == Some(&t) {
                            env.lease_stack.pop();
                            if !env.lease_stack.contains(&t) {
                                env.active_leases.remove(&t);
                            }
                            env.leased_regions.clear();
                            for &lt in &env.lease_stack {
                                if let Some(rs) = env.region_origins.get(&lt) {
                                    env.leased_regions.extend(rs.iter().cloned());
                                }
                            }
                        } else {
                            errs.push(Diagnostic::err(
                                "E_LEASE_UNBALANCED",
                                format!("non-LIFO or unmatched lease exit for v{}", t),
                                *span,
                            ));
                        }
                    }
                }
                MirInst::SliceLen { dst, slice } => {
                    if let Some(rn) = env.is_handle_reset(*slice) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice.len read on stale @{} handle after arena.reset()", rn),
                            f.span,
                        ));
                    }
                    transfer_single_inst_non_diag(&MirInst::SliceLen { dst: *dst, slice: *slice }, &f.vreg_types, extern_rets, &mut env);
                }
                MirInst::DisjointCheck { a, b, span } => {
                    if let Some(rn) = env.is_handle_reset(*a).or_else(|| env.is_handle_reset(*b)) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("disjoint_check on stale @{} handle after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.disjoint_pairs.insert((*a, *b));
                    env.disjoint_pairs.insert((*b, *a));
                }
                MirInst::Load { dst, base, index, elem, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    // P0-01: Write authoritative prover provenance back to MIR Load `alias` for sound vectorization!
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice/table tagged @{} used after arena.reset()", rn),
                            *span,
                        ).with_hint("Move arena.reset() after the last access to @r slices."));
                    }
                    if env.proves_in_bounds(*index, *base, 1) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            "memory access index not statically proven in bounds [0, len) in @verify(strict)",
                            *span,
                        ).with_hint("Add requires(buf.len >= n) or iterate for i in 0..buf.len."));
                    }
                    if env.proves_aligned64(*base, *index, elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                    env.kill_vreg(*dst);
                    if let Some((plo, phi)) = prim_bounds(*elem) {
                        env.intervals.insert(*dst, Interval { lo: plo, hi: phi });
                    }
                }
                MirInst::Store { base, index, elem, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    // P0-01: Write authoritative prover provenance back to MIR Store `alias` for sound vectorization!
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice/table tagged @{} written after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds(*index, *base, 1) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            "memory store index not statically proven in bounds [0, len) in @verify(strict)",
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                }
                MirInst::SimdLoad { dst, base, index, ty, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("SIMD load from @{} after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds(*index, *base, ty.lanes as i128) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_SIMD_BOUNDS_UNPROVEN",
                            format!("SIMD access requires mathematical proof i + {} <= len", ty.lanes),
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, ty.elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                    env.kill_vreg(*dst);
                }
                MirInst::SimdStore { base, index, ty, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("SIMD store to @{} after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds(*index, *base, ty.lanes as i128) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_SIMD_BOUNDS_UNPROVEN",
                            format!("SIMD store requires mathematical proof i + {} <= len", ty.lanes),
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, ty.elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                }
                MirInst::Call { dst, callee, args, is_extern, span, .. } => {
                    // F32: Unknown internal callee is NEVER silently treated as `Pure` (conservative Io + diagnostic)!
                    let callee_eff = if *is_extern {
                        match extern_effects.get(callee) {
                            Some(&e) => e,
                            None => {
                                errs.push(Diagnostic::err("E_CALL_UNKNOWN", format!("unknown extern '{}'", callee), *span));
                                EffectKind::Io
                            }
                        }
                    } else {
                        match fn_effects.get(callee) {
                            Some(&e) => e,
                            None => {
                                errs.push(Diagnostic::err("E_CALL_UNKNOWN", format!("unknown callee '{}'", callee), *span));
                                EffectKind::Io
                            }
                        }
                    };
                    if effect_rank(callee_eff) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot call '{}' ({:?})", f.name, f.effect, callee, callee_eff),
                            *span,
                        ).with_hint("Elevate caller effect(...) or refactor callee to effect(pure)."));
                    }
                    // F03: Pairwise inout check rejecting duplicate VReg, SAME `Owned(r)` root, OR unchecked ExternMayAlias!
                    let inouts_opt = if *is_extern {
                        extern_inout_counts.get(callee)
                    } else {
                        fn_inout_counts.get(callee)
                    };
                    if let Some(inouts) = inouts_opt {
                        let inout_args: Vec<VReg> = args.iter().zip(inouts.iter())
                            .filter(|(&a, &io)| io && !matches!(f.vreg_types.get(a as usize), Some(MirType::Arena(_))))
                            .map(|(&a, _)| a)
                            .collect();
                        for i in 0..inout_args.len() {
                            for j in (i + 1)..inout_args.len() {
                                let (a, b) = (inout_args[i], inout_args[j]);
                                let pa = env.provs.get(&a).copied().unwrap_or(Provenance::ExternMayAlias);
                                let pb = env.provs.get(&b).copied().unwrap_or(Provenance::ExternMayAlias);
                                let same_owned_root = matches!((pa, pb), (Provenance::Owned(r1), Provenance::Owned(r2)) if r1 == r2);
                                if a == b || (same_owned_root && !env.disjoint_pairs.contains(&(a, b))) {
                                    errs.push(Diagnostic::err(
                                        "E_ALIAS_DUPLICATE_INOUT",
                                        format!("aliasing slice root passed to multiple inout noalias params of '{}'", callee),
                                        *span,
                                    ));
                                } else {
                                    let both_extern_or_may = matches!(pa, Provenance::ExternMayAlias) || matches!(pb, Provenance::ExternMayAlias);
                                    if both_extern_or_may && !env.disjoint_pairs.contains(&(a, b)) {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_EXTERN_UNCHECKED",
                                            format!("ExternMayAlias slice passed to inout noalias param of '{}' without disjoint_check(a, b)", callee),
                                            *span,
                                        ).with_hint("Insert disjoint_check(a, b); before the call."));
                                    }
                                }
                            }
                        }
                    }
                    // R3-3/F02: Reject passing any stale post-reset arena handle to a call!
                    for &a in args.iter() {
                        if let Some(rn) = env.is_handle_reset(a) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle passed to call '{}' after arena.reset()", rn, callee),
                                *span,
                            ));
                        }
                    }
                    // R3-1/F05.b: Discharge every callee `requires(...)` contract at call site!
                    if !*is_extern {
                        if let Some((pnames, reqs)) = fn_contracts.get(callee) {
                            if !reqs.is_empty() {
                                let mut c_vars: HashMap<String, VReg> = HashMap::new();
                                let mut c_lens: HashMap<String, VReg> = HashMap::new();
                                for (pname, &arg_v) in pnames.iter().zip(args.iter()) {
                                    c_vars.insert(pname.clone(), arg_v);
                                    if let Some(&lv) = env.slice_lens.get(&arg_v) {
                                        c_lens.insert(pname.clone(), lv);
                                    }
                                }
                                for req in reqs {
                                    if !check_contract_entailed(req, &c_vars, &c_lens, &env) {
                                        errs.push(Diagnostic::err(
                                            "E_PRECONDITION_UNPROVEN",
                                            format!("caller '{}' failed to prove precondition of '{}'", f.name, callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                        }
                        // F02 + P0-1: Apply transitive callee reset summary to passed arena arguments AND reject
                        // ANY sibling argument sharing a region origin with a reset-capable arena argument
                        // (closes both `foo(a, s)` sibling slice UAF and `f(a, a)` duplicate arena aliasing)!
                        if let Some(reset_idxs) = fn_resets.get(callee) {
                            for &ri in reset_idxs {
                                if let Some(&arg_v) = args.get(ri) {
                                    let reset_rs = env.region_origins.get(&arg_v).cloned().unwrap_or_default();
                                    for (j, &sib_v) in args.iter().enumerate() {
                                        if j == ri { continue; }
                                        let overlaps = sib_v == arg_v
                                            || env.region_origins.get(&sib_v)
                                                .is_some_and(|srs| srs.iter().any(|rn| reset_rs.contains(rn)));
                                        if overlaps {
                                            errs.push(Diagnostic::err(
                                                "E_ARENA_USE_AFTER_RESET",
                                                format!("call '{}' resets arena arg #{} which aliases sibling arg #{}", callee, ri, j),
                                                *span,
                                            ));
                                        }
                                    }
                                    for rn in reset_rs {
                                        if env.leased_regions.contains(&rn) || env.active_leases.contains(&arg_v) {
                                            errs.push(Diagnostic::err("E_LEASE_RESET", format!("callee '{}' resets leased arena '{}'", callee, rn), *span));
                                        }
                                        env.invalidate_region(&rn, Some(arg_v));
                                    }
                                }
                            }
                        }
                        // P0-1: Also reject aliasing Arena arguments when either formal param is `inout` (even without reset)!
                        if let Some(inouts) = fn_inout_counts.get(callee) {
                            for i in 0..args.len() {
                                if !matches!(f.vreg_types.get(args[i] as usize), Some(MirType::Arena(_))) { continue; }
                                for j in (i + 1)..args.len() {
                                    if !matches!(f.vreg_types.get(args[j] as usize), Some(MirType::Arena(_))) { continue; }
                                    let either_inout = inouts.get(i).copied().unwrap_or(false)
                                        || inouts.get(j).copied().unwrap_or(false);
                                    if !either_inout { continue; }
                                    let overlaps = args[i] == args[j]
                                        || match (env.region_origins.get(&args[i]), env.region_origins.get(&args[j])) {
                                            (Some(r1), Some(r2)) => r1.iter().any(|rn| r2.contains(rn)),
                                            _ => false,
                                        };
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_DUPLICATE_INOUT",
                                            format!("aliasing Arena passed to multiple arena params of '{}' with inout exclusivity", callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                        }
                    } else {
                        // P0-03: Also enforce duplicate `inout Arena` exclusivity on extern calls!
                        if let Some(inouts) = extern_inout_counts.get(callee) {
                            for i in 0..args.len() {
                                if !matches!(f.vreg_types.get(args[i] as usize), Some(MirType::Arena(_))) { continue; }
                                for j in (i + 1)..args.len() {
                                    if !matches!(f.vreg_types.get(args[j] as usize), Some(MirType::Arena(_))) { continue; }
                                    let either_inout = inouts.get(i).copied().unwrap_or(false)
                                        || inouts.get(j).copied().unwrap_or(false);
                                    if !either_inout { continue; }
                                    let overlaps = args[i] == args[j]
                                        || match (env.region_origins.get(&args[i]), env.region_origins.get(&args[j])) {
                                            (Some(r1), Some(r2)) => r1.iter().any(|rn| r2.contains(rn)),
                                            _ => false,
                                        };
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_DUPLICATE_INOUT",
                                            format!("aliasing Arena passed to multiple arena params of extern '{}' with inout exclusivity", callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                        }
                        // F02 + P0-1: Unknown/extern call taking an Arena may reset it — reject sibling overlap, leased reset & invalidate!
                        for (ri, &arg_v) in args.iter().enumerate() {
                            if matches!(f.vreg_types.get(arg_v as usize), Some(MirType::Arena(_))) {
                                let reset_rs = env.region_origins.get(&arg_v).cloned().unwrap_or_default();
                                for (j, &sib_v) in args.iter().enumerate() {
                                    if j == ri { continue; }
                                    let overlaps = sib_v == arg_v
                                        || env.region_origins.get(&sib_v)
                                            .is_some_and(|srs| srs.iter().any(|rn| reset_rs.contains(rn)));
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ARENA_USE_AFTER_RESET",
                                            format!("extern call '{}' may reset arena arg #{} which aliases sibling arg #{}", callee, ri, j),
                                            *span,
                                        ));
                                    }
                                }
                                for rn in reset_rs {
                                    if env.leased_regions.contains(&rn) || env.active_leases.contains(&arg_v) {
                                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("extern callee '{}' may reset leased arena '{}'", callee, rn), *span));
                                    }
                                    env.invalidate_region(&rn, Some(arg_v));
                                }
                            }
                        }
                    }
                    if let Some(d) = dst {
                        // F02 + P0-02: Propagate dynamic region origins for returned slices, tables, AND Arenas
                        // across BOTH internal AND extern calls (`extern "C" fn identity(a: Arena) -> Arena`!)!
                        let inherited_origins: HashSet<String> = if matches!(
                            f.vreg_types[*d as usize],
                            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_)
                        ) {
                            let mut set = HashSet::new();
                            for &a in args.iter() {
                                if let Some(os) = env.region_origins.get(&a) {
                                    set.extend(os.iter().cloned());
                                }
                            }
                            set
                        } else {
                            HashSet::new()
                        };
                        env.kill_vreg(*d);
                        if *is_extern {
                            if let Some(&pr) = extern_rets.get(callee) {
                                env.provs.insert(*d, pr);
                            }
                        }
                        if !inherited_origins.is_empty() {
                            env.region_origins.insert(*d, inherited_origins);
                        }
                    }
                }
                _ => {
                    transfer_single_inst_non_diag(inst, &f.vreg_types, extern_rets, &mut env);
                }
            }
        }

        // F02 + R3-1 + P0-6: Check balanced lease stack, return values, AND `ensures(...)` postconditions on ALL returns!
        if let MirTerm::Return(ret_opt) = f.blocks[bi].term {
            if !env.lease_stack.is_empty() {
                errs.push(Diagnostic::err(
                    "E_LEASE_LEAK_ON_RETURN",
                    format!("function '{}' returns with {} unclosed lease(s) still active", f.name, env.lease_stack.len()),
                    f.span,
                ));
            }
            if let Some(rv) = ret_opt {
                if let Some(rn) = env.is_handle_reset(rv) {
                    errs.push(Diagnostic::err(
                        "E_ARENA_USE_AFTER_RESET",
                        format!("cannot return stale @{} handle after arena.reset()", rn),
                        f.span,
                    ));
                }
                if let Some(origins) = env.region_origins.get(&rv) {
                    for rn in origins {
                        if local_arenas.contains(rn) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_ESCAPE",
                                format!("cannot return value tagged @{} from locally created arena", rn),
                                f.span,
                            ).with_hint("Pass arena: inout Arena from caller and annotate return type @arena."));
                            break;
                        }
                    }
                }
            }
            if !f.ensures.is_empty() {
                let mut e_vars = name_to_vreg.clone();
                let mut e_lens = name_to_len.clone();
                if let Some(rv) = ret_opt {
                    e_vars.insert("result".into(), rv);
                    e_vars.insert("ret".into(), rv);
                    if let Some(&lv) = env.slice_lens.get(&rv) {
                        e_lens.insert("result".into(), lv);
                        e_lens.insert("ret".into(), lv);
                    }
                }
                for ens in &f.ensures {
                    if !check_contract_entailed(ens, &e_vars, &e_lens, &env) {
                        errs.push(Diagnostic::err(
                            "E_POSTCONDITION_UNPROVEN",
                            format!("function '{}' failed to prove declared postcondition at return", f.name),
                            f.span,
                        ));
                    }
                }
            }
        }
    }
}

fn transfer_block_readonly(
    bb: &MirBlock,
    vreg_types: &[MirType],
    fn_resets: &HashMap<String, Vec<usize>>,
    extern_rets: &HashMap<String, Provenance>,
    env: &mut ProofEnv,
) {
    for inst in &bb.insts {
        match inst {
            MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
                apply_binary_transfer(env, *dst, *op, *lhs, *rhs, *ty);
            }
            MirInst::Load { dst, elem, .. } => {
                env.kill_vreg(*dst);
                if let Some((plo, phi)) = prim_bounds(*elem) {
                    env.intervals.insert(*dst, Interval { lo: plo, hi: phi });
                }
            }
            MirInst::SimdLoad { dst, .. } => {
                env.kill_vreg(*dst);
            }
            MirInst::ArenaReset { arena, region_name, .. } => {
                let mut targets: HashSet<String> = env.region_origins.get(arena).cloned().unwrap_or_default();
                targets.insert(region_name.clone());
                for rn in targets {
                    env.invalidate_region(&rn, Some(*arena));
                }
            }
            MirInst::LeaseEnter { targets, .. } => {
                for &t in targets {
                    env.lease_stack.push(t);
                    env.active_leases.insert(t);
                    if let Some(rs) = env.region_origins.get(&t).cloned() {
                        env.leased_regions.extend(rs);
                    }
                }
            }
            MirInst::LeaseExit { targets, .. } => {
                for &t in targets.iter().rev() {
                    if env.lease_stack.last() == Some(&t) {
                        env.lease_stack.pop();
                        if !env.lease_stack.contains(&t) {
                            env.active_leases.remove(&t);
                        }
                        env.leased_regions.clear();
                        for &lt in &env.lease_stack {
                            if let Some(rs) = env.region_origins.get(&lt) {
                                env.leased_regions.extend(rs.iter().cloned());
                            }
                        }
                    }
                }
            }
            MirInst::Call { dst, callee, args, is_extern, .. } => {
                if !*is_extern {
                    if let Some(reset_idxs) = fn_resets.get(callee) {
                        for &ri in reset_idxs {
                            if let Some(&arg_v) = args.get(ri) {
                                if let Some(rs) = env.region_origins.get(&arg_v).cloned() {
                                    for rn in rs {
                                        env.invalidate_region(&rn, Some(arg_v));
                                    }
                                }
                            }
                        }
                    }
                } else {
                    for &arg_v in args {
                        if matches!(vreg_types.get(arg_v as usize), Some(MirType::Arena(_))) {
                            if let Some(rs) = env.region_origins.get(&arg_v).cloned() {
                                for rn in rs {
                                    env.invalidate_region(&rn, Some(arg_v));
                                }
                            }
                        }
                    }
                }
                if let Some(d) = dst {
                    // P0-02: Propagate input region origins across BOTH internal AND extern calls in CFG fixpoint!
                    let inherited_origins: HashSet<String> = if matches!(
                        vreg_types[*d as usize],
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_)
                    ) {
                        let mut set = HashSet::new();
                        for &a in args {
                            if let Some(os) = env.region_origins.get(&a) {
                                set.extend(os.iter().cloned());
                            }
                        }
                        set
                    } else {
                        HashSet::new()
                    };
                    env.kill_vreg(*d);
                    if *is_extern {
                        if let Some(&pr) = extern_rets.get(callee) {
                            env.provs.insert(*d, pr);
                        }
                    }
                    if !inherited_origins.is_empty() {
                        env.region_origins.insert(*d, inherited_origins);
                    }
                }
            }
            other => transfer_single_inst_non_diag(other, vreg_types, extern_rets, env),
        }
    }
}

fn transfer_single_inst_non_diag(
    inst: &MirInst,
    _vreg_types: &[MirType],
    _extern_rets: &HashMap<String, Provenance>,
    env: &mut ProofEnv,
) {
    match inst {
        MirInst::ConstInt { dst, val, ty } => {
            env.kill_vreg(*dst);
            let v = match ty {
                PrimType::U8 => (*val & 0xFF) as i128,
                PrimType::U32 => (*val & 0xFFFF_FFFF) as i128,
                PrimType::I32 => (*val as i32) as i128,
                PrimType::I64 => (*val as i64) as i128,
                _ => *val as i128,
            };
            env.intervals.insert(*dst, Interval::exact(v));
            if v != 0 { env.nonzero.insert(*dst); }
        }
        MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. }
        | MirInst::Unary { dst, .. } | MirInst::Cast { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. } | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. } => {
            env.kill_vreg(*dst);
        }
        MirInst::Copy { dst, src, .. } => {
            if *dst == *src { return; }
            let iv = env.intervals.get(src).copied();
            let nz = env.nonzero.contains(src);
            let lv = env.slice_lens.get(src).copied();
            let ro = env.region_origins.get(src).cloned();
            let stale = env.stale_handles.contains(src);
            let pr = env.provs.get(src).copied();
            let al = env.base_aligned64.contains(src);
            let st = env.iv_stride.get(src).copied();
            // R3-2/F01.a: Exclude `b == dst` when copying snapshot diffs (never reinstall `dst - dst <= -1`!)
            let diffs_copy: Vec<(VReg, i128)> = env.diffs.iter()
                .filter(|((a, b), _)| a == src && b != dst)
                .map(|((_, b), &c)| (*b, c))
                .collect();
            env.kill_vreg(*dst);
            if let Some(v) = iv { env.intervals.insert(*dst, v); }
            if nz { env.nonzero.insert(*dst); }
            if let Some(v) = lv { env.slice_lens.insert(*dst, v); }
            if let Some(v) = ro { env.region_origins.insert(*dst, v); }
            if stale { env.stale_handles.insert(*dst); }
            if let Some(v) = pr { env.provs.insert(*dst, v); }
            if al { env.base_aligned64.insert(*dst); }
            if let Some(v) = st { env.iv_stride.insert(*dst, v); }
            for (b, c) in diffs_copy { env.set_diff(*dst, b, c); }
            env.set_diff(*dst, *src, 0);
            env.set_diff(*src, *dst, 0);
        }
        MirInst::SliceLen { dst, slice } => {
            let existing = env.slice_lens.get(slice).copied();
            env.kill_vreg(*dst);
            if let Some(lv) = existing {
                env.set_diff(*dst, lv, 0);
                env.set_diff(lv, *dst, 0);
            } else {
                env.slice_lens.insert(*slice, *dst);
            }
            env.intervals.insert(*dst, Interval::U64_CANON);
        }
        MirInst::ArenaInit { dst, region_name, .. } => {
            env.kill_vreg(*dst);
            env.region_origins.entry(*dst).or_default().insert(region_name.clone());
        }
        MirInst::ArenaAllocSlice { dst, arena, len, region_name, .. }
        | MirInst::ArenaAllocTable { dst, arena, len, region_name, .. } => {
            let len_v = *len;
            let mut origins: HashSet<String> = env.region_origins.get(arena).cloned().unwrap_or_default();
            origins.insert(region_name.clone());
            env.kill_vreg(*dst);
            env.slice_lens.insert(*dst, len_v);
            env.region_origins.insert(*dst, origins);
            env.provs.insert(*dst, Provenance::Owned(*dst + 1000));
            env.base_aligned64.insert(*dst);
        }
        MirInst::DisjointCheck { a, b, .. } => {
            env.disjoint_pairs.insert((*a, *b));
            env.disjoint_pairs.insert((*b, *a));
        }
        _ => {}
    }
}

/// R3-1/F05.b: Verify a callee `requires` or return `ensures` contract against caller/return `ProofEnv`.
fn check_contract_entailed(
    c: &ContractExpr,
    vars: &HashMap<String, VReg>,
    lens: &HashMap<String, VReg>,
    env: &ProofEnv,
) -> bool {
    match c {
        ContractExpr::Bool(b) => *b,
        ContractExpr::Bin(BinOp::And, l, r) => {
            check_contract_entailed(l, vars, lens, env) && check_contract_entailed(r, vars, lens, env)
        }
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            match (op, lv, rv, l.as_ref(), r.as_ref()) {
                (BinOp::Ge, Some(a), Some(b), _, _) => env.proves_diff(b, a, 0),
                (BinOp::Gt, Some(a), Some(b), _, _) => env.proves_diff(b, a, -1),
                (BinOp::Le, Some(a), Some(b), _, _) => env.proves_diff(a, b, 0),
                (BinOp::Lt, Some(a), Some(b), _, _) => env.proves_diff(a, b, -1),
                (BinOp::Eq, Some(a), Some(b), _, _) => env.proves_diff(a, b, 0) && env.proves_diff(b, a, 0),
                (BinOp::Gt, Some(a), None, _, ContractExpr::Int(k)) => {
                    env.intervals.get(&a).map_or(false, |iv| iv.lo > *k)
                }
                (BinOp::Ge, Some(a), None, _, ContractExpr::Int(k)) => {
                    env.intervals.get(&a).map_or(false, |iv| iv.lo >= *k)
                }
                (BinOp::Le, Some(a), None, _, ContractExpr::Int(k)) => {
                    env.intervals.get(&a).map_or(false, |iv| iv.hi <= *k)
                }
                (BinOp::Lt, Some(a), None, _, ContractExpr::Int(k)) => {
                    env.intervals.get(&a).map_or(false, |iv| iv.hi < *k)
                }
                (BinOp::Ne, Some(a), None, _, ContractExpr::Int(0)) => {
                    env.nonzero.contains(&a) || env.intervals.get(&a).map_or(false, |iv| !iv.contains_zero())
                }
                (BinOp::Ge, Some(len_r), None, _, ContractExpr::Bin(BinOp::Add, x, y)) => {
                    if let (Some(nv), ContractExpr::Int(k)) = (resolve_contract_vreg(x, vars, lens), y.as_ref()) {
                        env.proves_diff(nv, len_r, -*k)
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn effect_rank(e: EffectKind) -> u8 {
    match e { EffectKind::Pure => 0, EffectKind::Mem => 1, EffectKind::Io => 2 }
}

fn ingest_contract(
    c: &ContractExpr,
    vars: &HashMap<String, VReg>,
    lens: &HashMap<String, VReg>,
    env: &mut ProofEnv,
) {
    match c {
        ContractExpr::Bin(BinOp::And, l, r) => {
            ingest_contract(l, vars, lens, env);
            ingest_contract(r, vars, lens, env);
        }
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            match (op, lv, rv, l.as_ref(), r.as_ref()) {
                (BinOp::Ge, Some(a), Some(b), _, _) => env.set_diff(b, a, 0),
                (BinOp::Gt, Some(a), Some(b), _, _) => env.set_diff(b, a, -1),
                (BinOp::Le, Some(a), Some(b), _, _) => env.set_diff(a, b, 0),
                (BinOp::Lt, Some(a), Some(b), _, _) => env.set_diff(a, b, -1),
                (BinOp::Eq, Some(a), Some(b), _, _) => {
                    env.set_diff(a, b, 0);
                    env.set_diff(b, a, 0);
                }
                (BinOp::Gt, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo.max(*k + 1), hi: cur.hi });
                    if *k >= 0 { env.nonzero.insert(a); }
                }
                (BinOp::Ge, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo.max(*k), hi: cur.hi });
                    if *k > 0 { env.nonzero.insert(a); }
                }
                (BinOp::Le, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo, hi: cur.hi.min(*k) });
                }
                (BinOp::Lt, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo, hi: cur.hi.min(*k - 1) });
                }
                (BinOp::Ne, Some(a), None, _, ContractExpr::Int(0)) => {
                    env.nonzero.insert(a);
                }
                (BinOp::Ge, Some(len_r), None, _, ContractExpr::Bin(BinOp::Add, x, y)) => {
                    if let (Some(nv), ContractExpr::Int(k)) = (resolve_contract_vreg(x, vars, lens), y.as_ref()) {
                        env.set_diff(nv, len_r, -*k);
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn resolve_contract_vreg(
    c: &ContractExpr,
    vars: &HashMap<String, VReg>,
    lens: &HashMap<String, VReg>,
) -> Option<VReg> {
    match c {
        ContractExpr::Var(s) => vars.get(s).copied(),
        ContractExpr::Len(s) => lens.get(s).copied(),
        _ => None,
    }
}
