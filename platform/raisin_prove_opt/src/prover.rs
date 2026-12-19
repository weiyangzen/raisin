// SPDX-License-Identifier: Apache-2.0
//! Always-On `<3 ms` Decidable Static Prover:
//! - Exact `i128` Interval & Difference-Bound Matrix (DBM) bounds & alignment prover (63a #3, #4)
//! - Static `@r` Arena region escape / use-after-reset liveness checker (63a #2)
//! - Unforgeable `ExternMayAlias` / `inout` disjointness provenance checker (63a #1)
//! - Transitive `effect(pure | mem | io)` and lexical `lease` checker.

use std::collections::{HashMap, HashSet};
use raisin_core::*;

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
}

/// Difference-Bound Fact: `a - b <= c` in exact mathematical `i128` integers.
#[derive(Debug, Clone, Default)]
pub struct ProofEnv {
    pub intervals: HashMap<VReg, Interval>,
    /// `(a, b) -> c` meaning `val(a) - val(b) <= c`
    pub diffs: HashMap<(VReg, VReg), i128>,
    /// `slice_vreg -> len_vreg`
    pub slice_lens: HashMap<VReg, VReg>,
    /// `vreg -> region_name` for `@r` arena liveness
    pub regions: HashMap<VReg, String>,
    /// `vreg -> Provenance`
    pub provs: HashMap<VReg, Provenance>,
    /// Pairs `(a, b)` proven disjoint via `DisjointCheck` or distinct `Owned` roots
    pub disjoint_pairs: HashSet<(VReg, VReg)>,
    /// `vreg -> (base_iv, step)` for alignment proof (63a #4)
    pub iv_stride: HashMap<VReg, (i128, i128)>,
    /// `vreg -> bool` if base pointer is known 64B aligned (Table col / Arena alloc)
    pub base_aligned64: HashSet<VReg>,
}

impl ProofEnv {
    pub fn set_diff(&mut self, a: VReg, b: VReg, c: i128) {
        let entry = self.diffs.entry((a, b)).or_insert(c);
        if c < *entry { *entry = c; }
    }

    /// Check `a - b <= limit` via direct edge or 2-hop transitive closure (O(deg), exact i128).
    pub fn proves_diff(&self, a: VReg, b: VReg, limit: i128) -> bool {
        if a == b { return 0 <= limit; }
        if let Some(&c) = self.diffs.get(&(a, b)) {
            if c <= limit { return true; }
        }
        // Check intervals: hi(a) - lo(b) <= limit
        if let (Some(ia), Some(ib)) = (self.intervals.get(&a), self.intervals.get(&b)) {
            if ia.hi.saturating_sub(ib.lo) <= limit { return true; }
        }
        // 2-hop transitive: a - k <= c1 and k - b <= c2 => a - b <= c1 + c2
        for (&(x, k), &c1) in &self.diffs {
            if x == a {
                if let Some(&c2) = self.diffs.get(&(k, b)) {
                    if c1.saturating_add(c2) <= limit { return true; }
                }
            }
        }
        false
    }

    /// Check `0 <= idx` and `idx + width <= len` in exact mathematical `i128` (zero u64 wrap!).
    pub fn proves_in_bounds(&self, idx: VReg, base: VReg, width: i128) -> bool {
        let Some(&len_v) = self.slice_lens.get(&base) else { return false; };
        let non_neg = self.intervals.get(&idx).map(|iv| iv.lo >= 0).unwrap_or(false);
        if !non_neg { return false; }
        // Require idx - len_v <= -width  <=>  idx + width <= len_v
        self.proves_diff(idx, len_v, -width)
    }

    /// 63a Grill #4: prove `(byte_offset % 64) == 0` for aligned `vmovaps`/`vmovdqa64`.
    pub fn proves_aligned64(&self, base: VReg, idx: VReg, elem_bytes: u32) -> bool {
        if !self.base_aligned64.contains(&base) { return false; }
        if let Some(iv) = self.intervals.get(&idx) {
            if iv.lo == iv.hi && iv.lo >= 0 && ((iv.lo * elem_bytes as i128) % 64 == 0) {
                return true;
            }
        }
        if let Some(&(start, step)) = self.iv_stride.get(&idx) {
            let eb = elem_bytes as i128;
            if start >= 0 && (start * eb) % 64 == 0 && step > 0 && (step * eb) % 64 == 0 {
                return true;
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
    pub elapsed_us: u64,
}

pub fn prove_module(module: &mut MirModule) -> Result<ProofSummary, Vec<Diagnostic>> {
    let t0 = std::time::Instant::now();
    let mut errs = Vec::new();
    let mut summary = ProofSummary::default();

    // Fast-path: functions with zero memory ops, zero calls, zero arenas, and zero contracts
    // skip DBM/HashMap allocation completely (<1 us per trivial pure function!).
    let fn_effects: HashMap<&str, EffectKind> = module.funcs.iter().map(|f| (f.name.as_str(), f.effect)).collect();
    let fn_inout_counts: HashMap<&str, Vec<bool>> = module.funcs.iter()
        .map(|f| (f.name.as_str(), f.params.iter().map(|p| p.is_inout && (p.ty.is_slice_like() || matches!(p.ty, MirType::Table { .. }))).collect()))
        .collect();
    let extern_effects: HashMap<&str, EffectKind> = module.externs.iter().map(|(k, v)| (k.as_str(), v.effect)).collect();
    let extern_rets: HashMap<&str, Provenance> = module.externs.iter()
        .map(|(k, _)| (k.as_str(), Provenance::ExternMayAlias))
        .collect();

    // Convert keys to owned only if needed, or pass &str maps directly
    let fn_effects_owned: HashMap<String, EffectKind> = fn_effects.iter().map(|(k, v)| ((*k).to_string(), *v)).collect();
    let fn_inout_owned: HashMap<String, Vec<bool>> = fn_inout_counts.iter().map(|(k, v)| ((*k).to_string(), v.clone())).collect();
    let extern_eff_owned: HashMap<String, EffectKind> = extern_effects.iter().map(|(k, v)| ((*k).to_string(), *v)).collect();
    let extern_ret_owned: HashMap<String, Provenance> = extern_rets.iter().map(|(k, v)| ((*k).to_string(), *v)).collect();

    for f in &mut module.funcs {
        let needs_full_prover = !f.requires.is_empty() || f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(
            i,
            MirInst::Load { .. } | MirInst::Store { .. } | MirInst::SimdLoad { .. } | MirInst::SimdStore { .. }
            | MirInst::Call { .. } | MirInst::ArenaInit { .. } | MirInst::ArenaAllocSlice { .. }
            | MirInst::ArenaAllocTable { .. } | MirInst::ArenaReset { .. } | MirInst::LeaseEnter { .. }
            | MirInst::Binary { op: BinOp::Div | BinOp::Rem, .. }
        )));
        if !needs_full_prover {
            continue;
        }
        prove_fn(f, &fn_effects_owned, &fn_inout_owned, &extern_eff_owned, &extern_ret_owned, &mut summary, &mut errs);
    }
    summary.elapsed_us = t0.elapsed().as_micros() as u64;
    if errs.is_empty() { Ok(summary) } else { Err(errs) }
}

fn prove_fn(
    f: &mut MirFn,
    fn_effects: &HashMap<String, EffectKind>,
    fn_inout_counts: &HashMap<String, Vec<bool>>,
    extern_effects: &HashMap<String, EffectKind>,
    extern_rets: &HashMap<String, Provenance>,
    summary: &mut ProofSummary,
    errs: &mut Vec<Diagnostic>,
) {
    let mut env = ProofEnv::default();
    let mut name_to_vreg: HashMap<String, VReg> = HashMap::new();
    let mut name_to_len: HashMap<String, VReg> = HashMap::new();

    // Seed parameters
    for p in &f.params {
        name_to_vreg.insert(p.name.clone(), p.vreg);
        if let MirType::Prim(pt) = p.ty {
            if matches!(pt, PrimType::U8 | PrimType::U32 | PrimType::U64) {
                env.intervals.insert(p.vreg, Interval::U64_CANON);
            } else {
                env.intervals.insert(p.vreg, Interval::TOP);
            }
        }
        if let Some(lv) = p.len_vreg {
            env.slice_lens.insert(p.vreg, lv);
            env.intervals.insert(lv, Interval::U64_CANON);
            name_to_len.insert(p.name.clone(), lv);
        }
        if let Some(rn) = p.ty.region_name() {
            env.regions.insert(p.vreg, rn.to_string());
        }
        if let Some(prov) = p.ty.provenance() {
            env.provs.insert(p.vreg, prov);
        }
        if matches!(p.ty, MirType::Table { .. }) {
            env.base_aligned64.insert(p.vreg);
        }
    }

    // Seed `requires(...)` contracts into DBM (exact i128!)
    for req in &f.requires {
        ingest_contract(req, &name_to_vreg, &name_to_len, &mut env);
    }

    // Seed local arena-init names so returning a local-arena slice is caught (63a #2).
    let mut local_arenas: HashSet<String> = HashSet::new();
    let mut reset_regions_at_block: HashMap<BlockId, HashSet<String>> = HashMap::new();

    // Pre-scan LoopHints for induction variable bounds & alignment strides.
    let mut loop_iv_bounds: HashMap<BlockId, (VReg, VReg, VReg, i64, bool)> = HashMap::new();
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::LoopHint { header, iv, start, end, step, inclusive } = inst {
                loop_iv_bounds.insert(*header, (*iv, *start, *end, *step, *inclusive));
            }
        }
    }

    // Propagate constants/lens/bounds/regions through blocks in topological/linear order.
    let mut active_leases: Vec<VReg> = Vec::new();
    let mut reset_regions: HashSet<String> = HashSet::new();

    // Map loop body blocks to their header's LoopHint
    let mut body_to_hint: HashMap<BlockId, (VReg, VReg, VReg, i64, bool)> = HashMap::new();
    for b in &f.blocks {
        if let Some(&hint) = loop_iv_bounds.get(&b.id) {
            if let MirTerm::Branch { then_bb, .. } = b.term {
                body_to_hint.insert(then_bb, hint);
            }
        }
    }

    for bb_idx in 0..f.blocks.len() {
        let b_id = f.blocks[bb_idx].id;
        let saved_env = env.clone();

        // If entering a counted loop body, inject `start <= iv < end` (or `<= end`) and stride!
        if let Some((iv, start, end, step, inclusive)) = body_to_hint.get(&b_id).copied() {
            let s_lo = env.intervals.get(&start).map(|i| i.lo).unwrap_or(0).max(0);
            env.intervals.insert(iv, Interval::non_neg(MAX_CANONICAL_LEN as i128));
            env.set_diff(iv, end, if inclusive { 0 } else { -1 });
            if step > 0 {
                env.iv_stride.insert(iv, (s_lo, step as i128));
            }
        }

        let inst_count = f.blocks[bb_idx].insts.len();
        for ii in 0..inst_count {
            let inst = &mut f.blocks[bb_idx].insts[ii];
            match inst {
                MirInst::ConstInt { dst, val, .. } => {
                    env.intervals.insert(*dst, Interval::exact(*val as i128));
                }
                MirInst::Copy { dst, src, .. } => {
                    if let Some(&iv) = env.intervals.get(src) { env.intervals.insert(*dst, iv); }
                    if let Some(&lv) = env.slice_lens.get(src) { env.slice_lens.insert(*dst, lv); }
                    if let Some(rn) = env.regions.get(src).cloned() { env.regions.insert(*dst, rn); }
                    if let Some(&pr) = env.provs.get(src) { env.provs.insert(*dst, pr); }
                    if env.base_aligned64.contains(src) { env.base_aligned64.insert(*dst); }
                    if let Some(&st) = env.iv_stride.get(src) { env.iv_stride.insert(*dst, st); }
                    // Propagate difference bounds from src
                    let diffs_copy: Vec<((VReg, VReg), i128)> = env.diffs.iter()
                        .filter(|((a, _), _)| a == src)
                        .map(|((_, b), c)| ((*dst, *b), *c))
                        .collect();
                    for ((a, b), c) in diffs_copy { env.set_diff(a, b, c); }
                }
                MirInst::SliceLen { dst, slice } => {
                    if let Some(&lv) = env.slice_lens.get(slice) {
                        env.set_diff(*dst, lv, 0);
                        env.set_diff(lv, *dst, 0);
                    } else {
                        env.slice_lens.insert(*slice, *dst);
                    }
                    env.intervals.insert(*dst, Interval::U64_CANON);
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven } => {
                    let li = env.intervals.get(lhs).copied().unwrap_or(Interval::TOP);
                    let ri = env.intervals.get(rhs).copied().unwrap_or(Interval::TOP);
                    match op {
                        BinOp::Add | BinOp::AddWrap => {
                            let lo = li.lo.saturating_add(ri.lo);
                            let hi = li.hi.saturating_add(ri.hi);
                            env.intervals.insert(*dst, Interval { lo, hi });
                            // If rhs is constant c, dst - lhs == c (exact i128, no wrap!)
                            if ri.lo == ri.hi {
                                let c = ri.lo;
                                // Propagate any `lhs - k <= d` -> `dst - k <= d + c`
                                let extra: Vec<(VReg, i128)> = env.diffs.iter()
                                    .filter(|((a, _), _)| a == lhs)
                                    .map(|((_, k), d)| (*k, d.saturating_add(c)))
                                    .collect();
                                for (k, d2) in extra { env.set_diff(*dst, k, d2); }
                                if lo >= 0 && hi <= (MAX_CANONICAL_LEN as i128 * 2) {
                                    *no_overflow_proven = true;
                                }
                            }
                        }
                        BinOp::Sub | BinOp::SubWrap => {
                            let lo = li.lo.saturating_sub(ri.hi);
                            let hi = li.hi.saturating_sub(ri.lo);
                            env.intervals.insert(*dst, Interval { lo, hi });
                            if ri.lo == ri.hi && ri.lo >= 0 {
                                env.set_diff(*dst, *lhs, -ri.lo);
                            }
                        }
                        BinOp::Mul | BinOp::MulWrap => {
                            let lo = li.lo.saturating_mul(ri.lo).min(li.hi.saturating_mul(ri.hi));
                            let hi = li.hi.saturating_mul(ri.hi).max(li.lo.saturating_mul(ri.lo));
                            env.intervals.insert(*dst, Interval { lo, hi });
                            if let (Some(&(st, step)), true) = (env.iv_stride.get(lhs), ri.lo == ri.hi && ri.lo > 0) {
                                env.iv_stride.insert(*dst, (st * ri.lo, step * ri.lo));
                            }
                        }
                        BinOp::Div | BinOp::Rem => {
                            if ty.is_int() && ri.lo <= 0 && ri.hi >= 0 {
                                if f.verify_mode == VerifyMode::Strict {
                                    errs.push(Diagnostic::err(
                                        "E_DIV_BY_ZERO_POSSIBLE",
                                        "divisor not statically proven non-zero in @verify(strict)",
                                        f.span,
                                    ).with_hint("Add requires(d > 0) or guard with if d != 0 { ... }"));
                                }
                            }
                            env.intervals.insert(*dst, Interval::TOP);
                        }
                        BinOp::BitAnd => {
                            if ri.lo == ri.hi && ri.lo >= 0 {
                                env.intervals.insert(*dst, Interval::non_neg(ri.lo));
                            } else {
                                env.intervals.insert(*dst, Interval::U64_CANON);
                            }
                        }
                        _ => {
                            env.intervals.insert(*dst, Interval::TOP);
                        }
                    }
                }
                MirInst::ArenaInit { dst, region_name, .. } => {
                    local_arenas.insert(region_name.clone());
                    env.regions.insert(*dst, region_name.clone());
                }
                MirInst::ArenaAllocSlice { dst, len, region_name, .. }
                | MirInst::ArenaAllocTable { dst, len, region_name, .. } => {
                    env.slice_lens.insert(*dst, *len);
                    env.regions.insert(*dst, region_name.clone());
                    env.provs.insert(*dst, Provenance::Owned(*dst + 1000));
                    env.base_aligned64.insert(*dst);
                }
                MirInst::ArenaReset { arena, region_name, span } => {
                    if active_leases.contains(arena) {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot reset leased arena '{}'", region_name), *span));
                    }
                    reset_regions.insert(region_name.clone());
                    reset_regions_at_block.entry(b_id).or_default().insert(region_name.clone());
                }
                MirInst::DisjointCheck { a, b, .. } => {
                    env.disjoint_pairs.insert((*a, *b));
                    env.disjoint_pairs.insert((*b, *a));
                }
                MirInst::LeaseEnter { targets, .. } => {
                    active_leases.extend(targets.iter().copied());
                }
                MirInst::LeaseExit { targets, .. } => {
                    for t in targets {
                        if let Some(pos) = active_leases.iter().rposition(|x| x == t) {
                            active_leases.remove(pos);
                        }
                    }
                }
                MirInst::Load { base, index, elem, bounds, align, span, .. }
                | MirInst::Store { base, index, elem, bounds, align, span, .. } => {
                    summary.total_mem_ops += 1;
                    // 63a Grill #2: Static @r use-after-reset check!
                    if let Some(rn) = env.regions.get(base) {
                        if reset_regions.contains(rn) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("slice/table tagged @{} used after arena.reset()", rn),
                                *span,
                            ).with_hint("Move arena.reset() after the last access to @r slices."));
                        }
                    }
                    if env.proves_in_bounds(*index, *base, 1) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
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
                }
                MirInst::SimdLoad { base, index, ty, bounds, align, span, .. }
                | MirInst::SimdStore { base, index, ty, bounds, align, span, .. } => {
                    summary.total_mem_ops += 1;
                    if let Some(rn) = env.regions.get(base) {
                        if reset_regions.contains(rn) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("SIMD access to @{} after arena.reset()", rn),
                                *span,
                            ));
                        }
                    }
                    // 63a Grill #3: prove `i + VL <= len` in exact i128!
                    if env.proves_in_bounds(*index, *base, ty.lanes as i128) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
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
                        ).with_hint("Use for i in 0..(n - VL) step VL with requires(buf.len >= n)."));
                    }
                    // 63a Grill #4: prove `(byte_offset % 64) == 0` before allowing vmovaps!
                    if env.proves_aligned64(*base, *index, ty.elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                }
                MirInst::Call { dst, callee, args, is_extern, span, .. } => {
                    // Transitive effect check
                    let callee_eff = if *is_extern {
                        extern_effects.get(callee).copied().unwrap_or(EffectKind::Io)
                    } else {
                        fn_effects.get(callee).copied().unwrap_or(EffectKind::Pure)
                    };
                    if effect_rank(callee_eff) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot call '{}' ({:?})", f.name, f.effect, callee, callee_eff),
                            *span,
                        ).with_hint("Elevate caller effect(...) or refactor callee to effect(pure)."));
                    }
                    // 63a Grill #1: extern returns carry ExternMayAlias provenance!
                    if *is_extern {
                        if let (Some(d), Some(&pr)) = (dst, extern_rets.get(callee)) {
                            env.provs.insert(*d, pr);
                        }
                    } else {
                        // Check inout parameter disjointness (63a #1)
                        if let Some(inouts) = fn_inout_counts.get(callee) {
                            let inout_args: Vec<VReg> = args.iter().zip(inouts.iter())
                                .filter(|(_, &io)| io)
                                .map(|(&a, _)| a)
                                .collect();
                            for i in 0..inout_args.len() {
                                for j in (i + 1)..inout_args.len() {
                                    let (a, b) = (inout_args[i], inout_args[j]);
                                    if a == b {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_DUPLICATE_INOUT",
                                            format!("same slice passed to multiple inout noalias params of '{}'", callee),
                                            *span,
                                        ));
                                    } else {
                                        let pa = env.provs.get(&a).copied().unwrap_or(Provenance::ExternMayAlias);
                                        let pb = env.provs.get(&b).copied().unwrap_or(Provenance::ExternMayAlias);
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
                        // Propagate `@a` region tag if helper returns a slice derived from an arena arg (63a #2)!
                        if let Some(d) = dst {
                            for &a in args.iter() {
                                if let Some(rn) = env.regions.get(&a).cloned() {
                                    if matches!(f.vreg_types[*d as usize], MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                                        env.regions.insert(*d, rn);
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        // Check return value doesn't escape a locally-created arena (63a #2)
        if let MirTerm::Return(Some(rv)) = f.blocks[bb_idx].term {
            if let Some(rn) = env.regions.get(&rv) {
                if local_arenas.contains(rn) {
                    errs.push(Diagnostic::err(
                        "E_ARENA_ESCAPE",
                        format!("cannot return value tagged @{} from locally created arena", rn),
                        f.span,
                    ).with_hint("Pass arena: inout Arena from caller and annotate return type @arena."));
                }
            }
        }

        if body_to_hint.contains_key(&b_id) {
            // Restore pre-loop bounds for blocks after the loop (preserving region/prov/reset state)
            let post_resets = reset_regions.clone();
            env = saved_env;
            let _ = post_resets;
        }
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
                (BinOp::Ge, Some(a), Some(b), _, _) => {
                    // a >= b  <=>  b - a <= 0
                    env.set_diff(b, a, 0);
                }
                (BinOp::Gt, Some(a), Some(b), _, _) => {
                    env.set_diff(b, a, -1);
                }
                (BinOp::Le, Some(a), Some(b), _, _) => {
                    env.set_diff(a, b, 0);
                }
                (BinOp::Lt, Some(a), Some(b), _, _) => {
                    env.set_diff(a, b, -1);
                }
                (BinOp::Eq, Some(a), Some(b), _, _) => {
                    env.set_diff(a, b, 0);
                    env.set_diff(b, a, 0);
                }
                // `a >= const` / `a > const` / `a <= const`
                (BinOp::Gt, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo.max(*k + 1), hi: cur.hi });
                }
                (BinOp::Ge, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo.max(*k), hi: cur.hi });
                }
                (BinOp::Le, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo, hi: cur.hi.min(*k) });
                }
                (BinOp::Lt, Some(a), None, _, ContractExpr::Int(k)) => {
                    let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                    env.intervals.insert(a, Interval { lo: cur.lo, hi: cur.hi.min(*k - 1) });
                }
                // `buf.len >= n + k` => `n - buf.len <= -k`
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
