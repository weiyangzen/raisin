// SPDX-License-Identifier: Apache-2.0
//! Cycle 2 Zero-HashMap Flat-Vec Mid-End Optimizer (`H2.4`):
//! Replaces all per-block `HashMap`/`HashSet` with dense `VReg`-indexed `Vec` tables,
//! adds dead-copy folding, power-of-two strength reduction, and single-pass flat-bitset DCE.

use raisin_core::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O2,
    O3,
}

#[derive(Debug, Clone, Default)]
pub struct OptStats {
    pub const_folded: usize,
    pub strength_reduced: usize,
    pub copies_propagated: usize,
    pub dce_removed: usize,
    pub vectorizable_loops: usize,
    pub elapsed_us: u64,
}

pub fn optimize_module(module: &mut MirModule, level: OptLevel) -> OptStats {
    let t0 = std::time::Instant::now();
    let mut stats = OptStats::default();
    if level == OptLevel::O0 {
        stats.elapsed_us = t0.elapsed().as_micros() as u64;
        return stats;
    }
    for f in &mut module.funcs {
        optimize_fn(f, level, &mut stats);
    }
    stats.elapsed_us = t0.elapsed().as_micros() as u64;
    stats
}

fn optimize_fn(f: &mut MirFn, _level: OptLevel, stats: &mut OptStats) {
    // Pre-compute dense `is_named` table indexed by VReg (zero HashMap lookups in inner loop!)
    let mut nregs = f.vreg_types.len();
    let mut is_named = vec![false; nregs];
    for &r in f.vreg_names.keys() {
        if (r as usize) < nregs {
            is_named[r as usize] = true;
        }
    }

    // Dense per-block constant & copy tables (reused across blocks with O(touched) clear!)
    let mut const_ints: Vec<Option<(PrimType, u64)>> = vec![None; nregs];
    let mut copy_map: Vec<Option<VReg>> = vec![None; nregs];
    let mut touched: Vec<usize> = Vec::with_capacity(64);

    // Pass 1 + 2 fused: Constant folding + copy prop + algebraic & strength reduction in ONE pass!
    for bb in &mut f.blocks {
        for &idx in &touched {
            if idx < const_ints.len() { const_ints[idx] = None; }
            if idx < copy_map.len() { copy_map[idx] = None; }
        }
        touched.clear();

        let mut out = Vec::with_capacity(bb.insts.len());
        for mut inst in bb.insts.drain(..) {
            // Propagate pure single-block temp copies
            match &mut inst {
                MirInst::Binary { lhs, rhs, .. } => {
                    if let Some(c) = copy_map.get(*lhs as usize).and_then(|&x| x) { *lhs = c; stats.copies_propagated += 1; }
                    if let Some(c) = copy_map.get(*rhs as usize).and_then(|&x| x) { *rhs = c; stats.copies_propagated += 1; }
                }
                MirInst::Unary { src, .. } | MirInst::Cast { src, .. } => {
                    if let Some(c) = copy_map.get(*src as usize).and_then(|&x| x) { *src = c; stats.copies_propagated += 1; }
                }
                MirInst::Copy { src, .. } => {
                    if let Some(c) = copy_map.get(*src as usize).and_then(|&x| x) { *src = c; stats.copies_propagated += 1; }
                }
                MirInst::Store { val, .. } => {
                    if let Some(c) = copy_map.get(*val as usize).and_then(|&x| x) { *val = c; stats.copies_propagated += 1; }
                }
                MirInst::Crc32c { acc, val, .. } => {
                    if let Some(c) = copy_map.get(*acc as usize).and_then(|&x| x) { *acc = c; stats.copies_propagated += 1; }
                    if let Some(c) = copy_map.get(*val as usize).and_then(|&x| x) { *val = c; stats.copies_propagated += 1; }
                }
                _ => {}
            }

            // F42: Kill any copy_map entry whose source is redefined by `inst`!
            if let Some(def_r) = opt_inst_dst(&inst) {
                let di = def_r as usize;
                if di < const_ints.len() { const_ints[di] = None; }
                if di < copy_map.len() { copy_map[di] = None; }
                for &ti in &touched {
                    if copy_map.get(ti).copied().flatten() == Some(def_r) {
                        copy_map[ti] = None;
                    }
                }
            }

            match inst {
                MirInst::ConstInt { dst, ty, val } => {
                    let di = dst as usize;
                    let norm_val = match ty {
                        PrimType::U8 => val & 0xFF,
                        PrimType::I32 | PrimType::U32 => val & 0xFFFF_FFFF,
                        _ => val,
                    };
                    const_ints[di] = Some((ty, norm_val));
                    copy_map[di] = None;
                    touched.push(di);
                    out.push(MirInst::ConstInt { dst, ty, val: norm_val });
                }
                MirInst::Copy { dst, src, ty } => {
                    let di = dst as usize;
                    let si = src as usize;
                    const_ints[di] = const_ints[si];
                    if !is_named[di] && !is_named[si] {
                        copy_map[di] = Some(src);
                    } else {
                        copy_map[di] = None;
                    }
                    touched.push(di);
                    out.push(MirInst::Copy { dst, src, ty });
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);

                    let lc = const_ints.get(lhs as usize).and_then(|&x| x);
                    let rc = const_ints.get(rhs as usize).and_then(|&x| x);

                    if let (Some((_, lv)), Some((_, rv))) = (lc, rc) {
                        if let Some(folded) = fold_int_bin(op, lv, rv, ty) {
                            const_ints[di] = Some((ty, folded));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty, val: folded });
                            continue;
                        }
                    } else if let Some((_, raw_rv)) = rc {
                        // F03: Normalize constant to operation width before algebraic strength-reduction!
                        let (rv, bit_w) = match ty {
                            PrimType::U8 => (raw_rv & 0xFF, 8u32),
                            PrimType::I32 | PrimType::U32 => (raw_rv & 0xFFFF_FFFF, 32u32),
                            _ => (raw_rv, 64u32),
                        };
                        match op {
                            BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::BitOr | BinOp::BitXor if rv == 0 => {
                                stats.strength_reduced += 1;
                                if !is_named[di] && !is_named[lhs as usize] { copy_map[di] = Some(lhs); }
                                out.push(MirInst::Copy { dst, src: lhs, ty: MirType::Prim(ty) });
                                continue;
                            }
                            BinOp::Mul | BinOp::MulWrap if rv == 0 => {
                                const_ints[di] = Some((ty, 0));
                                stats.strength_reduced += 1;
                                out.push(MirInst::ConstInt { dst, ty, val: 0 });
                                continue;
                            }
                            BinOp::Mul | BinOp::MulWrap if rv == 1 => {
                                stats.strength_reduced += 1;
                                if !is_named[di] && !is_named[lhs as usize] { copy_map[di] = Some(lhs); }
                                out.push(MirInst::Copy { dst, src: lhs, ty: MirType::Prim(ty) });
                                continue;
                            }
                            BinOp::Mul | BinOp::MulWrap if ty.is_int() && rv.is_power_of_two() && rv > 1 && rv.trailing_zeros() < bit_w => {
                                let sh = nregs as VReg; nregs += 1;
                                f.vreg_types.push(MirType::Prim(ty));
                                is_named.push(false);
                                const_ints.push(Some((ty, rv.trailing_zeros() as u64)));
                                copy_map.push(None);
                                touched.push(sh as usize);
                                stats.strength_reduced += 1;
                                out.push(MirInst::ConstInt { dst: sh, ty, val: rv.trailing_zeros() as u64 });
                                out.push(MirInst::Binary { dst, op: BinOp::Shl, lhs, rhs: sh, ty, no_overflow_proven });
                                continue;
                            }
                            BinOp::Div if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 && rv.trailing_zeros() < bit_w => {
                                let sh = nregs as VReg; nregs += 1;
                                f.vreg_types.push(MirType::Prim(ty));
                                is_named.push(false);
                                const_ints.push(Some((ty, rv.trailing_zeros() as u64)));
                                copy_map.push(None);
                                touched.push(sh as usize);
                                stats.strength_reduced += 1;
                                out.push(MirInst::ConstInt { dst: sh, ty, val: rv.trailing_zeros() as u64 });
                                out.push(MirInst::Binary { dst, op: BinOp::Shr, lhs, rhs: sh, ty, no_overflow_proven: true });
                                continue;
                            }
                            BinOp::Rem if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 && rv.trailing_zeros() < bit_w => {
                                let mk = nregs as VReg; nregs += 1;
                                f.vreg_types.push(MirType::Prim(ty));
                                is_named.push(false);
                                const_ints.push(Some((ty, rv - 1)));
                                copy_map.push(None);
                                touched.push(mk as usize);
                                stats.strength_reduced += 1;
                                out.push(MirInst::ConstInt { dst: mk, ty, val: rv - 1 });
                                out.push(MirInst::Binary { dst, op: BinOp::BitAnd, lhs, rhs: mk, ty, no_overflow_proven: true });
                                continue;
                            }
                            _ => {}
                        }
                    } else if op == BinOp::BitXor && lhs == rhs {
                        const_ints[di] = Some((ty, 0));
                        stats.const_folded += 1;
                        out.push(MirInst::ConstInt { dst, ty, val: 0 });
                        continue;
                    }
                    out.push(MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven });
                }
                MirInst::LoopHint { .. } => {
                    stats.vectorizable_loops += 1;
                    out.push(inst);
                }
                other => out.push(other),
            }
        }
        bb.insts = out;
        // Also propagate copy into block terminator
        match &mut bb.term {
            MirTerm::Branch { cond, .. } => {
                if let Some(c) = copy_map.get(*cond as usize).and_then(|&x| x) { *cond = c; }
            }
            MirTerm::Return(Some(r)) => {
                if let Some(c) = copy_map.get(*r as usize).and_then(|&x| x) { *r = c; }
            }
            _ => {}
        }
    }

    // Pass 2.5 (Cycle 3 H3.1, 63a #1 compliant): Safe Single-Def MIR Copy-Coalescing.
    // Rewrites consecutive `Inst(dst=t); Copy(dst=x, src=t)` -> `Inst(dst=x)` ONLY when:
    //   1. `def_count[t] == 1 && use_count[t] == 1` across ALL instructions & terminators (no orphaned `t`!)
    //   2. `!is_named[t] && t != x && same scalar PrimType` (never elides Slice/MutSlice/Table len_slot copies!)
    //   3. Preserves trailing `Copy` into multi-def target inside `if/else` diamond arms (so 2-arm CMOV sees it!)
    //   4. `x` is not read as `rhs` of `Binary` or operand of `Load`/`Cast`/`Const` when coalescing in-place.
    coalesce_single_def_copies(f, nregs, &is_named, stats);

    // Pass 3: Zero-HashSet Flat `Vec<bool>` Dead Code Elimination (F42: Pure ∧ Total only — never DCE trapping Div/Rem!)
    let used = collect_used_vregs_flat(f, nregs);
    for bb in &mut f.blocks {
        let before = bb.insts.len();
        bb.insts.retain(|inst| match inst {
            MirInst::ConstInt { dst, .. }
            | MirInst::ConstFloat { dst, .. }
            | MirInst::ConstBool { dst, .. }
            | MirInst::Unary { dst, .. }
            | MirInst::Cast { dst, .. }
            | MirInst::SimdBroadcast { dst, .. }
            | MirInst::SimdBin { dst, .. }
            | MirInst::SimdFma { dst, .. }
            | MirInst::SimdUnary { dst, .. }
            | MirInst::SimdReduce { dst, .. }
            | MirInst::SimdSelect { dst, .. } => used[*dst as usize],
            MirInst::SliceLen { .. } => true, // R3-9/F42: SliceLen may trap on stale arena handle; never DCE!
            MirInst::Binary { dst, op, no_overflow_proven, .. } => {
                let may_trap = matches!(op, BinOp::Div | BinOp::Rem) && !*no_overflow_proven;
                may_trap || used[*dst as usize]
            }
            MirInst::Copy { dst, .. } => used[*dst as usize] || is_named[*dst as usize],
            _ => true,
        });
        stats.dce_removed += before - bb.insts.len();
    }
}

fn opt_inst_dst(inst: &MirInst) -> Option<VReg> {
    match inst {
        MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. }
        | MirInst::Copy { dst, .. } | MirInst::Unary { dst, .. } | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. } | MirInst::SliceLen { dst, .. } | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdLoad { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. } | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. } | MirInst::Crc32c { dst, .. }
        | MirInst::ArenaInit { dst, .. } | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } => *dst,
        _ => None,
    }
}

fn fold_int_bin(op: BinOp, a: u64, b: u64, ty: PrimType) -> Option<u64> {
    if !ty.is_int() { return None; }
    let mask = match ty { PrimType::U8 => 0xFF, PrimType::I32 | PrimType::U32 => 0xFFFF_FFFF, _ => u64::MAX };
    let sm = match ty { PrimType::U8 => 7, PrimType::I32 | PrimType::U32 => 31, _ => 63 };
    let (a, b) = (a & mask, b & mask);
    let r = match op {
        BinOp::Add | BinOp::AddWrap => a.wrapping_add(b),
        BinOp::Sub | BinOp::SubWrap => a.wrapping_sub(b),
        BinOp::Mul | BinOp::MulWrap => a.wrapping_mul(b),
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Shl => a.wrapping_shl((b & sm) as u32),
        BinOp::Shr => match ty {
            PrimType::I32 => ((a as i32).wrapping_shr((b & 31) as u32)) as u32 as u64,
            PrimType::I64 => ((a as i64).wrapping_shr((b & 63) as u32)) as u64,
            _ => a.wrapping_shr((b & sm) as u32),
        },
        _ => return None,
    };
    Some(r & mask)
}

fn collect_used_vregs_flat(f: &MirFn, nregs: usize) -> Vec<bool> {
    let mut u = vec![false; nregs];
    #[inline]
    fn mark(u: &mut [bool], r: VReg) {
        if (r as usize) < u.len() { u[r as usize] = true; }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
                | MirInst::SliceLen { slice: src, .. } | MirInst::SimdBroadcast { scalar: src, .. }
                | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. } => mark(&mut u, *src),
                MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
                | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => { mark(&mut u, *lhs); mark(&mut u, *rhs); }
                MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => { mark(&mut u, *base); mark(&mut u, *index); }
                MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { mark(&mut u, *base); mark(&mut u, *index); mark(&mut u, *val); }
                MirInst::SimdFma { a, b, c, .. } => { mark(&mut u, *a); mark(&mut u, *b); mark(&mut u, *c); }
                MirInst::SimdSelect { mask, a, b, .. } => { mark(&mut u, *mask); mark(&mut u, *a); mark(&mut u, *b); }
                MirInst::Crc32c { acc, val, .. } => { mark(&mut u, *acc); mark(&mut u, *val); }
                MirInst::ArenaInit { cap_bytes, .. } => mark(&mut u, *cap_bytes),
                MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { mark(&mut u, *arena); mark(&mut u, *len); }
                MirInst::ArenaReset { arena, .. } => mark(&mut u, *arena),
                MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => for &t in targets { mark(&mut u, t); },
                MirInst::Call { args, .. } => for &a in args { mark(&mut u, a); },
                MirInst::LoopHint { iv, start, end, .. } => { mark(&mut u, *iv); mark(&mut u, *start); mark(&mut u, *end); }
                MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. } => {}
            }
        }
        match bb.term {
            MirTerm::Branch { cond, .. } => mark(&mut u, cond),
            MirTerm::Return(Some(r)) => mark(&mut u, r),
            _ => {}
        }
    }
    u
}

fn count_defs_and_uses_exhaustive(f: &MirFn, nregs: usize) -> (Vec<u32>, Vec<u32>) {
    let mut defs = vec![0u32; nregs];
    let mut uses = vec![0u32; nregs];
    #[inline]
    fn inc(v: &mut [u32], r: VReg) {
        if (r as usize) < v.len() { v[r as usize] = v[r as usize].saturating_add(1); }
    }
    for p in &f.params {
        inc(&mut defs, p.vreg);
        if let Some(lv) = p.len_vreg { inc(&mut defs, lv); }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. } => inc(&mut defs, *dst),
                MirInst::Copy { dst, src, .. } | MirInst::Unary { dst, src, .. } | MirInst::Cast { dst, src, .. }
                | MirInst::SliceLen { dst, slice: src } | MirInst::SimdBroadcast { dst, scalar: src, .. }
                | MirInst::SimdUnary { dst, src, .. } | MirInst::SimdReduce { dst, src, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *src);
                }
                MirInst::Binary { dst, lhs, rhs, .. } | MirInst::SimdBin { dst, lhs, rhs, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *lhs); inc(&mut uses, *rhs);
                }
                MirInst::Load { dst, base, index, .. } | MirInst::SimdLoad { dst, base, index, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *index);
                }
                MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *index); inc(&mut uses, *val);
                }
                MirInst::SimdFma { dst, a, b, c, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *a); inc(&mut uses, *b); inc(&mut uses, *c);
                }
                MirInst::SimdSelect { dst, mask, a, b, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *mask); inc(&mut uses, *a); inc(&mut uses, *b);
                }
                MirInst::Crc32c { dst, acc, val, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *acc); inc(&mut uses, *val);
                }
                MirInst::ArenaInit { dst, cap_bytes, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *cap_bytes);
                }
                MirInst::ArenaAllocSlice { dst, arena, len, .. } | MirInst::ArenaAllocTable { dst, arena, len, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *arena); inc(&mut uses, *len);
                }
                MirInst::ArenaReset { arena, .. } => inc(&mut uses, *arena),
                MirInst::DisjointCheck { a, b, .. } => { inc(&mut uses, *a); inc(&mut uses, *b); }
                MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => {
                    for &t in targets { inc(&mut uses, t); }
                }
                MirInst::Call { dst, args, .. } => {
                    if let Some(d) = dst { inc(&mut defs, *d); }
                    for &a in args { inc(&mut uses, a); }
                }
                MirInst::LoopHint { iv, start, end, .. } => {
                    inc(&mut uses, *iv); inc(&mut uses, *start); inc(&mut uses, *end);
                }
            }
        }
        match bb.term {
            MirTerm::Branch { cond, .. } => inc(&mut uses, cond),
            MirTerm::Return(Some(r)) => inc(&mut uses, r),
            _ => {}
        }
    }
    (defs, uses)
}

fn coalesce_single_def_copies(f: &mut MirFn, nregs: usize, is_named: &[bool], stats: &mut OptStats) {
    let nb = f.blocks.len();
    let (defs, uses) = count_defs_and_uses_exhaustive(f, nregs);

    // Mark loop headers & if-diamond arms so we don't erase trailing `Copy` expected by 2-arm CMOV detector
    let mut is_loop_header = vec![false; nb];
    let mut is_branch_target = vec![false; nb];
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::LoopHint { header, .. } = *inst {
                if (header as usize) < nb { is_loop_header[header as usize] = true; }
            }
        }
        if let MirTerm::Branch { then_bb, else_bb, .. } = bb.term {
            if (then_bb as usize) < nb { is_branch_target[then_bb as usize] = true; }
            if (else_bb as usize) < nb { is_branch_target[else_bb as usize] = true; }
        }
    }

    for (bi, bb) in f.blocks.iter_mut().enumerate() {
        let is_if_arm = is_branch_target[bi]
            && matches!(bb.term, MirTerm::Goto(m) if (m as usize) < nb && !is_loop_header[m as usize]);
        if bb.insts.len() < 2 { continue; }

        let insts = std::mem::take(&mut bb.insts);
        let len = insts.len();
        let mut out: Vec<MirInst> = Vec::with_capacity(len);
        let mut it = insts.into_iter().peekable();
        let mut idx = 0usize;
        while let Some(cur) = it.next() {
            let next_copy = match it.peek() {
                Some(MirInst::Copy { dst, src, .. }) => Some((*dst, *src)),
                _ => None,
            };
            if let Some((x, t)) = next_copy {
                let ti = t as usize;
                let xi = x as usize;
                let is_last_arm_copy = is_if_arm && (idx + 2 == len) && defs[xi] > 1;
                let ok_scalar = ti < nregs && xi < nregs
                    && t != x
                    && !is_named[ti]
                    && defs[ti] == 1
                    && uses[ti] == 1
                    && !is_last_arm_copy
                    && matches!(f.vreg_types[xi], MirType::Prim(_))
                    && f.vreg_types[ti] == f.vreg_types[xi];
                if ok_scalar {
                    let rewritten = match &cur {
                        MirInst::Load { dst, base, index, elem, col, bounds, align, alias, span }
                            if *dst == t && *base != x && *index != x =>
                        {
                            Some(MirInst::Load {
                                dst: x, base: *base, index: *index, elem: *elem, col: *col,
                                bounds: *bounds, align: *align, alias: *alias, span: *span,
                            })
                        }
                        MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven }
                            if *dst == t && *rhs != x =>
                        {
                            Some(MirInst::Binary {
                                dst: x, op: *op, lhs: *lhs, rhs: *rhs, ty: *ty,
                                no_overflow_proven: *no_overflow_proven,
                            })
                        }
                        MirInst::Unary { dst, op, src, ty } if *dst == t => {
                            Some(MirInst::Unary { dst: x, op: *op, src: *src, ty: *ty })
                        }
                        MirInst::Cast { dst, src, from, to } if *dst == t && *src != x => {
                            Some(MirInst::Cast { dst: x, src: *src, from: *from, to: *to })
                        }
                        _ => None,
                    };
                    if let Some(new_inst) = rewritten {
                        let _ = it.next(); // consume Copy without cloning!
                        out.push(new_inst);
                        stats.copies_propagated += 1;
                        idx += 2;
                        continue;
                    }
                }
            }
            out.push(cur);
            idx += 1;
        }
        bb.insts = out;
    }
}
