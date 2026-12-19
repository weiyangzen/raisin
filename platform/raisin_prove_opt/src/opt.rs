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

            match inst {
                MirInst::ConstInt { dst, ty, val } => {
                    let di = dst as usize;
                    const_ints[di] = Some((ty, val));
                    copy_map[di] = None;
                    touched.push(di);
                    out.push(MirInst::ConstInt { dst, ty, val });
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
                    } else if let Some((_, rv)) = rc {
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
                            BinOp::Mul | BinOp::MulWrap if ty.is_int() && rv.is_power_of_two() && rv > 1 => {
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
                            BinOp::Div if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 => {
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
                            BinOp::Rem if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 => {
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

    // Pass 3: Zero-HashSet Flat `Vec<bool>` Dead Code Elimination
    let used = collect_used_vregs_flat(f, nregs);
    for bb in &mut f.blocks {
        let before = bb.insts.len();
        bb.insts.retain(|inst| match inst {
            MirInst::ConstInt { dst, .. }
            | MirInst::ConstFloat { dst, .. }
            | MirInst::ConstBool { dst, .. }
            | MirInst::Unary { dst, .. }
            | MirInst::Binary { dst, .. }
            | MirInst::Cast { dst, .. }
            | MirInst::SliceLen { dst, .. }
            | MirInst::SimdBroadcast { dst, .. }
            | MirInst::SimdBin { dst, .. }
            | MirInst::SimdFma { dst, .. }
            | MirInst::SimdUnary { dst, .. }
            | MirInst::SimdReduce { dst, .. }
            | MirInst::SimdSelect { dst, .. } => used[*dst as usize],
            MirInst::Copy { dst, .. } => used[*dst as usize] || is_named[*dst as usize],
            _ => true,
        });
        stats.dce_removed += before - bb.insts.len();
    }
}

fn fold_int_bin(op: BinOp, a: u64, b: u64, ty: PrimType) -> Option<u64> {
    if !ty.is_int() { return None; }
    let mask = match ty { PrimType::U8 => 0xFF, PrimType::I32 | PrimType::U32 => 0xFFFF_FFFF, _ => u64::MAX };
    let sm = if matches!(ty, PrimType::I32 | PrimType::U32) { 31 } else { 63 };
    let (a, b) = (a & mask, b & mask);
    let r = match op {
        BinOp::Add | BinOp::AddWrap => a.wrapping_add(b),
        BinOp::Sub | BinOp::SubWrap => a.wrapping_sub(b),
        BinOp::Mul | BinOp::MulWrap => a.wrapping_mul(b),
        BinOp::BitAnd => a & b,
        BinOp::BitOr => a | b,
        BinOp::BitXor => a ^ b,
        BinOp::Shl => a.wrapping_shl((b & sm) as u32),
        BinOp::Shr if !ty.is_signed() => a.wrapping_shr((b & sm) as u32),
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
