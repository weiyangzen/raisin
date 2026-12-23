// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Cycle 2 Zero-HashMap Flat-Vec Mid-End Optimizer (`H2.4`):
//! Replaces all per-block `HashMap`/`HashSet` with dense `VReg`-indexed `Vec` tables,
//! adds dead-copy folding, power-of-two strength reduction, and single-pass flat-bitset DCE.

use std::collections::HashMap;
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
    pub inlined_calls: usize,
    pub vectorizable_loops: usize,
    pub elapsed_us: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PassConfig {
    pub const_fold: bool,
    pub copy_prop: bool,
    pub strength_reduce: bool,
    pub copy_coalesce: bool,
    pub dce: bool,
    pub inline: bool,
    pub vector_hints: bool,
}

impl PassConfig {
    pub fn for_level(level: OptLevel) -> Self {
        match level {
            OptLevel::O0 => Self {
                const_fold: false, copy_prop: false, strength_reduce: false,
                copy_coalesce: false, dce: false, inline: false, vector_hints: false,
            },
            OptLevel::O2 => Self {
                const_fold: true, copy_prop: true, strength_reduce: true,
                copy_coalesce: true, dce: true, inline: true, vector_hints: false,
            },
            OptLevel::O3 => Self {
                const_fold: true, copy_prop: true, strength_reduce: true,
                copy_coalesce: true, dce: true, inline: true, vector_hints: true,
            },
        }
    }
}

pub fn optimize_module(module: &mut MirModule, level: OptLevel) -> OptStats {
    optimize_module_with_config(module, PassConfig::for_level(level))
}

pub fn optimize_module_with_config(module: &mut MirModule, cfg: PassConfig) -> OptStats {
    let t0 = std::time::Instant::now();
    let mut stats = OptStats::default();
    if !(cfg.const_fold || cfg.copy_prop || cfg.strength_reduce || cfg.copy_coalesce || cfg.dce || cfg.inline || cfg.vector_hints) {
        stats.elapsed_us = t0.elapsed().as_micros() as u64;
        return stats;
    }
    // v0.4 (Issue #2): Precompute per-callee value-inout parameter masks so Pass 1/2/2.5
    // NEVER constant-fold, copy-prop, or single-def-coalesce across a mutating `inout` call!
    let mut fn_inout_masks: HashMap<String, Vec<bool>> = HashMap::with_capacity(module.funcs.len());
    for f in &module.funcs {
        if f.params.iter().any(|p| p.is_inout && is_value_inout_ty(&p.ty)) {
            fn_inout_masks.insert(
                f.name.clone(),
                f.params.iter().map(|p| p.is_inout && is_value_inout_ty(&p.ty)).collect(),
            );
        }
    }
    for f in &mut module.funcs {
        optimize_fn(f, &fn_inout_masks, cfg, &mut stats);
    }
    // Opt-1: MIR Small-Function Inlining (controlled by `RAISIN_NO_INLINE=1` OFAT toggle; default ON at O2/O3).
    let no_inline = std::env::var("RAISIN_NO_INLINE").ok().as_deref() == Some("1");
    if cfg.inline && !no_inline {
        let post_cfg = PassConfig { vector_hints: false, inline: false, ..cfg };
        for _round in 0..2 {
            let modified = inline_small_functions(module, &fn_inout_masks, &mut stats);
            if modified.is_empty() {
                break;
            }
            for fi in modified {
                optimize_fn(&mut module.funcs[fi], &fn_inout_masks, post_cfg, &mut stats);
            }
        }
    }
    stats.elapsed_us = t0.elapsed().as_micros() as u64;
    stats
}

pub fn run_const_fold(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { const_fold: true, ..PassConfig::for_level(OptLevel::O0) })
}

pub fn run_copy_prop(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { copy_prop: true, ..PassConfig::for_level(OptLevel::O0) })
}

pub fn run_strength_reduce(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { strength_reduce: true, ..PassConfig::for_level(OptLevel::O0) })
}

pub fn run_copy_coalesce(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { copy_coalesce: true, ..PassConfig::for_level(OptLevel::O0) })
}

pub fn run_dce(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { dce: true, ..PassConfig::for_level(OptLevel::O0) })
}

fn optimize_fn(
    f: &mut MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    cfg: PassConfig,
    stats: &mut OptStats,
) {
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

    if cfg.const_fold || cfg.copy_prop || cfg.strength_reduce || cfg.vector_hints {
    // Pass 1 + 2 fused: Constant folding + full-operand copy prop + algebraic & strength reduction!
    for bb in &mut f.blocks {
        for &idx in &touched {
            if idx < const_ints.len() { const_ints[idx] = None; }
            if idx < copy_map.len() { copy_map[idx] = None; }
        }
        touched.clear();

        let mut out = Vec::with_capacity(bb.insts.len());
        for mut inst in bb.insts.drain(..) {
            // Propagate pure single-block scalar/SIMD temp copies into ALL instruction operands!
            if cfg.copy_prop {
                #[inline]
                fn prop(r: &mut VReg, cmap: &[Option<VReg>], stats: &mut OptStats) {
                    if let Some(c) = cmap.get(*r as usize).and_then(|&x| x) {
                        *r = c;
                        stats.copies_propagated += 1;
                    }
                }
                match &mut inst {
                    MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. } => {
                        prop(lhs, &copy_map, stats);
                        prop(rhs, &copy_map, stats);
                    }
                    MirInst::Unary { src, .. } | MirInst::Cast { src, .. } | MirInst::Copy { src, .. }
                    | MirInst::SimdBroadcast { scalar: src, .. } | MirInst::SimdUnary { src, .. }
                    | MirInst::SimdReduce { src, .. } => {
                        prop(src, &copy_map, stats);
                    }
                    MirInst::Load { index, .. } | MirInst::SimdLoad { index, .. } => {
                        prop(index, &copy_map, stats);
                    }
                    MirInst::ByteLoadLe { byte_off, .. } => {
                        prop(byte_off, &copy_map, stats);
                    }
                    MirInst::Store { index, val, .. } | MirInst::SimdStore { index, val, .. } => {
                        prop(index, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::ByteStoreLe { byte_off, val, .. } => {
                        prop(byte_off, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::BitRot { val, count, .. } => {
                        prop(val, &copy_map, stats);
                        prop(count, &copy_map, stats);
                    }
                    MirInst::SimdFma { a, b, c, .. } => {
                        prop(a, &copy_map, stats);
                        prop(b, &copy_map, stats);
                        prop(c, &copy_map, stats);
                    }
                    MirInst::SimdSelect { mask, a, b, .. } => {
                        prop(mask, &copy_map, stats);
                        prop(a, &copy_map, stats);
                        prop(b, &copy_map, stats);
                    }
                    MirInst::Crc32c { acc, val, .. } => {
                        prop(acc, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::ArenaInit { cap_bytes, .. } => prop(cap_bytes, &copy_map, stats),
                    MirInst::ArenaAllocSlice { len, .. } | MirInst::ArenaAllocTable { len, .. } => prop(len, &copy_map, stats),
                    MirInst::Call { callee, args, is_extern, .. } => {
                        let mask = if !*is_extern { fn_inout_masks.get(callee.as_str()) } else { None };
                        for (idx, a) in args.iter_mut().enumerate() {
                            if mask.and_then(|m| m.get(idx).copied()).unwrap_or(false) {
                                continue; // Never copy-prop an inout argument away from its lvalue vreg!
                            }
                            prop(a, &copy_map, stats);
                        }
                    }
                    MirInst::OsCall { args, .. } => {
                        for a in args.iter_mut() { prop(a, &copy_map, stats); }
                    }
                    MirInst::SubSlice { lo, hi, .. } => {
                        prop(lo, &copy_map, stats);
                        prop(hi, &copy_map, stats);
                    }
                    MirInst::AggregateMake { fields, .. } => {
                        for fld in fields.iter_mut() { prop(fld, &copy_map, stats); }
                    }
                    MirInst::AggregateGet { agg, .. } => prop(agg, &copy_map, stats),
                    MirInst::InoutWriteBack { val, .. } => prop(val, &copy_map, stats),
                    _ => {}
                }
            }

            // F42 + v0.4 (Issue #2): Kill any const_ints / copy_map entries redefined by `inst`
            // OR mutated in-place as a value-inout argument of `MirInst::Call`!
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
            if let MirInst::Call { callee, args, is_extern, .. } = &inst {
                if !*is_extern {
                    if let Some(mask) = fn_inout_masks.get(callee.as_str()) {
                        for (idx, &a) in args.iter().enumerate() {
                            if mask.get(idx).copied().unwrap_or(false) {
                                let ai = a as usize;
                                if ai < const_ints.len() { const_ints[ai] = None; }
                                if ai < copy_map.len() { copy_map[ai] = None; }
                                for &ti in &touched {
                                    if copy_map.get(ti).copied().flatten() == Some(a) {
                                        copy_map[ti] = None;
                                    }
                                }
                            }
                        }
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
                    if cfg.copy_prop && !is_named[di] && !is_named[si] && matches!(ty, MirType::Prim(_) | MirType::Simd(_)) {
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

                    if cfg.const_fold {
                        if let (Some((_, lv)), Some((_, rv))) = (lc, rc) {
                            if let Some(folded) = fold_int_bin(op, lv, rv, ty) {
                                const_ints[di] = Some((ty, folded));
                                stats.const_folded += 1;
                                out.push(MirInst::ConstInt { dst, ty, val: folded });
                                continue;
                            }
                        } else if op == BinOp::BitXor && lhs == rhs {
                            const_ints[di] = Some((ty, 0));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty, val: 0 });
                            continue;
                        }
                    }
                    if cfg.strength_reduce {
                        if let Some((_, raw_rv)) = rc {
                            // F03: Normalize constant to operation width before algebraic strength-reduction!
                            let (rv, bit_w) = match ty {
                                PrimType::U8 => (raw_rv & 0xFF, 8u32),
                                PrimType::I32 | PrimType::U32 => (raw_rv & 0xFFFF_FFFF, 32u32),
                                _ => (raw_rv, 64u32),
                            };
                            match op {
                                BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::BitOr | BinOp::BitXor if rv == 0 => {
                                    stats.strength_reduced += 1;
                                    if cfg.copy_prop && !is_named[di] && !is_named[lhs as usize] { copy_map[di] = Some(lhs); }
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
                                    if cfg.copy_prop && !is_named[di] && !is_named[lhs as usize] { copy_map[di] = Some(lhs); }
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
                        }
                    }
                    out.push(MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven });
                }
                MirInst::BitRot { dst, val, count, is_left, is_u64 } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);
                    let ty = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                    let vc = const_ints.get(val as usize).and_then(|&x| x);
                    let kc = const_ints.get(count as usize).and_then(|&x| x);
                    if cfg.const_fold {
                        if let (Some((_, vv)), Some((_, kv))) = (vc, kc) {
                            let folded = if is_u64 {
                                if is_left { vv.rotate_left((kv & 63) as u32) } else { vv.rotate_right((kv & 63) as u32) }
                            } else {
                                let v32 = vv as u32;
                                let r32 = if is_left { v32.rotate_left((kv & 31) as u32) } else { v32.rotate_right((kv & 31) as u32) };
                                r32 as u64
                            };
                            const_ints[di] = Some((ty, folded));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty, val: folded });
                            continue;
                        }
                    }
                    if cfg.strength_reduce {
                        if let Some((_, kv)) = kc {
                            let rmask = if is_u64 { 63 } else { 31 };
                            if (kv & rmask) == 0 {
                                stats.strength_reduced += 1;
                                if cfg.copy_prop && !is_named[di] && !is_named[val as usize] { copy_map[di] = Some(val); }
                                out.push(MirInst::Copy { dst, src: val, ty: MirType::Prim(ty) });
                                continue;
                            }
                        }
                    }
                    out.push(MirInst::BitRot { dst, val, count, is_left, is_u64 });
                }
                MirInst::LoopHint { .. } => {
                    if cfg.vector_hints {
                        stats.vectorizable_loops += 1;
                    }
                    out.push(inst);
                }
                other => out.push(other),
            }
        }
        bb.insts = out;
        // Also propagate copy into block terminator
        if cfg.copy_prop {
            match &mut bb.term {
                MirTerm::Branch { cond, .. } => {
                    if let Some(c) = copy_map.get(*cond as usize).and_then(|&x| x) { *cond = c; stats.copies_propagated += 1; }
                }
                MirTerm::Return(Some(r)) => {
                    if let Some(c) = copy_map.get(*r as usize).and_then(|&x| x) { *r = c; stats.copies_propagated += 1; }
                }
                _ => {}
            }
        }
    }
    }

    // Pass 2.5: Safe Single-Def MIR Copy-Coalescing
    if cfg.copy_coalesce {
        coalesce_single_def_copies(f, fn_inout_masks, nregs, &is_named, stats);
    }

    // Pass 3: Zero-HashSet Flat `Vec<bool>` Fixpoint Dead Code Elimination (F42: Pure ∧ Total only — never DCE trapping Div/Rem or SliceLen!)
    if cfg.dce {
        loop {
            let used = collect_used_vregs_flat(f, nregs);
            let mut removed_round = 0usize;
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
                    | MirInst::SimdSelect { dst, .. }
                    | MirInst::BitRot { dst, .. } => used[*dst as usize],
                    MirInst::SliceLen { .. } | MirInst::SubSlice { .. } | MirInst::OsCall { .. }
                    | MirInst::ByteLoadLe { .. } | MirInst::ByteStoreLe { .. }
                    | MirInst::InoutWriteBack { .. } => true, // Never DCE trapping SubSlice, SliceLen, ByteLoadLe, ByteStoreLe, OsCall, or InoutWriteBack!
                    MirInst::RodataSlice { dst, len_dst, .. } => used[*dst as usize] || used[*len_dst as usize],
                    MirInst::AggregateMake { dst, .. } | MirInst::AggregateGet { dst, .. } => used[*dst as usize],
                    MirInst::Binary { dst, op, no_overflow_proven, .. } => {
                        let may_trap = matches!(op, BinOp::Div | BinOp::Rem) && !*no_overflow_proven;
                        may_trap || used[*dst as usize]
                    }
                    MirInst::Copy { dst, ty, .. } => {
                        used[*dst as usize] || !matches!(ty, MirType::Prim(_) | MirType::Simd(_))
                    }
                    _ => true,
                });
                removed_round += before - bb.insts.len();
            }
            stats.dce_removed += removed_round;
            if removed_round == 0 {
                break;
            }
        }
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
        | MirInst::ByteLoadLe { dst, .. } | MirInst::BitRot { dst, .. }
        | MirInst::ArenaInit { dst, .. } | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::RodataSlice { dst, .. } | MirInst::SubSlice { dst, .. }
        | MirInst::AggregateMake { dst, .. } | MirInst::AggregateGet { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } => *dst,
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
                MirInst::ByteLoadLe { base, byte_off, .. } => { mark(&mut u, *base); mark(&mut u, *byte_off); }
                MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { mark(&mut u, *base); mark(&mut u, *index); mark(&mut u, *val); }
                MirInst::ByteStoreLe { base, byte_off, val, .. } => { mark(&mut u, *base); mark(&mut u, *byte_off); mark(&mut u, *val); }
                MirInst::BitRot { val, count, .. } => { mark(&mut u, *val); mark(&mut u, *count); }
                MirInst::SimdFma { a, b, c, .. } => { mark(&mut u, *a); mark(&mut u, *b); mark(&mut u, *c); }
                MirInst::SimdSelect { mask, a, b, .. } => { mark(&mut u, *mask); mark(&mut u, *a); mark(&mut u, *b); }
                MirInst::Crc32c { acc, val, .. } => { mark(&mut u, *acc); mark(&mut u, *val); }
                MirInst::ArenaInit { cap_bytes, .. } => mark(&mut u, *cap_bytes),
                MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { mark(&mut u, *arena); mark(&mut u, *len); }
                MirInst::ArenaReset { arena, .. } => mark(&mut u, *arena),
                MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => for &t in targets { mark(&mut u, t); },
                MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => for &a in args { mark(&mut u, a); },
                MirInst::SubSlice { base, lo, hi, .. } => { mark(&mut u, *base); mark(&mut u, *lo); mark(&mut u, *hi); }
                MirInst::AggregateMake { fields, .. } => for &fld in fields { mark(&mut u, fld); },
                MirInst::AggregateGet { agg, .. } => mark(&mut u, *agg),
                MirInst::InoutWriteBack { param, val, .. } => { mark(&mut u, *param); mark(&mut u, *val); }
                MirInst::LoopHint { iv, start, end, .. } => { mark(&mut u, *iv); mark(&mut u, *start); mark(&mut u, *end); }
                MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. }
                | MirInst::RodataSlice { .. } => {}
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

fn count_defs_and_uses_exhaustive(
    f: &MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    nregs: usize,
) -> (Vec<u32>, Vec<u32>) {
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
                MirInst::ByteLoadLe { dst, base, byte_off, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *byte_off);
                }
                MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *index); inc(&mut uses, *val);
                }
                MirInst::ByteStoreLe { base, byte_off, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *byte_off); inc(&mut uses, *val);
                }
                MirInst::BitRot { dst, val, count, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *val); inc(&mut uses, *count);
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
                MirInst::Call { dst, callee, args, is_extern, .. } => {
                    if let Some(d) = dst { inc(&mut defs, *d); }
                    let mask = if !*is_extern { fn_inout_masks.get(callee.as_str()) } else { None };
                    for (idx, &a) in args.iter().enumerate() {
                        inc(&mut uses, a);
                        if mask.and_then(|m| m.get(idx).copied()).unwrap_or(false) {
                            inc(&mut defs, a);
                        }
                    }
                }
                MirInst::OsCall { dst, args, .. } => {
                    if let Some(d) = dst { inc(&mut defs, *d); }
                    for &a in args { inc(&mut uses, a); }
                }
                MirInst::RodataSlice { dst, len_dst, .. } => {
                    inc(&mut defs, *dst); inc(&mut defs, *len_dst);
                }
                MirInst::SubSlice { dst, len_dst, base, lo, hi, .. } => {
                    inc(&mut defs, *dst); inc(&mut defs, *len_dst);
                    inc(&mut uses, *base); inc(&mut uses, *lo); inc(&mut uses, *hi);
                }
                MirInst::AggregateMake { dst, fields, .. } => {
                    inc(&mut defs, *dst);
                    for &fld in fields { inc(&mut uses, fld); }
                }
                MirInst::AggregateGet { dst, agg, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *agg);
                }
                MirInst::InoutWriteBack { param, val, .. } => {
                    inc(&mut uses, *param); inc(&mut uses, *val);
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

fn coalesce_single_def_copies(
    f: &mut MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    nregs: usize,
    is_named: &[bool],
    stats: &mut OptStats,
) {
    let nb = f.blocks.len();
    let (defs, uses) = count_defs_and_uses_exhaustive(f, fn_inout_masks, nregs);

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
                        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span }
                            if *dst == t && *base != x && *byte_off != x =>
                        {
                            Some(MirInst::ByteLoadLe {
                                dst: x, base: *base, byte_off: *byte_off, width: *width,
                                bounds: *bounds, span: *span,
                            })
                        }
                        MirInst::BitRot { dst, val, count, is_left, is_u64 }
                            if *dst == t && *val != x && *count != x =>
                        {
                            Some(MirInst::BitRot {
                                dst: x, val: *val, count: *count, is_left: *is_left, is_u64: *is_u64,
                            })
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

// ========================================================================= //
// Opt-1: Sound Post-Prover MIR Small-Function Inlining
// ========================================================================= //

const INLINE_MAX_BLOCKS: usize = 6;
const INLINE_MAX_INSTS: usize = 64;
const INLINE_MAX_VREGS: usize = 256;
const INLINE_CALLER_INST_BUDGET: usize = 4096;
const INLINE_CALLER_MAX_BLOCKS: usize = 2048;

struct InlineCandidate {
    inst_count: usize,
    param_written: Vec<bool>,
    len_vreg_used: Vec<bool>,
    vreg_referenced: Vec<bool>,
}

fn is_inline_param_ty(ty: &MirType) -> bool {
    matches!(ty, MirType::Prim(_) | MirType::Slice { .. } | MirType::MutSlice { .. })
}

fn is_inline_ret_ty(ty: &MirType) -> bool {
    matches!(ty, MirType::Prim(_) | MirType::Slice { .. } | MirType::MutSlice { .. })
}

fn types_inline_compatible(caller_ty: &MirType, callee_ty: &MirType) -> bool {
    match (caller_ty, callee_ty) {
        (MirType::Prim(a), MirType::Prim(b)) => a == b,
        (
            MirType::Slice { elem: e1, .. } | MirType::MutSlice { elem: e1, .. },
            MirType::Slice { elem: e2, .. } | MirType::MutSlice { elem: e2, .. },
        ) => e1 == e2,
        _ => false,
    }
}

fn compute_recursive_funcs(module: &MirModule, name_to_id: &HashMap<String, usize>) -> Vec<bool> {
    let n = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (fi, f) in module.funcs.iter().enumerate() {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, is_extern: false, .. } = inst {
                    if let Some(&cid) = name_to_id.get(callee) {
                        if !adj[fi].contains(&cid) {
                            adj[fi].push(cid);
                        }
                    }
                }
            }
        }
    }
    let mut is_rec = vec![false; n];
    let mut visited = vec![false; n];
    let mut stack = Vec::new();
    for start in 0..n {
        visited.fill(false);
        stack.clear();
        for &nxt in &adj[start] {
            if nxt == start {
                is_rec[start] = true;
                break;
            }
            if !visited[nxt] {
                visited[nxt] = true;
                stack.push(nxt);
            }
        }
        while !is_rec[start] {
            let Some(cur) = stack.pop() else { break; };
            for &nxt in &adj[cur] {
                if nxt == start {
                    is_rec[start] = true;
                    break;
                }
                if !visited[nxt] {
                    visited[nxt] = true;
                    stack.push(nxt);
                }
            }
        }
    }
    is_rec
}

fn analyze_inline_candidate(
    callee: &MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
) -> Option<InlineCandidate> {
    if callee.is_test || callee.expect_trap {
        return None;
    }
    let nb = callee.blocks.len();
    if nb == 0 || nb > INLINE_MAX_BLOCKS {
        return None;
    }
    let nv = callee.vreg_types.len();
    if nv > INLINE_MAX_VREGS {
        return None;
    }
    if !is_inline_ret_ty(&callee.ret_ty) {
        return None;
    }
    for p in &callee.params {
        if !is_inline_param_ty(&p.ty) {
            return None;
        }
    }

    let mut inst_count = 0usize;
    let mut written = vec![false; nv];
    let mut referenced = vec![false; nv];
    #[inline]
    fn mark_ref(referenced: &mut [bool], r: VReg) {
        if (r as usize) < referenced.len() { referenced[r as usize] = true; }
    }
    #[inline]
    fn mark_wr(written: &mut [bool], referenced: &mut [bool], r: VReg) {
        if (r as usize) < written.len() { written[r as usize] = true; }
        if (r as usize) < referenced.len() { referenced[r as usize] = true; }
    }

    for (bi, bb) in callee.blocks.iter().enumerate() {
        if bb.id != bi as BlockId {
            return None;
        }
        inst_count += bb.insts.len();
        if inst_count > INLINE_MAX_INSTS {
            return None;
        }
        for inst in &bb.insts {
            match inst {
                MirInst::ArenaInit { .. }
                | MirInst::ArenaAllocSlice { .. }
                | MirInst::ArenaAllocTable { .. }
                | MirInst::ArenaReset { .. }
                | MirInst::OsCall { .. }
                | MirInst::LeaseEnter { .. }
                | MirInst::LeaseExit { .. }
                | MirInst::LoopHint { .. }
                | MirInst::AggregateMake { .. }
                | MirInst::AggregateGet { .. } => return None,
                MirInst::InoutWriteBack { param, val, ty } => {
                    if !matches!(ty, MirType::Prim(_)) {
                        return None;
                    }
                    if !callee.params.iter().any(|p| p.vreg == *param && p.is_inout && is_value_inout_ty(&p.ty)) {
                        return None;
                    }
                    mark_ref(&mut referenced, *param);
                    mark_ref(&mut referenced, *val);
                }
                MirInst::Call { dst, callee: cname, args, is_extern, .. } => {
                    if let Some(d) = dst { mark_wr(&mut written, &mut referenced, *d); }
                    let mask = if !*is_extern { fn_inout_masks.get(cname.as_str()) } else { None };
                    for (idx, &a) in args.iter().enumerate() {
                        mark_ref(&mut referenced, a);
                        if mask.and_then(|m| m.get(idx).copied()).unwrap_or(false) {
                            mark_wr(&mut written, &mut referenced, a);
                        }
                    }
                }
                MirInst::RodataSlice { dst, len_dst, .. } => {
                    mark_wr(&mut written, &mut referenced, *dst);
                    mark_wr(&mut written, &mut referenced, *len_dst);
                }
                MirInst::SubSlice { dst, len_dst, base, lo, hi, .. } => {
                    mark_wr(&mut written, &mut referenced, *dst);
                    mark_wr(&mut written, &mut referenced, *len_dst);
                    mark_ref(&mut referenced, *base);
                    mark_ref(&mut referenced, *lo);
                    mark_ref(&mut referenced, *hi);
                }
                other => {
                    if let Some(d) = opt_inst_dst(other) {
                        mark_wr(&mut written, &mut referenced, d);
                    }
                    visit_inst_uses(other, |r| mark_ref(&mut referenced, r));
                }
            }
        }
        // Strictly acyclic forward DAG (no loops/back-edges, no traps)
        match bb.term {
            MirTerm::Goto(t) => {
                if (t as usize) <= bi || (t as usize) >= nb { return None; }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                if (then_bb as usize) <= bi || (then_bb as usize) >= nb { return None; }
                if (else_bb as usize) <= bi || (else_bb as usize) >= nb { return None; }
                mark_ref(&mut referenced, cond);
            }
            MirTerm::Return(r) => {
                if let Some(rv) = r { mark_ref(&mut referenced, rv); }
            }
            MirTerm::Trap(_) => return None,
        }
    }

    let param_written: Vec<bool> = callee
        .params
        .iter()
        .map(|p| written.get(p.vreg as usize).copied().unwrap_or(true))
        .collect();
    let len_vreg_used: Vec<bool> = callee
        .params
        .iter()
        .map(|p| p.len_vreg.is_some_and(|lv| referenced.get(lv as usize).copied().unwrap_or(false)))
        .collect();

    Some(InlineCandidate {
        inst_count,
        param_written,
        len_vreg_used,
        vreg_referenced: referenced,
    })
}

fn visit_inst_uses(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. } => {}
        MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. } | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. }
        | MirInst::AggregateGet { agg: src, .. } => f(*src),
        MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => { f(*lhs); f(*rhs); }
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => { f(*base); f(*index); }
        MirInst::ByteLoadLe { base, byte_off, .. } => { f(*base); f(*byte_off); }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { f(*base); f(*index); f(*val); }
        MirInst::ByteStoreLe { base, byte_off, val, .. } => { f(*base); f(*byte_off); f(*val); }
        MirInst::BitRot { val, count, .. } => { f(*val); f(*count); }
        MirInst::SimdFma { a, b, c, .. } => { f(*a); f(*b); f(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { f(*mask); f(*a); f(*b); }
        MirInst::Crc32c { acc, val, .. } => { f(*acc); f(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => f(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { f(*arena); f(*len); }
        MirInst::ArenaReset { arena, .. } => f(*arena),
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => { for &t in targets { f(t); } }
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => { for &a in args { f(a); } }
        MirInst::SubSlice { base, lo, hi, .. } => { f(*base); f(*lo); f(*hi); }
        MirInst::AggregateMake { fields, .. } => { for &fld in fields { f(fld); } }
        MirInst::InoutWriteBack { param, val, .. } => { f(*param); f(*val); }
        MirInst::LoopHint { iv, start, end, .. } => { f(*iv); f(*start); f(*end); }
    }
}

fn remap_inlined_inst(
    inst: &MirInst,
    vmap: &[Option<VReg>],
    callee: &MirFn,
    caller_args: &[VReg],
) -> Option<MirInst> {
    let m = |r: VReg| -> VReg { vmap[r as usize].expect("inliner vreg mapped") };
    match inst {
        MirInst::ConstInt { dst, ty, val } => Some(MirInst::ConstInt { dst: m(*dst), ty: *ty, val: *val }),
        MirInst::ConstFloat { dst, ty, bits } => Some(MirInst::ConstFloat { dst: m(*dst), ty: *ty, bits: *bits }),
        MirInst::ConstBool { dst, val } => Some(MirInst::ConstBool { dst: m(*dst), val: *val }),
        MirInst::Copy { dst, src, ty } => {
            let d = m(*dst);
            let s = m(*src);
            if d == s { None } else { Some(MirInst::Copy { dst: d, src: s, ty: ty.clone() }) }
        }
        MirInst::Unary { dst, op, src, ty } => Some(MirInst::Unary { dst: m(*dst), op: *op, src: m(*src), ty: *ty }),
        MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven } => Some(MirInst::Binary {
            dst: m(*dst), op: *op, lhs: m(*lhs), rhs: m(*rhs), ty: *ty, no_overflow_proven: *no_overflow_proven,
        }),
        MirInst::Cast { dst, src, from, to } => Some(MirInst::Cast { dst: m(*dst), src: m(*src), from: *from, to: *to }),
        MirInst::SliceLen { dst, slice } => Some(MirInst::SliceLen { dst: m(*dst), slice: m(*slice) }),
        // Soundness: reset inlined NoAlias(id) to MayAlias so callee param IDs never collide with caller param IDs!
        MirInst::Load { dst, base, index, elem, col, bounds, align, span, .. } => Some(MirInst::Load {
            dst: m(*dst), base: m(*base), index: m(*index), elem: *elem, col: *col,
            bounds: *bounds, align: *align, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::Store { base, index, val, elem, col, bounds, align, span, .. } => Some(MirInst::Store {
            base: m(*base), index: m(*index), val: m(*val), elem: *elem, col: *col,
            bounds: *bounds, align: *align, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::SimdBroadcast { dst, scalar, ty } => Some(MirInst::SimdBroadcast { dst: m(*dst), scalar: m(*scalar), ty: *ty }),
        MirInst::SimdLoad { dst, base, index, col, ty, bounds, align, span, .. } => Some(MirInst::SimdLoad {
            dst: m(*dst), base: m(*base), index: m(*index), col: *col, ty: *ty,
            bounds: *bounds, align: *align, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::SimdStore { base, index, val, col, ty, bounds, align, span, .. } => Some(MirInst::SimdStore {
            base: m(*base), index: m(*index), val: m(*val), col: *col, ty: *ty,
            bounds: *bounds, align: *align, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => Some(MirInst::SimdBin {
            dst: m(*dst), op: *op, lhs: m(*lhs), rhs: m(*rhs), ty: *ty,
        }),
        MirInst::SimdFma { dst, a, b, c, ty } => Some(MirInst::SimdFma {
            dst: m(*dst), a: m(*a), b: m(*b), c: m(*c), ty: *ty,
        }),
        MirInst::SimdUnary { dst, op, src, ty } => Some(MirInst::SimdUnary { dst: m(*dst), op: *op, src: m(*src), ty: *ty }),
        MirInst::SimdReduce { dst, op, src, ty } => Some(MirInst::SimdReduce { dst: m(*dst), op: *op, src: m(*src), ty: *ty }),
        MirInst::SimdSelect { dst, mask, a, b, ty } => Some(MirInst::SimdSelect {
            dst: m(*dst), mask: m(*mask), a: m(*a), b: m(*b), ty: *ty,
        }),
        MirInst::Crc32c { dst, acc, val, is_u64 } => Some(MirInst::Crc32c {
            dst: m(*dst), acc: m(*acc), val: m(*val), is_u64: *is_u64,
        }),
        MirInst::DisjointCheck { a, b, span } => Some(MirInst::DisjointCheck { a: m(*a), b: m(*b), span: *span }),
        MirInst::Call { dst, callee: cname, args, ret_ty, is_extern, span } => Some(MirInst::Call {
            dst: dst.map(m),
            callee: cname.clone(),
            args: args.iter().map(|&a| m(a)).collect(),
            ret_ty: ret_ty.clone(),
            is_extern: *is_extern,
            span: *span,
        }),
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => Some(MirInst::RodataSlice {
            dst: m(*dst), len_dst: m(*len_dst), rodata_id: *rodata_id, len: *len,
        }),
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, is_mut, bounds, align, span, .. } => Some(MirInst::SubSlice {
            dst: m(*dst), len_dst: m(*len_dst), base: m(*base), lo: m(*lo), hi: m(*hi),
            elem: *elem, is_mut: *is_mut, bounds: *bounds, align: *align, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span } => Some(MirInst::ByteLoadLe {
            dst: m(*dst), base: m(*base), byte_off: m(*byte_off), width: *width, bounds: *bounds, span: *span,
        }),
        MirInst::ByteStoreLe { base, byte_off, val, width, bounds, span } => Some(MirInst::ByteStoreLe {
            base: m(*base), byte_off: m(*byte_off), val: m(*val), width: *width, bounds: *bounds, span: *span,
        }),
        MirInst::BitRot { dst, val, count, is_left, is_u64 } => Some(MirInst::BitRot {
            dst: m(*dst), val: m(*val), count: m(*count), is_left: *is_left, is_u64: *is_u64,
        }),
        MirInst::InoutWriteBack { param, val, ty } => {
            let pi = callee.params.iter().position(|p| p.vreg == *param)?;
            let target = caller_args[pi];
            let src_v = m(*val);
            if target == src_v {
                None
            } else {
                Some(MirInst::Copy { dst: target, src: src_v, ty: ty.clone() })
            }
        }
        // Forbidden instructions filtered out by `analyze_inline_candidate`
        MirInst::ArenaInit { .. }
        | MirInst::ArenaAllocSlice { .. }
        | MirInst::ArenaAllocTable { .. }
        | MirInst::ArenaReset { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. }
        | MirInst::OsCall { .. }
        | MirInst::AggregateMake { .. }
        | MirInst::AggregateGet { .. } => None,
    }
}

fn inline_small_functions(
    module: &mut MirModule,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    stats: &mut OptStats,
) -> Vec<usize> {
    let nfuncs = module.funcs.len();
    let mut name_to_id: HashMap<String, usize> = HashMap::with_capacity(nfuncs);
    for (i, f) in module.funcs.iter().enumerate() {
        name_to_id.insert(f.name.clone(), i);
    }
    let is_rec = compute_recursive_funcs(module, &name_to_id);
    let mut candidates: Vec<Option<InlineCandidate>> = Vec::with_capacity(nfuncs);
    for (i, f) in module.funcs.iter().enumerate() {
        if is_rec[i] {
            candidates.push(None);
        } else {
            candidates.push(analyze_inline_candidate(f, fn_inout_masks));
        }
    }
    if candidates.iter().all(|c| c.is_none()) {
        return Vec::new();
    }

    // Snapshot candidate callee MirFns so we can mutate callers cleanly without aliasing borrows!
    let mut callee_snaps: Vec<Option<MirFn>> = vec![None; nfuncs];
    for (i, c) in candidates.iter().enumerate() {
        if c.is_some() {
            callee_snaps[i] = Some(module.funcs[i].clone());
        }
    }

    let mut modified_fns = Vec::new();
    for fi in 0..nfuncs {
        let mut inlined_insts = 0usize;
        let mut did_inline_fn = false;

        let mut bi = 0usize;
        while bi < module.funcs[fi].blocks.len() {
            let has_loop_hint = module.funcs[fi].blocks[bi]
                .insts
                .iter()
                .any(|i| matches!(i, MirInst::LoopHint { .. }));

            let mut ii = 0usize;
            while ii < module.funcs[fi].blocks[bi].insts.len() {
                let call_match = match &module.funcs[fi].blocks[bi].insts[ii] {
                    MirInst::Call { dst, callee, args, is_extern: false, .. } => {
                        name_to_id.get(callee).copied().and_then(|cid| {
                            if cid == fi { return None; }
                            let cand = candidates[cid].as_ref()?;
                            let cf = callee_snaps[cid].as_ref()?;
                            if cf.fast_math != module.funcs[fi].fast_math { return None; }
                            if cf.blocks.len() > 1 && has_loop_hint { return None; }
                            if inlined_insts + cand.inst_count > INLINE_CALLER_INST_BUDGET { return None; }
                            if module.funcs[fi].blocks.len() + cf.blocks.len() + 1 > INLINE_CALLER_MAX_BLOCKS { return None; }
                            if args.len() != cf.params.len() { return None; }
                            for (ai, &ar) in args.iter().enumerate() {
                                let aty = module.funcs[fi].vreg_types.get(ar as usize)?;
                                if !types_inline_compatible(aty, &cf.params[ai].ty) {
                                    return None;
                                }
                            }
                            if let Some(d) = dst {
                                let dty = module.funcs[fi].vreg_types.get(*d as usize)?;
                                if !types_inline_compatible(dty, &cf.ret_ty) {
                                    return None;
                                }
                            }
                            Some((cid, *dst, args.clone()))
                        })
                    }
                    _ => None,
                };

                let Some((cid, call_dst, caller_args)) = call_match else {
                    ii += 1;
                    continue;
                };

                let cand = candidates[cid].as_ref().unwrap();
                let cf = callee_snaps[cid].as_ref().unwrap();
                let f = &mut module.funcs[fi];

                // Build VReg mapping for callee -> caller
                let mut vmap: Vec<Option<VReg>> = vec![None; cf.vreg_types.len()];
                let mut setup_insts: Vec<MirInst> = Vec::new();
                let single_block = cf.blocks.len() == 1;

                // Check which caller args appear uniquely in `caller_args`
                let arg_unique: Vec<bool> = (0..caller_args.len())
                    .map(|i| caller_args.iter().enumerate().all(|(j, &v)| i == j || v != caller_args[i]))
                    .collect();

                for (pi, p) in cf.params.iter().enumerate() {
                    let arg_v = caller_args[pi];
                    let direct_ok = if p.is_inout && is_value_inout_ty(&p.ty) {
                        single_block && arg_unique[pi]
                    } else {
                        !cand.param_written[pi] && arg_unique[pi]
                    };
                    if direct_ok {
                        vmap[p.vreg as usize] = Some(arg_v);
                    } else {
                        let p_new = f.vreg_types.len() as VReg;
                        f.vreg_types.push(p.ty.clone());
                        vmap[p.vreg as usize] = Some(p_new);
                        setup_insts.push(MirInst::Copy { dst: p_new, src: arg_v, ty: p.ty.clone() });
                    }
                    if let Some(lv) = p.len_vreg {
                        if cand.len_vreg_used[pi] {
                            let lv_new = f.vreg_types.len() as VReg;
                            f.vreg_types.push(MirType::Prim(PrimType::U64));
                            vmap[lv as usize] = Some(lv_new);
                            let slice_src = vmap[p.vreg as usize].unwrap();
                            setup_insts.push(MirInst::SliceLen { dst: lv_new, slice: slice_src });
                        }
                    }
                }
                for vr in 0..cf.vreg_types.len() {
                    if vmap[vr].is_none() && cand.vreg_referenced[vr] {
                        let nv = f.vreg_types.len() as VReg;
                        f.vreg_types.push(cf.vreg_types[vr].clone());
                        vmap[vr] = Some(nv);
                    }
                }

                if single_block {
                    // Single-block callee: splice directly in-place with ZERO block splitting!
                    let mut spliced = setup_insts;
                    for cinst in &cf.blocks[0].insts {
                        if let Some(ri) = remap_inlined_inst(cinst, &vmap, cf, &caller_args) {
                            spliced.push(ri);
                        }
                    }
                    if let MirTerm::Return(Some(rv)) = cf.blocks[0].term {
                        if let Some(d) = call_dst {
                            let r_mapped = vmap[rv as usize].unwrap();
                            if r_mapped != d {
                                spliced.push(MirInst::Copy { dst: d, src: r_mapped, ty: cf.ret_ty.clone() });
                            }
                        }
                    }
                    let added = spliced.len();
                    f.blocks[bi].insts.splice(ii..=ii, spliced);
                    ii += added;
                } else {
                    // Multi-block acyclic callee: split current block at `ii` -> callee blocks -> `after_bb`!
                    let suffix: Vec<MirInst> = f.blocks[bi].insts.drain(ii..).skip(1).collect();
                    let orig_term = f.blocks[bi].term.clone();
                    f.blocks[bi].insts.extend(setup_insts);

                    let callee_base_bb = f.blocks.len() as BlockId;
                    let after_bb_id = callee_base_bb + (cf.blocks.len() as BlockId);
                    f.blocks[bi].term = MirTerm::Goto(callee_base_bb);

                    for (cbi, cbb) in cf.blocks.iter().enumerate() {
                        let new_id = callee_base_bb + (cbi as BlockId);
                        let mut new_insts = Vec::with_capacity(cbb.insts.len() + 1);
                        for cinst in &cbb.insts {
                            if let Some(ri) = remap_inlined_inst(cinst, &vmap, cf, &caller_args) {
                                new_insts.push(ri);
                            }
                        }
                        let new_term = match cbb.term {
                            MirTerm::Goto(t) => MirTerm::Goto(callee_base_bb + t),
                            MirTerm::Branch { cond, then_bb, else_bb } => MirTerm::Branch {
                                cond: vmap[cond as usize].unwrap(),
                                then_bb: callee_base_bb + then_bb,
                                else_bb: callee_base_bb + else_bb,
                            },
                            MirTerm::Return(ret_opt) => {
                                if let (Some(d), Some(rv)) = (call_dst, ret_opt) {
                                    let r_mapped = vmap[rv as usize].unwrap();
                                    if r_mapped != d {
                                        new_insts.push(MirInst::Copy { dst: d, src: r_mapped, ty: cf.ret_ty.clone() });
                                    }
                                }
                                MirTerm::Goto(after_bb_id)
                            }
                            MirTerm::Trap(msg) => MirTerm::Trap(msg),
                        };
                        f.blocks.push(MirBlock { id: new_id, insts: new_insts, term: new_term });
                    }
                    f.blocks.push(MirBlock { id: after_bb_id, insts: suffix, term: orig_term });
                    inlined_insts += cand.inst_count;
                    stats.inlined_calls += 1;
                    did_inline_fn = true;
                    // Current block `bi` now ends at `Goto(callee_base_bb)`; remaining calls are in `after_bb_id`
                    // which will be visited automatically as `bi` advances!
                    break;
                }

                inlined_insts += cand.inst_count;
                stats.inlined_calls += 1;
                did_inline_fn = true;
            }
            bi += 1;
        }
        if did_inline_fn {
            modified_fns.push(fi);
        }
    }
    modified_fns
}
