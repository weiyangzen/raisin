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
    pub float_folded: usize,
    pub strength_reduced: usize,
    pub copies_propagated: usize,
    pub gvn_folded: usize,
    pub local_dse_removed: usize,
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
    pub gvn: bool,
    pub local_dse: bool,
    pub dce: bool,
    pub inline: bool,
    pub vector_hints: bool,
    pub verify_each_pass: bool,
}

impl PassConfig {
    pub fn for_level(level: OptLevel) -> Self {
        let verify_each_pass = cfg!(debug_assertions);
        match level {
            OptLevel::O0 => Self {
                const_fold: false, copy_prop: false, strength_reduce: false,
                copy_coalesce: false, gvn: false, local_dse: false,
                dce: false, inline: false, vector_hints: false, verify_each_pass,
            },
            OptLevel::O2 => Self {
                const_fold: true, copy_prop: true, strength_reduce: true,
                copy_coalesce: true, gvn: true, local_dse: true,
                dce: true, inline: true, vector_hints: false, verify_each_pass,
            },
            OptLevel::O3 => Self {
                const_fold: true, copy_prop: true, strength_reduce: true,
                copy_coalesce: true, gvn: true, local_dse: true,
                dce: true, inline: true, vector_hints: true, verify_each_pass,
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
    if !(cfg.const_fold || cfg.copy_prop || cfg.strength_reduce || cfg.copy_coalesce || cfg.gvn || cfg.local_dse || cfg.dce || cfg.inline || cfg.vector_hints) {
        if cfg.verify_each_pass {
            if let Err(e) = verify_mir(module) {
                panic!("MIR verification failed at O0: {}", e);
            }
        }
        stats.elapsed_us = t0.elapsed().as_micros() as u64;
        return stats;
    }
    // v0.4 (Issue #2) + v0.10 (A4): Precompute per-callee value-inout parameter masks for BOTH
    // internal functions AND `extern fn` declarations so Pass 1/2/2.5 NEVER fold across mutating calls!
    let mut fn_inout_masks: HashMap<String, Vec<bool>> = HashMap::with_capacity(module.funcs.len() + module.externs.len());
    for f in &module.funcs {
        if f.params.iter().any(|p| p.is_inout && is_value_inout_ty(&p.ty)) {
            fn_inout_masks.insert(
                f.name.clone(),
                f.params.iter().map(|p| p.is_inout && is_value_inout_ty(&p.ty)).collect(),
            );
        }
    }
    for (ename, ext) in &module.externs {
        if ext.param_tys.iter().zip(ext.param_inouts.iter()).any(|(t, &io)| io && is_value_inout_ty(t)) {
            fn_inout_masks.insert(
                ename.clone(),
                ext.param_tys.iter().zip(ext.param_inouts.iter()).map(|(t, &io)| io && is_value_inout_ty(t)).collect(),
            );
        }
    }
    for f in &mut module.funcs {
        if cfg.copy_prop && cfg.dce {
            sroa_struct_vregs(f, &module.struct_layouts, &mut stats);
        }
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
                renumber_blocks_rpo(&mut module.funcs[fi]);
                if post_cfg.copy_prop && post_cfg.dce {
                    sroa_struct_vregs(&mut module.funcs[fi], &module.struct_layouts, &mut stats);
                }
                optimize_fn(&mut module.funcs[fi], &fn_inout_masks, post_cfg, &mut stats);
            }
        }
    }
    // Wave-27 (`PLT-031`): O3 Constant-Trip Loop Unrolling (full `<=16`, 4x for `32/48/64` non-FP loops)
    // followed by non-escaping small constant-index `Array` SROA + cleanup optimize pass!
    if cfg.vector_hints && cfg.const_fold && cfg.copy_prop && cfg.dce {
        let post_cfg = PassConfig { vector_hints: false, inline: false, ..cfg };
        for f in &mut module.funcs {
            let did_unroll = unroll_const_loops(f, &mut stats);
            let did_sroa = sroa_small_arrays(f, &fn_inout_masks, &mut stats);
            if did_unroll || did_sroa {
                renumber_blocks_rpo(f);
                optimize_fn(f, &fn_inout_masks, post_cfg, &mut stats);
                if did_unroll && sroa_small_arrays(f, &fn_inout_masks, &mut stats) {
                    optimize_fn(f, &fn_inout_masks, post_cfg, &mut stats);
                }
            }
        }
    }
    if cfg.verify_each_pass {
        if let Err(e) = verify_mir(module) {
            panic!("MIR verification failed after optimize_module_with_config: {}", e);
        }
    }
    stats.elapsed_us = t0.elapsed().as_micros() as u64;
    stats
}

pub fn run_gvn(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { gvn: true, ..PassConfig::for_level(OptLevel::O0) })
}

pub fn run_local_dse(module: &mut MirModule) -> OptStats {
    optimize_module_with_config(module, PassConfig { local_dse: true, ..PassConfig::for_level(OptLevel::O0) })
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

    // Multi-pass fixpoint (up to 2 passes): Global single-def const/slice-len prop + Pass 1/2 + Branch fold + Goto-chain merge!
    for _fix_round in 0..2 {
    nregs = f.vreg_types.len();
    if is_named.len() < nregs { is_named.resize(nregs, false); }
    let before_cf = stats.const_folded;

    // Global single-def immutable constants & constant ArenaAllocSlice lengths (survives across block boundaries!)
    let mut global_ints: Vec<Option<(PrimType, u64)>> = vec![None; nregs];
    let mut global_floats: Vec<Option<(PrimType, u64)>> = vec![None; nregs];
    let mut global_bools: Vec<Option<bool>> = vec![None; nregs];
    let mut global_slice_len: Vec<Option<u64>> = vec![None; nregs];
    if cfg.const_fold {
        let (defs, _) = count_defs_and_uses_exhaustive(f, fn_inout_masks, nregs);
        for bb in &f.blocks {
            for inst in &bb.insts {
                match *inst {
                    MirInst::ConstInt { dst, ty, val } if (dst as usize) < nregs && defs[dst as usize] == 1 => {
                        let norm = match ty {
                            PrimType::U8 => val & 0xFF,
                            PrimType::I32 | PrimType::U32 => val & 0xFFFF_FFFF,
                            _ => val,
                        };
                        global_ints[dst as usize] = Some((ty, norm));
                    }
                    MirInst::ConstFloat { dst, ty, bits } if (dst as usize) < nregs && defs[dst as usize] == 1 => {
                        global_floats[dst as usize] = Some((ty, bits));
                    }
                    MirInst::ConstBool { dst, val } if (dst as usize) < nregs && defs[dst as usize] == 1 => {
                        global_bools[dst as usize] = Some(val);
                    }
                    _ => {}
                }
            }
        }
        // Propagate single-def `Copy` chains of global constants (e.g. inlined constant arguments!)
        for _ in 0..2 {
            let mut chg = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Copy { dst, src, .. } = *inst {
                        let (di, si) = (dst as usize, src as usize);
                        if di < nregs && si < nregs && defs[di] == 1 {
                            if global_ints[di].is_none() && global_ints[si].is_some() {
                                global_ints[di] = global_ints[si];
                                chg = true;
                            }
                            if global_floats[di].is_none() && global_floats[si].is_some() {
                                global_floats[di] = global_floats[si];
                                chg = true;
                            }
                            if global_bools[di].is_none() && global_bools[si].is_some() {
                                global_bools[di] = global_bools[si];
                                chg = true;
                            }
                        }
                    }
                }
            }
            if !chg { break; }
        }
        // Seed known constant slice lengths from single-def `ArenaAllocSlice` & propagate across single-def Copies
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ArenaAllocSlice { dst, len, .. } = *inst {
                    let di = dst as usize;
                    if di < nregs && defs[di] == 1 {
                        if let Some((_, lv)) = global_ints.get(len as usize).and_then(|&x| x) {
                            global_slice_len[di] = Some(lv);
                        }
                    }
                }
            }
        }
        for _ in 0..2 {
            let mut chg = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Copy { dst, src, .. } = *inst {
                        let (di, si) = (dst as usize, src as usize);
                        if di < nregs && si < nregs && defs[di] == 1
                            && global_slice_len[di].is_none() && global_slice_len[si].is_some()
                        {
                            global_slice_len[di] = global_slice_len[si];
                            chg = true;
                        }
                    }
                }
            }
            if !chg { break; }
        }
    }

    // Dense per-block constant, copy & struct SROA tables (seeded with global constants, O(touched) restore!)
    let mut const_ints: Vec<Option<(PrimType, u64)>> = global_ints.clone();
    let mut const_floats: Vec<Option<(PrimType, u64)>> = global_floats.clone();
    let mut const_bools: Vec<Option<bool>> = global_bools.clone();
    let mut copy_map: Vec<Option<VReg>> = vec![None; nregs];
    let mut agg_fields: Vec<Option<Vec<VReg>>> = vec![None; nregs];
    let mut touched: Vec<usize> = Vec::with_capacity(64);
    let mut folded_any_branch = false;
    let mut merged_any = false;

    if cfg.const_fold || cfg.copy_prop || cfg.strength_reduce || cfg.vector_hints {
    // Pass 1 + 2 fused: Constant folding + full-operand copy prop + Struct SROA + algebraic & strength reduction!
    for bb in &mut f.blocks {
        for &idx in &touched {
            if idx < const_ints.len() { const_ints[idx] = global_ints.get(idx).copied().flatten(); }
            if idx < const_floats.len() { const_floats[idx] = global_floats.get(idx).copied().flatten(); }
            if idx < const_bools.len() { const_bools[idx] = global_bools.get(idx).copied().flatten(); }
            if idx < copy_map.len() { copy_map[idx] = None; }
            if idx < agg_fields.len() { agg_fields[idx] = None; }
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
                    MirInst::ByteLoadLe { byte_off, .. } | MirInst::ByteLoadBe { byte_off, .. } => {
                        prop(byte_off, &copy_map, stats);
                    }
                    MirInst::Store { index, val, .. } | MirInst::SimdStore { index, val, .. } => {
                        prop(index, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::ByteStoreLe { byte_off, val, .. } | MirInst::ByteStoreBe { byte_off, val, .. } => {
                        prop(byte_off, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::BitRot { val, count, .. } => {
                        prop(val, &copy_map, stats);
                        prop(count, &copy_map, stats);
                    }
                    MirInst::MulHiU64 { lhs, rhs, .. } => {
                        prop(lhs, &copy_map, stats);
                        prop(rhs, &copy_map, stats);
                    }
                    MirInst::BitCtz64 { src, .. } | MirInst::BitCast { src, .. } => {
                        prop(src, &copy_map, stats);
                    }
                    MirInst::SimdEqMaskU8 { byte_off, needle, .. } => {
                        prop(byte_off, &copy_map, stats);
                        prop(needle, &copy_map, stats);
                    }
                    MirInst::Prefetch { byte_off, .. } => {
                        prop(byte_off, &copy_map, stats);
                    }
                    MirInst::MemCopy { dst_off, src_off, len, .. } => {
                        prop(dst_off, &copy_map, stats);
                        prop(src_off, &copy_map, stats);
                        prop(len, &copy_map, stats);
                    }
                    MirInst::Sha256Compress { off, blocks, .. } => {
                        prop(off, &copy_map, stats);
                        prop(blocks, &copy_map, stats);
                    }
                    MirInst::ChaCha20Xor { counter, in_off, out_off, len, .. } => {
                        prop(counter, &copy_map, stats);
                        prop(in_off, &copy_map, stats);
                        prop(out_off, &copy_map, stats);
                        prop(len, &copy_map, stats);
                    }
                    MirInst::Poly1305Blocks { off, blocks, hibit, .. } => {
                        prop(off, &copy_map, stats);
                        prop(blocks, &copy_map, stats);
                        prop(hibit, &copy_map, stats);
                    }
                    MirInst::Crc32Slice { seed, off, len, .. } => {
                        prop(seed, &copy_map, stats);
                        prop(off, &copy_map, stats);
                        prop(len, &copy_map, stats);
                    }
                    MirInst::AeadChaCha20Poly1305 {
                        key_off, nonce_off, aad_off, aad_len, in_off, len, out_off, tag_off, ..
                    } => {
                        prop(key_off, &copy_map, stats);
                        prop(nonce_off, &copy_map, stats);
                        prop(aad_off, &copy_map, stats);
                        prop(aad_len, &copy_map, stats);
                        prop(in_off, &copy_map, stats);
                        prop(len, &copy_map, stats);
                        prop(out_off, &copy_map, stats);
                        prop(tag_off, &copy_map, stats);
                    }
                    MirInst::AesEnc { state_off, rkey_off, .. }
                    | MirInst::AesEncLast { state_off, rkey_off, .. } => {
                        prop(state_off, &copy_map, stats);
                        prop(rkey_off, &copy_map, stats);
                    }
                    MirInst::AesKeyGen { prev_off, out_off, rcon, .. } => {
                        prop(prev_off, &copy_map, stats);
                        prop(out_off, &copy_map, stats);
                        prop(rcon, &copy_map, stats);
                    }
                    MirInst::VaesEnc4 { blocks_off, rkey_off, .. } => {
                        prop(blocks_off, &copy_map, stats);
                        prop(rkey_off, &copy_map, stats);
                    }
                    MirInst::GhashMul { acc_off, h_off, .. } => {
                        prop(acc_off, &copy_map, stats);
                        prop(h_off, &copy_map, stats);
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
                    MirInst::ArenaFreeze { .. } | MirInst::ExtentPoolDestroy { .. } => {}
                    MirInst::ExtentPoolInit { max_slots, .. } => prop(max_slots, &copy_map, stats),
                    MirInst::ExtentMapRo { slot, fd, len, .. } => {
                        prop(slot, &copy_map, stats);
                        prop(fd, &copy_map, stats);
                        prop(len, &copy_map, stats);
                    }
                    MirInst::ExtentUnmap { slot, .. } => prop(slot, &copy_map, stats),
                    MirInst::ExtentSlice { slot, off, len, .. } => {
                        prop(slot, &copy_map, stats);
                        prop(off, &copy_map, stats);
                        prop(len, &copy_map, stats);
                    }
                    MirInst::ArrayInit { elems, .. } => {
                        for e in elems.iter_mut() { prop(e, &copy_map, stats); }
                    }
                    MirInst::ArrayLoad { index, .. } => prop(index, &copy_map, stats),
                    MirInst::ArrayStore { index, val, .. } => {
                        prop(index, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
                    MirInst::TableArrayLoad { row, index, .. } => {
                        prop(row, &copy_map, stats);
                        prop(index, &copy_map, stats);
                    }
                    MirInst::TableArrayStore { row, index, val, .. } => {
                        prop(row, &copy_map, stats);
                        prop(index, &copy_map, stats);
                        prop(val, &copy_map, stats);
                    }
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
                    MirInst::Atomic { buf, idx, val, desired, .. } => {
                        if let Some(b) = buf { prop(b, &copy_map, stats); }
                        if let Some(i) = idx { prop(i, &copy_map, stats); }
                        if let Some(v) = val { prop(v, &copy_map, stats); }
                        if let Some(d) = desired { prop(d, &copy_map, stats); }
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

            // F42 + v0.4 (Issue #2): Kill any const_ints / copy_map / agg_fields entries redefined by `inst`
            // OR mutated in-place as a value-inout argument of `MirInst::Call`!
            if let Some(def_r) = opt_inst_dst(&inst) {
                let di = def_r as usize;
                if di < const_ints.len() { const_ints[di] = None; }
                if di < const_floats.len() { const_floats[di] = None; }
                if di < const_bools.len() { const_bools[di] = None; }
                if di < copy_map.len() { copy_map[di] = None; }
                if di < agg_fields.len() { agg_fields[di] = None; }
                for &ti in &touched {
                    if copy_map.get(ti).copied().flatten() == Some(def_r) {
                        copy_map[ti] = None;
                    }
                    if let Some(Some(flds)) = agg_fields.get(ti) {
                        if flds.contains(&def_r) {
                            agg_fields[ti] = None;
                        }
                    }
                }
            }
            // Secondary dsts (`len_dst`) & in-place array mutations (`ArrayStore`) kill cached copies/aggregates!
            let extra_killed: Option<VReg> = match &inst {
                MirInst::ArrayStore { base, .. } => Some(*base),
                MirInst::SubSlice { len_dst, .. }
                | MirInst::RodataSlice { len_dst, .. }
                | MirInst::ExtentSlice { len_dst, .. } => Some(*len_dst),
                _ => None,
            };
            if let Some(def_r) = extra_killed {
                let di = def_r as usize;
                if di < const_ints.len() { const_ints[di] = None; }
                if di < const_floats.len() { const_floats[di] = None; }
                if di < const_bools.len() { const_bools[di] = None; }
                if di < copy_map.len() { copy_map[di] = None; }
                if di < agg_fields.len() { agg_fields[di] = None; }
                for &ti in &touched {
                    if copy_map.get(ti).copied().flatten() == Some(def_r) {
                        copy_map[ti] = None;
                    }
                    if let Some(Some(flds)) = agg_fields.get(ti) {
                        if flds.contains(&def_r) {
                            agg_fields[ti] = None;
                        }
                    }
                }
            }
            // Wave-26 (`P0-TRAP-08`): Apply `fn_inout_masks` to BOTH internal AND `extern` calls!
            if let MirInst::Call { callee, args, .. } = &inst {
                if let Some(mask) = fn_inout_masks.get(callee.as_str()) {
                    for (idx, &a) in args.iter().enumerate() {
                        if mask.get(idx).copied().unwrap_or(false) {
                            let ai = a as usize;
                            if ai < const_ints.len() { const_ints[ai] = None; }
                            if ai < const_floats.len() { const_floats[ai] = None; }
                            if ai < const_bools.len() { const_bools[ai] = None; }
                            if ai < copy_map.len() { copy_map[ai] = None; }
                            if ai < agg_fields.len() { agg_fields[ai] = None; }
                            for &ti in &touched {
                                if copy_map.get(ti).copied().flatten() == Some(a) {
                                    copy_map[ti] = None;
                                }
                                if let Some(Some(flds)) = agg_fields.get(ti) {
                                    if flds.contains(&a) {
                                        agg_fields[ti] = None;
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
                    const_floats[di] = None;
                    const_bools[di] = None;
                    copy_map[di] = None;
                    touched.push(di);
                    out.push(MirInst::ConstInt { dst, ty, val: norm_val });
                }
                MirInst::ConstFloat { dst, ty, bits } => {
                    let di = dst as usize;
                    const_ints[di] = None;
                    const_floats[di] = Some((ty, bits));
                    const_bools[di] = None;
                    copy_map[di] = None;
                    touched.push(di);
                    out.push(MirInst::ConstFloat { dst, ty, bits });
                }
                MirInst::ConstBool { dst, val } => {
                    let di = dst as usize;
                    const_ints[di] = None;
                    const_floats[di] = None;
                    const_bools[di] = Some(val);
                    copy_map[di] = None;
                    touched.push(di);
                    out.push(MirInst::ConstBool { dst, val });
                }
                MirInst::SliceLen { dst, slice } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    const_bools[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        if let Some(slen) = global_slice_len.get(slice as usize).and_then(|&x| x) {
                            const_ints[di] = Some((PrimType::U64, slen));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty: PrimType::U64, val: slen });
                            continue;
                        }
                    }
                    out.push(MirInst::SliceLen { dst, slice });
                }
                MirInst::ByteLoadLe { dst, base, byte_off, width, mut bounds, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked {
                        if let (Some(blen), Some((_, off))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(byte_off as usize).and_then(|&x| x),
                        ) {
                            if off <= blen && blen - off >= width as u64 {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span });
                }
                MirInst::ByteLoadBe { dst, base, byte_off, width, mut bounds, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked {
                        if let (Some(blen), Some((_, off))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(byte_off as usize).and_then(|&x| x),
                        ) {
                            if off <= blen && blen - off >= width as u64 {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, span });
                }
                MirInst::ByteStoreLe { base, byte_off, val, width, mut bounds, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked {
                        if let (Some(blen), Some((_, off))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(byte_off as usize).and_then(|&x| x),
                        ) {
                            if off <= blen && blen - off >= width as u64 {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::ByteStoreLe { base, byte_off, val, width, bounds, span });
                }
                MirInst::ByteStoreBe { base, byte_off, val, width, mut bounds, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked {
                        if let (Some(blen), Some((_, off))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(byte_off as usize).and_then(|&x| x),
                        ) {
                            if off <= blen && blen - off >= width as u64 {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::ByteStoreBe { base, byte_off, val, width, bounds, span });
                }
                MirInst::Load { dst, base, index, elem, col, mut bounds, align, alias, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked && col.is_none() {
                        if let (Some(blen), Some((_, idx))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(index as usize).and_then(|&x| x),
                        ) {
                            if idx < blen {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::Load { dst, base, index, elem, col, bounds, align, alias, span });
                }
                MirInst::Store { base, index, val, elem, col, mut bounds, align, alias, span } => {
                    if cfg.const_fold && bounds == BoundsProof::RuntimeChecked && col.is_none() {
                        if let (Some(blen), Some((_, idx))) = (
                            global_slice_len.get(base as usize).and_then(|&x| x),
                            const_ints.get(index as usize).and_then(|&x| x),
                        ) {
                            if idx < blen {
                                bounds = BoundsProof::StaticProven;
                            }
                        }
                    }
                    out.push(MirInst::Store { base, index, val, elem, col, bounds, align, alias, span });
                }
                MirInst::AggregateMake { dst, fields, ty } => {
                    let di = dst as usize;
                    if di < agg_fields.len() && matches!(ty, MirType::Struct(_)) {
                        agg_fields[di] = Some(fields.clone());
                        touched.push(di);
                    }
                    out.push(MirInst::AggregateMake { dst, fields, ty });
                }
                MirInst::AggregateGet { dst, agg, field_idx, ty } => {
                    let di = dst as usize;
                    if cfg.copy_prop {
                        if let Some(Some(flds)) = agg_fields.get(agg as usize) {
                            if (field_idx as usize) < flds.len() {
                                let freg = flds[field_idx as usize];
                                let fi = freg as usize;
                                const_ints[di] = const_ints.get(fi).copied().flatten();
                                const_bools[di] = const_bools.get(fi).copied().flatten();
                                if fi < agg_fields.len() { agg_fields[di] = agg_fields[fi].clone(); }
                                if dst != freg && (matches!(ty, MirType::Struct(_)) || (!is_named[di] && !is_named[fi] && matches!(ty, MirType::Prim(_) | MirType::Simd(_)))) {
                                    copy_map[di] = Some(freg);
                                } else {
                                    copy_map[di] = None;
                                }
                                touched.push(di);
                                stats.copies_propagated += 1;
                                out.push(MirInst::Copy { dst, src: freg, ty });
                                continue;
                            }
                        }
                    }
                    out.push(MirInst::AggregateGet { dst, agg, field_idx, ty });
                }
                MirInst::Copy { dst, src, ty } => {
                    let di = dst as usize;
                    let si = src as usize;
                    const_ints[di] = const_ints[si];
                    const_floats[di] = const_floats[si];
                    const_bools[di] = const_bools[si];
                    if si < agg_fields.len() { agg_fields[di] = agg_fields[si].clone(); }
                    if cfg.copy_prop && dst != src && (matches!(ty, MirType::Struct(_)) || (!is_named[di] && !is_named[si] && matches!(ty, MirType::Prim(_) | MirType::Simd(_)))) {
                        copy_map[di] = Some(src);
                    } else {
                        copy_map[di] = None;
                    }
                    touched.push(di);
                    out.push(MirInst::Copy { dst, src, ty });
                }
                MirInst::Unary { dst, op, src, ty, span } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    const_floats[di] = None;
                    const_bools[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        if op == UnaryOp::Not {
                            if let Some(bv) = const_bools.get(src as usize).and_then(|&x| x) {
                                const_bools[di] = Some(!bv);
                                stats.const_folded += 1;
                                out.push(MirInst::ConstBool { dst, val: !bv });
                                continue;
                            }
                        } else if op == UnaryOp::BitNot && ty.is_int() {
                            if let Some((_, iv)) = const_ints.get(src as usize).and_then(|&x| x) {
                                let mask = match ty { PrimType::U8 => 0xFF, PrimType::I32 | PrimType::U32 => 0xFFFF_FFFF, _ => u64::MAX };
                                let folded = (!iv) & mask;
                                const_ints[di] = Some((ty, folded));
                                stats.const_folded += 1;
                                out.push(MirInst::ConstInt { dst, ty, val: folded });
                                continue;
                            }
                        } else if op == UnaryOp::Neg && ty.is_float() {
                            if let Some((_, fb)) = const_floats.get(src as usize).and_then(|&x| x) {
                                let nbits = if ty == PrimType::F32 {
                                    (-f32::from_bits(fb as u32)).to_bits() as u64
                                } else {
                                    (-f64::from_bits(fb)).to_bits()
                                };
                                const_floats[di] = Some((ty, nbits));
                                stats.const_folded += 1;
                                stats.float_folded += 1;
                                out.push(MirInst::ConstFloat { dst, ty, bits: nbits });
                                continue;
                            }
                        }
                    }
                    out.push(MirInst::Unary { dst, op, src, ty, span });
                }
                MirInst::Cast { dst, src, from, to, span } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    const_floats[di] = None;
                    const_bools[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        if from.is_int() && to.is_int() {
                            if let Some((_, iv)) = const_ints.get(src as usize).and_then(|&x| x) {
                                let v64 = match from {
                                    PrimType::U8 => iv & 0xFF,
                                    PrimType::U32 => iv & 0xFFFF_FFFF,
                                    PrimType::I32 => (iv as u32 as i32) as i64 as u64,
                                    _ => iv,
                                };
                                let folded = match to {
                                    PrimType::U8 => v64 & 0xFF,
                                    PrimType::I32 | PrimType::U32 => v64 & 0xFFFF_FFFF,
                                    _ => v64,
                                };
                                const_ints[di] = Some((to, folded));
                                stats.const_folded += 1;
                                out.push(MirInst::ConstInt { dst, ty: to, val: folded });
                                continue;
                            }
                        } else if from.is_int() && to.is_float() {
                            if let Some((_, iv)) = const_ints.get(src as usize).and_then(|&x| x) {
                                let nbits = match (from, to) {
                                    (PrimType::U8, PrimType::F32) => ((iv & 0xFF) as f32).to_bits() as u64,
                                    (PrimType::U8, PrimType::F64) => ((iv & 0xFF) as f64).to_bits(),
                                    (PrimType::U32, PrimType::F32) => ((iv as u32) as f32).to_bits() as u64,
                                    (PrimType::U32, PrimType::F64) => ((iv as u32) as f64).to_bits(),
                                    (PrimType::I32, PrimType::F32) => ((iv as u32 as i32) as f32).to_bits() as u64,
                                    (PrimType::I32, PrimType::F64) => ((iv as u32 as i32) as f64).to_bits(),
                                    (PrimType::I64, PrimType::F32) => ((iv as i64) as f32).to_bits() as u64,
                                    (PrimType::I64, PrimType::F64) => ((iv as i64) as f64).to_bits(),
                                    (PrimType::U64, PrimType::F32) => (iv as f32).to_bits() as u64,
                                    (PrimType::U64, PrimType::F64) => (iv as f64).to_bits(),
                                    _ => 0,
                                };
                                const_floats[di] = Some((to, nbits));
                                stats.const_folded += 1;
                                stats.float_folded += 1;
                                out.push(MirInst::ConstFloat { dst, ty: to, bits: nbits });
                                continue;
                            }
                        } else if from.is_float() && to.is_float() {
                            if let Some((_, fb)) = const_floats.get(src as usize).and_then(|&x| x) {
                                let nbits = match (from, to) {
                                    (PrimType::F32, PrimType::F64) => (f32::from_bits(fb as u32) as f64).to_bits(),
                                    (PrimType::F64, PrimType::F32) => (f64::from_bits(fb) as f32).to_bits() as u64,
                                    _ => fb,
                                };
                                const_floats[di] = Some((to, nbits));
                                stats.const_folded += 1;
                                stats.float_folded += 1;
                                out.push(MirInst::ConstFloat { dst, ty: to, bits: nbits });
                                continue;
                            }
                        }
                    }
                    out.push(MirInst::Cast { dst, src, from, to, span });
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    const_floats[di] = None;
                    const_bools[di] = None;
                    touched.push(di);

                    let lc = const_ints.get(lhs as usize).and_then(|&x| x);
                    let rc = const_ints.get(rhs as usize).and_then(|&x| x);
                    let lfc = const_floats.get(lhs as usize).and_then(|&x| x);
                    let rfc = const_floats.get(rhs as usize).and_then(|&x| x);

                    if cfg.const_fold {
                        if let (Some((lty, lfb)), Some((_, rfb))) = (lfc, rfc) {
                            if let Some(nbits) = fold_float_bin(op, lfb, rfb, lty) {
                                const_floats[di] = Some((lty, nbits));
                                stats.const_folded += 1;
                                stats.float_folded += 1;
                                out.push(MirInst::ConstFloat { dst, ty: lty, bits: nbits });
                                continue;
                            }
                            if let Some(bval) = fold_float_cmp(op, lfb, rfb, lty) {
                                const_bools[di] = Some(bval);
                                stats.const_folded += 1;
                                stats.float_folded += 1;
                                out.push(MirInst::ConstBool { dst, val: bval });
                                continue;
                            }
                        } else if let (Some((_, lv)), Some((_, rv))) = (lc, rc) {
                            if let Some(folded) = fold_int_bin(op, lv, rv, ty) {
                                const_ints[di] = Some((ty, folded));
                                stats.const_folded += 1;
                                out.push(MirInst::ConstInt { dst, ty, val: folded });
                                continue;
                            }
                            if let Some(bval) = fold_int_cmp(op, lv, rv, ty) {
                                const_bools[di] = Some(bval);
                                stats.const_folded += 1;
                                out.push(MirInst::ConstBool { dst, val: bval });
                                continue;
                            }
                        } else if op == BinOp::BitXor && lhs == rhs {
                            const_ints[di] = Some((ty, 0));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty, val: 0 });
                            continue;
                        } else if ty == PrimType::Bool && matches!(op, BinOp::And | BinOp::Or) {
                            let lb = const_bools.get(lhs as usize).and_then(|&x| x);
                            let rb = const_bools.get(rhs as usize).and_then(|&x| x);
                            if let (Some(a), Some(b)) = (lb, rb) {
                                let bval = if op == BinOp::And { a && b } else { a || b };
                                const_bools[di] = Some(bval);
                                stats.const_folded += 1;
                                out.push(MirInst::ConstBool { dst, val: bval });
                                continue;
                            }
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
                                    const_bools.push(None);
                                    global_ints.push(None);
                                    global_bools.push(None);
                                    global_slice_len.push(None);
                                    copy_map.push(None);
                                    agg_fields.push(None);
                                    touched.push(sh as usize);
                                    stats.strength_reduced += 1;
                                    out.push(MirInst::ConstInt { dst: sh, ty, val: rv.trailing_zeros() as u64 });
                                    out.push(MirInst::Binary { dst, op: BinOp::Shl, lhs, rhs: sh, ty, no_overflow_proven, span });
                                    continue;
                                }
                                BinOp::Div if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 && rv.trailing_zeros() < bit_w => {
                                    let sh = nregs as VReg; nregs += 1;
                                    f.vreg_types.push(MirType::Prim(ty));
                                    is_named.push(false);
                                    const_ints.push(Some((ty, rv.trailing_zeros() as u64)));
                                    const_bools.push(None);
                                    global_ints.push(None);
                                    global_bools.push(None);
                                    global_slice_len.push(None);
                                    copy_map.push(None);
                                    agg_fields.push(None);
                                    touched.push(sh as usize);
                                    stats.strength_reduced += 1;
                                    out.push(MirInst::ConstInt { dst: sh, ty, val: rv.trailing_zeros() as u64 });
                                    out.push(MirInst::Binary { dst, op: BinOp::Shr, lhs, rhs: sh, ty, no_overflow_proven: true, span });
                                    continue;
                                }
                                BinOp::Div if ty == PrimType::U64 && rv >= 3 && !rv.is_power_of_two() && rv < (1u64 << 63) => {
                                    // v0.10 (P-03): Granlund–Montgomery unsigned u64 constant division via existing `MulHiU64`!
                                    let (m, post_sh, add_ind) = granlund_u64_magic(rv);
                                    let mut alloc_u64 = |val_c: Option<u64>| -> VReg {
                                        let r = nregs as VReg; nregs += 1;
                                        f.vreg_types.push(MirType::Prim(PrimType::U64));
                                        is_named.push(false);
                                        const_ints.push(val_c.map(|v| (PrimType::U64, v)));
                                        const_floats.push(None);
                                        const_bools.push(None);
                                        global_ints.push(None);
                                        global_floats.push(None);
                                        global_bools.push(None);
                                        global_slice_len.push(None);
                                        copy_map.push(None);
                                        agg_fields.push(None);
                                        touched.push(r as usize);
                                        r
                                    };
                                    let m_reg = alloc_u64(Some(m));
                                    out.push(MirInst::ConstInt { dst: m_reg, ty: PrimType::U64, val: m });
                                    let hi_reg = alloc_u64(None);
                                    out.push(MirInst::MulHiU64 { dst: hi_reg, lhs, rhs: m_reg });
                                    if !add_ind {
                                        if post_sh == 0 {
                                            out.push(MirInst::Copy { dst, src: hi_reg, ty: MirType::Prim(PrimType::U64) });
                                        } else {
                                            let sh_reg = alloc_u64(Some(post_sh as u64));
                                            out.push(MirInst::ConstInt { dst: sh_reg, ty: PrimType::U64, val: post_sh as u64 });
                                            out.push(MirInst::Binary { dst, op: BinOp::Shr, lhs: hi_reg, rhs: sh_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                        }
                                    } else {
                                        let diff_r = alloc_u64(None);
                                        let one_r = alloc_u64(Some(1));
                                        let half_r = alloc_u64(None);
                                        let sum_r = alloc_u64(None);
                                        out.push(MirInst::Binary { dst: diff_r, op: BinOp::SubWrap, lhs, rhs: hi_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                        out.push(MirInst::ConstInt { dst: one_r, ty: PrimType::U64, val: 1 });
                                        out.push(MirInst::Binary { dst: half_r, op: BinOp::Shr, lhs: diff_r, rhs: one_r, ty: PrimType::U64, no_overflow_proven: true, span });
                                        out.push(MirInst::Binary { dst: sum_r, op: BinOp::AddWrap, lhs: hi_reg, rhs: half_r, ty: PrimType::U64, no_overflow_proven: true, span });
                                        if post_sh == 0 {
                                            out.push(MirInst::Copy { dst, src: sum_r, ty: MirType::Prim(PrimType::U64) });
                                        } else {
                                            let sh_reg = alloc_u64(Some(post_sh as u64));
                                            out.push(MirInst::ConstInt { dst: sh_reg, ty: PrimType::U64, val: post_sh as u64 });
                                            out.push(MirInst::Binary { dst, op: BinOp::Shr, lhs: sum_r, rhs: sh_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                        }
                                    }
                                    stats.strength_reduced += 1;
                                    continue;
                                }
                                BinOp::Rem if ty == PrimType::U64 && rv >= 3 && !rv.is_power_of_two() && rv < (1u64 << 63) => {
                                    // v0.10 (P-03): Unsigned u64 constant remainder `n % d = n -% (q *% d)` via `MulHiU64`!
                                    let (m, post_sh, add_ind) = granlund_u64_magic(rv);
                                    let mut alloc_u64 = |val_c: Option<u64>| -> VReg {
                                        let r = nregs as VReg; nregs += 1;
                                        f.vreg_types.push(MirType::Prim(PrimType::U64));
                                        is_named.push(false);
                                        const_ints.push(val_c.map(|v| (PrimType::U64, v)));
                                        const_floats.push(None);
                                        const_bools.push(None);
                                        global_ints.push(None);
                                        global_floats.push(None);
                                        global_bools.push(None);
                                        global_slice_len.push(None);
                                        copy_map.push(None);
                                        agg_fields.push(None);
                                        touched.push(r as usize);
                                        r
                                    };
                                    let m_reg = alloc_u64(Some(m));
                                    out.push(MirInst::ConstInt { dst: m_reg, ty: PrimType::U64, val: m });
                                    let hi_reg = alloc_u64(None);
                                    out.push(MirInst::MulHiU64 { dst: hi_reg, lhs, rhs: m_reg });
                                    let q_reg = if !add_ind {
                                        if post_sh == 0 {
                                            hi_reg
                                        } else {
                                            let sh_reg = alloc_u64(Some(post_sh as u64));
                                            let qr = alloc_u64(None);
                                            out.push(MirInst::ConstInt { dst: sh_reg, ty: PrimType::U64, val: post_sh as u64 });
                                            out.push(MirInst::Binary { dst: qr, op: BinOp::Shr, lhs: hi_reg, rhs: sh_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                            qr
                                        }
                                    } else {
                                        let diff_r = alloc_u64(None);
                                        let one_r = alloc_u64(Some(1));
                                        let half_r = alloc_u64(None);
                                        let sum_r = alloc_u64(None);
                                        out.push(MirInst::Binary { dst: diff_r, op: BinOp::SubWrap, lhs, rhs: hi_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                        out.push(MirInst::ConstInt { dst: one_r, ty: PrimType::U64, val: 1 });
                                        out.push(MirInst::Binary { dst: half_r, op: BinOp::Shr, lhs: diff_r, rhs: one_r, ty: PrimType::U64, no_overflow_proven: true, span });
                                        out.push(MirInst::Binary { dst: sum_r, op: BinOp::AddWrap, lhs: hi_reg, rhs: half_r, ty: PrimType::U64, no_overflow_proven: true, span });
                                        if post_sh == 0 {
                                            sum_r
                                        } else {
                                            let sh_reg = alloc_u64(Some(post_sh as u64));
                                            let qr = alloc_u64(None);
                                            out.push(MirInst::ConstInt { dst: sh_reg, ty: PrimType::U64, val: post_sh as u64 });
                                            out.push(MirInst::Binary { dst: qr, op: BinOp::Shr, lhs: sum_r, rhs: sh_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                            qr
                                        }
                                    };
                                    let d_reg = alloc_u64(Some(rv));
                                    let qd_reg = alloc_u64(None);
                                    out.push(MirInst::ConstInt { dst: d_reg, ty: PrimType::U64, val: rv });
                                    out.push(MirInst::Binary { dst: qd_reg, op: BinOp::MulWrap, lhs: q_reg, rhs: d_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                    out.push(MirInst::Binary { dst, op: BinOp::SubWrap, lhs, rhs: qd_reg, ty: PrimType::U64, no_overflow_proven: true, span });
                                    stats.strength_reduced += 1;
                                    continue;
                                }
                                BinOp::Rem if ty.is_int() && !ty.is_signed() && rv.is_power_of_two() && rv > 1 && rv.trailing_zeros() < bit_w => {
                                    let mk = nregs as VReg; nregs += 1;
                                    f.vreg_types.push(MirType::Prim(ty));
                                    is_named.push(false);
                                    const_ints.push(Some((ty, rv - 1)));
                                    const_bools.push(None);
                                    global_ints.push(None);
                                    global_bools.push(None);
                                    global_slice_len.push(None);
                                    copy_map.push(None);
                                    agg_fields.push(None);
                                    touched.push(mk as usize);
                                    stats.strength_reduced += 1;
                                    out.push(MirInst::ConstInt { dst: mk, ty, val: rv - 1 });
                                    out.push(MirInst::Binary { dst, op: BinOp::BitAnd, lhs, rhs: mk, ty, no_overflow_proven: true, span });
                                    continue;
                                }
                                _ => {}
                            }
                        }
                    }
                    out.push(MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span });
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
                MirInst::MulHiU64 { dst, lhs, rhs } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        let lc = const_ints.get(lhs as usize).and_then(|&x| x);
                        let rc = const_ints.get(rhs as usize).and_then(|&x| x);
                        if let (Some((_, lv)), Some((_, rv))) = (lc, rc) {
                            let hi = (((lv as u128) * (rv as u128)) >> 64) as u64;
                            const_ints[di] = Some((PrimType::U64, hi));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty: PrimType::U64, val: hi });
                            continue;
                        }
                    }
                    out.push(MirInst::MulHiU64 { dst, lhs, rhs });
                }
                MirInst::BitCtz64 { dst, src } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        if let Some((_, sv)) = const_ints.get(src as usize).and_then(|&x| x) {
                            let cz = sv.trailing_zeros() as u64;
                            const_ints[di] = Some((PrimType::U64, cz));
                            stats.const_folded += 1;
                            out.push(MirInst::ConstInt { dst, ty: PrimType::U64, val: cz });
                            continue;
                        }
                    }
                    out.push(MirInst::BitCtz64 { dst, src });
                }
                MirInst::BitCast { dst, src, from, to } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);
                    if cfg.const_fold {
                        if let Some((_, sv)) = const_ints.get(src as usize).and_then(|&x| x) {
                            match (from, to) {
                                (PrimType::U32, PrimType::F32) => {
                                    stats.const_folded += 1;
                                    out.push(MirInst::ConstFloat { dst, ty: PrimType::F32, bits: (sv as u32) as u64 });
                                    continue;
                                }
                                (PrimType::U64, PrimType::F64) => {
                                    stats.const_folded += 1;
                                    out.push(MirInst::ConstFloat { dst, ty: PrimType::F64, bits: sv });
                                    continue;
                                }
                                _ => {}
                            }
                        }
                    }
                    out.push(MirInst::BitCast { dst, src, from, to });
                }
                MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, bounds, span } => {
                    let di = dst as usize;
                    copy_map[di] = None;
                    const_ints[di] = None;
                    touched.push(di);
                    out.push(MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, bounds, span });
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
        // Also propagate copy into block terminator & fold constant `Branch(ConstBool)` -> `Goto`!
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
        if cfg.const_fold {
            if let MirTerm::Branch { cond, then_bb, else_bb } = bb.term {
                if let Some(bval) = const_bools.get(cond as usize).and_then(|&x| x) {
                    bb.term = MirTerm::Goto(if bval { then_bb } else { else_bb });
                    stats.const_folded += 1;
                    folded_any_branch = true;
                }
            }
        }
    }
    if folded_any_branch && !f.blocks.is_empty() {
        let nb = f.blocks.len();
        let mut reach = vec![false; nb];
        let mut q = vec![0usize];
        reach[0] = true;
        while let Some(bi) = q.pop() {
            match f.blocks[bi].term {
                MirTerm::Goto(t) if (t as usize) < nb => {
                    if !reach[t as usize] { reach[t as usize] = true; q.push(t as usize); }
                }
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nb && !reach[then_bb as usize] { reach[then_bb as usize] = true; q.push(then_bb as usize); }
                    if (else_bb as usize) < nb && !reach[else_bb as usize] { reach[else_bb as usize] = true; q.push(else_bb as usize); }
                }
                _ => {}
            }
        }
        for (bi, bb) in f.blocks.iter_mut().enumerate() {
            if !reach[bi] {
                stats.dce_removed += bb.insts.len();
                bb.insts.clear();
                match bb.term {
                    MirTerm::Branch { then_bb, .. } => bb.term = MirTerm::Goto(then_bb),
                    MirTerm::Return(Some(_)) => bb.term = MirTerm::Return(None),
                    _ => {}
                }
            }
        }
    }
    // Collapse straight-line single-predecessor `Goto` chains (e.g. after constant-folded inlined guards!)
    if !f.blocks.is_empty() {
        let nb = f.blocks.len();
        let mut reach = vec![false; nb];
        let mut q = vec![0usize];
        reach[0] = true;
        while let Some(bi) = q.pop() {
            match f.blocks[bi].term {
                MirTerm::Goto(t) if (t as usize) < nb => {
                    if !reach[t as usize] { reach[t as usize] = true; q.push(t as usize); }
                }
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nb && !reach[then_bb as usize] { reach[then_bb as usize] = true; q.push(then_bb as usize); }
                    if (else_bb as usize) < nb && !reach[else_bb as usize] { reach[else_bb as usize] = true; q.push(else_bb as usize); }
                }
                _ => {}
            }
        }
        let mut pred_cnt = vec![0u32; nb];
        let mut is_lh = vec![false; nb];
        for (bi, bb) in f.blocks.iter().enumerate() {
            if !reach[bi] { continue; }
            for inst in &bb.insts {
                if let MirInst::LoopHint { header, .. } = *inst {
                    if (header as usize) < nb { is_lh[header as usize] = true; }
                }
            }
            match bb.term {
                MirTerm::Goto(t) if (t as usize) < nb => pred_cnt[t as usize] += 1,
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nb { pred_cnt[then_bb as usize] += 1; }
                    if (else_bb as usize) < nb { pred_cnt[else_bb as usize] += 1; }
                }
                _ => {}
            }
        }
        for a in 0..nb {
            if !reach[a] || (a > 0 && pred_cnt[a] == 0) { continue; }
            loop {
                let MirTerm::Goto(b_id) = f.blocks[a].term else { break; };
                let b = b_id as usize;
                if b == 0 || b == a || b >= nb || !reach[b] || pred_cnt[b] != 1 || is_lh[b] { break; }
                let mut b_insts = std::mem::take(&mut f.blocks[b].insts);
                let b_term = f.blocks[b].term.clone();
                f.blocks[a].insts.append(&mut b_insts);
                f.blocks[a].term = b_term;
                f.blocks[b].term = MirTerm::Return(None);
                pred_cnt[b] = 0;
                reach[b] = false;
                merged_any = true;
            }
        }
    }
    }
    if !(folded_any_branch || merged_any || stats.const_folded > before_cf) {
        break;
    }
    } // end fixpoint loop

    nregs = f.vreg_types.len();
    if is_named.len() < nregs { is_named.resize(nregs, false); }

    // Pass 2.5: Safe Single-Def MIR Copy-Coalescing
    if cfg.copy_coalesce {
        coalesce_single_def_copies(f, fn_inout_masks, nregs, &is_named, stats);
    }

    // Wave-26 (`PLT-029`): Single-def pure Dominator GVN/CSE + non-SSA kill-safe intra-block Local DSE!
    if cfg.gvn {
        gvn_dominator_fn(f, fn_inout_masks, stats);
    }
    if cfg.local_dse {
        local_dse_fn(f, stats);
    }

    // Pass 3: Backward Mark-Sweep Live-Root Dead Code Elimination (F42: Pure ∧ Total only —
    // never DCE trapping Div/Rem, SliceLen, SubSlice, ByteLoad/Store, MemCopy, crypto kernels,
    // Call/OsCall, Arena/Lease ops, LoopHint, or InoutWriteBack; eliminates dead SROA/phi cycles!).
    if cfg.dce {
        let mut defs_of: Vec<Vec<(usize, usize)>> = vec![Vec::new(); nregs];
        let mut live_inst: Vec<Vec<bool>> = f.blocks.iter().map(|b| vec![false; b.insts.len()]).collect();
        let mut live_vreg: Vec<bool> = vec![false; nregs];
        let mut worklist: Vec<VReg> = Vec::with_capacity(nregs.min(256));

        #[inline]
        fn mark_live_vreg(r: VReg, live_vreg: &mut [bool], worklist: &mut Vec<VReg>) {
            let idx = r as usize;
            if idx < live_vreg.len() && !live_vreg[idx] {
                live_vreg[idx] = true;
                worklist.push(r);
            }
        }

        #[inline]
        fn is_pure_total_dceable(inst: &MirInst) -> bool {
            match inst {
                MirInst::ConstInt { .. }
                | MirInst::ConstFloat { .. }
                | MirInst::ConstBool { .. }
                | MirInst::Unary { .. }
                | MirInst::Cast { .. }
                | MirInst::SimdBroadcast { .. }
                | MirInst::SimdBin { .. }
                | MirInst::SimdFma { .. }
                | MirInst::SimdUnary { .. }
                | MirInst::SimdReduce { .. }
                | MirInst::SimdSelect { .. }
                | MirInst::BitRot { .. }
                | MirInst::MulHiU64 { .. }
                | MirInst::BitCtz64 { .. }
                | MirInst::BitCast { .. }
                | MirInst::CpuCaps { .. }
                | MirInst::RodataSlice { .. }
                | MirInst::AggregateMake { .. }
                | MirInst::AggregateGet { .. } => true,
                MirInst::Binary { op, no_overflow_proven, .. } => {
                    !(matches!(op, BinOp::Div | BinOp::Rem) && !*no_overflow_proven)
                }
                MirInst::Copy { ty, .. } => {
                    matches!(ty, MirType::Prim(_) | MirType::Simd(_) | MirType::Struct(_))
                }
                _ => false,
            }
        }

        for (bi, bb) in f.blocks.iter().enumerate() {
            for (ii, inst) in bb.insts.iter().enumerate() {
                if is_pure_total_dceable(inst) {
                    if let Some(d) = opt_inst_dst(inst) {
                        if (d as usize) < nregs {
                            defs_of[d as usize].push((bi, ii));
                        }
                    }
                    if let MirInst::RodataSlice { len_dst, .. } = *inst {
                        if (len_dst as usize) < nregs {
                            defs_of[len_dst as usize].push((bi, ii));
                        }
                    }
                } else {
                    live_inst[bi][ii] = true;
                    for_each_inst_use_opt(inst, |u| mark_live_vreg(u, &mut live_vreg, &mut worklist));
                }
            }
            match bb.term {
                MirTerm::Branch { cond, .. } => mark_live_vreg(cond, &mut live_vreg, &mut worklist),
                MirTerm::Return(Some(r)) => mark_live_vreg(r, &mut live_vreg, &mut worklist),
                _ => {}
            }
        }

        while let Some(v) = worklist.pop() {
            for &(bi, ii) in &defs_of[v as usize] {
                if !live_inst[bi][ii] {
                    live_inst[bi][ii] = true;
                    for_each_inst_use_opt(&f.blocks[bi].insts[ii], |u| {
                        mark_live_vreg(u, &mut live_vreg, &mut worklist);
                    });
                }
            }
        }

        let mut removed_total = 0usize;
        for (bi, bb) in f.blocks.iter_mut().enumerate() {
            let before = bb.insts.len();
            let mut idx = 0usize;
            bb.insts.retain(|_| {
                let keep = live_inst[bi][idx];
                idx += 1;
                keep
            });
            removed_total += before - bb.insts.len();
        }
        stats.dce_removed += removed_total;
    }
}

fn for_each_inst_use_opt(inst: &MirInst, mut mark: impl FnMut(VReg)) {
    match inst {
        MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. } | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. } => mark(*src),
        MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => { mark(*lhs); mark(*rhs); }
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => { mark(*base); mark(*index); }
        MirInst::ByteLoadLe { base, byte_off, .. } | MirInst::ByteLoadBe { base, byte_off, .. } => { mark(*base); mark(*byte_off); }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { mark(*base); mark(*index); mark(*val); }
        MirInst::ByteStoreLe { base, byte_off, val, .. } | MirInst::ByteStoreBe { base, byte_off, val, .. } => { mark(*base); mark(*byte_off); mark(*val); }
        MirInst::BitRot { val, count, .. } => { mark(*val); mark(*count); }
        MirInst::MulHiU64 { lhs, rhs, .. } => { mark(*lhs); mark(*rhs); }
        MirInst::BitCtz64 { src, .. } | MirInst::BitCast { src, .. } => mark(*src),
        MirInst::SimdEqMaskU8 { base, byte_off, needle, .. } => { mark(*base); mark(*byte_off); mark(*needle); }
        MirInst::Prefetch { base, byte_off } => { mark(*base); mark(*byte_off); }
        MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
            mark(*dst_buf); mark(*dst_off); mark(*src_buf); mark(*src_off); mark(*len);
        }
        MirInst::Sha256Compress { st, data, off, blocks, .. } => {
            mark(*st); mark(*data); mark(*off); mark(*blocks);
        }
        MirInst::ChaCha20Xor { key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            mark(*key); mark(*nonce); mark(*counter); mark(*inp); mark(*in_off);
            mark(*out); mark(*out_off); mark(*len);
        }
        MirInst::Poly1305Blocks { st, data, off, blocks, hibit, .. } => {
            mark(*st); mark(*data); mark(*off); mark(*blocks); mark(*hibit);
        }
        MirInst::Crc32Slice { seed, data, off, len, .. } => {
            mark(*seed); mark(*data); mark(*off); mark(*len);
        }
        MirInst::AeadChaCha20Poly1305 {
            key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, ..
        } => {
            mark(*key); mark(*key_off); mark(*nonce); mark(*nonce_off);
            mark(*aad); mark(*aad_off); mark(*aad_len);
            mark(*inp); mark(*in_off); mark(*len);
            mark(*out); mark(*out_off); mark(*tag); mark(*tag_off);
        }
        MirInst::AesEnc { state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { state, state_off, rkey, rkey_off, .. } => {
            mark(*state); mark(*state_off); mark(*rkey); mark(*rkey_off);
        }
        MirInst::AesKeyGen { prev_key, prev_off, out_key, out_off, rcon, .. } => {
            mark(*prev_key); mark(*prev_off); mark(*out_key); mark(*out_off); mark(*rcon);
        }
        MirInst::VaesEnc4 { blocks, blocks_off, rkey, rkey_off, .. } => {
            mark(*blocks); mark(*blocks_off); mark(*rkey); mark(*rkey_off);
        }
        MirInst::GhashMul { acc, acc_off, h, h_off, .. } => {
            mark(*acc); mark(*acc_off); mark(*h); mark(*h_off);
        }
        MirInst::SimdFma { a, b, c, .. } => { mark(*a); mark(*b); mark(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { mark(*mask); mark(*a); mark(*b); }
        MirInst::Crc32c { acc, val, .. } => { mark(*acc); mark(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => mark(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { mark(*arena); mark(*len); }
        MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } | MirInst::ArenaFreeze { arena, .. } => mark(*arena),
        MirInst::ExtentPoolInit { max_slots, .. } => mark(*max_slots),
        MirInst::ExtentPoolDestroy { pool, .. } => mark(*pool),
        MirInst::ExtentMapRo { pool, slot, fd, len, .. } => {
            mark(*pool); mark(*slot); mark(*fd); mark(*len);
        }
        MirInst::ExtentUnmap { pool, slot, .. } => { mark(*pool); mark(*slot); }
        MirInst::ExtentSlice { pool, slot, off, len, .. } => {
            mark(*pool); mark(*slot); mark(*off); mark(*len);
        }
        MirInst::ArrayInit { elems, .. } => for &e in elems { mark(e); },
        MirInst::ArrayLoad { base, index, .. } => { mark(*base); mark(*index); }
        MirInst::ArrayStore { base, index, val, .. } => { mark(*base); mark(*index); mark(*val); }
        MirInst::TableArrayLoad { base, row, index, .. } => { mark(*base); mark(*row); mark(*index); }
        MirInst::TableArrayStore { base, row, index, val, .. } => { mark(*base); mark(*row); mark(*index); mark(*val); }
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => for &t in targets { mark(t); },
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => for &a in args { mark(a); },
        MirInst::Atomic { buf, idx, val, desired, .. } => {
            if let Some(b) = buf { mark(*b); }
            if let Some(i) = idx { mark(*i); }
            if let Some(v) = val { mark(*v); }
            if let Some(d) = desired { mark(*d); }
        }
        MirInst::SubSlice { base, lo, hi, .. } => { mark(*base); mark(*lo); mark(*hi); }
        MirInst::AggregateMake { fields, .. } => for &fld in fields { mark(fld); },
        MirInst::AggregateGet { agg, .. } => mark(*agg),
        MirInst::InoutWriteBack { param, val, .. } => { mark(*param); mark(*val); }
        MirInst::LoopHint { iv, start, end, .. } => { mark(*iv); mark(*start); mark(*end); }
        MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. } | MirInst::CpuCaps { .. } => {}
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
        | MirInst::ByteLoadLe { dst, .. } | MirInst::ByteLoadBe { dst, .. }
        | MirInst::BitRot { dst, .. } | MirInst::MulHiU64 { dst, .. } | MirInst::BitCtz64 { dst, .. } | MirInst::BitCast { dst, .. } | MirInst::CpuCaps { dst }
        | MirInst::SimdEqMaskU8 { dst, .. } | MirInst::MemCopy { dst, .. }
        | MirInst::Sha256Compress { dst, .. } | MirInst::ChaCha20Xor { dst, .. } | MirInst::Poly1305Blocks { dst, .. }
        | MirInst::Crc32Slice { dst, .. } | MirInst::AeadChaCha20Poly1305 { dst, .. }
        | MirInst::AesEnc { dst, .. } | MirInst::AesEncLast { dst, .. }
        | MirInst::AesKeyGen { dst, .. } | MirInst::VaesEnc4 { dst, .. }
        | MirInst::GhashMul { dst, .. }
        | MirInst::ArenaInit { dst, .. } | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::ExtentPoolInit { dst, .. } | MirInst::ExtentMapRo { dst, .. } | MirInst::ExtentUnmap { dst, .. } | MirInst::ExtentSlice { dst, .. }
        | MirInst::ArrayInit { dst, .. } | MirInst::ArrayLoad { dst, .. } | MirInst::TableArrayLoad { dst, .. }
        | MirInst::RodataSlice { dst, .. } | MirInst::SubSlice { dst, .. }
        | MirInst::AggregateMake { dst, .. } | MirInst::AggregateGet { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } | MirInst::Atomic { dst, .. } => *dst,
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

fn fold_int_cmp(op: BinOp, a: u64, b: u64, ty: PrimType) -> Option<bool> {
    if !ty.is_int() { return None; }
    let mask = match ty { PrimType::U8 => 0xFF, PrimType::I32 | PrimType::U32 => 0xFFFF_FFFF, _ => u64::MAX };
    let (a, b) = (a & mask, b & mask);
    let r = match (op, ty.is_signed()) {
        (BinOp::Eq, _) => a == b,
        (BinOp::Ne, _) => a != b,
        (BinOp::Lt, false) => a < b,
        (BinOp::Le, false) => a <= b,
        (BinOp::Gt, false) => a > b,
        (BinOp::Ge, false) => a >= b,
        (BinOp::Lt, true) => match ty { PrimType::I32 => (a as u32 as i32) < (b as u32 as i32), _ => (a as i64) < (b as i64) },
        (BinOp::Le, true) => match ty { PrimType::I32 => (a as u32 as i32) <= (b as u32 as i32), _ => (a as i64) <= (b as i64) },
        (BinOp::Gt, true) => match ty { PrimType::I32 => (a as u32 as i32) > (b as u32 as i32), _ => (a as i64) > (b as i64) },
        (BinOp::Ge, true) => match ty { PrimType::I32 => (a as u32 as i32) >= (b as u32 as i32), _ => (a as i64) >= (b as i64) },
        _ => return None,
    };
    Some(r)
}

/// Wave-26 (`PLT-029`, `[MISSING-GEM-4]`): Bit-exact IEEE-754 float binary constant folding matching `ref_eval.rs`.
fn fold_float_bin(op: BinOp, a_bits: u64, b_bits: u64, ty: PrimType) -> Option<u64> {
    match ty {
        PrimType::F32 => {
            let a = f32::from_bits(a_bits as u32);
            let b = f32::from_bits(b_bits as u32);
            let r = match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return None,
            };
            Some(r.to_bits() as u64)
        }
        PrimType::F64 => {
            let a = f64::from_bits(a_bits);
            let b = f64::from_bits(b_bits);
            let r = match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return None,
            };
            Some(r.to_bits())
        }
        _ => None,
    }
}

/// Wave-26 (`PLT-029`, `[MISSING-GEM-4]`): Bit-exact IEEE-754 float comparison folding matching `ref_eval.rs`.
fn fold_float_cmp(op: BinOp, a_bits: u64, b_bits: u64, ty: PrimType) -> Option<bool> {
    match ty {
        PrimType::F32 => {
            let a = f32::from_bits(a_bits as u32);
            let b = f32::from_bits(b_bits as u32);
            Some(match op {
                BinOp::Eq => a == b,
                BinOp::Ne => a != b,
                BinOp::Lt => a < b,
                BinOp::Le => a <= b,
                BinOp::Gt => a > b,
                BinOp::Ge => a >= b,
                _ => return None,
            })
        }
        PrimType::F64 => {
            let a = f64::from_bits(a_bits);
            let b = f64::from_bits(b_bits);
            Some(match op {
                BinOp::Eq => a == b,
                BinOp::Ne => a != b,
                BinOp::Lt => a < b,
                BinOp::Le => a <= b,
                BinOp::Gt => a > b,
                BinOp::Ge => a >= b,
                _ => return None,
            })
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum GvnKey {
    ConstInt(PrimType, u64),
    ConstFloat(PrimType, u64),
    ConstBool(bool),
    Unary(UnaryOp, PrimType, VReg),
    Binary(BinOp, PrimType, VReg, VReg),
    Cast(PrimType, PrimType, VReg),
    SimdBroadcast(SimdType, VReg),
    SimdBin(SimdOp, SimdType, VReg, VReg),
    SimdFma(SimdType, VReg, VReg, VReg),
}

fn is_comm_binop(op: BinOp, ty: PrimType) -> bool {
    if ty.is_float() {
        return matches!(op, BinOp::Add | BinOp::Mul | BinOp::Eq | BinOp::Ne);
    }
    matches!(
        op,
        BinOp::Add | BinOp::AddWrap | BinOp::Mul | BinOp::MulWrap
            | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Eq | BinOp::Ne
    )
}

/// Wave-26 (`PLT-029`, Carbon `P0-TRAP-01` + `P0-TRAP-08` + `P1-FIX-05`):
/// Non-SSA-safe Single-Def Pure Dominator GVN/CSE with O(I) DFS undo stack (zero `HashMap::clone`).
fn gvn_dominator_fn(
    f: &mut MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    stats: &mut OptStats,
) {
    let n_blocks = f.blocks.len();
    let nregs = f.vreg_types.len();
    if n_blocks == 0 || nregs == 0 {
        return;
    }
    let mut defs = vec![0u32; nregs];
    for p in &f.params {
        if (p.vreg as usize) < nregs { defs[p.vreg as usize] = defs[p.vreg as usize].saturating_add(1); }
        if let Some(lv) = p.len_vreg {
            if (lv as usize) < nregs { defs[lv as usize] = defs[lv as usize].saturating_add(1); }
        }
    }
    for bb in &f.blocks {
        for inst in &bb.insts {
            for_each_mir_def(inst, |d| {
                if (d as usize) < nregs { defs[d as usize] = defs[d as usize].saturating_add(1); }
            });
            match inst {
                MirInst::ArrayStore { base, .. } => {
                    if (*base as usize) < nregs { defs[*base as usize] = defs[*base as usize].saturating_add(2); }
                }
                MirInst::Call { callee, args, .. } => {
                    if let Some(mask) = fn_inout_masks.get(callee.as_str()) {
                        for (idx, &a) in args.iter().enumerate() {
                            if mask.get(idx).copied().unwrap_or(false) && (a as usize) < nregs {
                                defs[a as usize] = defs[a as usize].saturating_add(2);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let is_sdef = |v: VReg| (v as usize) < nregs && defs[v as usize] == 1;

    let mut id_to_idx: HashMap<BlockId, usize> = HashMap::with_capacity(n_blocks);
    for (bi, blk) in f.blocks.iter().enumerate() {
        id_to_idx.insert(blk.id, bi);
    }
    let mut reach = vec![false; n_blocks];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
    let mut q = std::collections::VecDeque::new();
    reach[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        let mut add = |tid: BlockId| {
            if let Some(&ti) = id_to_idx.get(&tid) {
                preds[ti].push(bi);
                if !reach[ti] {
                    reach[ti] = true;
                    q.push_back(ti);
                }
            }
        };
        match f.blocks[bi].term {
            MirTerm::Goto(t) => add(t),
            MirTerm::Branch { then_bb, else_bb, .. } => { add(then_bb); add(else_bb); }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }
    }

    let words = (n_blocks + 63) / 64;
    let mut all_reach = vec![0u64; words];
    for (i, &r) in reach.iter().enumerate() {
        if r { all_reach[i >> 6] |= 1u64 << (i & 63); }
    }
    let mut doms: Vec<Vec<u64>> = vec![all_reach.clone(); n_blocks];
    doms[0] = vec![0u64; words];
    doms[0][0] = 1u64;
    for i in 1..n_blocks {
        if !reach[i] { doms[i] = vec![0u64; words]; }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bi in 1..n_blocks {
            if !reach[bi] { continue; }
            let mut cur = all_reach.clone();
            let mut had_p = false;
            for &pi in &preds[bi] {
                if !reach[pi] { continue; }
                had_p = true;
                for w in 0..words { cur[w] &= doms[pi][w]; }
            }
            if !had_p { continue; }
            cur[bi >> 6] |= 1u64 << (bi & 63);
            if cur != doms[bi] {
                doms[bi] = cur;
                changed = true;
            }
        }
    }
    let dom_cnt: Vec<u32> = doms.iter().map(|d| d.iter().map(|w| w.count_ones()).sum()).collect();
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
    for bi in 1..n_blocks {
        if !reach[bi] { continue; }
        let mut best_idom: Option<usize> = None;
        let mut best_cnt = 0u32;
        for (w, &bits) in doms[bi].iter().enumerate() {
            let mut m = bits;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                let cand = (w << 6) + tz;
                m &= m - 1;
                if cand != bi && dom_cnt[cand] > best_cnt {
                    best_cnt = dom_cnt[cand];
                    best_idom = Some(cand);
                }
            }
        }
        if let Some(p) = best_idom {
            children[p].push(bi);
        }
    }

    let mut table: HashMap<GvnKey, VReg> = HashMap::new();
    let mut undo: Vec<(GvnKey, Option<VReg>)> = Vec::new();
    let mut stack: Vec<(usize, bool, usize)> = Vec::with_capacity(n_blocks * 2);
    stack.push((0usize, false, 0usize));

    while let Some((bi, exiting, mark)) = stack.pop() {
        if exiting {
            while undo.len() > mark {
                let (k, prev) = undo.pop().unwrap();
                match prev {
                    Some(v) => { table.insert(k, v); }
                    None => { table.remove(&k); }
                }
            }
            continue;
        }
        let undo_mark = undo.len();
        stack.push((bi, true, undo_mark));

        for inst in &mut f.blocks[bi].insts {
            let (dst_opt, key_opt, dst_ty): (Option<VReg>, Option<GvnKey>, Option<MirType>) = match *inst {
                MirInst::ConstInt { dst, ty, val } if is_sdef(dst) => {
                    (Some(dst), Some(GvnKey::ConstInt(ty, val)), Some(MirType::Prim(ty)))
                }
                MirInst::ConstFloat { dst, ty, bits } if is_sdef(dst) => {
                    (Some(dst), Some(GvnKey::ConstFloat(ty, bits)), Some(MirType::Prim(ty)))
                }
                MirInst::ConstBool { dst, val } if is_sdef(dst) => {
                    (Some(dst), Some(GvnKey::ConstBool(val)), Some(MirType::Prim(PrimType::Bool)))
                }
                MirInst::Unary { dst, op, src, ty, .. } if is_sdef(dst) && is_sdef(src) => {
                    (Some(dst), Some(GvnKey::Unary(op, ty, src)), Some(MirType::Prim(ty)))
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, .. }
                    if is_sdef(dst) && is_sdef(lhs) && is_sdef(rhs)
                        && !matches!(op, BinOp::Div | BinOp::Rem)
                        && (no_overflow_proven
                            || ty.is_float()
                            || matches!(
                                op,
                                BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap
                                    | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                                    | BinOp::Shl | BinOp::Shr
                                    | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                                    | BinOp::And | BinOp::Or
                            )) =>
                {
                    let (a, b) = if is_comm_binop(op, ty) && lhs > rhs { (rhs, lhs) } else { (lhs, rhs) };
                    let rty = if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or) {
                        MirType::Prim(PrimType::Bool)
                    } else {
                        MirType::Prim(ty)
                    };
                    (Some(dst), Some(GvnKey::Binary(op, ty, a, b)), Some(rty))
                }
                MirInst::Cast { dst, src, from, to, .. } if is_sdef(dst) && is_sdef(src) => {
                    (Some(dst), Some(GvnKey::Cast(from, to, src)), Some(MirType::Prim(to)))
                }
                MirInst::SimdBroadcast { dst, scalar, ty } if is_sdef(dst) && is_sdef(scalar) => {
                    (Some(dst), Some(GvnKey::SimdBroadcast(ty, scalar)), Some(MirType::Simd(ty)))
                }
                MirInst::SimdBin { dst, op, lhs, rhs, ty } if is_sdef(dst) && is_sdef(lhs) && is_sdef(rhs) => {
                    let (a, b) = if matches!(op, SimdOp::Add | SimdOp::Mul) && lhs > rhs { (rhs, lhs) } else { (lhs, rhs) };
                    let rty = if matches!(op, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpGt | SimdOp::CmpGe | SimdOp::CmpEq) {
                        MirType::Prim(PrimType::U64)
                    } else {
                        MirType::Simd(ty)
                    };
                    (Some(dst), Some(GvnKey::SimdBin(op, ty, a, b)), Some(rty))
                }
                MirInst::SimdFma { dst, a, b, c, ty } if is_sdef(dst) && is_sdef(a) && is_sdef(b) && is_sdef(c) => {
                    (Some(dst), Some(GvnKey::SimdFma(ty, a, b, c)), Some(MirType::Simd(ty)))
                }
                _ => (None, None, None),
            };
            if let (Some(dst), Some(key), Some(rty)) = (dst_opt, key_opt, dst_ty) {
                if let Some(&leader) = table.get(&key) {
                    if leader != dst {
                        if !matches!(key, GvnKey::ConstInt(..) | GvnKey::ConstFloat(..) | GvnKey::ConstBool(_)) {
                            *inst = MirInst::Copy { dst, src: leader, ty: rty };
                            stats.gvn_folded += 1;
                        }
                    }
                } else {
                    let prev = table.insert(key, dst);
                    undo.push((key, prev));
                }
            }
        }

        for &ch in children[bi].iter().rev() {
            stack.push((ch, false, 0));
        }
    }
}

/// Wave-26 (`PLT-029`, Carbon `P0-TRAP-04` + `P0-TRAP-07`):
/// Non-SSA kill-safe intra-block Local DSE.
fn local_dse_fn(f: &mut MirFn, stats: &mut OptStats) {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum StoreKey {
        Slice { base: VReg, col: Option<u32>, index: VReg },
        Array { base: VReg, index: VReg },
    }
    impl StoreKey {
        fn mentions(&self, v: VReg) -> bool {
            match *self {
                StoreKey::Slice { base, index, .. } | StoreKey::Array { base, index } => base == v || index == v,
            }
        }
    }
    fn is_pure_reg_barrier_free(inst: &MirInst) -> bool {
        match inst {
            MirInst::ConstInt { .. }
            | MirInst::ConstFloat { .. }
            | MirInst::ConstBool { .. }
            | MirInst::Copy { .. }
            | MirInst::Unary { .. }
            | MirInst::Cast { .. }
            | MirInst::SliceLen { .. }
            | MirInst::SimdBroadcast { .. }
            | MirInst::SimdBin { .. }
            | MirInst::SimdFma { .. }
            | MirInst::SimdUnary { .. }
            | MirInst::SimdReduce { .. }
            | MirInst::SimdSelect { .. }
            | MirInst::Crc32c { .. }
            | MirInst::AggregateMake { .. }
            | MirInst::AggregateGet { .. }
            | MirInst::BitRot { .. }
            | MirInst::MulHiU64 { .. }
            | MirInst::BitCtz64 { .. }
            | MirInst::BitCast { .. }
            | MirInst::CpuCaps { .. }
            | MirInst::Prefetch { .. }
            | MirInst::LoopHint { .. } => true,
            MirInst::Binary { op, no_overflow_proven, .. } => {
                !(matches!(op, BinOp::Div | BinOp::Rem) && !*no_overflow_proven)
            }
            _ => false,
        }
    }

    for bb in &mut f.blocks {
        if bb.insts.len() < 2 { continue; }
        let mut dead = vec![false; bb.insts.len()];
        let mut pending: Option<(StoreKey, usize)> = None;
        let mut killed_any = false;

        for (ii, inst) in bb.insts.iter().enumerate() {
            match *inst {
                MirInst::Store { base, index, col, bounds, .. } => {
                    let key = StoreKey::Slice { base, col, index };
                    if let Some((pkey, pidx)) = pending {
                        if pkey == key
                            && matches!(bb.insts[pidx], MirInst::Store { bounds: BoundsProof::StaticProven, .. })
                        {
                            dead[pidx] = true;
                            killed_any = true;
                            stats.local_dse_removed += 1;
                        }
                    }
                    pending = if bounds == BoundsProof::StaticProven { Some((key, ii)) } else { None };
                }
                MirInst::ArrayStore { base, index, bounds, .. } => {
                    let key = StoreKey::Array { base, index };
                    if let Some((pkey, pidx)) = pending {
                        if pkey == key
                            && matches!(bb.insts[pidx], MirInst::ArrayStore { bounds: BoundsProof::StaticProven, .. })
                        {
                            dead[pidx] = true;
                            killed_any = true;
                            stats.local_dse_removed += 1;
                        }
                    }
                    pending = if bounds == BoundsProof::StaticProven { Some((key, ii)) } else { None };
                }
                _ => {
                    if let Some((pkey, _)) = pending {
                        if !is_pure_reg_barrier_free(inst) {
                            pending = None;
                        } else {
                            let mut redefined = false;
                            for_each_mir_def(inst, |d| {
                                if pkey.mentions(d) { redefined = true; }
                            });
                            if redefined {
                                pending = None;
                            }
                        }
                    }
                }
            }
        }
        if killed_any {
            let mut idx = 0usize;
            bb.insts.retain(|_| {
                let keep = !dead[idx];
                idx += 1;
                keep
            });
        }
    }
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
                MirInst::ByteLoadLe { dst, base, byte_off, .. } | MirInst::ByteLoadBe { dst, base, byte_off, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *byte_off);
                }
                MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *index); inc(&mut uses, *val);
                }
                MirInst::ByteStoreLe { base, byte_off, val, .. } | MirInst::ByteStoreBe { base, byte_off, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *byte_off); inc(&mut uses, *val);
                }
                MirInst::BitRot { dst, val, count, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *val); inc(&mut uses, *count);
                }
                MirInst::MulHiU64 { dst, lhs, rhs } => {
                    inc(&mut defs, *dst); inc(&mut uses, *lhs); inc(&mut uses, *rhs);
                }
                MirInst::BitCtz64 { dst, src } | MirInst::BitCast { dst, src, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *src);
                }
                MirInst::CpuCaps { dst } => {
                    inc(&mut defs, *dst);
                }
                MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *byte_off); inc(&mut uses, *needle);
                }
                MirInst::Prefetch { base, byte_off } => {
                    inc(&mut uses, *base); inc(&mut uses, *byte_off);
                }
                MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *dst_buf); inc(&mut uses, *dst_off);
                    inc(&mut uses, *src_buf); inc(&mut uses, *src_off); inc(&mut uses, *len);
                }
                MirInst::Sha256Compress { dst, st, data, off, blocks, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *st); inc(&mut uses, *data); inc(&mut uses, *off); inc(&mut uses, *blocks);
                }
                MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *key); inc(&mut uses, *nonce); inc(&mut uses, *counter);
                    inc(&mut uses, *inp); inc(&mut uses, *in_off); inc(&mut uses, *out);
                    inc(&mut uses, *out_off); inc(&mut uses, *len);
                }
                MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *st); inc(&mut uses, *data); inc(&mut uses, *off);
                    inc(&mut uses, *blocks); inc(&mut uses, *hibit);
                }
                MirInst::Crc32Slice { dst, seed, data, off, len, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *seed); inc(&mut uses, *data); inc(&mut uses, *off); inc(&mut uses, *len);
                }
                MirInst::AeadChaCha20Poly1305 {
                    dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
                    inp, in_off, len, out, out_off, tag, tag_off, ..
                } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *key); inc(&mut uses, *key_off);
                    inc(&mut uses, *nonce); inc(&mut uses, *nonce_off);
                    inc(&mut uses, *aad); inc(&mut uses, *aad_off); inc(&mut uses, *aad_len);
                    inc(&mut uses, *inp); inc(&mut uses, *in_off); inc(&mut uses, *len);
                    inc(&mut uses, *out); inc(&mut uses, *out_off);
                    inc(&mut uses, *tag); inc(&mut uses, *tag_off);
                }
                MirInst::AesEnc { dst, state, state_off, rkey, rkey_off, .. }
                | MirInst::AesEncLast { dst, state, state_off, rkey, rkey_off, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *state); inc(&mut uses, *state_off);
                    inc(&mut uses, *rkey); inc(&mut uses, *rkey_off);
                }
                MirInst::AesKeyGen { dst, prev_key, prev_off, out_key, out_off, rcon, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *prev_key); inc(&mut uses, *prev_off);
                    inc(&mut uses, *out_key); inc(&mut uses, *out_off); inc(&mut uses, *rcon);
                }
                MirInst::VaesEnc4 { dst, blocks, blocks_off, rkey, rkey_off, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *blocks); inc(&mut uses, *blocks_off);
                    inc(&mut uses, *rkey); inc(&mut uses, *rkey_off);
                }
                MirInst::GhashMul { dst, acc, acc_off, h, h_off, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *acc); inc(&mut uses, *acc_off);
                    inc(&mut uses, *h); inc(&mut uses, *h_off);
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
                MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } | MirInst::ArenaFreeze { arena, .. } => inc(&mut uses, *arena),
                MirInst::ExtentPoolInit { dst, max_slots, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *max_slots);
                }
                MirInst::ExtentPoolDestroy { pool, .. } => inc(&mut uses, *pool),
                MirInst::ExtentMapRo { dst, pool, slot, fd, len, .. } => {
                    inc(&mut defs, *dst);
                    inc(&mut uses, *pool); inc(&mut uses, *slot); inc(&mut uses, *fd); inc(&mut uses, *len);
                }
                MirInst::ExtentUnmap { dst, pool, slot, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *pool); inc(&mut uses, *slot);
                }
                MirInst::ExtentSlice { dst, len_dst, pool, slot, off, len, .. } => {
                    inc(&mut defs, *dst); inc(&mut defs, *len_dst);
                    inc(&mut uses, *pool); inc(&mut uses, *slot); inc(&mut uses, *off); inc(&mut uses, *len);
                }
                MirInst::ArrayInit { dst, elems, .. } => {
                    inc(&mut defs, *dst);
                    for &e in elems { inc(&mut uses, e); }
                }
                MirInst::ArrayLoad { dst, base, index, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *index);
                }
                MirInst::ArrayStore { base, index, val, .. } => {
                    inc(&mut defs, *base); inc(&mut uses, *base); inc(&mut uses, *index); inc(&mut uses, *val);
                }
                MirInst::TableArrayLoad { dst, base, row, index, .. } => {
                    inc(&mut defs, *dst); inc(&mut uses, *base); inc(&mut uses, *row); inc(&mut uses, *index);
                }
                MirInst::TableArrayStore { base, row, index, val, .. } => {
                    inc(&mut uses, *base); inc(&mut uses, *row); inc(&mut uses, *index); inc(&mut uses, *val);
                }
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
                MirInst::Atomic { dst, buf, idx, val, desired, .. } => {
                    if let Some(d) = dst { inc(&mut defs, *d); }
                    if let Some(b) = buf { inc(&mut uses, *b); }
                    if let Some(i) = idx { inc(&mut uses, *i); }
                    if let Some(v) = val { inc(&mut uses, *v); }
                    if let Some(de) = desired { inc(&mut uses, *de); }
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
                    && matches!(f.vreg_types[xi], MirType::Prim(_) | MirType::Simd(_))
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
                        MirInst::SimdLoad { dst, base, index, col, ty, bounds, align, alias, span }
                            if *dst == t && *base != x && *index != x =>
                        {
                            Some(MirInst::SimdLoad {
                                dst: x, base: *base, index: *index, col: *col, ty: *ty,
                                bounds: *bounds, align: *align, alias: *alias, span: *span,
                            })
                        }
                        MirInst::SimdBroadcast { dst, scalar, ty } if *dst == t && *scalar != x => {
                            Some(MirInst::SimdBroadcast { dst: x, scalar: *scalar, ty: *ty })
                        }
                        MirInst::SimdFma { dst, a, b, c, ty } if *dst == t => {
                            Some(MirInst::SimdFma { dst: x, a: *a, b: *b, c: *c, ty: *ty })
                        }
                        MirInst::SimdBin { dst, op, lhs, rhs, ty } if *dst == t => {
                            Some(MirInst::SimdBin { dst: x, op: *op, lhs: *lhs, rhs: *rhs, ty: *ty })
                        }
                        MirInst::SimdUnary { dst, op, src, ty } if *dst == t => {
                            Some(MirInst::SimdUnary { dst: x, op: *op, src: *src, ty: *ty })
                        }
                        MirInst::SimdSelect { dst, mask, a, b, ty } if *dst == t && *mask != x => {
                            Some(MirInst::SimdSelect { dst: x, mask: *mask, a: *a, b: *b, ty: *ty })
                        }
                        MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span }
                            if *dst == t && *rhs != x =>
                        {
                            Some(MirInst::Binary {
                                dst: x, op: *op, lhs: *lhs, rhs: *rhs, ty: *ty,
                                no_overflow_proven: *no_overflow_proven, span: *span,
                            })
                        }
                        MirInst::Unary { dst, op, src, ty, span } if *dst == t => {
                            Some(MirInst::Unary { dst: x, op: *op, src: *src, ty: *ty, span: *span })
                        }
                        MirInst::Cast { dst, src, from, to, span } if *dst == t && *src != x => {
                            Some(MirInst::Cast { dst: x, src: *src, from: *from, to: *to, span: *span })
                        }
                        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span }
                            if *dst == t && *base != x && *byte_off != x =>
                        {
                            Some(MirInst::ByteLoadLe {
                                dst: x, base: *base, byte_off: *byte_off, width: *width,
                                bounds: *bounds, span: *span,
                            })
                        }
                        MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, span }
                            if *dst == t && *base != x && *byte_off != x =>
                        {
                            Some(MirInst::ByteLoadBe {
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
                        MirInst::MulHiU64 { dst, lhs, rhs }
                            if *dst == t && *lhs != x && *rhs != x =>
                        {
                            Some(MirInst::MulHiU64 { dst: x, lhs: *lhs, rhs: *rhs })
                        }
                        MirInst::BitCtz64 { dst, src }
                            if *dst == t && *src != x =>
                        {
                            Some(MirInst::BitCtz64 { dst: x, src: *src })
                        }
                        MirInst::BitCast { dst, src, from, to }
                            if *dst == t && *src != x =>
                        {
                            Some(MirInst::BitCast { dst: x, src: *src, from: *from, to: *to })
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

const INLINE_MAX_BLOCKS: usize = 36;
const INLINE_MAX_INSTS: usize = 340;
const INLINE_MAX_VREGS: usize = 320;
const INLINE_TINY_INSTS: usize = 32;
const INLINE_TOTAL_GROWTH_CAP: usize = 800;
const INLINE_CALLER_INST_BUDGET: usize = 4096;
const INLINE_CALLER_MAX_BLOCKS: usize = 1024;

struct InlineCandidate {
    inst_count: usize,
    param_written: Vec<bool>,
    len_vreg_used: Vec<bool>,
    vreg_referenced: Vec<bool>,
}

fn is_inline_param_ty(ty: &MirType) -> bool {
    match ty {
        MirType::Prim(_) | MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Struct(_) => true,
        MirType::Array { elem, len } => *len >= 1 && *len <= 32 && *elem != PrimType::Void,
        _ => false,
    }
}

fn is_inline_ret_ty(ty: &MirType) -> bool {
    matches!(ty, MirType::Prim(_) | MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Struct(_))
}

fn types_inline_compatible(caller_ty: &MirType, callee_ty: &MirType) -> bool {
    match (caller_ty, callee_ty) {
        (MirType::Prim(a), MirType::Prim(b)) => a == b,
        (MirType::Struct(a), MirType::Struct(b)) => a == b,
        (MirType::Array { elem: e1, len: n1 }, MirType::Array { elem: e2, len: n2 }) => e1 == e2 && n1 == n2,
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
                | MirInst::ArenaDestroy { .. }
                | MirInst::ArenaFreeze { .. }
                | MirInst::ExtentPoolInit { .. }
                | MirInst::ExtentPoolDestroy { .. }
                | MirInst::ExtentMapRo { .. }
                | MirInst::ExtentUnmap { .. }
                | MirInst::ExtentSlice { .. }
                | MirInst::OsCall { .. }
                | MirInst::Atomic { .. }
                | MirInst::LeaseEnter { .. }
                | MirInst::LeaseExit { .. }
                | MirInst::LoopHint { .. } => return None,
                MirInst::ArrayStore { base, index, val, .. } => {
                    mark_wr(&mut written, &mut referenced, *base);
                    mark_ref(&mut referenced, *index);
                    mark_ref(&mut referenced, *val);
                }
                MirInst::AggregateMake { dst, fields, ty } => {
                    if !matches!(ty, MirType::Struct(_)) { return None; }
                    mark_wr(&mut written, &mut referenced, *dst);
                    for &fld in fields { mark_ref(&mut referenced, fld); }
                }
                MirInst::AggregateGet { dst, agg, .. } => {
                    mark_wr(&mut written, &mut referenced, *dst);
                    mark_ref(&mut referenced, *agg);
                }
                MirInst::InoutWriteBack { param, val, ty } => {
                    if !matches!(ty, MirType::Prim(_) | MirType::Struct(_) | MirType::Array { .. }) {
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
        // Check valid target bounds; acyclicity verified below via 3-color DFS (supports nested-if DAGs where merge_bb < bi!)
        match bb.term {
            MirTerm::Goto(t) => {
                if (t as usize) >= nb { return None; }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                if (then_bb as usize) >= nb || (else_bb as usize) >= nb { return None; }
                mark_ref(&mut referenced, cond);
            }
            MirTerm::Return(r) => {
                if let Some(rv) = r { mark_ref(&mut referenced, rv); }
            }
            MirTerm::Trap(_) => return None,
        }
    }

    // 3-color DFS cycle check from entry block 0 (rejects any loop/cycle while allowing arbitrary acyclic DAGs!)
    let mut color = vec![0u8; nb]; // 0=unvisited, 1=visiting, 2=done
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    while let Some((u, exiting)) = stack.pop() {
        if exiting {
            color[u] = 2;
            continue;
        }
        if color[u] == 2 { continue; }
        if color[u] == 1 { return None; }
        color[u] = 1;
        stack.push((u, true));
        match callee.blocks[u].term {
            MirTerm::Goto(t) => {
                let ti = t as usize;
                if color[ti] == 1 { return None; }
                if color[ti] == 0 { stack.push((ti, false)); }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                for t in [then_bb as usize, else_bb as usize] {
                    if color[t] == 1 { return None; }
                    if color[t] == 0 { stack.push((t, false)); }
                }
            }
            _ => {}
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
        | MirInst::RodataSlice { .. } | MirInst::CpuCaps { .. } => {}
        MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. } | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. }
        | MirInst::AggregateGet { agg: src, .. } => f(*src),
        MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => { f(*lhs); f(*rhs); }
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => { f(*base); f(*index); }
        MirInst::ByteLoadLe { base, byte_off, .. } | MirInst::ByteLoadBe { base, byte_off, .. } => { f(*base); f(*byte_off); }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { f(*base); f(*index); f(*val); }
        MirInst::ByteStoreLe { base, byte_off, val, .. } | MirInst::ByteStoreBe { base, byte_off, val, .. } => { f(*base); f(*byte_off); f(*val); }
        MirInst::BitRot { val, count, .. } => { f(*val); f(*count); }
        MirInst::MulHiU64 { lhs, rhs, .. } => { f(*lhs); f(*rhs); }
        MirInst::BitCtz64 { src, .. } | MirInst::BitCast { src, .. } => f(*src),
        MirInst::SimdEqMaskU8 { base, byte_off, needle, .. } => { f(*base); f(*byte_off); f(*needle); }
        MirInst::Prefetch { base, byte_off } => { f(*base); f(*byte_off); }
        MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
            f(*dst_buf); f(*dst_off); f(*src_buf); f(*src_off); f(*len);
        }
        MirInst::Sha256Compress { st, data, off, blocks, .. } => {
            f(*st); f(*data); f(*off); f(*blocks);
        }
        MirInst::ChaCha20Xor { key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            f(*key); f(*nonce); f(*counter); f(*inp); f(*in_off); f(*out); f(*out_off); f(*len);
        }
        MirInst::Poly1305Blocks { st, data, off, blocks, hibit, .. } => {
            f(*st); f(*data); f(*off); f(*blocks); f(*hibit);
        }
        MirInst::Crc32Slice { seed, data, off, len, .. } => {
            f(*seed); f(*data); f(*off); f(*len);
        }
        MirInst::AeadChaCha20Poly1305 {
            key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, ..
        } => {
            f(*key); f(*key_off); f(*nonce); f(*nonce_off);
            f(*aad); f(*aad_off); f(*aad_len);
            f(*inp); f(*in_off); f(*len);
            f(*out); f(*out_off); f(*tag); f(*tag_off);
        }
        MirInst::AesEnc { state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { state, state_off, rkey, rkey_off, .. } => {
            f(*state); f(*state_off); f(*rkey); f(*rkey_off);
        }
        MirInst::AesKeyGen { prev_key, prev_off, out_key, out_off, rcon, .. } => {
            f(*prev_key); f(*prev_off); f(*out_key); f(*out_off); f(*rcon);
        }
        MirInst::VaesEnc4 { blocks, blocks_off, rkey, rkey_off, .. } => {
            f(*blocks); f(*blocks_off); f(*rkey); f(*rkey_off);
        }
        MirInst::GhashMul { acc, acc_off, h, h_off, .. } => {
            f(*acc); f(*acc_off); f(*h); f(*h_off);
        }
        MirInst::SimdFma { a, b, c, .. } => { f(*a); f(*b); f(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { f(*mask); f(*a); f(*b); }
        MirInst::Crc32c { acc, val, .. } => { f(*acc); f(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => f(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { f(*arena); f(*len); }
        MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } | MirInst::ArenaFreeze { arena, .. } => f(*arena),
        MirInst::ExtentPoolInit { max_slots, .. } => f(*max_slots),
        MirInst::ExtentPoolDestroy { pool, .. } => f(*pool),
        MirInst::ExtentMapRo { pool, slot, fd, len, .. } => {
            f(*pool); f(*slot); f(*fd); f(*len);
        }
        MirInst::ExtentUnmap { pool, slot, .. } => { f(*pool); f(*slot); }
        MirInst::ExtentSlice { pool, slot, off, len, .. } => {
            f(*pool); f(*slot); f(*off); f(*len);
        }
        MirInst::ArrayInit { elems, .. } => { for &e in elems { f(e); } }
        MirInst::ArrayLoad { base, index, .. } => { f(*base); f(*index); }
        MirInst::ArrayStore { base, index, val, .. } => { f(*base); f(*index); f(*val); }
        MirInst::TableArrayLoad { base, row, index, .. } => { f(*base); f(*row); f(*index); }
        MirInst::TableArrayStore { base, row, index, val, .. } => { f(*base); f(*row); f(*index); f(*val); }
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => { for &t in targets { f(t); } }
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => { for &a in args { f(a); } }
        MirInst::Atomic { buf, idx, val, desired, .. } => {
            if let Some(b) = buf { f(*b); }
            if let Some(i) = idx { f(*i); }
            if let Some(v) = val { f(*v); }
            if let Some(de) = desired { f(*de); }
        }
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
        MirInst::Unary { dst, op, src, ty, span } => Some(MirInst::Unary { dst: m(*dst), op: *op, src: m(*src), ty: *ty, span: *span }),
        MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span } => Some(MirInst::Binary {
            dst: m(*dst), op: *op, lhs: m(*lhs), rhs: m(*rhs), ty: *ty, no_overflow_proven: *no_overflow_proven, span: *span,
        }),
        MirInst::Cast { dst, src, from, to, span } => Some(MirInst::Cast { dst: m(*dst), src: m(*src), from: *from, to: *to, span: *span }),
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
        MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, span } => Some(MirInst::ByteLoadBe {
            dst: m(*dst), base: m(*base), byte_off: m(*byte_off), width: *width, bounds: *bounds, span: *span,
        }),
        MirInst::ByteStoreBe { base, byte_off, val, width, bounds, span } => Some(MirInst::ByteStoreBe {
            base: m(*base), byte_off: m(*byte_off), val: m(*val), width: *width, bounds: *bounds, span: *span,
        }),
        MirInst::BitRot { dst, val, count, is_left, is_u64 } => Some(MirInst::BitRot {
            dst: m(*dst), val: m(*val), count: m(*count), is_left: *is_left, is_u64: *is_u64,
        }),
        MirInst::MulHiU64 { dst, lhs, rhs } => Some(MirInst::MulHiU64 {
            dst: m(*dst), lhs: m(*lhs), rhs: m(*rhs),
        }),
        MirInst::BitCtz64 { dst, src } => Some(MirInst::BitCtz64 {
            dst: m(*dst), src: m(*src),
        }),
        MirInst::BitCast { dst, src, from, to } => Some(MirInst::BitCast {
            dst: m(*dst), src: m(*src), from: *from, to: *to,
        }),
        MirInst::CpuCaps { dst } => Some(MirInst::CpuCaps { dst: m(*dst) }),
        MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, bounds, span } => Some(MirInst::SimdEqMaskU8 {
            dst: m(*dst), base: m(*base), byte_off: m(*byte_off), needle: m(*needle), bounds: *bounds, span: *span,
        }),
        MirInst::Prefetch { base, byte_off } => Some(MirInst::Prefetch {
            base: m(*base), byte_off: m(*byte_off),
        }),
        MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, span } => Some(MirInst::MemCopy {
            dst: m(*dst), dst_buf: m(*dst_buf), dst_off: m(*dst_off),
            src_buf: m(*src_buf), src_off: m(*src_off), len: m(*len), span: *span,
        }),
        MirInst::Sha256Compress { dst, st, data, off, blocks, span } => Some(MirInst::Sha256Compress {
            dst: m(*dst), st: m(*st), data: m(*data), off: m(*off), blocks: m(*blocks), span: *span,
        }),
        MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, span } => Some(MirInst::ChaCha20Xor {
            dst: m(*dst), key: m(*key), nonce: m(*nonce), counter: m(*counter),
            inp: m(*inp), in_off: m(*in_off), out: m(*out), out_off: m(*out_off), len: m(*len), span: *span,
        }),
        MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, span } => Some(MirInst::Poly1305Blocks {
            dst: m(*dst), st: m(*st), data: m(*data), off: m(*off), blocks: m(*blocks), hibit: m(*hibit), span: *span,
        }),
        MirInst::Crc32Slice { dst, seed, data, off, len, is_ieee, span } => Some(MirInst::Crc32Slice {
            dst: m(*dst), seed: m(*seed), data: m(*data), off: m(*off), len: m(*len), is_ieee: *is_ieee, span: *span,
        }),
        MirInst::AeadChaCha20Poly1305 {
            dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, is_open, span,
        } => Some(MirInst::AeadChaCha20Poly1305 {
            dst: m(*dst), key: m(*key), key_off: m(*key_off), nonce: m(*nonce), nonce_off: m(*nonce_off),
            aad: m(*aad), aad_off: m(*aad_off), aad_len: m(*aad_len),
            inp: m(*inp), in_off: m(*in_off), len: m(*len),
            out: m(*out), out_off: m(*out_off), tag: m(*tag), tag_off: m(*tag_off),
            is_open: *is_open, span: *span,
        }),
        MirInst::AesEnc { dst, state, state_off, rkey, rkey_off, span } => Some(MirInst::AesEnc {
            dst: m(*dst), state: m(*state), state_off: m(*state_off), rkey: m(*rkey), rkey_off: m(*rkey_off), span: *span,
        }),
        MirInst::AesEncLast { dst, state, state_off, rkey, rkey_off, span } => Some(MirInst::AesEncLast {
            dst: m(*dst), state: m(*state), state_off: m(*state_off), rkey: m(*rkey), rkey_off: m(*rkey_off), span: *span,
        }),
        MirInst::AesKeyGen { dst, prev_key, prev_off, out_key, out_off, rcon, span } => Some(MirInst::AesKeyGen {
            dst: m(*dst), prev_key: m(*prev_key), prev_off: m(*prev_off), out_key: m(*out_key), out_off: m(*out_off), rcon: m(*rcon), span: *span,
        }),
        MirInst::VaesEnc4 { dst, blocks, blocks_off, rkey, rkey_off, is_last, span } => Some(MirInst::VaesEnc4 {
            dst: m(*dst), blocks: m(*blocks), blocks_off: m(*blocks_off), rkey: m(*rkey), rkey_off: m(*rkey_off), is_last: *is_last, span: *span,
        }),
        MirInst::GhashMul { dst, acc, acc_off, h, h_off, span } => Some(MirInst::GhashMul {
            dst: m(*dst), acc: m(*acc), acc_off: m(*acc_off), h: m(*h), h_off: m(*h_off), span: *span,
        }),
        MirInst::AggregateMake { dst, fields, ty } => Some(MirInst::AggregateMake {
            dst: m(*dst),
            fields: fields.iter().map(|&fld| m(fld)).collect(),
            ty: ty.clone(),
        }),
        MirInst::AggregateGet { dst, agg, field_idx, ty } => Some(MirInst::AggregateGet {
            dst: m(*dst),
            agg: m(*agg),
            field_idx: *field_idx,
            ty: ty.clone(),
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
        MirInst::ArrayInit { dst, elem, len, elems, repeat } => Some(MirInst::ArrayInit {
            dst: m(*dst), elem: *elem, len: *len, elems: elems.iter().map(|&e| m(e)).collect(), repeat: *repeat,
        }),
        MirInst::ArrayLoad { dst, base, index, elem, len, bounds, span } => Some(MirInst::ArrayLoad {
            dst: m(*dst), base: m(*base), index: m(*index), elem: *elem, len: *len, bounds: *bounds, span: *span,
        }),
        MirInst::ArrayStore { base, index, val, elem, len, bounds, span } => Some(MirInst::ArrayStore {
            base: m(*base), index: m(*index), val: m(*val), elem: *elem, len: *len, bounds: *bounds, span: *span,
        }),
        MirInst::TableArrayLoad { dst, base, row, col, index, elem, arr_len, bounds, span, .. } => Some(MirInst::TableArrayLoad {
            dst: m(*dst), base: m(*base), row: m(*row), col: *col, index: m(*index),
            elem: *elem, arr_len: *arr_len, bounds: *bounds, alias: AliasClass::MayAlias, span: *span,
        }),
        MirInst::TableArrayStore { base, row, col, index, val, elem, arr_len, bounds, span, .. } => Some(MirInst::TableArrayStore {
            base: m(*base), row: m(*row), col: *col, index: m(*index), val: m(*val),
            elem: *elem, arr_len: *arr_len, bounds: *bounds, alias: AliasClass::MayAlias, span: *span,
        }),
        // Forbidden instructions filtered out by `analyze_inline_candidate`
        MirInst::ArenaInit { .. }
        | MirInst::ArenaAllocSlice { .. }
        | MirInst::ArenaAllocTable { .. }
        | MirInst::ArenaReset { .. }
        | MirInst::ArenaDestroy { .. }
        | MirInst::ArenaFreeze { .. }
        | MirInst::ExtentPoolInit { .. }
        | MirInst::ExtentPoolDestroy { .. }
        | MirInst::ExtentMapRo { .. }
        | MirInst::ExtentUnmap { .. }
        | MirInst::ExtentSlice { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. }
        | MirInst::OsCall { .. }
        | MirInst::Atomic { .. } => None,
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
    // Count total call sites per function across the module so large/medium helpers called dozens of times
    // (e.g. `fp_mul`, `mod_add`, `p256_point_add_ws`) don't cause quadratic codegen bloat or compile-time spikes!
    let mut call_sites = vec![0usize; nfuncs];
    for f in &module.funcs {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, is_extern: false, .. } = inst {
                    if let Some(&cid) = name_to_id.get(callee) {
                        call_sites[cid] += 1;
                    }
                }
            }
        }
    }
    let mut candidates: Vec<Option<InlineCandidate>> = Vec::with_capacity(nfuncs);
    for (i, f) in module.funcs.iter().enumerate() {
        if is_rec[i] {
            candidates.push(None);
        } else {
            let cand = analyze_inline_candidate(f, fn_inout_masks).filter(|c| {
                c.inst_count <= INLINE_TINY_INSTS
                    || (call_sites[i] <= 4 && c.inst_count.saturating_mul(call_sites[i].max(1)) <= INLINE_TOTAL_GROWTH_CAP)
                    || (c.inst_count <= 96 && c.inst_count.saturating_mul(call_sites[i].max(1)) <= INLINE_TOTAL_GROWTH_CAP)
            });
            candidates.push(cand);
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
                        arg_unique[pi]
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

                    // Track untouched `inout` shadow locals (`p_local = Copy(p_param)` in bb 0) across the DAG
                    // so early-return `InoutWriteBack` on error paths before any mutation is cleanly elided!
                    let cnb = cf.blocks.len();
                    let mut inout_shadows: Vec<(VReg, VReg)> = Vec::new(); // (param_vreg, local_vreg)
                    if let Some(entry_bb) = cf.blocks.first() {
                        for inst in &entry_bb.insts {
                            if let MirInst::Copy { dst, src, .. } = *inst {
                                if cf.params.iter().any(|p| p.vreg == src && p.is_inout && is_value_inout_ty(&p.ty)) {
                                    inout_shadows.push((src, dst));
                                }
                            }
                        }
                    }
                    let n_sh = inout_shadows.len();
                    let mut dirty_in = vec![vec![false; n_sh]; cnb];
                    let mut dirty_out = vec![vec![false; n_sh]; cnb];
                    if n_sh > 0 {
                        for _ in 0..cnb {
                            let mut chg = false;
                            for cbi in 0..cnb {
                                let mut cur = dirty_in[cbi].clone();
                                for inst in &cf.blocks[cbi].insts {
                                    if cbi == 0 {
                                        if let MirInst::Copy { dst, src, .. } = *inst {
                                            if inout_shadows.iter().any(|&(pv, lv)| pv == src && lv == dst) {
                                                continue;
                                            }
                                        }
                                    }
                                    if let Some(d) = opt_inst_dst(inst) {
                                        for (si, &(_, lv)) in inout_shadows.iter().enumerate() {
                                            if d == lv { cur[si] = true; }
                                        }
                                    }
                                    if let MirInst::Call { callee: cname, args, is_extern: false, .. } = inst {
                                        if let Some(mask) = fn_inout_masks.get(cname.as_str()) {
                                            for (ai, &a) in args.iter().enumerate() {
                                                if mask.get(ai).copied().unwrap_or(false) {
                                                    for (si, &(_, lv)) in inout_shadows.iter().enumerate() {
                                                        if a == lv { cur[si] = true; }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                                if cur != dirty_out[cbi] {
                                    dirty_out[cbi] = cur;
                                    chg = true;
                                }
                                let succs: [Option<usize>; 2] = match cf.blocks[cbi].term {
                                    MirTerm::Goto(t) => [Some(t as usize), None],
                                    MirTerm::Branch { then_bb, else_bb, .. } => [Some(then_bb as usize), Some(else_bb as usize)],
                                    _ => [None, None],
                                };
                                for s_opt in succs.into_iter().flatten() {
                                    if s_opt < cnb {
                                        for si in 0..n_sh {
                                            if dirty_out[cbi][si] && !dirty_in[s_opt][si] {
                                                dirty_in[s_opt][si] = true;
                                                chg = true;
                                            }
                                        }
                                    }
                                }
                            }
                            if !chg { break; }
                        }
                    }

                    for (cbi, cbb) in cf.blocks.iter().enumerate() {
                        let new_id = callee_base_bb + (cbi as BlockId);
                        let mut new_insts = Vec::with_capacity(cbb.insts.len() + 1);
                        let mut cur_dirty = dirty_in[cbi].clone();
                        for cinst in &cbb.insts {
                            if let MirInst::InoutWriteBack { param, val, .. } = *cinst {
                                if let Some(si) = inout_shadows.iter().position(|&(pv, lv)| pv == param && lv == val) {
                                    let pi_unique = cf.params.iter()
                                        .position(|p| p.vreg == param)
                                        .map(|pi| arg_unique[pi])
                                        .unwrap_or(false);
                                    if !cur_dirty[si] && pi_unique {
                                        continue; // Shadow local untouched on all paths & non-aliased -> writeback is a no-op!
                                    }
                                }
                            }
                            if !(cbi == 0 && matches!(*cinst, MirInst::Copy { dst, src, .. } if inout_shadows.iter().any(|&(pv, lv)| pv == src && lv == dst))) {
                                if let Some(d) = opt_inst_dst(cinst) {
                                    for (si, &(_, lv)) in inout_shadows.iter().enumerate() {
                                        if d == lv { cur_dirty[si] = true; }
                                    }
                                }
                                if let MirInst::Call { callee: cname, args, is_extern: false, .. } = cinst {
                                    if let Some(mask) = fn_inout_masks.get(cname.as_str()) {
                                        for (ai, &a) in args.iter().enumerate() {
                                            if mask.get(ai).copied().unwrap_or(false) {
                                                for (si, &(_, lv)) in inout_shadows.iter().enumerate() {
                                                    if a == lv { cur_dirty[si] = true; }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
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

/// Canonicalize CFG block order into Reverse Post-Order (RPO) from entry block `0`,
/// stripping unreachable blocks and remapping all `MirTerm` targets & `LoopHint.header` IDs.
/// Guarantees every natural loop header precedes its body/latch (`hdr <= tail`) after inlining.
fn renumber_blocks_rpo(f: &mut MirFn) {
    let nb = f.blocks.len();
    if nb <= 1 {
        return;
    }
    let mut visited = vec![false; nb];
    let mut postorder: Vec<usize> = Vec::with_capacity(nb);
    // Iterative DFS post-order: visit `else_bb` before `then_bb` so RPO places `then_bb` immediately after header
    let mut stack: Vec<(usize, bool)> = Vec::with_capacity(nb);
    stack.push((0, false));
    while let Some((u, expanded)) = stack.pop() {
        if expanded {
            postorder.push(u);
            continue;
        }
        if visited[u] {
            continue;
        }
        visited[u] = true;
        stack.push((u, true));
        match f.blocks[u].term {
            MirTerm::Goto(t) => {
                let ti = t as usize;
                if ti < nb && !visited[ti] {
                    stack.push((ti, false));
                }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                let ti = then_bb as usize;
                let ei = else_bb as usize;
                if ti < nb && !visited[ti] {
                    stack.push((ti, false));
                }
                if ei < nb && !visited[ei] {
                    stack.push((ei, false));
                }
            }
            _ => {}
        }
    }
    postorder.reverse();
    let new_nb = postorder.len();
    let mut old_to_new: Vec<Option<BlockId>> = vec![None; nb];
    for (new_i, &old_i) in postorder.iter().enumerate() {
        old_to_new[old_i] = Some(new_i as BlockId);
    }
    let already_ordered = new_nb == nb && postorder.iter().enumerate().all(|(i, &o)| i == o);
    if already_ordered {
        return;
    }
    let mut old_blocks: Vec<Option<MirBlock>> = f.blocks.drain(..).map(Some).collect();
    let mut new_blocks = Vec::with_capacity(new_nb);
    for (new_i, &old_i) in postorder.iter().enumerate() {
        let mut bb = old_blocks[old_i].take().unwrap();
        bb.id = new_i as BlockId;
        bb.insts.retain_mut(|inst| {
            if let MirInst::LoopHint { header, .. } = inst {
                if let Some(nh) = old_to_new.get(*header as usize).and_then(|&x| x) {
                    *header = nh;
                    true
                } else {
                    false
                }
            } else {
                true
            }
        });
        bb.term = match bb.term {
            MirTerm::Goto(t) => MirTerm::Goto(old_to_new[t as usize].unwrap()),
            MirTerm::Branch { cond, then_bb, else_bb } => MirTerm::Branch {
                cond,
                then_bb: old_to_new[then_bb as usize].unwrap(),
                else_bb: old_to_new[else_bb as usize].unwrap(),
            },
            other => other,
        };
        new_blocks.push(bb);
    }
    f.blocks = new_blocks;
}

/// Whole-program reachability dead-function elimination for executable/exported builds (`raisin build`).
/// Roots on `main` + any `@export` symbol; if a module has neither (library/test object), leaves all
/// functions intact. Returns the number of pruned unreachable functions.
pub fn prune_unreachable_funcs(module: &mut MirModule) -> usize {
    prune_unreachable_funcs_mode(module, false)
}

pub fn prune_unreachable_funcs_mode(module: &mut MirModule, keep_local_defs: bool) -> usize {
    let n = module.funcs.len();
    let mut name_to_id: HashMap<String, usize> = HashMap::with_capacity(n);
    let mut roots: Vec<usize> = Vec::new();
    for (i, f) in module.funcs.iter().enumerate() {
        name_to_id.insert(f.name.clone(), i);
        if f.name == "main"
            || f.export_sym.is_some()
            || (keep_local_defs && !f.name.starts_with("__m") && !f.is_test)
        {
            roots.push(i);
        }
    }
    if roots.is_empty() {
        return 0;
    }
    let mut reachable = vec![false; n];
    let mut work = Vec::with_capacity(n);
    for r in roots {
        if !reachable[r] {
            reachable[r] = true;
            work.push(r);
        }
    }
    while let Some(fi) = work.pop() {
        for bb in &module.funcs[fi].blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, is_extern: false, .. } = inst {
                    if let Some(&cid) = name_to_id.get(callee) {
                        if !reachable[cid] {
                            reachable[cid] = true;
                            work.push(cid);
                        }
                    }
                }
            }
        }
    }
    let before = module.funcs.len();
    let mut idx = 0usize;
    module.funcs.retain(|_| {
        let keep = reachable[idx];
        idx += 1;
        keep
    });
    before - module.funcs.len()
}

/// Whole-function Struct Scalar Replacement of Aggregates (SROA):
/// Replaces any non-escaping local struct VReg (whose fields are all primitives and which is only
/// accessed via `AggregateMake`, `AggregateGet`, and eligible struct `Copy`s — never passed to
/// remaining `Call`/`Return`/`InoutWriteBack`) with `k` scalar VRegs so downstream copy-prop,
/// DCE, and register allocation keep every field (`FrameHeader`, `DirScanState`, `ExactIoCursor`)
/// directly in CPU registers with ZERO stack struct copies!
fn sroa_struct_vregs(
    f: &mut MirFn,
    struct_layouts: &std::collections::BTreeMap<String, MirStructLayout>,
    stats: &mut OptStats,
) {
    let orig_n = f.vreg_types.len();
    if orig_n == 0 || struct_layouts.is_empty() {
        return;
    }
    let mut eligible = vec![false; orig_n];
    let mut any_cand = false;
    for (i, ty) in f.vreg_types.iter().enumerate() {
        if let MirType::Struct(ref sname) = *ty {
            if let Some(sl) = struct_layouts.get(sname) {
                if !sl.fields.is_empty() && sl.fields.len() <= 8
                    && sl.fields.iter().all(|(_, fty)| matches!(fty, MirType::Prim(_)))
                {
                    eligible[i] = true;
                    any_cand = true;
                }
            }
        }
    }
    if !any_cand {
        return;
    }
    for p in &f.params {
        let pi = p.vreg as usize;
        if pi < orig_n { eligible[pi] = false; }
    }

    let mut has_def = vec![false; orig_n];
    let mut copy_edges: Vec<(usize, usize)> = Vec::new();

    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::AggregateMake { dst, fields, ty } => {
                    let di = *dst as usize;
                    if di < orig_n && eligible[di] {
                        let ok_len = match ty {
                            MirType::Struct(ref sn) => struct_layouts.get(sn).map(|sl| sl.fields.len() == fields.len()).unwrap_or(false),
                            _ => false,
                        };
                        if ok_len && f.vreg_types[di] == *ty {
                            has_def[di] = true;
                        } else {
                            eligible[di] = false;
                        }
                    }
                    for &fld in fields {
                        let fi = fld as usize;
                        if fi < orig_n { eligible[fi] = false; }
                    }
                }
                MirInst::AggregateGet { dst, agg, field_idx, .. } => {
                    let di = *dst as usize;
                    if di < orig_n { eligible[di] = false; }
                    let ai = *agg as usize;
                    if ai < orig_n && eligible[ai] {
                        let ok_idx = match &f.vreg_types[ai] {
                            MirType::Struct(sn) => struct_layouts.get(sn).map(|sl| (*field_idx as usize) < sl.fields.len()).unwrap_or(false),
                            _ => false,
                        };
                        if !ok_idx { eligible[ai] = false; }
                    }
                }
                MirInst::Copy { dst, src, .. } => {
                    let (di, si) = (*dst as usize, *src as usize);
                    if di < orig_n && si < orig_n && (eligible[di] || eligible[si]) {
                        if eligible[di] && eligible[si] && f.vreg_types[di] == f.vreg_types[si] {
                            has_def[di] = true;
                            copy_edges.push((di, si));
                        } else {
                            eligible[di] = false;
                            eligible[si] = false;
                        }
                    }
                }
                other => {
                    visit_inst_uses(other, |u| {
                        let ui = u as usize;
                        if ui < orig_n { eligible[ui] = false; }
                    });
                    if let Some(d) = opt_inst_dst(other) {
                        let di = d as usize;
                        if di < orig_n { eligible[di] = false; }
                    }
                    if let MirInst::InoutWriteBack { param, val, .. } = other {
                        if (*param as usize) < orig_n { eligible[*param as usize] = false; }
                        if (*val as usize) < orig_n { eligible[*val as usize] = false; }
                    }
                }
            }
        }
        match bb.term {
            MirTerm::Branch { cond, .. } => {
                if (cond as usize) < orig_n { eligible[cond as usize] = false; }
            }
            MirTerm::Return(Some(r)) => {
                if (r as usize) < orig_n { eligible[r as usize] = false; }
            }
            _ => {}
        }
    }

    for i in 0..orig_n {
        if eligible[i] && !has_def[i] {
            eligible[i] = false;
        }
    }
    loop {
        let mut chg = false;
        for &(d, s) in &copy_edges {
            // If `d` is no longer eligible, `s` (which is copied into non-SROA `d`) cannot be SROA'd either!
            if !eligible[d] && eligible[s] {
                eligible[s] = false;
                chg = true;
            }
        }
        if !chg { break; }
    }

    let mut scalar_slots: Vec<Option<Vec<(VReg, MirType)>>> = vec![None; orig_n];
    let mut replaced_any = false;
    for i in 0..orig_n {
        if !eligible[i] { continue; }
        let sname = match &f.vreg_types[i] {
            MirType::Struct(sn) => sn.clone(),
            _ => continue,
        };
        let Some(sl) = struct_layouts.get(&sname) else { continue; };
        let mut fields_vregs = Vec::with_capacity(sl.fields.len());
        for (_, fty) in &sl.fields {
            let nv = f.vreg_types.len() as VReg;
            f.vreg_types.push(fty.clone());
            fields_vregs.push((nv, fty.clone()));
        }
        scalar_slots[i] = Some(fields_vregs);
        replaced_any = true;
    }
    if !replaced_any {
        return;
    }

    for bb in &mut f.blocks {
        let mut new_insts = Vec::with_capacity(bb.insts.len() + 8);
        for inst in bb.insts.drain(..) {
            match inst {
                MirInst::AggregateMake { dst, fields, .. }
                    if (dst as usize) < orig_n && scalar_slots[dst as usize].is_some() =>
                {
                    let slots = scalar_slots[dst as usize].as_ref().unwrap();
                    for (fi, &(sv, ref fty)) in slots.iter().enumerate() {
                        new_insts.push(MirInst::Copy { dst: sv, src: fields[fi], ty: fty.clone() });
                    }
                    stats.copies_propagated += 1;
                }
                MirInst::AggregateGet { dst, agg, field_idx, ty }
                    if (agg as usize) < orig_n && scalar_slots[agg as usize].is_some() =>
                {
                    let (sv, _) = &scalar_slots[agg as usize].as_ref().unwrap()[field_idx as usize];
                    new_insts.push(MirInst::Copy { dst, src: *sv, ty });
                    stats.copies_propagated += 1;
                }
                MirInst::Copy { dst, src, .. }
                    if (dst as usize) < orig_n
                        && (src as usize) < orig_n
                        && scalar_slots[dst as usize].is_some()
                        && scalar_slots[src as usize].is_some() =>
                {
                    if dst != src {
                        let dslots = scalar_slots[dst as usize].as_ref().unwrap();
                        let sslots = scalar_slots[src as usize].as_ref().unwrap();
                        for fi in 0..dslots.len() {
                            new_insts.push(MirInst::Copy {
                                dst: dslots[fi].0,
                                src: sslots[fi].0,
                                ty: dslots[fi].1.clone(),
                            });
                        }
                    }
                    stats.copies_propagated += 1;
                }
                other => new_insts.push(other),
            }
        }
        bb.insts = new_insts;
    }
}

    /// Wave-27 (`PLT-031`): Helper to remap VRegs inside a cloned single-block loop body instruction.
    fn remap_unroll_inst(inst: &MirInst, vmap: &HashMap<VReg, VReg>) -> Option<MirInst> {
        let rm = |v: VReg| -> VReg { *vmap.get(&v).unwrap_or(&v) };
        Some(match inst.clone() {
            MirInst::ConstInt { dst, ty, val } => MirInst::ConstInt { dst: rm(dst), ty, val },
            MirInst::ConstFloat { dst, ty, bits } => MirInst::ConstFloat { dst: rm(dst), ty, bits },
            MirInst::ConstBool { dst, val } => MirInst::ConstBool { dst: rm(dst), val },
            MirInst::Copy { dst, src, ty } => MirInst::Copy { dst: rm(dst), src: rm(src), ty },
            MirInst::Unary { dst, op, src, ty, span } => MirInst::Unary { dst: rm(dst), op, src: rm(src), ty, span },
            MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span } => MirInst::Binary {
                dst: rm(dst), op, lhs: rm(lhs), rhs: rm(rhs), ty, no_overflow_proven, span,
            },
            MirInst::Cast { dst, src, from, to, span } => MirInst::Cast { dst: rm(dst), src: rm(src), from, to, span },
            MirInst::SliceLen { dst, slice } => MirInst::SliceLen { dst: rm(dst), slice: rm(slice) },
            MirInst::Load { dst, base, index, elem, col, bounds, align, alias, span } => MirInst::Load {
                dst: rm(dst), base: rm(base), index: rm(index), elem, col, bounds, align, alias, span,
            },
            MirInst::Store { base, index, val, elem, col, bounds, align, alias, span } => MirInst::Store {
                base: rm(base), index: rm(index), val: rm(val), elem, col, bounds, align, alias, span,
            },
            MirInst::ArrayLoad { dst, base, index, elem, len, bounds, span } => MirInst::ArrayLoad {
                dst: rm(dst), base: rm(base), index: rm(index), elem, len, bounds, span,
            },
            MirInst::ArrayStore { base, index, val, elem, len, bounds, span } => MirInst::ArrayStore {
                base: rm(base), index: rm(index), val: rm(val), elem, len, bounds, span,
            },
            MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span } => MirInst::ByteLoadLe {
                dst: rm(dst), base: rm(base), byte_off: rm(byte_off), width, bounds, span,
            },
            MirInst::ByteStoreLe { base, byte_off, val, width, bounds, span } => MirInst::ByteStoreLe {
                base: rm(base), byte_off: rm(byte_off), val: rm(val), width, bounds, span,
            },
            MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, span } => MirInst::ByteLoadBe {
                dst: rm(dst), base: rm(base), byte_off: rm(byte_off), width, bounds, span,
            },
            MirInst::ByteStoreBe { base, byte_off, val, width, bounds, span } => MirInst::ByteStoreBe {
                base: rm(base), byte_off: rm(byte_off), val: rm(val), width, bounds, span,
            },
            MirInst::BitRot { dst, val, count, is_left, is_u64 } => MirInst::BitRot {
                dst: rm(dst), val: rm(val), count: rm(count), is_left, is_u64,
            },
            MirInst::MulHiU64 { dst, lhs, rhs } => MirInst::MulHiU64 { dst: rm(dst), lhs: rm(lhs), rhs: rm(rhs) },
            MirInst::BitCtz64 { dst, src } => MirInst::BitCtz64 { dst: rm(dst), src: rm(src) },
            MirInst::BitCast { dst, src, from, to } => MirInst::BitCast { dst: rm(dst), src: rm(src), from, to },
            MirInst::Crc32c { dst, acc, val, is_u64 } => MirInst::Crc32c { dst: rm(dst), acc: rm(acc), val: rm(val), is_u64 },
            _ => return None,
        })
    }

/// Wave-27 (`PLT-031`): O3 Constant-Trip Single-Block Loop Unrolling:
/// - Full unroll for `2 <= N <= 16` (`N * body_len <= 320`, e.g., `chacha20` 10-round loop & `sha256` 8-word loops).
/// - 4x partial unroll for `N in {32, 48, 64}` integer/crypto loops (`body_len <= 64`, e.g., `sha256` 64-round loop).
fn unroll_const_loops(f: &mut MirFn, stats: &mut OptStats) -> bool {
    if f.is_test || f.expect_trap || f.blocks.len() < 3 {
        return false;
    }
    let nregs = f.vreg_types.len();
    let nb = f.blocks.len();
    let mut def_cnt = vec![0u32; nregs];
    let mut const_u64: Vec<Option<u64>> = vec![None; nregs];
    let mut preds = vec![0usize; nb];
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::ConstInt { dst, ty: PrimType::U64, val } = *inst {
                if (dst as usize) < nregs {
                    def_cnt[dst as usize] += 1;
                    const_u64[dst as usize] = Some(val);
                }
            } else {
                for_each_mir_def(inst, |d| {
                    if (d as usize) < nregs {
                        def_cnt[d as usize] += 1;
                        const_u64[d as usize] = None;
                    }
                });
            }
        }
        match b.term {
            MirTerm::Goto(t) if (t as usize) < nb => preds[t as usize] += 1,
            MirTerm::Branch { then_bb, else_bb, .. } => {
                if (then_bb as usize) < nb { preds[then_bb as usize] += 1; }
                if (else_bb as usize) < nb { preds[else_bb as usize] += 1; }
            }
            _ => {}
        }
    }
    for i in 0..nregs {
        if def_cnt[i] != 1 { const_u64[i] = None; }
    }

    let mut did_any = false;
    let mut modified_bbs: std::collections::HashSet<BlockId> = std::collections::HashSet::new();

    for pre_bi in 0..nb {
        if modified_bbs.contains(&(pre_bi as BlockId)) { continue; }
        let hint = f.blocks[pre_bi].insts.iter().enumerate().find_map(|(hi, inst)| {
            if let MirInst::LoopHint { header, iv, start, end, step: 1, inclusive: false } = *inst {
                Some((hi, header, iv, start, end))
            } else { None }
        });
        let Some((hint_idx, header, iv, start, end)) = hint else { continue; };
        let h_bi = header as usize;
        if h_bi >= nb || preds[h_bi] != 2 || modified_bbs.contains(&header) { continue; }
        if !matches!(f.blocks[pre_bi].term, MirTerm::Goto(t) if t == header) { continue; }
        let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = f.blocks[h_bi].term else { continue; };
        let b_bi = body_bb as usize;
        if b_bi >= nb || b_bi == pre_bi || b_bi == h_bi || preds[b_bi] != 1 || modified_bbs.contains(&body_bb) { continue; }
        if !matches!(f.blocks[b_bi].term, MirTerm::Goto(t) if t == header) { continue; }
        if f.blocks[h_bi].insts.len() != 1 { continue; }
        let hdr_ok = matches!(
            f.blocks[h_bi].insts[0],
            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
                if dst == cond && lhs == iv && rhs == end
        );
        if !hdr_ok { continue; }

        // Resolve constant `start_val` and `end_val` (`start_val < end_val`, supports `for i in 16..64` too!)
        let start_val = const_u64.get(start as usize).copied().flatten().or_else(|| {
            let mut iv_c: Option<u64> = None;
            let mut cmap: HashMap<VReg, u64> = HashMap::new();
            for inst in &f.blocks[pre_bi].insts {
                match *inst {
                    MirInst::ConstInt { dst, val, ty: PrimType::U64 } => {
                        cmap.insert(dst, val);
                        if dst == iv { iv_c = Some(val); }
                    }
                    MirInst::Copy { dst, src, .. } if dst == iv => { iv_c = cmap.get(&src).copied(); }
                    ref other => {
                        for_each_mir_def(other, |d| { if d == iv { iv_c = None; } cmap.remove(&d); });
                    }
                }
            }
            iv_c
        });
        let Some(start_v) = start_val else { continue; };
        let Some(end_v) = const_u64.get(end as usize).copied().flatten() else { continue; };
        if end_v <= start_v { continue; }
        let trip = end_v - start_v;
        let full_unroll = (2..=16).contains(&trip);
        let partial4_unroll = matches!(trip, 32 | 48 | 64);
        if !full_unroll && !partial4_unroll { continue; }

        let b_insts = &f.blocks[b_bi].insts;
        if b_insts.is_empty() { continue; }
        // Skip FP vector loops on partial unroll so AVX-512 auto-vectorizer handles them!
        if partial4_unroll && b_insts.iter().any(|i| matches!(
            i,
            MirInst::Load { elem: PrimType::F32 | PrimType::F64, .. }
                | MirInst::Store { elem: PrimType::F32 | PrimType::F64, .. }
        )) {
            continue;
        }
        // Identify trailing `iv = iv +% 1` step (1 or 2 instructions)
        let strip_n = if let Some(MirInst::Binary { dst, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. }) = b_insts.last() {
            if *dst == iv && *lhs == iv && const_u64.get(*rhs as usize).copied().flatten() == Some(1) { 1 } else { 0 }
        } else if b_insts.len() >= 2 {
            match (&b_insts[b_insts.len() - 2], b_insts.last().unwrap()) {
                (
                    MirInst::Binary { dst: t, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. },
                    MirInst::Copy { dst, src, .. },
                ) if *dst == iv && *src == *t && *lhs == iv && const_u64.get(*rhs as usize).copied().flatten() == Some(1) => 2,
                _ => 0,
            }
        } else { 0 };
        if strip_n == 0 { continue; }
        let core_insts = &b_insts[..b_insts.len() - strip_n];
        if full_unroll && (trip as usize) * core_insts.len() > 640 { continue; }
        if partial4_unroll && core_insts.len() > 80 { continue; }

        // Ensure every instruction in `core_insts` is clone-safe, doesn't mutate `iv`/`end`, and identify local temps vs loop-carried vars!
        let mut ok_body = true;
        let mut body_defs: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        for inst in core_insts {
            if remap_unroll_inst(inst, &HashMap::new()).is_none() {
                ok_body = false;
                break;
            }
            for_each_mir_def(inst, |d| {
                if d == iv || d == end { ok_body = false; }
                body_defs.insert(d);
            });
            if !ok_body { break; }
        }
        if !ok_body { continue; }

        // Only clone VRegs that are strictly body-local (def-only inside `core_insts` and NOT used outside `body_bb` and NOT read-before-def!)
        let mut read_before_def: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        let mut seen_def: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        let mut def_count_body: HashMap<VReg, u32> = HashMap::new();
        for inst in core_insts {
            visit_inst_uses(inst, |u| {
                if body_defs.contains(&u) && !seen_def.contains(&u) {
                    read_before_def.insert(u);
                }
            });
            for_each_mir_def(inst, |d| {
                seen_def.insert(d);
                *def_count_body.entry(d).or_default() += 1;
            });
        }
        let mut used_outside: std::collections::HashSet<VReg> = std::collections::HashSet::new();
        for (obi, oblk) in f.blocks.iter().enumerate() {
            if obi == b_bi { continue; }
            for inst in &oblk.insts {
                visit_inst_uses(inst, |u| { if body_defs.contains(&u) { used_outside.insert(u); } });
            }
            match oblk.term {
                MirTerm::Branch { cond: c, .. } if body_defs.contains(&c) => { used_outside.insert(c); }
                MirTerm::Return(Some(r)) if body_defs.contains(&r) => { used_outside.insert(r); }
                _ => {}
            }
        }
        let local_temps: Vec<VReg> = body_defs
            .iter()
            .copied()
            .filter(|v| !read_before_def.contains(v) && !used_outside.contains(v) && def_count_body.get(v).copied() == Some(1))
            .collect();
        let core_clone: Vec<MirInst> = core_insts.to_vec();

        if full_unroll {
            // Remove LoopHint from preheader and splice `trip` straight-line copies (`start_v..end_v`) + `iv = end_v; Goto(exit_bb)`!
            f.blocks[pre_bi].insts.remove(hint_idx);
            for iter_k in start_v..end_v {
                let k_vr = f.vreg_types.len() as VReg;
                f.vreg_types.push(MirType::Prim(PrimType::U64));
                f.blocks[pre_bi].insts.push(MirInst::ConstInt { dst: k_vr, ty: PrimType::U64, val: iter_k });
                let mut vmap: HashMap<VReg, VReg> = HashMap::with_capacity(local_temps.len() + 1);
                vmap.insert(iv, k_vr);
                for &lt in &local_temps {
                    let nv = f.vreg_types.len() as VReg;
                    f.vreg_types.push(f.vreg_types[lt as usize].clone());
                    vmap.insert(lt, nv);
                }
                for inst in &core_clone {
                    f.blocks[pre_bi].insts.push(remap_unroll_inst(inst, &vmap).unwrap());
                }
            }
            f.blocks[pre_bi].insts.push(MirInst::ConstInt { dst: iv, ty: PrimType::U64, val: end_v });
            f.blocks[pre_bi].term = MirTerm::Goto(exit_bb);
            modified_bbs.insert(pre_bi as BlockId);
            modified_bbs.insert(header);
            modified_bbs.insert(body_bb);
            stats.const_folded += trip as usize;
            did_any = true;
        } else {
            // 8x partial unroll for `trip == 64` (eliminates ALL 8-variable state rotation moves in SHA-256!),
            // 4x partial unroll for `trip in {32, 48}`!
            let factor: u64 = if trip == 64 && core_clone.len() <= 56 { 8 } else { 4 };
            f.blocks[pre_bi].insts.remove(hint_idx);
            let mut new_body = Vec::with_capacity(core_clone.len() * (factor as usize) + 24);
            for u in 0u64..factor {
                let mut vmap: HashMap<VReg, VReg> = HashMap::with_capacity(local_temps.len() + 1);
                if u > 0 {
                    let c_vr = f.vreg_types.len() as VReg;
                    f.vreg_types.push(MirType::Prim(PrimType::U64));
                    let iv_u = f.vreg_types.len() as VReg;
                    f.vreg_types.push(MirType::Prim(PrimType::U64));
                    new_body.push(MirInst::ConstInt { dst: c_vr, ty: PrimType::U64, val: u });
                    new_body.push(MirInst::Binary {
                        dst: iv_u, op: BinOp::AddWrap, lhs: iv, rhs: c_vr,
                        ty: PrimType::U64, no_overflow_proven: true, span: Span::default(),
                    });
                    vmap.insert(iv, iv_u);
                }
                for &lt in &local_temps {
                    let nv = f.vreg_types.len() as VReg;
                    f.vreg_types.push(f.vreg_types[lt as usize].clone());
                    vmap.insert(lt, nv);
                }
                for inst in &core_clone {
                    new_body.push(remap_unroll_inst(inst, &vmap).unwrap());
                }
            }
            let cf = f.vreg_types.len() as VReg;
            f.vreg_types.push(MirType::Prim(PrimType::U64));
            new_body.push(MirInst::ConstInt { dst: cf, ty: PrimType::U64, val: factor });
            new_body.push(MirInst::Binary {
                dst: iv, op: BinOp::AddWrap, lhs: iv, rhs: cf,
                ty: PrimType::U64, no_overflow_proven: true, span: Span::default(),
            });
            f.blocks[b_bi].insts = new_body;
            modified_bbs.insert(pre_bi as BlockId);
            modified_bbs.insert(header);
            modified_bbs.insert(body_bb);
            stats.const_folded += factor as usize;
            did_any = true;
        }
    }
    did_any
}

/// Wave-27 (`PLT-031`): Scalar Replacement of Aggregates (SROA) for non-escaping small fixed `Array<Prim, N<=16>`
/// accessed exclusively with compile-time constant indices `0..N` (e.g., `chacha20` `[u32; 16]` state!).
fn sroa_small_arrays(
    f: &mut MirFn,
    fn_inout_masks: &HashMap<String, Vec<bool>>,
    stats: &mut OptStats,
) -> bool {
    let orig_n = f.vreg_types.len();
    if orig_n == 0 {
        return false;
    }
    let mut eligible = vec![false; orig_n];
    let mut any_cand = false;
    for (i, ty) in f.vreg_types.iter().enumerate() {
        if let MirType::Array { elem, len } = *ty {
            if elem != PrimType::Void && (1..=16).contains(&len) {
                eligible[i] = true;
                any_cand = true;
            }
        }
    }
    if !any_cand {
        return false;
    }
    for p in &f.params {
        if (p.vreg as usize) < orig_n { eligible[p.vreg as usize] = false; }
    }

    // Collect single-def U64 constant indices (including single-def Copy chains)
    let (defs, _) = count_defs_and_uses_exhaustive(f, fn_inout_masks, orig_n);
    let mut const_u64: Vec<Option<u64>> = vec![None; orig_n];
    for bb in &f.blocks {
        for inst in &bb.insts {
            if let MirInst::ConstInt { dst, ty: PrimType::U64, val } = *inst {
                if (dst as usize) < orig_n && defs[dst as usize] == 1 {
                    const_u64[dst as usize] = Some(val);
                }
            }
        }
    }
    for _ in 0..2 {
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::Copy { dst, src, .. } = *inst {
                    let (di, si) = (dst as usize, src as usize);
                    if di < orig_n && si < orig_n && defs[di] == 1 && const_u64[di].is_none() {
                        const_u64[di] = const_u64[si];
                    }
                }
            }
        }
    }

    let mut has_init = vec![false; orig_n];
    let mut copy_edges: Vec<(usize, usize)> = Vec::new();
    for bb in &f.blocks {
        for inst in &bb.insts {
            match inst {
                MirInst::ArrayInit { dst, elem, len, elems, repeat } => {
                    let di = *dst as usize;
                    if di < orig_n && eligible[di] {
                        let ok = f.vreg_types[di] == MirType::Array { elem: *elem, len: *len }
                            && ((*repeat && elems.len() == 1) || (!*repeat && elems.len() == *len as usize));
                        if ok { has_init[di] = true; } else { eligible[di] = false; }
                    }
                    for &e in elems {
                        if (e as usize) < orig_n { eligible[e as usize] = false; }
                    }
                }
                MirInst::ArrayLoad { dst, base, index, len, .. } => {
                    if (*dst as usize) < orig_n { eligible[*dst as usize] = false; }
                    let bi = *base as usize;
                    if bi < orig_n && eligible[bi] {
                        let ok_idx = const_u64.get(*index as usize).copied().flatten().is_some_and(|k| k < *len as u64);
                        if !ok_idx { eligible[bi] = false; }
                    }
                }
                MirInst::ArrayStore { base, index, val, len, .. } => {
                    if (*val as usize) < orig_n { eligible[*val as usize] = false; }
                    let bi = *base as usize;
                    if bi < orig_n && eligible[bi] {
                        let ok_idx = const_u64.get(*index as usize).copied().flatten().is_some_and(|k| k < *len as u64);
                        if !ok_idx { eligible[bi] = false; }
                    }
                }
                MirInst::Copy { dst, src, .. } => {
                    let (di, si) = (*dst as usize, *src as usize);
                    if di < orig_n && si < orig_n && (eligible[di] || eligible[si]) {
                        if eligible[di] && f.vreg_types[di] == f.vreg_types[si] {
                            // `dst` can be SROA'd even when `src` is NOT SROA'd (e.g. `let mut x = base;` in chacha20!)
                            // by expanding `Copy(dst, src)` into `len` `ArrayLoad(src, k)` instructions!
                            has_init[di] = true;
                            if eligible[si] {
                                copy_edges.push((di, si));
                            }
                        } else {
                            eligible[di] = false;
                            eligible[si] = false;
                        }
                    }
                }
                other => {
                    visit_inst_uses(other, |u| { if (u as usize) < orig_n { eligible[u as usize] = false; } });
                    if let Some(d) = opt_inst_dst(other) {
                        if (d as usize) < orig_n { eligible[d as usize] = false; }
                    }
                    if let MirInst::InoutWriteBack { param, val, .. } = other {
                        if (*param as usize) < orig_n { eligible[*param as usize] = false; }
                        if (*val as usize) < orig_n { eligible[*val as usize] = false; }
                    }
                }
            }
        }
        match bb.term {
            MirTerm::Branch { cond, .. } if (cond as usize) < orig_n => eligible[cond as usize] = false,
            MirTerm::Return(Some(r)) if (r as usize) < orig_n => eligible[r as usize] = false,
            _ => {}
        }
    }
    for i in 0..orig_n {
        if eligible[i] && !has_init[i] { eligible[i] = false; }
    }
    loop {
        let mut chg = false;
        for &(d, s) in &copy_edges {
            // If `d` is no longer eligible, `s` (which is copied into non-SROA `d`) cannot be SROA'd either!
            if !eligible[d] && eligible[s] {
                eligible[s] = false;
                chg = true;
            }
        }
        if !chg { break; }
    }

    let mut elem_slots: Vec<Option<(PrimType, Vec<VReg>)>> = vec![None; orig_n];
    let mut replaced = false;
    for i in 0..orig_n {
        if !eligible[i] { continue; }
        let MirType::Array { elem, len } = f.vreg_types[i] else { continue; };
        let mut vrs = Vec::with_capacity(len as usize);
        for _ in 0..len {
            let nv = f.vreg_types.len() as VReg;
            f.vreg_types.push(MirType::Prim(elem));
            vrs.push(nv);
        }
        elem_slots[i] = Some((elem, vrs));
        replaced = true;
    }
    if !replaced {
        return false;
    }

    for bb in &mut f.blocks {
        let mut out = Vec::with_capacity(bb.insts.len() + 16);
        for inst in bb.insts.drain(..) {
            match inst {
                MirInst::ArrayInit { dst, elems, repeat, .. }
                    if (dst as usize) < orig_n && elem_slots[dst as usize].is_some() =>
                {
                    let (elem, ref vrs) = *elem_slots[dst as usize].as_ref().unwrap();
                    let pty = MirType::Prim(elem);
                    for (k, &sv) in vrs.iter().enumerate() {
                        let src = if repeat { elems[0] } else { elems[k] };
                        out.push(MirInst::Copy { dst: sv, src, ty: pty.clone() });
                    }
                    stats.copies_propagated += 1;
                }
                MirInst::ArrayLoad { dst, base, index, elem, .. }
                    if (base as usize) < orig_n && elem_slots[base as usize].is_some() =>
                {
                    let k = const_u64[index as usize].unwrap() as usize;
                    let sv = elem_slots[base as usize].as_ref().unwrap().1[k];
                    out.push(MirInst::Copy { dst, src: sv, ty: MirType::Prim(elem) });
                    stats.copies_propagated += 1;
                }
                MirInst::ArrayStore { base, index, val, elem, .. }
                    if (base as usize) < orig_n && elem_slots[base as usize].is_some() =>
                {
                    let k = const_u64[index as usize].unwrap() as usize;
                    let sv = elem_slots[base as usize].as_ref().unwrap().1[k];
                    out.push(MirInst::Copy { dst: sv, src: val, ty: MirType::Prim(elem) });
                    stats.copies_propagated += 1;
                }
                MirInst::Copy { dst, src, .. }
                    if (dst as usize) < orig_n && (src as usize) < orig_n && elem_slots[dst as usize].is_some() =>
                {
                    if dst != src {
                        let (elem, dv) = elem_slots[dst as usize].as_ref().unwrap().clone();
                        let pty = MirType::Prim(elem);
                        if let Some((_, sv)) = elem_slots[src as usize].as_ref() {
                            for k in 0..dv.len() {
                                out.push(MirInst::Copy { dst: dv[k], src: sv[k], ty: pty.clone() });
                            }
                        } else {
                            let arr_len = dv.len() as u32;
                            for (k, &dvr) in dv.iter().enumerate() {
                                let k_vr = f.vreg_types.len() as VReg;
                                f.vreg_types.push(MirType::Prim(PrimType::U64));
                                out.push(MirInst::ConstInt { dst: k_vr, ty: PrimType::U64, val: k as u64 });
                                out.push(MirInst::ArrayLoad {
                                    dst: dvr, base: src, index: k_vr, elem, len: arr_len,
                                    bounds: BoundsProof::StaticProven, span: Span::default(),
                                });
                            }
                        }
                    }
                    stats.copies_propagated += 1;
                }
                other => out.push(other),
            }
        }
        bb.insts = out;
    }
    true
}

/// v0.10 (P-03): Exact unsigned 64-bit Granlund–Montgomery magic multiplier for `3 <= d < 2^63`, `!d.is_power_of_two()`.
/// Returns `(magic, post_shift, add_indicator)`:
/// - `!add_indicator`: `n / d == mulhi_u64(n, magic) >> post_shift` for ALL `n in 0..=u64::MAX`.
/// - `add_indicator`: `t = mulhi_u64(n, magic); n / d == (t.wrapping_add((n.wrapping_sub(t)) >> 1)) >> post_shift`.
pub(crate) fn granlund_u64_magic(d: u64) -> (u64, u8, bool) {
    debug_assert!(d >= 3 && !d.is_power_of_two() && d < (1u64 << 63));
    let l = 64 - d.leading_zeros(); // 2 <= l <= 63, 2^(l-1) < d < 2^l
    let d128 = d as u128;
    let s = l - 1;
    let two_pow = 1u128 << (64 + s);
    let q = two_pow / d128;
    let r = two_pow % d128;
    let m = q + 1;
    if m <= u64::MAX as u128 && (d128 - r) * (u64::MAX as u128) < two_pow {
        return (m as u64, s as u8, false);
    }
    let two_pow_l = 1u128 << (64 + l);
    let m_full = (two_pow_l / d128) + 1;
    let m_low = (m_full - (1u128 << 64)) as u64;
    (m_low, (l - 1) as u8, true)
}

#[cfg(test)]
mod v010_opt_tests {
    use super::granlund_u64_magic;

    #[test]
    fn granlund_u64_magic_exact_on_edge_divisors_and_boundaries() {
        let divisors: &[u64] = &[
            3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 23, 31, 63, 100, 127,
            255, 1000, 1000003, 1_000_000_007, (1u64 << 32) - 1, (1u64 << 32) + 1,
            (1u64 << 62) - 1, (1u64 << 62) + 1, (1u64 << 63) - 1,
        ];
        for &d in divisors {
            let (m, sh, add_ind) = granlund_u64_magic(d);
            let test_ns: [u64; 14] = [
                0, 1, 2, d - 1, d, d + 1, d.saturating_mul(2).saturating_sub(1),
                d.saturating_mul(2), d.saturating_mul(2).saturating_add(1),
                u32::MAX as u64, 1u64 << 48, u64::MAX - d, u64::MAX - 1, u64::MAX,
            ];
            for &n in &test_ns {
                let hi = (((n as u128) * (m as u128)) >> 64) as u64;
                let q = if !add_ind {
                    hi >> sh
                } else {
                    hi.wrapping_add(n.wrapping_sub(hi) >> 1) >> sh
                };
                assert_eq!(q, n / d, "d={} n={} m={:#x} sh={} add={}", d, n, m, sh, add_ind);
                assert_eq!(n.wrapping_sub(q.wrapping_mul(d)), n % d, "rem d={} n={}", d, n);
            }
        }
    }
}
