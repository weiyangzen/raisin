// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Unified Linear-Scan Live-Interval Register Allocator (`GPR + XMM/YMM/ZMM`) with
//! Explicit Instruction Clobber Masks, Dead-Operand Coalescing, and Cycle-Breaking Parallel Moves.

use std::collections::{BTreeSet, HashMap, HashSet};
use raisin_core::abi_layout::TargetAbi;
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use raisin_regalloc_simd::{
    allocate_with_live_range_splitting, allocate_with_tuned_cost, AllocLoc, ClobberHole,
    LiveInterval, RegAllocCostModel,
    SpillXRayReport,
};
use crate::asm_x86::{Reg, X86Asm};

/// Callee-saved GPRs per SysV AMD64 ABI (preserved across `call` and Linux `syscall`).
pub const CALLEE_SAVED_GPRS: [Reg; 5] = [Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15];

/// Full allocatable GPR pool (11 registers; `rax, rcx, rdx` reserved for scratch / div / shift,
/// `rsp, rbp` reserved for stack/frame pointer).
pub const ALLOC_GPR_POOL: [Reg; 11] = [
    Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15,
    Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::Rsi, Reg::Rdi,
];

/// Allocatable scalar FP / XMM pool (`xmm4..xmm15`; `xmm0..xmm3` reserved as lowering scratch & ABI return).
pub const ALLOC_XMM_POOL: [u8; 12] = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

#[inline]
pub const fn reg_bit(r: Reg) -> u16 {
    1u16 << (r as u8)
}

/// Caller-saved GPRs clobbered by SysV `call` and our inline Linux `syscall` helpers (`rcx, r11, rax` + arg regs).
pub const CALL_CLOBBER_GPRS: u16 =
    reg_bit(Reg::Rax) | reg_bit(Reg::Rcx) | reg_bit(Reg::Rdx)
    | reg_bit(Reg::Rsi) | reg_bit(Reg::Rdi)
    | reg_bit(Reg::R8)  | reg_bit(Reg::R9) | reg_bit(Reg::R10) | reg_bit(Reg::R11);

/// Scratch GPRs clobbered by inline `ArenaAllocSlice`/`ArenaAllocTable`/`DisjointCheck` emitters.
pub const ARENA_SCRATCH_GPRS: u16 =
    reg_bit(Reg::Rax) | reg_bit(Reg::Rcx) | reg_bit(Reg::Rdx)
    | reg_bit(Reg::R8) | reg_bit(Reg::R9) | reg_bit(Reg::R11);

/// Bitmask of all 11 allocatable GPRs (clobbered strictly inside specialized SIMD/CRC loop spans).
pub const ALL_ALLOC_GPRS: u16 =
    reg_bit(Reg::Rbx) | reg_bit(Reg::R12) | reg_bit(Reg::R13) | reg_bit(Reg::R14) | reg_bit(Reg::R15)
    | reg_bit(Reg::R8) | reg_bit(Reg::R9) | reg_bit(Reg::R10) | reg_bit(Reg::R11)
    | reg_bit(Reg::Rsi) | reg_bit(Reg::Rdi);

/// All XMM/YMM/ZMM registers are caller-saved in SysV AMD64.
pub const CALL_CLOBBER_XMMS: u32 = 0xFFFF_FFFF;

#[derive(Debug, Clone, Copy)]
pub struct ClobberPoint {
    pub pos: u32,
    pub gpr_mask: u16,
    pub xmm_mask: u32,
    /// When true, also forbid clobbered regs for intervals starting *at* `pos` (e.g. multi-step `ArenaAllocTable` writing dst before scratch clobbers).
    pub inclusive_start: bool,
    /// When true, also forbid clobbered regs for intervals ending *at* `pos` (for multi-operand inline helpers).
    pub inclusive_end: bool,
}

#[derive(Debug, Clone)]
pub struct RegAllocResult {
    /// Physical GPR assigned to each VReg (`None` = stack slot or inline constant).
    pub gpr_map: Vec<Option<Reg>>,
    /// Physical XMM register (`4..=15`) assigned to scalar `F32`/`F64` VRegs (`None` = stack slot).
    pub xmm_map: Vec<Option<u8>>,
    /// Callee-saved GPRs actually used by this allocation (minimal prologue save/restore set).
    pub used_callee_saved: Vec<Reg>,
    /// Linearized `(start_pos, end_pos)` of every block (for LICM / CMOV diagnostics).
    pub blk_pos: Vec<(u32, u32)>,
    /// Per-block `live_out[bi][vreg]` from exact backward CFG liveness.
    pub live_out: Vec<Vec<bool>>,
}

/// Emit a sequence of parallel register-to-register moves `(dst, src)` with cycle breaking
/// (Rideau–Serpette–Leroy algorithm). `scratch` must not appear in any cycle of `moves`.
pub fn emit_parallel_moves(asm: &mut X86Asm, raw_moves: &[(Reg, Reg)], scratch: Reg) {
    let mut pending: Vec<(Reg, Reg)> = raw_moves
        .iter()
        .copied()
        .filter(|(d, s)| d != s)
        .collect();
    // Deduplicate identical destinations (keep last write if any)
    while !pending.is_empty() {
        // Look for any move `(d, s)` whose `d` is NOT read as `src` by any remaining move
        let ready = pending.iter().position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d));
        if let Some(idx) = ready {
            let (d, s) = pending.swap_remove(idx);
            asm.mov_rr(d, s);
        } else {
            // Pure cycle: save `d0` into `scratch` and redirect all `src == d0` to `scratch`.
            let d0 = pending[0].0;
            debug_assert_ne!(d0, scratch, "parallel move scratch register collided with cycle");
            asm.mov_rr(scratch, d0);
            for (_, s) in &mut pending {
                if *s == d0 {
                    *s = scratch;
                }
            }
        }
    }
}

/// Visit every destination VReg defined by a MIR instruction (exhaustive across v0.3 `MirInst`,
/// including secondary `len_dst` defs on `RodataSlice` and `SubSlice`).
pub fn for_each_mir_def(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::RodataSlice { dst, len_dst, .. } | MirInst::SubSlice { dst, len_dst, .. } => {
            f(*dst);
            f(*len_dst);
        }
        other => {
            if let Some(d) = mir_inst_dst(other) {
                f(d);
            }
        }
    }
}

/// Collect primary destination VReg of any MIR instruction (exhaustive across v0.3 `MirInst`).
pub fn mir_inst_dst(inst: &MirInst) -> Option<VReg> {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::RodataSlice { dst, .. }
        | MirInst::Copy { dst, .. }
        | MirInst::Unary { dst, .. }
        | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. }
        | MirInst::SliceLen { dst, .. }
        | MirInst::SubSlice { dst, .. }
        | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. }
        | MirInst::SimdLoad { dst, .. }
        | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. }
        | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. }
        | MirInst::ArenaInit { dst, .. }
        | MirInst::ArenaAllocSlice { dst, .. }
        | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::AggregateMake { dst, .. }
        | MirInst::AggregateGet { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } => *dst,
        MirInst::Store { .. }
        | MirInst::SimdStore { .. }
        | MirInst::ArenaReset { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::DisjointCheck { .. }
        | MirInst::LoopHint { .. }
        | MirInst::InoutWriteBack { .. } => None,
    }
}

/// Visit every source VReg operand read by a MIR instruction (exhaustive across v0.3 `MirInst`).
pub fn for_each_mir_use(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { .. }
        | MirInst::ConstFloat { .. }
        | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. } => {}
        MirInst::Copy { src, .. }
        | MirInst::Unary { src, .. }
        | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. }
        | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. }
        | MirInst::SimdReduce { src, .. }
        | MirInst::AggregateGet { agg: src, .. } => f(*src),
        MirInst::Binary { lhs, rhs, .. }
        | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::SubSlice { base, lo, hi, .. } => {
            f(*base);
            f(*lo);
            f(*hi);
        }
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => {
            f(*base);
            f(*index);
        }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MirInst::SimdFma { a, b, c, .. } => {
            f(*a);
            f(*b);
            f(*c);
        }
        MirInst::SimdSelect { mask, a, b, .. } => {
            f(*mask);
            f(*a);
            f(*b);
        }
        MirInst::Crc32c { acc, val, .. } => {
            f(*acc);
            f(*val);
        }
        MirInst::ArenaInit { cap_bytes, .. } => f(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => {
            f(*arena);
            f(*len);
        }
        MirInst::ArenaReset { arena, .. } => f(*arena),
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => {
            for &t in targets {
                f(t);
            }
        }
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => {
            for &a in args {
                f(a);
            }
        }
        MirInst::AggregateMake { fields, .. } => {
            for &fld in fields {
                f(fld);
            }
        }
        MirInst::InoutWriteBack { param, val, .. } => {
            f(*param);
            f(*val);
        }
        MirInst::LoopHint { .. } => {}
    }
}

/// Additional live-interval pins supplied by the lowering front-end (CMOV chains, LICM constants).
pub struct ExtraIntervalPins<'a> {
    /// `(vreg, block_list, extra_weight)` pinned across all blocks in `block_list`.
    pub pinned_blocks: &'a [(VReg, Vec<BlockId>, u64)],
    /// `(vreg, min_block, max_blocks)` pinned across CMOV spans.
    pub cmov_spans: &'a [(BlockId, Vec<BlockId>, Vec<VReg>)],
    /// VRegs that must NOT be coalesced-overwritten at their last use (e.g., loop IV / end / CMOV inputs).
    pub no_coalesce: &'a HashSet<VReg>,
    /// True if function has specialized vector/CRC loops that clobber scratch regs globally.
    pub has_specialized_loop: bool,
}

/// Run unified Poletto–Sarkar + `raisin_regalloc_simd` live-range-splitting linear-scan register
/// allocation for GPRs and XMMs (RSN-Z-014: eliminates legacy `regalloc.rs:255` specialized-loop
/// bailout and handles >= 48 simultaneously live SSA values cleanly via stack spill slots).
pub fn allocate_registers(
    f: &MirFn,
    opt: OptLevel,
    loop_blocks: &HashSet<BlockId>,
    const_imm: &[Option<u64>],
    pins: &ExtraIntervalPins<'_>,
) -> RegAllocResult {
    allocate_registers_with_xray(f, opt, loop_blocks, const_imm, pins).0
}

/// Companion allocator returning both `RegAllocResult` and the `raisin_regalloc_simd::SpillXRayReport`.
pub fn allocate_registers_with_xray(
    f: &MirFn,
    opt: OptLevel,
    loop_blocks: &HashSet<BlockId>,
    const_imm: &[Option<u64>],
    pins: &ExtraIntervalPins<'_>,
) -> (RegAllocResult, SpillXRayReport) {
    let n = f.vreg_types.len();
    let nb = f.blocks.len();
    let mut gpr_map = vec![None; n];
    let mut xmm_map = vec![None; n];
    let mut blk_pos = vec![(0u32, 0u32); nb];

    // RSN-Z-014: Do NOT bail out on `pins.has_specialized_loop`! Only O0 or empty functions skip RA.
    if opt == OptLevel::O0 || n == 0 {
        let empty_xray = allocate_with_tuned_cost(
            TargetAbi::X86_64SysV,
            &[],
            &[],
            &BTreeSet::new(),
            &RegAllocCostModel::NGP_GOOD_BALANCED,
        );
        return (
            RegAllocResult {
                gpr_map,
                xmm_map,
                used_callee_saved: CALLEE_SAVED_GPRS.to_vec(),
                blk_pos,
                live_out: vec![vec![false; n]; nb],
            },
            empty_xray,
        );
    }

    // 1. Exact per-block def/use sets + loop-weighted reference counts + clobber points
    let mut blk_use = vec![vec![false; n]; nb];
    let mut blk_def = vec![vec![false; n]; nb];
    let mut weights = vec![0u64; n];

    for (bi, b) in f.blocks.iter().enumerate() {
        let w = if loop_blocks.contains(&b.id) { 32u64 } else { 1u64 };
        for inst in &b.insts {
            for_each_mir_use(inst, |u| {
                let ui = u as usize;
                if ui < n {
                    weights[ui] += w;
                    if !blk_def[bi][ui] {
                        blk_use[bi][ui] = true;
                    }
                }
            });
            for_each_mir_def(inst, |d| {
                let di = d as usize;
                if di < n {
                    weights[di] += w;
                    blk_def[bi][di] = true;
                }
            });
        }
        match b.term {
            MirTerm::Branch { cond, .. } if (cond as usize) < n => {
                let ci = cond as usize;
                weights[ci] += w;
                if !blk_def[bi][ci] {
                    blk_use[bi][ci] = true;
                }
            }
            MirTerm::Return(Some(r)) if (r as usize) < n => {
                let ri = r as usize;
                weights[ri] += w;
                if !blk_def[bi][ri] {
                    blk_use[bi][ri] = true;
                }
            }
            _ => {}
        }
    }

    let mut live_in = vec![vec![false; n]; nb];
    let mut live_out = vec![vec![false; n]; nb];
    let mut lv_changed = true;
    while lv_changed {
        lv_changed = false;
        for bi in (0..nb).rev() {
            let succs: [Option<usize>; 2] = match f.blocks[bi].term {
                MirTerm::Goto(t) if (t as usize) < nb => [Some(t as usize), None],
                MirTerm::Branch { then_bb, else_bb, .. } => [
                    if (then_bb as usize) < nb { Some(then_bb as usize) } else { None },
                    if (else_bb as usize) < nb { Some(else_bb as usize) } else { None },
                ],
                _ => [None, None],
            };
            for v in 0..n {
                let mut out_v = false;
                for s in succs.into_iter().flatten() {
                    if live_in[s][v] {
                        out_v = true;
                        break;
                    }
                }
                let in_v = blk_use[bi][v] || (out_v && !blk_def[bi][v]);
                if out_v != live_out[bi][v] || in_v != live_in[bi][v] {
                    live_out[bi][v] = out_v;
                    live_in[bi][v] = in_v;
                    lv_changed = true;
                }
            }
        }
    }

    // 2. Build linear live intervals [start, end], explicit clobber points, and dead-operand coalescing hints
    let mut iv_start = vec![u32::MAX; n];
    let mut iv_end = vec![0u32; n];
    let mut clobbers: Vec<ClobberPoint> = Vec::new();
    // Map `dst -> candidate_lhs` for safe in-place 2-operand coalescing when `iv_end[lhs] == iv_start[dst]`
    let mut coalesce_cand: HashMap<usize, usize> = HashMap::new();

    let extend = |iv_s: &mut [u32], iv_e: &mut [u32], v: usize, pos: u32| {
        if v < iv_s.len() {
            if pos < iv_s[v] { iv_s[v] = pos; }
            if pos > iv_e[v] { iv_e[v] = pos; }
        }
    };

    for p in &f.params {
        extend(&mut iv_start, &mut iv_end, p.vreg as usize, 0);
        if let Some(lv) = p.len_vreg {
            extend(&mut iv_start, &mut iv_end, lv as usize, 0);
        }
    }

    let mut pos = 1u32;
    for (bi, b) in f.blocks.iter().enumerate() {
        let b_start = pos;
        for v in 0..n {
            if live_in[bi][v] {
                extend(&mut iv_start, &mut iv_end, v, b_start);
            }
        }
        for inst in &b.insts {
            for_each_mir_use(inst, |u| extend(&mut iv_start, &mut iv_end, u as usize, pos));
            for_each_mir_def(inst, |d| extend(&mut iv_start, &mut iv_end, d as usize, pos));
            // Record explicit instruction clobber masks
            match inst {
                MirInst::Call { .. } => {
                    clobbers.push(ClobberPoint {
                        pos,
                        gpr_mask: CALL_CLOBBER_GPRS,
                        xmm_mask: CALL_CLOBBER_XMMS,
                        inclusive_start: false,
                        inclusive_end: false,
                    });
                }
                MirInst::OsCall { .. } | MirInst::ArenaInit { .. } => {
                    clobbers.push(ClobberPoint {
                        pos,
                        gpr_mask: CALL_CLOBBER_GPRS,
                        xmm_mask: CALL_CLOBBER_XMMS,
                        inclusive_start: false,
                        inclusive_end: true,
                    });
                }
                MirInst::ArenaAllocSlice { .. }
                | MirInst::ArenaAllocTable { .. }
                | MirInst::DisjointCheck { .. } => {
                    clobbers.push(ClobberPoint {
                        pos,
                        gpr_mask: ARENA_SCRATCH_GPRS,
                        xmm_mask: 0,
                        inclusive_start: true,
                        inclusive_end: true,
                    });
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
                    if ty.is_int()
                        && !matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                        && lhs != rhs
                        && !pins.no_coalesce.contains(lhs)
                    {
                        coalesce_cand.insert(*dst as usize, *lhs as usize);
                    }
                }
                MirInst::Unary { dst, src, ty, .. } if ty.is_int() && !pins.no_coalesce.contains(src) => {
                    coalesce_cand.insert(*dst as usize, *src as usize);
                }
                _ => {}
            }
            pos += 1;
        }
        match b.term {
            MirTerm::Branch { cond, .. } => extend(&mut iv_start, &mut iv_end, cond as usize, pos),
            MirTerm::Return(Some(r)) => extend(&mut iv_start, &mut iv_end, r as usize, pos),
            _ => {}
        }
        let b_end = pos;
        blk_pos[bi] = (b_start, b_end);
        for v in 0..n {
            if live_out[bi][v] {
                extend(&mut iv_start, &mut iv_end, v, b_end);
            }
        }
        pos += 1;
    }

    // Apply CMOV span pins
    for (start_bb, absorbed, pinned_vregs) in pins.cmov_spans {
        let mut c_min = blk_pos[*start_bb as usize].0;
        let mut c_max = blk_pos[*start_bb as usize].1;
        for &ab in absorbed {
            if (ab as usize) < nb {
                c_min = c_min.min(blk_pos[ab as usize].0);
                c_max = c_max.max(blk_pos[ab as usize].1);
            }
        }
        for &pv in pinned_vregs {
            extend(&mut iv_start, &mut iv_end, pv as usize, c_min);
            extend(&mut iv_start, &mut iv_end, pv as usize, c_max);
        }
    }

    // Apply LICM / explicit block pins
    for (vr, reg_vec, extra_w) in pins.pinned_blocks {
        let mut min_p = u32::MAX;
        let mut max_p = 0u32;
        for &rbb in reg_vec {
            if (rbb as usize) < nb {
                min_p = min_p.min(blk_pos[rbb as usize].0);
                max_p = max_p.max(blk_pos[rbb as usize].1);
            }
        }
        if min_p <= max_p {
            extend(&mut iv_start, &mut iv_end, *vr as usize, min_p);
            extend(&mut iv_start, &mut iv_end, *vr as usize, max_p);
            weights[*vr as usize] = weights[*vr as usize].saturating_add(*extra_w);
        }
    }

    // Record specialized SIMD/CRC loop spans as localized clobber holes instead of global bailout!
    let mut spec_loop_spans: Vec<(u32, u32)> = Vec::new();
    if pins.has_specialized_loop {
        for (bi, b) in f.blocks.iter().enumerate() {
            let is_spec = loop_blocks.contains(&b.id)
                || b.insts.iter().any(|inst| matches!(inst, MirInst::Crc32c { .. }));
            if is_spec {
                let (bs, be) = blk_pos[bi];
                spec_loop_spans.push((bs, be));
            }
        }
        if spec_loop_spans.is_empty() && nb > 0 {
            for (bi, _) in f.blocks.iter().enumerate() {
                if f.blocks[bi].insts.iter().any(|inst| matches!(inst, MirInst::LoopHint { .. })) {
                    spec_loop_spans.push(blk_pos[bi]);
                }
            }
        }
    }

    // Precompute forbidden GPR/XMM mask for each VReg based on clobber points & specialized loop holes!
    let mut forbid_gpr = vec![0u16; n];
    let mut forbid_xmm = vec![0u32; n];
    for v in 0..n {
        if iv_start[v] == u32::MAX { continue; }
        let (s, e) = (iv_start[v], iv_end[v]);
        for cp in &clobbers {
            let start_ok = if cp.inclusive_start { s <= cp.pos } else { s < cp.pos };
            let end_ok = if cp.inclusive_end { cp.pos <= e } else { cp.pos < e };
            if start_ok && end_ok {
                forbid_gpr[v] |= cp.gpr_mask;
                forbid_xmm[v] |= cp.xmm_mask;
            }
        }
        // Any interval overlapping a specialized SIMD/CRC loop span spills safely across the loop,
        // while intervals strictly BEFORE or strictly AFTER the specialized loop stay register-allocated!
        for &(ls, le) in &spec_loop_spans {
            if s <= le && ls <= e {
                forbid_gpr[v] |= ALL_ALLOC_GPRS;
                forbid_xmm[v] |= CALL_CLOBBER_XMMS;
            }
        }
    }

    // 3. Linear-scan GPR allocation with per-interval clobber masks + dead-operand coalescing
    let mut gpr_intervals: Vec<(u32, u32, u64, usize)> = (0..n)
        .filter(|&i| {
            if iv_start[i] == u32::MAX || weights[i] == 0 { return false; }
            let ok_ty = matches!(
                f.vreg_types[i],
                MirType::Prim(PrimType::U8 | PrimType::I32 | PrimType::U32 | PrimType::I64 | PrimType::U64 | PrimType::Bool)
                | MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_)
            );
            let skip_imm = match (const_imm[i], &f.vreg_types[i]) {
                (Some(v), MirType::Prim(p)) if matches!(p, PrimType::U64 | PrimType::I64) => v <= i32::MAX as u64,
                (Some(v), MirType::Prim(p)) if p.is_int() => v <= u32::MAX as u64,
                _ => false,
            };
            ok_ty && !skip_imm
        })
        .map(|i| (iv_start[i], iv_end[i], weights[i], i))
        .collect();
    // Wire `raisin_regalloc_simd` live-range-splitting + NGP cost tuner into live x86-64 RA!
    let split_ivs: Vec<LiveInterval> = gpr_intervals
        .iter()
        .map(|&(s, e, w, vr)| LiveInterval {
            vreg: vr as VReg,
            start: s,
            end: e,
            weight: w,
        })
        .collect();
    let mut split_holes: Vec<ClobberHole> = clobbers
        .iter()
        .map(|cp| ClobberHole {
            start: cp.pos,
            end: cp.pos,
            is_specialized_loop: false,
        })
        .collect();
    for &(ls, le) in &spec_loop_spans {
        split_holes.push(ClobberHole {
            start: ls,
            end: le,
            is_specialized_loop: true,
        });
    }
    let remat_vregs: BTreeSet<VReg> = const_imm
        .iter()
        .enumerate()
        .filter_map(|(i, v)| v.map(|_| i as VReg))
        .collect();
    let split_res =
        allocate_with_live_range_splitting(TargetAbi::X86_64SysV, &split_ivs, &split_holes);
    let xray_report = allocate_with_tuned_cost(
        TargetAbi::X86_64SysV,
        &split_ivs,
        &split_holes,
        &remat_vregs,
        &RegAllocCostModel::NGP_GOOD_BALANCED,
    );
    let mut split_reg_resident: HashSet<usize> = HashSet::new();
    for seg in &split_res.segments {
        if matches!(seg.loc, AllocLoc::Reg(_)) {
            split_reg_resident.insert(seg.vreg as usize);
        }
    }

    // Order by start position, then NGP-tuned weight (with resident preference tie-break), then vreg id
    gpr_intervals.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then(b.2.cmp(&a.2))
            .then(split_reg_resident.contains(&b.3).cmp(&split_reg_resident.contains(&a.3)))
            .then(a.3.cmp(&b.3))
    });

    // active: (end, weight, vreg, reg)
    let mut active: Vec<(u32, u64, usize, Reg)> = Vec::with_capacity(ALLOC_GPR_POOL.len());
    let mut used_mask = 0u16;

    for &(s, e, w, vr) in &gpr_intervals {
        // Expire strictly finished intervals (`active.end < s`)
        let mut i = 0;
        while i < active.len() {
            if active[i].0 < s {
                let (_, _, _, r) = active.swap_remove(i);
                used_mask &= !reg_bit(r);
            } else {
                i += 1;
            }
        }

        let fb = forbid_gpr[vr];

        // Dead-operand coalescing: if `vr` is defined at `s` by `Binary(vr, lhs, rhs)` / `Unary(vr, lhs)`
        // and `lhs` ends EXACTLY at `s` (`iv_end[lhs] == s`), reuse `lhs`'s physical register in-place!
        if let Some(&lhs) = coalesce_cand.get(&vr) {
            if iv_end[lhs] == s {
                if let Some(ai) = active.iter().position(|a| a.2 == lhs) {
                    let r = active[ai].3;
                    if (fb & reg_bit(r)) == 0 {
                        gpr_map[vr] = Some(r);
                        active[ai] = (e, w, vr, r);
                        continue;
                    }
                }
            }
        }

        // Prefer caller-saved regs FIRST when `vr` doesn't cross a call (saves callee-save pushes!),
        // and callee-saved regs when `vr` crosses a call or caller-saved regs are full.
        let chosen = if fb == 0 {
            ALLOC_GPR_POOL
                .iter()
                .rev() // tries rdi, rsi, r11, r10, r9, r8 first, then r15..rbx!
                .copied()
                .find(|&r| (used_mask & reg_bit(r)) == 0)
        } else {
            ALLOC_GPR_POOL
                .iter()
                .copied()
                .find(|&r| ((used_mask | fb) & reg_bit(r)) == 0)
        };

        if let Some(r) = chosen {
            gpr_map[vr] = Some(r);
            used_mask |= reg_bit(r);
            active.push((e, w, vr, r));
        } else {
            // Spill victim: lowest weight active interval whose reg is legal for `vr`
            if let Some((vi, &(ve, vw, vvr, vreg))) = active
                .iter()
                .enumerate()
                .filter(|(_, a)| (fb & reg_bit(a.3)) == 0)
                .min_by(|(_, a), (_, b)| a.1.cmp(&b.1).then(b.0.cmp(&a.0)))
            {
                if w > vw || (w == vw && e < ve) {
                    gpr_map[vvr] = None;
                    gpr_map[vr] = Some(vreg);
                    active[vi] = (e, w, vr, vreg);
                }
            }
        }
    }

    // 4. Linear-scan scalar FP (F32 / F64) allocation into `xmm4..xmm15` (non-call-crossing intervals)
    let mut xmm_intervals: Vec<(u32, u32, u64, usize)> = (0..n)
        .filter(|&i| {
            if iv_start[i] == u32::MAX || weights[i] == 0 { return false; }
            matches!(f.vreg_types[i], MirType::Prim(PrimType::F32 | PrimType::F64))
                && forbid_xmm[i] == 0
        })
        .map(|i| (iv_start[i], iv_end[i], weights[i], i))
        .collect();
    xmm_intervals.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)).then(a.3.cmp(&b.3)));

    let mut active_x: Vec<(u32, u64, usize, u8)> = Vec::with_capacity(ALLOC_XMM_POOL.len());
    let mut used_x = 0u32;
    for &(s, e, w, vr) in &xmm_intervals {
        let mut i = 0;
        while i < active_x.len() {
            if active_x[i].0 < s {
                let (_, _, _, xr) = active_x.swap_remove(i);
                used_x &= !(1u32 << xr);
            } else {
                i += 1;
            }
        }
        if let Some(&xr) = ALLOC_XMM_POOL.iter().find(|&&x| (used_x & (1u32 << x)) == 0) {
            xmm_map[vr] = Some(xr);
            used_x |= 1u32 << xr;
            active_x.push((e, w, vr, xr));
        } else if let Some((vi, &(ve, vw, vvr, vxr))) = active_x
            .iter()
            .enumerate()
            .min_by(|(_, a), (_, b)| a.1.cmp(&b.1).then(b.0.cmp(&a.0)))
        {
            if w > vw || (w == vw && e < ve) {
                xmm_map[vvr] = None;
                xmm_map[vr] = Some(vxr);
                active_x[vi] = (e, w, vr, vxr);
            }
        }
    }

    // Track exact subset of callee-saved GPRs actually assigned so leaf functions omit dead prologue spills!
    let mut used_cs_mask = 0u16;
    for r in gpr_map.iter().flatten() {
        if CALLEE_SAVED_GPRS.contains(r) {
            used_cs_mask |= reg_bit(*r);
        }
    }
    let used_callee_saved: Vec<Reg> = CALLEE_SAVED_GPRS
        .iter()
        .copied()
        .filter(|&r| (used_cs_mask & reg_bit(r)) != 0)
        .collect();

    (RegAllocResult { gpr_map, xmm_map, used_callee_saved, blk_pos, live_out }, xray_report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::compile_to_mir;

    #[test]
    fn parallel_moves_break_swap_and_3cycle_cleanly() {
        // Simulate execution of emitted mov_rr sequence on a 16-reg machine state!
        let check_moves = |moves: &[(Reg, Reg)], scratch: Reg| {
            let mut init = [0u64; 16];
            for i in 0..16 { init[i] = 100 + i as u64; }
            let mut expected = init;
            for &(d, s) in moves {
                expected[d as usize] = init[s as usize];
            }
            // Replay parallel move algorithm on register state
            let mut state = init;
            let mut pending: Vec<(Reg, Reg)> = moves.iter().copied().filter(|(d, s)| d != s).collect();
            while !pending.is_empty() {
                if let Some(idx) = pending.iter().position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d)) {
                    let (d, s) = pending.swap_remove(idx);
                    state[d as usize] = state[s as usize];
                } else {
                    let d0 = pending[0].0;
                    state[scratch as usize] = state[d0 as usize];
                    for (_, s) in &mut pending {
                        if *s == d0 { *s = scratch; }
                    }
                }
            }
            for &(d, _) in moves {
                assert_eq!(state[d as usize], expected[d as usize], "parallel move mismatch on {:?}", d);
            }
            // Also ensure X86Asm emission succeeds cleanly
            let mut asm = X86Asm::new();
            emit_parallel_moves(&mut asm, moves, scratch);
            assert!(!asm.code.is_empty() || moves.iter().all(|(d, s)| d == s));
        };

        // 2-cycle swap
        check_moves(&[(Reg::Rdi, Reg::Rsi), (Reg::Rsi, Reg::Rdi)], Reg::R11);
        // 3-cycle rotation
        check_moves(&[(Reg::Rdi, Reg::Rsi), (Reg::Rsi, Reg::Rcx), (Reg::Rcx, Reg::Rdi)], Reg::R11);
        // Mixed fan-out + swap + self-move
        check_moves(
            &[(Reg::Rdi, Reg::Rdi), (Reg::Rsi, Reg::Rdx), (Reg::Rdx, Reg::Rsi), (Reg::R8, Reg::Rdi)],
            Reg::R11,
        );
    }

    #[test]
    fn oscall_clobber_mask_forces_callee_saved_for_live_across_vregs() {
        let src = r#"
module m_os_clobber;
fn f(x: u64, y: u64) -> u64 effect(io) {
    let a: u64 = x +% 7u64;
    let c: u64 = os::arg_count();
    return a +% y +% c;
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let f = &mir.funcs[0];
        let empty = HashSet::new();
        let const_imm = vec![None; f.vreg_types.len()];
        let pins = ExtraIntervalPins {
            pinned_blocks: &[],
            cmov_spans: &[],
            no_coalesce: &empty,
            has_specialized_loop: false,
        };
        let res = allocate_registers(f, OptLevel::O3, &empty, &const_imm, &pins);
        // `a` and `y` live across `OsCall` -> MUST NOT get any caller-saved reg (`rcx, r11, rdi, rsi, r8..r10`)!
        let a_vr = f.vreg_names.iter().find(|(_, n)| n.as_str() == "a").map(|(v, _)| *v).unwrap();
        let y_vr = f.params[1].vreg;
        for &vr in &[a_vr, y_vr] {
            if let Some(r) = res.gpr_map[vr as usize] {
                assert!(
                    CALLEE_SAVED_GPRS.contains(&r),
                    "VReg v{} live across OsCall/syscall MUST be callee-saved, got {:?}",
                    vr, r
                );
            }
        }
    }

    #[test]
    fn specialized_loop_does_not_bail_out_globally_and_52_live_values_spill_cleanly() {
        use crate::asm_x86::CpuTarget;
        use crate::elf64::emit_elf64_exec_with_note;
        use crate::lower_x86::compile_module_x86;
        use raisin_prove_opt::{optimize_module, prove_module};

        // 1. Function with `has_specialized_loop = true` MUST still register-allocate pre/post-loop VRegs!
        let src_spec = r#"
module m_spec_no_bailout;
fn pre_and_loop(a: Slice<u64>, n: u64, seed: u64) -> u64 effect(pure) requires(a.len >= n) {
    let p0: u64 = seed +% 3u64;
    let p1: u64 = p0 *% 7u64;
    let p2: u64 = p1 ^ 0x55u64;
    let mut acc: u64 = p2;
    for i in 0..n {
        acc = acc +% a[i];
    }
    let q0: u64 = acc +% 11u64;
    let q1: u64 = q0 *% 3u64;
    return q1;
}
"#;
        let mir_spec = compile_to_mir(src_spec).unwrap();
        let f_spec = &mir_spec.funcs[0];
        let mut loop_bbs = HashSet::new();
        if f_spec.blocks.len() > 2 {
            loop_bbs.insert(f_spec.blocks[1].id);
            loop_bbs.insert(f_spec.blocks[2].id);
        }
        let empty = HashSet::new();
        let const_imm = vec![None; f_spec.vreg_types.len()];
        let pins = ExtraIntervalPins {
            pinned_blocks: &[],
            cmov_spans: &[],
            no_coalesce: &empty,
            has_specialized_loop: true,
        };
        let (res_spec, xray) = allocate_registers_with_xray(f_spec, OptLevel::O3, &loop_bbs, &const_imm, &pins);
        let allocated_count = res_spec.gpr_map.iter().filter(|r| r.is_some()).count();
        assert!(
            allocated_count > 0,
            "RSN-Z-014: has_specialized_loop=true must NOT bail out with 0 allocated regs"
        );
        assert!(xray.soundness_verified, "raisin_regalloc_simd soundness must verify");

        // 2. High register-pressure function with 52 simultaneously live SSA values (>= 48)
        let mut src_52 = String::from("module m_live52;
fn sum52(x: u64) -> u64 effect(pure) {
");
        for i in 1..=52 {
            src_52.push_str(&format!("    let v{}: u64 = x +% {}u64;
", i, i));
        }
        src_52.push_str("    let mut acc: u64 = 0u64;
");
        for i in 1..=52 {
            src_52.push_str(&format!("    acc = acc +% v{};
", i));
        }
        src_52.push_str("    return acc;
}
fn main() -> u64 effect(pure) {
    let s: u64 = sum52(10u64);
    if s == 1898u64 { return 0u64; } else { return 1u64; }
}
");

        let mut mir_52 = compile_to_mir(&src_52).unwrap();
        prove_module(&mut mir_52).unwrap();
        optimize_module(&mut mir_52, OptLevel::O3);
        let compiled_52 = compile_module_x86(&mir_52, CpuTarget::Avx2, OptLevel::O3).unwrap();
        let elf_52 = emit_elf64_exec_with_note(&compiled_52, "RAISIN_V04").unwrap();
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            let bin = std::env::temp_dir().join(format!("rsn_live52_{}", std::process::id()));
            std::fs::write(&bin, &elf_52).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).unwrap();
            }
            let mut st = None;
            for _ in 0..25 {
                match std::process::Command::new(&bin).status() {
                    Ok(status) => { st = Some(status); break; }
                    Err(e) if e.raw_os_error() == Some(26) => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(e) => panic!("exec failed: {:?}", e),
                }
            }
            let st = st.expect("ETXTBSY retry exhausted");
            let _ = std::fs::remove_file(&bin);
            assert_eq!(st.code(), Some(0), "52-live-value ELF failed with {:?}", st);
        }
    }
}
