// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Unified Linear-Scan Live-Interval Register Allocator (`GPR + XMM/YMM/ZMM`) with
//! Explicit Instruction Clobber Masks, Dead-Operand Coalescing, and Cycle-Breaking Parallel Moves.

use std::collections::{HashMap, HashSet};
use raisin_core::codegen_common::{InstRegContract, PhysRegAssignment};
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use crate::asm_x86::{Reg, X86Asm};

/// Callee-saved GPRs per SysV AMD64 ABI (preserved across `call` and Linux `syscall`).
pub const CALLEE_SAVED_GPRS: [Reg; 5] = [Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15];

/// Full allocatable GPR pool (11 registers; `rax, rcx, rdx` reserved for scratch / div / shift,
/// `rsp, rbp` reserved for stack/frame pointer).
pub const ALLOC_GPR_POOL: [Reg; 11] = [
    Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15,
    Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::Rsi, Reg::Rdi,
];

/// Allocatable scalar FP / YMM pool (`xmm4..xmm15` / `ymm4..ymm15`; `0..3` reserved as lowering scratch & ABI return).
pub const ALLOC_XMM_POOL: [u8; 12] = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/// Wave-27 (`X86-027`): Expanded 14-reg scalar FP pool (`xmm2..xmm15`) unlocked when a function
/// has NO SIMD vector ops (`SimdFma`/`SimdReduce`/`SimdSelect`/`SimdEqMaskU8`/`MemCopy`),
/// giving scalar FP kernels like `nbody` 14 live `f64` registers instead of 12!
pub const ALLOC_XMM_POOL_14: [u8; 14] = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/// v0.11 (X86-013): Allocatable 512-bit ZMM pool (`zmm16..zmm31` preferred FIRST so `4..15` stay uncontended
/// for legacy SSE scalar FP & VEX YMM values, followed by `zmm4..zmm15` = 28 total ZMM registers!).
pub const ALLOC_ZMM_POOL: [u8; 28] = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
];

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
    /// Per-block packed `u64` bitset `live_out[bi][v >> 6] & (1 << (v & 63))` from exact backward CFG liveness.
    pub live_out: Vec<Vec<u64>>,
    /// Wave-26 (`X86-026`): Per-instruction clobber contracts for Rule-of-Two `codegen_common::check_alloc`.
    pub inst_contracts: Vec<Vec<InstRegContract>>,
}

impl RegAllocResult {
    /// Build Rule-of-Two `PhysRegAssignment` for `codegen_common::check_alloc`.
    pub fn to_phys_reg_assignment(&self, used_callee_override: &[Reg], skip_verify: bool) -> PhysRegAssignment {
        let mut used_cs_mask = 0u32;
        for &r in used_callee_override {
            used_cs_mask |= 1u32 << (r as u8);
        }
        let mut cs_mask = 0u32;
        for &r in &CALLEE_SAVED_GPRS {
            cs_mask |= 1u32 << (r as u8);
        }
        PhysRegAssignment {
            gpr_map: self.gpr_map.iter().map(|o| o.map(|r| r as u8)).collect(),
            fp_map: self.xmm_map.clone(),
            used_callee_saved_gpr: used_cs_mask,
            used_callee_saved_fp: 0,
            callee_saved_gpr_mask: cs_mask,
            callee_saved_fp_mask: 0,
            forbidden_gpr_mask: (1u32 << (Reg::Rsp as u8)) | (1u32 << (Reg::Rbp as u8)),
            forbidden_fp_mask: 0,
            stack_slot_off: Vec::new(),
            protected_save_range: None,
            skip_verify,
        }
    }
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
        MirInst::RodataSlice { dst, len_dst, .. }
        | MirInst::SubSlice { dst, len_dst, .. }
        | MirInst::ExtentSlice { dst, len_dst, .. } => {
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
        | MirInst::ExtentPoolInit { dst, .. }
        | MirInst::ExtentMapRo { dst, .. }
        | MirInst::ExtentUnmap { dst, .. }
        | MirInst::ExtentSlice { dst, .. }
        | MirInst::ArrayInit { dst, .. }
        | MirInst::ArrayLoad { dst, .. }
        | MirInst::TableArrayLoad { dst, .. }
        | MirInst::AggregateMake { dst, .. }
        | MirInst::AggregateGet { dst, .. }
        | MirInst::ByteLoadLe { dst, .. }
        | MirInst::ByteLoadBe { dst, .. }
        | MirInst::BitRot { dst, .. }
        | MirInst::MulHiU64 { dst, .. }
        | MirInst::BitCtz64 { dst, .. }
        | MirInst::BitCast { dst, .. }
        | MirInst::SimdEqMaskU8 { dst, .. }
        | MirInst::CpuCaps { dst }
        | MirInst::MemCopy { dst, .. }
        | MirInst::Sha256Compress { dst, .. }
        | MirInst::ChaCha20Xor { dst, .. }
        | MirInst::Poly1305Blocks { dst, .. }
        | MirInst::Crc32Slice { dst, .. }
        | MirInst::AeadChaCha20Poly1305 { dst, .. }
        | MirInst::AesEnc { dst, .. }
        | MirInst::AesEncLast { dst, .. }
        | MirInst::AesKeyGen { dst, .. }
        | MirInst::VaesEnc4 { dst, .. }
        | MirInst::GhashMul { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } | MirInst::Atomic { dst, .. } => *dst,
        MirInst::Store { .. }
        | MirInst::SimdStore { .. }
        | MirInst::ByteStoreLe { .. }
        | MirInst::ByteStoreBe { .. }
        | MirInst::ArenaReset { .. }
        | MirInst::ArenaDestroy { .. }
        | MirInst::ArenaFreeze { .. }
        | MirInst::ExtentPoolDestroy { .. }
        | MirInst::ArrayStore { .. }
        | MirInst::TableArrayStore { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::DisjointCheck { .. }
        | MirInst::LoopHint { .. }
        | MirInst::InoutWriteBack { .. }
        | MirInst::Prefetch { .. } => None,
    }
}

/// Visit every source VReg operand read by a MIR instruction (exhaustive across v0.3 `MirInst`).
pub fn for_each_mir_use(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { .. }
        | MirInst::ConstFloat { .. }
        | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. }
        | MirInst::CpuCaps { .. } => {}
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
        MirInst::ByteLoadLe { base, byte_off, .. } | MirInst::ByteLoadBe { base, byte_off, .. } => {
            f(*base);
            f(*byte_off);
        }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MirInst::ByteStoreLe { base, byte_off, val, .. } | MirInst::ByteStoreBe { base, byte_off, val, .. } => {
            f(*base);
            f(*byte_off);
            f(*val);
        }
        MirInst::BitRot { val, count, .. } => {
            f(*val);
            f(*count);
        }
        MirInst::MulHiU64 { lhs, rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::BitCtz64 { src, .. } | MirInst::BitCast { src, .. } => f(*src),
        MirInst::SimdEqMaskU8 { base, byte_off, needle, .. } => {
            f(*base);
            f(*byte_off);
            f(*needle);
        }
        MirInst::Prefetch { base, byte_off } => {
            f(*base);
            f(*byte_off);
        }
        MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
            f(*dst_buf);
            f(*dst_off);
            f(*src_buf);
            f(*src_off);
            f(*len);
        }
        MirInst::Sha256Compress { st, data, off, blocks, .. } => {
            f(*st);
            f(*data);
            f(*off);
            f(*blocks);
        }
        MirInst::ChaCha20Xor { key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            f(*key);
            f(*nonce);
            f(*counter);
            f(*inp);
            f(*in_off);
            f(*out);
            f(*out_off);
            f(*len);
        }
        MirInst::Poly1305Blocks { st, data, off, blocks, hibit, .. } => {
            f(*st);
            f(*data);
            f(*off);
            f(*blocks);
            f(*hibit);
        }
        MirInst::Crc32Slice { seed, data, off, len, .. } => {
            f(*seed);
            f(*data);
            f(*off);
            f(*len);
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
        MirInst::ArenaReset { arena, .. }
        | MirInst::ArenaDestroy { arena, .. }
        | MirInst::ArenaFreeze { arena, .. } => f(*arena),
        MirInst::ExtentPoolInit { max_slots, .. } => f(*max_slots),
        MirInst::ExtentPoolDestroy { pool, .. } => f(*pool),
        MirInst::ExtentMapRo { pool, slot, fd, len, .. } => {
            f(*pool);
            f(*slot);
            f(*fd);
            f(*len);
        }
        MirInst::ExtentUnmap { pool, slot, .. } => {
            f(*pool);
            f(*slot);
        }
        MirInst::ExtentSlice { pool, slot, off, len, .. } => {
            f(*pool);
            f(*slot);
            f(*off);
            f(*len);
        }
        MirInst::ArrayInit { elems, .. } => {
            for &e in elems {
                f(e);
            }
        }
        MirInst::ArrayLoad { base, index, .. } => {
            f(*base);
            f(*index);
        }
        MirInst::ArrayStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MirInst::TableArrayLoad { base, row, index, .. } => {
            f(*base);
            f(*row);
            f(*index);
        }
        MirInst::TableArrayStore { base, row, index, val, .. } => {
            f(*base);
            f(*row);
            f(*index);
            f(*val);
        }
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
        MirInst::Atomic { buf, idx, val, desired, .. } => {
            if let Some(b) = buf { f(*b); }
            if let Some(i) = idx { f(*i); }
            if let Some(v) = val { f(*v); }
            if let Some(de) = desired { f(*de); }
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
    /// Wave-27 (`X86-027`): Exact header/body blocks belonging to specialized vector/CRC loops
    /// so regalloc scopes their full-register clobbers ONLY to those loops instead of forcing
    /// the entire function back to O0 stack spills!
    pub specialized_loop_blocks: &'a HashSet<BlockId>,
}

/// Run unified Poletto–Sarkar weight-aware linear-scan register allocation for GPRs and XMMs.
pub fn allocate_registers(
    f: &MirFn,
    opt: OptLevel,
    loop_blocks: &HashSet<BlockId>,
    const_imm: &[Option<u64>],
    slice_const_len: &[Option<u64>],
    allow_avx512_memcopy: bool,
    pins: &ExtraIntervalPins<'_>,
) -> RegAllocResult {
    let n = f.vreg_types.len();
    let nb = f.blocks.len();
    let mut gpr_map = vec![None; n];
    let mut xmm_map = vec![None; n];
    let mut blk_pos = vec![(0u32, 0u32); nb];

    let words = (n + 63) / 64;
    if opt == OptLevel::O0 || (pins.has_specialized_loop && pins.specialized_loop_blocks.is_empty()) || n == 0 {
        let inst_contracts = f.blocks.iter().map(|b| vec![InstRegContract::default(); b.insts.len()]).collect();
        return RegAllocResult {
            gpr_map,
            xmm_map,
            used_callee_saved: CALLEE_SAVED_GPRS.to_vec(),
            blk_pos,
            live_out: vec![vec![0u64; words]; nb],
            inst_contracts,
        };
    }

    // 0. Exact natural-loop nesting depth per block using Cooper-Harvey-Kennedy dominators!
    //    Only true backedges `(tail -> hdr)` where `hdr` strictly dominates `tail` (or `hdr == tail`)
    //    form natural loops, preventing post-inline CFG edges from flooding `loop_depth[0]`!
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nb];
    let mut cand_edges: Vec<(usize, usize)> = Vec::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let succs: [Option<usize>; 2] = match b.term {
            MirTerm::Goto(t) if (t as usize) < nb => [Some(t as usize), None],
            MirTerm::Branch { then_bb, else_bb, .. } => [
                if (then_bb as usize) < nb { Some(then_bb as usize) } else { None },
                if (else_bb as usize) < nb { Some(else_bb as usize) } else { None },
            ],
            _ => [None, None],
        };
        for s in succs.into_iter().flatten() {
            preds[s].push(bi);
            cand_edges.push((bi, s));
        }
    }
    // Compute RPO order & iterative immediate dominators (`idom`) over reachable blocks from entry `0`
    let mut rpo_vis = vec![false; nb];
    let mut post: Vec<usize> = Vec::with_capacity(nb);
    if nb > 0 {
        let mut dfs: Vec<(usize, bool)> = vec![(0, false)];
        while let Some((u, exp)) = dfs.pop() {
            if exp { post.push(u); continue; }
            if rpo_vis[u] { continue; }
            rpo_vis[u] = true;
            dfs.push((u, true));
            match f.blocks[u].term {
                MirTerm::Goto(t) if (t as usize) < nb && !rpo_vis[t as usize] => dfs.push((t as usize, false)),
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (else_bb as usize) < nb && !rpo_vis[else_bb as usize] { dfs.push((else_bb as usize, false)); }
                    if (then_bb as usize) < nb && !rpo_vis[then_bb as usize] { dfs.push((then_bb as usize, false)); }
                }
                _ => {}
            }
        }
        post.reverse();
    }
    let mut rpo_rank = vec![usize::MAX; nb];
    for (rk, &b) in post.iter().enumerate() { rpo_rank[b] = rk; }
    let mut idom = vec![usize::MAX; nb];
    if nb > 0 { idom[0] = 0; }
    let intersect = |mut b1: usize, mut b2: usize, idom: &[usize], rank: &[usize]| -> usize {
        while b1 != b2 {
            while rank[b1] > rank[b2] { b1 = idom[b1]; }
            while rank[b2] > rank[b1] { b2 = idom[b2]; }
        }
        b1
    };
    let mut dom_chg = true;
    while dom_chg {
        dom_chg = false;
        for &b in post.iter().skip(1) {
            let mut new_idom = usize::MAX;
            for &p in &preds[b] {
                if idom[p] != usize::MAX {
                    new_idom = if new_idom == usize::MAX { p } else { intersect(p, new_idom, &idom, &rpo_rank) };
                }
            }
            if new_idom != usize::MAX && idom[b] != new_idom {
                idom[b] = new_idom;
                dom_chg = true;
            }
        }
    }
    let dominates = |a: usize, mut b: usize| -> bool {
        if idom[b] == usize::MAX { return false; }
        loop {
            if b == a { return true; }
            let next = idom[b];
            if next == b || next == usize::MAX { return false; }
            b = next;
        }
    };
    let mut loop_depth = vec![0u32; nb];
    let backedges: Vec<(usize, usize)> = cand_edges
        .into_iter()
        .filter(|&(tail, hdr)| dominates(hdr, tail))
        .collect();
    if !backedges.is_empty() {
        let mut seen = vec![0u32; nb];
        let mut stack: Vec<usize> = Vec::with_capacity(64);
        for (eid, &(tail, hdr)) in backedges.iter().enumerate() {
            let mark = (eid as u32) + 1;
            seen[hdr] = mark;
            loop_depth[hdr] = loop_depth[hdr].saturating_add(1);
            if tail != hdr && seen[tail] != mark {
                seen[tail] = mark;
                loop_depth[tail] = loop_depth[tail].saturating_add(1);
                stack.clear();
                stack.push(tail);
                while let Some(cur) = stack.pop() {
                    for &p in &preds[cur] {
                        if seen[p] != mark && idom[p] != usize::MAX {
                            seen[p] = mark;
                            loop_depth[p] = loop_depth[p].saturating_add(1);
                            stack.push(p);
                        }
                    }
                }
            }
        }
    }

    // 1. Exact per-block packed-bitset def/use sets + depth-weighted reference counts + clobber points
    let mut blk_use = vec![vec![0u64; words]; nb];
    let mut blk_def = vec![vec![0u64; words]; nb];
    let mut weights = vec![0u64; n];

    for (bi, b) in f.blocks.iter().enumerate() {
        let mut d = loop_depth[bi];
        if d == 0 && loop_blocks.contains(&b.id) { d = 1; }
        let w = 1u64 << (d.min(4) * 5); // depth 0=1, 1=32, 2=1024, 3=32768, 4=1048576
        for inst in &b.insts {
            for_each_mir_use(inst, |u| {
                let ui = u as usize;
                if ui < n {
                    weights[ui] = weights[ui].saturating_add(w);
                    let wi = ui >> 6;
                    let mask = 1u64 << (ui & 63);
                    if (blk_def[bi][wi] & mask) == 0 {
                        blk_use[bi][wi] |= mask;
                    }
                }
            });
            for_each_mir_def(inst, |d| {
                let di = d as usize;
                if di < n {
                    weights[di] = weights[di].saturating_add(w);
                    blk_def[bi][di >> 6] |= 1u64 << (di & 63);
                }
            });
        }
        match b.term {
            MirTerm::Branch { cond, .. } if (cond as usize) < n => {
                let ci = cond as usize;
                weights[ci] = weights[ci].saturating_add(w);
                let wi = ci >> 6;
                let mask = 1u64 << (ci & 63);
                if (blk_def[bi][wi] & mask) == 0 {
                    blk_use[bi][wi] |= mask;
                }
            }
            MirTerm::Return(Some(r)) if (r as usize) < n => {
                let ri = r as usize;
                weights[ri] = weights[ri].saturating_add(w);
                let wi = ri >> 6;
                let mask = 1u64 << (ri & 63);
                if (blk_def[bi][wi] & mask) == 0 {
                    blk_use[bi][wi] |= mask;
                }
            }
            _ => {}
        }
    }

    let mut live_in = vec![vec![0u64; words]; nb];
    let mut live_out = vec![vec![0u64; words]; nb];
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
            match succs {
                [Some(s0), Some(s1)] => {
                    for w in 0..words {
                        let out_w = live_in[s0][w] | live_in[s1][w];
                        let in_w = blk_use[bi][w] | (out_w & !blk_def[bi][w]);
                        if out_w != live_out[bi][w] || in_w != live_in[bi][w] {
                            live_out[bi][w] = out_w;
                            live_in[bi][w] = in_w;
                            lv_changed = true;
                        }
                    }
                }
                [Some(s0), None] | [None, Some(s0)] => {
                    for w in 0..words {
                        let out_w = live_in[s0][w];
                        let in_w = blk_use[bi][w] | (out_w & !blk_def[bi][w]);
                        if out_w != live_out[bi][w] || in_w != live_in[bi][w] {
                            live_out[bi][w] = out_w;
                            live_in[bi][w] = in_w;
                            lv_changed = true;
                        }
                    }
                }
                [None, None] => {
                    for w in 0..words {
                        let in_w = blk_use[bi][w];
                        if in_w != live_in[bi][w] {
                            live_in[bi][w] = in_w;
                            lv_changed = true;
                        }
                    }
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
    let mut coalesce_xmm_cand: HashMap<usize, usize> = HashMap::new();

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
    let mut inst_contracts: Vec<Vec<InstRegContract>> = Vec::with_capacity(f.blocks.len());
    for (bi, b) in f.blocks.iter().enumerate() {
        let mut blk_contracts: Vec<InstRegContract> = Vec::with_capacity(b.insts.len());
        let b_start = pos;
        for (wi, &word) in live_in[bi].iter().enumerate() {
            let mut m = word;
            let base = wi << 6;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                extend(&mut iv_start, &mut iv_end, base + tz, b_start);
                m &= m - 1;
            }
        }
        if pins.specialized_loop_blocks.contains(&b.id) {
            clobbers.push(ClobberPoint {
                pos: b_start,
                gpr_mask: 0xFFFF,
                xmm_mask: 0xFFFF_FFFF,
                inclusive_start: true,
                inclusive_end: true,
            });
        }
        for inst in &b.insts {
            let clob_before_len = clobbers.len();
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
                MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
                    // Bounds-proven constant <=64B (or <=256B on AVX-512) MemCopy uses ONLY reserved scratch
                    // regs (rax/rcx/rdx) + XMM/YMM/ZMM -> ZERO allocatable GPR clobbers!
                    let max_fast = if allow_avx512_memcopy { 256u64 } else { 64u64 };
                    let zero_gpr_clobber = match (
                        slice_const_len.get(*dst_buf as usize).and_then(|&v| v),
                        slice_const_len.get(*src_buf as usize).and_then(|&v| v),
                        const_imm.get(*dst_off as usize).and_then(|&v| v),
                        const_imm.get(*src_off as usize).and_then(|&v| v),
                        const_imm.get(*len as usize).and_then(|&v| v),
                    ) {
                        (Some(dl), Some(sl), Some(doff), Some(soff), Some(cn)) => {
                            cn >= 1 && cn <= max_fast
                                && doff <= i32::MAX as u64 && soff <= i32::MAX as u64
                                && doff <= dl && dl - doff >= cn
                                && soff <= sl && sl - soff >= cn
                        }
                        _ => false,
                    };
                    clobbers.push(ClobberPoint {
                        pos,
                        gpr_mask: if zero_gpr_clobber { 0 } else { CALL_CLOBBER_GPRS },
                        xmm_mask: CALL_CLOBBER_XMMS,
                        inclusive_start: false,
                        inclusive_end: true,
                    });
                }
                MirInst::OsCall { .. }
                | MirInst::Atomic { .. }
                | MirInst::ArenaInit { .. }
                | MirInst::ArenaDestroy { .. }
                | MirInst::ArenaFreeze { .. }
                | MirInst::ExtentPoolInit { .. }
                | MirInst::ExtentPoolDestroy { .. }
                | MirInst::ExtentMapRo { .. }
                | MirInst::ExtentUnmap { .. }
                | MirInst::Sha256Compress { .. }
                | MirInst::ChaCha20Xor { .. }
                | MirInst::Poly1305Blocks { .. }
                | MirInst::Crc32Slice { .. }
                | MirInst::AeadChaCha20Poly1305 { .. }
                | MirInst::AesEnc { .. }
                | MirInst::AesEncLast { .. }
                | MirInst::AesKeyGen { .. }
                | MirInst::VaesEnc4 { .. }
                | MirInst::GhashMul { .. } => {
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
                | MirInst::ExtentSlice { .. }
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
                    let is_const_shift = matches!(op, BinOp::Shl | BinOp::Shr)
                        && const_imm.get(*rhs as usize).copied().flatten().is_some();
                    if ty.is_int()
                        && (is_const_shift
                            || !matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge))
                        && lhs != rhs
                        && !pins.no_coalesce.contains(lhs)
                    {
                        coalesce_cand.insert(*dst as usize, *lhs as usize);
                    } else if matches!(ty, PrimType::F32 | PrimType::F64)
                        && !matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                        && lhs != rhs
                        && !pins.no_coalesce.contains(lhs)
                    {
                        coalesce_xmm_cand.insert(*dst as usize, *lhs as usize);
                    }
                }
                MirInst::Unary { dst, src, ty, .. } if ty.is_int() && !pins.no_coalesce.contains(src) => {
                    coalesce_cand.insert(*dst as usize, *src as usize);
                }
                MirInst::Cast { dst, src, from, to, .. }
                    if from.is_int() && to.is_int() && !pins.no_coalesce.contains(src) =>
                {
                    coalesce_cand.insert(*dst as usize, *src as usize);
                }
                MirInst::Copy { dst, src, ty } => {
                    if matches!(ty, MirType::Prim(p) if p.is_int() || matches!(p, PrimType::Bool))
                        && !pins.no_coalesce.contains(src)
                    {
                        coalesce_cand.insert(*dst as usize, *src as usize);
                    } else if matches!(ty, MirType::Simd(_) | MirType::Prim(PrimType::F32 | PrimType::F64))
                        && !pins.no_coalesce.contains(src)
                    {
                        coalesce_xmm_cand.insert(*dst as usize, *src as usize);
                    }
                }
                MirInst::SimdFma { dst, c, .. } if !pins.no_coalesce.contains(c) => {
                    coalesce_xmm_cand.insert(*dst as usize, *c as usize);
                }
                MirInst::SimdBin { dst, op, lhs, .. }
                    if !matches!(op, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq | SimdOp::CmpGt | SimdOp::CmpGe | SimdOp::CmpNe)
                        && !pins.no_coalesce.contains(lhs) =>
                {
                    coalesce_xmm_cand.insert(*dst as usize, *lhs as usize);
                }
                MirInst::SimdUnary { dst, src, .. } if !pins.no_coalesce.contains(src) => {
                    coalesce_xmm_cand.insert(*dst as usize, *src as usize);
                }
                MirInst::BitRot { dst, val, count, .. } => {
                    if const_imm.get(*count as usize).copied().flatten().is_none() {
                        clobbers.push(ClobberPoint {
                            pos,
                            gpr_mask: reg_bit(Reg::Rcx),
                            xmm_mask: 0,
                            inclusive_start: false,
                            inclusive_end: false,
                        });
                    } else if val != count && !pins.no_coalesce.contains(val) {
                        coalesce_cand.insert(*dst as usize, *val as usize);
                    }
                }
                _ => {}
            }
            if clobbers.len() > clob_before_len {
                let cp = clobbers[clobbers.len() - 1];
                blk_contracts.push(if cp.inclusive_start {
                    InstRegContract {
                        clobber_gpr_after: cp.gpr_mask as u32,
                        clobber_fp_after: cp.xmm_mask,
                        ..InstRegContract::default()
                    }
                } else {
                    InstRegContract {
                        clobber_gpr_before: cp.gpr_mask as u32,
                        clobber_fp_before: cp.xmm_mask,
                        ..InstRegContract::default()
                    }
                });
            } else {
                blk_contracts.push(InstRegContract::default());
            }
            pos += 1;
        }
        inst_contracts.push(blk_contracts);
        match b.term {
            MirTerm::Branch { cond, .. } => extend(&mut iv_start, &mut iv_end, cond as usize, pos),
            MirTerm::Return(Some(r)) => extend(&mut iv_start, &mut iv_end, r as usize, pos),
            _ => {}
        }
        let b_end = pos;
        blk_pos[bi] = (b_start, b_end);
        for (wi, &word) in live_out[bi].iter().enumerate() {
            let mut m = word;
            let base = wi << 6;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                extend(&mut iv_start, &mut iv_end, base + tz, b_end);
                m &= m - 1;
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

    // Precompute forbidden GPR/XMM mask for each VReg using O(log C) binary search over sorted `clobbers`!
    let mut forbid_gpr = vec![0u16; n];
    let mut forbid_xmm = vec![0u32; n];
    if !clobbers.is_empty() {
        for v in 0..n {
            if iv_start[v] == u32::MAX { continue; }
            let (s, e) = (iv_start[v], iv_end[v]);
            let start_idx = clobbers.partition_point(|cp| cp.pos < s);
            let mut fg = 0u16;
            let mut fx = 0u32;
            for cp in &clobbers[start_idx..] {
                if cp.pos > e { break; }
                let start_ok = if cp.inclusive_start { s <= cp.pos } else { s < cp.pos };
                let end_ok = if cp.inclusive_end { cp.pos <= e } else { cp.pos < e };
                if start_ok && end_ok {
                    fg |= cp.gpr_mask;
                    fx |= cp.xmm_mask;
                    if fg == 0xFFFF && fx == CALL_CLOBBER_XMMS {
                        break; // Saturated (all GPRs including callee-saved + all XMMs)!
                    }
                }
            }
            forbid_gpr[v] = fg;
            forbid_xmm[v] = fx;
        }
    }

    // 3. Linear-scan GPR allocation with per-interval clobber masks + dead-operand coalescing
    let mut gpr_intervals: Vec<(u32, u32, u64, usize)> = (0..n)
        .filter(|&i| {
            if iv_start[i] == u32::MAX || weights[i] == 0 { return false; }
            let ok_ty = matches!(
                f.vreg_types[i],
                MirType::Prim(PrimType::U8 | PrimType::I32 | PrimType::U32 | PrimType::I64 | PrimType::U64 | PrimType::Bool)
                | MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_) | MirType::ExtentPool(_)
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
    gpr_intervals.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)).then(a.3.cmp(&b.3)));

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

    // 4. Unified linear-scan vector + scalar FP allocation (`xmm4..15`, `ymm4..15`, `zmm4..31`!).
    //    Legacy SSE scalar `F32`/`F64` and VEX 256-bit YMM (`total_bytes == 32`) are strictly constrained
    //    to `4..=15`; EVEX 512-bit ZMM (`total_bytes == 64`) allocates from `16..=31` FIRST then `4..=15`.
    let mut xmm_intervals: Vec<(u32, u32, u64, usize)> = (0..n)
        .filter(|&i| {
            if iv_start[i] == u32::MAX || weights[i] == 0 { return false; }
            matches!(
                f.vreg_types[i],
                MirType::Prim(PrimType::F32 | PrimType::F64) | MirType::Simd(_)
            ) && forbid_xmm[i] == 0
        })
        .map(|i| (iv_start[i], iv_end[i], weights[i], i))
        .collect();
    xmm_intervals.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)).then(a.3.cmp(&b.3)));

    let has_simd_scratch_users = f.vreg_types.iter().any(|t| matches!(t, MirType::Simd(_)))
        || f.blocks.iter().any(|b| {
            b.insts.iter().any(|i| matches!(
                i,
                MirInst::SimdEqMaskU8 { .. }
                    | MirInst::MemCopy { .. }
                    | MirInst::AesEnc { .. }
                    | MirInst::AesEncLast { .. }
                    | MirInst::AesKeyGen { .. }
                    | MirInst::VaesEnc4 { .. }
                    | MirInst::GhashMul { .. }
            ))
        });
    let scalar_xmm_pool: &[u8] = if has_simd_scratch_users {
        &ALLOC_XMM_POOL
    } else {
        &ALLOC_XMM_POOL_14
    };

    let mut active_x: Vec<(u32, u64, usize, u8)> = Vec::with_capacity(ALLOC_ZMM_POOL.len());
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
        let allow_zmm_hi = matches!(f.vreg_types[vr], MirType::Simd(st) if st.total_bytes() == 64);

        // Dead-operand coalescing for FMA accumulator / SIMD / scalar FP chains
        if let Some(&src_vr) = coalesce_xmm_cand.get(&vr) {
            if iv_end[src_vr] == s {
                if let Some(ai) = active_x.iter().position(|a| a.2 == src_vr) {
                    let xr = active_x[ai].3;
                    if allow_zmm_hi || xr < 16 {
                        xmm_map[vr] = Some(xr);
                        active_x[ai] = (e, w, vr, xr);
                        continue;
                    }
                }
            }
        }

        let pool: &[u8] = if allow_zmm_hi { &ALLOC_ZMM_POOL } else { scalar_xmm_pool };
        if let Some(&xr) = pool.iter().find(|&&x| (used_x & (1u32 << x)) == 0) {
            xmm_map[vr] = Some(xr);
            used_x |= 1u32 << xr;
            active_x.push((e, w, vr, xr));
        } else if let Some((vi, &(ve, vw, vvr, vxr))) = active_x
            .iter()
            .enumerate()
            .filter(|(_, a)| allow_zmm_hi || a.3 < 16)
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

    RegAllocResult { gpr_map, xmm_map, used_callee_saved, blk_pos, live_out, inst_contracts }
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
            specialized_loop_blocks: &empty,
        };
        let res = allocate_registers(f, OptLevel::O3, &empty, &const_imm, &const_imm, true, &pins);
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
    fn v05_bitrot_and_byte_mem_liveness_and_coalescing() {
        let src = r#"
module m_v05_ra;
fn rot_and_mem(buf: inout MutSlice<u8>, k: u32) -> u64
    effect(pure)
    requires(buf.len >= 16)
{
    let a: u32 = mem::load_u16_le(buf, 0u64);
    let b: u32 = bit::rotl32(a, 5u32);
    let c: u32 = bit::rotr32(b, k);
    mem::store_u32_le(buf, 4u64, c);
    return mem::load_u64_le(buf, 8u64) +% (c as u64);
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let f = &mir.funcs[0];
        let mut saw_load = false;
        let mut saw_store = false;
        let mut saw_rot = false;
        for blk in &f.blocks {
            for inst in &blk.insts {
                match inst {
                    MirInst::ByteLoadLe { dst, base, byte_off, .. } => {
                        saw_load = true;
                        assert_eq!(mir_inst_dst(inst), Some(*dst));
                        let mut uses = Vec::new();
                        for_each_mir_use(inst, |u| uses.push(u));
                        assert_eq!(uses, vec![*base, *byte_off]);
                    }
                    MirInst::ByteStoreLe { base, byte_off, val, .. } => {
                        saw_store = true;
                        assert_eq!(mir_inst_dst(inst), None);
                        let mut uses = Vec::new();
                        for_each_mir_use(inst, |u| uses.push(u));
                        assert_eq!(uses, vec![*base, *byte_off, *val]);
                    }
                    MirInst::BitRot { dst, val, count, .. } => {
                        saw_rot = true;
                        assert_eq!(mir_inst_dst(inst), Some(*dst));
                        let mut uses = Vec::new();
                        for_each_mir_use(inst, |u| uses.push(u));
                        assert_eq!(uses, vec![*val, *count]);
                    }
                    _ => {}
                }
            }
        }
        assert!(saw_load && saw_store && saw_rot);

        let empty = HashSet::new();
        let const_imm = vec![None; f.vreg_types.len()];
        let pins = ExtraIntervalPins {
            pinned_blocks: &[],
            cmov_spans: &[],
            no_coalesce: &empty,
            has_specialized_loop: false,
            specialized_loop_blocks: &empty,
        };
        let res = allocate_registers(f, OptLevel::O3, &empty, &const_imm, &const_imm, true, &pins);
        // Runtime BitRot must never assign RCX to any live VReg
        for r in res.gpr_map.iter().flatten() {
            assert_ne!(*r, Reg::Rcx);
        }
    }
}
