// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Cycle 2 MIR -> Native x86-64 / AVX2 / AVX-512 Lowering:
//! - H2.1: Weighted Physical GPR Register Allocator (11 GPRs leaf / 5 callee-saved w/ calls;
//!         rax/rcx/rdx permanently reserved as fixed/scratch per 63a #1 & #2) + immediate ALU/shift/imul
//! - H2.2: Fused Compare-Branch (`cmp; jcc`) + Pure Total Diamond `CMOV` Lowering (63a #3 & #4)
//! - H2.3: 3-Way Contiguous-Block Hardware `crc32c` + `pclmulqdq` Folding (63a #5)
//! - H2.1b: 2x Unrolled AVX-512 Auto-SoA Loop (32x f32/iter) + `{k1}{z}` Tail

use std::collections::{HashMap, HashSet};
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use crate::asm_x86::*;
use crate::crc_fold::emit_crc32c_u64_fast_loop;

const ARG_GPRS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];
/// Callee-saved GPR pool (safe across calls per 63a #1)
const CALLEE_SAVED_POOL: [Reg; 5] = [Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15];
/// Extended leaf-function GPR pool when `ArenaAlloc*`/`DisjointCheck`/vectorized loops use `r8/r9/r11` as scratch (8 safe regs).
const LEAF_GPR_POOL: [Reg; 8] = [
    Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15,
    Reg::R10, Reg::Rsi, Reg::Rdi,
];
/// Pure leaf-function GPR pool (zero calls, zero `ArenaAlloc*`, zero `DisjointCheck`, zero specialized loops -> `r8/r9/r11` never clobbered: 11 safe regs!).
const PURE_LEAF_GPR_POOL: [Reg; 11] = [
    Reg::Rbx, Reg::R12, Reg::R13, Reg::R14, Reg::R15,
    Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::Rsi, Reg::Rdi,
];

#[derive(Debug, Clone)]
pub struct CompiledFnInfo {
    pub name: String,
    pub export_sym: String,
    pub offset: usize,
    pub size: usize,
    pub used_avx: bool,
    pub vectorized_loops: usize,
}

#[derive(Debug, Clone)]
pub struct CompiledModule {
    pub code: Vec<u8>,
    pub funcs: Vec<CompiledFnInfo>,
    pub main_offset: Option<usize>,
    /// R3-4 (F21): External `call rel32` relocation entries `(text_offset, symbol_name)`
    pub reloc_calls: Vec<(usize, String)>,
}

pub fn compile_module_x86(module: &MirModule, cpu: CpuTarget, opt: OptLevel) -> Result<CompiledModule, String> {
    let mut asm = X86Asm::new();
    let mut fn_labels: HashMap<String, usize> = HashMap::new();
    for f in &module.funcs {
        if fn_labels.contains_key(&f.name) {
            return Err(format!("F03: duplicate function symbol '{}' in MIR module", f.name));
        }
        fn_labels.insert(f.name.clone(), asm.new_label());
    }

    let mut infos = Vec::with_capacity(module.funcs.len());
    let mut main_offset = None;

    for f in &module.funcs {
        asm.align16();
        let start_off = asm.code.len();
        let lbl = fn_labels[&f.name];
        asm.bind_label(lbl);

        let (used_avx, vectorized_loops) = lower_fn(&mut asm, f, module, &fn_labels, cpu, opt)?;
        let size = asm.code.len() - start_off;
        if f.name == "main" {
            main_offset = Some(start_off);
        }
        let export_sym = f.export_sym.clone().unwrap_or_else(|| f.name.clone());
        infos.push(CompiledFnInfo {
            name: f.name.clone(),
            export_sym,
            offset: start_off,
            size,
            used_avx,
            vectorized_loops,
        });
    }

    asm.finalize()?;
    Ok(CompiledModule { code: asm.code, funcs: infos, main_offset, reloc_calls: asm.reloc_calls })
}

struct InvertedLoopInfo {
    _preheader: BlockId,
    header: BlockId,
    body_bb: BlockId,
    _latch_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    strip_tail_insts: usize, // 1 if coalesced `iv = iv +% 1`, 2 if `t = iv +% 1; iv = t`
}

struct FnLayout {
    slot_off: Vec<i32>,
    len_slot: HashMap<VReg, i32>,
    /// 24-byte stack header `[base, cursor, cap]` for each local `ArenaInit` VReg
    arena_hdr_off: HashMap<VReg, i32>,
    /// Physical GPR assigned to each VReg (None = lives in stack slot)
    reg_map: Vec<Option<Reg>>,
    /// Immutable constant integer value if a VReg is defined once by `ConstInt`
    const_imm: Vec<Option<u64>>,
    /// True if a 64-bit ConstInt was LICM-hoisted into a unique loop preheader (63a Cycle 3 #4!)
    hoisted_consts: Vec<bool>,
    frame_size: i32,
}

struct FnPlans {
    layout: FnLayout,
    cmov_chains: HashMap<BlockId, CmovChain>,
    skip_blocks: HashSet<BlockId>,
    hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>>,
    inv_by_preheader: HashMap<BlockId, InvertedLoopInfo>,
    inv_by_latch: HashMap<BlockId, InvertedLoopInfo>,
}

impl FnLayout {
    fn compute(f: &MirFn, opt: OptLevel, has_specialized_loop: bool) -> FnPlans {
        let n = f.vreg_types.len();
        let mut cur = 40i32; // Reserve -8..-40 for callee-saved rbx, r12..r15
        let mut slot_off = vec![0i32; n];
        let mut len_slot = HashMap::new();
        let mut arena_hdr_off = HashMap::new();
        for (i, ty) in f.vreg_types.iter().enumerate() {
            let vr = i as VReg;
            match ty {
                MirType::Simd(_) => {
                    cur = (cur + 63) & !63;
                    cur += 64;
                    slot_off[i] = -cur;
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                    cur += 8;
                    len_slot.insert(vr, -cur);
                }
                _ => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                }
            }
        }
        // Reserve 24-byte [base, cursor, cap] header on the stack for each local ArenaInit
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ArenaInit { dst, .. } = *inst {
                    arena_hdr_off.entry(dst).or_insert_with(|| {
                        cur = (cur + 7) & !7;
                        cur += 24;
                        -cur
                    });
                }
            }
        }
        let frame_size = ((cur + 63) & !63).max(64);

        // Identify immutable ConstInt VRegs (defined once, never mutated)
        let mut def_count = vec![0u32; n];
        let mut const_cand: Vec<Option<u64>> = vec![None; n];
        let mut has_call = false;
        let mut uses_r8_r11_scratch = false;
        let mut loop_blocks = HashSet::new();
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::LoopHint { header, .. } = *inst {
                    loop_blocks.insert(header);
                    if let Some(hb) = f.blocks.get(header as usize) {
                        if let MirTerm::Branch { then_bb, .. } = hb.term {
                            loop_blocks.insert(then_bb);
                        }
                    }
                }
                if matches!(inst, MirInst::Call { .. } | MirInst::ArenaInit { .. }) {
                    has_call = true;
                }
                if matches!(inst, MirInst::ArenaAllocSlice { .. } | MirInst::ArenaAllocTable { .. } | MirInst::DisjointCheck { .. }) {
                    uses_r8_r11_scratch = true;
                }
                if let MirInst::ConstInt { dst, val, .. } = *inst {
                    def_count[dst as usize] += 1;
                    const_cand[dst as usize] = Some(val);
                } else if let Some(d) = inst_dst(inst) {
                    def_count[d as usize] += 1;
                    const_cand[d as usize] = None;
                }
            }
        }
        // Propagate loop membership to blocks nested inside a loop body (e.g. if/else inside a for loop!)
        let mut changed = true;
        while changed {
            changed = false;
            for b in &f.blocks {
                if loop_blocks.contains(&b.id) { continue; }
                let jumps_into_loop = match b.term {
                    MirTerm::Goto(t) => loop_blocks.contains(&t),
                    MirTerm::Branch { then_bb, else_bb, .. } => loop_blocks.contains(&then_bb) || loop_blocks.contains(&else_bb),
                    _ => false,
                };
                if jumps_into_loop && b.id > 0 {
                    // Check if any block in loop_blocks reaches b
                    let reached = f.blocks.iter().any(|p| loop_blocks.contains(&p.id) && match p.term {
                        MirTerm::Goto(t) => t == b.id,
                        MirTerm::Branch { then_bb, else_bb, .. } => then_bb == b.id || else_bb == b.id,
                        _ => false,
                    });
                    if reached {
                        loop_blocks.insert(b.id);
                        changed = true;
                    }
                }
            }
        }

        let const_imm: Vec<Option<u64>> = (0..n).map(|i| {
            if def_count[i] == 1 && !f.vreg_names.contains_key(&(i as VReg)) { const_cand[i] } else { None }
        }).collect();

        // Build CFG predecessor lists for strict single-preheader dominance checks (63a Cycle 3 #4 & #5!)
        let nb = f.blocks.len();
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); nb];
        for b in &f.blocks {
            match b.term {
                MirTerm::Goto(t) if (t as usize) < nb => preds[t as usize].push(b.id),
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nb { preds[then_bb as usize].push(b.id); }
                    if (else_bb as usize) < nb && else_bb != then_bb { preds[else_bb as usize].push(b.id); }
                }
                _ => {}
            }
        }

        // Pre-detect strict single-preheader/single-latch inverted loops & 64-bit LICM candidates (63a #4 & #5!)
        let mut inv_by_preheader: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut inv_by_latch: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut licm_cands: Vec<(BlockId, Vec<BlockId>, VReg, u64)> = Vec::new(); // (preheader, loop_region, dst, val)
        if opt != OptLevel::O0 && !has_specialized_loop {
            for b in &f.blocks {
                for inst in &b.insts {
                    if let MirInst::LoopHint { header, iv, end, step: 1, inclusive: false, .. } = *inst {
                        if !matches!(b.term, MirTerm::Goto(t) if t == header) { continue; }
                        let h_preds = &preds[header as usize];
                        if h_preds.len() != 2 { continue; } // Strictly require unique preheader + single latch!
                        let latch_bb = if h_preds[0] == b.id { h_preds[1] }
                            else if h_preds[1] == b.id { h_preds[0] }
                            else { continue; };
                        let Some(hblk) = f.blocks.get(header as usize) else { continue; };
                        let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { continue; };

                        // Collect exact loop region reachable from body_bb before hitting header
                        let mut region = HashSet::new();
                        let mut work = vec![body_bb];
                        let mut has_side_exit = false;
                        let mut has_loop_call = false;
                        while let Some(cur) = work.pop() {
                            if cur == header || !region.insert(cur) { continue; }
                            let Some(cb) = f.blocks.get(cur as usize) else { has_side_exit = true; break; };
                            if cb.insts.iter().any(|i| matches!(i, MirInst::Call { .. })) { has_loop_call = true; }
                            match cb.term {
                                MirTerm::Goto(t) => {
                                    if t == exit_bb { has_side_exit = true; }
                                    else if t != header { work.push(t); }
                                }
                                MirTerm::Branch { then_bb, else_bb, .. } => {
                                    if then_bb == exit_bb || else_bb == exit_bb { has_side_exit = true; }
                                    else {
                                        if then_bb != header { work.push(then_bb); }
                                        if else_bb != header { work.push(else_bb); }
                                    }
                                }
                                MirTerm::Return(_) | MirTerm::Trap(_) => { has_side_exit = true; }
                            }
                        }

                        // Merge exact reachable loop `region` into `loop_blocks` so all nested arms get full loop weight!
                        if region.contains(&latch_bb) {
                            for &rbb in &region { loop_blocks.insert(rbb); }
                        }
                        // Collect 64-bit LICM constant candidates inside this single-entry no-call loop (O3 only!)
                        if opt == OptLevel::O3 && !has_loop_call && !has_call && region.contains(&latch_bb) {
                            let reg_vec: Vec<BlockId> = region.iter().copied().collect();
                            for &rbb in &region {
                                for ri in &f.blocks[rbb as usize].insts {
                                    if let MirInst::ConstInt { dst, ty, val } = *ri {
                                        if def_count[dst as usize] == 1
                                            && matches!(ty, PrimType::U64 | PrimType::I64)
                                            && val > i32::MAX as u64
                                        {
                                            licm_cands.push((b.id, reg_vec.clone(), dst, val));
                                        }
                                    }
                                }
                            }
                        }

                        // Strict inverted-loop CFG verification (63a #5!)
                        if has_side_exit || !region.contains(&latch_bb) { continue; }
                        // Header must ONLY check `cond = (iv < end)`!
                        if hblk.insts.len() != 1 { continue; }
                        let header_ok = matches!(
                            hblk.insts[0],
                            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
                                if dst == cond && lhs == iv && rhs == end
                        );
                        if !header_ok { continue; }
                        // Latch must end in `iv = iv +% 1; goto header` (either coalesced 1 inst or 2 insts)
                        let lblk = &f.blocks[latch_bb as usize];
                        if !matches!(lblk.term, MirTerm::Goto(t) if t == header) { continue; }
                        let strip_tail_insts = if let Some(MirInst::Binary { dst, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. }) = lblk.insts.last() {
                            if *dst == iv && *lhs == iv && const_imm[*rhs as usize] == Some(1) { 1 } else { 0 }
                        } else if lblk.insts.len() >= 2 {
                            match (&lblk.insts[lblk.insts.len() - 2], lblk.insts.last().unwrap()) {
                                (
                                    MirInst::Binary { dst: t, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. },
                                    MirInst::Copy { dst, src, .. },
                                ) if *dst == iv && *src == *t && *lhs == iv && const_imm[*rhs as usize] == Some(1) => 2,
                                _ => 0,
                            }
                        } else { 0 };
                        if strip_tail_insts == 0 { continue; }
                        // Verify NO other instruction in the loop writes `iv` or `end`!
                        let mut iv_or_end_mutated = false;
                        for &rbb in &region {
                            let bl = &f.blocks[rbb as usize];
                            let lim = if rbb == latch_bb { bl.insts.len() - strip_tail_insts } else { bl.insts.len() };
                            for ri in &bl.insts[..lim] {
                                if let Some(d) = inst_dst(ri) {
                                    if d == iv || d == end { iv_or_end_mutated = true; }
                                }
                            }
                        }
                        if iv_or_end_mutated { continue; }
                        // Verify preheader is NOT already inverted and latch_bb is NOT already another latch
                        if inv_by_preheader.contains_key(&b.id) || inv_by_latch.contains_key(&latch_bb) { continue; }
                        let info = InvertedLoopInfo {
                            _preheader: b.id, header, body_bb, _latch_bb: latch_bb, exit_bb, iv, end, strip_tail_insts,
                        };
                        inv_by_preheader.insert(b.id, InvertedLoopInfo { ..info });
                        inv_by_latch.insert(latch_bb, info);
                    }
                }
            }
        }

        // Pre-detect pure total `CMOV` multi-way diamond chains BEFORE linear scan so all chain inputs
        // (`op_vreg`, `target_vreg`, and arm-external operands) stay live across ALL reordered arms!
        let mut cmov_chains: HashMap<BlockId, CmovChain> = HashMap::new();
        let mut cmov_skip: HashSet<BlockId> = HashSet::new();
        for info in inv_by_preheader.values() {
            cmov_skip.insert(info.header); // Inverted loop eliminates top-test header!
        }
        if opt == OptLevel::O3 && !has_specialized_loop {
            for b in &f.blocks {
                if cmov_skip.contains(&b.id) { continue; }
                if let Some(chain) = detect_cmov_chain(f, b.id, &const_imm) {
                    for &sb in &chain.absorbed_blocks {
                        cmov_skip.insert(sb);
                    }
                    cmov_chains.insert(b.id, chain);
                }
            }
        }

        // True CFG-Liveness Poletto-Sarkar Weight-Aware Linear-Scan GPR Allocator (63a #1 & #2 compliant!)
        let mut reg_map = vec![None; n];
        let mut hoisted_consts = vec![false; n];
        let mut hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>> = HashMap::new();
        if opt != OptLevel::O0 && !has_specialized_loop && n > 0 {
            // 1. Compute exact per-block def/use sets and backward liveness fixpoint (live_in / live_out)
            let mut blk_use: Vec<Vec<bool>> = vec![vec![false; n]; nb];
            let mut blk_def: Vec<Vec<bool>> = vec![vec![false; n]; nb];
            let mut weights = vec![0u64; n];
            for (bi, b) in f.blocks.iter().enumerate() {
                let w = if loop_blocks.contains(&b.id) { 32u64 } else { 1u64 };
                for inst in &b.insts {
                    for_each_use(inst, |u| {
                        let ui = u as usize;
                        weights[ui] += w;
                        if !blk_def[bi][ui] { blk_use[bi][ui] = true; }
                    });
                    if let Some(d) = inst_dst(inst) {
                        let di = d as usize;
                        weights[di] += w;
                        blk_def[bi][di] = true;
                    }
                }
                match b.term {
                    MirTerm::Branch { cond, .. } => {
                        let ci = cond as usize;
                        weights[ci] += w;
                        if !blk_def[bi][ci] { blk_use[bi][ci] = true; }
                    }
                    MirTerm::Return(Some(r)) => {
                        let ri = r as usize;
                        weights[ri] += w;
                        if !blk_def[bi][ri] { blk_use[bi][ri] = true; }
                    }
                    _ => {}
                }
            }
            let mut live_in: Vec<Vec<bool>> = vec![vec![false; n]; nb];
            let mut live_out: Vec<Vec<bool>> = vec![vec![false; n]; nb];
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
                            if live_in[s][v] { out_v = true; break; }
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

            // 2. Build conservative linear live intervals [start, end] across linearized block/instruction positions
            let mut iv_start = vec![u32::MAX; n];
            let mut iv_end = vec![0u32; n];
            let mut extend = |v: usize, pos: u32| {
                if pos < iv_start[v] { iv_start[v] = pos; }
                if pos > iv_end[v] { iv_end[v] = pos; }
            };
            // Parameters are all simultaneously live at position 0 (ensuring distinct param registers)
            for p in &f.params {
                extend(p.vreg as usize, 0);
            }
            let mut blk_pos: Vec<(u32, u32)> = vec![(0, 0); nb];
            let mut pos = 1u32;
            for (bi, b) in f.blocks.iter().enumerate() {
                let b_start = pos;
                for v in 0..n {
                    if live_in[bi][v] { extend(v, b_start); }
                }
                for inst in &b.insts {
                    for_each_use(inst, |u| extend(u as usize, pos));
                    if let Some(d) = inst_dst(inst) { extend(d as usize, pos); }
                    pos += 1;
                }
                match b.term {
                    MirTerm::Branch { cond, .. } => extend(cond as usize, pos),
                    MirTerm::Return(Some(r)) => extend(r as usize, pos),
                    _ => {}
                }
                let b_end = pos;
                blk_pos[bi] = (b_start, b_end);
                for v in 0..n {
                    if live_out[bi][v] { extend(v, b_end); }
                }
                pos += 1;
            }
            // Extend live intervals of `op_vreg`, `target_vreg`, and all cross-arm inputs across the entire CMOV chain span!
            for (&start_bb, chain) in &cmov_chains {
                let mut c_min = blk_pos[start_bb as usize].0;
                let mut c_max = blk_pos[start_bb as usize].1;
                for &ab in &chain.absorbed_blocks {
                    if (ab as usize) < nb {
                        c_min = c_min.min(blk_pos[ab as usize].0);
                        c_max = c_max.max(blk_pos[ab as usize].1);
                    }
                }
                let mut pinned_inputs = HashSet::new();
                pinned_inputs.insert(chain.op_vreg);
                pinned_inputs.insert(chain.target_vreg);
                for arm in &chain.arms {
                    let mut arm_defs = HashSet::new();
                    for inst in &arm.insts {
                        for_each_use(inst, |u| { if !arm_defs.contains(&u) { pinned_inputs.insert(u); } });
                        if let Some(d) = inst_dst(inst) { arm_defs.insert(d); }
                    }
                    if !arm_defs.contains(&arm.res_vreg) { pinned_inputs.insert(arm.res_vreg); }
                }
                for pv in pinned_inputs {
                    extend(pv as usize, c_min);
                    extend(pv as usize, c_max);
                }
            }
            // Extend live intervals of LICM-hoisted 64-bit constants from preheader through EVERY block in its loop region (63a #4!)
            for (pre_bb, reg_vec, dst, _) in &licm_cands {
                if (*pre_bb as usize) < nb {
                    let mut min_p = blk_pos[*pre_bb as usize].1;
                    let mut max_p = min_p;
                    for &rbb in reg_vec {
                        if (rbb as usize) < nb {
                            min_p = min_p.min(blk_pos[rbb as usize].0);
                            max_p = max_p.max(blk_pos[rbb as usize].1);
                        }
                    }
                    extend(*dst as usize, min_p);
                    extend(*dst as usize, max_p);
                    weights[*dst as usize] = weights[*dst as usize].saturating_add(128);
                }
            }

            // 3. Filter allocatable integer/pointer VRegs (skipping inlineable immediate ConstInts!)
            let mut intervals: Vec<(u32, u32, u64, usize)> = (0..n)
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
            intervals.sort_by(|a, b| a.0.cmp(&b.0).then(b.2.cmp(&a.2)).then(a.3.cmp(&b.3)));

            // 4. Weight-aware linear scan with strict `<` expiration (zero intra-instruction dst/rhs aliasing!)
            let pool: &[Reg] = if has_call {
                &CALLEE_SAVED_POOL
            } else if uses_r8_r11_scratch || has_specialized_loop {
                &LEAF_GPR_POOL
            } else {
                &PURE_LEAF_GPR_POOL
            };
            let mut free_regs: Vec<Reg> = pool.iter().rev().copied().collect();
            // active: (end, weight, vreg, reg)
            let mut active: Vec<(u32, u64, usize, Reg)> = Vec::with_capacity(pool.len());

            for &(s, e, w, vr) in &intervals {
                // Expire strictly finished intervals (`active.end < s`) so same-instruction def/use never collide
                let mut i = 0;
                while i < active.len() {
                    if active[i].0 < s {
                        let (_, _, _, r) = active.swap_remove(i);
                        free_regs.push(r);
                    } else {
                        i += 1;
                    }
                }
                if let Some(r) = free_regs.pop() {
                    reg_map[vr] = Some(r);
                    active.push((e, w, vr, r));
                } else {
                    // Spill victim: lowest loop-weight active interval (tie-break: furthest end point)
                    if let Some((vi, &(ve, vw, vvr, vreg))) = active
                        .iter()
                        .enumerate()
                        .min_by(|(_, a), (_, b)| a.1.cmp(&b.1).then(b.0.cmp(&a.0)))
                    {
                        if w > vw || (w == vw && e < ve) {
                            reg_map[vvr] = None;
                            reg_map[vr] = Some(vreg);
                            active[vi] = (e, w, vr, vreg);
                        }
                    }
                }
            }
            // Finalize LICM hoisted 64-bit constants ONLY for those that actually won a physical GPR!
            for (pre_bb, _, dst, val) in &licm_cands {
                if let Some(r) = reg_map[*dst as usize] {
                    hoisted_consts[*dst as usize] = true;
                    hoisted_at_bb.entry(*pre_bb).or_default().push((r, *val));
                }
            }
        }

        FnPlans {
            layout: Self { slot_off, len_slot, arena_hdr_off, reg_map, const_imm, hoisted_consts, frame_size },
            cmov_chains,
            skip_blocks: cmov_skip,
            hoisted_at_bb,
            inv_by_preheader,
            inv_by_latch,
        }
    }

    #[inline]
    fn read_gpr(&self, asm: &mut X86Asm, vr: VReg, scratch: Reg) -> Reg {
        if let Some(r) = self.reg_map[vr as usize] {
            r
        } else if let Some(imm) = self.const_imm[vr as usize] {
            asm.mov_ri64(scratch, imm);
            scratch
        } else {
            asm.mov_load64(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            scratch
        }
    }

    #[inline]
    fn write_gpr(&self, asm: &mut X86Asm, vr: VReg, src: Reg) {
        if let Some(r) = self.reg_map[vr as usize] {
            asm.mov_rr(r, src);
        } else {
            asm.mov_store64(Reg::Rbp, self.slot_off[vr as usize], src);
        }
    }

    /// Safe signed-32-bit immediate check per 63a #2 (for unsigned 64-bit ops, require `<= i32::MAX`!).
    #[inline]
    fn safe_imm32(&self, vr: VReg, ty: PrimType) -> Option<i32> {
        let v = self.const_imm[vr as usize]?;
        if matches!(ty, PrimType::U64 | PrimType::I64) {
            if v <= i32::MAX as u64 { Some(v as i32) } else { None }
        } else if v <= u32::MAX as u64 {
            Some(v as u32 as i32)
        } else {
            None
        }
    }
}

fn inst_dst(inst: &MirInst) -> Option<VReg> {
    match inst {
        MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. }
        | MirInst::Copy { dst, .. } | MirInst::Unary { dst, .. } | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. } | MirInst::SliceLen { dst, .. } | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdLoad { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. } | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. } | MirInst::Crc32c { dst, .. } | MirInst::ArenaInit { dst, .. }
        | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. } => Some(*dst),
        MirInst::Call { dst, .. } => *dst,
        _ => None,
    }
}

fn for_each_use(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. } | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. } => f(*src),
        MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::DisjointCheck { a: lhs, b: rhs, .. } => { f(*lhs); f(*rhs); }
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => { f(*base); f(*index); }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => { f(*base); f(*index); f(*val); }
        MirInst::SimdFma { a, b, c, .. } => { f(*a); f(*b); f(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { f(*mask); f(*a); f(*b); }
        MirInst::Crc32c { acc, val, .. } => { f(*acc); f(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => f(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => { f(*arena); f(*len); }
        MirInst::ArenaReset { arena, .. } => f(*arena),
        MirInst::Call { args, .. } => for &a in args { f(a); },
        _ => {}
    }
}

fn lower_fn(
    asm: &mut X86Asm,
    f: &MirFn,
    module: &MirModule,
    fn_labels: &HashMap<String, usize>,
    cpu: CpuTarget,
    opt: OptLevel,
) -> Result<(bool, usize), String> {
    // Detect specialized vector loops (Auto-SoA AVX-512/AVX2) AND 3-way hardware CRC32C loops (O3 only!)
    let mut vec_loop_headers: HashMap<BlockId, VecLoopInfo> = HashMap::new();
    let mut crc_loop_headers: HashMap<BlockId, CrcLoopInfo> = HashMap::new();
    if opt == OptLevel::O3 {
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::LoopHint { header, iv, start, end, step: 1, inclusive: false } = *inst {
                    if cpu != CpuTarget::Scalar {
                        if let Some(info) = detect_f32_vector_loop(f, header, iv, start, end, cpu) {
                            vec_loop_headers.insert(header, info);
                            continue;
                        }
                    }
                    if let Some(cinfo) = detect_crc32c_u64_loop(f, header, iv, start, end) {
                        crc_loop_headers.insert(header, cinfo);
                    }
                }
            }
        }
    }

    let has_specialized = !vec_loop_headers.is_empty() || !crc_loop_headers.is_empty();
    let plans = FnLayout::compute(f, opt, has_specialized);
    let layout = plans.layout;
    let cmov_chains = plans.cmov_chains;
    let mut skip_blocks = plans.skip_blocks;
    let hoisted_at_bb = plans.hoisted_at_bb;
    let inv_by_preheader = plans.inv_by_preheader;
    let inv_by_latch = plans.inv_by_latch;
    let mut used_avx = false;
    let mut vectorized_loops = 0usize;

    // Prologue: save rbp + callee-saved rbx, r12..r15
    asm.push(Reg::Rbp);
    asm.mov_rr(Reg::Rbp, Reg::Rsp);
    asm.sub_ri32(Reg::Rsp, layout.frame_size);
    asm.mov_store64(Reg::Rbp, -8, Reg::Rbx);
    asm.mov_store64(Reg::Rbp, -16, Reg::R12);
    asm.mov_store64(Reg::Rbp, -24, Reg::R13);
    asm.mov_store64(Reg::Rbp, -32, Reg::R14);
    asm.mov_store64(Reg::Rbp, -40, Reg::R15);

    // First spill all incoming SysV AMD64 arguments into stack slots so parameter copies never clobber live arg regs!
    let mut gpr_idx = 0usize;
    let mut xmm_idx = 0u8;
    let mut stack_arg_off = 16i32;

    let spill_gpr_arg = |asm: &mut X86Asm, dst_off: i32, gpr_idx: &mut usize, stack_arg_off: &mut i32| {
        if *gpr_idx < ARG_GPRS.len() {
            asm.mov_store64(Reg::Rbp, dst_off, ARG_GPRS[*gpr_idx]);
            *gpr_idx += 1;
        } else {
            asm.mov_load64(Reg::Rax, Reg::Rbp, *stack_arg_off);
            asm.mov_store64(Reg::Rbp, dst_off, Reg::Rax);
            *stack_arg_off += 8;
        }
    };

    // F06: Reject SIMD types crossing scalar SysV ABI directly (params or return)!
    if matches!(f.ret_ty, MirType::Simd(_)) {
        return Err(format!("F06: SIMD return type {:?} cannot cross scalar SysV ABI directly", f.ret_ty));
    }
    for p in &f.params {
        if matches!(p.ty, MirType::Simd(_)) {
            return Err(format!("F06: SIMD parameter '{}' ({:?}) cannot cross scalar SysV ABI directly", p.name, p.ty));
        }
    }

    for p in &f.params {
        match &p.ty {
            MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                if xmm_idx < 8 {
                    asm.movq_r_x(Reg::Rax, xmm_idx);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    xmm_idx += 1;
                } else {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    stack_arg_off += 8;
                }
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                spill_gpr_arg(asm, layout.slot_off[p.vreg as usize], &mut gpr_idx, &mut stack_arg_off);
                let loff = layout.len_slot[&p.vreg];
                spill_gpr_arg(asm, loff, &mut gpr_idx, &mut stack_arg_off);
                if let Some(lv) = p.len_vreg {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[lv as usize], Reg::Rax);
                }
            }
            _ => {
                spill_gpr_arg(asm, layout.slot_off[p.vreg as usize], &mut gpr_idx, &mut stack_arg_off);
            }
        }
    }
    // Now populate pinned GPRs for parameters cleanly from their stack slots!
    // F06: Reject SIMD types crossing scalar SysV ABI directly (params or return)!
    if matches!(f.ret_ty, MirType::Simd(_)) {
        return Err(format!("F06: SIMD return type {:?} cannot cross scalar SysV ABI directly", f.ret_ty));
    }
    for p in &f.params {
        if matches!(p.ty, MirType::Simd(_)) {
            return Err(format!("F06: SIMD parameter '{}' ({:?}) cannot cross scalar SysV ABI directly", p.name, p.ty));
        }
    }

    for p in &f.params {
        if let Some(preg) = layout.reg_map[p.vreg as usize] {
            asm.mov_load64(preg, Reg::Rbp, layout.slot_off[p.vreg as usize]);
        }
        if let Some(lv) = p.len_vreg {
            if let Some(lreg) = layout.reg_map[lv as usize] {
                asm.mov_load64(lreg, Reg::Rbp, layout.slot_off[lv as usize]);
            }
        }
    }

    // Note: `cmov_chains` and `skip_blocks` were pre-computed inside `FnLayout::compute` before linear scan!

    let bb_labels: Vec<usize> = (0..f.blocks.len()).map(|_| asm.new_label()).collect();
    let epilogue_lbl = asm.new_label();

    // Helper: thread through empty unconditional Goto trampolines (collapses nested if/else merge chains!)
    let thread_target = |mut t: BlockId| -> BlockId {
        for _ in 0..16 {
            if let Some(tb) = f.blocks.get(t as usize) {
                if tb.insts.is_empty() && !inv_by_preheader.contains_key(&t) && !inv_by_latch.contains_key(&t) {
                    if let MirTerm::Goto(next) = tb.term {
                        if next != t { t = next; continue; }
                    }
                }
            }
            break;
        }
        t
    };

    // Build compact hot-loop-first block emission order:
    //   - Skips unreachable/bypassed empty trampolines completely (zero dead `jmp` bytes in I-cache!)
    //   - Places `then_bb` immediately after `Branch` and defers `latch_bb` & `exit_bb` until after loop arms,
    //     eliminating redundant `jne else; jmp then` double-branch stalls on Zen 4 / Zen 2!
    let mut block_order: Vec<BlockId> = Vec::with_capacity(f.blocks.len());
    let mut visited: Vec<bool> = vec![false; f.blocks.len()];
    let mut deferred_latches: Vec<BlockId> = Vec::new();
    let mut deferred_exits: Vec<BlockId> = Vec::new();
    let mut is_deferred = vec![false; f.blocks.len()];
    for inv in inv_by_preheader.values() {
        if (inv.exit_bb as usize) < f.blocks.len() { is_deferred[inv.exit_bb as usize] = true; }
        if (inv._latch_bb as usize) < f.blocks.len() && inv._latch_bb != inv.body_bb {
            is_deferred[inv._latch_bb as usize] = true;
        }
    }
    let mut stack: Vec<BlockId> = vec![0];
    loop {
        let b = if let Some(x) = stack.pop() {
            x
        } else if let Some(la) = deferred_latches.pop() {
            if (la as usize) < f.blocks.len() { is_deferred[la as usize] = false; }
            la
        } else if let Some(ex) = deferred_exits.pop() {
            if (ex as usize) < f.blocks.len() { is_deferred[ex as usize] = false; }
            ex
        } else {
            break;
        };
        let bi = b as usize;
        if bi >= f.blocks.len() || visited[bi] || skip_blocks.contains(&b) { continue; }
        visited[bi] = true;
        block_order.push(b);
        if let Some(vinfo) = vec_loop_headers.get(&b) {
            skip_blocks.insert(vinfo.body_bb);
            stack.push(vinfo.exit_bb);
            continue;
        }
        if let Some(cinfo) = crc_loop_headers.get(&b) {
            skip_blocks.insert(cinfo.body_bb);
            stack.push(cinfo.exit_bb);
            continue;
        }
        if let Some(chain) = cmov_chains.get(&b) {
            let m = thread_target(chain.merge_bb);
            if !is_deferred[m as usize] { stack.push(m); } else { deferred_latches.push(m); }
            continue;
        }
        if let Some(inv) = inv_by_preheader.get(&b) {
            deferred_exits.push(inv.exit_bb);
            if inv._latch_bb != inv.body_bb { deferred_latches.push(inv._latch_bb); }
            stack.push(inv.body_bb);
            continue;
        }
        if let Some(inv) = inv_by_latch.get(&b) {
            deferred_exits.push(inv.exit_bb);
            continue;
        }
        match f.blocks[bi].term {
            MirTerm::Goto(t) => {
                let tt = thread_target(t);
                if (tt as usize) < f.blocks.len() && !is_deferred[tt as usize] { stack.push(tt); }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                let tb = thread_target(then_bb);
                let eb = thread_target(else_bb);
                // If `else_bb` is another `Branch` (`else if` chain) or the final fallthrough arm after a check,
                // keep the check chain contiguous so misses fall straight through without taken branches!
                let else_is_chain = (eb as usize) < f.blocks.len() && matches!(f.blocks[eb as usize].term, MirTerm::Branch { .. });
                if else_is_chain {
                    if (tb as usize) < f.blocks.len() && !is_deferred[tb as usize] { stack.push(tb); }
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                } else {
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                    if (tb as usize) < f.blocks.len() && !is_deferred[tb as usize] { stack.push(tb); }
                }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }
    }

    // Count exact scalar VReg uses so we can fuse non-CMOV trailing `Binary(t); Copy(x, t)` in-place!
    let mut vreg_uses_all = vec![0u32; f.vreg_types.len()];
    for b in &f.blocks {
        for inst in &b.insts {
            for_each_use(inst, |u| {
                if (u as usize) < vreg_uses_all.len() { vreg_uses_all[u as usize] += 1; }
            });
        }
        match b.term {
            MirTerm::Branch { cond, .. } if (cond as usize) < vreg_uses_all.len() => vreg_uses_all[cond as usize] += 1,
            MirTerm::Return(Some(r)) if (r as usize) < vreg_uses_all.len() => vreg_uses_all[r as usize] += 1,
            _ => {}
        }
    }

    for (ord_idx, &bid) in block_order.iter().enumerate() {
        let bi = bid as usize;
        let blk = &f.blocks[bi];
        let next_bid = block_order.get(ord_idx + 1).copied();
        if inv_by_preheader.values().any(|info| info.body_bb == bid) {
            asm.align16();
        }
        asm.bind_label(bb_labels[bi]);

        if let Some(vinfo) = vec_loop_headers.get(&bid) {
            emit_vectorized_f32_loop(asm, f, &layout, vinfo, cpu, &bb_labels)?;
            used_avx = true;
            vectorized_loops += 1;
            continue;
        }

        if let Some(cinfo) = crc_loop_headers.get(&bid) {
            emit_crc_fast_loop_wrapper(asm, &layout, cinfo, &bb_labels);
            continue;
        }

        // Check if this block ends with a fused pure total CMOV diamond chain!
        if let Some(chain) = cmov_chains.get(&bid) {
            for inst in &blk.insts[..chain.prefix_len] {
                lower_inst(asm, inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
            }
            emit_branchless_cmov_chain(asm, &layout, chain);
            let m = thread_target(chain.merge_bb);
            if next_bid != Some(m) {
                asm.jmp(bb_labels[m as usize]);
            }
            continue;
        }

        // Inverted bottom-tested loop preheader (63a Cycle 3 #4 & #5!)
        if let Some(inv) = inv_by_preheader.get(&bid) {
            for inst in &blk.insts {
                lower_inst(asm, inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
            }
            if let Some(consts) = hoisted_at_bb.get(&bid) {
                for &(r, val) in consts {
                    asm.mov_ri64(r, val);
                }
            }
            let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
            let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
            asm.cmp_rr(iv_r, end_r);
            asm.jcc(Cond::Ae, bb_labels[inv.exit_bb as usize]);
            if next_bid != Some(inv.body_bb) {
                asm.jmp(bb_labels[inv.body_bb as usize]);
            }
            continue;
        }

        // Inverted bottom-tested loop latch (`add iv, 1` + macro-fused `cmp iv, end; jb body` — 2 uops!)
        if let Some(inv) = inv_by_latch.get(&bid) {
            let lim = blk.insts.len().saturating_sub(inv.strip_tail_insts);
            for inst in &blk.insts[..lim] {
                lower_inst(asm, inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
            }
            if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                asm.add_ri32(iv_reg, 1);
                let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                asm.cmp_rr(iv_reg, end_r);
                asm.jcc(Cond::B, bb_labels[inv.body_bb as usize]);
            } else {
                let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                asm.add_ri32(iv_r, 1);
                layout.write_gpr(asm, inv.iv, iv_r);
                let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                asm.cmp_rr(iv_r, end_r);
                asm.jcc(Cond::B, bb_labels[inv.body_bb as usize]);
            }
            let ex = inv.exit_bb;
            if next_bid != Some(ex) {
                asm.jmp(bb_labels[ex as usize]);
            }
            continue;
        }

        // Check for fused Compare + Branch (`cmp lhs, rhs; jcc`)!
        let mut fused_branch_cmp = None;
        if let MirTerm::Branch { cond, then_bb, else_bb } = blk.term {
            if let Some(MirInst::Binary { dst, op, lhs, rhs, ty, .. }) = blk.insts.last() {
                if *dst == cond && ty.is_int() && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    fused_branch_cmp = Some((*op, *lhs, *rhs, *ty, thread_target(then_bb), thread_target(else_bb)));
                }
            }
        }

        let inst_limit = if fused_branch_cmp.is_some() { blk.insts.len() - 1 } else { blk.insts.len() };
        let mut ii = 0usize;
        while ii < inst_limit {
            // In-place `Binary(dst=t); Copy(dst=x, src=t)` peephole for non-CMOV blocks (e.g., `acc = acc +% v` -> `add r15, r10`!)
            if ii + 1 < inst_limit {
                if let (
                    MirInst::Binary { dst: t, op, lhs, rhs, ty, no_overflow_proven },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[ii], &blk.insts[ii + 1]) {
                    if *src == *t
                        && *t != *x
                        && *rhs != *x
                        && ty.is_int()
                        && vreg_uses_all[*t as usize] == 1
                        && matches!(f.vreg_types[*x as usize], MirType::Prim(_))
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::Binary {
                            dst: *x, op: *op, lhs: *lhs, rhs: *rhs, ty: *ty,
                            no_overflow_proven: *no_overflow_proven,
                        };
                        lower_inst(asm, &fused_inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
                        ii += 2;
                        continue;
                    }
                }
            }
            lower_inst(asm, &blk.insts[ii], f, module, &layout, fn_labels, cpu, &mut used_avx)?;
            ii += 1;
        }
        // Emit LICM constants hoisted into a non-inverted preheader
        if let Some(consts) = hoisted_at_bb.get(&bid) {
            for &(r, val) in consts {
                asm.mov_ri64(r, val);
            }
        }

        if let Some((op, lhs, rhs, ty, then_bb, else_bb)) = fused_branch_cmp {
            let lreg = layout.read_gpr(asm, lhs, Reg::Rax);
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            if let Some(imm) = layout.safe_imm32(rhs, ty) {
                asm.cmp_ri32_w(lreg, imm, w64);
            } else {
                let rreg = layout.read_gpr(asm, rhs, Reg::Rcx);
                // R3-5 (F24.a): Match exact operand width (32-bit vs 64-bit) on fused branch cmp!
                if w64 { asm.cmp_rr(lreg, rreg); } else { asm.cmp_rr32(lreg, rreg); }
            }
            let (cond, inv_cond) = match (op, ty.is_signed()) {
                (BinOp::Eq, _) => (Cond::E, Cond::Ne),
                (BinOp::Ne, _) => (Cond::Ne, Cond::E),
                (BinOp::Lt, true) => (Cond::L, Cond::Ge),
                (BinOp::Le, true) => (Cond::Le, Cond::G),
                (BinOp::Gt, true) => (Cond::G, Cond::Le),
                (BinOp::Ge, true) => (Cond::Ge, Cond::L),
                (BinOp::Lt, false) => (Cond::B, Cond::Ae),
                (BinOp::Le, false) => (Cond::Be, Cond::A),
                (BinOp::Gt, false) => (Cond::A, Cond::Be),
                (BinOp::Ge, false) => (Cond::Ae, Cond::B),
                _ => (Cond::E, Cond::Ne),
            };
            if next_bid == Some(else_bb) {
                asm.jcc(cond, bb_labels[then_bb as usize]);
            } else {
                asm.jcc(inv_cond, bb_labels[else_bb as usize]);
                if next_bid != Some(then_bb) {
                    asm.jmp(bb_labels[then_bb as usize]);
                }
            }
            continue;
        }

        match &blk.term {
            MirTerm::Goto(target) => {
                let t = thread_target(*target);
                // Tail-duplicate a pure empty inverted loop latch (`add iv, 1; cmp iv, end; jb body`) to save 1 taken branch/iter!
                let can_inline_latch = inv_by_latch.get(&t).map(|inv| {
                    f.blocks[t as usize].insts.len() == inv.strip_tail_insts
                }).unwrap_or(false);
                if can_inline_latch {
                    let inv = &inv_by_latch[&t];
                    if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                        asm.add_ri32(iv_reg, 1);
                        let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                        asm.cmp_rr(iv_reg, end_r);
                        asm.jcc(Cond::B, bb_labels[inv.body_bb as usize]);
                    } else {
                        let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                        asm.add_ri32(iv_r, 1);
                        layout.write_gpr(asm, inv.iv, iv_r);
                        let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                        asm.cmp_rr(iv_r, end_r);
                        asm.jcc(Cond::B, bb_labels[inv.body_bb as usize]);
                    }
                    if next_bid != Some(inv.exit_bb) {
                        asm.jmp(bb_labels[inv.exit_bb as usize]);
                    }
                } else if next_bid != Some(t) {
                    asm.jmp(bb_labels[t as usize]);
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                if f.vreg_types[*cond as usize] != MirType::Prim(PrimType::Bool) {
                    return Err(format!("F03: Branch condition v{} must be Bool, got {:?}", cond, f.vreg_types[*cond as usize]));
                }
                let creg = layout.read_gpr(asm, *cond, Reg::Rax);
                let tb = thread_target(*then_bb);
                let eb = thread_target(*else_bb);
                asm.test_rr(creg, creg);
                if next_bid == Some(eb) {
                    asm.jcc(Cond::Ne, bb_labels[tb as usize]);
                } else {
                    asm.jcc(Cond::E, bb_labels[eb as usize]);
                    if next_bid != Some(tb) {
                        asm.jmp(bb_labels[tb as usize]);
                    }
                }
            }
            MirTerm::Return(val) => {
                if let Some(rv) = val {
                    match &f.ret_ty {
                        MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*rv as usize]);
                            asm.movq_x_r(0, Reg::Rax);
                        }
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                            if let Some(&loff) = layout.len_slot.get(rv) {
                                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                            }
                        }
                        _ => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                        }
                    }
                }
                asm.jmp(epilogue_lbl);
            }
            MirTerm::Trap(_) => asm.ud2(),
        }
    }

    asm.bind_label(epilogue_lbl);
    if used_avx { asm.vzeroupper(); }
    asm.mov_load64(Reg::Rbx, Reg::Rbp, -8);
    asm.mov_load64(Reg::R12, Reg::Rbp, -16);
    asm.mov_load64(Reg::R13, Reg::Rbp, -24);
    asm.mov_load64(Reg::R14, Reg::Rbp, -32);
    asm.mov_load64(Reg::R15, Reg::Rbp, -40);
    asm.mov_rr(Reg::Rsp, Reg::Rbp);
    asm.pop(Reg::Rbp);
    asm.ret();

    Ok((used_avx, vectorized_loops))
}

fn load_base_ptr(asm: &mut X86Asm, layout: &FnLayout, base: VReg, col: Option<u32>, scratch: Reg) -> Reg {
    if col.is_none() {
        return layout.read_gpr(asm, base, scratch);
    }
    let ptr_arr = layout.read_gpr(asm, base, scratch);
    asm.mov_load64(scratch, ptr_arr, (col.unwrap() as i32) * 8);
    scratch
}

fn simd_use_zmm(cpu: CpuTarget, st: SimdType, op_name: &str) -> Result<bool, String> {
    match (cpu, st.total_bytes()) {
        (CpuTarget::Avx512, 64) => Ok(true),
        (CpuTarget::Avx512 | CpuTarget::Avx2, 32) => Ok(false),
        (CpuTarget::Scalar, _) => Err(format!("F17: {} unsupported on Scalar target", op_name)),
        (_, b) => Err(format!("F16: {} width {}B unsupported on {:?}", op_name, b, cpu)),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_inst(
    asm: &mut X86Asm,
    inst: &MirInst,
    f: &MirFn,
    module: &MirModule,
    layout: &FnLayout,
    fn_labels: &HashMap<String, usize>,
    cpu: CpuTarget,
    used_avx: &mut bool,
) -> Result<(), String> {
    match inst {
        MirInst::ConstInt { dst, val, .. } => {
            if layout.hoisted_consts[*dst as usize] {
                return Ok(()); // LICM-hoisted once in unique loop preheader (63a #4!)
            }
            if layout.const_imm[*dst as usize].is_some() && layout.reg_map[*dst as usize].is_none() {
                return Ok(()); // Materialized inline at use sites!
            }
            if let Some(dreg) = layout.reg_map[*dst as usize] {
                asm.mov_ri64(dreg, *val);
            } else {
                asm.mov_ri64(Reg::Rax, *val);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::ConstFloat { dst, bits, .. } => {
            asm.mov_ri64(Reg::Rax, *bits);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::ConstBool { dst, val } => {
            if let Some(dreg) = layout.reg_map[*dst as usize] {
                asm.mov_ri64(dreg, *val as u64);
            } else {
                asm.mov_ri64(Reg::Rax, *val as u64);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::Copy { dst, src, ty } => {
            match ty {
                MirType::Simd(st) => {
                    let use_zmm = simd_use_zmm(cpu, *st, "Simd Copy")?;
                    *used_avx = true;
                    if use_zmm {
                        asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                        asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
                    } else {
                        asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                        asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
                    }
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                    if let (Some(&sl), Some(&dl)) = (layout.len_slot.get(src), layout.len_slot.get(dst)) {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, sl);
                        asm.mov_store64(Reg::Rbp, dl, Reg::Rax);
                    }
                }
                _ => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                }
            }
        }
        MirInst::Unary { dst, op, src, ty } => {
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            asm.mov_rr(Reg::Rax, s);
            match (op, ty) {
                (UnaryOp::Neg, PrimType::F32) => { asm.mov_ri64(Reg::Rcx, 0x8000_0000); asm.xor_rr(Reg::Rax, Reg::Rcx); }
                (UnaryOp::Neg, PrimType::F64) => { asm.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000); asm.xor_rr(Reg::Rax, Reg::Rcx); }
                (UnaryOp::Neg, _) => {
                    asm.neg_r(Reg::Rax, !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8));
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                }
                (UnaryOp::BitNot, _) => {
                    asm.not_r(Reg::Rax, !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8));
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                }
                (UnaryOp::Not, _) => { asm.cmp_ri32(Reg::Rax, 0); asm.setcc(Cond::E, Reg::Rax); }
            }
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            if *ty == PrimType::F32 || *ty == PrimType::F64 {
                let is_f64 = *ty == PrimType::F64;
                asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*lhs as usize]);
                asm.mov_load64(Reg::Rcx, Reg::Rbp, layout.slot_off[*rhs as usize]);
                asm.movq_x_r(0, Reg::Rax);
                asm.movq_x_r(1, Reg::Rcx);
                match op {
                    BinOp::Add | BinOp::AddWrap => if is_f64 { asm.addsd(0, 1); } else { asm.addss(0, 1); },
                    BinOp::Sub | BinOp::SubWrap => if is_f64 { asm.subsd(0, 1); } else { asm.subss(0, 1); },
                    BinOp::Mul | BinOp::MulWrap => if is_f64 { asm.mulsd(0, 1); } else { asm.mulss(0, 1); },
                    BinOp::Div => if is_f64 { asm.divsd(0, 1); } else { asm.divss(0, 1); },
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        // F24: Use ucomisd for F64 and ucomiss for F32, handling IEEE-754 unordered NaN (PF=1)!
                        if is_f64 { asm.ucomisd(0, 1); } else { asm.ucomiss(0, 1); }
                        match op {
                            BinOp::Eq => {
                                // Eq = ZF && !PF
                                asm.setcc(Cond::E, Reg::Rax);
                                asm.setcc(Cond::Np, Reg::Rcx);
                                asm.and_rr(Reg::Rax, Reg::Rcx);
                            }
                            BinOp::Ne => {
                                // Ne = !ZF || PF
                                asm.setcc(Cond::Ne, Reg::Rax);
                                asm.setcc(Cond::P, Reg::Rcx);
                                asm.or_rr(Reg::Rax, Reg::Rcx);
                            }
                            BinOp::Lt => {
                                // Lt = CF && !PF
                                asm.setcc(Cond::B, Reg::Rax);
                                asm.setcc(Cond::Np, Reg::Rcx);
                                asm.and_rr(Reg::Rax, Reg::Rcx);
                            }
                            BinOp::Le => {
                                // Le = (CF || ZF) && !PF
                                asm.setcc(Cond::Be, Reg::Rax);
                                asm.setcc(Cond::Np, Reg::Rcx);
                                asm.and_rr(Reg::Rax, Reg::Rcx);
                            }
                            BinOp::Gt => {
                                // Gt = !CF && !ZF (A implies !PF since NaN sets ZF=PF=CF=1!)
                                asm.setcc(Cond::A, Reg::Rax);
                            }
                            _ => {
                                // Ge = !CF && !PF
                                asm.setcc(Cond::Ae, Reg::Rax);
                                asm.setcc(Cond::Np, Reg::Rcx);
                                asm.and_rr(Reg::Rax, Reg::Rcx);
                            }
                        }
                        layout.write_gpr(asm, *dst, Reg::Rax);
                        return Ok(());
                    }
                    _ => return Err(format!("F24: unsupported FP binary op {:?}", op)),
                }
                asm.movq_r_x(Reg::Rax, 0);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                return Ok(());
            }

            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            // Fast register-to-register + immediate ALU path (H2.1)!
            let dreg_opt = layout.reg_map[*dst as usize];
            let lreg = layout.read_gpr(asm, *lhs, Reg::Rax);
            let rimm = layout.safe_imm32(*rhs, *ty);

            // Direct 3-operand immediate multiply: `imul dst, lhs, imm32`!
            if matches!(op, BinOp::Mul | BinOp::MulWrap) {
                if let Some(imm) = rimm {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.imul_rri32(target, lreg, imm, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }
            // Direct immediate shift: `shl/shr dst, imm8`! (R3-5: U8 masked to 7!)
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                if let Some(rv) = layout.const_imm[*rhs as usize] {
                    let sh_mask = if *ty == PrimType::U8 { 7 } else if w64 { 63 } else { 31 };
                    let sh = (rv & sh_mask) as u8;
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    let ext = if *op == BinOp::Shl { 4 } else if ty.is_signed() { 7 } else { 5 };
                    asm.shift_imm(ext, target, sh, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }
            // Direct immediate add/sub when `dst == lhs` or into target reg!
            if matches!(op, BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap) {
                if let Some(imm) = rimm {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    if matches!(op, BinOp::Add | BinOp::AddWrap) {
                        if w64 { asm.add_ri32(target, imm); } else { asm.add_ri32_32(target, imm); }
                    } else if w64 {
                        asm.sub_ri32(target, imm);
                    } else {
                        asm.add_ri32_32(target, imm.wrapping_neg());
                    }
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }

            // General GPR-to-GPR path: put lhs in `target` (safe if target != rreg), rhs in `rreg`
            let rreg = layout.read_gpr(asm, *rhs, Reg::Rcx);
            let target = match dreg_opt {
                Some(d) if d != rreg && !matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr) => d,
                _ => Reg::Rax,
            };
            if target != lreg { asm.mov_rr(target, lreg); }
            match op {
                BinOp::Add | BinOp::AddWrap => if w64 { asm.add_rr(target, rreg); } else { asm.add_rr32(target, rreg); },
                BinOp::Sub | BinOp::SubWrap => if w64 { asm.sub_rr(target, rreg); } else { asm.sub_rr32(target, rreg); },
                BinOp::Mul | BinOp::MulWrap => asm.imul_rr(target, rreg, w64),
                BinOp::Div => asm.div_r(rreg, ty.is_signed(), w64),
                BinOp::Rem => { asm.div_r(rreg, ty.is_signed(), w64); asm.mov_rr(Reg::Rax, Reg::Rdx); }
                BinOp::BitAnd | BinOp::And => asm.and_rr(target, rreg),
                BinOp::BitOr | BinOp::Or => asm.or_rr(target, rreg),
                BinOp::BitXor => asm.xor_rr(target, rreg),
                BinOp::Shl => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(4, target, w64);
                }
                BinOp::Shr => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(if ty.is_signed() { 7 } else { 5 }, target, w64);
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    // F24.a: Use width-exact 32-bit vs 64-bit CMP!
                    if w64 { asm.cmp_rr(target, rreg); } else { asm.cmp_rr32(target, rreg); }
                    let cond = match (op, ty.is_signed()) {
                        (BinOp::Eq, _) => Cond::E, (BinOp::Ne, _) => Cond::Ne,
                        (BinOp::Lt, true) => Cond::L, (BinOp::Le, true) => Cond::Le,
                        (BinOp::Gt, true) => Cond::G, (BinOp::Ge, true) => Cond::Ge,
                        (BinOp::Lt, false) => Cond::B, (BinOp::Le, false) => Cond::Be,
                        (BinOp::Gt, false) => Cond::A, (BinOp::Ge, false) => Cond::Ae,
                        _ => unreachable!(),
                    };
                    asm.setcc(cond, target);
                }
            }
            if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
            layout.write_gpr(asm, *dst, target);
        }
        MirInst::Cast { dst, src, from, to } => {
            // R3-5 + P0-4/F03: Validate primitive endpoints AND exact scalar conversion lowering!
            if *from == PrimType::Void || *to == PrimType::Void
                || f.vreg_types[*src as usize] != MirType::Prim(*from)
                || f.vreg_types[*dst as usize] != MirType::Prim(*to)
            {
                return Err(format!("F03: invalid Cast {:?} -> {:?} (src={:?}, dst={:?})", from, to, f.vreg_types[*src as usize], f.vreg_types[*dst as usize]));
            }
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            asm.mov_rr(Reg::Rax, s);
            match (from, to) {
                (f_ty, t_ty) if f_ty == t_ty && *f_ty != PrimType::Void => {
                    if *t_ty == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t_ty, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (PrimType::F32, PrimType::F64) => {
                    asm.movd_x_r(0, Reg::Rax);
                    asm.cvtss2sd(0, 0);
                    asm.movq_r_x(Reg::Rax, 0);
                }
                (PrimType::F64, PrimType::F32) => {
                    asm.movq_x_r(0, Reg::Rax);
                    asm.cvtsd2ss(0, 0);
                    asm.movd_r_x(Reg::Rax, 0);
                }
                (PrimType::F32, t) if t.is_int() => {
                    asm.movd_x_r(0, Reg::Rax);
                    asm.cvttss2si64(Reg::Rax, 0);
                    if *t == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (PrimType::F64, t) if t.is_int() => {
                    asm.movq_x_r(0, Reg::Rax);
                    asm.cvttsd2si64(Reg::Rax, 0);
                    if *t == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (f_ty, PrimType::F32) if f_ty.is_int() => {
                    match f_ty {
                        PrimType::I32 => asm.movsxd(Reg::Rax, Reg::Rax),
                        PrimType::U32 => asm.mov_rr32(Reg::Rax, Reg::Rax),
                        PrimType::U8 => asm.and_ri32(Reg::Rax, 0xFF),
                        _ => {}
                    }
                    if *f_ty == PrimType::U64 {
                        let big = asm.new_label();
                        let done = asm.new_label();
                        asm.test_rr(Reg::Rax, Reg::Rax);
                        asm.jcc(Cond::L, big);
                        asm.cvtsi2ss64(0, Reg::Rax);
                        asm.jmp(done);
                        asm.bind_label(big);
                        asm.mov_rr(Reg::Rcx, Reg::Rax);
                        asm.shift_imm(5, Reg::Rax, 1, true);
                        asm.and_ri32(Reg::Rcx, 1);
                        asm.or_rr(Reg::Rax, Reg::Rcx);
                        asm.cvtsi2ss64(0, Reg::Rax);
                        asm.addss(0, 0);
                        asm.bind_label(done);
                    } else {
                        asm.cvtsi2ss64(0, Reg::Rax);
                    }
                    asm.movd_r_x(Reg::Rax, 0);
                }
                (f_ty, PrimType::F64) if f_ty.is_int() => {
                    match f_ty {
                        PrimType::I32 => asm.movsxd(Reg::Rax, Reg::Rax),
                        PrimType::U32 => asm.mov_rr32(Reg::Rax, Reg::Rax),
                        PrimType::U8 => asm.and_ri32(Reg::Rax, 0xFF),
                        _ => {}
                    }
                    if *f_ty == PrimType::U64 {
                        let big = asm.new_label();
                        let done = asm.new_label();
                        asm.test_rr(Reg::Rax, Reg::Rax);
                        asm.jcc(Cond::L, big);
                        asm.cvtsi2sd64(0, Reg::Rax);
                        asm.jmp(done);
                        asm.bind_label(big);
                        asm.mov_rr(Reg::Rcx, Reg::Rax);
                        asm.shift_imm(5, Reg::Rax, 1, true);
                        asm.and_ri32(Reg::Rcx, 1);
                        asm.or_rr(Reg::Rax, Reg::Rcx);
                        asm.cvtsi2sd64(0, Reg::Rax);
                        asm.addsd(0, 0);
                        asm.bind_label(done);
                    } else {
                        asm.cvtsi2sd64(0, Reg::Rax);
                    }
                    asm.movq_r_x(Reg::Rax, 0);
                }
                (PrimType::I32, PrimType::I64 | PrimType::U64) => asm.movsxd(Reg::Rax, Reg::Rax),
                (PrimType::U32, PrimType::I64 | PrimType::U64) => asm.mov_rr32(Reg::Rax, Reg::Rax),
                (PrimType::U8, PrimType::I64 | PrimType::U64 | PrimType::I32 | PrimType::U32) => asm.and_ri32(Reg::Rax, 0xFF),
                (PrimType::Bool, t) if t.is_int() => asm.and_ri32(Reg::Rax, 1),
                (f_ty, PrimType::U8) if f_ty.is_int() => asm.and_ri32(Reg::Rax, 0xFF),
                (f_ty, PrimType::U32 | PrimType::I32) if f_ty.is_int() => asm.mov_rr32(Reg::Rax, Reg::Rax),
                (PrimType::I64, PrimType::U64) | (PrimType::U64, PrimType::I64) => {}
                (f_ty, PrimType::Bool) if f_ty.is_int() => {
                    asm.cmp_ri32(Reg::Rax, 0);
                    asm.setcc(Cond::Ne, Reg::Rax);
                }
                _ => return Err(format!("F24: unsupported Cast {:?} -> {:?}", from, to)),
            }
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::SliceLen { dst, slice } => {
            let &loff = layout.len_slot.get(slice)
                .ok_or_else(|| format!("F03: SliceLen missing len_slot for vreg {}", slice))?;
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_load64(target, Reg::Rbp, loff);
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Load { dst, base, index, elem, col, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven scalar Load".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: scalar Load index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked scalar Load".to_string())?;
                let ok = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            let eb = elem.byte_size();
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
            asm.mov_load_sib(target, breg, ireg, eb as u8, eb);
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Store { base, index, val, elem, col, bounds, .. } => {
            // R3-4 (F15) & Turn-4 F03/F06: Reject Unproven scalar Store, missing len_slot, or operand type mismatch!
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven scalar Store".into());
            }
            if f.vreg_types[*val as usize] != MirType::Prim(*elem) {
                return Err(format!("F03/F06: Store value type mismatch (expected {:?}, got {:?})", MirType::Prim(*elem), f.vreg_types[*val as usize]));
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: scalar Store index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked scalar Store".to_string())?;
                let ok = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
            let eb = elem.byte_size();
            asm.mov_store_sib(breg, ireg, eb as u8, vreg, eb);
        }
        MirInst::SimdBroadcast { dst, scalar, ty } => {
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdBroadcast")?;
            if ty.elem != PrimType::F32 {
                return Err(format!("F17: unsupported SimdBroadcast ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*scalar as usize] != MirType::Prim(ty.elem) || f.vreg_types[*dst as usize] != MirType::Simd(*ty) {
                return Err(format!("P0-3/F06: SimdBroadcast type mismatch (scalar={:?}, dst={:?}, expected {:?})", f.vreg_types[*scalar as usize], f.vreg_types[*dst as usize], ty));
            }
            if layout.const_imm[*scalar as usize].is_some() {
                return Err(format!("P0-3/F06: SimdBroadcast scalar v{} was elided as integer const_imm", scalar));
            }
            *used_avx = true;
            asm.movss_load(0, Reg::Rbp, layout.slot_off[*scalar as usize]);
            if use_zmm {
                asm.vbroadcastss_zmm(0, 0);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vbroadcastss_ymm(0, 0);
                asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdLoad { dst, base, index, col, ty, bounds, align, .. } => {
            *used_avx = true;
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SimdLoad".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("P0-3/F06: SimdLoad index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let scale = ty.elem.byte_size() as u8;
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdLoad")?;
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked SimdLoad".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::A, trap); // idx > len => trap
                asm.sub_rr(Reg::Rdx, ireg); // rdx = len - idx >= 0
                asm.cmp_ri32(Reg::Rdx, ty.lanes as i32);
                asm.jcc(Cond::Ae, ok); // len - idx >= lanes => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            if use_zmm {
                asm.vmov_load_sib_scale_zmm(0, breg, ireg, scale, 0, *align == AlignProof::Aligned64, 0, false)?;
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vmov_load_sib_scale_ymm(0, breg, ireg, scale, 0)?;
                asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdStore { base, index, val, col, ty, bounds, align, .. } => {
            *used_avx = true;
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SimdStore".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("P0-3/F06: SimdStore index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let scale = ty.elem.byte_size() as u8;
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdStore")?;
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked SimdStore".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::A, trap);
                asm.sub_rr(Reg::Rdx, ireg);
                asm.cmp_ri32(Reg::Rdx, ty.lanes as i32);
                asm.jcc(Cond::Ae, ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            if use_zmm {
                asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*val as usize]);
                asm.vmov_store_sib_scale_zmm(breg, ireg, scale, 0, 0, *align == AlignProof::Aligned64, 0)?;
            } else {
                asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*val as usize]);
                asm.vmov_store_sib_scale_ymm(breg, ireg, scale, 0, 0)?;
            }
        }
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => {
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdBin")?;
            if f.vreg_types[*lhs as usize] != MirType::Simd(*ty) || f.vreg_types[*rhs as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdBin operand types must match {:?}, got {:?} and {:?}", ty, f.vreg_types[*lhs as usize], f.vreg_types[*rhs as usize]));
            }
            *used_avx = true;
            if use_zmm {
                asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*lhs as usize]);
                asm.vmovups_load_disp_zmm(1, Reg::Rbp, layout.slot_off[*rhs as usize]);
                match (ty.elem, op) {
                    (PrimType::F32, SimdOp::Add) => asm.vps_bin_zmm(0x58, 0, 0, 1),
                    (PrimType::F32, SimdOp::Sub) => asm.vps_bin_zmm(0x5C, 0, 0, 1),
                    (PrimType::F32, SimdOp::Mul) => asm.vps_bin_zmm(0x59, 0, 0, 1),
                    (PrimType::F32, SimdOp::Div) => asm.vps_bin_zmm(0x5E, 0, 0, 1),
                    (PrimType::F32, SimdOp::FastMin) => asm.vps_bin_zmm(0x5D, 0, 0, 1),
                    (PrimType::F32, SimdOp::FastMax) => asm.vps_bin_zmm(0x5F, 0, 0, 1),
                    (PrimType::F32, SimdOp::CmpLt) | (PrimType::F32, SimdOp::CmpLe) | (PrimType::F32, SimdOp::CmpEq) => {
                        let imm = match op { SimdOp::CmpLt => 1, SimdOp::CmpLe => 2, _ => 0 };
                        asm.vcmpps_k_zmm(1, 0, 1, imm);
                        asm.kmovw_rk(Reg::Rax, 1);
                        layout.write_gpr(asm, *dst, Reg::Rax);
                        return Ok(());
                    }
                    (PrimType::I32 | PrimType::U32, SimdOp::Add) => asm.vpi32_bin_zmm(0xFE, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::Sub) => asm.vpi32_bin_zmm(0xFA, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::Mul) => asm.vpmulld_zmm(0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitAnd) => asm.vpi32_bin_zmm(0xDB, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitOr) => asm.vpi32_bin_zmm(0xEB, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitXor) => asm.vpi32_bin_zmm(0xEF, 0, 0, 1),
                    (elem, bad_op) => return Err(format!("F17: unsupported AVX-512 SimdBin ({:?}, {:?})", elem, bad_op)),
                }
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*lhs as usize]);
                asm.vmovups_load_disp_ymm(1, Reg::Rbp, layout.slot_off[*rhs as usize]);
                match (ty.elem, op) {
                    (PrimType::F32, SimdOp::Add) => asm.vps_bin_ymm(0x58, 0, 0, 1),
                    (PrimType::F32, SimdOp::Sub) => asm.vps_bin_ymm(0x5C, 0, 0, 1),
                    (PrimType::F32, SimdOp::Mul) => asm.vps_bin_ymm(0x59, 0, 0, 1),
                    (PrimType::F32, SimdOp::Div) => asm.vps_bin_ymm(0x5E, 0, 0, 1),
                    (PrimType::F32, SimdOp::FastMin) => asm.vps_bin_ymm(0x5D, 0, 0, 1),
                    (PrimType::F32, SimdOp::FastMax) => asm.vps_bin_ymm(0x5F, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::Add) => asm.vpi32_bin_ymm(0xFE, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::Sub) => asm.vpi32_bin_ymm(0xFA, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::Mul) => asm.vpmulld_ymm(0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitAnd) => asm.vpi32_bin_ymm(0xDB, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitOr) => asm.vpi32_bin_ymm(0xEB, 0, 0, 1),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitXor) => asm.vpi32_bin_ymm(0xEF, 0, 0, 1),
                    (elem, bad_op) => return Err(format!("F17: unsupported AVX2 SimdBin ({:?}, {:?})", elem, bad_op)),
                }
                asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdFma { dst, a, b, c, ty } => {
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdFma")?;
            if ty.elem != PrimType::F32 {
                return Err(format!("F17: unsupported SimdFma ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*a as usize] != MirType::Simd(*ty)
                || f.vreg_types[*b as usize] != MirType::Simd(*ty)
                || f.vreg_types[*c as usize] != MirType::Simd(*ty)
            {
                return Err(format!("F06: SimdFma operand types must match {:?}", ty));
            }
            *used_avx = true;
            if use_zmm {
                asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*c as usize]);
                asm.vmovups_load_disp_zmm(1, Reg::Rbp, layout.slot_off[*a as usize]);
                asm.vmovups_load_disp_zmm(2, Reg::Rbp, layout.slot_off[*b as usize]);
                asm.vfmadd231ps_zmm(0, 1, 2);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*c as usize]);
                asm.vmovups_load_disp_ymm(1, Reg::Rbp, layout.slot_off[*a as usize]);
                asm.vmovups_load_disp_ymm(2, Reg::Rbp, layout.slot_off[*b as usize]);
                asm.vfmadd231ps_ymm(0, 1, 2);
                asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdUnary { dst, op: SimdOp::Sqrt, src, ty } => {
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdUnary")?;
            if ty.elem != PrimType::F32 {
                return Err(format!("F17: unsupported SimdUnary ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*src as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdUnary operand type mismatch: expected {:?}, got {:?}", ty, f.vreg_types[*src as usize]));
            }
            *used_avx = true;
            if use_zmm {
                asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                asm.vsqrtps_zmm(0, 0);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                asm.vsqrtps_ymm(0, 0);
                asm.vmovups_store_disp_ymm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdReduce { dst, op, src, ty } => {
            let use_zmm = simd_use_zmm(cpu, *ty, "SimdReduce")?;
            if f.vreg_types[*src as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdReduce operand type mismatch: expected {:?}, got {:?}", ty, f.vreg_types[*src as usize]));
            }
            *used_avx = true;
            match (use_zmm, ty.elem, op) {
                (true, PrimType::F32, SimdOp::HSum) => {
                    asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.hsum_f32_zmm(1, 0, 2);
                }
                (true, PrimType::F32, SimdOp::HMax) => {
                    asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.hmax_f32_zmm(1, 0, 2);
                }
                (false, PrimType::F32, SimdOp::HSum) => {
                    asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.hsum_f32_ymm(1, 0, 2);
                }
                (false, PrimType::F32, SimdOp::HMax) => {
                    asm.vmovups_load_disp_ymm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.hmax_f32_ymm(1, 0, 2);
                }
                _ => return Err(format!("F18: unsupported SimdReduce ({:?}, {:?}, {:?})", cpu, ty.elem, op)),
            }
            asm.movd_r_x(Reg::Rax, 1);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::SimdSelect { dst, mask, a, b, ty } => {
            if cpu != CpuTarget::Avx512 {
                return Err(format!("F18: SimdSelect requires AVX-512 opmasks (unsupported on {:?})", cpu));
            }
            if ty.total_bytes() != 64 || !matches!(ty.elem, PrimType::F32 | PrimType::I32 | PrimType::U32) || ty.lanes != 16 {
                return Err(format!("F06: SimdSelect requires 16x32b AVX-512 shape (64B), got {:?}", ty));
            }
            if f.vreg_types[*a as usize] != MirType::Simd(*ty) || f.vreg_types[*b as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdSelect operand types must match {:?}", ty));
            }
            *used_avx = true;
            let m = layout.read_gpr(asm, *mask, Reg::Rax);
            asm.kmovw_kr(1, m);
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*b as usize]);
            asm.vmovups_load_disp_zmm(1, Reg::Rbp, layout.slot_off[*a as usize]);
            asm.vmovaps_masked_zmm(0, 1, 1);
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::Crc32c { dst, acc, val, is_u64 } => {
            let areg = layout.read_gpr(asm, *acc, Reg::Rax);
            let vreg = layout.read_gpr(asm, *val, Reg::Rcx);
            let target = match layout.reg_map[*dst as usize] {
                Some(d) if d != vreg => d,
                _ => Reg::Rax,
            };
            asm.mov_rr(target, areg);
            if *is_u64 { asm.crc32c_u64(target, vreg); } else { asm.crc32c_u8(target, vreg); }
            layout.write_gpr(asm, *dst, target);
        }
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
            let areg = layout.read_gpr(asm, *arena, Reg::Rax);
            let lreg = layout.read_gpr(asm, *len, Reg::Rdx);
            let trap = asm.new_label();
            let ok = asm.new_label();
            // F07 + F20: Align PHYSICAL pointer `raw = base + cursor` to 64B (`aligned = (raw+63)&!63`),
            // derive `new_cursor = (aligned - base) + bytes`, checking EVERY overflow & cap before commit!
            let eb = elem.byte_size() as u64;
            if !matches!(eb, 1 | 4 | 8) {
                return Err(format!("F20: invalid ArenaAllocSlice elem size {}", eb));
            }
            asm.mov_load64(Reg::R8, areg, 0);  // R8 = arena.base
            asm.mov_load64(Reg::Rcx, areg, 8); // RCX = old cursor
            asm.add_rr(Reg::Rcx, Reg::R8);     // RCX = raw_ptr = base + cursor
            asm.jcc(Cond::B, trap);            // CF=1 on base+cursor wrap!
            asm.add_ri32(Reg::Rcx, 63);        // RCX = raw_ptr + 63
            asm.jcc(Cond::B, trap);            // CF=1 on +63 wrap!
            asm.and_ri32(Reg::Rcx, -64);       // RCX = aligned_ptr (physically 64-byte aligned!)
            asm.mov_rr(Reg::R9, Reg::Rcx);     // R9 = aligned_ptr
            asm.sub_rr(Reg::R9, Reg::R8);      // R9 = aligned_offset = aligned_ptr - base (>= cursor)
            asm.mov_rr(Reg::Rdx, lreg);        // RDX = len
            if eb > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / eb);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);        // len > u64::MAX / elem_bytes => trap!
            }
            if eb == 4 { asm.shift_imm(4, Reg::Rdx, 2, true); }
            else if eb == 8 { asm.shift_imm(4, Reg::Rdx, 3, true); }
            asm.add_rr(Reg::Rdx, Reg::R9);     // RDX = new_cursor = aligned_offset + bytes
            asm.jcc(Cond::B, trap);            // CF=1 on new_cursor wrap!
            asm.mov_load64(Reg::R11, areg, 16); // arena.cap
            asm.cmp_rr(Reg::Rdx, Reg::R11);
            asm.jcc(Cond::A, trap);            // new_cursor > cap => trap!
            // Verify physical end pointer `base + new_cursor` does not wrap 64-bit address space
            asm.add_rr(Reg::R8, Reg::Rdx);     // R8 = base + new_cursor
            asm.jcc(Cond::B, trap);
            asm.jmp(ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
            // Commit cursor & slice metadata ONLY after ALL physical alignment, overflow & cap checks succeeded!
            asm.mov_store64(areg, 8, Reg::Rdx);
            if let Some(&loff) = layout.len_slot.get(dst) {
                let l_save = layout.read_gpr(asm, *len, Reg::R9);
                asm.mov_store64(Reg::Rbp, loff, l_save);
            }
            layout.write_gpr(asm, *dst, Reg::Rcx); // RCX = physically 64-byte-aligned pointer!
        }
        MirInst::ArenaReset { arena, .. } => {
            let areg = layout.read_gpr(asm, *arena, Reg::Rax);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64(areg, 8, Reg::Rcx);
        }
        MirInst::DisjointCheck { a, b, .. } => {
            // R3-4 (F25): Full checked half-open byte-interval disjointness `[base_a, end_a) ∩ [base_b, end_b) = ∅`!
            // Reject missing length metadata or unlowered Table disjoint checks (ZERO pointer-only fallback!).
            if matches!(f.vreg_types[*a as usize], MirType::Table { .. })
                || matches!(f.vreg_types[*b as usize], MirType::Table { .. })
            {
                return Err("F25: Table DisjointCheck requires column-wise native disjointness (not yet lowered)".into());
            }
            let &la = layout.len_slot.get(a)
                .ok_or_else(|| "F25: missing len_slot for DisjointCheck lhs".to_string())?;
            let &lb = layout.len_slot.get(b)
                .ok_or_else(|| "F25: missing len_slot for DisjointCheck rhs".to_string())?;
            let ok = asm.new_label();
            let trap = asm.new_label();
            let ra = layout.read_gpr(asm, *a, Reg::R8);
            if ra != Reg::R8 { asm.mov_rr(Reg::R8, ra); }
            let rb = layout.read_gpr(asm, *b, Reg::R9);
            if rb != Reg::R9 { asm.mov_rr(Reg::R9, rb); }
            let elem_a = f.vreg_types[*a as usize].elem_prim().map(|p| p.byte_size() as u64).unwrap_or(1);
            let elem_b = f.vreg_types[*b as usize].elem_prim().map(|p| p.byte_size() as u64).unwrap_or(1);
            asm.mov_load64(Reg::Rax, Reg::Rbp, la);
            asm.cmp_ri32(Reg::Rax, 0);
            asm.jcc(Cond::E, ok); // empty slice a is always disjoint
            asm.mov_load64(Reg::Rcx, Reg::Rbp, lb);
            asm.cmp_ri32(Reg::Rcx, 0);
            asm.jcc(Cond::E, ok); // empty slice b is always disjoint
            if elem_a > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / elem_a);
                asm.cmp_rr(Reg::Rax, Reg::R11);
                asm.jcc(Cond::A, trap);
            }
            if elem_b > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / elem_b);
                asm.cmp_rr(Reg::Rcx, Reg::R11);
                asm.jcc(Cond::A, trap);
            }
            if elem_a == 4 { asm.shift_imm(4, Reg::Rax, 2, true); } else if elem_a == 8 { asm.shift_imm(4, Reg::Rax, 3, true); }
            if elem_b == 4 { asm.shift_imm(4, Reg::Rcx, 2, true); } else if elem_b == 8 { asm.shift_imm(4, Reg::Rcx, 3, true); }
            asm.add_rr(Reg::Rax, Reg::R8); // rax = end_a
            asm.jcc(Cond::B, trap);
            asm.add_rr(Reg::Rcx, Reg::R9); // rcx = end_b
            asm.jcc(Cond::B, trap);
            // Disjoint iff end_a <= base_b || end_b <= base_a
            asm.cmp_rr(Reg::Rax, Reg::R9);
            asm.jcc(Cond::Be, ok);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::Be, ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
        }
        MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } => {
            // Turn-4 F06: Reject SIMD arguments & SIMD returns across scalar SysV call ABI (internal OR extern)!
            if matches!(ret_ty, MirType::Simd(_)) {
                return Err(format!("F06: SIMD call return type {:?} from '{}' unsupported across scalar SysV ABI", ret_ty, callee));
            }
            // Full SysV AMD64 argument marshaling: first 6 GPRs in rdi..r9, first 8 FP in xmm0..xmm7,
            // remaining arguments 16-byte-aligned on stack matching callee prologue `[rbp+16], [rbp+24], ...`!
            enum ArgSrc {
                GprVReg(VReg),
                StackSlot(i32),
            }
            let mut gpr_regs_plan: Vec<(usize, ArgSrc)> = Vec::new();
            let mut xmm_regs_plan: Vec<(u8, i32)> = Vec::new();
            let mut stack_plan: Vec<ArgSrc> = Vec::new();
            let mut gpr = 0usize;
            let mut xmm = 0u8;
            for &ar in args {
                match &f.vreg_types[ar as usize] {
                    MirType::Simd(st) => {
                        return Err(format!("F06: SIMD call argument {:?} to '{}' unsupported across scalar SysV ABI", st, callee));
                    }
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        if xmm < 8 {
                            xmm_regs_plan.push((xmm, layout.slot_off[ar as usize]));
                            xmm += 1;
                        } else {
                            stack_plan.push(ArgSrc::StackSlot(layout.slot_off[ar as usize]));
                        }
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::GprVReg(ar)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::GprVReg(ar));
                        }
                        let &loff = layout.len_slot.get(&ar)
                            .ok_or_else(|| format!("F22: missing len_slot for slice/table call arg v{}", ar))?;
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::StackSlot(loff)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::StackSlot(loff));
                        }
                    }
                    _ => {
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::GprVReg(ar)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::GprVReg(ar));
                        }
                    }
                }
            }
            let stack_alloc = if stack_plan.is_empty() {
                0i32
            } else {
                (((stack_plan.len() * 8) + 15) & !15) as i32
            };
            if stack_alloc > 0 {
                asm.sub_ri32(Reg::Rsp, stack_alloc);
                for (si, src) in stack_plan.iter().enumerate() {
                    let r = match *src {
                        ArgSrc::GprVReg(v) => layout.read_gpr(asm, v, Reg::Rax),
                        ArgSrc::StackSlot(off) => {
                            asm.mov_load64(Reg::Rax, Reg::Rbp, off);
                            Reg::Rax
                        }
                    };
                    asm.mov_store64(Reg::Rsp, (si as i32) * 8, r);
                }
            }
            for &(xr, off) in &xmm_regs_plan {
                asm.mov_load64(Reg::Rax, Reg::Rbp, off);
                asm.movq_x_r(xr, Reg::Rax);
            }
            for &(gi, ref src) in &gpr_regs_plan {
                let dst_reg = ARG_GPRS[gi];
                match *src {
                    ArgSrc::GprVReg(v) => {
                        let r = layout.read_gpr(asm, v, dst_reg);
                        asm.mov_rr(dst_reg, r);
                    }
                    ArgSrc::StackSlot(off) => {
                        asm.mov_load64(dst_reg, Reg::Rbp, off);
                    }
                }
            }
            // F21: NEVER silently omit an unresolved call target!
            if let Some(&lbl) = fn_labels.get(callee) {
                asm.call_label(lbl);
            } else if *is_extern {
                asm.call_extern(callee);
            } else {
                return Err(format!("F21: unresolved call target '{}'", callee));
            }
            if stack_alloc > 0 {
                asm.add_ri32(Reg::Rsp, stack_alloc);
            }
            if let Some(d) = dst {
                match ret_ty {
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        asm.movq_r_x(Reg::Rax, 0);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*d as usize], Reg::Rax);
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        layout.write_gpr(asm, *d, Reg::Rax);
                        if let Some(&loff) = layout.len_slot.get(d) {
                            asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
                        }
                    }
                    _ => {
                        layout.write_gpr(asm, *d, Reg::Rax);
                    }
                }
            }
        }
        MirInst::SimdUnary { op, .. } => return Err(format!("F17: unsupported SimdUnary {:?}", op)),
        MirInst::ArenaInit { dst, cap_bytes, .. } => {
            let &hdr_off = layout.arena_hdr_off.get(dst)
                .ok_or_else(|| format!("F19: missing stack header for ArenaInit v{}", dst))?;
            let cap_r = layout.read_gpr(asm, *cap_bytes, Reg::Rax);
            asm.mov_rr(Reg::Rdx, cap_r);
            asm.mov_store64(Reg::Rbp, hdr_off + 16, Reg::Rdx); // header.cap = exact cap_bytes
            // Map at least 4096 bytes so cap_bytes == 0 does not trigger EINVAL; header.cap enforces real limit!
            asm.mov_rr(Reg::Rsi, Reg::Rdx);
            asm.cmp_ri32(Reg::Rsi, 0);
            let non_zero = asm.new_label();
            asm.jcc(Cond::Ne, non_zero);
            asm.mov_ri64(Reg::Rsi, 4096);
            asm.bind_label(non_zero);
            // Linux x86-64 sys_mmap(NULL, rsi, PROT_READ|PROT_WRITE(3), MAP_PRIVATE|MAP_ANONYMOUS(0x22), -1, 0)
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rdx, 3);
            asm.mov_ri64(Reg::R10, 0x22);
            asm.mov_ri64(Reg::R8, u64::MAX);
            asm.xor_rr32(Reg::R9, Reg::R9);
            asm.mov_ri64(Reg::Rax, 9);
            asm.syscall();
            // Reject Linux kernel -errno return (`rax >= -4095`) with deterministic ud2 trap
            asm.mov_ri64(Reg::Rcx, (-4095i64) as u64);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            let mmap_ok = asm.new_label();
            asm.jcc(Cond::B, mmap_ok);
            asm.ud2();
            asm.bind_label(mmap_ok);
            asm.mov_store64(Reg::Rbp, hdr_off, Reg::Rax);      // header.base
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64(Reg::Rbp, hdr_off + 8, Reg::Rcx);  // header.cursor = 0
            asm.lea_disp(Reg::Rax, Reg::Rbp, hdr_off);
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::ArenaAllocTable { dst, arena, struct_name, len, .. } => {
            let sl = module.structs.get(struct_name)
                .ok_or_else(|| format!("F19: unknown Table struct layout '{}'", struct_name))?;
            if sl.columns.is_empty() {
                return Err(format!("F19: Table struct '{}' has 0 columns", struct_name));
            }
            // Step 1: Bump-allocate 64B-aligned column-pointer descriptor array (`columns.len() * 8` bytes)
            let desc_bytes = (sl.columns.len() as u64).checked_mul(8)
                .ok_or_else(|| "F19: table descriptor byte overflow".to_string())?;
            {
                let areg = layout.read_gpr(asm, *arena, Reg::Rax);
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.mov_load64(Reg::R8, areg, 0);
                asm.mov_load64(Reg::Rcx, areg, 8);
                asm.add_rr(Reg::Rcx, Reg::R8);
                asm.jcc(Cond::B, trap);
                asm.add_ri32(Reg::Rcx, 63);
                asm.jcc(Cond::B, trap);
                asm.and_ri32(Reg::Rcx, -64);
                asm.mov_rr(Reg::R9, Reg::Rcx);
                asm.sub_rr(Reg::R9, Reg::R8);
                asm.mov_ri64(Reg::Rdx, desc_bytes);
                asm.add_rr(Reg::Rdx, Reg::R9);
                asm.jcc(Cond::B, trap);
                asm.mov_load64(Reg::R11, areg, 16);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.jcc(Cond::B, trap);
                asm.jmp(ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                asm.mov_store64(areg, 8, Reg::Rdx);
                layout.write_gpr(asm, *dst, Reg::Rcx);
                if let Some(&loff) = layout.len_slot.get(dst) {
                    let l_save = layout.read_gpr(asm, *len, Reg::R9);
                    asm.mov_store64(Reg::Rbp, loff, l_save);
                }
            }
            // Step 2: Bump-allocate each physically 64B-aligned column and record its pointer in `[col_ptrs + ci*8]`
            for (ci, col) in sl.columns.iter().enumerate() {
                let eb = col.elem.byte_size() as u64;
                if !matches!(eb, 1 | 4 | 8) {
                    return Err(format!("F20: invalid ArenaAllocTable column elem size {}", eb));
                }
                let areg = layout.read_gpr(asm, *arena, Reg::Rax);
                let lreg = layout.read_gpr(asm, *len, Reg::Rdx);
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.mov_load64(Reg::R8, areg, 0);
                asm.mov_load64(Reg::Rcx, areg, 8);
                asm.add_rr(Reg::Rcx, Reg::R8);
                asm.jcc(Cond::B, trap);
                asm.add_ri32(Reg::Rcx, 63);
                asm.jcc(Cond::B, trap);
                asm.and_ri32(Reg::Rcx, -64);
                asm.mov_rr(Reg::R9, Reg::Rcx);
                asm.sub_rr(Reg::R9, Reg::R8);
                asm.mov_rr(Reg::Rdx, lreg);
                if eb > 1 {
                    asm.mov_ri64(Reg::R11, u64::MAX / eb);
                    asm.cmp_rr(Reg::Rdx, Reg::R11);
                    asm.jcc(Cond::A, trap);
                }
                if eb == 4 { asm.shift_imm(4, Reg::Rdx, 2, true); }
                else if eb == 8 { asm.shift_imm(4, Reg::Rdx, 3, true); }
                asm.add_rr(Reg::Rdx, Reg::R9);
                asm.jcc(Cond::B, trap);
                asm.mov_load64(Reg::R11, areg, 16);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.jcc(Cond::B, trap);
                asm.jmp(ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                asm.mov_store64(areg, 8, Reg::Rdx);
                let cp = layout.read_gpr(asm, *dst, Reg::R8);
                asm.mov_store64(cp, (ci as i32) * 8, Reg::Rcx);
            }
        }
        MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

// ============================================================================
// H2.2: Pure Total Multi-Way Diamond `CMOV` Lowering (63a Cycle 2 #3 & #4!)
// ============================================================================

#[derive(Debug, Clone)]
struct CmovArm {
    match_val: Option<i32>, // Some(k) for `op == k`, None for final `else`
    insts: Vec<MirInst>,    // Proven pure & total instructions computing `res_vreg`
    res_vreg: VReg,
}

#[derive(Debug, Clone)]
struct CmovChain {
    prefix_len: usize,
    op_vreg: VReg,
    /// R3-5 (F24.a): Preserve exact comparison width (64-bit vs 32-bit) for CMOV discriminator!
    op_w64: bool,
    target_vreg: VReg,
    arms: Vec<CmovArm>,
    merge_bb: BlockId,
    absorbed_blocks: Vec<BlockId>,
}

fn is_pure_total_inst(inst: &MirInst) -> bool {
    match inst {
        MirInst::ConstInt { .. } | MirInst::Copy { .. } => true,
        MirInst::Unary { ty, .. } => ty.is_int(), // Only integer unary ops lowered by emit_pure_scalar_inst (63a #2!)
        MirInst::Binary { op, ty, .. } => {
            ty.is_int() && matches!(
                op,
                BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap
                | BinOp::Mul | BinOp::MulWrap | BinOp::BitAnd | BinOp::BitOr
                | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            )
        }
        _ => false, // Strictly forbid Div, Rem, Load, Store, Call, Traps (63a #3)!
    }
}

fn resolve_empty_goto(f: &MirFn, mut bb: BlockId, trampolines: &mut Vec<BlockId>) -> BlockId {
    for _ in 0..16 {
        let Some(b) = f.blocks.get(bb as usize) else { break; };
        if b.insts.is_empty() {
            if let MirTerm::Goto(next) = b.term {
                if next != bb {
                    trampolines.push(bb);
                    bb = next;
                    continue;
                }
            }
        }
        break;
    }
    bb
}

fn safe_imm32_from_slice(const_imm: &[Option<u64>], vr: VReg, ty: PrimType) -> Option<i32> {
    let v = const_imm.get(vr as usize).copied().flatten()?;
    if matches!(ty, PrimType::U64 | PrimType::I64) {
        if v <= i32::MAX as u64 { Some(v as i32) } else { None }
    } else if v <= u32::MAX as u64 {
        Some(v as u32 as i32)
    } else {
        None
    }
}

fn detect_cmov_chain(f: &MirFn, start_bb: BlockId, const_imm: &[Option<u64>]) -> Option<CmovChain> {
    let mut cur_bb = start_bb;
    let mut op_vreg: Option<VReg> = None;
    let mut op_w64: Option<bool> = None;
    let mut target_vreg: Option<VReg> = None;
    let mut merge_bb: Option<BlockId> = None;
    let mut arms = Vec::new();
    let mut absorbed = Vec::new();
    let mut prefix_len = 0usize;

    loop {
        let blk = f.blocks.get(cur_bb as usize)?;
        let MirTerm::Branch { cond, then_bb, else_bb } = blk.term else { return None; };
        // Must end with `cond = (op == const_k)`
        let (cmp_idx, lhs, k_val, w64) = match blk.insts.last() {
            Some(MirInst::Binary { dst, op: BinOp::Eq, lhs, rhs, ty, .. }) if *dst == cond && ty.is_int() => {
                let k = safe_imm32_from_slice(const_imm, *rhs, *ty)?;
                let w = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
                (blk.insts.len() - 1, *lhs, k, w)
            }
            _ => return None,
        };
        if cur_bb == start_bb {
            op_vreg = Some(lhs);
            op_w64 = Some(w64);
            prefix_len = cmp_idx;
        } else {
            if Some(lhs) != op_vreg || Some(w64) != op_w64 { return None; }
            if cmp_idx > 1 { return None; } // Only optional ConstInt before cmp in `else if` header
            if cmp_idx == 1 && !matches!(blk.insts[0], MirInst::ConstInt { .. }) { return None; }
            absorbed.push(cur_bb);
        }

        // Validate `then_bb`: must be pure total instructions ending in `Copy { dst: target, src: res }` -> `Goto(merge)`
        let tblk = f.blocks.get(then_bb as usize)?;
        let MirTerm::Goto(raw_m_bb) = tblk.term else { return None; };
        let mut tramps = Vec::new();
        let m_bb = resolve_empty_goto(f, raw_m_bb, &mut tramps);
        if !tblk.insts.iter().all(is_pure_total_inst) || tblk.insts.is_empty() { return None; }
        let MirInst::Copy { dst: arm_dst, src: arm_res, .. } = tblk.insts.last()? else { return None; };
        if let Some(t) = target_vreg {
            if t != *arm_dst { return None; }
        } else {
            target_vreg = Some(*arm_dst);
        }
        if let Some(m) = merge_bb {
            if m != m_bb { return None; }
        } else {
            merge_bb = Some(m_bb);
        }
        absorbed.push(then_bb);
        absorbed.extend(tramps);
        arms.push(CmovArm {
            match_val: Some(k_val),
            insts: tblk.insts[..tblk.insts.len() - 1].to_vec(),
            res_vreg: *arm_res,
        });

        // Inspect `else_bb`: either another `else if` branch OR the final `else` block -> `Goto(merge)`!
        let eblk = f.blocks.get(else_bb as usize)?;
        match eblk.term {
            MirTerm::Goto(raw_em) => {
                let mut e_tramps = Vec::new();
                let em = resolve_empty_goto(f, raw_em, &mut e_tramps);
                if Some(em) != merge_bb { return None; }
                if !eblk.insts.iter().all(is_pure_total_inst) || eblk.insts.is_empty() { return None; }
                let MirInst::Copy { dst: edst, src: eres, .. } = eblk.insts.last()? else { return None; };
                if Some(*edst) != target_vreg { return None; }
                absorbed.push(else_bb);
                absorbed.extend(e_tramps);
                arms.push(CmovArm {
                    match_val: None,
                    insts: eblk.insts[..eblk.insts.len() - 1].to_vec(),
                    res_vreg: *eres,
                });
                break;
            }
            MirTerm::Branch { .. } => {
                cur_bb = else_bb;
                if arms.len() > 8 { return None; }
            }
            _ => return None,
        }
    }

    if arms.len() < 2 { return None; }
    let op = op_vreg?;
    let target = target_vreg?;
    // 63a Cycle 3 #3: strictly forbid discriminator/destination aliasing (`target == op`) or mutating `op`!
    if target == op { return None; }
    for arm in &arms {
        if arm.insts.iter().any(|i| inst_dst(i) == Some(target) || inst_dst(i) == Some(op)) {
            return None;
        }
    }

    // 63a Cycle 3 #2 & H3.2: Profitability-Gated CMOV Cost Model!
    // Unconditional multi-way CMOV executes ALL arms on every iteration (catastrophic on predictable streams with
    // `imul` or `movabs` like B6!). Convert to branchless CMOV only when `arms <= 2`, zero `Mul`, and total
    // speculative cost <= 4 (charging 64-bit `movabs` constants +2 per 63a #2!).
    if arms.len() > 2 { return None; }
    let mut spec_cost = 0u32;
    for arm in &arms {
        for inst in &arm.insts {
            match inst {
                MirInst::Binary { op: BinOp::Mul | BinOp::MulWrap, .. } => return None,
                MirInst::Binary { .. } | MirInst::Unary { .. } => spec_cost += 1,
                MirInst::ConstInt { val, ty, .. }
                    if matches!(ty, PrimType::U64 | PrimType::I64) && *val > i32::MAX as u64 =>
                {
                    spec_cost += 2; // Charge expensive 64-bit `movabs` materialization (63a #2!)
                }
                _ => {}
            }
        }
    }
    if spec_cost > 4 { return None; }

    Some(CmovChain {
        prefix_len,
        op_vreg: op,
        op_w64: op_w64?,
        target_vreg: target,
        arms,
        merge_bb: merge_bb?,
        absorbed_blocks: absorbed,
    })
}

/// Emit per-arm pure total evaluation + immediate back-to-back `cmp + cmove` (63a #3 & #4 compliant!).
/// Evaluating each arm sequentially into `Rax` while holding the running selection in `Rdx` (never clobbered
/// by `emit_pure_scalar_inst`) lets linear-scan freely reuse registers across arms with ZERO stack spills!
fn emit_branchless_cmov_chain(asm: &mut X86Asm, layout: &FnLayout, chain: &CmovChain) {
    // 1. Evaluate fallback `else` arm into `Rdx`
    let else_arm = chain.arms.last().unwrap();
    for inst in &else_arm.insts {
        emit_pure_scalar_inst(asm, layout, inst);
    }
    let else_reg = layout.read_gpr(asm, else_arm.res_vreg, Reg::Rdx);
    asm.mov_rr(Reg::Rdx, else_reg);

    // 2. Evaluate each `if (op == k_i)` arm in reverse priority order and immediately select via `cmp; cmove`!
    for arm in chain.arms[..chain.arms.len() - 1].iter().rev() {
        for inst in &arm.insts {
            emit_pure_scalar_inst(asm, layout, inst);
        }
        let cand = layout.read_gpr(asm, arm.res_vreg, Reg::Rax);
        let op_reg = layout.read_gpr(asm, chain.op_vreg, Reg::Rcx);
        asm.cmp_ri32_w(op_reg, arm.match_val.unwrap(), chain.op_w64);
        asm.cmovcc(Cond::E, Reg::Rdx, cand);
    }
    layout.write_gpr(asm, chain.target_vreg, Reg::Rdx);
}

fn emit_pure_scalar_inst(asm: &mut X86Asm, layout: &FnLayout, inst: &MirInst) {
    match inst {
        MirInst::ConstInt { dst, val, .. } => {
            if layout.const_imm[*dst as usize].is_some() && layout.reg_map[*dst as usize].is_none() { return; }
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_ri64(target, *val);
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Copy { dst, src, .. } => {
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            layout.write_gpr(asm, *dst, s);
        }
        MirInst::Unary { dst, op, src, ty } => {
            // Implement every accepted integer Unary op (63a Cycle 3 #2 + R3-5 U8 masking!)
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_rr(target, s);
            match op {
                UnaryOp::Neg => {
                    asm.neg_r(target, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                UnaryOp::BitNot => {
                    asm.not_r(target, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                UnaryOp::Not => { asm.cmp_ri32(target, 0); asm.setcc(Cond::E, target); }
            }
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            let lreg = layout.read_gpr(asm, *lhs, Reg::Rax);
            let dreg_opt = layout.reg_map[*dst as usize];
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                if let Some(rv) = layout.const_imm[*rhs as usize] {
                    let sh_mask = if *ty == PrimType::U8 { 7 } else if w64 { 63 } else { 31 };
                    let sh = (rv & sh_mask) as u8;
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    let ext = if *op == BinOp::Shl { 4 } else if ty.is_signed() { 7 } else { 5 };
                    asm.shift_imm(ext, target, sh, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return;
                }
            }
            let rreg = layout.read_gpr(asm, *rhs, Reg::Rcx);
            let target = match dreg_opt { Some(d) if d != rreg => d, _ => Reg::Rax };
            asm.mov_rr(target, lreg);
            match op {
                BinOp::Add | BinOp::AddWrap => if w64 { asm.add_rr(target, rreg); } else { asm.add_rr32(target, rreg); },
                BinOp::Sub | BinOp::SubWrap => if w64 { asm.sub_rr(target, rreg); } else { asm.sub_rr32(target, rreg); },
                BinOp::Mul | BinOp::MulWrap => asm.imul_rr(target, rreg, w64),
                BinOp::BitAnd => asm.and_rr(target, rreg),
                BinOp::BitOr => asm.or_rr(target, rreg),
                BinOp::BitXor => asm.xor_rr(target, rreg),
                BinOp::Shl => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(4, target, w64);
                }
                BinOp::Shr => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(if ty.is_signed() { 7 } else { 5 }, target, w64);
                }
                _ => {}
            }
            if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
            layout.write_gpr(asm, *dst, target);
        }
        _ => {}
    }
}

// ============================================================================
// H2.3: 3-Way Contiguous-Block Hardware `crc32c` + `pclmulqdq` Loop Recognizer
// ============================================================================

#[derive(Debug, Clone)]
struct CrcLoopInfo {
    body_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    data_base: VReg,
    crc_var: VReg,
}

fn collect_single_def_ones(f: &MirFn) -> HashSet<VReg> {
    let mut defs: HashMap<VReg, (u32, Option<u64>)> = HashMap::new();
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } = *inst {
                let e = defs.entry(dst).or_insert((0, Some(1)));
                e.0 += 1;
            } else if let Some(d) = inst_dst(inst) {
                let e = defs.entry(d).or_insert((0, None));
                e.0 += 1;
                e.1 = None;
            }
        }
    }
    defs.into_iter().filter_map(|(v, (c, o))| if c == 1 && o == Some(1) { Some(v) } else { None }).collect()
}

fn header_checks_iv_lt_end(hblk: &MirBlock, cond: VReg, iv: VReg, end: VReg) -> bool {
    hblk.insts.len() == 1
        && matches!(
            hblk.insts[0],
            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
            if dst == cond && lhs == iv && rhs == end
        )
}

fn detect_crc32c_u64_loop(f: &MirFn, header: BlockId, iv: VReg, _start: VReg, end: VReg) -> Option<CrcLoopInfo> {
    let hblk = f.blocks.get(header as usize)?;
    let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { return None; };
    if !header_checks_iv_lt_end(hblk, cond, iv, end) { return None; }
    let bblk = f.blocks.get(body_bb as usize)?;
    if !matches!(bblk.term, MirTerm::Goto(h) if h == header) { return None; }

    let const_ones = collect_single_def_ones(f);
    let mut loaded_val: Option<(VReg, VReg)> = None; // (dst, data_base)
    let mut crc_out: Option<(VReg, VReg)> = None;    // (dst, acc_in)
    let mut crc_var: Option<VReg> = None;
    let mut iv_next: Option<VReg> = None;
    let mut iv_updated = false;

    for inst in &bblk.insts {
        match *inst {
            MirInst::Load { dst, base, index, elem: PrimType::U64, col: None, bounds: BoundsProof::StaticProven, .. }
                if index == iv && loaded_val.is_none() =>
            {
                loaded_val = Some((dst, base));
            }
            MirInst::Crc32c { dst, acc, val, is_u64: true }
                if loaded_val.map(|(d, _)| d) == Some(val) && crc_out.is_none() =>
            {
                crc_out = Some((dst, acc));
            }
            MirInst::Copy { dst, src, .. } if crc_out.map(|(d, a)| (d, a)) == Some((src, dst)) => {
                crc_var = Some(dst);
            }
            // R3-5: Recognize ONLY exact `iv = iv +% 1` recurrence!
            MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } if const_ones.contains(&dst) => {}
            MirInst::Binary { dst, op: BinOp::Add | BinOp::AddWrap, lhs, rhs, ty: PrimType::U64, .. }
                if lhs == iv && const_ones.contains(&rhs) && !iv_updated =>
            {
                if dst == iv { iv_updated = true; } else { iv_next = Some(dst); }
            }
            MirInst::Copy { dst, src, .. } if dst == iv && iv_next == Some(src) && !iv_updated => {
                iv_updated = true;
            }
            _ => return None,
        }
    }
    if !iv_updated { return None; }
    let (_, data_base) = loaded_val?;
    Some(CrcLoopInfo { body_bb, exit_bb, iv, end, data_base, crc_var: crc_var? })
}

fn emit_crc_fast_loop_wrapper(asm: &mut X86Asm, layout: &FnLayout, info: &CrcLoopInfo, bb_labels: &[usize]) {
    // R3-4 (F15.a): Materialize bounds through `read_gpr` (supports literal ConstInt bounds!) & guard zero-trip!
    let db_r = layout.read_gpr(asm, info.data_base, Reg::Rdi);
    if db_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, db_r); }
    let iv_r = layout.read_gpr(asm, info.iv, Reg::Rcx);
    if iv_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, iv_r); }
    let end_r = layout.read_gpr(asm, info.end, Reg::Rsi);
    if end_r != Reg::Rsi { asm.mov_rr(Reg::Rsi, end_r); }
    asm.cmp_rr(Reg::Rcx, Reg::Rsi);
    asm.jcc(Cond::Ae, bb_labels[info.exit_bb as usize]);
    asm.sub_rr(Reg::Rsi, Reg::Rcx); // rem = end - start > 0
    asm.shift_imm(4, Reg::Rcx, 3, true); // start * 8
    asm.add_rr(Reg::Rdi, Reg::Rcx);
    let crc_r = layout.read_gpr(asm, info.crc_var, Reg::Rax);
    if crc_r != Reg::Rax { asm.mov_rr(Reg::Rax, crc_r); }

    emit_crc32c_u64_fast_loop(asm);

    layout.write_gpr(asm, info.crc_var, Reg::Rax);
    let end_fin = layout.read_gpr(asm, info.end, Reg::Rsi);
    layout.write_gpr(asm, info.iv, end_fin);
    asm.jmp(bb_labels[info.exit_bb as usize]);
}

// ============================================================================
// Auto-SoA AVX-512 (2x Unrolled 32x f32 + {k1}{z} Tail) / AVX2 Vector Loops
// ============================================================================

#[derive(Debug, Clone)]
struct VecLoopInfo {
    body_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    body_ops: Vec<VecOp>,
    /// P0-01: Pairs of `(write_col, other_mem_col)` whose disjointness is NOT statically proven
    /// and therefore require a runtime byte-range non-overlap guard branching to exact sequential scalar fallback.
    overlap_guards: Vec<((VReg, Option<u32>), (VReg, Option<u32>))>,
}

#[derive(Debug, Clone)]
enum VecOp {
    LoadF32 { dst: VReg, base: VReg, col: Option<u32> },
    StoreF32 { base: VReg, col: Option<u32>, val: VReg },
    BroadcastScalar { dst: VReg, src: VReg },
    BinF32 { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg },
    FmaF32 { dst: VReg, a: VReg, b: VReg, c: VReg },
}

fn mir_inst_def_uses(inst: &MirInst) -> (Option<VReg>, Vec<VReg>) {
    match inst {
        MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. } => (Some(*dst), vec![]),
        MirInst::Copy { dst, src, .. } | MirInst::Unary { dst, src, .. } | MirInst::Cast { dst, src, .. } => (Some(*dst), vec![*src]),
        MirInst::Binary { dst, lhs, rhs, .. } | MirInst::SimdBin { dst, lhs, rhs, .. } => (Some(*dst), vec![*lhs, *rhs]),
        MirInst::SliceLen { dst, slice } => (Some(*dst), vec![*slice]),
        MirInst::Load { dst, base, index, .. } | MirInst::SimdLoad { dst, base, index, .. } => (Some(*dst), vec![*base, *index]),
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => (None, vec![*base, *index, *val]),
        MirInst::SimdBroadcast { dst, scalar, .. } => (Some(*dst), vec![*scalar]),
        MirInst::SimdFma { dst, a, b, c, .. } => (Some(*dst), vec![*a, *b, *c]),
        MirInst::SimdUnary { dst, src, .. } => (Some(*dst), vec![*src]),
        MirInst::SimdReduce { dst, src, .. } => (Some(*dst), vec![*src]),
        MirInst::SimdSelect { dst, mask, a, b, .. } => (Some(*dst), vec![*mask, *a, *b]),
        MirInst::Crc32c { dst, acc, val, .. } => (Some(*dst), vec![*acc, *val]),
        MirInst::ArenaInit { dst, cap_bytes, .. } => (Some(*dst), vec![*cap_bytes]),
        MirInst::ArenaAllocSlice { dst, arena, len, .. } | MirInst::ArenaAllocTable { dst, arena, len, .. } => (Some(*dst), vec![*arena, *len]),
        MirInst::ArenaReset { arena, .. } => (None, vec![*arena]),
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => (None, targets.clone()),
        MirInst::DisjointCheck { a, b, .. } => (None, vec![*a, *b]),
        MirInst::Call { dst, args, .. } => (*dst, args.clone()),
        MirInst::LoopHint { iv, start, end, .. } => (None, vec![*iv, *start, *end]),
    }
}

fn mir_term_uses(term: &MirTerm) -> Vec<VReg> {
    match term {
        MirTerm::Branch { cond, .. } => vec![*cond],
        MirTerm::Return(Some(v)) => vec![*v],
        _ => vec![],
    }
}

fn detect_f32_vector_loop(f: &MirFn, header: BlockId, iv: VReg, _start: VReg, end: VReg, cpu: CpuTarget) -> Option<VecLoopInfo> {
    let hblk = f.blocks.get(header as usize)?;
    let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { return None; };
    if !header_checks_iv_lt_end(hblk, cond, iv, end) { return None; }
    let bblk = f.blocks.get(body_bb as usize)?;
    if !matches!(bblk.term, MirTerm::Goto(h) if h == header) { return None; }

    // P0-2 / F06: Collect all non-IV VRegs defined in `body_bb` and reject:
    // (1) ANY loop-carried read-before-def inside `body_bb` (e.g. `y = s[i] + y;`),
    // (2) ANY duplicate definition of the same VReg inside `body_bb`,
    // (3) ANY live-out use of a body-defined VReg in ANY block outside `body_bb` (e.g. `return y;`).
    let mut body_defs: HashSet<VReg> = HashSet::new();
    let mut body_const_floats: HashSet<VReg> = HashSet::new();
    for inst in &bblk.insts {
        let (def, _) = mir_inst_def_uses(inst);
        if let Some(d) = def {
            if d != iv {
                if !body_defs.insert(d) {
                    return None; // duplicate non-IV def inside body
                }
                if matches!(inst, MirInst::ConstFloat { ty: PrimType::F32, .. }) {
                    body_const_floats.insert(d);
                }
            }
        }
    }
    {
        let mut defined_so_far: HashSet<VReg> = HashSet::new();
        for inst in &bblk.insts {
            let (def, uses) = mir_inst_def_uses(inst);
            for u in uses {
                if u != iv && body_defs.contains(&u) && !defined_so_far.contains(&u) {
                    return None; // P0-2: loop-carried scalar recurrence!
                }
            }
            if let Some(d) = def {
                if d != iv {
                    defined_so_far.insert(d);
                }
            }
        }
    }
    for blk in &f.blocks {
        if blk.id == body_bb { continue; }
        for inst in &blk.insts {
            let (_, uses) = mir_inst_def_uses(inst);
            if uses.iter().any(|u| body_defs.contains(u)) {
                return None; // P0-2: body-defined VReg is live-out outside loop!
            }
        }
        if mir_term_uses(&blk.term).iter().any(|u| body_defs.contains(u)) {
            return None; // P0-2: body-defined VReg escapes via terminator (e.g. Return)!
        }
    }

    let const_ones = collect_single_def_ones(f);
    let mut vec_vregs = HashSet::new();
    let mut copy_alias: HashMap<VReg, VReg> = HashMap::new();
    let resolve = |r: VReg, map: &HashMap<VReg, VReg>| -> VReg { *map.get(&r).unwrap_or(&r) };
    let mut ops = Vec::new();
    let mut mem_reads: Vec<(VReg, Option<u32>, AliasClass)> = Vec::new();
    let mut mem_writes: Vec<(VReg, Option<u32>, AliasClass)> = Vec::new();
    let mut has_store = false;
    let mut iv_next: Option<VReg> = None;
    let mut iv_updated = false;

    for inst in &bblk.insts {
        match inst {
            MirInst::Load { dst, base, index, elem: PrimType::F32, col, bounds: BoundsProof::StaticProven, alias, .. }
                if *index == iv =>
            {
                vec_vregs.insert(*dst);
                mem_reads.push((*base, *col, *alias));
                ops.push(VecOp::LoadF32 { dst: *dst, base: *base, col: *col });
            }
            MirInst::Store { base, index, val, elem: PrimType::F32, col, bounds: BoundsProof::StaticProven, alias, .. }
                if *index == iv && vec_vregs.contains(&resolve(*val, &copy_alias)) =>
            {
                let v = resolve(*val, &copy_alias);
                has_store = true;
                mem_writes.push((*base, *col, *alias));
                ops.push(VecOp::StoreF32 { base: *base, col: *col, val: v });
            }
            MirInst::Binary { dst, op, lhs, rhs, ty: PrimType::F32, .. }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                let l = resolve(*lhs, &copy_alias);
                let r = resolve(*rhs, &copy_alias);
                if !vec_vregs.contains(&l) && !vec_vregs.contains(&r) { return None; }
                if !vec_vregs.contains(&l) {
                    if l == iv || (body_defs.contains(&l) && !body_const_floats.contains(&l))
                        || f.vreg_types.get(l as usize) != Some(&MirType::Prim(PrimType::F32))
                    {
                        return None;
                    }
                    ops.push(VecOp::BroadcastScalar { dst: l, src: l });
                    vec_vregs.insert(l);
                }
                if !vec_vregs.contains(&r) {
                    if r == iv || (body_defs.contains(&r) && !body_const_floats.contains(&r))
                        || f.vreg_types.get(r as usize) != Some(&MirType::Prim(PrimType::F32))
                    {
                        return None;
                    }
                    ops.push(VecOp::BroadcastScalar { dst: r, src: r });
                    vec_vregs.insert(r);
                }
                vec_vregs.insert(*dst);
                ops.push(VecOp::BinF32 { dst: *dst, op: *op, lhs: l, rhs: r });
            }
            MirInst::Copy { dst, src, ty: MirType::Prim(PrimType::F32) } => {
                let s = resolve(*src, &copy_alias);
                if vec_vregs.contains(&s) {
                    copy_alias.insert(*dst, s);
                    vec_vregs.insert(*dst);
                } else {
                    return None;
                }
            }
            // R3-5: Recognize ONLY exact `iv = iv +% 1` recurrence!
            MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } if const_ones.contains(dst) => {}
            MirInst::Binary { dst, op: BinOp::Add | BinOp::AddWrap, lhs, rhs, ty: PrimType::U64, .. }
                if *lhs == iv && const_ones.contains(rhs) && !iv_updated =>
            {
                if *dst == iv { iv_updated = true; } else { iv_next = Some(*dst); }
            }
            MirInst::Copy { dst, src, .. } if *dst == iv && iv_next == Some(*src) && !iv_updated => {
                iv_updated = true;
            }
            MirInst::ConstFloat { dst, ty: PrimType::F32, .. } => {
                ops.push(VecOp::BroadcastScalar { dst: *dst, src: *dst });
                vec_vregs.insert(*dst);
            }
            _ => return None,
        }
    }

    if !has_store || !iv_updated || ops.len() > 40 { return None; }

    // F17.a: Reject vectorization if distinct `(base, col)` count exceeds 8 GPR pointer budget (no modulo-8 aliasing!)
    let mut distinct_cols: HashSet<(VReg, Option<u32>)> = HashSet::new();
    for op in &ops {
        match op {
            VecOp::LoadF32 { base, col, .. } | VecOp::StoreF32 { base, col, .. } => {
                distinct_cols.insert((*base, *col));
            }
            _ => {}
        }
    }
    if distinct_cols.len() > 8 { return None; }

    // F17.a: Count uses of each op result BEFORE FMA fusion so we NEVER contract a multi-use mul intermediate!
    let mut raw_uses: HashMap<VReg, usize> = HashMap::new();
    for op in &ops {
        match op {
            VecOp::StoreF32 { val, .. } => *raw_uses.entry(*val).or_default() += 1,
            VecOp::BinF32 { lhs, rhs, .. } => { *raw_uses.entry(*lhs).or_default() += 1; *raw_uses.entry(*rhs).or_default() += 1; }
            _ => {}
        }
    }
    let mut fused = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if i + 1 < ops.len() {
            if let (
                VecOp::BinF32 { dst: t, op: BinOp::Mul, lhs: a, rhs: b },
                VecOp::BinF32 { dst: out, op: BinOp::Add, lhs: c1, rhs: c2 },
            ) = (&ops[i], &ops[i + 1]) {
                // F05: Contract separate Mul + Add into FMA ONLY when `@fast_math` is explicitly enabled!
                if f.fast_math && raw_uses.get(t).copied().unwrap_or(0) == 1 {
                    if c2 == t {
                        fused.push(VecOp::FmaF32 { dst: *out, a: *a, b: *b, c: *c1 });
                        i += 2; continue;
                    } else if c1 == t {
                        fused.push(VecOp::FmaF32 { dst: *out, a: *a, b: *b, c: *c2 });
                        i += 2; continue;
                    }
                }
            }
        }
        fused.push(ops[i].clone());
        i += 1;
    }

    // P0-01: Classify every `(write_mem, other_mem)` pair using prover `AliasClass` + dominating `DisjointCheck`.
    // - Same `base`: either identical column at identical `iv` (distance 0) or distinct Auto-SoA columns -> statically safe!
    // - Write has `NoAlias(id_w)` (exclusive `inout` param or fresh arena slice) and other has `NoAlias(id_m != id_w)` or `MayAlias` -> statically disjoint by Law 3!
    // - Entry-block / preheader `DisjointCheck(a, b)` -> statically disjoint!
    // - Otherwise (e.g. non-`inout` `MutSlice`/`Slice` `MayAlias` pairs like `cp(s, d)`): emit runtime overlap guard -> sequential scalar fallback!
    let mut disjoint_pairs: HashSet<(VReg, VReg)> = HashSet::new();
    if let Some(entry_blk) = f.blocks.first() {
        for inst in &entry_blk.insts {
            if let MirInst::DisjointCheck { a, b, .. } = *inst {
                disjoint_pairs.insert((a, b));
                disjoint_pairs.insert((b, a));
            }
        }
    }
    let mut overlap_guards: Vec<((VReg, Option<u32>), (VReg, Option<u32>))> = Vec::new();
    let mut guard_seen: HashSet<((VReg, Option<u32>), (VReg, Option<u32>))> = HashSet::new();
    for &(wb, wc, wa) in &mem_writes {
        for &(ob, oc, oa) in mem_reads.iter().chain(mem_writes.iter()) {
            if wb == ob { continue; }
            if disjoint_pairs.contains(&(wb, ob)) { continue; }
            let statically_disjoint = match (wa, oa) {
                (AliasClass::NoAlias(id_w), AliasClass::NoAlias(id_o)) => id_w != id_o,
                (AliasClass::NoAlias(_), AliasClass::MayAlias) => true,
                (AliasClass::MayAlias, AliasClass::NoAlias(_)) => true,
                (AliasClass::MayAlias, AliasClass::MayAlias) => false,
            };
            if !statically_disjoint {
                let k1 = ((wb, wc), (ob, oc));
                let k2 = ((ob, oc), (wb, wc));
                if !guard_seen.contains(&k1) && !guard_seen.contains(&k2) {
                    guard_seen.insert(k1);
                    overlap_guards.push(k1);
                }
            }
        }
    }

    // 63a Cycle 3 #6: Strict non-modulo vector register budget check BEFORE accepting vectorization!
    // P0-01: When runtime overlap guards are needed, the sequential SSE fallback addresses `xmm0..xmm15`,
    // so cap live vector registers to 16 even on AVX-512.
    let max_vregs: usize = if cpu == CpuTarget::Avx512 && overlap_guards.is_empty() { 32 } else { 16 };
    let mut sim_vreg: HashMap<VReg, usize> = HashMap::new();
    let mut sim_bcast: HashSet<VReg> = HashSet::new();
    let mut sim_use: HashMap<VReg, usize> = HashMap::new();
    for op in &fused {
        match op {
            VecOp::StoreF32 { val, .. } => *sim_use.entry(*val).or_default() += 1,
            VecOp::BinF32 { lhs, rhs, .. } => { *sim_use.entry(*lhs).or_default() += 1; *sim_use.entry(*rhs).or_default() += 1; }
            VecOp::FmaF32 { a, b, c, .. } => { *sim_use.entry(*a).or_default() += 1; *sim_use.entry(*b).or_default() += 1; *sim_use.entry(*c).or_default() += 1; }
            _ => {}
        }
    }
    let mut sim_next = 0usize;
    for op in &fused {
        if let VecOp::BroadcastScalar { dst, .. } = op {
            if !sim_vreg.contains_key(dst) { sim_vreg.insert(*dst, sim_next); sim_bcast.insert(*dst); sim_next += 1; }
        }
    }
    for op in &fused {
        match op {
            VecOp::LoadF32 { dst, .. } | VecOp::BinF32 { dst, .. } => {
                if !sim_vreg.contains_key(dst) { sim_vreg.insert(*dst, sim_next); sim_next += 1; }
            }
            VecOp::FmaF32 { dst, c, .. } => {
                if sim_use.get(c).copied().unwrap_or(0) <= 1 && !sim_bcast.contains(c) && sim_vreg.contains_key(c) {
                    sim_vreg.insert(*dst, sim_vreg[c]);
                } else {
                    sim_vreg.insert(*dst, sim_next); sim_next += 1;
                }
            }
            _ => {}
        }
    }
    if sim_next > max_vregs { return None; } // Never silently alias YMM/ZMM registers!

    Some(VecLoopInfo { body_bb, exit_bb, iv, end, body_ops: fused, overlap_guards })
}

fn emit_vectorized_f32_loop(
    asm: &mut X86Asm,
    f: &MirFn,
    layout: &FnLayout,
    info: &VecLoopInfo,
    cpu: CpuTarget,
    bb_labels: &[usize],
) -> Result<(), String> {
    let lanes: i32 = if cpu == CpuTarget::Avx512 { 16 } else { 8 };
    let max_vregs: u8 = if cpu == CpuTarget::Avx512 { 32 } else { 16 };

    let mut vreg_to_vec: HashMap<VReg, u8> = HashMap::new();
    let mut bcast_vregs: HashSet<VReg> = HashSet::new();
    let mut next_vec = 0u8;
    let ptr_regs = [Reg::R12, Reg::R13, Reg::R14, Reg::R15, Reg::R8, Reg::R9, Reg::R10, Reg::R11];
    let mut col_to_gpr: HashMap<(VReg, Option<u32>), Reg> = HashMap::new();

    for inst in &f.blocks[info.body_bb as usize].insts {
        if let MirInst::ConstFloat { dst, bits, .. } = inst {
            asm.mov_ri64(Reg::Rax, *bits);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
    }

    let mut use_cnt: HashMap<VReg, usize> = HashMap::new();
    for op in &info.body_ops {
        match op {
            VecOp::StoreF32 { val, .. } => *use_cnt.entry(*val).or_default() += 1,
            VecOp::BinF32 { lhs, rhs, .. } => { *use_cnt.entry(*lhs).or_default() += 1; *use_cnt.entry(*rhs).or_default() += 1; }
            VecOp::FmaF32 { a, b, c, .. } => { *use_cnt.entry(*a).or_default() += 1; *use_cnt.entry(*b).or_default() += 1; *use_cnt.entry(*c).or_default() += 1; }
            _ => {}
        }
    }

    for op in &info.body_ops {
        if let VecOp::BroadcastScalar { dst, src } = op {
            if !vreg_to_vec.contains_key(dst) {
                let vr = next_vec; next_vec += 1;
                debug_assert!(vr < max_vregs);
                vreg_to_vec.insert(*dst, vr);
                bcast_vregs.insert(*dst);
                asm.movss_load(vr, Reg::Rbp, layout.slot_off[*src as usize]);
                if cpu == CpuTarget::Avx512 { asm.vbroadcastss_zmm(vr, vr); } else { asm.vbroadcastss_ymm(vr, vr); }
            }
        }
    }
    let n_bcast = next_vec;

    for op in &info.body_ops {
        match op {
            VecOp::LoadF32 { dst, base, col } => {
                if !col_to_gpr.contains_key(&(*base, *col)) {
                    let r = ptr_regs[col_to_gpr.len() % ptr_regs.len()];
                    load_base_ptr(asm, layout, *base, *col, r);
                    col_to_gpr.insert((*base, *col), r);
                }
                if !vreg_to_vec.contains_key(dst) {
                    debug_assert!(next_vec < max_vregs);
                    vreg_to_vec.insert(*dst, next_vec);
                    next_vec += 1;
                }
            }
            VecOp::StoreF32 { base, col, .. } => {
                if !col_to_gpr.contains_key(&(*base, *col)) {
                    let r = ptr_regs[col_to_gpr.len() % ptr_regs.len()];
                    load_base_ptr(asm, layout, *base, *col, r);
                    col_to_gpr.insert((*base, *col), r);
                }
            }
            VecOp::BroadcastScalar { .. } => {}
            VecOp::BinF32 { dst, .. } => {
                if !vreg_to_vec.contains_key(dst) {
                    debug_assert!(next_vec < max_vregs);
                    vreg_to_vec.insert(*dst, next_vec);
                    next_vec += 1;
                }
            }
            VecOp::FmaF32 { dst, c, .. } => {
                let vr = if use_cnt.get(c).copied().unwrap_or(0) <= 1 && !bcast_vregs.contains(c) {
                    vreg_to_vec.get(c).copied().unwrap_or_else(|| { let x = next_vec; next_vec += 1; x })
                } else {
                    let x = next_vec; next_vec += 1; x
                };
                debug_assert!(vr < max_vregs);
                vreg_to_vec.insert(*dst, vr);
            }
        }
    }

    // R3-4 (F15.a): Materialize literal/register loop bounds via `read_gpr`!
    let iv_r = layout.read_gpr(asm, info.iv, Reg::Rbx);
    if iv_r != Reg::Rbx { asm.mov_rr(Reg::Rbx, iv_r); }
    let end_r = layout.read_gpr(asm, info.end, Reg::Rsi);
    if end_r != Reg::Rsi { asm.mov_rr(Reg::Rsi, end_r); }

    // 2× Unrolled Vector Main Loop on BOTH AVX-512 (32 f32/iter) AND AVX2 (16 f32/iter, 63a #6 strict budget)!
    let n_non_bcast = next_vec.saturating_sub(n_bcast);
    let can_unroll2 = (n_bcast as u16 + 2 * n_non_bcast as u16) <= max_vregs as u16;
    let copy2_delta: u8 = if cpu == CpuTarget::Avx512 && next_vec <= 16 { 16 } else { n_non_bcast };
    let unroll2_lanes: i32 = lanes * 2;
    let unroll2_disp: i32 = lanes * 4;
    let unroll2_lbl = asm.new_label();
    let vec_loop_lbl = asm.new_label();
    let tail_lbl = asm.new_label();
    let scalar_fallback_lbl = asm.new_label();
    let done_lbl = asm.new_label();
    let zero_trip_lbl = asm.new_label();

    // F15.a: Guard zero-trip (`iv >= end`) BEFORE entering ANY vector loop or overlap check!
    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, zero_trip_lbl);

    // P0-01: Emit runtime byte-range non-overlap guard for every `MayAlias` write/other pair BEFORE
    // entering 2x unrolled, 1x vector, OR AVX-512 `{k1}` masked tail (covers length 1..VL-1 too!).
    // For identical-length intervals `[p_w + iv*4, p_w + end*4)` and `[p_m + iv*4, p_m + end*4)` of byte
    // length `L = (end - iv) << 2 > 0`, overlap iff `(p_w - p_m) < L || (p_m - p_w) < L` (unsigned).
    if !info.overlap_guards.is_empty() {
        asm.mov_rr(Reg::Rcx, Reg::Rsi);
        asm.sub_rr(Reg::Rcx, Reg::Rbx);
        asm.shift_imm(4, Reg::Rcx, 2, true); // RCX = byte_len = (end - iv) * 4
        for &(w_col, m_col) in &info.overlap_guards {
            let pw = col_to_gpr[&w_col];
            let pm = col_to_gpr[&m_col];
            asm.mov_rr(Reg::Rax, pw);
            asm.sub_rr(Reg::Rax, pm);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::B, scalar_fallback_lbl);
            asm.neg_r(Reg::Rax, true);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::B, scalar_fallback_lbl);
        }
    }

    if can_unroll2 {
        let u2_skip = asm.new_label();
        // F15.a: Check remaining iterations `rem = end - iv >= 2 * VL` (NOT `end >= 2 * VL`!)
        asm.mov_rr(Reg::Rax, Reg::Rsi);
        asm.sub_rr(Reg::Rax, Reg::Rbx);
        asm.cmp_ri32(Reg::Rax, unroll2_lanes);
        asm.jcc(Cond::B, u2_skip);
        asm.mov_rr(Reg::Rdi, Reg::Rsi);
        asm.sub_ri32(Reg::Rdi, unroll2_lanes);
        asm.align16();
        asm.bind_label(unroll2_lbl);
        let reg2 = |vr: &VReg| -> u8 {
            let base = vreg_to_vec[vr];
            if bcast_vregs.contains(vr) { base } else { base + copy2_delta }
        };
        for op in &info.body_ops {
            match op {
                VecOp::LoadF32 { dst, base, col } => {
                    let p = col_to_gpr[&(*base, *col)];
                    if cpu == CpuTarget::Avx512 {
                        asm.vmovps_load_sib_disp_zmm(vreg_to_vec[dst], p, Reg::Rbx, 0, false, 0, false);
                        asm.vmovps_load_sib_disp_zmm(reg2(dst), p, Reg::Rbx, unroll2_disp, false, 0, false);
                    } else {
                        asm.vmovups_load_sib_disp_ymm(vreg_to_vec[dst], p, Reg::Rbx, 0);
                        asm.vmovups_load_sib_disp_ymm(reg2(dst), p, Reg::Rbx, unroll2_disp);
                    }
                }
                VecOp::StoreF32 { base, col, val } => {
                    let p = col_to_gpr[&(*base, *col)];
                    if cpu == CpuTarget::Avx512 {
                        asm.vmovps_store_sib_disp_zmm(p, Reg::Rbx, 0, vreg_to_vec[val], false, 0);
                        asm.vmovps_store_sib_disp_zmm(p, Reg::Rbx, unroll2_disp, reg2(val), false, 0);
                    } else {
                        asm.vmovups_store_sib_disp_ymm(p, Reg::Rbx, 0, vreg_to_vec[val]);
                        asm.vmovups_store_sib_disp_ymm(p, Reg::Rbx, unroll2_disp, reg2(val));
                    }
                }
                VecOp::BinF32 { dst, op, lhs, rhs } => {
                    let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                    if cpu == CpuTarget::Avx512 {
                        asm.vps_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                        asm.vps_bin_zmm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                    } else {
                        asm.vps_bin_ymm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                        asm.vps_bin_ymm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                    }
                }
                VecOp::FmaF32 { dst, a, b, c } => {
                    let (d1, va1, vb1, vc1) = (vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    let (d2, va2, vb2, vc2) = (reg2(dst), reg2(a), reg2(b), reg2(c));
                    if cpu == CpuTarget::Avx512 {
                        if d1 != vc1 { asm.vmovaps_masked_zmm(d1, vc1, 0); }
                        asm.vfmadd231ps_zmm(d1, va1, vb1);
                        if d2 != vc2 { asm.vmovaps_masked_zmm(d2, vc2, 0); }
                        asm.vfmadd231ps_zmm(d2, va2, vb2);
                    } else {
                        if d1 != vc1 { asm.vmovaps_rr_ymm(d1, vc1); }
                        asm.vfmadd231ps_ymm(d1, va1, vb1);
                        if d2 != vc2 { asm.vmovaps_rr_ymm(d2, vc2); }
                        asm.vfmadd231ps_ymm(d2, va2, vb2);
                    }
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, unroll2_lanes);
        asm.cmp_rr(Reg::Rbx, Reg::Rdi);
        asm.jcc(Cond::Be, unroll2_lbl);
        asm.bind_label(u2_skip);
    }

    // 1× Vector Loop (16x f32 on AVX-512 / 8x f32 on AVX2): F15.a check `rem = end - iv >= lanes`
    asm.mov_rr(Reg::Rax, Reg::Rsi);
    asm.sub_rr(Reg::Rax, Reg::Rbx);
    asm.cmp_ri32(Reg::Rax, lanes);
    asm.jcc(Cond::B, tail_lbl);
    asm.mov_rr(Reg::Rdi, Reg::Rsi);
    asm.sub_ri32(Reg::Rdi, lanes);

    asm.align16();
    asm.bind_label(vec_loop_lbl);
    for op in &info.body_ops {
        match op {
            VecOp::LoadF32 { dst, base, col } => {
                let p = col_to_gpr[&(*base, *col)];
                let v = vreg_to_vec[dst];
                if cpu == CpuTarget::Avx512 { asm.vmovps_load_sib_zmm(v, p, Reg::Rbx, false, 0, false); }
                else { asm.vmovups_load_sib_ymm(v, p, Reg::Rbx); }
            }
            VecOp::StoreF32 { base, col, val } => {
                let p = col_to_gpr[&(*base, *col)];
                let v = vreg_to_vec[val];
                if cpu == CpuTarget::Avx512 { asm.vmovps_store_sib_zmm(p, Reg::Rbx, v, false, 0); }
                else { asm.vmovups_store_sib_ymm(p, Reg::Rbx, v); }
            }
            VecOp::BinF32 { dst, op, lhs, rhs } => {
                let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                if cpu == CpuTarget::Avx512 { asm.vps_bin_zmm(opc, d, l, r); }
                else { asm.vps_bin_ymm(opc, d, l, r); }
            }
            VecOp::FmaF32 { dst, a, b, c } => {
                let (d, va, vb, vc) = (vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                if d != vc {
                    if cpu == CpuTarget::Avx512 { asm.vmovaps_masked_zmm(d, vc, 0); }
                    else { asm.vmovaps_rr_ymm(d, vc); }
                }
                if cpu == CpuTarget::Avx512 { asm.vfmadd231ps_zmm(d, va, vb); }
                else { asm.vfmadd231ps_ymm(d, va, vb); }
            }
            VecOp::BroadcastScalar { .. } => {}
        }
    }
    asm.add_ri32(Reg::Rbx, lanes);
    asm.cmp_rr(Reg::Rbx, Reg::Rdi);
    asm.jcc(Cond::Be, vec_loop_lbl);

    // Tail handling (AVX-512 fault-suppressing `{k1}{z}` vs AVX2 exact scalar remainder per 63a #6)
    asm.bind_label(tail_lbl);
    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, done_lbl);

    if cpu == CpuTarget::Avx512 {
        asm.mov_rr(Reg::Rcx, Reg::Rsi);
        asm.sub_rr(Reg::Rcx, Reg::Rbx);
        asm.mov_ri64(Reg::Rax, 1);
        asm.shift_cl(4, Reg::Rax, true);
        asm.sub_ri32(Reg::Rax, 1);
        asm.kmovw_kr(1, Reg::Rax);
        for op in &info.body_ops {
            match op {
                VecOp::LoadF32 { dst, base, col } => {
                    let p = col_to_gpr[&(*base, *col)];
                    asm.vmovps_load_sib_zmm(vreg_to_vec[dst], p, Reg::Rbx, false, 1, true);
                }
                VecOp::StoreF32 { base, col, val } => {
                    let p = col_to_gpr[&(*base, *col)];
                    asm.vmovps_store_sib_zmm(p, Reg::Rbx, vreg_to_vec[val], false, 1);
                }
                VecOp::BinF32 { dst, op, lhs, rhs } => {
                    let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                    asm.vps_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                }
                VecOp::FmaF32 { dst, a, b, c } => {
                    let (d, va, vb, vc) = (vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    if d != vc { asm.vmovaps_masked_zmm(d, vc, 0); }
                    asm.vfmadd231ps_zmm(d, va, vb);
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.jmp(done_lbl);
    }

    // Exact sequential scalar loop: used BOTH as AVX2 remainder tail AND as P0-01 overlap fallback on AVX-512/AVX2!
    if cpu != CpuTarget::Avx512 || !info.overlap_guards.is_empty() {
        asm.bind_label(scalar_fallback_lbl);
        let scalar_lbl = asm.new_label();
        asm.bind_label(scalar_lbl);
        for op in &info.body_ops {
            match op {
                VecOp::LoadF32 { dst, base, col } => asm.movss_load_sib(vreg_to_vec[dst], col_to_gpr[&(*base, *col)], Reg::Rbx),
                VecOp::StoreF32 { base, col, val } => asm.movss_store_sib(col_to_gpr[&(*base, *col)], Reg::Rbx, vreg_to_vec[val]),
                VecOp::BinF32 { dst, op, lhs, rhs } => {
                    let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                    asm.movss_rr(d, l);
                    match op { BinOp::Add => asm.addss(d, r), BinOp::Sub => asm.subss(d, r), BinOp::Mul => asm.mulss(d, r), _ => asm.divss(d, r) }
                }
                VecOp::FmaF32 { dst, a, b, c } => {
                    // R3-5: Use scalar `vfmadd231ss` (matches vector FMA rounding AND never clobbers xmm15!)
                    let (d, va, vb, vc) = (vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    if d != vc { asm.movss_rr(d, vc); }
                    asm.vfmadd231ss(d, va, vb);
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, 1);
        asm.cmp_rr(Reg::Rbx, Reg::Rsi);
        asm.jcc(Cond::B, scalar_lbl);
    }

    asm.bind_label(done_lbl);
    asm.mov_store64(Reg::Rbp, layout.slot_off[info.iv as usize], Reg::Rsi);
    asm.bind_label(zero_trip_lbl);
    asm.jmp(bb_labels[info.exit_bb as usize]);
    Ok(())
}
