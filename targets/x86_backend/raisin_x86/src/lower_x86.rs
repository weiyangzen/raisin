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
use crate::regalloc::{
    allocate_registers, emit_parallel_moves, for_each_mir_def, for_each_mir_use, mir_inst_dst,
    ExtraIntervalPins, CALLEE_SAVED_GPRS,
};

const ARG_GPRS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];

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
    pub rodata: Vec<u8>,
    pub rodata_offsets: Vec<usize>,
    pub funcs: Vec<CompiledFnInfo>,
    pub main_offset: Option<usize>,
    /// R3-4 (F21): External `call rel32` relocation entries `(text_offset, symbol_name)`
    pub reloc_calls: Vec<(usize, String)>,
    /// v0.3: `.rodata` RIP-relative disp32 relocation entries `(text_offset, rodata_id)`
    pub reloc_rodata: Vec<(usize, u32)>,
    /// v0.3: `.bss` RIP-relative disp32 relocation entries `(text_offset, bss_off)`
    pub reloc_bss: Vec<(usize, u32)>,
}

/// True iff `ty` is passed/returned via internal aggregate stack memory (`Struct` or payload-bearing `Enum`).
fn is_agg_ty(ty: &MirType, module: &MirModule) -> bool {
    match ty {
        MirType::Struct(_) => true,
        MirType::Enum(en) => module.enums.get(en).map(|e| e.max_payload_slots > 0).unwrap_or(false),
        _ => false,
    }
}

/// Exact byte size (multiple of 8) of a MIR value when stored in an aggregate slot.
fn ty_agg_bytes(ty: &MirType, module: &MirModule) -> usize {
    match ty {
        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => 16,
        MirType::Simd(_) => 64,
        MirType::Struct(sn) => {
            if let Some(sl) = module.struct_layouts.get(sn) {
                let sum: usize = sl.fields.iter().map(|(_, ft)| ty_agg_bytes(ft, module)).sum();
                sum.max(8)
            } else {
                8
            }
        }
        MirType::Enum(en) => {
            if let Some(el) = module.enums.get(en) {
                if el.max_payload_slots == 0 {
                    8
                } else {
                    let stride = enum_slot_stride(el, module);
                    (1 + el.max_payload_slots) * stride
                }
            } else {
                8
            }
        }
        _ => 8,
    }
}

/// Uniform byte stride per slot (`0 = tag`, `1..=max_payload_slots = payload`) for a payload enum.
fn enum_slot_stride(el: &MirEnumLayout, module: &MirModule) -> usize {
    let mut max_b = 8usize;
    for v in &el.variants {
        for pt in &v.payload_tys {
            max_b = max_b.max(ty_agg_bytes(pt, module));
        }
    }
    max_b
}

/// Byte offset of `field_idx` inside an aggregate `agg_ty` (`Struct` or payload `Enum`).
fn agg_field_byte_offset(agg_ty: &MirType, field_idx: usize, module: &MirModule) -> Result<usize, String> {
    match agg_ty {
        MirType::Struct(sn) => {
            let sl = module
                .struct_layouts
                .get(sn)
                .ok_or_else(|| format!("unknown struct layout '{}'", sn))?;
            if field_idx >= sl.fields.len() {
                return Err(format!("struct '{}' field_idx {} OOB", sn, field_idx));
            }
            let mut off = 0usize;
            for (_, ft) in sl.fields.iter().take(field_idx) {
                off += ty_agg_bytes(ft, module);
            }
            Ok(off)
        }
        MirType::Enum(en) => {
            let el = module
                .enums
                .get(en)
                .ok_or_else(|| format!("unknown enum layout '{}'", en))?;
            if el.max_payload_slots == 0 {
                return Err(format!("AggregateGet/Make on unit enum '{}'", en));
            }
            let stride = enum_slot_stride(el, module);
            Ok(field_idx * stride)
        }
        other => Err(format!("aggregate op on non-aggregate type {:?}", other)),
    }
}

pub fn compile_module_x86(module: &MirModule, cpu: CpuTarget, opt: OptLevel) -> Result<CompiledModule, String> {
    // Pack `.rodata` blobs 16-byte aligned with exact deterministic offsets
    let mut rodata = Vec::new();
    let mut rodata_offsets = Vec::with_capacity(module.rodata.len());
    for blob in &module.rodata {
        while rodata.len() % 16 != 0 {
            rodata.push(0);
        }
        rodata_offsets.push(rodata.len());
        rodata.extend_from_slice(blob);
    }

    let mut asm = X86Asm::new();
    let mut fn_labels: HashMap<String, usize> = HashMap::new();
    let mut fn_spans: Vec<(usize, usize)> = Vec::with_capacity(module.funcs.len());
    for f in &module.funcs {
        if fn_labels.contains_key(&f.name) {
            return Err(format!("F03: duplicate function symbol '{}' in MIR module", f.name));
        }
        fn_labels.insert(f.name.clone(), asm.new_label());
    }

    let mut meta: Vec<(String, String, bool, usize)> = Vec::with_capacity(module.funcs.len());
    let mut main_idx: Option<usize> = None;

    for (fi, f) in module.funcs.iter().enumerate() {
        asm.align16_anchor();
        let lbl = fn_labels[&f.name];
        asm.bind_label(lbl);

        let (used_avx, vectorized_loops) = lower_fn(&mut asm, f, module, &fn_labels, cpu, opt)?;
        let end_lbl = asm.new_label();
        asm.bind_label(end_lbl);
        fn_spans.push((lbl, end_lbl));
        if f.name == "main" {
            main_idx = Some(fi);
        }
        let export_sym = f.export_sym.clone().unwrap_or_else(|| f.name.clone());
        meta.push((f.name.clone(), export_sym, used_avx, vectorized_loops));
    }

    let lbl_offs = asm.finalize_relaxed()?;
    let mut infos = Vec::with_capacity(meta.len());
    let mut main_offset = None;
    for (fi, (name, export_sym, used_avx, vectorized_loops)) in meta.into_iter().enumerate() {
        let (sl, el) = fn_spans[fi];
        let offset = lbl_offs[sl];
        let size = lbl_offs[el].saturating_sub(offset);
        if main_idx == Some(fi) {
            main_offset = Some(offset);
        }
        infos.push(CompiledFnInfo {
            name,
            export_sym,
            offset,
            size,
            used_avx,
            vectorized_loops,
        });
    }

    Ok(CompiledModule {
        code: asm.code,
        rodata,
        rodata_offsets,
        funcs: infos,
        main_offset,
        reloc_calls: asm.reloc_calls,
        reloc_rodata: asm.reloc_rodata,
        reloc_bss: asm.reloc_bss,
    })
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
    /// Caller-provided pointer slot for each `inout` aggregate (`Struct`/payload `Enum`) parameter
    inout_ptr_slot: HashMap<VReg, i32>,
    /// Hidden `sret` destination pointer slot when `is_agg_ty(&f.ret_ty)` is true
    sret_slot: Option<i32>,
    /// Scratch aggregate slot used when an aggregate-returning `Call` has `dst == None`
    sret_discard_slot: Option<i32>,
    /// Physical GPR assigned to each VReg (None = lives in stack slot)
    reg_map: Vec<Option<Reg>>,
    /// Physical XMM register (`4..=15`) assigned to scalar `F32`/`F64` VRegs
    xmm_map: Vec<Option<u8>>,
    /// Exact subset of callee-saved GPRs to save/restore in prologue & epilogue
    used_callee_saved: Vec<Reg>,
    /// Immutable constant integer value if a VReg is defined once by `ConstInt`
    const_imm: Vec<Option<u64>>,
    /// True if a 64-bit ConstInt was LICM-hoisted into a unique loop preheader (63a Cycle 3 #4!)
    hoisted_consts: Vec<bool>,
    frame_size: i32,
}

struct FnPlans {
    layout: FnLayout,
    live_out: Vec<Vec<bool>>,
    cmov_chains: HashMap<BlockId, CmovChain>,
    skip_blocks: HashSet<BlockId>,
    hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>>,
    inv_by_preheader: HashMap<BlockId, InvertedLoopInfo>,
    inv_by_latch: HashMap<BlockId, InvertedLoopInfo>,
}

impl FnLayout {
    fn compute(f: &MirFn, module: &MirModule, opt: OptLevel, has_specialized_loop: bool) -> FnPlans {
        let n = f.vreg_types.len();
        let mut cur = 40i32; // Reserve -8..-40 for callee-saved rbx, r12..r15
        let mut slot_off = vec![0i32; n];
        let mut len_slot = HashMap::new();
        let mut arena_hdr_off = HashMap::new();
        let mut inout_ptr_slot = HashMap::new();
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
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module) as i32;
                    cur = (cur + 7) & !7;
                    cur += bytes;
                    slot_off[i] = -cur;
                }
                _ => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                }
            }
        }
        // Reserve caller-pointer slot for EVERY `inout` value parameter (`Struct`, `Enum`, `Prim` scalars)
        for p in &f.params {
            if p.is_inout && is_value_inout_ty(&p.ty) {
                cur = (cur + 7) & !7;
                cur += 8;
                inout_ptr_slot.insert(p.vreg, -cur);
            }
        }
        // Reserve hidden `sret` pointer slot when function returns an aggregate
        let sret_slot = if is_agg_ty(&f.ret_ty, module) {
            cur = (cur + 7) & !7;
            cur += 8;
            Some(-cur)
        } else {
            None
        };
        // Reserve discard scratch buffer if any `Call { dst: None, ret_ty }` returns an aggregate
        let mut max_discard_agg = 0usize;
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::Call { dst: None, ret_ty, .. } = inst {
                    if is_agg_ty(ret_ty, module) {
                        max_discard_agg = max_discard_agg.max(ty_agg_bytes(ret_ty, module));
                    }
                }
            }
        }
        let sret_discard_slot = if max_discard_agg > 0 {
            cur = (cur + 7) & !7;
            cur += max_discard_agg as i32;
            Some(-cur)
        } else {
            None
        };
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
                if matches!(inst, MirInst::Call { .. } | MirInst::OsCall { .. } | MirInst::ArenaInit { .. }) {
                    has_call = true;
                }
                if let MirInst::Call { callee, args, is_extern: false, .. } = inst {
                    if let Some(cf) = module.funcs.iter().find(|mf| mf.name == *callee) {
                        for (ai, &ar) in args.iter().enumerate() {
                            if cf.params.get(ai).is_some_and(|p| p.is_inout && is_value_inout_ty(&p.ty)) {
                                def_count[ar as usize] += 1;
                                const_cand[ar as usize] = None;
                            }
                        }
                    }
                }
                if let MirInst::ConstInt { dst, val, .. } = *inst {
                    def_count[dst as usize] += 1;
                    const_cand[dst as usize] = Some(val);
                } else {
                    for_each_mir_def(inst, |d| {
                        def_count[d as usize] += 1;
                        const_cand[d as usize] = None;
                    });
                }
            }
        }
        // Propagate loop membership to blocks nested inside a loop body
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

        // Build CFG predecessor lists for strict single-preheader dominance checks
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

        // Pre-detect strict single-preheader/single-latch inverted loops & 64-bit LICM candidates
        let mut inv_by_preheader: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut inv_by_latch: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut licm_cands: Vec<(BlockId, Vec<BlockId>, VReg, u64)> = Vec::new();
        let mut no_coalesce: HashSet<VReg> = HashSet::new();
        if opt != OptLevel::O0 && !has_specialized_loop {
            for b in &f.blocks {
                for inst in &b.insts {
                    if let MirInst::LoopHint { header, iv, end, step: 1, inclusive: false, .. } = *inst {
                        no_coalesce.insert(iv);
                        no_coalesce.insert(end);
                        if !matches!(b.term, MirTerm::Goto(t) if t == header) { continue; }
                        let h_preds = &preds[header as usize];
                        if h_preds.len() != 2 { continue; }
                        let latch_bb = if h_preds[0] == b.id { h_preds[1] }
                            else if h_preds[1] == b.id { h_preds[0] }
                            else { continue; };
                        let Some(hblk) = f.blocks.get(header as usize) else { continue; };
                        let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { continue; };

                        let mut region = HashSet::new();
                        let mut work = vec![body_bb];
                        let mut has_side_exit = false;
                        let mut has_loop_call = false;
                        while let Some(cur) = work.pop() {
                            if cur == header || !region.insert(cur) { continue; }
                            let Some(cb) = f.blocks.get(cur as usize) else { has_side_exit = true; break; };
                            if cb.insts.iter().any(|i| matches!(i, MirInst::Call { .. } | MirInst::OsCall { .. })) {
                                has_loop_call = true;
                            }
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

                        if region.contains(&latch_bb) {
                            for &rbb in &region { loop_blocks.insert(rbb); }
                        }
                        if opt == OptLevel::O3 && !has_loop_call && !has_call && region.contains(&latch_bb) {
                            let mut reg_vec: Vec<BlockId> = region.iter().copied().collect();
                            reg_vec.push(b.id);
                            for &rbb in &region {
                                for ri in &f.blocks[rbb as usize].insts {
                                    if let MirInst::ConstInt { dst, ty, val } = *ri {
                                        if def_count[dst as usize] == 1
                                            && matches!(ty, PrimType::U64 | PrimType::I64)
                                            && val > i32::MAX as u64
                                        {
                                            no_coalesce.insert(dst);
                                            licm_cands.push((b.id, reg_vec.clone(), dst, val));
                                        }
                                    }
                                }
                            }
                        }

                        if has_side_exit || !region.contains(&latch_bb) { continue; }
                        if hblk.insts.len() != 1 { continue; }
                        let header_ok = matches!(
                            hblk.insts[0],
                            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
                                if dst == cond && lhs == iv && rhs == end
                        );
                        if !header_ok { continue; }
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
                        let mut iv_or_end_mutated = false;
                        for &rbb in &region {
                            let bl = &f.blocks[rbb as usize];
                            let lim = if rbb == latch_bb { bl.insts.len() - strip_tail_insts } else { bl.insts.len() };
                            for ri in &bl.insts[..lim] {
                                for_each_mir_def(ri, |d| {
                                    if d == iv || d == end { iv_or_end_mutated = true; }
                                });
                            }
                        }
                        if iv_or_end_mutated { continue; }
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

        // Pre-detect pure total `CMOV` multi-way diamond chains BEFORE linear scan
        let mut cmov_chains: HashMap<BlockId, CmovChain> = HashMap::new();
        let mut cmov_skip: HashSet<BlockId> = HashSet::new();
        for info in inv_by_preheader.values() {
            cmov_skip.insert(info.header);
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

        // Build extra pins for CMOV spans & LICM constants and invoke unified `regalloc::allocate_registers`
        let mut cmov_spans: Vec<(BlockId, Vec<BlockId>, Vec<VReg>)> = Vec::new();
        for (&start_bb, chain) in &cmov_chains {
            let mut pinned_inputs = HashSet::new();
            pinned_inputs.insert(chain.op_vreg);
            pinned_inputs.insert(chain.target_vreg);
            for arm in &chain.arms {
                let mut arm_defs = HashSet::new();
                for inst in &arm.insts {
                    for_each_mir_use(inst, |u| { if !arm_defs.contains(&u) { pinned_inputs.insert(u); } });
                    for_each_mir_def(inst, |d| { arm_defs.insert(d); });
                }
                if !arm_defs.contains(&arm.res_vreg) { pinned_inputs.insert(arm.res_vreg); }
            }
            for &pv in &pinned_inputs { no_coalesce.insert(pv); }
            cmov_spans.push((start_bb, chain.absorbed_blocks.clone(), pinned_inputs.into_iter().collect()));
        }
        let pinned_blocks: Vec<(VReg, Vec<BlockId>, u64)> = licm_cands
            .iter()
            .map(|(_, rv, dst, _)| (*dst, rv.clone(), 128u64))
            .collect();
        let pins = ExtraIntervalPins {
            pinned_blocks: &pinned_blocks,
            cmov_spans: &cmov_spans,
            no_coalesce: &no_coalesce,
            has_specialized_loop,
        };
        let alloc = allocate_registers(f, opt, &loop_blocks, &const_imm, &pins);
        let reg_map = alloc.gpr_map;
        let xmm_map = alloc.xmm_map;
        let used_callee_saved = if has_specialized_loop {
            CALLEE_SAVED_GPRS.to_vec()
        } else {
            alloc.used_callee_saved
        };

        let mut hoisted_consts = vec![false; n];
        let mut hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>> = HashMap::new();
        for (pre_bb, _, dst, val) in &licm_cands {
            if let Some(r) = reg_map[*dst as usize] {
                hoisted_consts[*dst as usize] = true;
                hoisted_at_bb.entry(*pre_bb).or_default().push((r, *val));
            }
        }

        FnPlans {
            layout: Self {
                slot_off,
                len_slot,
                arena_hdr_off,
                inout_ptr_slot,
                sret_slot,
                sret_discard_slot,
                reg_map,
                xmm_map,
                used_callee_saved,
                const_imm,
                hoisted_consts,
                frame_size,
            },
            live_out: alloc.live_out,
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

    #[inline]
    fn read_xmm(&self, asm: &mut X86Asm, vr: VReg, is_f64: bool, scratch: u8) -> u8 {
        if let Some(x) = self.xmm_map[vr as usize] {
            x
        } else {
            if is_f64 {
                asm.movsd_load(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            } else {
                asm.movss_load(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            }
            scratch
        }
    }

    #[inline]
    fn write_xmm(&self, asm: &mut X86Asm, vr: VReg, is_f64: bool, src: u8) {
        if let Some(x) = self.xmm_map[vr as usize] {
            if is_f64 { asm.movsd_rr(x, src); } else { asm.movss_rr(x, src); }
        } else if is_f64 {
            asm.movsd_store(Reg::Rbp, self.slot_off[vr as usize], src);
        } else {
            asm.movss_store(Reg::Rbp, self.slot_off[vr as usize], src);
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

#[inline]
fn inst_dst(inst: &MirInst) -> Option<VReg> {
    mir_inst_dst(inst)
}

#[inline]
fn for_each_use(inst: &MirInst, f: impl FnMut(VReg)) {
    for_each_mir_use(inst, f)
}

/// Copy `bytes` (multiple of 8) from `[src_base + src_off]` to `[dst_base + dst_off]` using `Reg::Rax`.
fn emit_memcpy_words(asm: &mut X86Asm, dst_base: Reg, dst_off: i32, src_base: Reg, src_off: i32, bytes: usize) {
    let words = bytes / 8;
    for w in 0..words {
        let d = (w as i32) * 8;
        asm.mov_load64(Reg::Rax, src_base, src_off + d);
        asm.mov_store64(dst_base, dst_off + d, Reg::Rax);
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
    let plans = FnLayout::compute(f, module, opt, has_specialized);
    let layout = plans.layout;
    let live_out = plans.live_out;
    let cmov_chains = plans.cmov_chains;
    let mut skip_blocks = plans.skip_blocks;
    let hoisted_at_bb = plans.hoisted_at_bb;
    let inv_by_preheader = plans.inv_by_preheader;
    let inv_by_latch = plans.inv_by_latch;
    let mut used_avx = false;
    let mut vectorized_loops = 0usize;

    // F06: Reject SIMD types crossing scalar SysV ABI directly (params or return)!
    if matches!(f.ret_ty, MirType::Simd(_)) {
        return Err(format!("F06: SIMD return type {:?} cannot cross scalar SysV ABI directly", f.ret_ty));
    }
    for p in &f.params {
        if matches!(p.ty, MirType::Simd(_)) {
            return Err(format!("F06: SIMD parameter '{}' ({:?}) cannot cross scalar SysV ABI directly", p.name, p.ty));
        }
    }

    // Prologue: save rbp + ONLY callee-saved GPRs actually used by this function!
    asm.push(Reg::Rbp);
    asm.mov_rr(Reg::Rbp, Reg::Rsp);
    asm.sub_ri32(Reg::Rsp, layout.frame_size);
    let cs_slot = |r: Reg| -> i32 {
        match r {
            Reg::Rbx => -8,
            Reg::R12 => -16,
            Reg::R13 => -24,
            Reg::R14 => -32,
            Reg::R15 => -40,
            _ => -8,
        }
    };
    for &r in &layout.used_callee_saved {
        asm.mov_store64(Reg::Rbp, cs_slot(r), r);
    }

    // Incoming SysV AMD64 arguments (plus hidden `sret` pointer in `rdi` when returning Struct/PayloadEnum!)
    let mut gpr_idx = 0usize;
    let mut xmm_idx = 0u8;
    let mut stack_arg_off = 16i32;

    if let Some(sret_off) = layout.sret_slot {
        asm.mov_store64(Reg::Rbp, sret_off, ARG_GPRS[0]);
        gpr_idx = 1;
    }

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

    // Spill incoming non-aggregate args into slots, and record aggregate / scalar-inout arg pointers to load right after
    let mut agg_param_ptrs: Vec<(VReg, i32, usize, Option<i32>)> = Vec::new();
    let mut scalar_inout_ptrs: Vec<(VReg, i32)> = Vec::new();
    for p in &f.params {
        if p.is_inout && is_value_inout_ty(&p.ty) && !is_agg_ty(&p.ty, module) {
            let io_off = layout.inout_ptr_slot[&p.vreg];
            spill_gpr_arg(asm, io_off, &mut gpr_idx, &mut stack_arg_off);
            scalar_inout_ptrs.push((p.vreg, io_off));
            continue;
        }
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
            t if is_agg_ty(t, module) => {
                // Aggregate param arrives as pointer in a single GPR (or stack slot)
                let bytes = ty_agg_bytes(t, module);
                let ptr_holder = if let Some(&io_off) = layout.inout_ptr_slot.get(&p.vreg) {
                    spill_gpr_arg(asm, io_off, &mut gpr_idx, &mut stack_arg_off);
                    io_off
                } else {
                    // Temporarily park incoming pointer in first 8 bytes of param's own slot, copy below!
                    let dst_off = layout.slot_off[p.vreg as usize];
                    spill_gpr_arg(asm, dst_off, &mut gpr_idx, &mut stack_arg_off);
                    dst_off
                };
                agg_param_ptrs.push((p.vreg, ptr_holder, bytes, layout.inout_ptr_slot.get(&p.vreg).copied()));
            }
            _ => {
                spill_gpr_arg(asm, layout.slot_off[p.vreg as usize], &mut gpr_idx, &mut stack_arg_off);
            }
        }
    }
    // Materialize local copies of aggregate & scalar-inout parameters from incoming caller pointers
    for (pvr, ptr_slot, bytes, _) in agg_param_ptrs {
        asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_slot);
        emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rcx, 0, bytes);
    }
    for (pvr, ptr_slot) in scalar_inout_ptrs {
        asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_slot);
        asm.mov_load64(Reg::Rax, Reg::Rcx, 0);
        asm.mov_store64(Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rax);
    }

    // Populate pinned GPRs & XMMs for parameters cleanly from their stack slots!
    for p in &f.params {
        if let Some(preg) = layout.reg_map[p.vreg as usize] {
            asm.mov_load64(preg, Reg::Rbp, layout.slot_off[p.vreg as usize]);
        }
        if let Some(xreg) = layout.xmm_map[p.vreg as usize] {
            let is_f64 = p.ty == MirType::Prim(PrimType::F64);
            if is_f64 { asm.movsd_load(xreg, Reg::Rbp, layout.slot_off[p.vreg as usize]); }
            else { asm.movss_load(xreg, Reg::Rbp, layout.slot_off[p.vreg as usize]); }
        }
        if let Some(lv) = p.len_vreg {
            if let Some(lreg) = layout.reg_map[lv as usize] {
                asm.mov_load64(lreg, Reg::Rbp, layout.slot_off[lv as usize]);
            }
        }
    }

    let bb_labels: Vec<usize> = (0..f.blocks.len()).map(|_| asm.new_label()).collect();
    let epilogue_lbl = asm.new_label();

    // Helper: thread through empty unconditional Goto trampolines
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

    // Detect Rotated Loop Latch opportunities:
    // For an inverted loop with a pure latch (`latch.insts.len() == strip_tail_insts`) and a multi-way
    // dispatch (`body_bb` ends in `Branch { then_bb, else_bb }` where `then_bb` ends in `Goto(latch)` and
    // `else_bb` is another `Branch`), rotate `[first_arm -> latch (falls into body_bb!) -> body_bb -> ...]`
    // so BOTH `first_arm` AND `latch` fall through with ZERO back-edge `jmp`!
    let mut rotated_loops: HashMap<BlockId, (BlockId /* first_arm */, BlockId /* latch */)> = HashMap::new();
    let mut rotated_latches: HashSet<BlockId> = HashSet::new();
    let mut rotated_first_arms: HashSet<BlockId> = HashSet::new();
    let mut rotated_body_align: HashSet<BlockId> = HashSet::new();
    for (&pre_bb, inv) in &inv_by_preheader {
        let latch = inv._latch_bb;
        if latch == inv.body_bb { continue; }
        let pure_latch = f.blocks[latch as usize].insts.len() == inv.strip_tail_insts;
        if !pure_latch { continue; }
        if let MirTerm::Branch { then_bb, else_bb, .. } = f.blocks[inv.body_bb as usize].term {
            let tb = thread_target(then_bb);
            let eb = thread_target(else_bb);
            let then_to_latch = matches!(f.blocks.get(tb as usize).map(|b| &b.term), Some(MirTerm::Goto(t)) if thread_target(*t) == latch);
            let else_is_branch = matches!(f.blocks.get(eb as usize).map(|b| &b.term), Some(MirTerm::Branch { .. }));
            if then_to_latch && else_is_branch && tb != inv.body_bb && tb != latch {
                rotated_loops.insert(pre_bb, (tb, latch));
                rotated_latches.insert(latch);
                rotated_first_arms.insert(tb);
                rotated_body_align.insert(tb);
            }
        }
    }

    // Build compact hot-loop-first block emission order with rotated loop latches!
    let mut block_order: Vec<BlockId> = Vec::with_capacity(f.blocks.len());
    let mut visited: Vec<bool> = vec![false; f.blocks.len()];
    let mut deferred_latches: Vec<BlockId> = Vec::new();
    let mut deferred_exits: Vec<BlockId> = Vec::new();
    let mut deferred_arms: Vec<BlockId> = Vec::new();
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
        } else if let Some(ar) = deferred_arms.pop() {
            ar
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
            if let Some(&(first_arm, latch)) = rotated_loops.get(&b) {
                // Emit order: preheader -> first_arm -> latch -> body_bb -> dispatch -> out-of-line arms -> exit!
                is_deferred[latch as usize] = false;
                stack.push(inv.body_bb);
                stack.push(latch);
                stack.push(first_arm);
            } else {
                if inv._latch_bb != inv.body_bb { deferred_latches.push(inv._latch_bb); }
                stack.push(inv.body_bb);
            }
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
                let else_is_chain = (eb as usize) < f.blocks.len() && matches!(f.blocks[eb as usize].term, MirTerm::Branch { .. });
                let then_goes_rot_latch = matches!(
                    f.blocks.get(tb as usize).map(|x| &x.term),
                    Some(MirTerm::Goto(t)) if rotated_latches.contains(&thread_target(*t))
                );
                if else_is_chain {
                    // Keep `else if` dispatch chain contiguous; push out-of-line arms after fallthrough arm!
                    if (tb as usize) < f.blocks.len() && !visited[tb as usize] && !is_deferred[tb as usize] {
                        if then_goes_rot_latch { deferred_arms.push(tb); } else { stack.push(tb); }
                    }
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                } else if then_goes_rot_latch && !rotated_first_arms.contains(&tb) {
                    // On the final `if (op == 2) arm2 else arm3` inside a rotated loop:
                    // Keep `arm3` fallthrough right after dispatch, and emit `arm2` out-of-line!
                    if (tb as usize) < f.blocks.len() && !visited[tb as usize] && !is_deferred[tb as usize] {
                        deferred_arms.push(tb);
                    }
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
        let is_rotated_body = inv_by_preheader
            .values()
            .any(|info| info.body_bb == bid && rotated_loops.contains_key(&info._preheader));
        let is_out_of_line_rot_arm = !rotated_first_arms.contains(&bid)
            && !is_rotated_body
            && !rotated_latches.contains(&bid)
            && matches!(blk.term, MirTerm::Goto(t) if rotated_latches.contains(&thread_target(t)))
            && ord_idx > 0
            && !matches!(f.blocks[block_order[ord_idx - 1] as usize].term, MirTerm::Branch { .. });
        if rotated_body_align.contains(&bid)
            || is_rotated_body
            || is_out_of_line_rot_arm
            || (!rotated_loops.values().any(|&(_, l)| l == bid)
                && inv_by_preheader.values().any(|info| info.body_bb == bid && !rotated_loops.contains_key(&info._preheader)))
        {
            asm.align16_anchor();
        }
        asm.bind_label(bb_labels[bi]);

        if let Some(vinfo) = vec_loop_headers.get(&bid) {
            emit_vectorized_f32_loop(asm, f, &layout, vinfo, cpu, &bb_labels)?;
            used_avx = true;
            vectorized_loops += 1;
            continue;
        }

        if let Some(cinfo) = crc_loop_headers.get(&bid) {
            emit_crc_fast_loop_wrapper(asm, &layout, cinfo, cpu, &bb_labels);
            if cpu == CpuTarget::Avx512 {
                used_avx = true;
            }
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

        // Inverted loop latch (supports BOTH fall-through rotated latch AND bottom-tested latch!)
        if let Some(inv) = inv_by_latch.get(&bid) {
            let lim = blk.insts.len().saturating_sub(inv.strip_tail_insts);
            for inst in &blk.insts[..lim] {
                lower_inst(asm, inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
            }
            if next_bid == Some(inv.body_bb) {
                // Rotated latch immediately preceding `body_bb`: `add iv, 1; cmp iv, end; jae exit` (falls into body!)
                if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                    asm.add_ri32(iv_reg, 1);
                    let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                    asm.cmp_rr(iv_reg, end_r);
                    asm.jcc(Cond::Ae, bb_labels[inv.exit_bb as usize]);
                } else {
                    let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                    asm.add_ri32(iv_r, 1);
                    layout.write_gpr(asm, inv.iv, iv_r);
                    let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                    asm.cmp_rr(iv_r, end_r);
                    asm.jcc(Cond::Ae, bb_labels[inv.exit_bb as usize]);
                }
            } else {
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
        let is_elided_const = |inst: &MirInst| -> bool {
            if let MirInst::ConstInt { dst, .. } = *inst {
                layout.hoisted_consts[dst as usize]
                    || (layout.const_imm[dst as usize].is_some() && layout.reg_map[dst as usize].is_none())
            } else {
                false
            }
        };
        let mut ii = 0usize;
        while ii < inst_limit {
            if is_elided_const(&blk.insts[ii]) {
                ii += 1;
                continue;
            }
            // Collect up to 5 next non-elided instruction indices for clean multi-op peepholes!
            let mut next_ops_idx = [0usize; 5];
            let mut n_non = 0usize;
            let mut scan = ii;
            while scan < inst_limit && n_non < 5 {
                if !is_elided_const(&blk.insts[scan]) {
                    next_ops_idx[n_non] = scan;
                    n_non += 1;
                }
                scan += 1;
            }
            // Peephole B (5-op shift-xor-mix): `t1 = x << c1; t2 = x >> c2; t3 = t1 ^ t2; t4 = t3 ^ v; x = t4`
            // Emits `mov rax, x; shl rax, c1; shr x, c2; xor x, v; xor x, rax` (0 extra regs, 5 insns!)
            if opt != OptLevel::O0 && n_non >= 5 {
                if let (
                    MirInst::Binary { dst: t1, op: op1 @ (BinOp::Shl | BinOp::Shr), lhs: x1, rhs: c1, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t2, op: op2 @ (BinOp::Shl | BinOp::Shr), lhs: x2, rhs: c2, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t3, op: BinOp::BitXor, lhs: a3, rhs: b3, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t4, op: BinOp::BitXor, lhs: a4, rhs: b4, ty: PrimType::U64, .. },
                    MirInst::Copy { dst: x_dst, src: s4, .. },
                ) = (
                    &blk.insts[next_ops_idx[0]],
                    &blk.insts[next_ops_idx[1]],
                    &blk.insts[next_ops_idx[2]],
                    &blk.insts[next_ops_idx[3]],
                    &blk.insts[next_ops_idx[4]],
                ) {
                    let xor1_match = (*a3 == *t1 && *b3 == *t2) || (*a3 == *t2 && *b3 == *t1);
                    let other_v = if *a4 == *t3 { Some(*b4) } else if *b4 == *t3 { Some(*a4) } else { None };
                    if *x1 == *x_dst
                        && *x2 == *x_dst
                        && *s4 == *t4
                        && xor1_match
                        && other_v.is_some_and(|ov| ov != *x_dst)
                        && vreg_uses_all[*t1 as usize] == 1
                        && vreg_uses_all[*t2 as usize] == 1
                        && vreg_uses_all[*t3 as usize] == 1
                        && vreg_uses_all[*t4 as usize] == 1
                    {
                        if let (Some(sh1), Some(sh2), Some(xr), Some(ov)) = (
                            layout.const_imm[*c1 as usize],
                            layout.const_imm[*c2 as usize],
                            layout.reg_map[*x_dst as usize],
                            other_v,
                        ) {
                            let vr = layout.read_gpr(asm, ov, Reg::Rcx);
                            if vr != xr {
                                asm.mov_rr(Reg::Rax, xr);
                                asm.shift_imm(if *op1 == BinOp::Shl { 4 } else { 5 }, Reg::Rax, (sh1 & 63) as u8, true);
                                asm.shift_imm(if *op2 == BinOp::Shl { 4 } else { 5 }, xr, (sh2 & 63) as u8, true);
                                asm.xor_rr(xr, vr);
                                asm.xor_rr(xr, Reg::Rax);
                                ii = next_ops_idx[4] + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            // Peephole A (2-op dead-operand in-place chain): `t = a *% b; t2 = x ^ t; x = t2` when `a` is dead in this block!
            if opt != OptLevel::O0 && n_non >= 3 {
                if let (
                    MirInst::Binary { dst: t1, op: op1 @ (BinOp::Mul | BinOp::MulWrap | BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::BitXor), lhs: a1, rhs: b1, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t2, op: op2 @ (BinOp::Add | BinOp::AddWrap | BinOp::BitXor | BinOp::BitOr | BinOp::BitAnd), lhs: a2, rhs: b2, ty: PrimType::U64, .. },
                    MirInst::Copy { dst: x_dst, src: s2, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]], &blk.insts[next_ops_idx[2]])
                {
                    let uses_x_t1 = (*a2 == *x_dst && *b2 == *t1) || (*b2 == *x_dst && *a2 == *t1);
                    if *s2 == *t2
                        && uses_x_t1
                        && *a1 != *x_dst
                        && *a1 != *b1
                        && vreg_uses_all[*t1 as usize] == 1
                        && vreg_uses_all[*t2 as usize] == 1
                        && !live_out.get(bi).and_then(|v| v.get(*a1 as usize)).copied().unwrap_or(true)
                    {
                        let mut a1_used_later = false;
                        for rest in &blk.insts[next_ops_idx[2] + 1..] {
                            for_each_use(rest, |u| if u == *a1 { a1_used_later = true; });
                        }
                        if let MirTerm::Branch { cond, .. } = blk.term { if cond == *a1 { a1_used_later = true; } }
                        if let MirTerm::Return(Some(r)) = blk.term { if r == *a1 { a1_used_later = true; } }
                        if !a1_used_later {
                            if let (Some(ar), Some(xr)) = (layout.reg_map[*a1 as usize], layout.reg_map[*x_dst as usize]) {
                                let br = layout.read_gpr(asm, *b1, Reg::Rcx);
                                if ar != xr && ar != br {
                                    match op1 {
                                        BinOp::Mul | BinOp::MulWrap => asm.imul_rr(ar, br, true),
                                        BinOp::Add | BinOp::AddWrap => asm.add_rr(ar, br),
                                        BinOp::Sub | BinOp::SubWrap => asm.sub_rr(ar, br),
                                        BinOp::BitXor => asm.xor_rr(ar, br),
                                        _ => unreachable!(),
                                    }
                                    match op2 {
                                        BinOp::Add | BinOp::AddWrap => asm.add_rr(xr, ar),
                                        BinOp::BitXor => asm.xor_rr(xr, ar),
                                        BinOp::BitOr => asm.or_rr(xr, ar),
                                        BinOp::BitAnd => asm.and_rr(xr, ar),
                                        _ => unreachable!(),
                                    }
                                    ii = next_ops_idx[2] + 1;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            // In-place `Binary(dst=t); Copy(dst=x, src=t)` peephole for non-CMOV blocks
            if n_non >= 2 {
                if let (
                    MirInst::Binary { dst: t, op, lhs, rhs, ty, no_overflow_proven },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && ty.is_int()
                        && vreg_uses_all[*t as usize] == 1
                        && matches!(f.vreg_types[*x as usize], MirType::Prim(_))
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let is_comm = matches!(op, BinOp::Add | BinOp::AddWrap | BinOp::Mul | BinOp::MulWrap | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor);
                        let (fl, fr) = if *rhs == *x && is_comm { (*rhs, *lhs) } else { (*lhs, *rhs) };
                        if fr != *x {
                            let fused_inst = MirInst::Binary {
                                dst: *x, op: *op, lhs: fl, rhs: fr, ty: *ty,
                                no_overflow_proven: *no_overflow_proven,
                            };
                            lower_inst(asm, &fused_inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
                            ii = next_ops_idx[1] + 1;
                            continue;
                        }
                    }
                }
                if let (
                    MirInst::BitRot { dst: t, val, count, is_left, is_u64 },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && matches!(f.vreg_types[*x as usize], MirType::Prim(_))
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::BitRot {
                            dst: *x, val: *val, count: *count, is_left: *is_left, is_u64: *is_u64,
                        };
                        lower_inst(asm, &fused_inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
                        ii = next_ops_idx[1] + 1;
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
                if imm == 0 && matches!(op, BinOp::Eq | BinOp::Ne) {
                    if w64 { asm.test_rr(lreg, lreg); } else { asm.test_rr32(lreg, lreg); }
                } else {
                    asm.cmp_ri32_w(lreg, imm, w64);
                }
            } else {
                let rreg = layout.read_gpr(asm, rhs, Reg::Rcx);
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
                if next_bid == Some(t) {
                    // Fall straight through (e.g. rotated `first_arm` -> `latch` -> `body_bb`!)
                } else if rotated_latches.contains(&t) && ord_idx > 0 && block_order.get(ord_idx - 1).map(|&p| {
                    matches!(f.blocks[p as usize].term, MirTerm::Branch { .. })
                }).unwrap_or(false) {
                    // Fallthrough arm immediately after dispatch chain: inline backedge `jb body_bb` (1 taken branch!)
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
                } else if rotated_latches.contains(&t) {
                    // Out-of-line arm jumps via compact 2-byte `jmp latch` (falls straight into `body_bb`!)
                    asm.jmp(bb_labels[t as usize]);
                } else {
                    // Non-rotated inverted loop: tail-duplicate pure empty latch to save 1 taken branch/iter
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
                            let is_f64 = f.ret_ty == MirType::Prim(PrimType::F64);
                            let x = layout.read_xmm(asm, *rv, is_f64, 0);
                            if x != 0 {
                                if is_f64 { asm.movsd_rr(0, x); } else { asm.movss_rr(0, x); }
                            }
                        }
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                            if let Some(&loff) = layout.len_slot.get(rv) {
                                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                            }
                        }
                        t if is_agg_ty(t, module) => {
                            if let Some(sret_off) = layout.sret_slot {
                                let bytes = ty_agg_bytes(t, module);
                                asm.mov_load64(Reg::Rcx, Reg::Rbp, sret_off);
                                emit_memcpy_words(asm, Reg::Rcx, 0, Reg::Rbp, layout.slot_off[*rv as usize], bytes);
                                asm.mov_rr(Reg::Rax, Reg::Rcx);
                            }
                        }
                        _ => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                        }
                    }
                }
                if next_bid.is_some() {
                    asm.jmp(epilogue_lbl);
                }
            }
            MirTerm::Trap(_) => asm.ud2(),
        }
    }

    asm.bind_label(epilogue_lbl);
    if used_avx { asm.vzeroupper(); }
    for &r in &layout.used_callee_saved {
        asm.mov_load64(r, Reg::Rbp, cs_slot(r));
    }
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
        MirInst::ConstFloat { dst, ty, bits } => {
            let is_f64 = *ty == PrimType::F64;
            asm.mov_ri64(Reg::Rax, *bits);
            if let Some(x) = layout.xmm_map[*dst as usize] {
                if is_f64 { asm.movq_x_r(x, Reg::Rax); } else { asm.movd_x_r(x, Reg::Rax); }
            } else {
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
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
                MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                    let is_f64 = *ty == MirType::Prim(PrimType::F64);
                    let sx = layout.read_xmm(asm, *src, is_f64, 0);
                    layout.write_xmm(asm, *dst, is_f64, sx);
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                    if let (Some(&sl), Some(&dl)) = (layout.len_slot.get(src), layout.len_slot.get(dst)) {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, sl);
                        asm.mov_store64(Reg::Rbp, dl, Reg::Rax);
                    }
                }
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module);
                    emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rbp, layout.slot_off[*src as usize], bytes);
                }
                _ => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                }
            }
        }
        MirInst::Unary { dst, op, src, ty } => {
            if matches!(ty, PrimType::F32 | PrimType::F64) {
                let is_f64 = *ty == PrimType::F64;
                let sx = layout.read_xmm(asm, *src, is_f64, 0);
                if is_f64 {
                    asm.movq_r_x(Reg::Rax, sx);
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                    asm.movq_x_r(0, Reg::Rax);
                } else {
                    asm.movd_r_x(Reg::Rax, sx);
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                    asm.movd_x_r(0, Reg::Rax);
                }
                layout.write_xmm(asm, *dst, is_f64, 0);
                return Ok(());
            }
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            asm.mov_rr(Reg::Rax, s);
            match (op, ty) {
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
                let lx = layout.read_xmm(asm, *lhs, is_f64, 0);
                let rx = layout.read_xmm(asm, *rhs, is_f64, 1);
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    if is_f64 { asm.ucomisd(lx, rx); } else { asm.ucomiss(lx, rx); }
                    match op {
                        BinOp::Eq => {
                            asm.setcc(Cond::E, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Ne => {
                            asm.setcc(Cond::Ne, Reg::Rax);
                            asm.setcc(Cond::P, Reg::Rcx);
                            asm.or_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Lt => {
                            asm.setcc(Cond::B, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Le => {
                            asm.setcc(Cond::Be, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Gt => {
                            asm.setcc(Cond::A, Reg::Rax);
                        }
                        _ => {
                            asm.setcc(Cond::Ae, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                    }
                    layout.write_gpr(asm, *dst, Reg::Rax);
                    return Ok(());
                }
                let tx = match layout.xmm_map[*dst as usize] {
                    Some(dx) if dx != rx => dx,
                    _ => 0,
                };
                if tx != lx {
                    if is_f64 { asm.movsd_rr(tx, lx); } else { asm.movss_rr(tx, lx); }
                }
                match op {
                    BinOp::Add | BinOp::AddWrap => if is_f64 { asm.addsd(tx, rx); } else { asm.addss(tx, rx); },
                    BinOp::Sub | BinOp::SubWrap => if is_f64 { asm.subsd(tx, rx); } else { asm.subss(tx, rx); },
                    BinOp::Mul | BinOp::MulWrap => if is_f64 { asm.mulsd(tx, rx); } else { asm.mulss(tx, rx); },
                    BinOp::Div => if is_f64 { asm.divsd(tx, rx); } else { asm.divss(tx, rx); },
                    _ => return Err(format!("F24: unsupported FP binary op {:?}", op)),
                }
                layout.write_xmm(asm, *dst, is_f64, tx);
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
            if matches!(from, PrimType::F32 | PrimType::F64) {
                let is_f64 = *from == PrimType::F64;
                let sx = layout.read_xmm(asm, *src, is_f64, 0);
                if is_f64 { asm.movq_r_x(Reg::Rax, sx); } else { asm.movd_r_x(Reg::Rax, sx); }
            } else {
                let s = layout.read_gpr(asm, *src, Reg::Rax);
                asm.mov_rr(Reg::Rax, s);
            }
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
            if matches!(to, PrimType::F32 | PrimType::F64) {
                let is_f64 = *to == PrimType::F64;
                if is_f64 { asm.movq_x_r(0, Reg::Rax); } else { asm.movd_x_r(0, Reg::Rax); }
                layout.write_xmm(asm, *dst, is_f64, 0);
            } else {
                layout.write_gpr(asm, *dst, Reg::Rax);
            }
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
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movss_load_sib(x, breg, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, ireg, eb as u8, eb);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movsd_load_sib(x, breg, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, ireg, eb as u8, eb);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                asm.mov_load_sib(target, breg, ireg, eb as u8, eb);
                if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
            }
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
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movss_store_sib(breg, ireg, x);
                    return Ok(());
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movsd_store_sib(breg, ireg, x);
                    return Ok(());
                }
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
            let sx = layout.read_xmm(asm, *scalar, false, 0);
            if use_zmm {
                asm.vbroadcastss_zmm(0, sx);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vbroadcastss_ymm(0, sx);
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
            layout.write_xmm(asm, *dst, false, 1);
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
            if matches!(ret_ty, MirType::Simd(_)) {
                return Err(format!("F06: SIMD call return type {:?} from '{}' unsupported across scalar SysV ABI", ret_ty, callee));
            }
            let agg_ret = is_agg_ty(ret_ty, module);
            if *is_extern && agg_ret {
                return Err(format!("E_EXTERN_ABI_UNSUPPORTED: extern '{}' cannot return aggregate {:?}", callee, ret_ty));
            }
            // Full SysV AMD64 + internal aggregate (`sret` ptr / ptr-arg) marshaling with cycle-breaking parallel moves!
            enum ArgSrc {
                GprVReg(VReg),
                StackSlot(i32),
                RbpLea(i32),
            }
            let mut gpr_regs_plan: Vec<(usize, ArgSrc)> = Vec::new();
            let mut xmm_regs_plan: Vec<(u8, VReg, bool)> = Vec::new();
            let mut stack_plan: Vec<ArgSrc> = Vec::new();
            let mut scalar_inout_args: Vec<(VReg, MirType)> = Vec::new();
            let mut gpr = 0usize;
            let mut xmm = 0u8;

            let callee_fn = if !*is_extern {
                module.funcs.iter().find(|cf| cf.name == *callee)
            } else {
                None
            };

            if agg_ret {
                let sret_off = match dst {
                    Some(d) => layout.slot_off[*d as usize],
                    None => layout.sret_discard_slot.ok_or_else(|| "missing sret_discard_slot".to_string())?,
                };
                gpr_regs_plan.push((0, ArgSrc::RbpLea(sret_off)));
                gpr = 1;
            }

            for (ai, &ar) in args.iter().enumerate() {
                let arg_ty = &f.vreg_types[ar as usize];
                let is_scalar_inout = callee_fn
                    .and_then(|cf| cf.params.get(ai))
                    .is_some_and(|p| p.is_inout && is_value_inout_ty(&p.ty) && !is_agg_ty(&p.ty, module));
                if is_scalar_inout {
                    scalar_inout_args.push((ar, arg_ty.clone()));
                    let off = layout.slot_off[ar as usize];
                    if gpr < ARG_GPRS.len() {
                        gpr_regs_plan.push((gpr, ArgSrc::RbpLea(off)));
                        gpr += 1;
                    } else {
                        stack_plan.push(ArgSrc::RbpLea(off));
                    }
                    continue;
                }
                match arg_ty {
                    MirType::Simd(st) => {
                        return Err(format!("F06: SIMD call argument {:?} to '{}' unsupported across scalar SysV ABI", st, callee));
                    }
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        let is_f64 = f.vreg_types[ar as usize] == MirType::Prim(PrimType::F64);
                        if xmm < 8 {
                            xmm_regs_plan.push((xmm, ar, is_f64));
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
                    t if is_agg_ty(t, module) => {
                        if *is_extern {
                            return Err(format!("E_EXTERN_ABI_UNSUPPORTED: extern '{}' cannot take aggregate arg {:?}", callee, t));
                        }
                        let off = layout.slot_off[ar as usize];
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::RbpLea(off)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::RbpLea(off));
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
            // v0.4 (Issue #2): Flush any scalar/unit-enum inout argument from its GPR/XMM/const into
            // its stack home `[rbp + slot_off[ar]]` BEFORE marshaling call arguments!
            for &(ar, ref aty) in &scalar_inout_args {
                let off = layout.slot_off[ar as usize];
                match aty {
                    MirType::Prim(PrimType::F32) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movss_store(Reg::Rbp, off, xr);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movsd_store(Reg::Rbp, off, xr);
                        }
                    }
                    _ => {
                        if let Some(gr) = layout.reg_map[ar as usize] {
                            asm.mov_store64(Reg::Rbp, off, gr);
                        } else if let Some(imm) = layout.const_imm[ar as usize] {
                            asm.mov_ri64(Reg::Rax, imm);
                            asm.mov_store64(Reg::Rbp, off, Reg::Rax);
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
                        ArgSrc::RbpLea(off) => {
                            asm.lea_disp(Reg::Rax, Reg::Rbp, off);
                            Reg::Rax
                        }
                    };
                    asm.mov_store64(Reg::Rsp, (si as i32) * 8, r);
                }
            }
            // Load XMM arguments (spill any XMM-allocated args first if >1 XMM could overlap xmm0..7)
            for &(_xr, ar, is_f64) in &xmm_regs_plan {
                if let Some(sr) = layout.xmm_map[ar as usize] {
                    if is_f64 { asm.movsd_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                    else { asm.movss_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                }
            }
            for &(xr, ar, is_f64) in &xmm_regs_plan {
                if is_f64 { asm.movsd_load(xr, Reg::Rbp, layout.slot_off[ar as usize]); }
                else { asm.movss_load(xr, Reg::Rbp, layout.slot_off[ar as usize]); }
            }
            // Step 1: Cycle-breaking parallel move for all GPR-resident arguments (`Rax` is never in `ALLOC_GPR_POOL` or `ARG_GPRS`!)
            let mut reg_moves: Vec<(Reg, Reg)> = Vec::new();
            for &(gi, ref src) in &gpr_regs_plan {
                if let ArgSrc::GprVReg(v) = *src {
                    if let Some(sr) = layout.reg_map[v as usize] {
                        reg_moves.push((ARG_GPRS[gi], sr));
                    }
                }
            }
            emit_parallel_moves(asm, &reg_moves, Reg::Rax);
            // Step 2: Load remaining stack-slot, const-imm, and `lea [rbp+off]` args cleanly into `ARG_GPRS`
            for &(gi, ref src) in &gpr_regs_plan {
                let dst_reg = ARG_GPRS[gi];
                match *src {
                    ArgSrc::GprVReg(v) => {
                        if layout.reg_map[v as usize].is_none() {
                            if let Some(imm) = layout.const_imm[v as usize] {
                                asm.mov_ri64(dst_reg, imm);
                            } else {
                                asm.mov_load64(dst_reg, Reg::Rbp, layout.slot_off[v as usize]);
                            }
                        }
                    }
                    ArgSrc::StackSlot(off) => {
                        asm.mov_load64(dst_reg, Reg::Rbp, off);
                    }
                    ArgSrc::RbpLea(off) => {
                        asm.lea_disp(dst_reg, Reg::Rbp, off);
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
            // v0.4 (Issue #2): Reload mutated scalar/unit-enum inout arguments from their stack homes!
            for &(ar, ref aty) in &scalar_inout_args {
                let off = layout.slot_off[ar as usize];
                match aty {
                    MirType::Prim(PrimType::F32) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movss_load(xr, Reg::Rbp, off);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movsd_load(xr, Reg::Rbp, off);
                        }
                    }
                    _ => {
                        if let Some(gr) = layout.reg_map[ar as usize] {
                            asm.mov_load64(gr, Reg::Rbp, off);
                        }
                    }
                }
            }
            if let Some(d) = dst {
                match ret_ty {
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        let is_f64 = *ret_ty == MirType::Prim(PrimType::F64);
                        layout.write_xmm(asm, *d, is_f64, 0);
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        layout.write_gpr(asm, *d, Reg::Rax);
                        if let Some(&loff) = layout.len_slot.get(d) {
                            asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
                        }
                    }
                    t if is_agg_ty(t, module) => {
                        // Already written directly into `[rbp + slot_off[d]]` via hidden `sret`!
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
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.lea_rip_rodata(target, *rodata_id);
            if layout.reg_map[*dst as usize].is_none() {
                layout.write_gpr(asm, *dst, target);
            }
            asm.mov_ri64(Reg::Rcx, *len);
            if let Some(&loff) = layout.len_slot.get(dst) {
                asm.mov_store64(Reg::Rbp, loff, Reg::Rcx);
            }
            layout.write_gpr(asm, *len_dst, Reg::Rcx);
        }
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SubSlice".into());
            }
            let &base_loff = layout
                .len_slot
                .get(base)
                .ok_or_else(|| format!("SubSlice missing len_slot for base v{}", base))?;
            let &dst_loff = layout
                .len_slot
                .get(dst)
                .ok_or_else(|| format!("SubSlice missing len_slot for dst v{}", dst))?;
            let eb = elem.byte_size() as u64;
            let b_r = layout.read_gpr(asm, *base, Reg::Rax);
            if b_r != Reg::Rax { asm.mov_rr(Reg::Rax, b_r); }
            let lo_r = layout.read_gpr(asm, *lo, Reg::Rcx);
            if lo_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, lo_r); }
            let hi_r = layout.read_gpr(asm, *hi, Reg::Rdx);
            if hi_r != Reg::Rdx { asm.mov_rr(Reg::Rdx, hi_r); }

            if *bounds == BoundsProof::RuntimeChecked {
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.cmp_rr(Reg::Rcx, Reg::Rdx);
                asm.jcc(Cond::A, trap); // lo > hi => trap
                asm.mov_load64(Reg::Rax, Reg::Rbp, base_loff);
                asm.cmp_rr(Reg::Rdx, Reg::Rax);
                asm.jcc(Cond::Be, ok); // hi <= base.len => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                // Reload base ptr into rax after len comparison
                let b_r2 = layout.read_gpr(asm, *base, Reg::Rax);
                if b_r2 != Reg::Rax { asm.mov_rr(Reg::Rax, b_r2); }
            }
            // sub_len = hi - lo (stored in rdx)
            asm.sub_rr(Reg::Rdx, Reg::Rcx);
            // ptr = base_ptr + lo * elem_bytes
            if eb == 4 {
                asm.shift_imm(4, Reg::Rcx, 2, true);
            } else if eb == 8 {
                asm.shift_imm(4, Reg::Rcx, 3, true);
            }
            asm.add_rr(Reg::Rax, Reg::Rcx);
            layout.write_gpr(asm, *dst, Reg::Rax);
            asm.mov_store64(Reg::Rbp, dst_loff, Reg::Rdx);
            layout.write_gpr(asm, *len_dst, Reg::Rdx);
        }
        MirInst::OsCall { dst, op, args, .. } => {
            emit_os_call(asm, layout, *op, args, *dst)?;
        }
        MirInst::AggregateMake { dst, fields, ty } => {
            let base_off = layout.slot_off[*dst as usize];
            for (idx, &fvr) in fields.iter().enumerate() {
                let f_off = base_off + agg_field_byte_offset(ty, idx, module)? as i32;
                let fty = &f.vreg_types[fvr as usize];
                match fty {
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        let pr = layout.read_gpr(asm, fvr, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, f_off, pr);
                        let &loff = layout.len_slot.get(&fvr)
                            .ok_or_else(|| format!("AggregateMake missing len_slot for v{}", fvr))?;
                        asm.mov_load64(Reg::Rcx, Reg::Rbp, loff);
                        asm.mov_store64(Reg::Rbp, f_off + 8, Reg::Rcx);
                    }
                    MirType::Prim(PrimType::F32) => {
                        let x = layout.read_xmm(asm, fvr, false, 0);
                        asm.movss_store(Reg::Rbp, f_off, x);
                    }
                    MirType::Prim(PrimType::F64) => {
                        let x = layout.read_xmm(asm, fvr, true, 0);
                        asm.movsd_store(Reg::Rbp, f_off, x);
                    }
                    t if is_agg_ty(t, module) => {
                        let bytes = ty_agg_bytes(t, module);
                        emit_memcpy_words(asm, Reg::Rbp, f_off, Reg::Rbp, layout.slot_off[fvr as usize], bytes);
                    }
                    _ => {
                        let sr = layout.read_gpr(asm, fvr, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, f_off, sr);
                    }
                }
            }
        }
        MirInst::AggregateGet { dst, agg, field_idx, ty } => {
            let agg_ty = &f.vreg_types[*agg as usize];
            let f_off = layout.slot_off[*agg as usize] + agg_field_byte_offset(agg_ty, *field_idx as usize, module)? as i32;
            match ty {
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, f_off);
                    layout.write_gpr(asm, *dst, Reg::Rax);
                    if let Some(&dloff) = layout.len_slot.get(dst) {
                        asm.mov_load64(Reg::Rcx, Reg::Rbp, f_off + 8);
                        asm.mov_store64(Reg::Rbp, dloff, Reg::Rcx);
                    }
                }
                MirType::Prim(PrimType::F32) => {
                    asm.movss_load(0, Reg::Rbp, f_off);
                    layout.write_xmm(asm, *dst, false, 0);
                }
                MirType::Prim(PrimType::F64) => {
                    asm.movsd_load(0, Reg::Rbp, f_off);
                    layout.write_xmm(asm, *dst, true, 0);
                }
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module);
                    emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rbp, f_off, bytes);
                }
                _ => {
                    let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                    asm.mov_load64(target, Reg::Rbp, f_off);
                    if layout.reg_map[*dst as usize].is_none() {
                        layout.write_gpr(asm, *dst, target);
                    }
                }
            }
        }
        MirInst::InoutWriteBack { param, val, ty } => {
            if is_agg_ty(ty, module) {
                let bytes = ty_agg_bytes(ty, module);
                // Update local param copy AND write back directly through caller's inout pointer!
                emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*param as usize], Reg::Rbp, layout.slot_off[*val as usize], bytes);
                if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                    asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                    emit_memcpy_words(asm, Reg::Rcx, 0, Reg::Rbp, layout.slot_off[*val as usize], bytes);
                }
            } else {
                // v0.4 (Issue #2): Scalar (`Prim`) or unit `Enum` inout write-back!
                match ty {
                    MirType::Prim(PrimType::F32) => {
                        let x = layout.read_xmm(asm, *val, false, 0);
                        asm.movss_store(Reg::Rbp, layout.slot_off[*param as usize], x);
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            asm.movss_store(Reg::Rcx, 0, x);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        let x = layout.read_xmm(asm, *val, true, 0);
                        asm.movsd_store(Reg::Rbp, layout.slot_off[*param as usize], x);
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            asm.movsd_store(Reg::Rcx, 0, x);
                        }
                    }
                    _ => {
                        let r = layout.read_gpr(asm, *val, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*param as usize], r);
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            asm.mov_store64(Reg::Rcx, 0, r);
                        }
                    }
                }
            }
        }
        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteLoadLe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteLoadLe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteLoadLe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_dst = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*dst as usize] != MirType::Prim(expected_dst) {
                return Err(format!("F06: ByteLoadLe width {} dst must be {:?}, got {:?}", width, expected_dst, f.vreg_types[*dst as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
            if *bounds != BoundsProof::StaticProven {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteLoadLe".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                // Wrap-safe bounds check: NEVER `add off, width`!
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(oreg, Reg::Rdx);
                asm.jcc(Cond::A, trap); // off > len => trap
                asm.sub_rr(Reg::Rdx, oreg); // rdx = len - off >= 0
                asm.cmp_ri32(Reg::Rdx, *width as i32);
                asm.jcc(Cond::Ae, ok); // len - off >= width => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
            match *width {
                2 => asm.movzx_load16_sib(target, breg, oreg),
                4 => asm.mov_load_sib(target, breg, oreg, 1, 4),
                8 => asm.mov_load_sib(target, breg, oreg, 1, 8),
                _ => unreachable!(),
            }
            if layout.reg_map[*dst as usize].is_none() {
                layout.write_gpr(asm, *dst, target);
            }
        }
        MirInst::ByteStoreLe { base, byte_off, val, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteStoreLe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteStoreLe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteStoreLe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_val = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*val as usize] != MirType::Prim(expected_val) {
                return Err(format!("F06: ByteStoreLe width {} val must be {:?}, got {:?}", width, expected_val, f.vreg_types[*val as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
            if *bounds != BoundsProof::StaticProven {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteStoreLe".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                // Wrap-safe bounds check: NEVER `add off, width`!
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(oreg, Reg::Rdx);
                asm.jcc(Cond::A, trap); // off > len => trap
                asm.sub_rr(Reg::Rdx, oreg); // rdx = len - off >= 0
                asm.cmp_ri32(Reg::Rdx, *width as i32);
                asm.jcc(Cond::Ae, ok); // len - off >= width => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
            match *width {
                2 => asm.mov_store16_sib(breg, oreg, vreg),
                4 => asm.mov_store_sib(breg, oreg, 1, vreg, 4),
                8 => asm.mov_store_sib(breg, oreg, 1, vreg, 8),
                _ => unreachable!(),
            }
        }
        MirInst::BitRot { dst, val, count, is_left, is_u64 } => {
            let vreg = layout.read_gpr(asm, *val, Reg::Rax);
            let dreg_opt = layout.reg_map[*dst as usize];
            if let Some(cv) = layout.const_imm[*count as usize] {
                let sh = (cv & if *is_u64 { 63 } else { 31 }) as u8;
                let target = dreg_opt.unwrap_or(Reg::Rax);
                if *is_u64 {
                    asm.mov_rr(target, vreg);
                } else if sh == 0 || target != vreg {
                    asm.mov_rr32(target, vreg);
                }
                if sh != 0 {
                    if *is_left {
                        asm.rol_imm(target, sh, *is_u64);
                    } else {
                        asm.ror_imm(target, sh, *is_u64);
                    }
                }
                if dreg_opt.is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            } else {
                // Runtime rotate count: safely handle `dst == count` aliasing and guarantee 32-bit zero-extension!
                let creg = layout.read_gpr(asm, *count, Reg::Rcx);
                let target = match dreg_opt {
                    Some(d) if d != creg => d,
                    _ => Reg::Rax,
                };
                asm.mov_rr(Reg::Rcx, creg);
                if *is_u64 {
                    asm.mov_rr(target, vreg);
                } else {
                    asm.mov_rr32(target, vreg);
                }
                if *is_left {
                    asm.rol_cl(target, *is_u64);
                } else {
                    asm.ror_cl(target, *is_u64);
                }
                layout.write_gpr(asm, *dst, target);
            }
        }
        MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

/// Emit freestanding Linux x86-64 syscalls for `MirInst::OsCall` (zero libc!).
/// Preserves all callee-saved registers (`rbx, rbp, r12..r15, rsp`) and maintains 16B stack alignment.
fn emit_os_call(
    asm: &mut X86Asm,
    layout: &FnLayout,
    op: OsOp,
    args: &[VReg],
    dst: Option<VReg>,
) -> Result<(), String> {
    const EINVAL: u64 = (-22i64) as u64;
    const AT_FDCWD: u64 = (-100i64) as u64;
    const EINTR: i32 = -4;

    match op {
        OsOp::ArgCount => {
            asm.mov_load64_rip_bss(Reg::Rax, 0);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ArgLen => {
            let idx_r = layout.read_gpr(asm, args[0], Reg::R8);
            if idx_r != Reg::R8 { asm.mov_rr(Reg::R8, idx_r); }
            let oob = asm.new_label();
            let scan = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64_rip_bss(Reg::R9, 0); // argc
            asm.cmp_rr(Reg::R8, Reg::R9);
            asm.jcc(Cond::Ae, oob);
            asm.mov_load64_rip_bss(Reg::R10, 8); // argv
            asm.mov_load_sib(Reg::R10, Reg::R10, Reg::R8, 8, 8); // r10 = argv[idx]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(scan);
            asm.mov_load_sib(Reg::Rcx, Reg::R10, Reg::Rax, 1, 1);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.add_ri32(Reg::Rax, 1);
            asm.jmp(scan);
            asm.bind_label(oob);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ArgCopy => {
            let idx_r = layout.read_gpr(asm, args[0], Reg::R8);
            if idx_r != Reg::R8 { asm.mov_rr(Reg::R8, idx_r); }
            let dst_ptr = layout.read_gpr(asm, args[1], Reg::Rdi);
            if dst_ptr != Reg::Rdi { asm.mov_rr(Reg::Rdi, dst_ptr); }
            let &dst_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::ArgCopy missing dst len_slot".to_string())?;
            asm.mov_load64(Reg::Rsi, Reg::Rbp, dst_loff);

            let oob = asm.new_label();
            let copy_lp = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64_rip_bss(Reg::R9, 0); // argc
            asm.cmp_rr(Reg::R8, Reg::R9);
            asm.jcc(Cond::Ae, oob);
            asm.mov_load64_rip_bss(Reg::R10, 8); // argv
            asm.mov_load_sib(Reg::R10, Reg::R10, Reg::R8, 8, 8); // argv[idx]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(copy_lp);
            asm.cmp_rr(Reg::Rax, Reg::Rsi);
            asm.jcc(Cond::Ae, done);
            asm.mov_load_sib(Reg::Rcx, Reg::R10, Reg::Rax, 1, 1);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.mov_store_sib(Reg::Rdi, Reg::Rax, 1, Reg::Rcx, 1);
            asm.add_ri32(Reg::Rax, 1);
            asm.jmp(copy_lp);
            asm.bind_label(oob);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdoutWrite | OsOp::StderrWrite => {
            let fd = if op == OsOp::StdoutWrite { 1u64 } else { 2u64 };
            let ptr_r = layout.read_gpr(asm, args[0], Reg::R8);
            if ptr_r != Reg::R8 { asm.mov_rr(Reg::R8, ptr_r); }
            let &loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall write missing len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, loff);
            // Save [ptr, len, total] on stack so syscall clobbers (rcx, r11) can never lose state
            asm.sub_ri32(Reg::Rsp, 32);
            asm.mov_store64(Reg::Rsp, 0, Reg::R8);
            asm.mov_store64(Reg::Rsp, 8, Reg::R9);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

            let wr_lp = asm.new_label();
            let wr_done = asm.new_label();
            let wr_err = asm.new_label();
            asm.bind_label(wr_lp);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16); // total
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);   // len
            asm.cmp_rr(Reg::R10, Reg::R9);
            asm.jcc(Cond::Ae, wr_done);
            asm.mov_ri64(Reg::Rdi, fd);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0);
            asm.add_rr(Reg::Rsi, Reg::R10);
            asm.mov_rr(Reg::Rdx, Reg::R9);
            asm.sub_rr(Reg::Rdx, Reg::R10);
            asm.mov_ri64(Reg::Rax, 1); // SYS_write
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wr_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, wr_err);
            asm.jcc(Cond::E, wr_done);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16);
            asm.add_rr(Reg::R10, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::R10);
            asm.jmp(wr_lp);

            asm.bind_label(wr_done);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
            asm.bind_label(wr_err);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ReadFile | OsOp::WriteFile => {
            let is_write = op == OsOp::WriteFile;
            let path_ptr = layout.read_gpr(asm, args[0], Reg::R8);
            if path_ptr != Reg::R8 { asm.mov_rr(Reg::R8, path_ptr); }
            let &path_loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall file path missing len_slot".to_string())?;
            let buf_ptr = layout.read_gpr(asm, args[1], Reg::R10);
            if buf_ptr != Reg::R10 { asm.mov_rr(Reg::R10, buf_ptr); }
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall file buf missing len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, path_loff); // r9 = path.len
            asm.mov_load64(Reg::Rdx, Reg::Rbp, buf_loff); // rdx = buf.len

            // Reserve 4128 bytes (16B aligned): [rsp+0]=buf_ptr, [rsp+8]=buf_len, [rsp+16]=fd, [rsp+24]=total, [rsp+32..4128)=path_cstr
            asm.sub_ri32(Reg::Rsp, 4128);
            asm.mov_store64(Reg::Rsp, 0, Reg::R10);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let ret_einval = asm.new_label();
            let ret_raw = asm.new_label();
            let done = asm.new_label();

            // Validate 1 <= path.len < 4096
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::R9, 4096);
            asm.jcc(Cond::Ae, ret_einval);

            // Copy path bytes to `[rsp + 32]` rejecting embedded `\0` with `-22` (EINVAL)!
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            let pcopy = asm.new_label();
            let pcopy_done = asm.new_label();
            asm.bind_label(pcopy);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, pcopy_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(pcopy);
            asm.bind_label(pcopy_done);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store_sib(Reg::R10, Reg::R9, 1, Reg::Rax, 1); // trailing NUL

            // SYS_openat(AT_FDCWD=-100, path_cstr, flags, mode)
            asm.mov_ri64(Reg::Rdi, AT_FDCWD);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            if is_write {
                asm.mov_ri64(Reg::Rdx, 0x241); // O_WRONLY | O_CREAT | O_TRUNC
                asm.mov_ri64(Reg::R10, 0o644);
            } else {
                asm.xor_rr32(Reg::Rdx, Reg::Rdx); // O_RDONLY
                asm.xor_rr32(Reg::R10, Reg::R10);
            }
            asm.mov_ri64(Reg::Rax, 257); // SYS_openat
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, ret_raw);

            asm.mov_store64(Reg::Rsp, 16, Reg::Rax); // fd
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // total = 0

            let io_lp = asm.new_label();
            let io_err = asm.new_label();
            let io_close = asm.new_label();
            asm.bind_label(io_lp);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24); // total
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);   // buf.len
            asm.cmp_rr(Reg::R10, Reg::R9);
            asm.jcc(Cond::Ae, io_close);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16); // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0);  // buf.ptr
            asm.add_rr(Reg::Rsi, Reg::R10);
            asm.mov_rr(Reg::Rdx, Reg::R9);
            asm.sub_rr(Reg::Rdx, Reg::R10);
            asm.mov_ri64(Reg::Rax, if is_write { 1 } else { 0 }); // SYS_write / SYS_read
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, io_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, io_err);
            asm.jcc(Cond::E, io_close);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.add_rr(Reg::R10, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, Reg::R10);
            asm.jmp(io_lp);

            asm.bind_label(io_err);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // preserve -errno across SYS_close

            asm.bind_label(io_close);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16); // fd
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.jmp(ret_raw);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(ret_raw);
            asm.add_ri32(Reg::Rsp, 4128);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Exit => {
            let code_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if code_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, code_r); }
            asm.mov_ri64(Reg::Rax, 231); // SYS_exit_group
            asm.syscall();
            asm.ud2();
        }
        OsOp::MonotonicMs => {
            // SYS_clock_gettime(CLOCK_MONOTONIC=1, rsp) -> tv_sec * 1000 + tv_nsec / 1_000_000
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rdi, 1); // CLOCK_MONOTONIC
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 228); // SYS_clock_gettime
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8); // tv_nsec
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.div_r(Reg::Rcx, false, true); // rax = tv_nsec / 1_000_000
            asm.mov_rr(Reg::R8, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0); // tv_sec
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.imul_rr(Reg::Rax, Reg::Rcx, true);
            asm.add_rr(Reg::Rax, Reg::R8);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::SleepMs => {
            // SYS_nanosleep(req, rem) retrying on EINTR (-4) copying rem -> req
            let ms_r = layout.read_gpr(asm, args[0], Reg::Rax);
            if ms_r != Reg::Rax { asm.mov_rr(Reg::Rax, ms_r); }
            asm.sub_ri32(Reg::Rsp, 32); // [rsp+0..16]=req, [rsp+16..32]=rem
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.div_r(Reg::Rcx, false, true); // rax = sec, rdx = rem_ms
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let lp = asm.new_label();
            let done = asm.new_label();
            asm.bind_label(lp);
            asm.mov_rr(Reg::Rdi, Reg::Rsp);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 35); // SYS_nanosleep
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::Ne, done);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rcx);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rcx);
            asm.jmp(lp);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdinReadTimeout => {
            // SYS_ppoll(pollfd{fd=0, POLLIN=1}, 1, timespec(timeout_ms), NULL, 0) + SYS_read(0, dst, len)
            let tmo_r = layout.read_gpr(asm, args[0], Reg::Rax);
            if tmo_r != Reg::Rax { asm.mov_rr(Reg::Rax, tmo_r); }
            let dst_ptr = layout.read_gpr(asm, args[1], Reg::R8);
            if dst_ptr != Reg::R8 { asm.mov_rr(Reg::R8, dst_ptr); }
            let &dst_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::StdinReadTimeout missing dst len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, dst_loff);

            // Stack frame (48B, 16B aligned):
            // [rsp+0]=dst_ptr, [rsp+8]=dst_len, [rsp+16]=tv_sec, [rsp+24]=tv_nsec, [rsp+32]=pollfd
            asm.sub_ri32(Reg::Rsp, 48);
            asm.mov_store64(Reg::Rsp, 0, Reg::R8);
            asm.mov_store64(Reg::Rsp, 8, Reg::R9);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.div_r(Reg::Rcx, false, true); // rax = tv_sec, rdx = rem_ms
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rdx);
            // struct pollfd { i32 fd = 0; i16 events = POLLIN (1); i16 revents = 0; }
            asm.mov_ri64(Reg::Rcx, 0x0000_0001_0000_0000);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rcx);

            let poll_lp = asm.new_label();
            let read_lp = asm.new_label();
            let ret_zero = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(poll_lp);
            asm.lea_disp(Reg::Rdi, Reg::Rsp, 32); // fds
            asm.mov_ri64(Reg::Rsi, 1);            // nfds = 1
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 16); // tmo_p
            asm.xor_rr32(Reg::R10, Reg::R10);     // sigmask = NULL
            asm.xor_rr32(Reg::R8, Reg::R8);       // sigsetsize = 0
            asm.mov_ri64(Reg::Rax, 271);          // SYS_ppoll
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, poll_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done); // 0 = timeout, <0 = -errno

            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);
            asm.test_rr(Reg::Rdx, Reg::Rdx);
            asm.jcc(Cond::E, ret_zero);

            asm.bind_label(read_lp);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);      // fd = 0 (stdin)
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0); // buf
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8); // len
            asm.xor_rr32(Reg::Rax, Reg::Rax);      // SYS_read = 0
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, read_lp);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdinRaw => {
            // SYS_ioctl(0, TCGETS=0x5401 / TCSETS=0x5402, &termios) using .bss[16]=saved_flag, .bss[24..88]=saved_termios
            let on_r = layout.read_gpr(asm, args[0], Reg::R8);
            if on_r != Reg::R8 { asm.mov_rr(Reg::R8, on_r); }
            asm.sub_ri32(Reg::Rsp, 64);

            let disable_lbl = asm.new_label();
            let already_saved = asm.new_label();
            let ret_zero = asm.new_label();
            let done = asm.new_label();

            asm.test_rr32(Reg::R8, Reg::R8);
            asm.jcc(Cond::E, disable_lbl);

            // Enable raw mode: save original termios once if .bss[16] == 0
            asm.mov_load64_rip_bss(Reg::Rax, 16);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, already_saved);

            asm.xor_rr32(Reg::Rdi, Reg::Rdi);        // fd = 0
            asm.mov_ri64(Reg::Rsi, 0x5401);          // TCGETS
            asm.lea_rip_bss(Reg::Rdx, 24);           // &saved_termios
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64_rip_bss(16, Reg::Rcx);

            asm.bind_label(already_saved);
            // Copy 64 bytes from .bss[24..88] to [rsp..rsp+64]
            asm.lea_rip_bss(Reg::Rcx, 24);
            emit_memcpy_words(asm, Reg::Rsp, 0, Reg::Rcx, 0, 64);
            // Clear ICANON (0x2) | ECHO (0x8) = 0xA in u32 c_lflag at [rsp+12] (upper 32 bits of [rsp+8])
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rcx, 0xFFFF_FFF5_FFFF_FFFF);
            asm.and_rr(Reg::Rax, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            // Set c_cc[VTIME=5] = 0 (@22) and c_cc[VMIN=6] = 1 (@23)
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store8_disp(Reg::Rsp, 22, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store8_disp(Reg::Rsp, 23, Reg::Rax);

            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rsi, 0x5402);          // TCSETS
            asm.mov_rr(Reg::Rdx, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.jmp(done);

            // Disable raw mode: restore saved termios if .bss[16] != 0, else no-op returning 0
            asm.bind_label(disable_lbl);
            asm.mov_load64_rip_bss(Reg::Rax, 16);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_zero);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rsi, 0x5402);          // TCSETS
            asm.lea_rip_bss(Reg::Rdx, 24);
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64_rip_bss(16, Reg::Rcx);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::MonotonicNs => {
            // SYS_clock_gettime(CLOCK_MONOTONIC=1, rsp) -> tv_sec * 1_000_000_000 + tv_nsec
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rdi, 1); // CLOCK_MONOTONIC
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 228); // SYS_clock_gettime
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0); // tv_sec
            asm.mov_ri64(Reg::Rcx, 1_000_000_000);
            asm.imul_rr(Reg::Rax, Reg::Rcx, true);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8); // tv_nsec
            asm.add_rr(Reg::Rax, Reg::Rdx);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpBind => {
            // args: [ipv4_host: u32, port: u32, sockbuf_bytes: u32, reuseport: bool] -> i64
            // Stack frame (64B, 16B aligned):
            // [rsp+0]=ipv4_host, [rsp+8]=port, [rsp+16]=sockbuf_bytes, [rsp+24]=reuseport,
            // [rsp+32]=fd, [rsp+40]=optval / saved_errno, [rsp+48..64]=sockaddr_in
            asm.sub_ri32(Reg::Rsp, 64);
            let ip_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, ip_r);
            let port_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, port_r);
            let sbuf_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, sbuf_r);
            let reuse_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, reuse_r);

            let skip_reuseport = asm.new_label();
            let skip_sockbuf = asm.new_label();
            let close_and_err = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Validate port <= 65535
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::Rax, 65535);
            asm.jcc(Cond::A, ret_einval);

            // SYS_socket(AF_INET=2, SOCK_DGRAM|SOCK_NONBLOCK=2050, 0)
            asm.mov_ri64(Reg::Rdi, 2);
            asm.mov_ri64(Reg::Rsi, 2050);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41); // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax); // fd

            // When reuseport != 0: set SO_REUSEADDR(2)=1 and SO_REUSEPORT(15)=1.
            // When reuseport == 0: keep exclusive UDP bind so duplicate bind returns -EADDRINUSE (-98) on Linux!
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_reuseport);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 2);  // SO_REUSEADDR
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();

            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 15); // SO_REUSEPORT
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_and_err);
            asm.bind_label(skip_reuseport);

            // If sockbuf_bytes > 0: set SO_RCVBUF(8) and SO_SNDBUF(7)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_sockbuf);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 8);  // SO_RCVBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 7);  // SO_SNDBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.bind_label(skip_sockbuf);

            // Build 16B sockaddr_in at [rsp+48..64]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rax); // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 48, Reg::Rax); // sin_family = AF_INET
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 50, Reg::Rax); // sin_port = htons(port)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 0);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::Rsp, 52, Reg::Rax); // sin_addr = htonl(ipv4_host)

            // SYS_bind(fd, &sockaddr_in, 16)
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 48);
            asm.mov_ri64(Reg::Rdx, 16);
            asm.mov_ri64(Reg::Rax, 49); // SYS_bind
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_and_err);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 32); // return fd
            asm.jmp(done);

            asm.bind_label(close_and_err);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax); // preserve -errno
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpLocalPort => {
            // args: [fd: i64] -> i64
            // Stack frame (32B, 16B aligned): [rsp+0..16]=sockaddr_in, [rsp+16..20]=addrlen(16)
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.sub_ri32(Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store32(Reg::Rsp, 16, Reg::Rax);

            asm.mov_rr(Reg::Rsi, Reg::Rsp);      // &sockaddr_in
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 16); // &addrlen
            asm.mov_ri64(Reg::Rax, 51);           // SYS_getsockname
            asm.syscall();

            let done = asm.new_label();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsp, 2); // sin_port (zero-extended)
            asm.rol16_imm8(Reg::Rax, 8);                  // ntohs(sin_port)

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSendTo => {
            // args: [fd: i64, buf: Slice<u8>, len: u64, peer_ip_port: u64] -> i64
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpSendTo missing buf len_slot".to_string())?;
            // Stack frame (48B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=buf.ptr, [rsp+16]=len, [rsp+32..48]=sockaddr_in
            asm.sub_ri32(Reg::Rsp, 48);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let buf_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, buf_r);
            let len_r = layout.read_gpr(asm, args[2], Reg::Rdx);
            asm.mov_store64(Reg::Rsp, 16, len_r);
            let peer_r = layout.read_gpr(asm, args[3], Reg::R8);
            if peer_r != Reg::R8 { asm.mov_rr(Reg::R8, peer_r); }

            let send_lp = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Bounds check: len <= buf.len
            asm.mov_load64(Reg::R9, Reg::Rbp, buf_loff);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16);
            asm.cmp_rr(Reg::Rdx, Reg::R9);
            asm.jcc(Cond::A, ret_einval);

            // Unpack peer_ip_port (in R8) into sockaddr_in at [rsp+32..48]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax);      // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 32, Reg::Rax); // sin_family = AF_INET
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 34, Reg::Rax); // sin_port = htons(peer & 0xFFFF)
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.shift_imm(5, Reg::Rax, 32, true);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::Rsp, 36, Reg::Rax);      // sin_addr = htonl(peer >> 32)

            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);  // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);  // buf.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16); // len
            asm.mov_ri64(Reg::R10, 0x40);           // MSG_DONTWAIT
            asm.lea_disp(Reg::R8, Reg::Rsp, 32);    // &sockaddr_in
            asm.mov_ri64(Reg::R9, 16);              // addrlen = 16
            asm.mov_ri64(Reg::Rax, 44);             // SYS_sendto
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpRecvFrom => {
            // args: [fd: i64, buf: MutSlice<u8>, out_peer: MutSlice<u64>] -> i64
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpRecvFrom missing buf len_slot".to_string())?;
            let &peer_loff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::UdpRecvFrom missing out_peer len_slot".to_string())?;
            // Stack frame (64B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=buf.ptr, [rsp+16]=buf.len, [rsp+24]=out_peer.ptr,
            // [rsp+32..48]=sockaddr_in, [rsp+48..52]=addrlen
            asm.sub_ri32(Reg::Rsp, 64);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let buf_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, buf_r);
            asm.mov_load64(Reg::Rax, Reg::Rbp, buf_loff);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            let opeer_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, opeer_r);

            let recv_lp = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Check out_peer.len >= 1
            asm.mov_load64(Reg::Rax, Reg::Rbp, peer_loff);
            asm.cmp_ri32(Reg::Rax, 1);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(recv_lp);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store32(Reg::Rsp, 48, Reg::Rax);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);  // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);  // buf.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16); // buf.len
            asm.mov_ri64(Reg::R10, 0x40);           // MSG_DONTWAIT
            asm.lea_disp(Reg::R8, Reg::Rsp, 32);    // &sockaddr_in
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);    // &addrlen
            asm.mov_ri64(Reg::Rax, 45);             // SYS_recvfrom
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, recv_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Unpack sockaddr_in -> ((ip_host as u64) << 32) | (port_host as u64) -> out_peer[0]
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 36);        // sin_addr (net order)
            asm.bswap32(Reg::Rcx);                         // ip_host
            asm.shift_imm(4, Reg::Rcx, 32, true);          // ip_host << 32
            asm.movzx_load16_disp(Reg::Rdx, Reg::Rsp, 34); // sin_port (zero-extended)
            asm.rol16_imm8(Reg::Rdx, 8);                   // port_host
            asm.or_rr(Reg::Rcx, Reg::Rdx);
            asm.mov_load64(Reg::R8, Reg::Rsp, 24);         // out_peer.ptr
            asm.mov_store64(Reg::R8, 0, Reg::Rcx);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSendMmsg => {
            // args: [fd: i64, arena_buf: Slice<u8>, stride: u64, lens: Slice<u64>, peers: Slice<u64>, count: u64] -> i64
            let &arena_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing arena_buf len_slot".to_string())?;
            let &lens_loff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing lens len_slot".to_string())?;
            let &peers_loff = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing peers len_slot".to_string())?;
            // Stack frame (6,192 B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=arena_ptr, [rsp+16]=stride, [rsp+24]=lens_ptr, [rsp+32]=peers_ptr, [rsp+40]=count
            // [rsp+48..1072]=sockaddr_in[64], [rsp+1072..2096]=iovec[64], [rsp+2096..6192]=mmsghdr[64]
            asm.sub_ri32(Reg::Rsp, 6192);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let arena_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, arena_r);
            let stride_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, stride_r);
            let lens_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, lens_r);
            let peers_r = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, peers_r);
            let cnt_r = layout.read_gpr(asm, args[5], Reg::Rcx);
            if cnt_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, cnt_r); }
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);

            let build_lp = asm.new_label();
            let build_done = asm.new_label();
            let send_lp = asm.new_label();
            let ret_zero = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Fail-closed EINVAL checks: count <= 64, count <= lens.len, count <= peers.len
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, lens_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, peers_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_zero);

            // count > 0: check stride > 0 and overflow-checked stride * count <= arena_buf.len
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16); // stride
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mul_r(Reg::Rcx);                    // unsigned RDX:RAX = stride * count
            asm.jcc(Cond::O, ret_einval);           // overflow => -EINVAL
            asm.mov_load64(Reg::R8, Reg::Rbp, arena_loff);
            asm.cmp_rr(Reg::Rax, Reg::R8);
            asm.jcc(Cond::A, ret_einval);           // stride * count > arena_buf.len => -EINVAL

            // Populate sockaddr_in[i], iovec[i], mmsghdr[i] for i = 0..count
            asm.xor_rr32(Reg::R8, Reg::R8);         // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);    // &sockaddr_in[i]
            asm.lea_disp(Reg::R10, Reg::Rsp, 1072); // &iovec[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096); // &mmsghdr[i]
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 8);  // arena_ptr + i * stride
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 24); // lens.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 32); // peers.ptr

            asm.bind_label(build_lp);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 40); // count
            asm.cmp_rr(Reg::R8, Reg::Rax);
            asm.jcc(Cond::Ae, build_done);

            // Check lens[i] <= stride
            asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R8, 8, 8); // lens[i]
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);              // stride
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::A, ret_einval);

            // iovec[i] = { arena_ptr + i*stride, lens[i] }
            asm.mov_store64(Reg::R10, 0, Reg::Rdi);
            asm.mov_store64(Reg::R10, 8, Reg::Rax);
            asm.add_rr(Reg::Rdi, Reg::Rcx); // advance arena ptr by stride

            // sockaddr_in[i] from peers[i]
            asm.mov_load_sib(Reg::Rcx, Reg::Rdx, Reg::R8, 8, 8); // peers[i]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R9, 8, Reg::Rax);      // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::R9, 0, Reg::Rax); // sin_family = AF_INET
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::R9, 2, Reg::Rax); // sin_port = htons(peer & 0xFFFF)
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.shift_imm(5, Reg::Rax, 32, true);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::R9, 4, Reg::Rax);      // sin_addr = htonl(peer >> 32)

            // mmsghdr[i] (64B)
            asm.mov_store64(Reg::R11, 0, Reg::R9);  // msg_name = &sockaddr_in[i]
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store64(Reg::R11, 8, Reg::Rax); // msg_namelen = 16 (+ 4B zero pad)
            asm.mov_store64(Reg::R11, 16, Reg::R10);// msg_iov = &iovec[i]
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store64(Reg::R11, 24, Reg::Rax);// msg_iovlen = 1
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R11, 32, Reg::Rax);// msg_control = 0
            asm.mov_store64(Reg::R11, 40, Reg::Rax);// msg_controllen = 0
            asm.mov_store64(Reg::R11, 48, Reg::Rax);// msg_flags = 0 (+ pad)
            asm.mov_store64(Reg::R11, 56, Reg::Rax);// msg_len = 0 (+ pad)

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R10, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(build_lp);

            asm.bind_label(build_done);
            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);    // fd
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 2096);   // &mmsghdr[0]
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);   // vlen = count
            asm.mov_ri64(Reg::R10, 0x40);             // MSG_DONTWAIT
            asm.mov_ri64(Reg::Rax, 307);              // SYS_sendmmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 6192);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpRecvMmsg => {
            // args: [fd: i64, arena_buf: MutSlice<u8>, stride: u64, out_lens: MutSlice<u64>, out_peers: MutSlice<u64>, max_count: u64] -> i64
            let &arena_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing arena_buf len_slot".to_string())?;
            let &lens_loff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing out_lens len_slot".to_string())?;
            let &peers_loff = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing out_peers len_slot".to_string())?;
            // Stack frame (6,192 B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=arena_ptr, [rsp+16]=stride, [rsp+24]=out_lens_ptr, [rsp+32]=out_peers_ptr, [rsp+40]=max_count
            // [rsp+48..1072]=sockaddr_in[64], [rsp+1072..2096]=iovec[64], [rsp+2096..6192]=mmsghdr[64]
            asm.sub_ri32(Reg::Rsp, 6192);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let arena_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, arena_r);
            let stride_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, stride_r);
            let lens_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, lens_r);
            let peers_r = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, peers_r);
            let cnt_r = layout.read_gpr(asm, args[5], Reg::Rcx);
            if cnt_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, cnt_r); }
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);

            let build_lp = asm.new_label();
            let build_done = asm.new_label();
            let recv_lp = asm.new_label();
            let unpack_lp = asm.new_label();
            let unpack_done = asm.new_label();
            let ret_zero = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Fail-closed EINVAL checks
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, lens_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, peers_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_zero);

            // max_count > 0: check stride > 0 and overflow-checked stride * max_count <= arena_buf.len
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16); // stride
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mul_r(Reg::Rcx);                    // unsigned RDX:RAX = stride * max_count
            asm.jcc(Cond::O, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, arena_loff);
            asm.cmp_rr(Reg::Rax, Reg::R8);
            asm.jcc(Cond::A, ret_einval);

            // Populate sockaddr_in[i], iovec[i], mmsghdr[i] for i = 0..max_count
            asm.xor_rr32(Reg::R8, Reg::R8);          // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);     // &sockaddr_in[i]
            asm.lea_disp(Reg::R10, Reg::Rsp, 1072);  // &iovec[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096);  // &mmsghdr[i]
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 8);   // arena_ptr + i * stride
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 16);  // stride
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);  // max_count

            asm.bind_label(build_lp);
            asm.cmp_rr(Reg::R8, Reg::Rdx);
            asm.jcc(Cond::Ae, build_done);

            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R9, 0, Reg::Rax);   // zero sockaddr_in[i]
            asm.mov_store64(Reg::R9, 8, Reg::Rax);

            asm.mov_store64(Reg::R10, 0, Reg::Rdi);  // iov_base
            asm.mov_store64(Reg::R10, 8, Reg::Rsi);  // iov_len = stride
            asm.add_rr(Reg::Rdi, Reg::Rsi);          // arena_ptr += stride

            asm.mov_store64(Reg::R11, 0, Reg::R9);   // msg_name = &sockaddr_in[i]
            asm.mov_ri64(Reg::Rcx, 16);
            asm.mov_store64(Reg::R11, 8, Reg::Rcx);  // msg_namelen = 16
            asm.mov_store64(Reg::R11, 16, Reg::R10); // msg_iov = &iovec[i]
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64(Reg::R11, 24, Reg::Rcx); // msg_iovlen = 1
            asm.mov_store64(Reg::R11, 32, Reg::Rax); // msg_control = 0
            asm.mov_store64(Reg::R11, 40, Reg::Rax); // msg_controllen = 0
            asm.mov_store64(Reg::R11, 48, Reg::Rax); // msg_flags = 0
            asm.mov_store64(Reg::R11, 56, Reg::Rax); // msg_len = 0

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R10, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(build_lp);

            asm.bind_label(build_done);
            asm.bind_label(recv_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);   // fd
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 2096);  // &mmsghdr[0]
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);  // vlen = max_count
            asm.mov_ri64(Reg::R10, 0x40);            // MSG_DONTWAIT
            asm.xor_rr32(Reg::R8, Reg::R8);          // timeout = NULL
            asm.mov_ri64(Reg::Rax, 299);             // SYS_recvmmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, recv_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done);                 // <= 0 => return 0 or -errno

            // Unpack n received messages into out_lens[0..n] and out_peers[0..n]
            asm.mov_rr(Reg::Rdi, Reg::Rax);          // rdi = n
            asm.xor_rr32(Reg::R8, Reg::R8);          // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);     // &sockaddr_in[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096);  // &mmsghdr[i]
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 24);  // out_lens.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 32);  // out_peers.ptr

            asm.bind_label(unpack_lp);
            asm.cmp_rr(Reg::R8, Reg::Rdi);
            asm.jcc(Cond::Ae, unpack_done);

            asm.mov_load32(Reg::Rax, Reg::R11, 56);  // mmsghdr[i].msg_len (zero-ext u32 -> u64)
            asm.mov_store_sib(Reg::Rsi, Reg::R8, 8, Reg::Rax, 8); // out_lens[i] = msg_len

            asm.mov_load32(Reg::Rcx, Reg::R9, 4);    // sin_addr (net order)
            asm.bswap32(Reg::Rcx);                   // ip_host
            asm.shift_imm(4, Reg::Rcx, 32, true);    // ip_host << 32
            asm.movzx_load16_disp(Reg::Rax, Reg::R9, 2); // sin_port (zero-ext u16 -> u64)
            asm.rol16_imm8(Reg::Rax, 8);             // port_host
            asm.or_rr(Reg::Rcx, Reg::Rax);
            asm.mov_store_sib(Reg::Rdx, Reg::R8, 8, Reg::Rcx, 8); // out_peers[i]

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(unpack_lp);

            asm.bind_label(unpack_done);
            asm.mov_rr(Reg::Rax, Reg::Rdi);          // return n
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 6192);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpPoll => {
            // args: [fd: i64, timeout_us: u64] -> i64
            // Stack frame (32B, 16B aligned): [rsp+0..16]=timespec, [rsp+16..24]=pollfd{fd:i32, events:i16=1, revents:i16=0}
            let fd_r = layout.read_gpr(asm, args[0], Reg::R8);
            if fd_r != Reg::R8 { asm.mov_rr(Reg::R8, fd_r); }
            let tmo_r = layout.read_gpr(asm, args[1], Reg::Rax);
            if tmo_r != Reg::Rax { asm.mov_rr(Reg::Rax, tmo_r); }

            asm.sub_ri32(Reg::Rsp, 32);
            asm.mov_store32(Reg::Rsp, 16, Reg::R8);  // pollfd.fd
            asm.mov_ri64(Reg::Rcx, 1);               // events=POLLIN(1), revents=0
            asm.mov_store32(Reg::Rsp, 20, Reg::Rcx);

            // timespec { tv_sec = timeout_us / 1_000_000, tv_nsec = (timeout_us % 1_000_000) * 1000 }
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.div_r(Reg::Rcx, false, true);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let poll_lp = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(poll_lp);
            asm.lea_disp(Reg::Rdi, Reg::Rsp, 16); // &pollfd
            asm.mov_ri64(Reg::Rsi, 1);            // nfds = 1
            asm.mov_rr(Reg::Rdx, Reg::Rsp);       // &timespec
            asm.xor_rr32(Reg::R10, Reg::R10);     // sigmask = NULL
            asm.mov_ri64(Reg::R8, 8);             // sigsetsize = 8
            asm.mov_ri64(Reg::Rax, 271);          // SYS_ppoll
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, poll_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done);
            // If kernel reported POLLNVAL (0x20), surface -EBADF (-9)
            asm.movzx_load16_disp(Reg::Rcx, Reg::Rsp, 22);
            asm.and_ri32(Reg::Rcx, 0x20);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.mov_ri64(Reg::Rax, (-9i64) as u64);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FdClose => {
            // args: [fd: i64] -> i64
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Fork => {
            // args: [] -> i64
            asm.mov_ri64(Reg::Rax, 57); // SYS_fork
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::WaitPid => {
            // args: [pid: i64] -> i64
            // CRITICAL Carbon P0: Linux x86-64 uses SYS_wait4(61) (pid, &status_i32, 0, NULL) with EINTR retry!
            let pid_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_store64(Reg::Rsp, 0, pid_r);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store32(Reg::Rsp, 8, Reg::Rcx);

            let wait_lp = asm.new_label();
            let sig_death = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(wait_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0); // pid
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 8);   // &wstatus
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);      // options = 0
            asm.xor_rr32(Reg::R10, Reg::R10);      // rusage = NULL
            asm.mov_ri64(Reg::Rax, 61);            // SYS_wait4
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wait_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Decode POSIX wait status:
            // if (status & 0x7f) == 0 -> (status >> 8) & 0xff, else -((status & 0x7f) as i64)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.mov_rr(Reg::Rcx, Reg::Rax);
            asm.and_ri32(Reg::Rcx, 0x7F);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::Ne, sig_death);
            asm.shift_imm(5, Reg::Rax, 8, false);
            asm.and_ri32(Reg::Rax, 0xFF);
            asm.jmp(done);

            asm.bind_label(sig_death);
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.neg_r(Reg::Rax, true);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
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

fn emit_crc_fast_loop_wrapper(asm: &mut X86Asm, layout: &FnLayout, info: &CrcLoopInfo, cpu: CpuTarget, bb_labels: &[usize]) {
    // X86-005: Cycle-breaking parallel move for (data_base -> Rdi, iv -> Rcx, end -> Rsi, crc_var -> Rax)
    // eliminates the latent `rdi` overwrite when a source VReg lives in Rdi/Rsi/Rcx!
    let targets = [
        (Reg::Rdi, info.data_base),
        (Reg::Rcx, info.iv),
        (Reg::Rsi, info.end),
        (Reg::Rax, info.crc_var),
    ];
    let mut reg_moves = Vec::with_capacity(4);
    for &(dst_r, vr) in &targets {
        if let Some(sr) = layout.reg_map[vr as usize] {
            reg_moves.push((dst_r, sr));
        }
    }
    emit_parallel_moves(asm, &reg_moves, Reg::R11);
    for &(dst_r, vr) in &targets {
        if layout.reg_map[vr as usize].is_none() {
            if let Some(imm) = layout.const_imm[vr as usize] {
                asm.mov_ri64(dst_r, imm);
            } else {
                asm.mov_load64(dst_r, Reg::Rbp, layout.slot_off[vr as usize]);
            }
        }
    }

    asm.cmp_rr(Reg::Rcx, Reg::Rsi);
    asm.jcc(Cond::Ae, bb_labels[info.exit_bb as usize]);
    asm.sub_rr(Reg::Rsi, Reg::Rcx); // rem = end - start > 0
    asm.shift_imm(4, Reg::Rcx, 3, true); // start * 8
    asm.add_rr(Reg::Rdi, Reg::Rcx);

    emit_crc32c_u64_fast_loop(asm, cpu);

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FmaKind {
    /// `a * b + c`
    Fma,
    /// `a * b - c`
    Fmsub,
    /// `c - a * b`
    Fnmadd,
}

#[derive(Debug, Clone)]
enum VecOp {
    LoadF32 { dst: VReg, base: VReg, col: Option<u32> },
    StoreF32 { base: VReg, col: Option<u32>, val: VReg },
    BroadcastScalar { dst: VReg, src: VReg },
    BinF32 { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg },
    FmaF32 { dst: VReg, kind: FmaKind, a: VReg, b: VReg, c: VReg },
}

fn mir_inst_def_uses(inst: &MirInst) -> (Option<VReg>, Vec<VReg>) {
    let mut uses = Vec::new();
    for_each_mir_use(inst, |u| uses.push(u));
    (mir_inst_dst(inst), uses)
}

fn mir_term_uses(term: &MirTerm) -> Vec<VReg> {
    match term {
        MirTerm::Branch { cond, .. } => vec![*cond],
        MirTerm::Return(Some(v)) => vec![*v],
        _ => vec![],
    }
}

/// Compute exact dominator set for `target_bb` on `f.blocks` (entry block 0).
fn compute_dominators_of(f: &MirFn, target_bb: BlockId) -> HashSet<BlockId> {
    let nb = f.blocks.len();
    if nb == 0 || (target_bb as usize) >= nb {
        return HashSet::new();
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nb];
    for b in &f.blocks {
        match b.term {
            MirTerm::Goto(t) if (t as usize) < nb => preds[t as usize].push(b.id as usize),
            MirTerm::Branch { then_bb, else_bb, .. } => {
                if (then_bb as usize) < nb { preds[then_bb as usize].push(b.id as usize); }
                if (else_bb as usize) < nb && else_bb != then_bb { preds[else_bb as usize].push(b.id as usize); }
            }
            _ => {}
        }
    }
    let all: Vec<bool> = vec![true; nb];
    let mut dom: Vec<Vec<bool>> = vec![all; nb];
    dom[0] = vec![false; nb];
    dom[0][0] = true;
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..nb {
            if preds[b].is_empty() { continue; }
            let mut new_d = vec![true; nb];
            for &p in &preds[b] {
                for i in 0..nb {
                    new_d[i] &= dom[p][i];
                }
            }
            new_d[b] = true;
            if new_d != dom[b] {
                dom[b] = new_d;
                changed = true;
            }
        }
    }
    dom[target_bb as usize]
        .iter()
        .enumerate()
        .filter_map(|(i, &is_dom)| if is_dom { Some(i as BlockId) } else { None })
        .collect()
}

/// Plan exact zero-copy vector register assignments for `body_ops` using last-use recycling.
/// Returns `Some((vreg_to_vec, bcast_vregs, n_bcast, max_used_regs))` or `None` if `max_vregs` is exceeded.
fn plan_vec_loop_regs(
    ops: &[VecOp],
    max_vregs: usize,
) -> Option<(HashMap<VReg, u8>, HashSet<VReg>, u8, u8)> {
    // Compute exact last-use op index of each VReg across `ops`
    let mut last_use: HashMap<VReg, usize> = HashMap::new();
    for (idx, op) in ops.iter().enumerate() {
        match op {
            VecOp::StoreF32 { val, .. } => { last_use.insert(*val, idx); }
            VecOp::BinF32 { lhs, rhs, .. } => { last_use.insert(*lhs, idx); last_use.insert(*rhs, idx); }
            VecOp::FmaF32 { a, b, c, .. } => { last_use.insert(*a, idx); last_use.insert(*b, idx); last_use.insert(*c, idx); }
            _ => {}
        }
    }

    let mut vreg_to_vec: HashMap<VReg, u8> = HashMap::new();
    let mut bcast_vregs: HashSet<VReg> = HashSet::new();
    let mut next_vec = 0usize;

    // Assign broadcasts first (invariant across all iterations; shared across 2× unroll halves!)
    for op in ops {
        if let VecOp::BroadcastScalar { dst, .. } = op {
            if !vreg_to_vec.contains_key(dst) {
                if next_vec >= max_vregs { return None; }
                vreg_to_vec.insert(*dst, next_vec as u8);
                bcast_vregs.insert(*dst);
                next_vec += 1;
            }
        }
    }
    let n_bcast = next_vec as u8;
    let mut free_regs: Vec<u8> = Vec::new();
    let alloc_reg = |free: &mut Vec<u8>, next: &mut usize| -> Option<u8> {
        if let Some(r) = free.pop() {
            Some(r)
        } else if *next < max_vregs {
            let r = *next as u8;
            *next += 1;
            Some(r)
        } else {
            None
        }
    };

    let mut released_at: HashSet<VReg> = HashSet::new();
    let is_dead_here = |vr: VReg, idx: usize, lu: &HashMap<VReg, usize>, bcast: &HashSet<VReg>, map: &HashMap<VReg, u8>| -> bool {
        !bcast.contains(&vr) && map.contains_key(&vr) && lu.get(&vr).copied() == Some(idx)
    };

    for (idx, op) in ops.iter().enumerate() {
        let mut reused_vr: Option<VReg> = None;
        match op {
            VecOp::LoadF32 { dst, .. } => {
                if !vreg_to_vec.contains_key(dst) {
                    let r = alloc_reg(&mut free_regs, &mut next_vec)?;
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::BinF32 { dst, op: bop, lhs, rhs } => {
                if !vreg_to_vec.contains_key(dst) {
                    let can_reuse_rhs = matches!(bop, BinOp::Add | BinOp::Mul);
                    let r = if is_dead_here(*lhs, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*lhs);
                        vreg_to_vec[lhs]
                    } else if can_reuse_rhs && is_dead_here(*rhs, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*rhs);
                        vreg_to_vec[rhs]
                    } else {
                        alloc_reg(&mut free_regs, &mut next_vec)?
                    };
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::FmaF32 { dst, a, b, c, .. } => {
                if !vreg_to_vec.contains_key(dst) {
                    // Prefer reusing a dead operand directly (`231` for `c`, `132` for `a`, `213` for `b` -> 0 `vmovaps`!)
                    let r = if is_dead_here(*c, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*c);
                        vreg_to_vec[c]
                    } else if is_dead_here(*a, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*a);
                        vreg_to_vec[a]
                    } else if is_dead_here(*b, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*b);
                        vreg_to_vec[b]
                    } else {
                        alloc_reg(&mut free_regs, &mut next_vec)?
                    };
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::StoreF32 { .. } | VecOp::BroadcastScalar { .. } => {}
        }
        // Release any dead operand registers NOT reused by `dst` so subsequent ops recycle them!
        let mut release = |vr: VReg| {
            if Some(vr) != reused_vr
                && is_dead_here(vr, idx, &last_use, &bcast_vregs, &vreg_to_vec)
                && released_at.insert(vr)
            {
                let r = vreg_to_vec[&vr];
                if !free_regs.contains(&r) {
                    free_regs.push(r);
                }
            }
        };
        match op {
            VecOp::StoreF32 { val, .. } => release(*val),
            VecOp::BinF32 { lhs, rhs, .. } => { release(*lhs); release(*rhs); }
            VecOp::FmaF32 { a, b, c, .. } => { release(*a); release(*b); release(*c); }
            _ => {}
        }
    }

    Some((vreg_to_vec, bcast_vregs, n_bcast, next_vec as u8))
}

/// Emit zero-copy `132`/`213`/`231` FMA/FMSUB/FNMADD instruction on ZMM/YMM/scalar SS!
fn emit_vec_fma_op(asm: &mut X86Asm, cpu: CpuTarget, scalar: bool, kind: FmaKind, d: u8, a: u8, b: u8, c: u8) {
    // 231: d = a*b ± d  (when d == c)
    // 132: d = d*b ± c  (when d == a)
    // 213: d = a*d ± c  (when d == b)
    let (form, s1, s2) = if d == c {
        (231u16, a, b)
    } else if d == a {
        (132u16, c, b)
    } else if d == b {
        (213u16, a, c)
    } else {
        if scalar {
            asm.movss_rr(d, c);
        } else if cpu == CpuTarget::Avx512 {
            asm.vmovaps_masked_zmm(d, c, 0);
        } else {
            asm.vmovaps_rr_ymm(d, c);
        }
        (231u16, a, b)
    };
    let opc = match (kind, form) {
        (FmaKind::Fma, 132) => 0x98u8,
        (FmaKind::Fma, 213) => 0xA8u8,
        (FmaKind::Fma, _) => 0xB8u8,
        (FmaKind::Fmsub, 132) => 0x9Au8,
        (FmaKind::Fmsub, 213) => 0xAAu8,
        (FmaKind::Fmsub, _) => 0xBAu8,
        (FmaKind::Fnmadd, 132) => 0x9Cu8,
        (FmaKind::Fnmadd, 213) => 0xACu8,
        (FmaKind::Fnmadd, _) => 0xBCu8,
    };
    if scalar {
        asm.vfma_ss(opc + 1, d, s1, s2);
    } else if cpu == CpuTarget::Avx512 {
        asm.vfma_ps_zmm(opc, d, s1, s2);
    } else {
        asm.vfma_ps_ymm(opc, d, s1, s2);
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

    // X86-005: General `@fast_math`-gated DAG FMA / FMSUB / FNMADD fusion + FMA-chain leaf reassociation!
    // Without `@fast_math`, strict IEEE-754 bit-exact separate ops are preserved untouched.
    let mut fused = ops;
    if f.fast_math {
        // Pass 1: General non-adjacent DAG contraction of single-use `Mul(a, b)` into `Add`/`Sub` -> `Fma`/`Fmsub`/`Fnmadd`!
        let mut use_cnt: HashMap<VReg, usize> = HashMap::new();
        let mut mul_defs: HashMap<VReg, (usize, VReg, VReg)> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            match op {
                VecOp::StoreF32 { val, .. } => *use_cnt.entry(*val).or_default() += 1,
                VecOp::BinF32 { dst, op: bop, lhs, rhs } => {
                    *use_cnt.entry(*lhs).or_default() += 1;
                    *use_cnt.entry(*rhs).or_default() += 1;
                    if *bop == BinOp::Mul {
                        mul_defs.insert(*dst, (idx, *lhs, *rhs));
                    }
                }
                _ => {}
            }
        }
        let mut dead_idx: HashSet<usize> = HashSet::new();
        let mut next_ops: Vec<Option<VecOp>> = fused.into_iter().map(Some).collect();
        for idx in 0..next_ops.len() {
            let repl = if let Some(VecOp::BinF32 { dst, op: bop, lhs, rhs }) = next_ops[idx].clone() {
                match bop {
                    BinOp::Add => {
                        if let Some(&(mi, a, b)) = mul_defs.get(&rhs) {
                            if use_cnt.get(&rhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::FmaF32 { dst, kind: FmaKind::Fma, a, b, c: lhs })
                            } else { None }
                        } else if let Some(&(mi, a, b)) = mul_defs.get(&lhs) {
                            if use_cnt.get(&lhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::FmaF32 { dst, kind: FmaKind::Fma, a, b, c: rhs })
                            } else { None }
                        } else { None }
                    }
                    BinOp::Sub => {
                        if let Some(&(mi, a, b)) = mul_defs.get(&lhs) {
                            if use_cnt.get(&lhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::FmaF32 { dst, kind: FmaKind::Fmsub, a, b, c: rhs })
                            } else { None }
                        } else if let Some(&(mi, a, b)) = mul_defs.get(&rhs) {
                            if use_cnt.get(&rhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::FmaF32 { dst, kind: FmaKind::Fnmadd, a, b, c: lhs })
                            } else { None }
                        } else { None }
                    }
                    _ => None,
                }
            } else { None };
            if let Some(new_op) = repl {
                next_ops[idx] = Some(new_op);
            }
        }
        fused = next_ops
            .into_iter()
            .enumerate()
            .filter_map(|(i, o)| if dead_idx.contains(&i) { None } else { o })
            .collect();

        // Pass 2: Algebraic `@fast_math` FMA-chain leaf reassociation:
        //   `Sub(root, r)` where `root = Fma(..., Fma(..., Mul(a, b)))` (single-use chain & `def(r) < def(leaf)`)
        //   => rewrite leaf `Mul(a, b)` into `Fmsub(a, b, r)` and forward `Sub`'s dst to `root`!
        let mut use_cnt2: HashMap<VReg, usize> = HashMap::new();
        let mut def_pos: HashMap<VReg, usize> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            match op {
                VecOp::LoadF32 { dst, .. } | VecOp::BroadcastScalar { dst, .. } => { def_pos.insert(*dst, idx); }
                VecOp::StoreF32 { val, .. } => *use_cnt2.entry(*val).or_default() += 1,
                VecOp::BinF32 { dst, lhs, rhs, .. } => {
                    def_pos.insert(*dst, idx);
                    *use_cnt2.entry(*lhs).or_default() += 1;
                    *use_cnt2.entry(*rhs).or_default() += 1;
                }
                VecOp::FmaF32 { dst, a, b, c, .. } => {
                    def_pos.insert(*dst, idx);
                    *use_cnt2.entry(*a).or_default() += 1;
                    *use_cnt2.entry(*b).or_default() += 1;
                    *use_cnt2.entry(*c).or_default() += 1;
                }
            }
        }
        let mut remap: HashMap<VReg, VReg> = HashMap::new();
        let mut remove_sub: HashSet<usize> = HashSet::new();
        let mut leaf_rewrites: HashMap<usize, VecOp> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            if let VecOp::BinF32 { dst, op: BinOp::Sub, lhs, rhs } = *op {
                // Walk single-use `Fma(..., c)` chain from `lhs` down to a single-use `Mul(a, b)` leaf
                let mut cur = lhs;
                let mut steps = 0usize;
                let mut leaf_idx: Option<(usize, VReg, VReg, VReg)> = None;
                while steps < 8 {
                    if use_cnt2.get(&cur).copied().unwrap_or(0) != 1 { break; }
                    let Some(&ci) = def_pos.get(&cur) else { break; };
                    if leaf_rewrites.contains_key(&ci) { break; }
                    match fused[ci] {
                        VecOp::FmaF32 { kind: FmaKind::Fma, c, .. } => {
                            cur = c;
                            steps += 1;
                        }
                        VecOp::BinF32 { dst: ld, op: BinOp::Mul, lhs: a, rhs: b } if steps > 0 => {
                            leaf_idx = Some((ci, ld, a, b));
                            break;
                        }
                        _ => break,
                    }
                }
                if let Some((li, ld, a, b)) = leaf_idx {
                    let rhs_def_before = def_pos.get(&rhs).map(|&rp| rp < li).unwrap_or(true);
                    if rhs_def_before {
                        leaf_rewrites.insert(li, VecOp::FmaF32 { dst: ld, kind: FmaKind::Fmsub, a, b, c: rhs });
                        remap.insert(dst, lhs);
                        remove_sub.insert(idx);
                    }
                }
            }
        }
        if !remove_sub.is_empty() {
            let resolve_r = |mut v: VReg, rm: &HashMap<VReg, VReg>| -> VReg {
                while let Some(&n) = rm.get(&v) { v = n; }
                v
            };
            fused = fused
                .into_iter()
                .enumerate()
                .filter_map(|(i, op)| {
                    if remove_sub.contains(&i) { return None; }
                    let op = leaf_rewrites.remove(&i).unwrap_or(op);
                    Some(match op {
                        VecOp::StoreF32 { base, col, val } => VecOp::StoreF32 { base, col, val: resolve_r(val, &remap) },
                        VecOp::BinF32 { dst, op: bop, lhs, rhs } => VecOp::BinF32 {
                            dst, op: bop, lhs: resolve_r(lhs, &remap), rhs: resolve_r(rhs, &remap),
                        },
                        VecOp::FmaF32 { dst, kind, a, b, c } => VecOp::FmaF32 {
                            dst, kind, a: resolve_r(a, &remap), b: resolve_r(b, &remap), c: resolve_r(c, &remap),
                        },
                        other => other,
                    })
                })
                .collect();
        }
        // Pass 3: Demand-schedule pre-store `LoadF32` right before its first consumer to overlap loads & FMAs!
        let first_store = fused.iter().position(|o| matches!(o, VecOp::StoreF32 { .. })).unwrap_or(fused.len());
        let mut pinned_loads: Vec<(VReg, VecOp)> = Vec::new();
        let mut remaining: Vec<VecOp> = Vec::with_capacity(fused.len());
        for (idx, op) in fused.into_iter().enumerate() {
            if idx < first_store {
                if let VecOp::LoadF32 { dst, .. } = op {
                    pinned_loads.push((dst, op));
                    continue;
                }
            }
            remaining.push(op);
        }
        let mut scheduled = Vec::with_capacity(remaining.len() + pinned_loads.len());
        for op in remaining {
            // Emit any pending load consumed by `op` immediately before `op`
            let mut needed: Vec<VReg> = Vec::new();
            match &op {
                VecOp::StoreF32 { val, .. } => needed.push(*val),
                VecOp::BinF32 { lhs, rhs, .. } => { needed.push(*lhs); needed.push(*rhs); }
                VecOp::FmaF32 { a, b, c, .. } => { needed.push(*a); needed.push(*b); needed.push(*c); }
                _ => {}
            }
            let mut i = 0;
            while i < pinned_loads.len() {
                if needed.contains(&pinned_loads[i].0) {
                    let (_, load_op) = pinned_loads.remove(i);
                    scheduled.push(load_op);
                } else {
                    i += 1;
                }
            }
            scheduled.push(op);
        }
        for (_, load_op) in pinned_loads {
            scheduled.push(load_op);
        }
        fused = scheduled;
    }
    // Classify every `(write_mem, other_mem)` pair using prover `AliasClass` + dominating `DisjointCheck`
    // + Law 3 entry `inout` parameter exclusivity. NEVER treat `(NoAlias, MayAlias)` as statically disjoint!
    let mut disjoint_pairs: HashSet<(VReg, VReg)> = HashSet::new();
    let dom_bbs = compute_dominators_of(f, header);
    for &dbb in &dom_bbs {
        if let Some(blk) = f.blocks.get(dbb as usize) {
            for inst in &blk.insts {
                if let MirInst::DisjointCheck { a, b, .. } = *inst {
                    disjoint_pairs.insert((a, b));
                    disjoint_pairs.insert((b, a));
                }
            }
        }
    }
    // Seed entry parameter exclusivity (Law 3 enforced at every call site by the prover!)
    for (i, pi) in f.params.iter().enumerate() {
        let pi_buf = matches!(pi.ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. });
        if !pi_buf { continue; }
        for (j, pj) in f.params.iter().enumerate() {
            if i == j { continue; }
            let pj_buf = matches!(pj.ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. });
            if pj_buf && (pi.is_inout || pj.is_inout) {
                disjoint_pairs.insert((pi.vreg, pj.vreg));
                disjoint_pairs.insert((pj.vreg, pi.vreg));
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
                (AliasClass::NoAlias(_), AliasClass::MayAlias) => false,
                (AliasClass::MayAlias, AliasClass::NoAlias(_)) => false,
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

    // Strict non-modulo vector register budget check with dead-register recycling BEFORE accepting vectorization!
    let max_vregs: usize = if cpu == CpuTarget::Avx512 && overlap_guards.is_empty() { 32 } else { 16 };
    plan_vec_loop_regs(&fused, max_vregs)?;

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
    let max_vregs: usize = if cpu == CpuTarget::Avx512 && info.overlap_guards.is_empty() { 32 } else { 16 };

    let (vreg_to_vec, bcast_vregs, n_bcast, next_vec) = plan_vec_loop_regs(&info.body_ops, max_vregs)
        .ok_or_else(|| "vector loop register budget exceeded".to_string())?;

    let ptr_regs = [Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::R12, Reg::R14, Reg::R15, Reg::R13];
    let mut col_to_gpr: HashMap<(VReg, Option<u32>), Reg> = HashMap::new();

    for inst in &f.blocks[info.body_bb as usize].insts {
        if let MirInst::ConstFloat { dst, bits, .. } = inst {
            asm.mov_ri64(Reg::Rax, *bits);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
    }

    // Broadcast loop-invariant scalars into their assigned vector registers
    let mut emitted_bcast: HashSet<VReg> = HashSet::new();
    for op in &info.body_ops {
        if let VecOp::BroadcastScalar { dst, src } = op {
            if emitted_bcast.insert(*dst) {
                let vr = vreg_to_vec[dst];
                asm.movss_load(vr, Reg::Rbp, layout.slot_off[*src as usize]);
                if cpu == CpuTarget::Avx512 { asm.vbroadcastss_zmm(vr, vr); } else { asm.vbroadcastss_ymm(vr, vr); }
            }
        }
    }

    // Load column base pointers into pinned pointer GPRs
    for op in &info.body_ops {
        match op {
            VecOp::LoadF32 { base, col, .. } | VecOp::StoreF32 { base, col, .. } => {
                if !col_to_gpr.contains_key(&(*base, *col)) {
                    let r = ptr_regs[col_to_gpr.len() % ptr_regs.len()];
                    load_base_ptr(asm, layout, *base, *col, r);
                    col_to_gpr.insert((*base, *col), r);
                }
            }
            _ => {}
        }
    }

    // R3-4 (F15.a): Materialize literal/register loop bounds via `read_gpr`!
    let iv_r = layout.read_gpr(asm, info.iv, Reg::Rbx);
    if iv_r != Reg::Rbx { asm.mov_rr(Reg::Rbx, iv_r); }
    let end_r = layout.read_gpr(asm, info.end, Reg::Rsi);
    if end_r != Reg::Rsi { asm.mov_rr(Reg::Rsi, end_r); }

    // 2× Unrolled Vector Main Loop on BOTH AVX-512 (32 f32/iter) AND AVX2 (16 f32/iter)!
    let n_non_bcast = next_vec.saturating_sub(n_bcast);
    let can_unroll2 = (n_bcast as usize + 2 * n_non_bcast as usize) <= max_vregs;
    let copy2_delta: u8 = if cpu == CpuTarget::Avx512 && next_vec <= 16 && max_vregs >= 32 { 16 } else { n_non_bcast };
    let unroll2_disp: i32 = lanes * 4;
    let unroll2_lbl = asm.new_label();
    let vec_loop_lbl = asm.new_label();
    let tail_lbl = asm.new_label();
    let scalar_fallback_lbl = asm.new_label();
    let done_lbl = asm.new_label();
    let zero_trip_lbl = asm.new_label();

    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, zero_trip_lbl);

    if !info.overlap_guards.is_empty() {
        asm.mov_rr(Reg::Rcx, Reg::Rsi);
        asm.sub_rr(Reg::Rcx, Reg::Rbx);
        asm.shift_imm(4, Reg::Rcx, 2, true);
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

    // X86-005: Use byte-scaled index (`scale = 1`, `rbx = iv * 4`, `rdx = end * 4`) inside 2× & 1× vector loops
    // to eliminate complex 3-source `[base + idx*4 + disp]` AGU latency stalls on Zen 2 & Zen 4!
    let vec_bytes: i32 = lanes * 4;
    let unroll2_bytes: i32 = lanes * 8;
    asm.shift_imm(4, Reg::Rbx, 2, true); // rbx = iv_bytes
    asm.mov_rr(Reg::Rdx, Reg::Rsi);
    asm.shift_imm(4, Reg::Rdx, 2, true); // rdx = end_bytes

    if can_unroll2 {
        let u2_skip = asm.new_label();
        asm.mov_rr(Reg::Rax, Reg::Rdx);
        asm.sub_rr(Reg::Rax, Reg::Rbx);
        asm.cmp_ri32(Reg::Rax, unroll2_bytes);
        asm.jcc(Cond::B, u2_skip);
        asm.mov_rr(Reg::Rdi, Reg::Rdx);
        asm.sub_ri32(Reg::Rdi, unroll2_bytes);
        asm.align16_anchor();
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
                        let _ = asm.vmov_load_sib_scale_zmm(vreg_to_vec[dst], p, Reg::Rbx, 1, 0, false, 0, false);
                        let _ = asm.vmov_load_sib_scale_zmm(reg2(dst), p, Reg::Rbx, 1, unroll2_disp, false, 0, false);
                    } else {
                        let _ = asm.vmov_load_sib_scale_ymm(vreg_to_vec[dst], p, Reg::Rbx, 1, 0);
                        let _ = asm.vmov_load_sib_scale_ymm(reg2(dst), p, Reg::Rbx, 1, unroll2_disp);
                    }
                }
                VecOp::StoreF32 { base, col, val } => {
                    let p = col_to_gpr[&(*base, *col)];
                    if cpu == CpuTarget::Avx512 {
                        let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, vreg_to_vec[val], false, 0);
                        let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, unroll2_disp, reg2(val), false, 0);
                    } else {
                        let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, 0, vreg_to_vec[val]);
                        let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, unroll2_disp, reg2(val));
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
                VecOp::FmaF32 { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    emit_vec_fma_op(asm, cpu, false, *kind, reg2(dst), reg2(a), reg2(b), reg2(c));
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, unroll2_bytes);
        asm.cmp_rr(Reg::Rbx, Reg::Rdi);
        asm.jcc(Cond::Be, unroll2_lbl);
        asm.bind_label(u2_skip);
    }

    // 1× Vector Loop (scale = 1 byte offset)
    let tail_convert_lbl = asm.new_label();
    asm.mov_rr(Reg::Rax, Reg::Rdx);
    asm.sub_rr(Reg::Rax, Reg::Rbx);
    asm.cmp_ri32(Reg::Rax, vec_bytes);
    asm.jcc(Cond::B, tail_convert_lbl);
    asm.mov_rr(Reg::Rdi, Reg::Rdx);
    asm.sub_ri32(Reg::Rdi, vec_bytes);

    asm.align16_anchor();
    asm.bind_label(vec_loop_lbl);
    for op in &info.body_ops {
        match op {
            VecOp::LoadF32 { dst, base, col } => {
                let p = col_to_gpr[&(*base, *col)];
                let v = vreg_to_vec[dst];
                if cpu == CpuTarget::Avx512 { let _ = asm.vmov_load_sib_scale_zmm(v, p, Reg::Rbx, 1, 0, false, 0, false); }
                else { let _ = asm.vmov_load_sib_scale_ymm(v, p, Reg::Rbx, 1, 0); }
            }
            VecOp::StoreF32 { base, col, val } => {
                let p = col_to_gpr[&(*base, *col)];
                let v = vreg_to_vec[val];
                if cpu == CpuTarget::Avx512 { let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, v, false, 0); }
                else { let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, 0, v); }
            }
            VecOp::BinF32 { dst, op, lhs, rhs } => {
                let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                if cpu == CpuTarget::Avx512 { asm.vps_bin_zmm(opc, d, l, r); }
                else { asm.vps_bin_ymm(opc, d, l, r); }
            }
            VecOp::FmaF32 { dst, kind, a, b, c } => {
                emit_vec_fma_op(asm, cpu, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
            }
            VecOp::BroadcastScalar { .. } => {}
        }
    }
    asm.add_ri32(Reg::Rbx, vec_bytes);
    asm.cmp_rr(Reg::Rbx, Reg::Rdi);
    asm.jcc(Cond::Be, vec_loop_lbl);

    // Convert byte offset back to element index before tail
    asm.bind_label(tail_convert_lbl);
    asm.shift_imm(5, Reg::Rbx, 2, true); // rbx >>= 2

    // Tail handling (AVX-512 fault-suppressing `{k1}{z}` vs AVX2 exact scalar remainder)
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
                VecOp::FmaF32 { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.jmp(done_lbl);
    }

    // Exact sequential scalar loop: used BOTH as AVX2 remainder tail AND as P0-01 overlap fallback!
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
                    if d == r && d != l && matches!(op, BinOp::Add | BinOp::Mul) {
                        match op { BinOp::Add => asm.addss(d, l), _ => asm.mulss(d, l) }
                    } else {
                        if d != l { asm.movss_rr(d, l); }
                        match op { BinOp::Add => asm.addss(d, r), BinOp::Sub => asm.subss(d, r), BinOp::Mul => asm.mulss(d, r), _ => asm.divss(d, r) }
                    }
                }
                VecOp::FmaF32 { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, true, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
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
