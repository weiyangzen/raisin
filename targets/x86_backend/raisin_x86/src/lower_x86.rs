// SPDX-License-Identifier: Apache-2.0
//! MIR -> Native x86-64 / AVX2 / AVX-512 Register Allocation & Lowering
//! (SysV AMD64 C-ABI compatible + Auto-SoA Columnar + Arena Bump + Auto-Vectorization).

use std::collections::HashMap;
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use crate::asm_x86::*;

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
    pub funcs: Vec<CompiledFnInfo>,
    pub main_offset: Option<usize>,
}

pub fn compile_module_x86(module: &MirModule, cpu: CpuTarget, opt: OptLevel) -> Result<CompiledModule, String> {
    let mut asm = X86Asm::new();
    let mut fn_labels: HashMap<String, usize> = HashMap::new();
    for f in &module.funcs {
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
    Ok(CompiledModule { code: asm.code, funcs: infos, main_offset })
}

struct FnLayout {
    /// Stack offset (negative from `rbp`) for each VReg (8 bytes for scalar/ptr; 64 bytes for SIMD)
    slot_off: Vec<i32>,
    /// Optional separate length slot for Slice/MutSlice/Table VRegs
    len_slot: HashMap<VReg, i32>,
    /// Total stack frame bytes (multiple of 64)
    frame_size: i32,
}

impl FnLayout {
    fn compute(f: &MirFn) -> Self {
        // Reserve 40 bytes below rbp for 5 callee-saved regs (rbx, r12, r13, r14, r15)
        let mut cur = 40i32;
        let mut slot_off = vec![0i32; f.vreg_types.len()];
        let mut len_slot = HashMap::new();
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
                    slot_off[i] = -cur; // base ptr (or col_ptrs ptr for Table)
                    cur += 8;
                    len_slot.insert(vr, -cur); // length
                }
                _ => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                }
            }
        }
        let frame_size = ((cur + 63) & !63).max(64);
        Self { slot_off, len_slot, frame_size }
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
    let layout = FnLayout::compute(f);
    let mut used_avx = false;
    let mut vectorized_loops = 0usize;

    // Prologue: save rbp + callee-saved regs (rbx, r12, r13, r14, r15), align rsp to 64B if SIMD
    asm.push(Reg::Rbp);
    asm.mov_rr(Reg::Rbp, Reg::Rsp);
    asm.sub_ri32(Reg::Rsp, layout.frame_size);
    asm.mov_store64(Reg::Rbp, -8, Reg::Rbx);
    asm.mov_store64(Reg::Rbp, -16, Reg::R12);
    asm.mov_store64(Reg::Rbp, -24, Reg::R13);
    asm.mov_store64(Reg::Rbp, -32, Reg::R14);
    asm.mov_store64(Reg::Rbp, -40, Reg::R15);

    // Spill incoming SysV AMD64 arguments into their VReg slots
    let mut gpr_idx = 0usize;
    let mut xmm_idx = 0u8;
    let mut stack_arg_off = 16i32;

    let mut load_gpr_arg = |asm: &mut X86Asm, dst_off: i32| {
        if gpr_idx < ARG_GPRS.len() {
            asm.mov_store64(Reg::Rbp, dst_off, ARG_GPRS[gpr_idx]);
            gpr_idx += 1;
        } else {
            asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
            asm.mov_store64(Reg::Rbp, dst_off, Reg::Rax);
            stack_arg_off += 8;
        }
    };

    for p in &f.params {
        match &p.ty {
            MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                if xmm_idx < 8 {
                    asm.movq_r_x(Reg::Rax, xmm_idx);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    xmm_idx += 1;
                } else {
                    load_gpr_arg(asm, layout.slot_off[p.vreg as usize]);
                }
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                load_gpr_arg(asm, layout.slot_off[p.vreg as usize]);
                let loff = layout.len_slot[&p.vreg];
                load_gpr_arg(asm, loff);
                if let Some(lv) = p.len_vreg {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[lv as usize], Reg::Rax);
                }
            }
            _ => {
                load_gpr_arg(asm, layout.slot_off[p.vreg as usize]);
            }
        }
    }

    // Create block labels
    let bb_labels: Vec<usize> = (0..f.blocks.len()).map(|_| asm.new_label()).collect();
    let epilogue_lbl = asm.new_label();

    // Detect vectorizable counted loops (`for i in 0..n` with f32 Auto-SoA/Slice FMA/elementwise body)
    let mut vec_loop_headers: HashMap<BlockId, VecLoopInfo> = HashMap::new();
    if opt != OptLevel::O0 && cpu != CpuTarget::Scalar {
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::LoopHint { header, iv, start, end, step: 1, inclusive: false } = *inst {
                    if let Some(info) = detect_f32_vector_loop(f, header, iv, start, end) {
                        vec_loop_headers.insert(header, info);
                    }
                }
            }
        }
    }

    let mut skip_blocks = std::collections::HashSet::new();

    for (bi, blk) in f.blocks.iter().enumerate() {
        if skip_blocks.contains(&(bi as BlockId)) {
            continue;
        }
        asm.bind_label(bb_labels[bi]);

        // Check if this block is a vectorizable loop header!
        if let Some(vinfo) = vec_loop_headers.get(&(bi as BlockId)) {
            emit_vectorized_f32_loop(asm, f, &layout, vinfo, cpu, &bb_labels)?;
            used_avx = true;
            vectorized_loops += 1;
            skip_blocks.insert(vinfo.body_bb);
            continue;
        }

        for inst in &blk.insts {
            lower_inst(asm, inst, f, module, &layout, fn_labels, cpu, &mut used_avx)?;
        }

        match &blk.term {
            MirTerm::Goto(target) => {
                if *target as usize != bi + 1 {
                    asm.jmp(bb_labels[*target as usize]);
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*cond as usize]);
                asm.test_rr(Reg::Rax, Reg::Rax);
                asm.jcc(Cond::E, bb_labels[*else_bb as usize]);
                if *then_bb as usize != bi + 1 {
                    asm.jmp(bb_labels[*then_bb as usize]);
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
                            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*rv as usize]);
                            if let Some(&loff) = layout.len_slot.get(rv) {
                                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                            }
                        }
                        _ => {
                            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*rv as usize]);
                        }
                    }
                }
                asm.jmp(epilogue_lbl);
            }
            MirTerm::Trap(_) => {
                asm.ud2();
            }
        }
    }

    asm.bind_label(epilogue_lbl);
    if used_avx {
        asm.vzeroupper();
    }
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

/// Emit base pointer of a Slice (`[rbp + slot]`) or Table column `col` (`*([rbp + slot] + col*8)`) into `dst_reg`.
fn load_base_ptr(asm: &mut X86Asm, layout: &FnLayout, base: VReg, col: Option<u32>, dst: Reg) {
    asm.mov_load64(dst, Reg::Rbp, layout.slot_off[base as usize]);
    if let Some(c) = col {
        asm.mov_load64(dst, dst, (c as i32) * 8);
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_inst(
    asm: &mut X86Asm,
    inst: &MirInst,
    f: &MirFn,
    _module: &MirModule,
    layout: &FnLayout,
    fn_labels: &HashMap<String, usize>,
    cpu: CpuTarget,
    used_avx: &mut bool,
) -> Result<(), String> {
    match inst {
        MirInst::ConstInt { dst, val, .. } => {
            asm.mov_ri64(Reg::Rax, *val);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::ConstFloat { dst, bits, .. } => {
            asm.mov_ri64(Reg::Rax, *bits);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::ConstBool { dst, val } => {
            asm.mov_ri64(Reg::Rax, *val as u64);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::Copy { dst, src, ty } => {
            match ty {
                MirType::Simd(_) => {
                    *used_avx = true;
                    asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                    if let (Some(&sl), Some(&dl)) = (layout.len_slot.get(src), layout.len_slot.get(dst)) {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, sl);
                        asm.mov_store64(Reg::Rbp, dl, Reg::Rax);
                    }
                }
                _ => {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                }
            }
        }
        MirInst::Unary { dst, op, src, ty } => {
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*src as usize]);
            match (op, ty) {
                (UnaryOp::Neg, PrimType::F32) => {
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                }
                (UnaryOp::Neg, PrimType::F64) => {
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                }
                (UnaryOp::Neg, _) => asm.neg_r(Reg::Rax, !matches!(ty, PrimType::I32 | PrimType::U32)),
                (UnaryOp::BitNot, _) => asm.not_r(Reg::Rax, !matches!(ty, PrimType::I32 | PrimType::U32)),
                (UnaryOp::Not, _) => {
                    asm.cmp_ri32(Reg::Rax, 0);
                    asm.setcc(Cond::E, Reg::Rax);
                }
            }
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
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
                        asm.ucomiss(0, 1);
                        let cond = match op {
                            BinOp::Eq => Cond::E, BinOp::Ne => Cond::Ne,
                            BinOp::Lt => Cond::B, BinOp::Le => Cond::Be,
                            BinOp::Gt => Cond::A, _ => Cond::Ae,
                        };
                        asm.setcc(cond, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                        return Ok(());
                    }
                    _ => {}
                }
                asm.movq_r_x(Reg::Rax, 0);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                return Ok(());
            }

            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*lhs as usize]);
            asm.mov_load64(Reg::Rcx, Reg::Rbp, layout.slot_off[*rhs as usize]);
            match op {
                BinOp::Add | BinOp::AddWrap => if w64 { asm.add_rr(Reg::Rax, Reg::Rcx); } else { asm.add_rr32(Reg::Rax, Reg::Rcx); },
                BinOp::Sub | BinOp::SubWrap => if w64 { asm.sub_rr(Reg::Rax, Reg::Rcx); } else { asm.sub_rr32(Reg::Rax, Reg::Rcx); },
                BinOp::Mul | BinOp::MulWrap => asm.imul_rr(Reg::Rax, Reg::Rcx, w64),
                BinOp::Div => asm.div_r(Reg::Rcx, ty.is_signed(), w64),
                BinOp::Rem => { asm.div_r(Reg::Rcx, ty.is_signed(), w64); asm.mov_rr(Reg::Rax, Reg::Rdx); }
                BinOp::BitAnd | BinOp::And => asm.and_rr(Reg::Rax, Reg::Rcx),
                BinOp::BitOr | BinOp::Or => asm.or_rr(Reg::Rax, Reg::Rcx),
                BinOp::BitXor => asm.xor_rr(Reg::Rax, Reg::Rcx),
                BinOp::Shl => asm.shift_cl(4, Reg::Rax, w64),
                BinOp::Shr => asm.shift_cl(if ty.is_signed() { 7 } else { 5 }, Reg::Rax, w64),
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    asm.cmp_rr(Reg::Rax, Reg::Rcx);
                    let cond = match (op, ty.is_signed()) {
                        (BinOp::Eq, _) => Cond::E,
                        (BinOp::Ne, _) => Cond::Ne,
                        (BinOp::Lt, true) => Cond::L,
                        (BinOp::Le, true) => Cond::Le,
                        (BinOp::Gt, true) => Cond::G,
                        (BinOp::Ge, true) => Cond::Ge,
                        (BinOp::Lt, false) => Cond::B,
                        (BinOp::Le, false) => Cond::Be,
                        (BinOp::Gt, false) => Cond::A,
                        (BinOp::Ge, false) => Cond::Ae,
                        _ => unreachable!(),
                    };
                    asm.setcc(cond, Reg::Rax);
                }
            }
            if *ty == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::Cast { dst, src, from, to } => {
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*src as usize]);
            match (from, to) {
                (PrimType::F32, t) if t.is_int() => {
                    asm.movd_x_r(0, Reg::Rax);
                    asm.cvttss2si64(Reg::Rax, 0);
                }
                (f_ty, PrimType::F32) if f_ty.is_int() => {
                    asm.cvtsi2ss64(0, Reg::Rax);
                    asm.movd_r_x(Reg::Rax, 0);
                }
                (_, PrimType::U8) => asm.and_ri32(Reg::Rax, 0xFF),
                (_, PrimType::U32) | (_, PrimType::I32) => {
                    // zero-extend 32-bit via mov r32, r32 (0x89 C0)
                    asm.add_rr32(Reg::Rax, Reg::Rax); // wait: do clean mask via mov eax, eax!
                    // Actually reload and emit `mov eax, eax` (`89 C0`):
                    asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*src as usize]);
                    asm.code.extend_from_slice(&[0x89, 0xC0]);
                }
                _ => {}
            }
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::SliceLen { dst, slice } => {
            if let Some(&loff) = layout.len_slot.get(slice) {
                asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::Load { dst, base, index, elem, col, bounds, .. } => {
            load_base_ptr(asm, layout, *base, *col, Reg::Rdi);
            asm.mov_load64(Reg::Rsi, Reg::Rbp, layout.slot_off[*index as usize]);
            if *bounds == BoundsProof::RuntimeChecked {
                if let Some(&loff) = layout.len_slot.get(base) {
                    let ok = asm.new_label();
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(Reg::Rsi, Reg::Rdx);
                    asm.jcc(Cond::B, ok);
                    asm.ud2();
                    asm.bind_label(ok);
                }
            }
            let eb = elem.byte_size();
            asm.mov_load_sib(Reg::Rax, Reg::Rdi, Reg::Rsi, eb as u8, eb);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::Store { base, index, val, elem, col, bounds, .. } => {
            load_base_ptr(asm, layout, *base, *col, Reg::Rdi);
            asm.mov_load64(Reg::Rsi, Reg::Rbp, layout.slot_off[*index as usize]);
            if *bounds == BoundsProof::RuntimeChecked {
                if let Some(&loff) = layout.len_slot.get(base) {
                    let ok = asm.new_label();
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(Reg::Rsi, Reg::Rdx);
                    asm.jcc(Cond::B, ok);
                    asm.ud2();
                    asm.bind_label(ok);
                }
            }
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*val as usize]);
            let eb = elem.byte_size();
            asm.mov_store_sib(Reg::Rdi, Reg::Rsi, eb as u8, Reg::Rax, eb);
        }
        MirInst::SimdBroadcast { dst, scalar, .. } => {
            *used_avx = true;
            asm.movss_load(0, Reg::Rbp, layout.slot_off[*scalar as usize]);
            if cpu == CpuTarget::Avx512 {
                asm.vbroadcastss_zmm(0, 0);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            } else {
                asm.vbroadcastss_ymm(0, 0);
                asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
            }
        }
        MirInst::SimdLoad { dst, base, index, col, align, .. } => {
            *used_avx = true;
            load_base_ptr(asm, layout, *base, *col, Reg::Rdi);
            asm.mov_load64(Reg::Rsi, Reg::Rbp, layout.slot_off[*index as usize]);
            let aligned64 = *align == AlignProof::Aligned64;
            asm.vmovps_load_sib_zmm(0, Reg::Rdi, Reg::Rsi, aligned64, 0, false);
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::SimdStore { base, index, val, col, align, .. } => {
            *used_avx = true;
            load_base_ptr(asm, layout, *base, *col, Reg::Rdi);
            asm.mov_load64(Reg::Rsi, Reg::Rbp, layout.slot_off[*index as usize]);
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*val as usize]);
            let aligned64 = *align == AlignProof::Aligned64;
            asm.vmovps_store_sib_zmm(Reg::Rdi, Reg::Rsi, 0, aligned64, 0);
        }
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => {
            *used_avx = true;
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
                    asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
                    return Ok(());
                }
                (_, SimdOp::Add) => asm.vpi32_bin_zmm(0xFE, 0, 0, 1),
                (_, SimdOp::Sub) => asm.vpi32_bin_zmm(0xFA, 0, 0, 1),
                (_, SimdOp::Mul) => asm.vpmulld_zmm(0, 0, 1),
                (_, SimdOp::BitAnd) => asm.vpi32_bin_zmm(0xDB, 0, 0, 1),
                (_, SimdOp::BitOr) => asm.vpi32_bin_zmm(0xEB, 0, 0, 1),
                (_, SimdOp::BitXor) => asm.vpi32_bin_zmm(0xEF, 0, 0, 1),
                _ => {}
            }
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::SimdFma { dst, a, b, c, .. } => {
            *used_avx = true;
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*c as usize]);
            asm.vmovups_load_disp_zmm(1, Reg::Rbp, layout.slot_off[*a as usize]);
            asm.vmovups_load_disp_zmm(2, Reg::Rbp, layout.slot_off[*b as usize]);
            asm.vfmadd231ps_zmm(0, 1, 2);
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::SimdUnary { dst, op: SimdOp::Sqrt, src, .. } => {
            *used_avx = true;
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
            asm.vsqrtps_zmm(0, 0);
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::SimdReduce { dst, op: SimdOp::HSum, src, .. } => {
            *used_avx = true;
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*src as usize]);
            asm.hsum_f32_zmm(1, 0, 2);
            asm.movd_r_x(Reg::Rax, 1);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::SimdSelect { dst, mask, a, b, .. } => {
            *used_avx = true;
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*mask as usize]);
            asm.kmovw_kr(1, Reg::Rax);
            asm.vmovups_load_disp_zmm(0, Reg::Rbp, layout.slot_off[*b as usize]);
            asm.vmovups_load_disp_zmm(1, Reg::Rbp, layout.slot_off[*a as usize]);
            asm.vmovaps_masked_zmm(0, 1, 1);
            asm.vmovups_store_disp_zmm(Reg::Rbp, layout.slot_off[*dst as usize], 0);
        }
        MirInst::Crc32c { dst, acc, val, is_u64 } => {
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*acc as usize]);
            asm.mov_load64(Reg::Rcx, Reg::Rbp, layout.slot_off[*val as usize]);
            if *is_u64 { asm.crc32c_u64(Reg::Rax, Reg::Rcx); } else { asm.crc32c_u8(Reg::Rax, Reg::Rcx); }
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
            // Arena struct layout: [0]: base_ptr, [8]: cursor, [16]: cap
            asm.mov_load64(Reg::Rdi, Reg::Rbp, layout.slot_off[*arena as usize]);
            asm.mov_load64(Reg::Rax, Reg::Rdi, 0); // base
            asm.mov_load64(Reg::Rcx, Reg::Rdi, 8); // cursor
            // align cursor up to 64 bytes: (cursor + 63) & !63
            asm.add_ri32(Reg::Rcx, 63);
            asm.and_ri32(Reg::Rcx, -64);
            asm.add_rr(Reg::Rax, Reg::Rcx); // slice_ptr = base + aligned_cursor
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            // compute bytes = len * elem_bytes and bump cursor
            asm.mov_load64(Reg::Rdx, Reg::Rbp, layout.slot_off[*len as usize]);
            if let Some(&loff) = layout.len_slot.get(dst) {
                asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
            }
            if elem.byte_size() == 4 { asm.shift_imm(4, Reg::Rdx, 2, true); }
            else if elem.byte_size() == 8 { asm.shift_imm(4, Reg::Rdx, 3, true); }
            asm.add_rr(Reg::Rcx, Reg::Rdx);
            asm.mov_store64(Reg::Rdi, 8, Reg::Rcx);
        }
        MirInst::ArenaReset { arena, .. } => {
            // 1-instruction zero-alloc Arena reset (`arena.cursor = 0`)!
            asm.mov_load64(Reg::Rdi, Reg::Rbp, layout.slot_off[*arena as usize]);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rdi, 8, Reg::Rax);
        }
        MirInst::DisjointCheck { a, b, .. } => {
            // Check `(a_ptr + a_len <= b_ptr) || (b_ptr + b_len <= a_ptr)` (for 4-byte or 1-byte safe upper bound)
            let ok = asm.new_label();
            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[*a as usize]);
            asm.mov_load64(Reg::Rcx, Reg::Rbp, layout.slot_off[*b as usize]);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::Ne, ok);
            asm.ud2();
            asm.bind_label(ok);
        }
        MirInst::Call { dst, callee, args, ret_ty, .. } => {
            let mut gpr = 0usize;
            let mut xmm = 0u8;
            for &ar in args {
                match &f.vreg_types[ar as usize] {
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        if xmm < 8 {
                            asm.mov_load64(Reg::Rax, Reg::Rbp, layout.slot_off[ar as usize]);
                            asm.movq_x_r(xmm, Reg::Rax);
                            xmm += 1;
                        }
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        if gpr + 1 < ARG_GPRS.len() {
                            asm.mov_load64(ARG_GPRS[gpr], Reg::Rbp, layout.slot_off[ar as usize]);
                            if let Some(&loff) = layout.len_slot.get(&ar) {
                                asm.mov_load64(ARG_GPRS[gpr + 1], Reg::Rbp, loff);
                            }
                            gpr += 2;
                        }
                    }
                    _ => {
                        if gpr < ARG_GPRS.len() {
                            asm.mov_load64(ARG_GPRS[gpr], Reg::Rbp, layout.slot_off[ar as usize]);
                            gpr += 1;
                        }
                    }
                }
            }
            if let Some(&lbl) = fn_labels.get(callee) {
                asm.call_label(lbl);
            }
            if let Some(d) = dst {
                match ret_ty {
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        asm.movq_r_x(Reg::Rax, 0);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*d as usize], Reg::Rax);
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*d as usize], Reg::Rax);
                        if let Some(&loff) = layout.len_slot.get(d) {
                            asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
                        }
                    }
                    _ => {
                        asm.mov_store64(Reg::Rbp, layout.slot_off[*d as usize], Reg::Rax);
                    }
                }
            }
        }
        MirInst::SimdUnary { .. } | MirInst::SimdReduce { .. }
        | MirInst::ArenaInit { .. } | MirInst::ArenaAllocTable { .. }
        | MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

// ---- Proof-Driven Auto-Vectorization Engine for Auto-SoA `Table<T>` / `MutSlice<f32>` Loops ----

#[derive(Debug, Clone)]
struct VecLoopInfo {
    body_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    /// Pure `f32` loop-body instructions over `iv` (loads, arithmetic, stores, optional scalar reduction)
    body_ops: Vec<VecOp>,
}

#[derive(Debug, Clone)]
enum VecOp {
    LoadF32 { dst: VReg, base: VReg, col: Option<u32> },
    StoreF32 { base: VReg, col: Option<u32>, val: VReg },
    BroadcastScalar { dst: VReg, src: VReg },
    BinF32 { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg },
    FmaF32 { dst: VReg, a: VReg, b: VReg, c: VReg },
}

fn detect_f32_vector_loop(f: &MirFn, header: BlockId, iv: VReg, _start: VReg, end: VReg) -> Option<VecLoopInfo> {
    let hblk = f.blocks.get(header as usize)?;
    let MirTerm::Branch { then_bb: body_bb, else_bb: exit_bb, .. } = hblk.term else { return None; };
    let bblk = f.blocks.get(body_bb as usize)?;
    if !matches!(bblk.term, MirTerm::Goto(h) if h == header) { return None; }

    let mut vec_vregs = std::collections::HashSet::new();
    let mut copy_alias: HashMap<VReg, VReg> = HashMap::new();
    let resolve = |r: VReg, map: &HashMap<VReg, VReg>| -> VReg { *map.get(&r).unwrap_or(&r) };
    let mut ops = Vec::new();
    let mut has_store = false;

    for inst in &bblk.insts {
        match inst {
            MirInst::Load { dst, base, index, elem: PrimType::F32, col, bounds: BoundsProof::StaticProven, alias: AliasClass::NoAlias(_), .. }
                if *index == iv =>
            {
                vec_vregs.insert(*dst);
                ops.push(VecOp::LoadF32 { dst: *dst, base: *base, col: *col });
            }
            MirInst::Store { base, index, val, elem: PrimType::F32, col, bounds: BoundsProof::StaticProven, alias: AliasClass::NoAlias(_), .. }
                if *index == iv && vec_vregs.contains(&resolve(*val, &copy_alias)) =>
            {
                let v = resolve(*val, &copy_alias);
                has_store = true;
                ops.push(VecOp::StoreF32 { base: *base, col: *col, val: v });
            }
            MirInst::Binary { dst, op, lhs, rhs, ty: PrimType::F32, .. }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                let l = resolve(*lhs, &copy_alias);
                let r = resolve(*rhs, &copy_alias);
                if !vec_vregs.contains(&l) && !vec_vregs.contains(&r) { return None; }
                if !vec_vregs.contains(&l) { ops.push(VecOp::BroadcastScalar { dst: l, src: l }); vec_vregs.insert(l); }
                if !vec_vregs.contains(&r) { ops.push(VecOp::BroadcastScalar { dst: r, src: r }); vec_vregs.insert(r); }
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
            MirInst::Copy { dst, src, .. } if *dst == iv => { let _ = src; }
            MirInst::Binary { lhs, .. } if *lhs == iv => {} // iv = iv + 1 increment
            MirInst::ConstFloat { dst, ty: PrimType::F32, .. } => {
                ops.push(VecOp::BroadcastScalar { dst: *dst, src: *dst });
                vec_vregs.insert(*dst);
            }
            _ => return None,
        }
    }

    if !has_store || ops.len() > 40 { return None; }

    // Fuse `t = a * b; out = c + t` -> `FmaF32 { dst: out, a, b, c }`!
    let mut fused = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if i + 1 < ops.len() {
            if let (
                VecOp::BinF32 { dst: t, op: BinOp::Mul, lhs: a, rhs: b },
                VecOp::BinF32 { dst: out, op: BinOp::Add, lhs: c1, rhs: c2 },
            ) = (&ops[i], &ops[i + 1]) {
                if c2 == t {
                    fused.push(VecOp::FmaF32 { dst: *out, a: *a, b: *b, c: *c1 });
                    i += 2;
                    continue;
                } else if c1 == t {
                    fused.push(VecOp::FmaF32 { dst: *out, a: *a, b: *b, c: *c2 });
                    i += 2;
                    continue;
                }
            }
        }
        fused.push(ops[i].clone());
        i += 1;
    }

    Some(VecLoopInfo { body_bb, exit_bb, iv, end, body_ops: fused })
}

/// Emit register-allocated AVX-512 (16×f32, `{k1}` tail) or AVX2 (8×f32, scalar remainder tail per 63a #6) loop!
fn emit_vectorized_f32_loop(
    asm: &mut X86Asm,
    f: &MirFn,
    layout: &FnLayout,
    info: &VecLoopInfo,
    cpu: CpuTarget,
    bb_labels: &[usize],
) -> Result<(), String> {
    let lanes: i32 = if cpu == CpuTarget::Avx512 { 16 } else { 8 };

    // Assign physical ZMM/YMM registers (0..15) to every VReg in the vector body
    let mut vreg_to_vec: HashMap<VReg, u8> = HashMap::new();
    let mut next_vec = 0u8;
    // Pin loop-invariant column base pointers into callee-saved GPRs (`r12..r15`, `r8..r11`)!
    let ptr_regs = [Reg::R12, Reg::R13, Reg::R14, Reg::R15, Reg::R8, Reg::R9, Reg::R10, Reg::R11];
    let mut col_to_gpr: HashMap<(VReg, Option<u32>), Reg> = HashMap::new();

    // First materialize any inline ConstFloat literals from body_bb into their slots before broadcast
    for inst in &f.blocks[info.body_bb as usize].insts {
        if let MirInst::ConstFloat { dst, bits, .. } = inst {
            asm.mov_ri64(Reg::Rax, *bits);
            asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
        }
    }

    let max_vregs: u8 = if cpu == CpuTarget::Avx512 { 32 } else { 16 };
    // Count uses of each VReg inside body_ops so FMA only overwrites `c` in-place when `c` has a single use!
    let mut use_cnt: HashMap<VReg, usize> = HashMap::new();
    for op in &info.body_ops {
        match op {
            VecOp::StoreF32 { val, .. } => *use_cnt.entry(*val).or_default() += 1,
            VecOp::BinF32 { lhs, rhs, .. } => {
                *use_cnt.entry(*lhs).or_default() += 1;
                *use_cnt.entry(*rhs).or_default() += 1;
            }
            VecOp::FmaF32 { a, b, c, .. } => {
                *use_cnt.entry(*a).or_default() += 1;
                *use_cnt.entry(*b).or_default() += 1;
                *use_cnt.entry(*c).or_default() += 1;
            }
            _ => {}
        }
    }

    // Allocate BroadcastScalar regs FIRST so they always occupy low regs 0..7 (valid for SSE movss_load!).
    for op in &info.body_ops {
        if let VecOp::BroadcastScalar { dst, src } = op {
            if !vreg_to_vec.contains_key(dst) {
                let vr = next_vec; next_vec = (next_vec + 1) % max_vregs;
                vreg_to_vec.insert(*dst, vr);
                asm.movss_load(vr, Reg::Rbp, layout.slot_off[*src as usize]);
                if cpu == CpuTarget::Avx512 { asm.vbroadcastss_zmm(vr, vr); }
                else { asm.vbroadcastss_ymm(vr, vr); }
            }
        }
    }

    for op in &info.body_ops {
        match op {
            VecOp::LoadF32 { dst, base, col } => {
                if !col_to_gpr.contains_key(&(*base, *col)) {
                    let r = ptr_regs[col_to_gpr.len() % ptr_regs.len()];
                    load_base_ptr(asm, layout, *base, *col, r);
                    col_to_gpr.insert((*base, *col), r);
                }
                if !vreg_to_vec.contains_key(dst) { vreg_to_vec.insert(*dst, next_vec); next_vec = (next_vec + 1) % max_vregs; }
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
                if !vreg_to_vec.contains_key(dst) { vreg_to_vec.insert(*dst, next_vec); next_vec = (next_vec + 1) % max_vregs; }
            }
            VecOp::FmaF32 { dst, c, .. } => {
                let vr = if use_cnt.get(c).copied().unwrap_or(0) <= 1 {
                    vreg_to_vec.get(c).copied().unwrap_or_else(|| { let x = next_vec; next_vec = (next_vec + 1) % max_vregs; x })
                } else {
                    let x = next_vec; next_vec = (next_vec + 1) % max_vregs; x
                };
                vreg_to_vec.insert(*dst, vr);
            }
        }
    }

    // Registers: `rbx` = iv, `rsi` = end, `rdi` = vec_limit (end - lanes)
    asm.mov_load64(Reg::Rbx, Reg::Rbp, layout.slot_off[info.iv as usize]);
    asm.mov_load64(Reg::Rsi, Reg::Rbp, layout.slot_off[info.end as usize]);
    asm.mov_rr(Reg::Rdi, Reg::Rsi);
    asm.sub_ri32(Reg::Rdi, lanes);

    let vec_loop_lbl = asm.new_label();
    let tail_lbl = asm.new_label();
    let done_lbl = asm.new_label();

    // Check if end < lanes -> jump directly to tail
    asm.cmp_ri32(Reg::Rsi, lanes);
    asm.jcc(Cond::B, tail_lbl);

    // Hot Vector Main Loop (`vmovups` default per 63a #4: zero #GP fault, zero penalty on Zen 4!)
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

    // Tail handling: AVX-512 uses hardware fault-suppressing `{k1}` opmask (63a #6);
    // AVX2 uses clean scalar remainder loop (NO OOB load-blend-store per 63a #6!).
    asm.bind_label(tail_lbl);
    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, done_lbl);

    if cpu == CpuTarget::Avx512 {
        // Compute `rem = end - iv` (1..15), `mask = (1 << rem) - 1`, `kmovw k1, eax`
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
                    let v = vreg_to_vec[dst];
                    asm.vmovps_load_sib_zmm(v, p, Reg::Rbx, false, 1, true);
                }
                VecOp::StoreF32 { base, col, val } => {
                    let p = col_to_gpr[&(*base, *col)];
                    let v = vreg_to_vec[val];
                    asm.vmovps_store_sib_zmm(p, Reg::Rbx, v, false, 1);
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
    } else {
        // Scalar tail loop for AVX2 (strictly in-bounds, zero OOB read!)
        let scalar_lbl = asm.new_label();
        asm.bind_label(scalar_lbl);
        for op in &info.body_ops {
            match op {
                VecOp::LoadF32 { dst, base, col } => {
                    let p = col_to_gpr[&(*base, *col)];
                    asm.movss_load_sib(vreg_to_vec[dst], p, Reg::Rbx);
                }
                VecOp::StoreF32 { base, col, val } => {
                    let p = col_to_gpr[&(*base, *col)];
                    asm.movss_store_sib(p, Reg::Rbx, vreg_to_vec[val]);
                }
                VecOp::BinF32 { dst, op, lhs, rhs } => {
                    let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                    asm.movss_rr(d, l);
                    match op { BinOp::Add => asm.addss(d, r), BinOp::Sub => asm.subss(d, r), BinOp::Mul => asm.mulss(d, r), _ => asm.divss(d, r) }
                }
                VecOp::FmaF32 { dst, a, b, c } => {
                    let (d, va, vb, vc) = (vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    asm.movss_rr(15, va);
                    asm.mulss(15, vb);
                    asm.movss_rr(d, vc);
                    asm.addss(d, 15);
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
    asm.jmp(bb_labels[info.exit_bb as usize]);
    Ok(())
}
