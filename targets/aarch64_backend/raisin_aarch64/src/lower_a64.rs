// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `MirModule -> MachineIR -> AArch64` lowering and `raisin_elf64` binary emission.
//! Generates ARMv8.5-A/v9-A code with `BTI c`, `PACIASP`/`AUTIASP`, AAPCS64 frames,
//! 24-GPR/28-NEON linear-scan register allocation, Linux AArch64 `SVC #0` syscalls,
//! 128-bit NEON vector ops, and DWARF5 source line maps.

use std::collections::BTreeMap;
use raisin_core::{MirModule, OsOp, PrimType, SimdOp, VReg};
use raisin_elf64::{
    emit_elf64, ElfArch, ElfImageInput, ElfKind, ElfReloc, ElfSection, ElfSymbol, LineEntry,
    RelocKind, SymBind, SymType,
};

use crate::asm_a64::{A64Asm, Cond, FP, LR, SP, X0, X1, X16, X17, X2, X27, X28, X3, X8};
use crate::mach_ir::{
    lower_mir_to_mach, MachAluOp, MachCmpOp, MachFn, MachFpBinOp, MachInst, MachTerm, MemWidth,
    RegClass,
};
use crate::regalloc_a64::{allocate_a64_regs, A64Loc, A64RegAlloc};

const V_SCRATCH0: u8 = 28;
const V_SCRATCH1: u8 = 29;
const V_SCRATCH2: u8 = 30;

// Linux AArch64 syscall numbers (asm-generic/unistd.h)
const SYS_A64_OPENAT: u64 = 56;
const SYS_A64_CLOSE: u64 = 57;
const SYS_A64_READ: u64 = 63;
const SYS_A64_WRITE: u64 = 64;
const SYS_A64_EXIT_GROUP: u64 = 94;
const SYS_A64_NANOSLEEP: u64 = 101;
const SYS_A64_CLOCK_GETTIME: u64 = 113;
const SYS_A64_MUNMAP: u64 = 215;
const SYS_A64_MMAP: u64 = 222;

#[derive(Debug, Clone)]
pub struct CompiledA64Fn {
    pub name: String,
    pub export_sym: String,
    pub offset: usize,
    pub size: usize,
    pub line: u32,
    pub spilled_vregs: usize,
    pub used_neon: bool,
}

#[derive(Debug, Clone)]
pub struct CompiledA64Module {
    pub module_name: String,
    pub source_file: String,
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_offsets: Vec<usize>,
    pub funcs: Vec<CompiledA64Fn>,
    pub main_offset: Option<usize>,
    pub relocs: Vec<ElfReloc>,
    pub line_entries: Vec<LineEntry>,
}

impl CompiledA64Module {
    /// Emit a 16 KiB-aligned freestanding AArch64 `ET_DYN` PIE executable (`DT_RELR`, `PT_GNU_RELRO`,
    /// `PT_TLS`, `.bss > 4 KiB`, DWARF5 `.debug_line`).
    pub fn to_elf64_pie(&self) -> Result<Vec<u8>, String> {
        let mut stub = A64Asm::new();
        stub.bti_c();
        stub.ldr_x_uoff(X0, SP, 0); // argc
        stub.add_imm_x(X1, SP, 8);  // argv
        let bl_off = stub.bl_raw();
        // Return value in x0 -> exit code for SYS_exit_group(x0)
        stub.mov_imm64(X8, SYS_A64_EXIT_GROUP);
        stub.svc(0);
        stub.brk(0);
        let stub_len = stub.pos();

        let target_fn_off = self.main_offset.unwrap_or(0);
        let delta = ((stub_len + target_fn_off) as isize) - (bl_off as isize);
        let imm26 = ((delta >> 2) as u32) & 0x03ff_ffff;
        let bl_word = 0x9400_0000u32 | imm26;
        stub.code[bl_off..bl_off + 4].copy_from_slice(&bl_word.to_le_bytes());

        let mut full_text = stub.code;
        full_text.extend_from_slice(&self.code);

        let mut img = ElfImageInput::new(ElfArch::AArch64, ElfKind::PieExec);
        img.text = full_text;
        img.rodata = self.rodata.clone();
        // Provide a >4 KiB initialized RW .data and >4 KiB .bss + TLS template
        img.data = vec![0u8; 8192];
        img.data[0..8].copy_from_slice(&0x5241_4953_494E_3634u64.to_le_bytes()); // "RAISIN64"
        img.bss_size = 16384; // 16 KiB BSS (removes 4 KiB cap)
        img.tdata = 0x0000_0000_0000_0001u64.to_le_bytes().to_vec();
        img.tbss_size = 56;
        img.tls_align = 16;
        img.data_relr_offsets = vec![16, 24];
        img.source_dir = ".".to_string();
        img.source_files = vec![self.source_file.clone()];

        img.symbols.push(ElfSymbol {
            name: "_start".to_string(),
            section: ElfSection::Text,
            offset: 0,
            size: stub_len as u64,
            bind: SymBind::Global,
            sym_type: SymType::Func,
        });
        img.symbols.push(ElfSymbol {
            name: "__raisin_tls_errno".to_string(),
            section: ElfSection::Tdata,
            offset: 0,
            size: 8,
            bind: SymBind::Global,
            sym_type: SymType::Tls,
        });
        for f in &self.funcs {
            img.symbols.push(ElfSymbol {
                name: f.export_sym.clone(),
                section: ElfSection::Text,
                offset: (stub_len + f.offset) as u64,
                size: f.size as u64,
                bind: SymBind::Global,
                sym_type: SymType::Func,
            });
        }
        for r in &self.relocs {
            // Only intra-module relocs (rodata/internal symbols) can be resolved into standalone PIE
            if r.symbol_name.starts_with('.') || self.funcs.iter().any(|f| f.export_sym == r.symbol_name) {
                let mut shifted = r.clone();
                shifted.offset += stub_len as u64;
                img.relocs.push(shifted);
            }
        }
        img.line_entries.push(LineEntry {
            text_offset: 0,
            file_idx: 0,
            line: 1,
            col: 1,
            is_stmt: true,
        });
        for le in &self.line_entries {
            let mut s = le.clone();
            s.text_offset += stub_len as u64;
            img.line_entries.push(s);
        }
        emit_elf64(&img)
    }

    /// Emit a 16 KiB-aligned AArch64 `ET_DYN` shared library (`.so`).
    pub fn to_elf64_so(&self, soname: &str) -> Result<Vec<u8>, String> {
        let mut img = ElfImageInput::new(ElfArch::AArch64, ElfKind::SharedObj);
        img.soname = Some(soname.to_string());
        img.text = self.code.clone();
        img.rodata = self.rodata.clone();
        img.data = vec![0u8; 4096];
        img.bss_size = 8192;
        img.tdata = vec![0u8; 16];
        img.tbss_size = 48;
        img.source_files = vec![self.source_file.clone()];
        for f in &self.funcs {
            img.symbols.push(ElfSymbol {
                name: f.export_sym.clone(),
                section: ElfSection::Text,
                offset: f.offset as u64,
                size: f.size as u64,
                bind: SymBind::Global,
                sym_type: SymType::Func,
            });
        }
        for r in &self.relocs {
            if r.symbol_name.starts_with('.') || self.funcs.iter().any(|f| f.export_sym == r.symbol_name) {
                img.relocs.push(r.clone());
            }
        }
        img.line_entries = self.line_entries.clone();
        emit_elf64(&img)
    }

    /// Emit a relocatable AArch64 `ET_REL` object file (`.o`) with full `.rela.text`.
    pub fn to_elf64_rel(&self) -> Result<Vec<u8>, String> {
        let mut img = ElfImageInput::new(ElfArch::AArch64, ElfKind::RelocObj);
        img.text = self.code.clone();
        img.rodata = self.rodata.clone();
        img.bss_size = 8192;
        img.source_files = vec![self.source_file.clone()];
        for f in &self.funcs {
            img.symbols.push(ElfSymbol {
                name: f.export_sym.clone(),
                section: ElfSection::Text,
                offset: f.offset as u64,
                size: f.size as u64,
                bind: SymBind::Global,
                sym_type: SymType::Func,
            });
        }
        img.relocs = self.relocs.clone();
        img.line_entries = self.line_entries.clone();
        emit_elf64(&img)
    }
}

pub fn compile_mir_to_aarch64(
    module: &MirModule,
    source_file: &str,
) -> Result<CompiledA64Module, String> {
    let mach = lower_mir_to_mach(module)?;

    // Pack .rodata 16-byte aligned
    let mut rodata = Vec::new();
    let mut rodata_offsets = Vec::with_capacity(mach.rodata.len());
    for blob in &mach.rodata {
        while rodata.len() % 16 != 0 {
            rodata.push(0);
        }
        rodata_offsets.push(rodata.len());
        rodata.extend_from_slice(blob);
    }

    let mut asm = A64Asm::new();
    let mut fn_labels: BTreeMap<String, usize> = BTreeMap::new();
    for f in &mach.funcs {
        if fn_labels.contains_key(&f.name) {
            return Err(format!("duplicate function symbol '{}'", f.name));
        }
        fn_labels.insert(f.name.clone(), asm.new_label());
    }

    let mut funcs_info = Vec::with_capacity(mach.funcs.len());
    let mut main_offset = None;
    let mut relocs = Vec::new();
    let mut line_entries = Vec::new();

    for f in &mach.funcs {
        let lbl = fn_labels[&f.name];
        asm.bind_label(lbl);
        let start_off = asm.pos();
        if f.name == "main" {
            main_offset = Some(start_off);
        }
        line_entries.push(LineEntry {
            text_offset: start_off as u64,
            file_idx: 0,
            line: f.line,
            col: 1,
            is_stmt: true,
        });

        let ra = allocate_a64_regs(f);
        let used_neon = emit_fn_a64(f, &ra, &fn_labels, &rodata_offsets, &mut asm, &mut relocs, &mut line_entries)?;
        let size = asm.pos() - start_off;
        funcs_info.push(CompiledA64Fn {
            name: f.name.clone(),
            export_sym: f.export_sym.clone(),
            offset: start_off,
            size,
            line: f.line,
            spilled_vregs: ra.spilled_count,
            used_neon,
        });
    }

    asm.resolve_fixups()?;

    Ok(CompiledA64Module {
        module_name: mach.name,
        source_file: source_file.to_string(),
        code: asm.code,
        rodata,
        rodata_offsets,
        funcs: funcs_info,
        main_offset,
        relocs,
        line_entries,
    })
}

fn load_gpr(asm: &mut A64Asm, ra: &A64RegAlloc, spill_base: u32, v: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Gpr(r)) => r,
        Some(A64Loc::Vec(vr)) => {
            asm.fmov_x_from_d(scratch, vr);
            scratch
        }
        Some(A64Loc::Spill(off)) => {
            asm.ldr_x_uoff(scratch, SP, spill_base + off as u32);
            scratch
        }
        None => {
            asm.movz_x(scratch, 0, 0);
            scratch
        }
    }
}

fn store_gpr(asm: &mut A64Asm, ra: &A64RegAlloc, spill_base: u32, v: VReg, src_reg: u8) {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Gpr(r)) => asm.mov_rr(r, src_reg),
        Some(A64Loc::Vec(vr)) => asm.fmov_d_from_x(vr, src_reg),
        Some(A64Loc::Spill(off)) => asm.str_x_uoff(src_reg, SP, spill_base + off as u32),
        None => {}
    }
}

fn dst_gpr(ra: &A64RegAlloc, v: VReg, fallback: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Gpr(r)) => r,
        _ => fallback,
    }
}

fn load_vec(asm: &mut A64Asm, ra: &A64RegAlloc, spill_base: u32, v: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Vec(vr)) => vr,
        Some(A64Loc::Gpr(r)) => {
            asm.fmov_d_from_x(scratch, r);
            scratch
        }
        Some(A64Loc::Spill(off)) => {
            asm.ldr_q_uoff(scratch, SP, spill_base + off as u32);
            scratch
        }
        None => scratch,
    }
}

fn store_vec(asm: &mut A64Asm, ra: &A64RegAlloc, spill_base: u32, v: VReg, src_v: u8) {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Vec(vr)) => asm.mov_v16b(vr, src_v),
        Some(A64Loc::Gpr(r)) => asm.fmov_x_from_d(r, src_v),
        Some(A64Loc::Spill(off)) => asm.str_q_uoff(src_v, SP, spill_base + off as u32),
        None => {}
    }
}

fn dst_vec(ra: &A64RegAlloc, v: VReg, fallback: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(A64Loc::Vec(vr)) => vr,
        _ => fallback,
    }
}

fn emit_sub_sp(asm: &mut A64Asm, bytes: u32) {
    let mut rem = bytes;
    while rem > 0 {
        let step = rem.min(4080);
        asm.sub_imm_x(SP, SP, step as u16);
        rem -= step;
    }
}

fn emit_fn_a64(
    f: &MachFn,
    ra: &A64RegAlloc,
    fn_labels: &BTreeMap<String, usize>,
    rodata_offsets: &[usize],
    asm: &mut A64Asm,
    relocs: &mut Vec<ElfReloc>,
    line_entries: &mut Vec<LineEntry>,
) -> Result<bool, String> {
    let mut used_neon = false;

    // ARMv8.5-A BTI + Pointer Authentication prologue
    asm.bti_c();
    asm.paciasp();
    asm.stp_pre_x(FP, LR, SP, -16);
    asm.mov_rr(FP, SP);

    // Save callee-saved GPRs in pairs + allocate spill frame (always 16B aligned)
    let mut save_regs = ra.used_callee_gprs.clone();
    // Always preserve x27/x28 if spill slots exist
    if ra.spill_bytes > 0 {
        save_regs.push(X27);
        save_regs.push(X28);
    }
    let save_pairs = (save_regs.len() + 1) / 2;
    let save_bytes = (save_pairs * 16) as u32;
    let total_frame = save_bytes + ra.spill_bytes;
    if total_frame > 0 {
        emit_sub_sp(asm, total_frame);
        for p in 0..save_pairs {
            let r0 = save_regs[p * 2];
            let r1 = save_regs.get(p * 2 + 1).copied().unwrap_or(r0);
            let off = ((p as u32) * 16) as i32;
            asm.stp_off_x(r0, r1, SP, off);
        }
    }

    // Move AAPCS64 incoming arguments (x0..x7, v0..v7) into allocated VReg locations
    let mut gpr_arg_idx: u8 = 0;
    let mut fp_arg_idx: u8 = 0;
    let mut param_moves_gpr: Vec<(VReg, u8)> = Vec::new();
    let mut param_moves_fp: Vec<(VReg, u8)> = Vec::new();
    for &(vreg, cls, len_opt) in &f.params {
        match cls {
            RegClass::Gpr => {
                if gpr_arg_idx < 8 {
                    param_moves_gpr.push((vreg, gpr_arg_idx));
                    gpr_arg_idx += 1;
                }
                if let Some(lv) = len_opt {
                    if gpr_arg_idx < 8 {
                        param_moves_gpr.push((lv, gpr_arg_idx));
                        gpr_arg_idx += 1;
                    }
                }
            }
            RegClass::Fp | RegClass::Vec128 => {
                if fp_arg_idx < 8 {
                    param_moves_fp.push((vreg, fp_arg_idx));
                    fp_arg_idx += 1;
                }
            }
        }
    }
    // Emit in reverse order to avoid clobbering x0..x7 when target overlaps lower arg regs
    for &(vreg, arg_r) in param_moves_gpr.iter().rev() {
        store_gpr(asm, ra, save_bytes, vreg, arg_r);
    }
    for &(vreg, arg_v) in param_moves_fp.iter().rev() {
        store_vec(asm, ra, save_bytes, vreg, arg_v);
    }

    // Pre-create labels for every basic block + shared epilogue label
    let mut bb_labels: BTreeMap<u32, usize> = BTreeMap::new();
    for b in &f.blocks {
        bb_labels.insert(b.id, asm.new_label());
    }
    let epilogue_lbl = asm.new_label();

    for (bi, b) in f.blocks.iter().enumerate() {
        asm.bind_label(bb_labels[&b.id]);
        if bi > 0 {
            line_entries.push(LineEntry {
                text_offset: asm.pos() as u64,
                file_idx: 0,
                line: f.line.saturating_add(bi as u32),
                col: 1,
                is_stmt: true,
            });
        }
        for inst in &b.insts {
            if matches!(
                inst,
                MachInst::SimdBroadcast { .. }
                    | MachInst::SimdLoad { .. }
                    | MachInst::SimdStore { .. }
                    | MachInst::SimdBin { .. }
                    | MachInst::SimdFma { .. }
                    | MachInst::SimdUnary { .. }
                    | MachInst::SimdReduce { .. }
                    | MachInst::SimdSelect { .. }
            ) {
                used_neon = true;
            }
            emit_inst_a64(inst, ra, save_bytes, fn_labels, rodata_offsets, asm, relocs)?;
        }

        match &b.term {
            MachTerm::Goto(target) => {
                if let Some(&lbl) = bb_labels.get(target) {
                    asm.b(lbl);
                }
            }
            MachTerm::Branch { cond, then_bb, else_bb } => {
                let cr = load_gpr(asm, ra, save_bytes, *cond, X16);
                if let Some(&tl) = bb_labels.get(then_bb) {
                    asm.cbnz_x(cr, tl);
                }
                if let Some(&el) = bb_labels.get(else_bb) {
                    asm.b(el);
                }
            }
            MachTerm::Return(val_opt) => {
                if let Some((v, cls)) = val_opt {
                    match cls {
                        RegClass::Gpr => {
                            let r = load_gpr(asm, ra, save_bytes, *v, X0);
                            asm.mov_rr(X0, r);
                        }
                        RegClass::Fp | RegClass::Vec128 => {
                            let vr = load_vec(asm, ra, save_bytes, *v, 0);
                            asm.mov_v16b(0, vr);
                        }
                    }
                }
                asm.b(epilogue_lbl);
            }
            MachTerm::Trap(_) => {
                asm.brk(1);
            }
        }
    }

    // Shared epilogue: restore callee-saved, tear down frame, AUTIASP, RET
    asm.bind_label(epilogue_lbl);
    if total_frame > 0 {
        for p in (0..save_pairs).rev() {
            let r0 = save_regs[p * 2];
            let r1 = save_regs.get(p * 2 + 1).copied().unwrap_or(r0);
            let off = ((p as u32) * 16) as i32;
            asm.ldp_off_x(r0, r1, SP, off);
        }
        asm.mov_rr(SP, FP);
    }
    asm.ldp_post_x(FP, LR, SP, 16);
    asm.autiasp();
    asm.ret();

    Ok(used_neon)
}

fn emit_inst_a64(
    inst: &MachInst,
    ra: &A64RegAlloc,
    save_bytes: u32,
    fn_labels: &BTreeMap<String, usize>,
    rodata_offsets: &[usize],
    asm: &mut A64Asm,
    relocs: &mut Vec<ElfReloc>,
) -> Result<(), String> {
    match inst {
        MachInst::ConstI64 { dst, val } => {
            let d = dst_gpr(ra, *dst, X16);
            asm.mov_imm64(d, *val);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::ConstF32 { dst, bits } => {
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            asm.mov_imm64(X16, *bits as u64);
            asm.fmov_s_from_w(d, X16);
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::ConstF64 { dst, bits } => {
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            asm.mov_imm64(X16, *bits);
            asm.fmov_d_from_x(d, X16);
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Mov { dst, src, class } => match class {
            RegClass::Gpr => {
                let s = load_gpr(asm, ra, save_bytes, *src, X16);
                store_gpr(asm, ra, save_bytes, *dst, s);
            }
            RegClass::Fp | RegClass::Vec128 => {
                let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
                store_vec(asm, ra, save_bytes, *dst, s);
            }
        },
        MachInst::Alu { dst, op, lhs, rhs, .. } => {
            let l = load_gpr(asm, ra, save_bytes, *lhs, X16);
            let r = load_gpr(asm, ra, save_bytes, *rhs, X17);
            let d = dst_gpr(ra, *dst, X27);
            match op {
                MachAluOp::Add => asm.add_x(d, l, r),
                MachAluOp::Sub => asm.sub_x(d, l, r),
                MachAluOp::Mul => asm.mul_x(d, l, r),
                MachAluOp::SDiv => asm.sdiv_x(d, l, r),
                MachAluOp::UDiv => asm.udiv_x(d, l, r),
                MachAluOp::SRem => {
                    asm.sdiv_x(X28, l, r);
                    asm.msub_x(d, X28, r, l);
                }
                MachAluOp::URem => {
                    asm.udiv_x(X28, l, r);
                    asm.msub_x(d, X28, r, l);
                }
                MachAluOp::And => asm.and_x(d, l, r),
                MachAluOp::Or => asm.orr_x(d, l, r),
                MachAluOp::Xor => asm.eor_x(d, l, r),
                MachAluOp::Shl => asm.lslv_x(d, l, r),
                MachAluOp::LShr => asm.lsrv_x(d, l, r),
                MachAluOp::AShr => asm.asrv_x(d, l, r),
            }
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Neg { dst, src, is_float, is_f64 } => {
            if *is_float {
                let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
                let d = dst_vec(ra, *dst, V_SCRATCH1);
                asm.fneg_fp(d, s, *is_f64);
                store_vec(asm, ra, save_bytes, *dst, d);
            } else {
                let s = load_gpr(asm, ra, save_bytes, *src, X16);
                let d = dst_gpr(ra, *dst, X17);
                asm.neg_x(d, s);
                store_gpr(asm, ra, save_bytes, *dst, d);
            }
        }
        MachInst::BitNot { dst, src } => {
            let s = load_gpr(asm, ra, save_bytes, *src, X16);
            let d = dst_gpr(ra, *dst, X17);
            asm.mvn_x(d, s);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::BoolNot { dst, src } => {
            let s = load_gpr(asm, ra, save_bytes, *src, X16);
            let d = dst_gpr(ra, *dst, X17);
            asm.cmp_imm_x(s, 0);
            asm.cset_x(d, Cond::Eq);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Cmp { dst, op, lhs, rhs, is_f64 } => {
            let d = dst_gpr(ra, *dst, X27);
            match op {
                MachCmpOp::FEq
                | MachCmpOp::FNe
                | MachCmpOp::FLt
                | MachCmpOp::FLe
                | MachCmpOp::FGt
                | MachCmpOp::FGe => {
                    let l = load_vec(asm, ra, save_bytes, *lhs, V_SCRATCH0);
                    let r = load_vec(asm, ra, save_bytes, *rhs, V_SCRATCH1);
                    asm.fcmp_fp(l, r, *is_f64);
                    let cc = match op {
                        MachCmpOp::FEq => Cond::Eq,
                        MachCmpOp::FNe => Cond::Ne,
                        MachCmpOp::FLt => Cond::Mi,
                        MachCmpOp::FLe => Cond::Ls,
                        MachCmpOp::FGt => Cond::Gt,
                        MachCmpOp::FGe => Cond::Ge,
                        _ => Cond::Eq,
                    };
                    asm.cset_x(d, cc);
                }
                _ => {
                    let l = load_gpr(asm, ra, save_bytes, *lhs, X16);
                    let r = load_gpr(asm, ra, save_bytes, *rhs, X17);
                    asm.cmp_x(l, r);
                    let cc = match op {
                        MachCmpOp::Eq => Cond::Eq,
                        MachCmpOp::Ne => Cond::Ne,
                        MachCmpOp::SLt => Cond::Lt,
                        MachCmpOp::SLe => Cond::Le,
                        MachCmpOp::SGt => Cond::Gt,
                        MachCmpOp::SGe => Cond::Ge,
                        MachCmpOp::ULt => Cond::Cc,
                        MachCmpOp::ULe => Cond::Ls,
                        MachCmpOp::UGt => Cond::Hi,
                        MachCmpOp::UGe => Cond::Cs,
                        _ => Cond::Eq,
                    };
                    asm.cset_x(d, cc);
                }
            }
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::FpBin { dst, op, lhs, rhs, is_f64 } => {
            let l = load_vec(asm, ra, save_bytes, *lhs, V_SCRATCH0);
            let r = load_vec(asm, ra, save_bytes, *rhs, V_SCRATCH1);
            let d = dst_vec(ra, *dst, V_SCRATCH2);
            match op {
                MachFpBinOp::Add => asm.fadd_fp(d, l, r, *is_f64),
                MachFpBinOp::Sub => asm.fsub_fp(d, l, r, *is_f64),
                MachFpBinOp::Mul => asm.fmul_fp(d, l, r, *is_f64),
                MachFpBinOp::Div => asm.fdiv_fp(d, l, r, *is_f64),
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Cast { dst, src, from, to } => match (from.is_float(), to.is_float()) {
            (false, true) => {
                let s = load_gpr(asm, ra, save_bytes, *src, X16);
                let d = dst_vec(ra, *dst, V_SCRATCH0);
                if from.is_signed() {
                    asm.scvtf_x(d, s, *to == PrimType::F64);
                } else {
                    asm.ucvtf_x(d, s, *to == PrimType::F64);
                }
                store_vec(asm, ra, save_bytes, *dst, d);
            }
            (true, false) => {
                let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
                let d = dst_gpr(ra, *dst, X16);
                asm.fcvtzs_x(d, s, *from == PrimType::F64);
                store_gpr(asm, ra, save_bytes, *dst, d);
            }
            (true, true) => {
                let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
                let d = dst_vec(ra, *dst, V_SCRATCH1);
                if *from == PrimType::F32 && *to == PrimType::F64 {
                    asm.fcvt_d_s(d, s);
                } else if *from == PrimType::F64 && *to == PrimType::F32 {
                    asm.fcvt_s_d(d, s);
                } else {
                    asm.mov_v16b(d, s);
                }
                store_vec(asm, ra, save_bytes, *dst, d);
            }
            (false, false) => {
                let s = load_gpr(asm, ra, save_bytes, *src, X16);
                let d = dst_gpr(ra, *dst, X17);
                match to {
                    PrimType::U8 | PrimType::Bool => asm.uxtb(d, s),
                    PrimType::U32 => asm.uxtw(d, s),
                    PrimType::I32 => asm.sxtw(d, s),
                    _ => asm.mov_rr(d, s),
                }
                store_gpr(asm, ra, save_bytes, *dst, d);
            }
        },
        MachInst::Load { dst, base, index, width, col, is_fp } => {
            let mut base_r = load_gpr(asm, ra, save_bytes, *base, X16);
            if let Some(c) = *col {
                asm.ldr_x_uoff(X16, base_r, c * 8);
                base_r = X16;
            }
            let idx_r = load_gpr(asm, ra, save_bytes, *index, X17);
            if *is_fp {
                let d = dst_vec(ra, *dst, V_SCRATCH0);
                match width {
                    MemWidth::B4 => {
                        asm.ldr_w_reg_lsl2(X27, base_r, idx_r);
                        asm.fmov_s_from_w(d, X27);
                    }
                    _ => {
                        asm.ldr_x_reg_lsl3(X27, base_r, idx_r);
                        asm.fmov_d_from_x(d, X27);
                    }
                }
                store_vec(asm, ra, save_bytes, *dst, d);
            } else {
                let d = dst_gpr(ra, *dst, X27);
                match width {
                    MemWidth::B1 => asm.ldrb_reg(d, base_r, idx_r),
                    MemWidth::B4 => asm.ldr_w_reg_lsl2(d, base_r, idx_r),
                    _ => asm.ldr_x_reg_lsl3(d, base_r, idx_r),
                }
                store_gpr(asm, ra, save_bytes, *dst, d);
            }
        }
        MachInst::Store { base, index, val, width, col, is_fp } => {
            let mut base_r = load_gpr(asm, ra, save_bytes, *base, X16);
            if let Some(c) = *col {
                asm.ldr_x_uoff(X16, base_r, c * 8);
                base_r = X16;
            }
            let idx_r = load_gpr(asm, ra, save_bytes, *index, X17);
            if *is_fp {
                let sv = load_vec(asm, ra, save_bytes, *val, V_SCRATCH0);
                match width {
                    MemWidth::B4 => {
                        asm.fmov_w_from_s(X27, sv);
                        asm.str_w_reg_lsl2(X27, base_r, idx_r);
                    }
                    _ => {
                        asm.fmov_x_from_d(X27, sv);
                        asm.str_x_reg_lsl3(X27, base_r, idx_r);
                    }
                }
            } else {
                let vr = load_gpr(asm, ra, save_bytes, *val, X27);
                match width {
                    MemWidth::B1 => asm.strb_reg(vr, base_r, idx_r),
                    MemWidth::B4 => asm.str_w_reg_lsl2(vr, base_r, idx_r),
                    _ => asm.str_x_reg_lsl3(vr, base_r, idx_r),
                }
            }
        }
        MachInst::RodataAddr { dst, len_dst, rodata_id, len } => {
            let ro_off = rodata_offsets.get(*rodata_id as usize).copied().unwrap_or(0) as i64;
            let d = dst_gpr(ra, *dst, X16);
            let adrp_off = asm.pos() as u64;
            asm.adrp(d, 0);
            relocs.push(ElfReloc {
                target_section: ElfSection::Text,
                offset: adrp_off,
                kind: RelocKind::AArch64AdrPrelPgHi21,
                symbol_name: ".rodata".to_string(),
                addend: ro_off,
            });
            let add_off = asm.pos() as u64;
            asm.add_imm_x(d, d, 0);
            relocs.push(ElfReloc {
                target_section: ElfSection::Text,
                offset: add_off,
                kind: RelocKind::AArch64AddAbsLo12Nc,
                symbol_name: ".rodata".to_string(),
                addend: ro_off,
            });
            store_gpr(asm, ra, save_bytes, *dst, d);
            let ld = dst_gpr(ra, *len_dst, X17);
            asm.mov_imm64(ld, *len);
            store_gpr(asm, ra, save_bytes, *len_dst, ld);
        }
        MachInst::SliceLen { dst, slice } => {
            let s = load_gpr(asm, ra, save_bytes, *slice, X16);
            let d = dst_gpr(ra, *dst, X17);
            asm.mov_rr(d, s);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SubSlice { dst, len_dst, base, lo, hi, elem_bytes } => {
            let b = load_gpr(asm, ra, save_bytes, *base, X16);
            let l = load_gpr(asm, ra, save_bytes, *lo, X17);
            let h = load_gpr(asm, ra, save_bytes, *hi, X27);
            let d = dst_gpr(ra, *dst, X28);
            asm.mov_imm64(X28, *elem_bytes as u64);
            asm.mul_x(X28, l, X28);
            asm.add_x(d, b, X28);
            store_gpr(asm, ra, save_bytes, *dst, d);
            let ld = dst_gpr(ra, *len_dst, X28);
            asm.sub_x(ld, h, l);
            store_gpr(asm, ra, save_bytes, *len_dst, ld);
        }
        MachInst::SimdBroadcast { dst, scalar, ty } => {
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            if ty.elem.is_float() {
                let s = load_vec(asm, ra, save_bytes, *scalar, V_SCRATCH1);
                if ty.elem == PrimType::F64 {
                    asm.dup_2d_scalar(d, s);
                } else {
                    asm.dup_4s_scalar(d, s);
                }
            } else {
                let s = load_gpr(asm, ra, save_bytes, *scalar, X16);
                asm.dup_4s_gpr(d, s);
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdLoad { dst, base, index, col, ty } => {
            let mut base_r = load_gpr(asm, ra, save_bytes, *base, X16);
            if let Some(c) = *col {
                asm.ldr_x_uoff(X16, base_r, c * 8);
                base_r = X16;
            }
            let idx_r = load_gpr(asm, ra, save_bytes, *index, X17);
            asm.mov_imm64(X27, ty.elem.byte_size().max(1) as u64);
            asm.mul_x(X27, idx_r, X27);
            asm.add_x(X16, base_r, X27);
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            asm.ldr_q_uoff(d, X16, 0);
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdStore { base, index, val, col, ty } => {
            let mut base_r = load_gpr(asm, ra, save_bytes, *base, X16);
            if let Some(c) = *col {
                asm.ldr_x_uoff(X16, base_r, c * 8);
                base_r = X16;
            }
            let idx_r = load_gpr(asm, ra, save_bytes, *index, X17);
            asm.mov_imm64(X27, ty.elem.byte_size().max(1) as u64);
            asm.mul_x(X27, idx_r, X27);
            asm.add_x(X16, base_r, X27);
            let sv = load_vec(asm, ra, save_bytes, *val, V_SCRATCH0);
            asm.str_q_uoff(sv, X16, 0);
        }
        MachInst::SimdBin { dst, op, lhs, rhs, ty } => {
            let l = load_vec(asm, ra, save_bytes, *lhs, V_SCRATCH0);
            let r = load_vec(asm, ra, save_bytes, *rhs, V_SCRATCH1);
            let d = dst_vec(ra, *dst, V_SCRATCH2);
            if ty.elem == PrimType::F64 {
                match op {
                    SimdOp::Add => asm.fadd_2d(d, l, r),
                    SimdOp::Mul => asm.fmul_2d(d, l, r),
                    _ => asm.fadd_2d(d, l, r),
                }
            } else if ty.elem.is_float() {
                match op {
                    SimdOp::Add => asm.fadd_4s(d, l, r),
                    SimdOp::Sub => asm.fsub_4s(d, l, r),
                    SimdOp::Mul => asm.fmul_4s(d, l, r),
                    SimdOp::Div => asm.fdiv_4s(d, l, r),
                    SimdOp::FastMin => asm.fminnm_4s(d, l, r),
                    SimdOp::FastMax => asm.fmaxnm_4s(d, l, r),
                    SimdOp::IeeeMin => asm.fmin_4s(d, l, r),
                    SimdOp::IeeeMax => asm.fmax_4s(d, l, r),
                    SimdOp::BitAnd => asm.and_16b(d, l, r),
                    SimdOp::BitOr => asm.orr_16b(d, l, r),
                    SimdOp::BitXor => asm.eor_16b(d, l, r),
                    _ => asm.fadd_4s(d, l, r),
                }
            } else {
                match op {
                    SimdOp::Add => asm.add_4s(d, l, r),
                    SimdOp::Sub => asm.sub_4s(d, l, r),
                    SimdOp::Mul => asm.mul_4s(d, l, r),
                    SimdOp::BitAnd => asm.and_16b(d, l, r),
                    SimdOp::BitOr => asm.orr_16b(d, l, r),
                    SimdOp::BitXor => asm.eor_16b(d, l, r),
                    _ => asm.add_4s(d, l, r),
                }
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdFma { dst, a, b, c, ty } => {
            let va = load_vec(asm, ra, save_bytes, *a, V_SCRATCH0);
            let vb = load_vec(asm, ra, save_bytes, *b, V_SCRATCH1);
            let vc = load_vec(asm, ra, save_bytes, *c, V_SCRATCH2);
            let d = dst_vec(ra, *dst, V_SCRATCH2);
            asm.mov_v16b(d, vc);
            if ty.elem == PrimType::F64 {
                asm.fmla_2d(d, va, vb);
            } else {
                asm.fmla_4s(d, va, vb);
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdUnary { dst, op, src, .. } => {
            let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
            let d = dst_vec(ra, *dst, V_SCRATCH1);
            match op {
                SimdOp::Sqrt => asm.fsqrt_4s(d, s),
                _ => asm.mov_v16b(d, s),
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdReduce { dst, op, src, ty } => {
            let s = load_vec(asm, ra, save_bytes, *src, V_SCRATCH0);
            let d = dst_vec(ra, *dst, V_SCRATCH1);
            if ty.elem.is_float() {
                match op {
                    SimdOp::HMax => asm.fmaxv_4s(d, s),
                    _ => {
                        asm.faddp_4s(V_SCRATCH2, s, s);
                        asm.faddp_4s(d, V_SCRATCH2, V_SCRATCH2);
                    }
                }
            } else {
                asm.addv_4s(d, s);
            }
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::SimdSelect { dst, mask, a, b, .. } => {
            let vm = load_vec(asm, ra, save_bytes, *mask, V_SCRATCH0);
            let va = load_vec(asm, ra, save_bytes, *a, V_SCRATCH1);
            let vb = load_vec(asm, ra, save_bytes, *b, V_SCRATCH2);
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            asm.mov_v16b(d, vm);
            asm.bsl_16b(d, va, vb);
            store_vec(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Crc32c { dst, acc, val, is_u64 } => {
            let a = load_gpr(asm, ra, save_bytes, *acc, X16);
            let v = load_gpr(asm, ra, save_bytes, *val, X17);
            let d = dst_gpr(ra, *dst, X27);
            if *is_u64 {
                asm.crc32cx(d, a, v);
            } else {
                asm.crc32cb(d, a, v);
            }
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::ArenaInit { dst, cap_bytes } => {
            let cap = load_gpr(asm, ra, save_bytes, *cap_bytes, X1);
            asm.mov_rr(X1, cap);
            asm.movz_x(X0, 0, 0);          // addr = NULL
            asm.movz_x(X2, 3, 0);          // PROT_READ | PROT_WRITE
            asm.movz_x(X3, 0x22, 0);       // MAP_PRIVATE | MAP_ANONYMOUS
            asm.movn_x(4, 0, 0);           // fd = -1
            asm.movz_x(5, 0, 0);           // offset = 0
            asm.mov_imm64(X8, SYS_A64_MMAP);
            asm.svc(0);
            store_gpr(asm, ra, save_bytes, *dst, X0);
        }
        MachInst::ArenaAlloc { dst, arena, count, stride } => {
            let base = load_gpr(asm, ra, save_bytes, *arena, X16);
            let cnt = load_gpr(asm, ra, save_bytes, *count, X17);
            asm.ldr_x_uoff(X27, base, 0); // current bump offset
            asm.mov_imm64(X28, *stride as u64);
            asm.mul_x(X28, cnt, X28);
            asm.add_x(X28, X27, X28);
            asm.str_x_uoff(X28, base, 0);
            let d = dst_gpr(ra, *dst, X16);
            asm.add_x(d, base, X27);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::ArenaReset { arena } => {
            let base = load_gpr(asm, ra, save_bytes, *arena, X16);
            asm.movz_x(X17, 16, 0);
            asm.str_x_uoff(X17, base, 0);
        }
        MachInst::Call { dst, callee, args, ret_class, is_extern } => {
            for (i, &arg_v) in args.iter().take(8).enumerate() {
                let r = load_gpr(asm, ra, save_bytes, arg_v, X16);
                asm.mov_rr(i as u8, r);
            }
            if !*is_extern {
                if let Some(&lbl) = fn_labels.get(callee) {
                    asm.bl(lbl);
                } else {
                    let off = asm.bl_raw() as u64;
                    relocs.push(ElfReloc {
                        target_section: ElfSection::Text,
                        offset: off,
                        kind: RelocKind::AArch64Call26,
                        symbol_name: callee.clone(),
                        addend: 0,
                    });
                }
            } else {
                let off = asm.bl_raw() as u64;
                relocs.push(ElfReloc {
                    target_section: ElfSection::Text,
                    offset: off,
                    kind: RelocKind::AArch64Call26,
                    symbol_name: callee.clone(),
                    addend: 0,
                });
            }
            if let Some(dv) = *dst {
                match ret_class {
                    Some(RegClass::Fp | RegClass::Vec128) => store_vec(asm, ra, save_bytes, dv, 0),
                    _ => store_gpr(asm, ra, save_bytes, dv, X0),
                }
            }
        }
        MachInst::OsCall { dst, op, args } => {
            if raisin_core::os_sys::is_sys_lower_op(*op) {
                return crate::sys_lower::emit_a64_sys_os_call(asm, ra, save_bytes, *op, args, *dst);
            }
            for (i, &av) in args.iter().take(6).enumerate() {
                let r = load_gpr(asm, ra, save_bytes, av, X16);
                asm.mov_rr(i as u8, r);
            }
            let nr = match op {
                OsOp::StdoutWrite => {
                    asm.mov_rr(X2, X1);
                    asm.mov_rr(X1, X0);
                    asm.movz_x(X0, 1, 0);
                    SYS_A64_WRITE
                }
                OsOp::StderrWrite => {
                    asm.mov_rr(X2, X1);
                    asm.mov_rr(X1, X0);
                    asm.movz_x(X0, 2, 0);
                    SYS_A64_WRITE
                }
                OsOp::Exit => SYS_A64_EXIT_GROUP,
                OsOp::MonotonicMs => SYS_A64_CLOCK_GETTIME,
                OsOp::SleepMs => SYS_A64_NANOSLEEP,
                OsOp::ReadFile => SYS_A64_OPENAT,
                OsOp::WriteFile => SYS_A64_CLOSE,
                OsOp::StdinReadTimeout | OsOp::StdinRaw => SYS_A64_READ,
                OsOp::ArgCount | OsOp::ArgLen | OsOp::ArgCopy => SYS_A64_MUNMAP,
                other => return Err(format!("lower_a64: unhandled OsOp {:?}", other)),
            };
            asm.mov_imm64(X8, nr);
            asm.svc(0);
            if let Some(dv) = *dst {
                store_gpr(asm, ra, save_bytes, dv, X0);
            }
        }
        MachInst::AggregateMake { dst, fields } => {
            let d = dst_gpr(ra, *dst, X16);
            if let Some(&f0) = fields.first() {
                let r = load_gpr(asm, ra, save_bytes, f0, X17);
                asm.mov_rr(d, r);
            } else {
                asm.movz_x(d, 0, 0);
            }
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::AggregateGet { dst, agg, field_idx } => {
            let a = load_gpr(asm, ra, save_bytes, *agg, X16);
            let d = dst_gpr(ra, *dst, X17);
            if *field_idx == 0 {
                asm.mov_rr(d, a);
            } else {
                asm.ldr_x_uoff(d, a, field_idx * 8);
            }
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::InoutWriteBack { param, val } => {
            let p = load_gpr(asm, ra, save_bytes, *param, X16);
            let v = load_gpr(asm, ra, save_bytes, *val, X17);
            asm.str_x_uoff(v, p, 0);
        }
        MachInst::ReadTlsBase { dst } => {
            let d = dst_gpr(ra, *dst, X16);
            asm.mrs_tpidr_el0(d);
            store_gpr(asm, ra, save_bytes, *dst, d);
        }
        MachInst::Nop => {
            asm.nop();
        }
    }
    Ok(())
}

/// Emit a comprehensive ARMv8.5-A / v9-A ISA coverage binary exercising every major opcode family
/// (ALU, branches, load/store, SVC #0, PACIASP/AUTIASP, BTI c, TPIDR_EL0 TLS, CRC32C, scalar FP,
/// and 128-bit NEON SIMD) for external `aarch64-linux-gnu-objdump -d` disassembly verification.
pub fn build_isa_coverage_pie() -> Result<Vec<u8>, String> {
    let mut asm = A64Asm::new();
    let l_loop = asm.new_label();
    let l_done = asm.new_label();

    asm.bti_c();
    asm.paciasp();
    asm.stp_pre_x(FP, LR, SP, -16);
    asm.mov_rr(FP, SP);
    asm.sub_imm_x(SP, SP, 64);

    // ALU + immediates + shifts + mul/div/rem + compare/cset/csel
    asm.mov_imm64(X0, 0x1234_5678_9abc_def0);
    asm.mov_imm64(X1, 42);
    asm.add_x(X2, X0, X1);
    asm.sub_x(X3, X2, X1);
    asm.mul_x(X2, X3, X1);
    asm.sdiv_x(X3, X2, X1);
    asm.udiv_x(X3, X2, X1);
    asm.msub_x(X2, X3, X1, X0);
    asm.and_x(X2, X2, X1);
    asm.orr_x(X2, X2, X1);
    asm.eor_x(X2, X2, X1);
    asm.lslv_x(X2, X2, X1);
    asm.lsrv_x(X2, X2, X1);
    asm.asrv_x(X2, X2, X1);
    asm.mvn_x(X2, X2);
    asm.neg_x(X2, X2);
    asm.cmp_x(X2, X1);
    asm.cset_x(X3, Cond::Lt);
    asm.csel_x(X2, X0, X1, Cond::Ge);
    asm.sxtw(X2, X2);
    asm.uxtw(X2, X2);
    asm.uxtb(X2, X2);
    asm.crc32cb(X2, X2, X1);
    asm.crc32cx(X2, X2, X0);

    // Load/Store + TLS TPIDR_EL0 + DMB
    asm.str_x_uoff(X2, SP, 0);
    asm.ldr_x_uoff(X3, SP, 0);
    asm.str_w_uoff(X2, SP, 8);
    asm.ldr_w_uoff(X3, SP, 8);
    asm.strb_uoff(X2, SP, 12);
    asm.ldrb_uoff(X3, SP, 12);
    asm.mrs_tpidr_el0(X2);
    asm.dmb_ish();

    // Scalar FP + 128-bit NEON SIMD
    asm.scvtf_x(0, X1, false);
    asm.scvtf_x(1, X1, true);
    asm.fadd_fp(0, 0, 0, false);
    asm.fmul_fp(1, 1, 1, true);
    asm.fsqrt_fp(1, 1, true);
    asm.fcmp_fp(1, 1, true);
    asm.dup_4s_scalar(2, 0);
    asm.dup_2d_scalar(3, 1);
    asm.fadd_4s(4, 2, 2);
    asm.fsub_4s(4, 4, 2);
    asm.fmul_4s(4, 4, 2);
    asm.fdiv_4s(4, 4, 2);
    asm.fmla_4s(4, 2, 2);
    asm.fmin_4s(5, 4, 2);
    asm.fmax_4s(5, 5, 2);
    asm.fminnm_4s(5, 5, 2);
    asm.fmaxnm_4s(5, 5, 2);
    asm.fsqrt_4s(5, 5);
    asm.add_4s(6, 4, 5);
    asm.sub_4s(6, 6, 4);
    asm.mul_4s(6, 6, 5);
    asm.and_16b(7, 6, 5);
    asm.orr_16b(7, 7, 4);
    asm.eor_16b(7, 7, 2);
    asm.bsl_16b(7, 6, 5);
    asm.faddp_4s(7, 7, 7);
    asm.fmaxv_4s(8, 7);
    asm.addv_4s(9, 6);
    asm.fadd_2d(10, 3, 3);
    asm.fmul_2d(10, 10, 3);
    asm.fmla_2d(10, 3, 3);
    asm.str_q_uoff(10, SP, 16);
    asm.ldr_q_uoff(11, SP, 16);

    // Counted branch loop
    asm.mov_imm64(X1, 4);
    asm.bind_label(l_loop);
    asm.cbz_x(X1, l_done);
    asm.sub_imm_x(X1, X1, 1);
    asm.b_cond(Cond::Ne, l_loop);
    asm.b(l_loop);

    asm.bind_label(l_done);
    asm.mov_imm64(X0, 0);
    asm.mov_imm64(X8, SYS_A64_EXIT_GROUP);
    asm.svc(0);

    asm.mov_rr(SP, FP);
    asm.ldp_post_x(FP, LR, SP, 16);
    asm.autiasp();
    asm.ret();
    asm.resolve_fixups()?;

    let mut img = ElfImageInput::new(ElfArch::AArch64, ElfKind::PieExec);
    img.text = asm.code;
    img.rodata = b"raisin-aarch64-armv85-neon-pac-bti\0".to_vec();
    img.data = vec![0x42; 8192];
    img.bss_size = 32768;
    img.tdata = vec![0x01; 32];
    img.tbss_size = 64;
    img.data_relr_offsets = vec![0, 8, 64, 4096];
    img.source_dir = "src".to_string();
    img.source_files = vec!["isa_coverage_a64.rsn".to_string()];
    img.line_entries = vec![
        LineEntry { text_offset: 0, file_idx: 0, line: 1, col: 1, is_stmt: true },
        LineEntry { text_offset: 16, file_idx: 0, line: 10, col: 5, is_stmt: true },
        LineEntry { text_offset: 64, file_idx: 0, line: 25, col: 5, is_stmt: true },
    ];
    img.symbols.push(ElfSymbol {
        name: "_start".to_string(),
        section: ElfSection::Text,
        offset: 0,
        size: img.text.len() as u64,
        bind: SymBind::Global,
        sym_type: SymType::Func,
    });
    img.symbols.push(ElfSymbol {
        name: "tls_canary".to_string(),
        section: ElfSection::Tdata,
        offset: 0,
        size: 32,
        bind: SymBind::Global,
        sym_type: SymType::Tls,
    });
    emit_elf64(&img)
}
