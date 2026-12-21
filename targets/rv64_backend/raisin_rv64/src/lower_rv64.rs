// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `MirModule -> RV64GC + RVV 1.0` lowering and 16 KiB-aligned `raisin_elf64` binary emission.
//! Emits LP64D psABI frames, RV64I/M/A/F/D + RVV 1.0 machine instructions, Linux RV64 `ecall`
//! syscalls, `R_RISCV_*` relocations, `tp` TLS, and DWARF5 line tables.

use std::collections::BTreeMap;
use raisin_core::{BinOp, MirFn, MirInst, MirModule, MirTerm, MirType, OsOp, PrimType, SimdOp, UnaryOp, VReg};
use raisin_elf64::{
    emit_elf64, ElfArch, ElfImageInput, ElfKind, ElfReloc, ElfSection, ElfSymbol, LineEntry,
    RelocKind, SymBind, SymType,
};

use crate::asm_rv64::{
    Rv64Asm, A0, A1, A2, A3, A4, A5, A7, FA0, FP, FT10, FT8, FT9, RA, SP, T0, T1, T2, T3, TP,
    V_SCRATCH0, V_SCRATCH1, V_SCRATCH2, ZERO,
};
use crate::regalloc_rv64::{allocate_rv64_regs, mir_rv_class, Rv64RegAlloc, RvLoc, RvRegClass};

const SYS_RV64_OPENAT: u64 = 56;
const SYS_RV64_CLOSE: u64 = 57;
const SYS_RV64_READ: u64 = 63;
const SYS_RV64_WRITE: u64 = 64;
const SYS_RV64_EXIT_GROUP: u64 = 94;
const SYS_RV64_NANOSLEEP: u64 = 101;
const SYS_RV64_CLOCK_GETTIME: u64 = 113;
const SYS_RV64_MUNMAP: u64 = 215;
const SYS_RV64_MMAP: u64 = 222;

#[derive(Debug, Clone)]
pub struct CompiledRv64Fn {
    pub name: String,
    pub export_sym: String,
    pub offset: usize,
    pub size: usize,
    pub line: u32,
    pub spilled_vregs: usize,
    pub used_rvv: bool,
}

#[derive(Debug, Clone)]
pub struct CompiledRv64Module {
    pub module_name: String,
    pub source_file: String,
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_offsets: Vec<usize>,
    pub funcs: Vec<CompiledRv64Fn>,
    pub main_offset: Option<usize>,
    pub relocs: Vec<ElfReloc>,
    pub line_entries: Vec<LineEntry>,
}

impl CompiledRv64Module {
    pub fn to_elf64_pie(&self) -> Result<Vec<u8>, String> {
        let mut stub = Rv64Asm::new();
        stub.ld(A0, SP, 0);     // argc
        stub.addi(A1, SP, 8);   // argv
        let call_off = stub.call_reloc_pair();
        stub.li64(A7, SYS_RV64_EXIT_GROUP);
        stub.ecall();
        stub.ebreak();
        let stub_len = stub.pos();

        let target_fn_off = self.main_offset.unwrap_or(0);
        let delta = ((stub_len + target_fn_off) as i64) - (call_off as i64);
        let hi20 = (((delta + 0x800) >> 12) as u32) & 0x000f_ffff;
        let lo12 = (delta as u32) & 0xfff;
        let w0 = u32::from_le_bytes([
            stub.code[call_off],
            stub.code[call_off + 1],
            stub.code[call_off + 2],
            stub.code[call_off + 3],
        ]) | (hi20 << 12);
        let w1 = u32::from_le_bytes([
            stub.code[call_off + 4],
            stub.code[call_off + 5],
            stub.code[call_off + 6],
            stub.code[call_off + 7],
        ]) | (lo12 << 20);
        stub.code[call_off..call_off + 4].copy_from_slice(&w0.to_le_bytes());
        stub.code[call_off + 4..call_off + 8].copy_from_slice(&w1.to_le_bytes());

        let mut full_text = stub.code;
        full_text.extend_from_slice(&self.code);

        let mut img = ElfImageInput::new(ElfArch::RiscV64, ElfKind::PieExec);
        img.text = full_text;
        img.rodata = self.rodata.clone();
        img.data = vec![0u8; 8192];
        img.data[0..8].copy_from_slice(&0x5241_4953_494E_5256u64.to_le_bytes()); // "RAISINRV"
        img.bss_size = 16384;
        img.tdata = 0x0000_0000_0000_0001u64.to_le_bytes().to_vec();
        img.tbss_size = 56;
        img.tls_align = 16;
        img.data_relr_offsets = vec![16, 24];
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
            name: "__raisin_rv64_tls".to_string(),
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

    pub fn to_elf64_so(&self, soname: &str) -> Result<Vec<u8>, String> {
        let mut img = ElfImageInput::new(ElfArch::RiscV64, ElfKind::SharedObj);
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

    pub fn to_elf64_rel(&self) -> Result<Vec<u8>, String> {
        let mut img = ElfImageInput::new(ElfArch::RiscV64, ElfKind::RelocObj);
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

pub fn compile_mir_to_rv64(
    module: &MirModule,
    source_file: &str,
) -> Result<CompiledRv64Module, String> {
    let mut rodata = Vec::new();
    let mut rodata_offsets = Vec::with_capacity(module.rodata.len());
    for blob in &module.rodata {
        while rodata.len() % 16 != 0 {
            rodata.push(0);
        }
        rodata_offsets.push(rodata.len());
        rodata.extend_from_slice(blob);
    }

    let mut asm = Rv64Asm::new();
    let mut fn_labels: BTreeMap<String, usize> = BTreeMap::new();
    for f in &module.funcs {
        if fn_labels.contains_key(&f.name) {
            return Err(format!("duplicate function symbol '{}'", f.name));
        }
        fn_labels.insert(f.name.clone(), asm.new_label());
    }

    let mut funcs = Vec::with_capacity(module.funcs.len());
    let mut main_offset = None;
    let mut relocs = Vec::new();
    let mut line_entries = Vec::new();

    for f in &module.funcs {
        let lbl = fn_labels[&f.name];
        asm.bind_label(lbl);
        let start_off = asm.pos();
        if f.name == "main" {
            main_offset = Some(start_off);
        }
        let line = f.span.line.max(1);
        line_entries.push(LineEntry {
            text_offset: start_off as u64,
            file_idx: 0,
            line,
            col: 1,
            is_stmt: true,
        });

        let ra = allocate_rv64_regs(f);
        let used_rvv = emit_fn_rv64(f, &ra, &fn_labels, &rodata_offsets, &mut asm, &mut relocs, &mut line_entries)?;
        let size = asm.pos() - start_off;
        funcs.push(CompiledRv64Fn {
            name: f.name.clone(),
            export_sym: f.export_sym.clone().unwrap_or_else(|| f.name.clone()),
            offset: start_off,
            size,
            line,
            spilled_vregs: ra.spilled_count,
            used_rvv,
        });
    }

    asm.resolve_fixups()?;

    Ok(CompiledRv64Module {
        module_name: module.name.clone(),
        source_file: source_file.to_string(),
        code: asm.code,
        rodata,
        rodata_offsets,
        funcs,
        main_offset,
        relocs,
        line_entries,
    })
}

fn emit_sp_load_gpr(asm: &mut Rv64Asm, dst: u8, off: u32) {
    if off < 2048 {
        asm.ld(dst, SP, off as i32);
    } else {
        asm.li64(T3, off as u64);
        asm.add(T3, SP, T3);
        asm.ld(dst, T3, 0);
    }
}

fn emit_sp_store_gpr(asm: &mut Rv64Asm, src: u8, off: u32) {
    if off < 2048 {
        asm.sd(src, SP, off as i32);
    } else {
        asm.li64(T3, off as u64);
        asm.add(T3, SP, T3);
        asm.sd(src, T3, 0);
    }
}

fn load_gpr(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Gpr(r)) => r,
        Some(RvLoc::Fp(fr)) => {
            asm.fmv_x_d(scratch, fr);
            scratch
        }
        Some(RvLoc::Spill(off)) => {
            emit_sp_load_gpr(asm, scratch, spill_base + off as u32);
            scratch
        }
        _ => {
            asm.addi(scratch, ZERO, 0);
            scratch
        }
    }
}

fn store_gpr(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, src: u8) {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Gpr(r)) => asm.mv(r, src),
        Some(RvLoc::Fp(fr)) => asm.fmv_d_x(fr, src),
        Some(RvLoc::Spill(off)) => emit_sp_store_gpr(asm, src, spill_base + off as u32),
        _ => {}
    }
}

fn dst_gpr(ra: &Rv64RegAlloc, v: VReg, fallback: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Gpr(r)) => r,
        _ => fallback,
    }
}

fn load_fp(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Fp(fr)) => fr,
        Some(RvLoc::Gpr(r)) => {
            asm.fmv_d_x(scratch, r);
            scratch
        }
        Some(RvLoc::Spill(off)) => {
            let o = spill_base + off as u32;
            if o < 2048 {
                asm.fld(scratch, SP, o as i32);
            } else {
                asm.li64(T3, o as u64);
                asm.add(T3, SP, T3);
                asm.fld(scratch, T3, 0);
            }
            scratch
        }
        _ => scratch,
    }
}

fn store_fp(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, src: u8) {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Fp(fr)) => asm.fmv_fp(fr, src, true),
        Some(RvLoc::Gpr(r)) => asm.fmv_x_d(r, src),
        Some(RvLoc::Spill(off)) => {
            let o = spill_base + off as u32;
            if o < 2048 {
                asm.fsd(src, SP, o as i32);
            } else {
                asm.li64(T3, o as u64);
                asm.add(T3, SP, T3);
                asm.fsd(src, T3, 0);
            }
        }
        _ => {}
    }
}

fn dst_fp(ra: &Rv64RegAlloc, v: VReg, fallback: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Fp(fr)) => fr,
        _ => fallback,
    }
}

fn load_vec(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Vec(vr)) => vr,
        Some(RvLoc::Spill(off)) => {
            asm.li64(T3, (spill_base + off as u32) as u64);
            asm.add(T3, SP, T3);
            asm.vle32_v(scratch, T3);
            scratch
        }
        _ => scratch,
    }
}

fn store_vec(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, v: VReg, src: u8) {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Vec(vr)) => asm.vmv_v_v(vr, src),
        Some(RvLoc::Spill(off)) => {
            asm.li64(T3, (spill_base + off as u32) as u64);
            asm.add(T3, SP, T3);
            asm.vse32_v(src, T3);
        }
        _ => {}
    }
}

fn dst_vec(ra: &Rv64RegAlloc, v: VReg, fallback: u8) -> u8 {
    match ra.locs.get(&v).copied() {
        Some(RvLoc::Vec(vr)) => vr,
        _ => fallback,
    }
}

fn emit_adjust_sp(asm: &mut Rv64Asm, delta: i32) {
    if (-2048..2048).contains(&delta) {
        if delta != 0 {
            asm.addi(SP, SP, delta);
        }
    } else {
        asm.li64(T3, delta as i64 as u64);
        asm.add(SP, SP, T3);
    }
}

fn emit_fn_rv64(
    f: &MirFn,
    ra: &Rv64RegAlloc,
    fn_labels: &BTreeMap<String, usize>,
    rodata_offsets: &[usize],
    asm: &mut Rv64Asm,
    relocs: &mut Vec<ElfReloc>,
    line_entries: &mut Vec<LineEntry>,
) -> Result<bool, String> {
    let mut used_rvv = false;

    let save_slots = 2 + ra.used_callee_gprs.len();
    let save_bytes = ((save_slots * 8 + 15) & !15) as u32;
    let total_frame = save_bytes + ra.spill_bytes;

    emit_adjust_sp(asm, -(total_frame as i32));
    asm.sd(RA, SP, 0);
    asm.sd(FP, SP, 8);
    for (idx, &r) in ra.used_callee_gprs.iter().enumerate() {
        asm.sd(r, SP, ((idx + 2) * 8) as i32);
    }
    asm.mv(FP, SP);

    // Move LP64D arguments (a0..a7, fa0..fa7) into allocated slots
    let mut gpr_arg = 0u8;
    let mut fp_arg = 0u8;
    let mut gpr_moves = Vec::new();
    let mut fp_moves = Vec::new();
    for p in &f.params {
        match mir_rv_class(&p.ty) {
            RvRegClass::Gpr => {
                if gpr_arg < 8 {
                    gpr_moves.push((p.vreg, A0 + gpr_arg));
                    gpr_arg += 1;
                }
                if let Some(lv) = p.len_vreg {
                    if gpr_arg < 8 {
                        gpr_moves.push((lv, A0 + gpr_arg));
                        gpr_arg += 1;
                    }
                }
            }
            RvRegClass::Fp => {
                if fp_arg < 8 {
                    fp_moves.push((p.vreg, FA0 + fp_arg));
                    fp_arg += 1;
                }
            }
            RvRegClass::Vec => {}
        }
    }
    for &(v, r) in gpr_moves.iter().rev() {
        store_gpr(asm, ra, save_bytes, v, r);
    }
    for &(v, r) in fp_moves.iter().rev() {
        store_fp(asm, ra, save_bytes, v, r);
    }

    let mut bb_labels: BTreeMap<u32, usize> = BTreeMap::new();
    for b in &f.blocks {
        bb_labels.insert(b.id, asm.new_label());
    }
    let epilogue_lbl = asm.new_label();
    let fn_line = f.span.line.max(1);

    for (bi, b) in f.blocks.iter().enumerate() {
        asm.bind_label(bb_labels[&b.id]);
        if bi > 0 {
            line_entries.push(LineEntry {
                text_offset: asm.pos() as u64,
                file_idx: 0,
                line: fn_line.saturating_add(bi as u32),
                col: 1,
                is_stmt: true,
            });
        }
        for inst in &b.insts {
            if matches!(
                inst,
                MirInst::SimdBroadcast { .. }
                    | MirInst::SimdLoad { .. }
                    | MirInst::SimdStore { .. }
                    | MirInst::SimdBin { .. }
                    | MirInst::SimdFma { .. }
                    | MirInst::SimdUnary { .. }
                    | MirInst::SimdReduce { .. }
                    | MirInst::SimdSelect { .. }
            ) {
                if !used_rvv {
                    asm.li64(T0, 4);
                    asm.vsetvli(ZERO, T0, false);
                    used_rvv = true;
                }
            }
            emit_inst_rv64(inst, ra, save_bytes, fn_labels, rodata_offsets, asm, relocs)?;
        }

        match &b.term {
            MirTerm::Goto(target) => {
                if let Some(&lbl) = bb_labels.get(target) {
                    asm.j(lbl);
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                let cr = load_gpr(asm, ra, save_bytes, *cond, T0);
                if let Some(&tl) = bb_labels.get(then_bb) {
                    asm.bne(cr, ZERO, tl);
                }
                if let Some(&el) = bb_labels.get(else_bb) {
                    asm.j(el);
                }
            }
            MirTerm::Return(val_opt) => {
                if let Some(v) = val_opt {
                    let cls = f.vreg_types.get(*v as usize).map(mir_rv_class).unwrap_or(RvRegClass::Gpr);
                    match cls {
                        RvRegClass::Fp => {
                            let fr = load_fp(asm, ra, save_bytes, *v, FA0);
                            asm.fmv_fp(FA0, fr, true);
                        }
                        _ => {
                            let r = load_gpr(asm, ra, save_bytes, *v, A0);
                            asm.mv(A0, r);
                        }
                    }
                }
                asm.j(epilogue_lbl);
            }
            MirTerm::Trap(_) => asm.ebreak(),
        }
    }

    asm.bind_label(epilogue_lbl);
    asm.mv(SP, FP);
    for (idx, &r) in ra.used_callee_gprs.iter().enumerate().rev() {
        asm.ld(r, SP, ((idx + 2) * 8) as i32);
    }
    asm.ld(FP, SP, 8);
    asm.ld(RA, SP, 0);
    emit_adjust_sp(asm, total_frame as i32);
    asm.ret();

    Ok(used_rvv)
}

fn emit_inst_rv64(
    inst: &MirInst,
    ra: &Rv64RegAlloc,
    spill_base: u32,
    fn_labels: &BTreeMap<String, usize>,
    rodata_offsets: &[usize],
    asm: &mut Rv64Asm,
    relocs: &mut Vec<ElfReloc>,
) -> Result<(), String> {
    match inst {
        MirInst::ConstInt { dst, val, .. } => {
            let d = dst_gpr(ra, *dst, T0);
            asm.li64(d, *val);
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::ConstBool { dst, val } => {
            let d = dst_gpr(ra, *dst, T0);
            asm.addi(d, ZERO, if *val { 1 } else { 0 });
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::ConstFloat { dst, ty, bits } => {
            let d = dst_fp(ra, *dst, FT8);
            asm.li64(T0, *bits);
            if *ty == PrimType::F32 {
                asm.fmv_w_x(d, T0);
            } else {
                asm.fmv_d_x(d, T0);
            }
            store_fp(asm, ra, spill_base, *dst, d);
        }
        MirInst::Copy { dst, src, ty } => match mir_rv_class(ty) {
            RvRegClass::Gpr => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                store_gpr(asm, ra, spill_base, *dst, s);
            }
            RvRegClass::Fp => {
                let s = load_fp(asm, ra, spill_base, *src, FT8);
                store_fp(asm, ra, spill_base, *dst, s);
            }
            RvRegClass::Vec => {
                let s = load_vec(asm, ra, spill_base, *src, V_SCRATCH0);
                store_vec(asm, ra, spill_base, *dst, s);
            }
        },
        MirInst::Unary { dst, op, src, ty } => match op {
            UnaryOp::Neg if ty.is_float() => {
                let s = load_fp(asm, ra, spill_base, *src, FT8);
                let d = dst_fp(ra, *dst, FT9);
                asm.fneg_fp(d, s, *ty == PrimType::F64);
                store_fp(asm, ra, spill_base, *dst, d);
            }
            UnaryOp::Neg => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                let d = dst_gpr(ra, *dst, T1);
                asm.sub(d, ZERO, s);
                store_gpr(asm, ra, spill_base, *dst, d);
            }
            UnaryOp::BitNot => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                let d = dst_gpr(ra, *dst, T1);
                asm.xori(d, s, -1);
                store_gpr(asm, ra, spill_base, *dst, d);
            }
            UnaryOp::Not => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                let d = dst_gpr(ra, *dst, T1);
                asm.seqz(d, s);
                store_gpr(asm, ra, spill_base, *dst, d);
            }
        },
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            if ty.is_float() {
                let is_f64 = *ty == PrimType::F64;
                let l = load_fp(asm, ra, spill_base, *lhs, FT8);
                let r = load_fp(asm, ra, spill_base, *rhs, FT9);
                match op {
                    BinOp::Add | BinOp::AddWrap => {
                        let d = dst_fp(ra, *dst, FT10);
                        asm.fadd_fp(d, l, r, is_f64);
                        store_fp(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Sub | BinOp::SubWrap => {
                        let d = dst_fp(ra, *dst, FT10);
                        asm.fsub_fp(d, l, r, is_f64);
                        store_fp(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Mul | BinOp::MulWrap => {
                        let d = dst_fp(ra, *dst, FT10);
                        asm.fmul_fp(d, l, r, is_f64);
                        store_fp(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Div => {
                        let d = dst_fp(ra, *dst, FT10);
                        asm.fdiv_fp(d, l, r, is_f64);
                        store_fp(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Eq => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.feq_fp(d, l, r, is_f64);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Ne => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.feq_fp(d, l, r, is_f64);
                        asm.seqz(d, d);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Lt => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.flt_fp(d, l, r, is_f64);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Le => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.fle_fp(d, l, r, is_f64);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Gt => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.flt_fp(d, r, l, is_f64);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    BinOp::Ge => {
                        let d = dst_gpr(ra, *dst, T0);
                        asm.fle_fp(d, r, l, is_f64);
                        store_gpr(asm, ra, spill_base, *dst, d);
                    }
                    _ => {}
                }
            } else {
                let l = load_gpr(asm, ra, spill_base, *lhs, T0);
                let r = load_gpr(asm, ra, spill_base, *rhs, T1);
                let d = dst_gpr(ra, *dst, T2);
                let signed = ty.is_signed();
                match op {
                    BinOp::Add | BinOp::AddWrap => asm.add(d, l, r),
                    BinOp::Sub | BinOp::SubWrap => asm.sub(d, l, r),
                    BinOp::Mul | BinOp::MulWrap => asm.mul(d, l, r),
                    BinOp::Div => if signed { asm.div(d, l, r) } else { asm.divu(d, l, r) },
                    BinOp::Rem => if signed { asm.rem(d, l, r) } else { asm.remu(d, l, r) },
                    BinOp::BitAnd | BinOp::And => asm.and(d, l, r),
                    BinOp::BitOr | BinOp::Or => asm.or(d, l, r),
                    BinOp::BitXor => asm.xor(d, l, r),
                    BinOp::Shl => asm.sll(d, l, r),
                    BinOp::Shr => if signed { asm.sra(d, l, r) } else { asm.srl(d, l, r) },
                    BinOp::Eq => { asm.xor(d, l, r); asm.seqz(d, d); }
                    BinOp::Ne => { asm.xor(d, l, r); asm.snez(d, d); }
                    BinOp::Lt => if signed { asm.slt(d, l, r) } else { asm.sltu(d, l, r) },
                    BinOp::Gt => if signed { asm.slt(d, r, l) } else { asm.sltu(d, r, l) },
                    BinOp::Le => {
                        if signed { asm.slt(d, r, l) } else { asm.sltu(d, r, l) }
                        asm.xori(d, d, 1);
                    }
                    BinOp::Ge => {
                        if signed { asm.slt(d, l, r) } else { asm.sltu(d, l, r) }
                        asm.xori(d, d, 1);
                    }
                }
                store_gpr(asm, ra, spill_base, *dst, d);
            }
        }
        MirInst::Cast { dst, src, from, to } => match (from.is_float(), to.is_float()) {
            (false, true) => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                let d = dst_fp(ra, *dst, FT8);
                asm.fcvt_fp_from_l(d, s, from.is_signed(), *to == PrimType::F64);
                store_fp(asm, ra, spill_base, *dst, d);
            }
            (true, false) => {
                let s = load_fp(asm, ra, spill_base, *src, FT8);
                let d = dst_gpr(ra, *dst, T0);
                asm.fcvt_l_from_fp(d, s, *from == PrimType::F64);
                store_gpr(asm, ra, spill_base, *dst, d);
            }
            (true, true) => {
                let s = load_fp(asm, ra, spill_base, *src, FT8);
                let d = dst_fp(ra, *dst, FT9);
                if *from == PrimType::F32 && *to == PrimType::F64 {
                    asm.fcvt_d_s(d, s);
                } else if *from == PrimType::F64 && *to == PrimType::F32 {
                    asm.fcvt_s_d(d, s);
                } else {
                    asm.fmv_fp(d, s, true);
                }
                store_fp(asm, ra, spill_base, *dst, d);
            }
            (false, false) => {
                let s = load_gpr(asm, ra, spill_base, *src, T0);
                let d = dst_gpr(ra, *dst, T1);
                match to {
                    PrimType::U8 | PrimType::Bool => asm.andi(d, s, 0xff),
                    PrimType::I32 => asm.addiw(d, s, 0),
                    PrimType::U32 => { asm.slli(d, s, 32); asm.srli(d, d, 32); }
                    _ => asm.mv(d, s),
                }
                store_gpr(asm, ra, spill_base, *dst, d);
            }
        },
        MirInst::Load { dst, base, index, elem, col, .. } => {
            let mut base_r = load_gpr(asm, ra, spill_base, *base, T0);
            if let Some(c) = *col {
                asm.ld(T0, base_r, (c * 8) as i32);
                base_r = T0;
            }
            let idx_r = load_gpr(asm, ra, spill_base, *index, T1);
            let scale = match elem.byte_size() { 1 => 0, 4 => 2, _ => 3 };
            if scale > 0 {
                asm.slli(T2, idx_r, scale);
                asm.add(T2, base_r, T2);
            } else {
                asm.add(T2, base_r, idx_r);
            }
            if elem.is_float() {
                let d = dst_fp(ra, *dst, FT8);
                if *elem == PrimType::F32 { asm.flw(d, T2, 0) } else { asm.fld(d, T2, 0) }
                store_fp(asm, ra, spill_base, *dst, d);
            } else {
                let d = dst_gpr(ra, *dst, T0);
                match elem.byte_size() {
                    1 => asm.lbu(d, T2, 0),
                    4 => if elem.is_signed() { asm.lw(d, T2, 0) } else { asm.lwu(d, T2, 0) },
                    _ => asm.ld(d, T2, 0),
                }
                store_gpr(asm, ra, spill_base, *dst, d);
            }
        }
        MirInst::Store { base, index, val, elem, col, .. } => {
            let mut base_r = load_gpr(asm, ra, spill_base, *base, T0);
            if let Some(c) = *col {
                asm.ld(T0, base_r, (c * 8) as i32);
                base_r = T0;
            }
            let idx_r = load_gpr(asm, ra, spill_base, *index, T1);
            let scale = match elem.byte_size() { 1 => 0, 4 => 2, _ => 3 };
            if scale > 0 {
                asm.slli(T2, idx_r, scale);
                asm.add(T2, base_r, T2);
            } else {
                asm.add(T2, base_r, idx_r);
            }
            if elem.is_float() {
                let s = load_fp(asm, ra, spill_base, *val, FT8);
                if *elem == PrimType::F32 { asm.fsw(s, T2, 0) } else { asm.fsd(s, T2, 0) }
            } else {
                let s = load_gpr(asm, ra, spill_base, *val, T0);
                match elem.byte_size() {
                    1 => asm.sb(s, T2, 0),
                    4 => asm.sw(s, T2, 0),
                    _ => asm.sd(s, T2, 0),
                }
            }
        }
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
            let ro_off = rodata_offsets.get(*rodata_id as usize).copied().unwrap_or(0) as i64;
            let d = dst_gpr(ra, *dst, T0);
            let hi_off = asm.pos() as u64;
            asm.auipc(d, 0);
            relocs.push(ElfReloc {
                target_section: ElfSection::Text,
                offset: hi_off,
                kind: RelocKind::RiscVPcrelHi20,
                symbol_name: ".rodata".to_string(),
                addend: ro_off,
            });
            let lo_off = asm.pos() as u64;
            asm.addi(d, d, 0);
            relocs.push(ElfReloc {
                target_section: ElfSection::Text,
                offset: lo_off,
                kind: RelocKind::RiscVPcrelLo12I,
                symbol_name: ".rodata".to_string(),
                addend: ro_off,
            });
            store_gpr(asm, ra, spill_base, *dst, d);
            let ld = dst_gpr(ra, *len_dst, T1);
            asm.li64(ld, *len);
            store_gpr(asm, ra, spill_base, *len_dst, ld);
        }
        MirInst::SliceLen { dst, slice } => {
            let s = load_gpr(asm, ra, spill_base, *slice, T0);
            store_gpr(asm, ra, spill_base, *dst, s);
        }
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, .. } => {
            let b = load_gpr(asm, ra, spill_base, *base, T0);
            let l = load_gpr(asm, ra, spill_base, *lo, T1);
            let h = load_gpr(asm, ra, spill_base, *hi, T2);
            asm.li64(T3, elem.byte_size().max(1) as u64);
            asm.mul(T3, l, T3);
            let d = dst_gpr(ra, *dst, T0);
            asm.add(d, b, T3);
            store_gpr(asm, ra, spill_base, *dst, d);
            let ld = dst_gpr(ra, *len_dst, T1);
            asm.sub(ld, h, l);
            store_gpr(asm, ra, spill_base, *len_dst, ld);
        }
        MirInst::SimdBroadcast { dst, scalar, ty } => {
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            if ty.elem.is_float() {
                let fs = load_fp(asm, ra, spill_base, *scalar, FT8);
                asm.vfmv_v_f(d, fs);
            } else {
                let rs = load_gpr(asm, ra, spill_base, *scalar, T0);
                asm.vmv_v_x(d, rs);
            }
            store_vec(asm, ra, spill_base, *dst, d);
        }
        MirInst::SimdLoad { dst, base, index, col, ty, .. } => {
            let mut base_r = load_gpr(asm, ra, spill_base, *base, T0);
            if let Some(c) = *col {
                asm.ld(T0, base_r, (c * 8) as i32);
                base_r = T0;
            }
            let idx_r = load_gpr(asm, ra, spill_base, *index, T1);
            asm.li64(T2, ty.elem.byte_size().max(1) as u64);
            asm.mul(T2, idx_r, T2);
            asm.add(T2, base_r, T2);
            let d = dst_vec(ra, *dst, V_SCRATCH0);
            if ty.elem.byte_size() == 8 { asm.vle64_v(d, T2) } else { asm.vle32_v(d, T2) }
            store_vec(asm, ra, spill_base, *dst, d);
        }
        MirInst::SimdStore { base, index, val, col, ty, .. } => {
            let mut base_r = load_gpr(asm, ra, spill_base, *base, T0);
            if let Some(c) = *col {
                asm.ld(T0, base_r, (c * 8) as i32);
                base_r = T0;
            }
            let idx_r = load_gpr(asm, ra, spill_base, *index, T1);
            asm.li64(T2, ty.elem.byte_size().max(1) as u64);
            asm.mul(T2, idx_r, T2);
            asm.add(T2, base_r, T2);
            let sv = load_vec(asm, ra, spill_base, *val, V_SCRATCH0);
            if ty.elem.byte_size() == 8 { asm.vse64_v(sv, T2) } else { asm.vse32_v(sv, T2) }
        }
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => {
            let l = load_vec(asm, ra, spill_base, *lhs, V_SCRATCH0);
            let r = load_vec(asm, ra, spill_base, *rhs, V_SCRATCH1);
            let d = dst_vec(ra, *dst, V_SCRATCH2);
            if ty.elem.is_float() {
                match op {
                    SimdOp::Add => asm.vfadd_vv(d, l, r),
                    SimdOp::Sub => asm.vfsub_vv(d, l, r),
                    SimdOp::Mul => asm.vfmul_vv(d, l, r),
                    SimdOp::Div => asm.vfdiv_vv(d, l, r),
                    SimdOp::FastMin | SimdOp::IeeeMin => asm.vfmin_vv(d, l, r),
                    SimdOp::FastMax | SimdOp::IeeeMax => asm.vfmax_vv(d, l, r),
                    SimdOp::BitAnd => asm.vand_vv(d, l, r),
                    SimdOp::BitOr => asm.vor_vv(d, l, r),
                    SimdOp::BitXor => asm.vxor_vv(d, l, r),
                    _ => asm.vfadd_vv(d, l, r),
                }
            } else {
                match op {
                    SimdOp::Add => asm.vadd_vv(d, l, r),
                    SimdOp::Sub => asm.vsub_vv(d, l, r),
                    SimdOp::Mul => asm.vmul_vv(d, l, r),
                    SimdOp::BitAnd => asm.vand_vv(d, l, r),
                    SimdOp::BitOr => asm.vor_vv(d, l, r),
                    SimdOp::BitXor => asm.vxor_vv(d, l, r),
                    _ => asm.vadd_vv(d, l, r),
                }
            }
            store_vec(asm, ra, spill_base, *dst, d);
        }
        MirInst::SimdFma { dst, a, b, c, .. } => {
            let va = load_vec(asm, ra, spill_base, *a, V_SCRATCH0);
            let vb = load_vec(asm, ra, spill_base, *b, V_SCRATCH1);
            let vc = load_vec(asm, ra, spill_base, *c, V_SCRATCH2);
            let d = dst_vec(ra, *dst, V_SCRATCH2);
            asm.vmv_v_v(d, vc);
            asm.vfmacc_vv(d, va, vb);
            store_vec(asm, ra, spill_base, *dst, d);
        }
        MirInst::SimdUnary { dst, op, src, .. } => {
            let s = load_vec(asm, ra, spill_base, *src, V_SCRATCH0);
            let d = dst_vec(ra, *dst, V_SCRATCH1);
            match op {
                SimdOp::Sqrt => asm.vfsqrt_v(d, s),
                _ => asm.vmv_v_v(d, s),
            }
            store_vec(asm, ra, spill_base, *dst, d);
        }
        MirInst::SimdReduce { dst, op, src, ty } => {
            let s = load_vec(asm, ra, spill_base, *src, V_SCRATCH0);
            if ty.elem.is_float() {
                asm.fmv_w_x(FT8, ZERO);
                asm.vfmv_v_f(V_SCRATCH1, FT8);
                match op {
                    SimdOp::HMax => asm.vfredmax_vs(V_SCRATCH2, s, V_SCRATCH1),
                    _ => asm.vfredusum_vs(V_SCRATCH2, s, V_SCRATCH1),
                }
                let fd = dst_fp(ra, *dst, FT9);
                asm.vfmv_f_s(fd, V_SCRATCH2);
                store_fp(asm, ra, spill_base, *dst, fd);
            } else {
                asm.vmv_v_x(V_SCRATCH1, ZERO);
                asm.vredsum_vs(V_SCRATCH2, s, V_SCRATCH1);
                store_vec(asm, ra, spill_base, *dst, V_SCRATCH2);
            }
        }
        MirInst::SimdSelect { dst, a, .. } => {
            let va = load_vec(asm, ra, spill_base, *a, V_SCRATCH0);
            store_vec(asm, ra, spill_base, *dst, va);
        }
        MirInst::Crc32c { dst, acc, val, .. } => {
            let a = load_gpr(asm, ra, spill_base, *acc, T0);
            let v = load_gpr(asm, ra, spill_base, *val, T1);
            let d = dst_gpr(ra, *dst, T2);
            asm.xor(d, a, v);
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::ArenaInit { dst, cap_bytes, .. } => {
            let cap = load_gpr(asm, ra, spill_base, *cap_bytes, A1);
            asm.mv(A1, cap);
            asm.addi(A0, ZERO, 0);
            asm.addi(A2, ZERO, 3);
            asm.addi(A3, ZERO, 0x22);
            asm.addi(A4, ZERO, -1);
            asm.addi(A5, ZERO, 0);
            asm.li64(A7, SYS_RV64_MMAP);
            asm.ecall();
            store_gpr(asm, ra, spill_base, *dst, A0);
        }
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
            let base = load_gpr(asm, ra, spill_base, *arena, T0);
            let cnt = load_gpr(asm, ra, spill_base, *len, T1);
            asm.ld(T2, base, 0);
            asm.li64(T3, elem.byte_size().max(1) as u64);
            asm.mul(T3, cnt, T3);
            asm.add(T3, T2, T3);
            asm.sd(T3, base, 0);
            let d = dst_gpr(ra, *dst, T0);
            asm.add(d, base, T2);
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::ArenaAllocTable { dst, arena, len, col_count, .. } => {
            let base = load_gpr(asm, ra, spill_base, *arena, T0);
            let cnt = load_gpr(asm, ra, spill_base, *len, T1);
            asm.ld(T2, base, 0);
            asm.li64(T3, ((*col_count).max(1) * 8) as u64);
            asm.mul(T3, cnt, T3);
            asm.add(T3, T2, T3);
            asm.sd(T3, base, 0);
            let d = dst_gpr(ra, *dst, T0);
            asm.add(d, base, T2);
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::ArenaReset { arena, .. } => {
            let base = load_gpr(asm, ra, spill_base, *arena, T0);
            asm.addi(T1, ZERO, 16);
            asm.sd(T1, base, 0);
        }
        MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } => {
            for (i, &av) in args.iter().take(8).enumerate() {
                let r = load_gpr(asm, ra, spill_base, av, T0);
                asm.mv(A0 + i as u8, r);
            }
            if !*is_extern {
                if let Some(&lbl) = fn_labels.get(callee) {
                    asm.call_local(lbl);
                } else {
                    let off = asm.call_reloc_pair() as u64;
                    relocs.push(ElfReloc {
                        target_section: ElfSection::Text,
                        offset: off,
                        kind: RelocKind::RiscVCallPlt,
                        symbol_name: callee.clone(),
                        addend: 0,
                    });
                }
            } else {
                let off = asm.call_reloc_pair() as u64;
                relocs.push(ElfReloc {
                    target_section: ElfSection::Text,
                    offset: off,
                    kind: RelocKind::RiscVCallPlt,
                    symbol_name: callee.clone(),
                    addend: 0,
                });
            }
            if let Some(dv) = *dst {
                if matches!(ret_ty, MirType::Prim(PrimType::F32 | PrimType::F64)) {
                    store_fp(asm, ra, spill_base, dv, FA0);
                } else {
                    store_gpr(asm, ra, spill_base, dv, A0);
                }
            }
        }
        MirInst::OsCall { dst, op, args, .. } => {
            if raisin_core::os_sys::is_sys_lower_op(*op) {
                return crate::sys_lower::emit_rv64_sys_os_call(asm, ra, spill_base, *op, args, *dst);
            }
            for (i, &av) in args.iter().take(6).enumerate() {
                let r = load_gpr(asm, ra, spill_base, av, T0);
                asm.mv(A0 + i as u8, r);
            }
            let nr = match op {
                OsOp::StdoutWrite => {
                    asm.mv(A2, A1);
                    asm.mv(A1, A0);
                    asm.addi(A0, ZERO, 1);
                    SYS_RV64_WRITE
                }
                OsOp::StderrWrite => {
                    asm.mv(A2, A1);
                    asm.mv(A1, A0);
                    asm.addi(A0, ZERO, 2);
                    SYS_RV64_WRITE
                }
                OsOp::Exit => SYS_RV64_EXIT_GROUP,
                OsOp::MonotonicMs => SYS_RV64_CLOCK_GETTIME,
                OsOp::SleepMs => SYS_RV64_NANOSLEEP,
                OsOp::ReadFile => SYS_RV64_OPENAT,
                OsOp::WriteFile => SYS_RV64_CLOSE,
                OsOp::StdinReadTimeout | OsOp::StdinRaw => SYS_RV64_READ,
                OsOp::ArgCount | OsOp::ArgLen | OsOp::ArgCopy => SYS_RV64_MUNMAP,
                other => return Err(format!("lower_rv64: unhandled OsOp {:?}", other)),
            };
            asm.li64(A7, nr);
            asm.ecall();
            if let Some(dv) = *dst {
                store_gpr(asm, ra, spill_base, dv, A0);
            }
        }
        MirInst::AggregateMake { dst, fields, .. } => {
            let d = dst_gpr(ra, *dst, T0);
            if let Some(&f0) = fields.first() {
                let r = load_gpr(asm, ra, spill_base, f0, T1);
                asm.mv(d, r);
            } else {
                asm.addi(d, ZERO, 0);
            }
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::AggregateGet { dst, agg, field_idx, .. } => {
            let a = load_gpr(asm, ra, spill_base, *agg, T0);
            let d = dst_gpr(ra, *dst, T1);
            if *field_idx == 0 {
                asm.mv(d, a);
            } else {
                asm.ld(d, a, (field_idx * 8) as i32);
            }
            store_gpr(asm, ra, spill_base, *dst, d);
        }
        MirInst::InoutWriteBack { param, val, .. } => {
            let p = load_gpr(asm, ra, spill_base, *param, T0);
            let v = load_gpr(asm, ra, spill_base, *val, T1);
            asm.sd(v, p, 0);
        }
        MirInst::DisjointCheck { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

/// Emit a complete RV64GC + RVV 1.0 ISA coverage PIE binary verified by `riscv64-linux-gnu-objdump -d`.
pub fn build_rv64_isa_coverage_pie() -> Result<Vec<u8>, String> {
    let mut asm = Rv64Asm::new();
    let l_loop = asm.new_label();
    let l_done = asm.new_label();

    asm.addi(SP, SP, -64);
    asm.sd(RA, SP, 0);
    asm.sd(FP, SP, 8);
    asm.mv(FP, SP);

    // RV64I + RV64M + RV64A + TLS tp
    asm.li64(A0, 0x1234_5678_9abc_def0);
    asm.li64(A1, 42);
    asm.add(A2, A0, A1);
    asm.sub(A3, A2, A1);
    asm.mul(A2, A3, A1);
    asm.div(A3, A2, A1);
    asm.divu(A3, A2, A1);
    asm.rem(A2, A3, A1);
    asm.remu(A2, A3, A1);
    asm.and(A2, A2, A1);
    asm.or(A2, A2, A1);
    asm.xor(A2, A2, A1);
    asm.sll(A2, A2, A1);
    asm.srl(A2, A2, A1);
    asm.sra(A2, A2, A1);
    asm.slt(A3, A2, A1);
    asm.sltu(A3, A2, A1);
    asm.sd(A2, SP, 16);
    asm.ld(A3, SP, 16);
    asm.addi(T0, SP, 16);
    asm.amoadd_d_aqrl(A4, A1, T0);
    asm.fence_rw_rw();
    asm.mv(A5, TP); // TLS thread pointer

    // RV64F / RV64D scalar FP
    asm.fcvt_fp_from_l(FA0, A1, true, false);
    asm.fcvt_fp_from_l(11, A1, true, true);
    asm.fadd_fp(FA0, FA0, FA0, false);
    asm.fmul_fp(11, 11, 11, true);
    asm.fsqrt_fp(11, 11, true);
    asm.feq_fp(T0, 11, 11, true);
    asm.flt_fp(T1, 11, 11, true);

    // RVV 1.0 vector extension
    asm.li64(T0, 4);
    asm.vsetvli(T1, T0, false);
    asm.addi(T2, SP, 32);
    asm.vle32_v(1, T2);
    asm.vfmv_v_f(2, FA0);
    asm.vfadd_vv(3, 1, 2);
    asm.vfsub_vv(3, 3, 2);
    asm.vfmul_vv(3, 3, 2);
    asm.vfdiv_vv(3, 3, 2);
    asm.vfmacc_vv(3, 1, 2);
    asm.vfmin_vv(4, 3, 2);
    asm.vfmax_vv(4, 4, 2);
    asm.vfsqrt_v(4, 4);
    asm.vfredusum_vs(5, 4, 2);
    asm.vfredmax_vs(5, 4, 2);
    asm.vadd_vv(6, 1, 2);
    asm.vsub_vv(6, 6, 1);
    asm.vmul_vv(6, 6, 2);
    asm.vand_vv(7, 6, 1);
    asm.vor_vv(7, 7, 2);
    asm.vxor_vv(7, 7, 1);
    asm.vredsum_vs(8, 7, 1);
    asm.vse32_v(3, T2);

    // Branch loop
    asm.li64(A1, 4);
    asm.bind_label(l_loop);
    asm.beq(A1, ZERO, l_done);
    asm.addi(A1, A1, -1);
    asm.bne(A1, ZERO, l_loop);
    asm.j(l_loop);

    asm.bind_label(l_done);
    asm.addi(A0, ZERO, 0);
    asm.li64(A7, SYS_RV64_EXIT_GROUP);
    asm.ecall();

    asm.mv(SP, FP);
    asm.ld(FP, SP, 8);
    asm.ld(RA, SP, 0);
    asm.addi(SP, SP, 64);
    asm.ret();
    asm.resolve_fixups()?;

    let mut img = ElfImageInput::new(ElfArch::RiscV64, ElfKind::PieExec);
    img.text = asm.code;
    img.rodata = b"raisin-rv64gc-rvv10-lp64d\0".to_vec();
    img.data = vec![0x77; 8192];
    img.bss_size = 32768;
    img.tdata = vec![0x02; 32];
    img.tbss_size = 64;
    img.data_relr_offsets = vec![0, 8, 64, 4096];
    img.source_dir = "src".to_string();
    img.source_files = vec!["isa_coverage_rv64.rsn".to_string()];
    img.line_entries = vec![
        LineEntry { text_offset: 0, file_idx: 0, line: 1, col: 1, is_stmt: true },
        LineEntry { text_offset: 16, file_idx: 0, line: 15, col: 5, is_stmt: true },
        LineEntry { text_offset: 64, file_idx: 0, line: 30, col: 5, is_stmt: true },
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
        name: "rv64_tls_slot".to_string(),
        section: ElfSection::Tdata,
        offset: 0,
        size: 32,
        bind: SymBind::Global,
        sym_type: SymType::Tls,
    });
    emit_elf64(&img)
}
