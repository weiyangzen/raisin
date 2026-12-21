// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Native RISC-V 64 (`RV64GC` + `RVV 1.0`, `EM_RISCV = 243`) Machine-Code Assembler.
//! Zero external assembler or LLVM dependencies: encodes RV64I, M, A, F, D, and RVV 1.0
//! vector instructions directly into little-endian 32-bit machine words with label fixups.

// psABI GPR register numbers
pub const ZERO: u8 = 0;
pub const RA: u8 = 1;
pub const SP: u8 = 2;
pub const GP: u8 = 3;
pub const TP: u8 = 4; // TLS thread pointer
pub const T0: u8 = 5;
pub const T1: u8 = 6;
pub const T2: u8 = 7;
pub const FP: u8 = 8; // s0 / fp
pub const S1: u8 = 9;
pub const A0: u8 = 10;
pub const A1: u8 = 11;
pub const A2: u8 = 12;
pub const A3: u8 = 13;
pub const A4: u8 = 14;
pub const A5: u8 = 15;
pub const A6: u8 = 16;
pub const A7: u8 = 17;
pub const T3: u8 = 28;
pub const T4: u8 = 29;
pub const T5: u8 = 30;
pub const T6: u8 = 31;

// psABI FP register numbers
pub const FA0: u8 = 10;
pub const FT8: u8 = 28;
pub const FT9: u8 = 29;
pub const FT10: u8 = 30;

// RVV 1.0 scratch vector registers
pub const V_SCRATCH0: u8 = 29;
pub const V_SCRATCH1: u8 = 30;
pub const V_SCRATCH2: u8 = 31;

#[derive(Debug, Clone, Copy)]
enum RvFixupKind {
    Jal,    // J-type +/- 1 MiB
    Branch, // B-type +/- 4 KiB
}

#[derive(Debug, Clone, Copy)]
struct RvFixup {
    offset: usize,
    label: usize,
    kind: RvFixupKind,
}

#[derive(Debug, Default)]
pub struct Rv64Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<RvFixup>,
}

#[inline]
fn enc_r(funct7: u32, rs2: u8, rs1: u8, funct3: u32, rd: u8, opcode: u32) -> u32 {
    ((funct7 & 0x7f) << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((funct3 & 7) << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

#[inline]
fn enc_i(imm12: i32, rs1: u8, funct3: u32, rd: u8, opcode: u32) -> u32 {
    (((imm12 as u32) & 0xfff) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((funct3 & 7) << 12)
        | ((rd as u32 & 31) << 7)
        | (opcode & 0x7f)
}

#[inline]
fn enc_s(imm12: i32, rs2: u8, rs1: u8, funct3: u32, opcode: u32) -> u32 {
    let u = imm12 as u32;
    let hi = (u >> 5) & 0x7f;
    let lo = u & 0x1f;
    (hi << 25)
        | ((rs2 as u32 & 31) << 20)
        | ((rs1 as u32 & 31) << 15)
        | ((funct3 & 7) << 12)
        | (lo << 7)
        | (opcode & 0x7f)
}

#[inline]
fn enc_u(imm20: u32, rd: u8, opcode: u32) -> u32 {
    ((imm20 & 0x000f_ffff) << 12) | ((rd as u32 & 31) << 7) | (opcode & 0x7f)
}

#[inline]
fn enc_v(funct6: u32, vm: u32, vs2: u8, vs1: u8, funct3: u32, vd: u8) -> u32 {
    ((funct6 & 0x3f) << 26)
        | ((vm & 1) << 25)
        | ((vs2 as u32 & 31) << 20)
        | ((vs1 as u32 & 31) << 15)
        | ((funct3 & 7) << 12)
        | ((vd as u32 & 31) << 7)
        | 0x57
}

impl Rv64Asm {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn pos(&self) -> usize {
        self.code.len()
    }

    #[inline]
    pub fn emit(&mut self, word: u32) {
        self.code.extend_from_slice(&word.to_le_bytes());
    }

    pub fn new_label(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, label: usize) {
        self.labels[label] = Some(self.code.len());
    }

    pub fn resolve_fixups(&mut self) -> Result<(), String> {
        for f in &self.fixups {
            let target = self.labels[f.label]
                .ok_or_else(|| format!("Rv64Asm: unbound label {}", f.label))?;
            let delta = (target as isize) - (f.offset as isize);
            if delta % 2 != 0 {
                return Err("Rv64Asm: unaligned branch offset".to_string());
            }
            let mut word = u32::from_le_bytes([
                self.code[f.offset],
                self.code[f.offset + 1],
                self.code[f.offset + 2],
                self.code[f.offset + 3],
            ]);
            let d = delta as u32;
            match f.kind {
                RvFixupKind::Jal => {
                    if !(-(1 << 20)..(1 << 20)).contains(&delta) {
                        return Err(format!("Rv64Asm: JAL out of range ({})", delta));
                    }
                    let b20 = (d >> 20) & 0x1;
                    let b10_1 = (d >> 1) & 0x3ff;
                    let b11 = (d >> 11) & 0x1;
                    let b19_12 = (d >> 12) & 0xff;
                    word = (word & 0x0000_0fff) | (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12);
                }
                RvFixupKind::Branch => {
                    if !(-4096..4096).contains(&delta) {
                        return Err(format!("Rv64Asm: B-type branch out of range ({})", delta));
                    }
                    let b12 = (d >> 12) & 0x1;
                    let b10_5 = (d >> 5) & 0x3f;
                    let b4_1 = (d >> 1) & 0xf;
                    let b11 = (d >> 11) & 0x1;
                    word = (word & 0x01ff_f07f) | (b12 << 31) | (b10_5 << 25) | (b4_1 << 8) | (b11 << 7);
                }
            }
            self.code[f.offset..f.offset + 4].copy_from_slice(&word.to_le_bytes());
        }
        Ok(())
    }

    // ---- System / Control / PC-Relative ----
    pub fn nop(&mut self) { self.addi(ZERO, ZERO, 0); }
    pub fn ecall(&mut self) { self.emit(0x0000_0073); }
    pub fn ebreak(&mut self) { self.emit(0x0010_0073); }
    pub fn fence_rw_rw(&mut self) { self.emit(0x0330_000f); }
    pub fn ret(&mut self) { self.jalr(ZERO, RA, 0); }

    pub fn lui(&mut self, rd: u8, imm20: u32) { self.emit(enc_u(imm20, rd, 0x37)); }
    pub fn auipc(&mut self, rd: u8, imm20: u32) { self.emit(enc_u(imm20, rd, 0x17)); }
    pub fn jalr(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 0, rd, 0x67)); }

    pub fn jal(&mut self, rd: u8, label: usize) {
        let off = self.code.len();
        self.emit(((rd as u32 & 31) << 7) | 0x6f);
        self.fixups.push(RvFixup { offset: off, label, kind: RvFixupKind::Jal });
    }
    pub fn j(&mut self, label: usize) { self.jal(ZERO, label); }
    pub fn call_local(&mut self, label: usize) { self.jal(RA, label); }

    /// Emit 2-instruction `auipc ra, 0; jalr ra, ra, 0` sequence for `R_RISCV_CALL_PLT` relocation.
    pub fn call_reloc_pair(&mut self) -> usize {
        let off = self.code.len();
        self.auipc(RA, 0);
        self.jalr(RA, RA, 0);
        off
    }

    fn emit_branch(&mut self, funct3: u32, rs1: u8, rs2: u8, label: usize) {
        let off = self.code.len();
        let word = ((rs2 as u32 & 31) << 20)
            | ((rs1 as u32 & 31) << 15)
            | ((funct3 & 7) << 12)
            | 0x63;
        self.emit(word);
        self.fixups.push(RvFixup { offset: off, label, kind: RvFixupKind::Branch });
    }
    pub fn beq(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(0, rs1, rs2, label); }
    pub fn bne(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(1, rs1, rs2, label); }
    pub fn blt(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(4, rs1, rs2, label); }
    pub fn bge(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(5, rs1, rs2, label); }
    pub fn bltu(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(6, rs1, rs2, label); }
    pub fn bgeu(&mut self, rs1: u8, rs2: u8, label: usize) { self.emit_branch(7, rs1, rs2, label); }

    // ---- RV64I Integer Immediate & Register ALU ----
    pub fn addi(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 0, rd, 0x13)); }
    pub fn addiw(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 0, rd, 0x1b)); }
    pub fn slti(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 2, rd, 0x13)); }
    pub fn sltiu(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 3, rd, 0x13)); }
    pub fn xori(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 4, rd, 0x13)); }
    pub fn ori(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 6, rd, 0x13)); }
    pub fn andi(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 7, rd, 0x13)); }
    pub fn slli(&mut self, rd: u8, rs1: u8, shamt: u8) { self.emit(enc_i((shamt & 63) as i32, rs1, 1, rd, 0x13)); }
    pub fn srli(&mut self, rd: u8, rs1: u8, shamt: u8) { self.emit(enc_i((shamt & 63) as i32, rs1, 5, rd, 0x13)); }
    pub fn srai(&mut self, rd: u8, rs1: u8, shamt: u8) { self.emit(enc_i((0x400 | (shamt as u32 & 63)) as i32, rs1, 5, rd, 0x13)); }

    pub fn mv(&mut self, rd: u8, rs1: u8) {
        if rd != rs1 {
            self.addi(rd, rs1, 0);
        }
    }

    /// Materialize any 64-bit constant into `rd` using minimal LUI/ADDI/SLLI sequence.
    pub fn li64(&mut self, rd: u8, val: u64) {
        let sval = val as i64;
        if (-2048..2048).contains(&sval) {
            self.addi(rd, ZERO, sval as i32);
            return;
        }
        if (i32::MIN as i64..=i32::MAX as i64).contains(&sval) {
            let v32 = sval as i32;
            let hi = ((v32.wrapping_add(0x800)) >> 12) as u32;
            let lo = v32.wrapping_sub((hi << 12) as i32);
            self.lui(rd, hi);
            if lo != 0 {
                self.addi(rd, rd, lo);
            }
            return;
        }
        // Full 64-bit synthesis: build upper 32 bits, shift left 32, fold lower 32 bits in 11-bit chunks
        let hi32 = (val >> 32) as i32;
        self.li64(rd, hi32 as i64 as u64);
        self.slli(rd, rd, 11);
        self.ori(rd, rd, ((val >> 21) & 0x7ff) as i32);
        self.slli(rd, rd, 11);
        self.ori(rd, rd, ((val >> 10) & 0x7ff) as i32);
        self.slli(rd, rd, 10);
        self.ori(rd, rd, (val & 0x3ff) as i32);
    }

    pub fn add(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 0, rd, 0x33)); }
    pub fn sub(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x20, rs2, rs1, 0, rd, 0x33)); }
    pub fn sll(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 1, rd, 0x33)); }
    pub fn slt(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 2, rd, 0x33)); }
    pub fn sltu(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 3, rd, 0x33)); }
    pub fn xor(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 4, rd, 0x33)); }
    pub fn srl(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 5, rd, 0x33)); }
    pub fn sra(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x20, rs2, rs1, 5, rd, 0x33)); }
    pub fn or(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 6, rd, 0x33)); }
    pub fn and(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x00, rs2, rs1, 7, rd, 0x33)); }
    pub fn seqz(&mut self, rd: u8, rs1: u8) { self.sltiu(rd, rs1, 1); }
    pub fn snez(&mut self, rd: u8, rs1: u8) { self.sltu(rd, ZERO, rs1); }

    // ---- RV64M Multiply / Divide ----
    pub fn mul(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x01, rs2, rs1, 0, rd, 0x33)); }
    pub fn div(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x01, rs2, rs1, 4, rd, 0x33)); }
    pub fn divu(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x01, rs2, rs1, 5, rd, 0x33)); }
    pub fn rem(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x01, rs2, rs1, 6, rd, 0x33)); }
    pub fn remu(&mut self, rd: u8, rs1: u8, rs2: u8) { self.emit(enc_r(0x01, rs2, rs1, 7, rd, 0x33)); }

    // ---- RV64A Atomics ----
    pub fn amoadd_d_aqrl(&mut self, rd: u8, rs2: u8, rs1: u8) {
        self.emit(enc_r(0x03, rs2, rs1, 3, rd, 0x2f));
    }

    // ---- RV64I Load / Store ----
    pub fn lbu(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 4, rd, 0x03)); }
    pub fn lw(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 2, rd, 0x03)); }
    pub fn lwu(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 6, rd, 0x03)); }
    pub fn ld(&mut self, rd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 3, rd, 0x03)); }
    pub fn sb(&mut self, rs2: u8, rs1: u8, imm12: i32) { self.emit(enc_s(imm12, rs2, rs1, 0, 0x23)); }
    pub fn sw(&mut self, rs2: u8, rs1: u8, imm12: i32) { self.emit(enc_s(imm12, rs2, rs1, 2, 0x23)); }
    pub fn sd(&mut self, rs2: u8, rs1: u8, imm12: i32) { self.emit(enc_s(imm12, rs2, rs1, 3, 0x23)); }

    // ---- RV64F / RV64D Scalar Floating-Point ----
    pub fn flw(&mut self, fd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 2, fd, 0x07)); }
    pub fn fsw(&mut self, fs2: u8, rs1: u8, imm12: i32) { self.emit(enc_s(imm12, fs2, rs1, 2, 0x27)); }
    pub fn fld(&mut self, fd: u8, rs1: u8, imm12: i32) { self.emit(enc_i(imm12, rs1, 3, fd, 0x07)); }
    pub fn fsd(&mut self, fs2: u8, rs1: u8, imm12: i32) { self.emit(enc_s(imm12, fs2, rs1, 3, 0x27)); }

    pub fn fadd_fp(&mut self, fd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x01 } else { 0x00 }, fs2, fs1, 7, fd, 0x53));
    }
    pub fn fsub_fp(&mut self, fd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x05 } else { 0x04 }, fs2, fs1, 7, fd, 0x53));
    }
    pub fn fmul_fp(&mut self, fd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x09 } else { 0x08 }, fs2, fs1, 7, fd, 0x53));
    }
    pub fn fdiv_fp(&mut self, fd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x0d } else { 0x0c }, fs2, fs1, 7, fd, 0x53));
    }
    pub fn fsqrt_fp(&mut self, fd: u8, fs1: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x2d } else { 0x2c }, 0, fs1, 7, fd, 0x53));
    }
    pub fn fmv_fp(&mut self, fd: u8, fs1: u8, is_f64: bool) {
        if fd != fs1 {
            self.emit(enc_r(if is_f64 { 0x11 } else { 0x10 }, fs1, fs1, 0, fd, 0x53));
        }
    }
    pub fn fneg_fp(&mut self, fd: u8, fs1: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x11 } else { 0x10 }, fs1, fs1, 1, fd, 0x53));
    }
    pub fn feq_fp(&mut self, rd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x51 } else { 0x50 }, fs2, fs1, 2, rd, 0x53));
    }
    pub fn flt_fp(&mut self, rd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x51 } else { 0x50 }, fs2, fs1, 1, rd, 0x53));
    }
    pub fn fle_fp(&mut self, rd: u8, fs1: u8, fs2: u8, is_f64: bool) {
        self.emit(enc_r(if is_f64 { 0x51 } else { 0x50 }, fs2, fs1, 0, rd, 0x53));
    }
    pub fn fmv_w_x(&mut self, fd: u8, rs1: u8) { self.emit(enc_r(0x78, 0, rs1, 0, fd, 0x53)); }
    pub fn fmv_x_w(&mut self, rd: u8, fs1: u8) { self.emit(enc_r(0x70, 0, fs1, 0, rd, 0x53)); }
    pub fn fmv_d_x(&mut self, fd: u8, rs1: u8) { self.emit(enc_r(0x79, 0, rs1, 0, fd, 0x53)); }
    pub fn fmv_x_d(&mut self, rd: u8, fs1: u8) { self.emit(enc_r(0x71, 0, fs1, 0, rd, 0x53)); }
    pub fn fcvt_fp_from_l(&mut self, fd: u8, rs1: u8, signed: bool, is_f64: bool) {
        let f7 = if is_f64 { 0x69 } else { 0x68 };
        let rs2 = if signed { 2 } else { 3 };
        self.emit(enc_r(f7, rs2, rs1, 7, fd, 0x53));
    }
    pub fn fcvt_l_from_fp(&mut self, rd: u8, fs1: u8, is_f64: bool) {
        let f7 = if is_f64 { 0x61 } else { 0x60 };
        self.emit(enc_r(f7, 2, fs1, 1, rd, 0x53)); // rtz
    }
    pub fn fcvt_d_s(&mut self, fd: u8, fs1: u8) { self.emit(enc_r(0x21, 0, fs1, 0, fd, 0x53)); }
    pub fn fcvt_s_d(&mut self, fd: u8, fs1: u8) { self.emit(enc_r(0x20, 1, fs1, 7, fd, 0x53)); }

    // ---- RVV 1.0 Vector Extension ----
    /// `vsetvli rd, rs1, e32/e64, m1, ta, ma`
    pub fn vsetvli(&mut self, rd: u8, rs1: u8, is_e64: bool) {
        let zimm11: u32 = if is_e64 { 0x0d8 } else { 0x0d0 };
        self.emit((zimm11 << 20) | ((rs1 as u32 & 31) << 15) | (7 << 12) | ((rd as u32 & 31) << 7) | 0x57);
    }
    pub fn vle32_v(&mut self, vd: u8, rs1: u8) {
        self.emit(0x0200_0000 | ((rs1 as u32 & 31) << 15) | (6 << 12) | ((vd as u32 & 31) << 7) | 0x07);
    }
    pub fn vse32_v(&mut self, vs3: u8, rs1: u8) {
        self.emit(0x0200_0000 | ((rs1 as u32 & 31) << 15) | (6 << 12) | ((vs3 as u32 & 31) << 7) | 0x27);
    }
    pub fn vle64_v(&mut self, vd: u8, rs1: u8) {
        self.emit(0x0200_0000 | ((rs1 as u32 & 31) << 15) | (7 << 12) | ((vd as u32 & 31) << 7) | 0x07);
    }
    pub fn vse64_v(&mut self, vs3: u8, rs1: u8) {
        self.emit(0x0200_0000 | ((rs1 as u32 & 31) << 15) | (7 << 12) | ((vs3 as u32 & 31) << 7) | 0x27);
    }
    pub fn vmv_v_v(&mut self, vd: u8, vs1: u8) {
        if vd != vs1 {
            self.emit(enc_v(0x17, 1, 0, vs1, 0, vd));
        }
    }
    pub fn vmv_v_x(&mut self, vd: u8, rs1: u8) { self.emit(enc_v(0x17, 1, 0, rs1, 4, vd)); }
    pub fn vfmv_v_f(&mut self, vd: u8, fs1: u8) { self.emit(enc_v(0x17, 1, 0, fs1, 5, vd)); }
    pub fn vfmv_f_s(&mut self, fd: u8, vs2: u8) { self.emit(enc_v(0x10, 1, vs2, 0, 1, fd)); }
    pub fn vfadd_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x00, 1, vs2, vs1, 1, vd)); }
    pub fn vfsub_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x02, 1, vs2, vs1, 1, vd)); }
    pub fn vfmul_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x24, 1, vs2, vs1, 1, vd)); }
    pub fn vfdiv_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x20, 1, vs2, vs1, 1, vd)); }
    pub fn vfmacc_vv(&mut self, vd: u8, vs1: u8, vs2: u8) { self.emit(enc_v(0x2c, 1, vs2, vs1, 1, vd)); }
    pub fn vfmin_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x04, 1, vs2, vs1, 1, vd)); }
    pub fn vfmax_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x06, 1, vs2, vs1, 1, vd)); }
    pub fn vfsqrt_v(&mut self, vd: u8, vs2: u8) { self.emit(enc_v(0x13, 1, vs2, 0, 1, vd)); }
    pub fn vfredusum_vs(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x01, 1, vs2, vs1, 1, vd)); }
    pub fn vfredmax_vs(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x07, 1, vs2, vs1, 1, vd)); }
    pub fn vadd_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x00, 1, vs2, vs1, 0, vd)); }
    pub fn vsub_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x02, 1, vs2, vs1, 0, vd)); }
    pub fn vmul_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x25, 1, vs2, vs1, 2, vd)); }
    pub fn vand_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x09, 1, vs2, vs1, 0, vd)); }
    pub fn vor_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x0a, 1, vs2, vs1, 0, vd)); }
    pub fn vxor_vv(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x0b, 1, vs2, vs1, 0, vd)); }
    pub fn vredsum_vs(&mut self, vd: u8, vs2: u8, vs1: u8) { self.emit(enc_v(0x00, 1, vs2, vs1, 2, vd)); }
}
