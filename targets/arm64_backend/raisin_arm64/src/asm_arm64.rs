// SPDX-License-Identifier: LicenseRef-MITNC-1.0
#![allow(dead_code)]
//! Direct Ring-0 AArch64 (`ARMv8.0-A` Baseline + Optional NEON / ARMv8 Crypto / LSE) Assembler.
//! Zero external assembler (`as`/`clang`); emits verified 32-bit A64 machine-code words directly.
//! Hard Safety Invariant: platform register `x18` is NEVER emitted (Darwin/Android safe).

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum A64Reg {
    X0 = 0, X1 = 1, X2 = 2, X3 = 3, X4 = 4, X5 = 5, X6 = 6, X7 = 7,
    X8 = 8, X9 = 9, X10 = 10, X11 = 11, X12 = 12, X13 = 13, X14 = 14, X15 = 15,
    X16 = 16, X17 = 17,
    // X18 deliberately omitted from architectural enum — NEVER clobbered!
    X19 = 19, X20 = 20, X21 = 21, X22 = 22, X23 = 23, X24 = 24, X25 = 25, X26 = 26,
    X27 = 27, X28 = 28, X29 = 29, X30 = 30, Sp = 31,
}

impl A64Reg {
    #[inline]
    pub const fn enc(self) -> u32 {
        self as u32
    }
    #[inline]
    pub const fn xzr() -> u32 {
        31
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum A64Cond {
    Eq = 0x0, Ne = 0x1,
    Cs = 0x2, Cc = 0x3,
    Mi = 0x4, Pl = 0x5,
    Vs = 0x6, Vc = 0x7,
    Hi = 0x8, Ls = 0x9,
    Ge = 0xA, Lt = 0xB,
    Gt = 0xC, Le = 0xD,
    Al = 0xE,
}

impl A64Cond {
    #[inline]
    pub const fn invert(self) -> Self {
        match self {
            A64Cond::Eq => A64Cond::Ne, A64Cond::Ne => A64Cond::Eq,
            A64Cond::Cs => A64Cond::Cc, A64Cond::Cc => A64Cond::Cs,
            A64Cond::Mi => A64Cond::Pl, A64Cond::Pl => A64Cond::Mi,
            A64Cond::Vs => A64Cond::Vc, A64Cond::Vc => A64Cond::Vs,
            A64Cond::Hi => A64Cond::Ls, A64Cond::Ls => A64Cond::Hi,
            A64Cond::Ge => A64Cond::Lt, A64Cond::Lt => A64Cond::Ge,
            A64Cond::Gt => A64Cond::Le, A64Cond::Le => A64Cond::Gt,
            A64Cond::Al => A64Cond::Al,
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum FixupKind {
    B26,
    Bl26,
    Cond19,
    Cbz19,
    Tbz14,
}

#[derive(Debug, Clone)]
struct Fixup {
    pos: usize, // byte offset of 4-byte instruction
    label: usize,
    kind: FixupKind,
}

/// Relocation sites for ADRP+ADD pairs targeting `.rodata` or `.bss`, and external `BL` calls.
#[derive(Debug, Clone)]
pub struct Arm64Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
    /// `(byte_off_of_bl, extern_sym_name)`
    pub reloc_calls: Vec<(usize, String)>,
    /// `(byte_off_of_adrp, rodata_id, extra_addend)` — ADRP at `off`, ADD at `off + 4`
    pub reloc_rodata: Vec<(usize, u32, i64)>,
    /// `(byte_off_of_adrp, bss_byte_off)` — ADRP at `off`, ADD at `off + 4`
    pub reloc_bss: Vec<(usize, u32)>,
}

impl Default for Arm64Asm {
    fn default() -> Self {
        Self::new()
    }
}

impl Arm64Asm {
    pub fn new() -> Self {
        Self {
            code: Vec::with_capacity(4096),
            labels: Vec::new(),
            fixups: Vec::new(),
            reloc_calls: Vec::new(),
            reloc_rodata: Vec::new(),
            reloc_bss: Vec::new(),
        }
    }

    #[inline]
    pub fn emit32(&mut self, insn: u32) {
        self.code.extend_from_slice(&insn.to_le_bytes());
    }

    #[inline]
    pub fn pc(&self) -> usize {
        self.code.len()
    }

    pub fn new_label(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, lbl: usize) {
        self.labels[lbl] = Some(self.code.len());
    }

    pub fn label_offset(&self, lbl: usize) -> Option<usize> {
        self.labels.get(lbl).copied().flatten()
    }

    pub fn finalize(&mut self) -> Result<(), String> {
        for fx in &self.fixups {
            let target = self
                .labels
                .get(fx.label)
                .copied()
                .flatten()
                .ok_or_else(|| format!("A64: unbound label {}", fx.label))?;
            let diff_bytes = target as i64 - fx.pos as i64;
            if diff_bytes % 4 != 0 {
                return Err(format!("A64: misaligned branch target {}", target));
            }
            let imm = diff_bytes >> 2;
            let mut w = u32::from_le_bytes(self.code[fx.pos..fx.pos + 4].try_into().unwrap());
            match fx.kind {
                FixupKind::B26 | FixupKind::Bl26 => {
                    if !(-(1i64 << 25)..(1i64 << 25)).contains(&imm) {
                        return Err(format!("A64: B/BL target out of +-128MiB range ({})", imm));
                    }
                    w = (w & !0x03FF_FFFF) | ((imm as u32) & 0x03FF_FFFF);
                }
                FixupKind::Cond19 | FixupKind::Cbz19 => {
                    if !(-(1i64 << 18)..(1i64 << 18)).contains(&imm) {
                        return Err(format!("A64: B.cond/CBZ target out of +-1MiB range ({})", imm));
                    }
                    w = (w & !(0x7_FFFF << 5)) | (((imm as u32) & 0x7_FFFF) << 5);
                }
                FixupKind::Tbz14 => {
                    if !(-(1i64 << 13)..(1i64 << 13)).contains(&imm) {
                        return Err(format!("A64: TBZ/TBNZ target out of +-32KiB range ({})", imm));
                    }
                    w = (w & !(0x3FFF << 5)) | (((imm as u32) & 0x3FFF) << 5);
                }
            }
            self.code[fx.pos..fx.pos + 4].copy_from_slice(&w.to_le_bytes());
        }
        Ok(())
    }

    // ---- Constants & Moves ----

    pub fn nop(&mut self) {
        self.emit32(0xD503_201F);
    }

    pub fn movz(&mut self, rd: A64Reg, imm16: u16, hw: u32, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x5280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | rd.enc());
    }

    pub fn movk(&mut self, rd: A64Reg, imm16: u16, hw: u32, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x7280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | rd.enc());
    }

    pub fn movn(&mut self, rd: A64Reg, imm16: u16, hw: u32, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | rd.enc());
    }

    /// Materialize any 64-bit immediate into `rd` (`1..=4` instructions, zero literal-pool loads).
    pub fn mov_imm64(&mut self, rd: A64Reg, val: u64) {
        let inv = !val;
        if inv <= 0xFFFF {
            self.movn(rd, inv as u16, 0, true);
            return;
        }
        let h0 = (val & 0xFFFF) as u16;
        let h1 = ((val >> 16) & 0xFFFF) as u16;
        let h2 = ((val >> 32) & 0xFFFF) as u16;
        let h3 = ((val >> 48) & 0xFFFF) as u16;
        if val == 0 {
            self.movz(rd, 0, 0, true);
            return;
        }
        let mut started = false;
        for (hw, h) in [(0u32, h0), (1, h1), (2, h2), (3, h3)] {
            if h != 0 || (hw == 3 && !started) {
                if !started {
                    self.movz(rd, h, hw, true);
                    started = true;
                } else {
                    self.movk(rd, h, hw, true);
                }
            }
        }
    }

    pub fn mov_rr(&mut self, rd: A64Reg, rm: A64Reg) {
        if rd == rm {
            return;
        }
        if rd == A64Reg::Sp || rm == A64Reg::Sp {
            self.add_imm12(rd, rm, 0, false, true);
        } else {
            self.orr_rr(rd, A64Reg::Sp /* XZR in logical */, rm, true);
        }
    }

    pub fn mov_rr32(&mut self, rd: A64Reg, rm: A64Reg) {
        // Zero-extends 32-bit `rm` into 64-bit `rd` (`orr wd, wzr, wm`)
        self.emit32(0x2A00_03E0 | (rm.enc() << 16) | rd.enc());
    }

    // ---- Integer ALU ----

    pub fn add_imm12(&mut self, rd: A64Reg, rn: A64Reg, imm12: u16, shift12: bool, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        let sh = if shift12 { 1u32 } else { 0u32 };
        self.emit32(
            (sf << 31) | 0x1100_0000 | (sh << 22) | (((imm12 as u32) & 0xFFF) << 10) | (rn.enc() << 5) | rd.enc(),
        );
    }

    pub fn sub_imm12(&mut self, rd: A64Reg, rn: A64Reg, imm12: u16, shift12: bool, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        let sh = if shift12 { 1u32 } else { 0u32 };
        self.emit32(
            (sf << 31) | 0x5100_0000 | (sh << 22) | (((imm12 as u32) & 0xFFF) << 10) | (rn.enc() << 5) | rd.enc(),
        );
    }

    pub fn subs_imm12(&mut self, rd_enc: u32, rn: A64Reg, imm12: u16, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x7100_0000 | (((imm12 as u32) & 0xFFF) << 10) | (rn.enc() << 5) | (rd_enc & 31));
    }

    pub fn cmp_imm12(&mut self, rn: A64Reg, imm12: u16, is64: bool) {
        self.subs_imm12(A64Reg::xzr(), rn, imm12, is64);
    }

    /// Add arbitrary unsigned delta to `rd = rn + delta` using `tmp` when `delta >= 4096`.
    pub fn add_u64_const(&mut self, rd: A64Reg, rn: A64Reg, delta: u64, tmp: A64Reg) {
        if delta == 0 {
            self.mov_rr(rd, rn);
        } else if delta < 4096 {
            self.add_imm12(rd, rn, delta as u16, false, true);
        } else if (delta & 0xFFF) == 0 && (delta >> 12) < 4096 {
            self.add_imm12(rd, rn, (delta >> 12) as u16, true, true);
        } else {
            self.mov_imm64(tmp, delta);
            if rd == A64Reg::Sp || rn == A64Reg::Sp {
                self.add_ext_uxtx(rd, rn, tmp);
            } else {
                self.add_rr(rd, rn, tmp, true);
            }
        }
    }

    /// Subtract arbitrary unsigned delta: `rd = rn - delta`.
    pub fn sub_u64_const(&mut self, rd: A64Reg, rn: A64Reg, delta: u64, tmp: A64Reg) {
        if delta == 0 {
            self.mov_rr(rd, rn);
        } else if delta < 4096 {
            self.sub_imm12(rd, rn, delta as u16, false, true);
        } else if (delta & 0xFFF) == 0 && (delta >> 12) < 4096 {
            self.sub_imm12(rd, rn, (delta >> 12) as u16, true, true);
        } else {
            self.mov_imm64(tmp, delta);
            if rd == A64Reg::Sp || rn == A64Reg::Sp {
                self.sub_ext_uxtx(rd, rn, tmp);
            } else {
                self.sub_rr(rd, rn, tmp, true);
            }
        }
    }

    /// Extended-register ADD/SUB supporting `SP` as `Rd`/`Rn` (`add xd|sp, xn|sp, xm, uxtx`).
    pub fn add_ext_uxtx(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x8B20_6000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn sub_ext_uxtx(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0xCB20_6000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn add_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        if is64 && (rd == A64Reg::Sp || rn == A64Reg::Sp) {
            self.add_ext_uxtx(rd, rn, rm);
            return;
        }
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x0B00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn adds_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x2B00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn sub_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        if is64 && (rd == A64Reg::Sp || rn == A64Reg::Sp) {
            self.sub_ext_uxtx(rd, rn, rm);
            return;
        }
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x4B00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn subs_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x6B00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn adc_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1A00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn adcs_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x3A00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn cmp_rr(&mut self, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x6B00_001F | (rm.enc() << 16) | (rn.enc() << 5));
    }

    pub fn neg_rr(&mut self, rd: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x4B00_03E0 | (rm.enc() << 16) | rd.enc());
    }

    pub fn and_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x0A00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn bic_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x0A20_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn orr_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x2A00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn eor_rr(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x4A00_0000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn mvn_rr(&mut self, rd: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x2A20_03E0 | (rm.enc() << 16) | rd.enc());
    }

    pub fn tst_rr(&mut self, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x6A00_001F | (rm.enc() << 16) | (rn.enc() << 5));
    }

    // ---- Shifts, Bitfields, Multiply & Divide ----

    pub fn lslv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_2000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn lsrv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_2400 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn asrv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_2800 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn rorv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_2C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn lsl_imm(&mut self, rd: A64Reg, rn: A64Reg, shift: u32, is64: bool) {
        let w = if is64 { 64 } else { 32 };
        let sh = shift % w;
        if sh == 0 {
            if is64 { self.mov_rr(rd, rn); } else { self.mov_rr32(rd, rn); }
            return;
        }
        let sf = if is64 { 1u32 } else { 0u32 };
        let immr = (w - sh) & (w - 1);
        let imms = w - 1 - sh;
        self.emit32((sf << 31) | 0x5300_0000 | (sf << 22) | (immr << 16) | (imms << 10) | (rn.enc() << 5) | rd.enc());
    }

    pub fn lsr_imm(&mut self, rd: A64Reg, rn: A64Reg, shift: u32, is64: bool) {
        let w = if is64 { 64 } else { 32 };
        let sh = shift % w;
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x5300_0000 | (sf << 22) | (sh << 16) | ((w - 1) << 10) | (rn.enc() << 5) | rd.enc());
    }

    pub fn asr_imm(&mut self, rd: A64Reg, rn: A64Reg, shift: u32, is64: bool) {
        let w = if is64 { 64 } else { 32 };
        let sh = shift % w;
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1300_0000 | (sf << 22) | (sh << 16) | ((w - 1) << 10) | (rn.enc() << 5) | rd.enc());
    }

    pub fn extr_ror_imm(&mut self, rd: A64Reg, rn: A64Reg, shift: u32, is64: bool) {
        let w = if is64 { 64 } else { 32 };
        let sh = shift % w;
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1380_0000 | (sf << 22) | (rn.enc() << 16) | (sh << 10) | (rn.enc() << 5) | rd.enc());
    }

    pub fn uxtb(&mut self, rd: A64Reg, rn: A64Reg) {
        self.emit32(0x5300_1C00 | (rn.enc() << 5) | rd.enc());
    }

    pub fn uxth(&mut self, rd: A64Reg, rn: A64Reg) {
        self.emit32(0x5300_3C00 | (rn.enc() << 5) | rd.enc());
    }

    pub fn sxtw(&mut self, rd: A64Reg, rn: A64Reg) {
        self.emit32(0x9340_7C00 | (rn.enc() << 5) | rd.enc());
    }

    pub fn mul(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1B00_7C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn msub(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, ra: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1B00_8000 | (rm.enc() << 16) | (ra.enc() << 10) | (rn.enc() << 5) | rd.enc());
    }

    pub fn umulh(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x9BC0_7C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn udiv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_0800 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn sdiv(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1AC0_0C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn csel(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg, cond: A64Cond, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x1A80_0000 | (rm.enc() << 16) | ((cond as u32) << 12) | (rn.enc() << 5) | rd.enc());
    }

    pub fn cset(&mut self, rd: A64Reg, cond: A64Cond, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        let inv = cond.invert() as u32;
        self.emit32((sf << 31) | 0x1A9F_07E0 | (inv << 12) | rd.enc());
    }

    pub fn rbit(&mut self, rd: A64Reg, rn: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x5AC0_0000 | (rn.enc() << 5) | rd.enc());
    }

    pub fn clz(&mut self, rd: A64Reg, rn: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x5AC0_1000 | (rn.enc() << 5) | rd.enc());
    }

    pub fn rev16(&mut self, rd: A64Reg, rn: A64Reg, is64: bool) {
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x5AC0_0400 | (rn.enc() << 5) | rd.enc());
    }

    pub fn rev32(&mut self, rd: A64Reg, rn: A64Reg) {
        self.emit32(0x5AC0_0800 | (rn.enc() << 5) | rd.enc());
    }

    pub fn rev64(&mut self, rd: A64Reg, rn: A64Reg) {
        self.emit32(0xDAC0_0C00 | (rn.enc() << 5) | rd.enc());
    }

    // ---- Loads & Stores ----

    pub fn ldr_uoff(&mut self, rt: A64Reg, rn: A64Reg, byte_off: u32, size_log2: u32) {
        let imm12 = (byte_off >> size_log2) & 0xFFF;
        self.emit32((size_log2 << 30) | 0x3940_0000 | (imm12 << 10) | (rn.enc() << 5) | rt.enc());
    }

    pub fn str_uoff(&mut self, rt: A64Reg, rn: A64Reg, byte_off: u32, size_log2: u32) {
        let imm12 = (byte_off >> size_log2) & 0xFFF;
        self.emit32((size_log2 << 30) | 0x3900_0000 | (imm12 << 10) | (rn.enc() << 5) | rt.enc());
    }

    pub fn ldur(&mut self, rt: A64Reg, rn: A64Reg, simm9: i32, size_log2: u32) {
        let u9 = (simm9 as u32) & 0x1FF;
        self.emit32((size_log2 << 30) | 0x3840_0000 | (u9 << 12) | (rn.enc() << 5) | rt.enc());
    }

    pub fn stur(&mut self, rt: A64Reg, rn: A64Reg, simm9: i32, size_log2: u32) {
        let u9 = (simm9 as u32) & 0x1FF;
        self.emit32((size_log2 << 30) | 0x3800_0000 | (u9 << 12) | (rn.enc() << 5) | rt.enc());
    }

    /// Arbitrary signed frame/base offset load (`size_log2 ∈ {0, 1, 2, 3}`), using `tmp` if out of direct range.
    pub fn ldr_off(&mut self, rt: A64Reg, rn: A64Reg, off: i32, size_log2: u32, tmp: A64Reg) {
        let step = 1i32 << size_log2;
        if off >= 0 && off % step == 0 && (off >> size_log2) < 4096 {
            self.ldr_uoff(rt, rn, off as u32, size_log2);
        } else if (-256..=255).contains(&off) {
            self.ldur(rt, rn, off, size_log2);
        } else {
            if off >= 0 {
                self.add_u64_const(tmp, rn, off as u64, tmp);
            } else {
                self.sub_u64_const(tmp, rn, (-off) as u64, tmp);
            }
            self.ldr_uoff(rt, tmp, 0, size_log2);
        }
    }

    /// Arbitrary signed frame/base offset store (`size_log2 ∈ {0, 1, 2, 3}`).
    pub fn str_off(&mut self, rt: A64Reg, rn: A64Reg, off: i32, size_log2: u32, tmp: A64Reg) {
        let step = 1i32 << size_log2;
        if off >= 0 && off % step == 0 && (off >> size_log2) < 4096 {
            self.str_uoff(rt, rn, off as u32, size_log2);
        } else if (-256..=255).contains(&off) {
            self.stur(rt, rn, off, size_log2);
        } else {
            if off >= 0 {
                self.add_u64_const(tmp, rn, off as u64, tmp);
            } else {
                self.sub_u64_const(tmp, rn, (-off) as u64, tmp);
            }
            self.str_uoff(rt, tmp, 0, size_log2);
        }
    }

    pub fn ldr_reg(&mut self, rt: A64Reg, rn: A64Reg, rm: A64Reg, size_log2: u32, scaled: bool) {
        let s = if scaled && size_log2 > 0 { 1u32 } else { 0u32 };
        self.emit32((size_log2 << 30) | 0x3860_6800 | (rm.enc() << 16) | (s << 12) | (rn.enc() << 5) | rt.enc());
    }

    pub fn str_reg(&mut self, rt: A64Reg, rn: A64Reg, rm: A64Reg, size_log2: u32, scaled: bool) {
        let s = if scaled && size_log2 > 0 { 1u32 } else { 0u32 };
        self.emit32((size_log2 << 30) | 0x3820_6800 | (rm.enc() << 16) | (s << 12) | (rn.enc() << 5) | rt.enc());
    }

    pub fn stp_signed(&mut self, rt1: A64Reg, rt2: A64Reg, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0xA900_0000 | (imm7 << 15) | (rt2.enc() << 10) | (rn.enc() << 5) | rt1.enc());
    }

    pub fn ldp_signed(&mut self, rt1: A64Reg, rt2: A64Reg, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0xA940_0000 | (imm7 << 15) | (rt2.enc() << 10) | (rn.enc() << 5) | rt1.enc());
    }

    pub fn stp_pre(&mut self, rt1: A64Reg, rt2: A64Reg, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0xA980_0000 | (imm7 << 15) | (rt2.enc() << 10) | (rn.enc() << 5) | rt1.enc());
    }

    pub fn ldp_post(&mut self, rt1: A64Reg, rt2: A64Reg, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0xA8C0_0000 | (imm7 << 15) | (rt2.enc() << 10) | (rn.enc() << 5) | rt1.enc());
    }

    pub fn prfm_pldl1keep_reg(&mut self, rn: A64Reg, rm: A64Reg) {
        self.emit32(0xF8A0_6800 | (rm.enc() << 16) | (rn.enc() << 5));
    }

    // ---- Branches, PC-Rel Addressing & System ----

    pub fn b(&mut self, lbl: usize) {
        let pos = self.pc();
        self.emit32(0x1400_0000);
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::B26 });
    }

    pub fn bl(&mut self, lbl: usize) {
        let pos = self.pc();
        self.emit32(0x9400_0000);
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Bl26 });
    }

    pub fn bl_extern(&mut self, sym: &str) {
        let pos = self.pc();
        self.emit32(0x9400_0000);
        self.reloc_calls.push((pos, sym.to_string()));
    }

    pub fn b_cond(&mut self, cond: A64Cond, lbl: usize) {
        let pos = self.pc();
        self.emit32(0x5400_0000 | (cond as u32));
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Cond19 });
    }

    pub fn cbz(&mut self, rt: A64Reg, lbl: usize, is64: bool) {
        let pos = self.pc();
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x3400_0000 | rt.enc());
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Cbz19 });
    }

    pub fn cbnz(&mut self, rt: A64Reg, lbl: usize, is64: bool) {
        let pos = self.pc();
        let sf = if is64 { 1u32 } else { 0u32 };
        self.emit32((sf << 31) | 0x3500_0000 | rt.enc());
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Cbz19 });
    }

    pub fn tbz(&mut self, rt: A64Reg, bit: u32, lbl: usize) {
        let pos = self.pc();
        let b5 = (bit >> 5) & 1;
        let b40 = bit & 31;
        self.emit32((b5 << 31) | 0x3600_0000 | (b40 << 19) | rt.enc());
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Tbz14 });
    }

    pub fn tbnz(&mut self, rt: A64Reg, bit: u32, lbl: usize) {
        let pos = self.pc();
        let b5 = (bit >> 5) & 1;
        let b40 = bit & 31;
        self.emit32((b5 << 31) | 0x3700_0000 | (b40 << 19) | rt.enc());
        self.fixups.push(Fixup { pos, label: lbl, kind: FixupKind::Tbz14 });
    }

    pub fn ret(&mut self) {
        self.emit32(0xD65F_03C0);
    }

    pub fn svc0(&mut self) {
        self.emit32(0xD400_0001);
    }

    pub fn brk0(&mut self) {
        self.emit32(0xD420_0000);
    }

    pub fn dmb_ish(&mut self) {
        self.emit32(0xD503_3BBF);
    }

    pub fn yield_hint(&mut self) {
        self.emit32(0xD503_203F);
    }

    /// Emit `ADRP rd, rodata[ro_id]+addend` + `ADD rd, rd, #:lo12:...`
    pub fn adrp_add_rodata(&mut self, rd: A64Reg, ro_id: u32, extra_addend: i64) {
        let pos = self.pc();
        self.emit32(0x9000_0000 | rd.enc()); // ADRP placeholder
        self.add_imm12(rd, rd, 0, false, true); // ADD lo12 placeholder
        self.reloc_rodata.push((pos, ro_id, extra_addend));
    }

    /// Emit `ADRP rd, bss+bss_off` + `ADD rd, rd, #:lo12:...`
    pub fn adrp_add_bss(&mut self, rd: A64Reg, bss_off: u32) {
        let pos = self.pc();
        self.emit32(0x9000_0000 | rd.enc());
        self.add_imm12(rd, rd, 0, false, true);
        self.reloc_bss.push((pos, bss_off));
    }

    /// Patch an `ADRP`+`ADD` pair at `code[pos..pos+8]` for static ELF64 linking.
    pub fn patch_adrp_add(code: &mut [u8], pos: usize, pc_va: u64, target_va: u64) -> Result<(), String> {
        let pc_page = pc_va & !0xFFF;
        let tgt_page = target_va & !0xFFF;
        let page_diff = ((tgt_page as i64) - (pc_page as i64)) >> 12;
        if !(-(1i64 << 20)..(1i64 << 20)).contains(&page_diff) {
            return Err(format!("A64: ADRP page delta out of +-4GiB ({})", page_diff));
        }
        let imm21 = (page_diff as u32) & 0x1F_FFFF;
        let immlo = imm21 & 3;
        let immhi = (imm21 >> 2) & 0x7_FFFF;
        let mut adrp = u32::from_le_bytes(code[pos..pos + 4].try_into().unwrap());
        adrp = (adrp & 0x9F00_001F) | (immlo << 29) | (immhi << 5);
        code[pos..pos + 4].copy_from_slice(&adrp.to_le_bytes());

        let lo12 = (target_va & 0xFFF) as u32;
        let mut add = u32::from_le_bytes(code[pos + 4..pos + 8].try_into().unwrap());
        add = (add & !(0xFFF << 10)) | (lo12 << 10);
        code[pos + 4..pos + 8].copy_from_slice(&add.to_le_bytes());
        Ok(())
    }

    // ---- ARMv8.0-A LL/SC Atomics (Universal 0-SIGILL) & ARMv8.1-A LSE (HWCAP-gated ONLY!) ----

    pub fn ldaxr(&mut self, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x085F_FC00 | (rn.enc() << 5) | rt.enc());
    }

    pub fn stlxr(&mut self, rs: A64Reg, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x0800_FC00 | (rs.enc() << 16) | (rn.enc() << 5) | rt.enc());
    }

    pub fn ldar(&mut self, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x08DF_FC00 | (rn.enc() << 5) | rt.enc());
    }

    pub fn stlr(&mut self, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x089F_FC00 | (rn.enc() << 5) | rt.enc());
    }

    /// ARMv8.1-A LSE `ldaddal` — MUST ONLY be emitted when `AT_HWCAP` `HWCAP_ATOMICS` (1<<8) is verified!
    pub fn lse_ldaddal(&mut self, rs: A64Reg, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x38E0_0000 | (rs.enc() << 16) | (rn.enc() << 5) | rt.enc());
    }

    /// ARMv8.1-A LSE `casal` — MUST ONLY be emitted when `AT_HWCAP` `HWCAP_ATOMICS` (1<<8) is verified!
    pub fn lse_casal(&mut self, rs: A64Reg, rt: A64Reg, rn: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x08E0_FC00 | (rs.enc() << 16) | (rn.enc() << 5) | rt.enc());
    }

    // ---- Scalar Floating-Point (`f32` / `f64`) ----

    pub fn fmov_gpr_to_fp(&mut self, vd: u8, rn: A64Reg, is64: bool) {
        let base = if is64 { 0x9E67_0000u32 } else { 0x1E27_0000u32 };
        self.emit32(base | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn fmov_fp_to_gpr(&mut self, rd: A64Reg, vn: u8, is64: bool) {
        let base = if is64 { 0x9E66_0000u32 } else { 0x1E26_0000u32 };
        self.emit32(base | (((vn as u32) & 31) << 5) | rd.enc());
    }

    pub fn fmov_fp(&mut self, vd: u8, vn: u8, is64: bool) {
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x1E20_4000 | (ftype << 22) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fp_bin(&mut self, opc: u32, vd: u8, vn: u8, vm: u8, is64: bool) {
        // opc: 0=FMUL, 1=FDIV, 2=FADD, 3=FSUB, 4=FMAX, 5=FMIN, 6=FMAXNM, 7=FMINNM
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(
            0x1E20_0800 | (ftype << 22) | (((vm as u32) & 31) << 16) | ((opc & 7) << 12)
                | (((vn as u32) & 31) << 5) | ((vd as u32) & 31),
        );
    }

    pub fn fmadd(&mut self, vd: u8, vn: u8, vm: u8, va: u8, is64: bool) {
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(
            0x1F00_0000 | (ftype << 22) | (((vm as u32) & 31) << 16) | (((va as u32) & 31) << 10)
                | (((vn as u32) & 31) << 5) | ((vd as u32) & 31),
        );
    }

    pub fn fsqrt(&mut self, vd: u8, vn: u8, is64: bool) {
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x1E21_C000 | (ftype << 22) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fneg(&mut self, vd: u8, vn: u8, is64: bool) {
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x1E21_4000 | (ftype << 22) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fcmp(&mut self, vn: u8, vm: u8, is64: bool) {
        let ftype = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x1E20_2000 | (ftype << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5));
    }

    pub fn fcvt_s_to_d(&mut self, vd: u8, vn: u8) {
        self.emit32(0x1E22_C000 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fcvt_d_to_s(&mut self, vd: u8, vn: u8) {
        self.emit32(0x1E62_4000 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn int_to_fp(&mut self, vd: u8, rn: A64Reg, src_signed: bool, dst_f64: bool) {
        let ftype = if dst_f64 { 1u32 } else { 0u32 };
        let u = if src_signed { 0u32 } else { 1u32 };
        self.emit32(0x9E22_0000 | (ftype << 22) | (u << 16) | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn fp_to_int(&mut self, rd: A64Reg, vn: u8, dst_signed: bool, src_f64: bool) {
        let ftype = if src_f64 { 1u32 } else { 0u32 };
        let u = if dst_signed { 0u32 } else { 1u32 };
        self.emit32(0x9E38_0000 | (ftype << 22) | (u << 16) | (((vn as u32) & 31) << 5) | rd.enc());
    }

    // ---- Scalar FP Load/Store (`S`/`D`) & Pair Save/Restore (`d8..d15`, Wave-26 `ARM-005`) ----

    pub fn stp_d_signed(&mut self, vt1: u8, vt2: u8, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0x6D00_0000 | (imm7 << 15) | (((vt2 as u32) & 31) << 10) | (rn.enc() << 5) | ((vt1 as u32) & 31));
    }

    pub fn ldp_d_signed(&mut self, vt1: u8, vt2: u8, rn: A64Reg, off_bytes: i32) {
        let imm7 = ((off_bytes >> 3) as u32) & 0x7F;
        self.emit32(0x6D40_0000 | (imm7 << 15) | (((vt2 as u32) & 31) << 10) | (rn.enc() << 5) | ((vt1 as u32) & 31));
    }

    pub fn ldr_fp_uoff(&mut self, vt: u8, rn: A64Reg, byte_off: u32, is64: bool) {
        let (size, shift) = if is64 { (3u32, 3u32) } else { (2u32, 2u32) };
        let imm12 = (byte_off >> shift) & 0xFFF;
        self.emit32((size << 30) | 0x3D40_0000 | (imm12 << 10) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    pub fn str_fp_uoff(&mut self, vt: u8, rn: A64Reg, byte_off: u32, is64: bool) {
        let (size, shift) = if is64 { (3u32, 3u32) } else { (2u32, 2u32) };
        let imm12 = (byte_off >> shift) & 0xFFF;
        self.emit32((size << 30) | 0x3D00_0000 | (imm12 << 10) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    pub fn ldr_fp_off(&mut self, vt: u8, rn: A64Reg, off: i32, is64: bool, tmp: A64Reg) {
        let step = if is64 { 8i32 } else { 4i32 };
        let shift = if is64 { 3 } else { 2 };
        if off >= 0 && off % step == 0 && (off >> shift) < 4096 {
            self.ldr_fp_uoff(vt, rn, off as u32, is64);
        } else {
            if off >= 0 {
                self.add_u64_const(tmp, rn, off as u64, tmp);
            } else {
                self.sub_u64_const(tmp, rn, (-off) as u64, tmp);
            }
            self.ldr_fp_uoff(vt, tmp, 0, is64);
        }
    }

    pub fn str_fp_off(&mut self, vt: u8, rn: A64Reg, off: i32, is64: bool, tmp: A64Reg) {
        let step = if is64 { 8i32 } else { 4i32 };
        let shift = if is64 { 3 } else { 2 };
        if off >= 0 && off % step == 0 && (off >> shift) < 4096 {
            self.str_fp_uoff(vt, rn, off as u32, is64);
        } else {
            if off >= 0 {
                self.add_u64_const(tmp, rn, off as u64, tmp);
            } else {
                self.sub_u64_const(tmp, rn, (-off) as u64, tmp);
            }
            self.str_fp_uoff(vt, tmp, 0, is64);
        }
    }

    pub fn ldr_fp_reg(&mut self, vt: u8, rn: A64Reg, rm: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x3C60_7800 | (rm.enc() << 16) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    pub fn str_fp_reg(&mut self, vt: u8, rn: A64Reg, rm: A64Reg, is64: bool) {
        let size = if is64 { 3u32 } else { 2u32 };
        self.emit32((size << 30) | 0x3C20_7800 | (rm.enc() << 16) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    // ---- 128-Bit NEON (`Q`/`V`) Vector Arithmetic (`4s`/`2d`, Wave-26 `ARM-005`) ----

    pub fn fadd_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4E20_D400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fsub_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4EA0_D400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fmul_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x6E20_DC00 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fdiv_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x6E20_FC00 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    /// NEON `FMLA Vd.<4s|2d>, Vn, Vm`: `Vd = Vd + Vn * Vm` (preload `c -> Vd`, `a -> Vn`, `b -> Vm`!).
    pub fn fmla_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4E20_CC00 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fsqrt_vec(&mut self, vd: u8, vn: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x6EA1_F800 | (sz << 22) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fmin_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4EA0_F400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fmax_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4E20_F400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fcmgt_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x6EA0_E400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fcmge_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x6E20_E400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn fcmeq_vec(&mut self, vd: u8, vn: u8, vm: u8, is64: bool) {
        let sz = if is64 { 1u32 } else { 0u32 };
        self.emit32(0x4E20_E400 | (sz << 22) | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn bsl_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x6E60_1C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn orr_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4EA0_1C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sub_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x6EA0_8400 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn mul_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4EA0_9C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn add_2d(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4EE0_8400 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sub_2d(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x6EE0_8400 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn dup_4s_gpr(&mut self, vd: u8, rn: A64Reg) {
        self.emit32(0x4E04_0C00 | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn dup_2d_gpr(&mut self, vd: u8, rn: A64Reg) {
        self.emit32(0x4E08_0C00 | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn dup_4s_elem0(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E04_0400 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn dup_2d_elem0(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E08_0400 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    // ---- 128-Bit NEON (`Q`/`V`) & ARMv8 Crypto / CRC32 (`ARM-002`) ----

    pub fn ldr_q(&mut self, vt: u8, rn: A64Reg, byte_off: u32) {
        let imm12 = (byte_off >> 4) & 0xFFF;
        self.emit32(0x3DC0_0000 | (imm12 << 10) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    pub fn str_q(&mut self, vt: u8, rn: A64Reg, byte_off: u32) {
        let imm12 = (byte_off >> 4) & 0xFFF;
        self.emit32(0x3D80_0000 | (imm12 << 10) | (rn.enc() << 5) | ((vt as u32) & 31));
    }

    pub fn dup_16b_gpr(&mut self, vd: u8, rn: A64Reg) {
        self.emit32(0x4E01_0C00 | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn cmeq_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x6E20_8C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn and_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4E20_1C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn eor_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x6E20_1C00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn addv_16b(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E31_B800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn addp_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4E20_BC00 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn add_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4EA0_8400 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn rev64_16b(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E20_0800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn rev32_16b(&mut self, vd: u8, vn: u8) {
        self.emit32(0x6E20_0800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn ext_16b(&mut self, vd: u8, vn: u8, vm: u8, index: u32) {
        self.emit32(
            0x6E00_0000 | (((vm as u32) & 31) << 16) | ((index & 15) << 11)
                | (((vn as u32) & 31) << 5) | ((vd as u32) & 31),
        );
    }

    pub fn umov_x_d(&mut self, rd: A64Reg, vn: u8, lane: u32) {
        let imm5 = 0b01000u32 | ((lane & 1) << 4);
        self.emit32(0x4E00_3C00 | (imm5 << 16) | (((vn as u32) & 31) << 5) | rd.enc());
    }

    pub fn ins_d_x(&mut self, vd: u8, lane: u32, rn: A64Reg) {
        let imm5 = 0b01000u32 | ((lane & 1) << 4);
        self.emit32(0x4E00_1C00 | (imm5 << 16) | (rn.enc() << 5) | ((vd as u32) & 31));
    }

    pub fn umov_w_b(&mut self, rd: A64Reg, vn: u8, lane: u32) {
        let imm5 = 0b00001u32 | ((lane & 15) << 1);
        self.emit32(0x0E00_3C00 | (imm5 << 16) | (((vn as u32) & 31) << 5) | rd.enc());
    }

    // ARMv8 Crypto & CRC32 (STRICTLY HWCAP-gated under `--cpu dispatch`!)

    pub fn crc32cb(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x1AC0_5000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn crc32cw(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x1AC0_5800 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn crc32cx(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x9AC0_5C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn crc32b(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x1AC0_4000 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn crc32x(&mut self, rd: A64Reg, rn: A64Reg, rm: A64Reg) {
        self.emit32(0x9AC0_4C00 | (rm.enc() << 16) | (rn.enc() << 5) | rd.enc());
    }

    pub fn aese(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E28_4800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn aesmc(&mut self, vd: u8, vn: u8) {
        self.emit32(0x4E28_6800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn pmull(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x0EE0_E000 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn pmull2(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x4EE0_E000 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sha256h(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x5E00_4000 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sha256h2(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x5E00_5000 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sha256su0(&mut self, vd: u8, vn: u8) {
        self.emit32(0x5E28_2800 | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }

    pub fn sha256su1(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit32(0x5E00_6000 | (((vm as u32) & 31) << 16) | (((vn as u32) & 31) << 5) | ((vd as u32) & 31));
    }
}
