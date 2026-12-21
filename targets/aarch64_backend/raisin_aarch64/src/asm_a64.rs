// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct ARMv8.5-A / ARMv9-A AArch64 machine-code assembler (`EM_AARCH64 = 183`).
//! Zero external assembler or LLVM dependencies: encodes ALU, load/store, branches,
//! `SVC #0`, `PACIASP`/`AUTIASP`, `BTI c/j/jc`, `MRS TPIDR_EL0`, CRC32C, scalar FP,
//! and 128-bit NEON Advanced SIMD instructions directly into little-endian 32-bit words.

pub const X0: u8 = 0;
pub const X1: u8 = 1;
pub const X2: u8 = 2;
pub const X3: u8 = 3;
pub const X4: u8 = 4;
pub const X5: u8 = 5;
pub const X6: u8 = 6;
pub const X7: u8 = 7;
pub const X8: u8 = 8;
pub const X16: u8 = 16; // IP0 scratch
pub const X17: u8 = 17; // IP1 scratch
pub const X27: u8 = 27; // spill temp 0
pub const X28: u8 = 28; // spill temp 1
pub const FP: u8 = 29;
pub const LR: u8 = 30;
pub const SP: u8 = 31;
pub const XZR: u8 = 31;

/// AArch64 condition codes (`B.cond`, `CSET`, `CSEL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Cond {
    Eq = 0x0,
    Ne = 0x1,
    Cs = 0x2, // >= unsigned
    Cc = 0x3, // < unsigned
    Mi = 0x4,
    Pl = 0x5,
    Vs = 0x6,
    Vc = 0x7,
    Hi = 0x8, // > unsigned
    Ls = 0x9, // <= unsigned
    Ge = 0xA, // >= signed
    Lt = 0xB, // < signed
    Gt = 0xC, // > signed
    Le = 0xD, // <= signed
    Al = 0xE,
}

#[derive(Debug, Clone, Copy)]
enum FixupKind {
    Branch26, // B / BL
    Branch19, // B.cond / CBZ / CBNZ
}

#[derive(Debug, Clone, Copy)]
struct BranchFixup {
    offset: usize,
    label: usize,
    kind: FixupKind,
}

#[derive(Debug, Default)]
pub struct A64Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<BranchFixup>,
}

impl A64Asm {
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
                .ok_or_else(|| format!("A64Asm: unbound label {}", f.label))?;
            let delta = (target as isize) - (f.offset as isize);
            if delta % 4 != 0 {
                return Err("A64Asm: unaligned branch target".to_string());
            }
            let imm = (delta >> 2) as i64;
            let mut word = u32::from_le_bytes([
                self.code[f.offset],
                self.code[f.offset + 1],
                self.code[f.offset + 2],
                self.code[f.offset + 3],
            ]);
            match f.kind {
                FixupKind::Branch26 => {
                    if !(-(1 << 25)..(1 << 25)).contains(&imm) {
                        return Err(format!("A64Asm: B/BL target out of range ({})", delta));
                    }
                    word = (word & 0xfc00_0000) | ((imm as u32) & 0x03ff_ffff);
                }
                FixupKind::Branch19 => {
                    if !(-(1 << 18)..(1 << 18)).contains(&imm) {
                        return Err(format!("A64Asm: B.cond/CBZ target out of range ({})", delta));
                    }
                    word = (word & 0xff00_001f) | (((imm as u32) & 0x7ffff) << 5);
                }
            }
            self.code[f.offset..f.offset + 4].copy_from_slice(&word.to_le_bytes());
        }
        Ok(())
    }

    // ---- ARMv8.5-A Security, System & Control ----
    pub fn nop(&mut self) { self.emit(0xD503_201F); }
    pub fn bti_c(&mut self) { self.emit(0xD503_245F); }
    pub fn bti_j(&mut self) { self.emit(0xD503_249F); }
    pub fn bti_jc(&mut self) { self.emit(0xD503_24DF); }
    pub fn paciasp(&mut self) { self.emit(0xD503_233F); }
    pub fn autiasp(&mut self) { self.emit(0xD503_23BF); }
    pub fn dmb_ish(&mut self) { self.emit(0xD503_3BBF); }
    pub fn svc(&mut self, imm16: u16) { self.emit(0xD400_0001 | ((imm16 as u32) << 5)); }
    pub fn brk(&mut self, imm16: u16) { self.emit(0xD420_0000 | ((imm16 as u32) << 5)); }
    pub fn mrs_tpidr_el0(&mut self, rt: u8) { self.emit(0xD53B_D040 | (rt as u32 & 31)); }
    pub fn ret(&mut self) { self.emit(0xD65F_03C0); }
    pub fn blr(&mut self, rn: u8) { self.emit(0xD63F_0000 | ((rn as u32 & 31) << 5)); }
    pub fn br(&mut self, rn: u8) { self.emit(0xD61F_0000 | ((rn as u32 & 31) << 5)); }

    // ---- PC-Relative & Branches ----
    pub fn adrp(&mut self, rd: u8, imm21: i32) {
        let u = imm21 as u32;
        let immlo = (u & 0x3) << 29;
        let immhi = ((u >> 2) & 0x7ffff) << 5;
        self.emit(0x9000_0000 | immlo | immhi | (rd as u32 & 31));
    }

    pub fn b(&mut self, label: usize) {
        let off = self.code.len();
        self.emit(0x1400_0000);
        self.fixups.push(BranchFixup { offset: off, label, kind: FixupKind::Branch26 });
    }

    pub fn bl(&mut self, label: usize) {
        let off = self.code.len();
        self.emit(0x9400_0000);
        self.fixups.push(BranchFixup { offset: off, label, kind: FixupKind::Branch26 });
    }

    pub fn bl_raw(&mut self) -> usize {
        let off = self.code.len();
        self.emit(0x9400_0000);
        off
    }

    pub fn b_cond(&mut self, cond: Cond, label: usize) {
        let off = self.code.len();
        self.emit(0x5400_0000 | (cond as u32));
        self.fixups.push(BranchFixup { offset: off, label, kind: FixupKind::Branch19 });
    }

    pub fn cbz_x(&mut self, rt: u8, label: usize) {
        let off = self.code.len();
        self.emit(0xB400_0000 | (rt as u32 & 31));
        self.fixups.push(BranchFixup { offset: off, label, kind: FixupKind::Branch19 });
    }

    pub fn cbnz_x(&mut self, rt: u8, label: usize) {
        let off = self.code.len();
        self.emit(0xB500_0000 | (rt as u32 & 31));
        self.fixups.push(BranchFixup { offset: off, label, kind: FixupKind::Branch19 });
    }

    // ---- Moves & Immediates ----
    pub fn movz_x(&mut self, rd: u8, imm16: u16, hw: u8) {
        self.emit(0xD280_0000 | (((hw as u32) & 3) << 21) | ((imm16 as u32) << 5) | (rd as u32 & 31));
    }

    pub fn movk_x(&mut self, rd: u8, imm16: u16, hw: u8) {
        self.emit(0xF280_0000 | (((hw as u32) & 3) << 21) | ((imm16 as u32) << 5) | (rd as u32 & 31));
    }

    pub fn movn_x(&mut self, rd: u8, imm16: u16, hw: u8) {
        self.emit(0x9280_0000 | (((hw as u32) & 3) << 21) | ((imm16 as u32) << 5) | (rd as u32 & 31));
    }

    pub fn mov_imm64(&mut self, rd: u8, val: u64) {
        if val == 0 {
            self.movz_x(rd, 0, 0);
            return;
        }
        let inv = !val;
        if inv <= 0xffff {
            self.movn_x(rd, inv as u16, 0);
            return;
        }
        let mut emitted = false;
        for hw in 0..4u8 {
            let chunk = ((val >> (hw * 16)) & 0xffff) as u16;
            if chunk != 0 {
                if !emitted {
                    self.movz_x(rd, chunk, hw);
                    emitted = true;
                } else {
                    self.movk_x(rd, chunk, hw);
                }
            }
        }
    }

    pub fn mov_rr(&mut self, rd: u8, rm: u8) {
        if rd == rm {
            return;
        }
        if rd == SP || rm == SP {
            self.add_imm_x(rd, rm, 0);
        } else {
            self.emit(0xAA00_03E0 | ((rm as u32 & 31) << 16) | (rd as u32 & 31));
        }
    }

    pub fn add_imm_x(&mut self, rd: u8, rn: u8, imm12: u16) {
        self.emit(
            0x9100_0000
                | (((imm12 as u32) & 0xfff) << 10)
                | ((rn as u32 & 31) << 5)
                | (rd as u32 & 31),
        );
    }

    pub fn add_imm_x_lsl12(&mut self, rd: u8, rn: u8, imm12: u16) {
        self.emit(
            0x9140_0000
                | (((imm12 as u32) & 0xfff) << 10)
                | ((rn as u32 & 31) << 5)
                | (rd as u32 & 31),
        );
    }

    pub fn sub_imm_x(&mut self, rd: u8, rn: u8, imm12: u16) {
        self.emit(
            0xD100_0000
                | (((imm12 as u32) & 0xfff) << 10)
                | ((rn as u32 & 31) << 5)
                | (rd as u32 & 31),
        );
    }

    // ---- Integer ALU ----
    pub fn add_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x8B00_0000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn sub_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0xCB00_0000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn cmp_x(&mut self, rn: u8, rm: u8) {
        self.emit(0xEB00_001F | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5));
    }
    pub fn cmp_imm_x(&mut self, rn: u8, imm12: u16) {
        self.emit(0xF100_001F | (((imm12 as u32) & 0xfff) << 10) | ((rn as u32 & 31) << 5));
    }
    pub fn and_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x8A00_0000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn orr_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0xAA00_0000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn eor_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0xCA00_0000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn mvn_x(&mut self, rd: u8, rm: u8) {
        self.emit(0xAA20_03E0 | ((rm as u32 & 31) << 16) | (rd as u32 & 31));
    }
    pub fn neg_x(&mut self, rd: u8, rm: u8) {
        self.emit(0xCB00_03E0 | ((rm as u32 & 31) << 16) | (rd as u32 & 31));
    }
    pub fn lslv_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_2000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn lsrv_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_2400 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn asrv_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_2800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn mul_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9B00_7C00 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn msub_x(&mut self, rd: u8, rn: u8, rm: u8, ra: u8) {
        self.emit(
            0x9B00_8000
                | ((rm as u32 & 31) << 16)
                | ((ra as u32 & 31) << 10)
                | ((rn as u32 & 31) << 5)
                | (rd as u32 & 31),
        );
    }
    pub fn sdiv_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_0C00 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn udiv_x(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_0800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn cset_x(&mut self, rd: u8, cond: Cond) {
        let inv = ((cond as u32) ^ 1) & 0xf;
        self.emit(0x9A9F_07E0 | (inv << 12) | (rd as u32 & 31));
    }
    pub fn csel_x(&mut self, rd: u8, rn: u8, rm: u8, cond: Cond) {
        self.emit(
            0x9A80_0000
                | ((rm as u32 & 31) << 16)
                | (((cond as u32) & 0xf) << 12)
                | ((rn as u32 & 31) << 5)
                | (rd as u32 & 31),
        );
    }
    pub fn sxtw(&mut self, rd: u8, rn: u8) {
        self.emit(0x9340_7C00 | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn uxtw(&mut self, rd: u8, rn: u8) {
        self.emit(0x2A00_03E0 | ((rn as u32 & 31) << 16) | (rd as u32 & 31));
    }
    pub fn uxtb(&mut self, rd: u8, rn: u8) {
        self.emit(0x5300_1C00 | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn crc32cb(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x1AC0_5000 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn crc32cx(&mut self, rd: u8, rn: u8, rm: u8) {
        self.emit(0x9AC0_5C00 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rd as u32 & 31));
    }

    // ---- Load / Store ----
    pub fn ldr_x_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 3) & 0xfff;
        self.emit(0xF940_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn str_x_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 3) & 0xfff;
        self.emit(0xF900_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldr_w_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 2) & 0xfff;
        self.emit(0xB940_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn str_w_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 2) & 0xfff;
        self.emit(0xB900_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldrb_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = byte_off & 0xfff;
        self.emit(0x3940_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn strb_uoff(&mut self, rt: u8, rn: u8, byte_off: u32) {
        let imm12 = byte_off & 0xfff;
        self.emit(0x3900_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldur_x(&mut self, rt: u8, rn: u8, simm9: i32) {
        let imm9 = (simm9 as u32) & 0x1ff;
        self.emit(0xF840_0000 | (imm9 << 12) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn stur_x(&mut self, rt: u8, rn: u8, simm9: i32) {
        let imm9 = (simm9 as u32) & 0x1ff;
        self.emit(0xF800_0000 | (imm9 << 12) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldr_x_reg_lsl3(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0xF860_7800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn str_x_reg_lsl3(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0xF820_7800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldr_w_reg_lsl2(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0xB860_7800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn str_w_reg_lsl2(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0xB820_7800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn ldrb_reg(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0x3860_6800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn strb_reg(&mut self, rt: u8, rn: u8, rm: u8) {
        self.emit(0x3820_6800 | ((rm as u32 & 31) << 16) | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
    }
    pub fn stp_pre_x(&mut self, rt: u8, rt2: u8, rn: u8, simm_bytes: i32) {
        let imm7 = ((simm_bytes >> 3) as u32) & 0x7f;
        self.emit(
            0xA980_0000
                | (imm7 << 15)
                | ((rt2 as u32 & 31) << 10)
                | ((rn as u32 & 31) << 5)
                | (rt as u32 & 31),
        );
    }
    pub fn ldp_post_x(&mut self, rt: u8, rt2: u8, rn: u8, simm_bytes: i32) {
        let imm7 = ((simm_bytes >> 3) as u32) & 0x7f;
        self.emit(
            0xA8C0_0000
                | (imm7 << 15)
                | ((rt2 as u32 & 31) << 10)
                | ((rn as u32 & 31) << 5)
                | (rt as u32 & 31),
        );
    }
    pub fn stp_off_x(&mut self, rt: u8, rt2: u8, rn: u8, simm_bytes: i32) {
        let imm7 = ((simm_bytes >> 3) as u32) & 0x7f;
        self.emit(
            0xA900_0000
                | (imm7 << 15)
                | ((rt2 as u32 & 31) << 10)
                | ((rn as u32 & 31) << 5)
                | (rt as u32 & 31),
        );
    }
    pub fn ldp_off_x(&mut self, rt: u8, rt2: u8, rn: u8, simm_bytes: i32) {
        let imm7 = ((simm_bytes >> 3) as u32) & 0x7f;
        self.emit(
            0xA940_0000
                | (imm7 << 15)
                | ((rt2 as u32 & 31) << 10)
                | ((rn as u32 & 31) << 5)
                | (rt as u32 & 31),
        );
    }

    // ---- Scalar Floating-Point (S / D) ----
    pub fn fmov_d_from_x(&mut self, vd: u8, rn: u8) {
        self.emit(0x9E67_0000 | ((rn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmov_x_from_d(&mut self, rd: u8, vn: u8) {
        self.emit(0x9E66_0000 | ((vn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn fmov_s_from_w(&mut self, vd: u8, rn: u8) {
        self.emit(0x1E27_0000 | ((rn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmov_w_from_s(&mut self, rd: u8, vn: u8) {
        self.emit(0x1E26_0000 | ((vn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn fadd_fp(&mut self, vd: u8, vn: u8, vm: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E20_2800 | ftype | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fsub_fp(&mut self, vd: u8, vn: u8, vm: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E20_3800 | ftype | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmul_fp(&mut self, vd: u8, vn: u8, vm: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E20_0800 | ftype | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fdiv_fp(&mut self, vd: u8, vn: u8, vm: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E20_1800 | ftype | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fneg_fp(&mut self, vd: u8, vn: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E21_4000 | ftype | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fsqrt_fp(&mut self, vd: u8, vn: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E21_C000 | ftype | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fcmp_fp(&mut self, vn: u8, vm: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x1E20_2000 | ftype | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5));
    }
    pub fn scvtf_x(&mut self, vd: u8, rn: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x9E22_0000 | ftype | ((rn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn ucvtf_x(&mut self, vd: u8, rn: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x9E23_0000 | ftype | ((rn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fcvtzs_x(&mut self, rd: u8, vn: u8, is_f64: bool) {
        let ftype = if is_f64 { 0x0040_0000 } else { 0 };
        self.emit(0x9E38_0000 | ftype | ((vn as u32 & 31) << 5) | (rd as u32 & 31));
    }
    pub fn fcvt_d_s(&mut self, vd: u8, vn: u8) {
        self.emit(0x1E22_C000 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fcvt_s_d(&mut self, vd: u8, vn: u8) {
        self.emit(0x1E62_4000 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }

    // ---- 128-bit NEON Advanced SIMD ----
    pub fn ldr_q_uoff(&mut self, vt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 4) & 0xfff;
        self.emit(0x3DC0_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (vt as u32 & 31));
    }
    pub fn str_q_uoff(&mut self, vt: u8, rn: u8, byte_off: u32) {
        let imm12 = (byte_off >> 4) & 0xfff;
        self.emit(0x3D80_0000 | (imm12 << 10) | ((rn as u32 & 31) << 5) | (vt as u32 & 31));
    }
    pub fn mov_v16b(&mut self, vd: u8, vn: u8) {
        if vd == vn {
            return;
        }
        self.orr_16b(vd, vn, vn);
    }
    pub fn dup_4s_scalar(&mut self, vd: u8, vn: u8) {
        self.emit(0x4E04_0400 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn dup_2d_scalar(&mut self, vd: u8, vn: u8) {
        self.emit(0x4E08_0400 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn dup_4s_gpr(&mut self, vd: u8, rn: u8) {
        self.emit(0x4E04_0C00 | ((rn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fadd_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E20_D400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fsub_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_D400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmul_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E20_DC00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fdiv_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E20_FC00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmla_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E20_CC00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmin_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_F400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmax_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E20_F400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fminnm_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_C400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmaxnm_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E20_C400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fsqrt_4s(&mut self, vd: u8, vn: u8) {
        self.emit(0x6EA1_F800 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn add_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_8400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn sub_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6EA0_8400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn mul_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_9C00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn and_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E20_1C00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn orr_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4EA0_1C00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn eor_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E20_1C00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn bsl_16b(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E60_1C00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn faddp_4s(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E20_D400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmaxv_4s(&mut self, vd: u8, vn: u8) {
        self.emit(0x6E30_F800 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn addv_4s(&mut self, vd: u8, vn: u8) {
        self.emit(0x4EB1_B800 | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fadd_2d(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E60_D400 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmul_2d(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x6E60_DC00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
    pub fn fmla_2d(&mut self, vd: u8, vn: u8, vm: u8) {
        self.emit(0x4E60_CC00 | ((vm as u32 & 31) << 16) | ((vn as u32 & 31) << 5) | (vd as u32 & 31));
    }
}
