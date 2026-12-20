// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 x86-64 + SSE4.2 + AVX2 (VEX) + AVX-512 (EVEX) Machine-Code Assembler.
//! Zero external assembler (`as`/`nasm`); emits verified exact instruction byte streams directly.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Reg {
    Rax = 0, Rcx = 1, Rdx = 2, Rbx = 3,
    Rsp = 4, Rbp = 5, Rsi = 6, Rdi = 7,
    R8 = 8, R9 = 9, R10 = 10, R11 = 11,
    R12 = 12, R13 = 13, R14 = 14, R15 = 15,
}

impl Reg {
    #[inline] pub fn lo(self) -> u8 { (self as u8) & 7 }
    #[inline] pub fn hi(self) -> u8 { ((self as u8) >> 3) & 1 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cond {
    O = 0x0, No = 0x1,
    E = 0x4, Ne = 0x5,
    L = 0xC, Le = 0xE, G = 0xF, Ge = 0xD,
    B = 0x2, Be = 0x6, A = 0x7, Ae = 0x3,
    P = 0xA, Np = 0xB,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuTarget {
    Scalar,
    Avx2,
    Avx512,
}

#[derive(Debug, Clone)]
struct Fixup {
    pos: usize,
    label: usize,
}

#[derive(Debug, Default)]
pub struct X86Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
    pub reloc_calls: Vec<(usize, String)>,
    dup_label_err: Option<String>,
}

impl X86Asm {
    pub fn new() -> Self {
        Self { code: Vec::with_capacity(4096), labels: Vec::new(), fixups: Vec::new(), reloc_calls: Vec::new(), dup_label_err: None }
    }

    pub fn new_label(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, id: usize) {
        if self.labels[id].is_some() && self.dup_label_err.is_none() {
            self.dup_label_err = Some(format!("F03: label {} bound more than once", id));
        }
        self.labels[id] = Some(self.code.len());
    }

    pub fn align16(&mut self) {
        while self.code.len() & 15 != 0 {
            self.code.push(0x90); // NOP
        }
    }

    pub fn finalize(&mut self) -> Result<(), String> {
        if let Some(err) = &self.dup_label_err {
            return Err(err.clone());
        }
        for fx in &self.fixups {
            let target = self.labels[fx.label].ok_or_else(|| format!("unbound label {}", fx.label))?;
            let rel = (target as isize) - ((fx.pos + 4) as isize);
            let bytes = (rel as i32).to_le_bytes();
            self.code[fx.pos..fx.pos + 4].copy_from_slice(&bytes);
        }
        Ok(())
    }

    #[inline] fn emit(&mut self, b: u8) { self.code.push(b); }
    #[inline] fn emit_u32(&mut self, v: u32) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn emit_i32(&mut self, v: i32) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn emit_u64(&mut self, v: u64) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn rex(&mut self, w: bool, r: u8, x: u8, b: u8) {
        let byte = 0x40 | ((w as u8) << 3) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1);
        if w || byte != 0x40 { self.emit(byte); }
    }
    #[inline] fn rex_force(&mut self, w: bool, r: u8, x: u8, b: u8) {
        self.emit(0x40 | ((w as u8) << 3) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1));
    }

    /// Encode ModR/M + optional SIB + disp for `[base + disp]`
    fn emit_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32) {
        let b = base.lo();
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | b);
            if b == 4 { self.emit(0x24); } // SIB for RSP/R12
        } else if (-128..=127).contains(&disp) {
            self.emit(0x40 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit(disp as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit_i32(disp);
        }
    }

    /// Encode ModR/M + SIB for `[base + idx*scale + disp]` (scale in {1, 2, 4, 8}; idx != RSP)
    fn emit_mem_sib(&mut self, reg_field: u8, base: Reg, idx: Reg, scale: u8, disp: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let ss = match scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 0 };
        let b = base.lo();
        let x = idx.lo();
        let sib = (ss << 6) | (x << 3) | b;
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | 4);
            self.emit(sib);
        } else if (-128..=127).contains(&disp) {
            self.emit(0x40 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit(disp as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit_i32(disp);
        }
    }

    // ---- Core x86-64 GPR Instructions ----

    pub fn push(&mut self, r: Reg) {
        if r.hi() != 0 { self.emit(0x41); }
        self.emit(0x50 + r.lo());
    }
    pub fn pop(&mut self, r: Reg) {
        if r.hi() != 0 { self.emit(0x41); }
        self.emit(0x58 + r.lo());
    }
    pub fn ret(&mut self) { self.emit(0xC3); }
    pub fn ud2(&mut self) { self.emit(0x0F); self.emit(0x0B); }
    pub fn syscall(&mut self) { self.emit(0x0F); self.emit(0x05); }

    pub fn mov_rr(&mut self, dst: Reg, src: Reg) {
        if dst == src { return; }
        self.rex(true, src.hi(), 0, dst.hi());
        self.emit(0x89);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn mov_ri64(&mut self, dst: Reg, imm: u64) {
        if imm == 0 {
            self.xor_rr32(dst, dst);
            return;
        }
        if imm <= u32::MAX as u64 {
            if dst.hi() != 0 { self.emit(0x41); }
            self.emit(0xB8 + dst.lo());
            self.emit_u32(imm as u32);
            return;
        }
        self.rex(true, 0, 0, dst.hi());
        self.emit(0xB8 + dst.lo());
        self.emit_u64(imm);
    }

    pub fn xor_rr32(&mut self, dst: Reg, src: Reg) {
        if dst.hi() != 0 || src.hi() != 0 { self.rex(false, src.hi(), 0, dst.hi()); }
        self.emit(0x31);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn mov_load64(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x8B);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    pub fn mov_store64(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(true, src.hi(), 0, base.hi());
        self.emit(0x89);
        self.emit_mem_disp(src.lo(), base, disp);
    }
    pub fn lea_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x8D);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    pub fn mov_load_sib(&mut self, dst: Reg, base: Reg, idx: Reg, scale: u8, elem_bytes: u32) {
        match elem_bytes {
            1 => {
                // movzx r64, byte ptr [base + idx*1]
                self.rex(true, dst.hi(), idx.hi(), base.hi());
                self.emit(0x0F); self.emit(0xB6);
                self.emit_mem_sib(dst.lo(), base, idx, 1, 0);
            }
            4 => {
                // mov r32, dword ptr [base + idx*4] (zero-extends to 64-bit)
                self.rex(false, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_mem_sib(dst.lo(), base, idx, scale, 0);
            }
            _ => {
                self.rex(true, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_mem_sib(dst.lo(), base, idx, scale, 0);
            }
        }
    }

    pub fn mov_store_sib(&mut self, base: Reg, idx: Reg, scale: u8, src: Reg, elem_bytes: u32) {
        match elem_bytes {
            1 => {
                self.rex_force(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x88);
                self.emit_mem_sib(src.lo(), base, idx, 1, 0);
            }
            4 => {
                self.rex(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_mem_sib(src.lo(), base, idx, scale, 0);
            }
            _ => {
                self.rex(true, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_mem_sib(src.lo(), base, idx, scale, 0);
            }
        }
    }

    pub fn add_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x01, dst, src, true); }
    pub fn sub_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x29, dst, src, true); }
    pub fn and_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x21, dst, src, true); }
    pub fn or_rr(&mut self, dst: Reg, src: Reg)  { self.alu_rr(0x09, dst, src, true); }
    pub fn xor_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x31, dst, src, true); }
    pub fn cmp_rr(&mut self, a: Reg, b: Reg)     { self.alu_rr(0x39, a, b, true); }

    pub fn add_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x01, dst, src, false); }
    pub fn sub_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x29, dst, src, false); }
    pub fn cmp_rr32(&mut self, a: Reg, b: Reg)     { self.alu_rr(0x39, a, b, false); }

    fn alu_rr(&mut self, op: u8, dst: Reg, src: Reg, w64: bool) {
        self.rex(w64, src.hi(), 0, dst.hi());
        self.emit(op);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn add_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri(0, dst, imm); }
    pub fn sub_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri(5, dst, imm); }
    pub fn cmp_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri(7, dst, imm); }
    pub fn and_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri(4, dst, imm); }

    fn alu_ri(&mut self, ext: u8, dst: Reg, imm: i32) {
        self.rex(true, 0, 0, dst.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x83);
            self.emit(0xC0 | (ext << 3) | dst.lo());
            self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81);
            self.emit(0xC0 | (ext << 3) | dst.lo());
            self.emit_i32(imm);
        }
    }

    pub fn imul_rr(&mut self, dst: Reg, src: Reg, w64: bool) {
        self.rex(w64, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0xAF);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    pub fn imul_rri32(&mut self, dst: Reg, src: Reg, imm: i32, w64: bool) {
        self.rex(w64, dst.hi(), 0, src.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x6B);
            self.emit(0xC0 | (dst.lo() << 3) | src.lo());
            self.emit(imm as i8 as u8);
        } else {
            self.emit(0x69);
            self.emit(0xC0 | (dst.lo() << 3) | src.lo());
            self.emit_i32(imm);
        }
    }

    pub fn add_ri32_32(&mut self, dst: Reg, imm: i32) {
        if dst.hi() != 0 { self.emit(0x41); }
        if (-128..=127).contains(&imm) {
            self.emit(0x83); self.emit(0xC0 | dst.lo()); self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81); self.emit(0xC0 | dst.lo()); self.emit_i32(imm);
        }
    }

    pub fn cmp_ri32_w(&mut self, dst: Reg, imm: i32, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x83); self.emit(0xF8 | dst.lo()); self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81); self.emit(0xF8 | dst.lo()); self.emit_i32(imm);
        }
    }

    pub fn mov_rr32(&mut self, dst: Reg, src: Reg) {
        if dst.hi() != 0 || src.hi() != 0 { self.rex(false, src.hi(), 0, dst.hi()); }
        self.emit(0x89);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    /// Sign-extend 32-bit `src` to 64-bit `dst`: `movsxd dst, src32` (`REX.W 63 /r`)
    pub fn movsxd(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x63);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    /// Fused memory-operand hardware CRC32C: `crc32 dst64, qword ptr [base + disp]`
    pub fn crc32c_u64_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF1);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    /// Hardware carryless multiply: `pclmulqdq dst_xmm, src_xmm, imm8` (`66 [REX] 0F 3A 44 /r ib`)
    pub fn pclmulqdq_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x3A); self.emit(0x44);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }

    pub fn neg_r(&mut self, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xF7);
        self.emit(0xD8 | dst.lo());
    }

    pub fn not_r(&mut self, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xF7);
        self.emit(0xD0 | dst.lo());
    }

    /// Shift `dst` by `cl` (ext: 4 = shl, 5 = shr, 7 = sar)
    pub fn shift_cl(&mut self, ext: u8, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xD3);
        self.emit(0xC0 | (ext << 3) | dst.lo());
    }
    pub fn shift_imm(&mut self, ext: u8, dst: Reg, imm: u8, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xC1);
        self.emit(0xC0 | (ext << 3) | dst.lo());
        self.emit(imm);
    }

    /// Unsigned divide RDX:RAX by `src` (quotient -> RAX, rem -> RDX)
    pub fn div_r(&mut self, src: Reg, signed: bool, w64: bool) {
        if signed {
            if w64 { self.emit(0x48); }
            self.emit(0x99); // cqo / cdq
        } else {
            self.xor_rr32(Reg::Rdx, Reg::Rdx);
        }
        self.rex(w64, 0, 0, src.hi());
        self.emit(0xF7);
        self.emit((if signed { 0xF8 } else { 0xF0 }) | src.lo());
    }

    pub fn setcc(&mut self, cond: Cond, dst: Reg) {
        self.rex_force(false, 0, 0, dst.hi());
        self.emit(0x0F);
        self.emit(0x90 | (cond as u8));
        self.emit(0xC0 | dst.lo());
        // movzx r64, r8
        self.rex(true, dst.hi(), 0, dst.hi());
        self.emit(0x0F); self.emit(0xB6);
        self.emit(0xC0 | (dst.lo() << 3) | dst.lo());
    }

    pub fn cmovcc(&mut self, cond: Cond, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F);
        self.emit(0x40 | (cond as u8));
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    /// Hardware SSE4.2 CRC32C (`crc32 dst32, src8` or `crc32 dst64, src64`)
    pub fn crc32c_u8(&mut self, dst: Reg, src: Reg) {
        self.emit(0xF2);
        self.rex_force(false, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF0);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }
    pub fn crc32c_u64(&mut self, dst: Reg, src: Reg) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF1);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    pub fn test_rr(&mut self, a: Reg, b: Reg) {
        self.rex(true, b.hi(), 0, a.hi());
        self.emit(0x85);
        self.emit(0xC0 | (b.lo() << 3) | a.lo());
    }

    pub fn jmp(&mut self, label: usize) {
        self.emit(0xE9);
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { pos, label });
    }

    pub fn jcc(&mut self, cond: Cond, label: usize) {
        self.emit(0x0F);
        self.emit(0x80 | (cond as u8));
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { pos, label });
    }

    pub fn call_label(&mut self, label: usize) {
        self.emit(0xE8);
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { pos, label });
    }

    // ---- Scalar SSE FP (`xmm0..xmm15`) ----

    pub fn movd_x_r(&mut self, xmm: u8, r: Reg) {
        self.emit(0x66);
        self.rex(false, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movd_r_x(&mut self, r: Reg, xmm: u8) {
        self.emit(0x66);
        self.rex(false, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x7E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movq_x_r(&mut self, xmm: u8, r: Reg) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movq_r_x(&mut self, r: Reg, xmm: u8) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x7E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movss_load(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movss_store(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movss_load_sib(&mut self, xmm: u8, base: Reg, idx: Reg) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_sib(xmm & 7, base, idx, 4, 0);
    }
    pub fn movss_store_sib(&mut self, base: Reg, idx: Reg, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_sib(xmm & 7, base, idx, 4, 0);
    }
    pub fn movsd_load_sib(&mut self, xmm: u8, base: Reg, idx: Reg) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_sib(xmm & 7, base, idx, 8, 0);
    }
    pub fn movsd_store_sib(&mut self, base: Reg, idx: Reg, xmm: u8) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_sib(xmm & 7, base, idx, 8, 0);
    }
    pub fn movss_rr(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.emit(0xF3);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x10);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn scalar_fp_op(&mut self, f64_mode: bool, opcode: u8, dst: u8, src: u8) {
        self.emit(if f64_mode { 0xF2 } else { 0xF3 });
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn addss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x58, dst, src); }
    pub fn subss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x5C, dst, src); }
    pub fn mulss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x59, dst, src); }
    pub fn divss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x5E, dst, src); }
    pub fn sqrtss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x51, dst, src); }
    pub fn addsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x58, dst, src); }
    pub fn subsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x5C, dst, src); }
    pub fn mulsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x59, dst, src); }
    pub fn divsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x5E, dst, src); }
    pub fn ucomiss(&mut self, a: u8, b: u8) {
        self.rex(false, (a >> 3) & 1, 0, (b >> 3) & 1);
        self.emit(0x0F); self.emit(0x2E);
        self.emit(0xC0 | ((a & 7) << 3) | (b & 7));
    }
    /// F24: IEEE-754 double-precision `ucomisd xmm_a, xmm_b` (`66 0F 2E /r`)
    pub fn ucomisd(&mut self, a: u8, b: u8) {
        self.emit(0x66);
        self.rex(false, (a >> 3) & 1, 0, (b >> 3) & 1);
        self.emit(0x0F); self.emit(0x2E);
        self.emit(0xC0 | ((a & 7) << 3) | (b & 7));
    }
    /// F21: Emit external `call rel32` with recorded symbol relocation!
    pub fn call_extern(&mut self, sym: &str) {
        self.emit(0xE8);
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_calls.push((pos, sym.to_string()));
    }
    pub fn cvtsi2ss64(&mut self, dst_x: u8, src: Reg) {
        self.emit(0xF3);
        self.rex(true, (dst_x >> 3) & 1, 0, src.hi());
        self.emit(0x0F); self.emit(0x2A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | src.lo());
    }
    pub fn cvttss2si64(&mut self, dst: Reg, src_x: u8) {
        self.emit(0xF3);
        self.rex(true, dst.hi(), 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x2C);
        self.emit(0xC0 | (dst.lo() << 3) | (src_x & 7));
    }
    /// R3-5: Exact FP64/FP32 conversions
    pub fn cvtss2sd(&mut self, dst_x: u8, src_x: u8) {
        self.emit(0xF3);
        self.rex(false, (dst_x >> 3) & 1, 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x5A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | (src_x & 7));
    }
    pub fn cvtsd2ss(&mut self, dst_x: u8, src_x: u8) {
        self.emit(0xF2);
        self.rex(false, (dst_x >> 3) & 1, 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x5A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | (src_x & 7));
    }
    pub fn cvtsi2sd64(&mut self, dst_x: u8, src: Reg) {
        self.emit(0xF2);
        self.rex(true, (dst_x >> 3) & 1, 0, src.hi());
        self.emit(0x0F); self.emit(0x2A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | src.lo());
    }
    pub fn cvttsd2si64(&mut self, dst: Reg, src_x: u8) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x2C);
        self.emit(0xC0 | (dst.lo() << 3) | (src_x & 7));
    }
    /// R3-5: Scalar FMA `vfmadd231ss xmm_dst, xmm_src1, xmm_src2` (`VEX.LIG.66.0F38.W0 B9 /r`)
    pub fn vfmadd231ss(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, false, false, dst, src1, 0, src2);
        self.emit(0xB9);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    // ---- AVX2 (3-byte VEX `C4`) & AVX-512 (4-byte EVEX `62`) Vector Instructions ----

    /// Emit 3-byte VEX prefix (`C4 RXB.mmmmm W.vvvv.L.pp`)
    fn vex3(&mut self, map: u8, pp: u8, l256: bool, w: bool, reg: u8, vvvv: u8, idx: u8, rm: u8) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let x_inv = (!((idx >> 3) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        self.emit(0xC4);
        self.emit((r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (map & 0x1F));
        self.emit(((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | ((l256 as u8) << 2) | (pp & 3));
    }

    /// Emit 4-byte EVEX prefix (`62 P0 P1 P2`) for memory forms (`mod != 11`, `EVEX.X = ~SIB.index[3]`).
    #[allow(clippy::too_many_arguments)]
    fn evex(&mut self, map: u8, pp: u8, ll: u8, w: bool, reg: u8, vvvv: u8, idx: u8, rm: u8, opmask: u8, zeroing: bool) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let r2_inv = (!((reg >> 4) & 1)) & 1;
        let x_inv = (!((idx >> 3) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        let v2_inv = (!((vvvv >> 4) & 1)) & 1;
        let p0 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (r2_inv << 4) | (map & 0x0F);
        let p1 = ((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | 0x04 | (pp & 3);
        let p2 = ((zeroing as u8) << 7) | ((ll & 3) << 5) | (v2_inv << 3) | (opmask & 7);
        self.emit(0x62);
        self.emit(p0);
        self.emit(p1);
        self.emit(p2);
    }

    /// Emit 4-byte EVEX prefix (`62 P0 P1 P2`) for register-register forms (`mod == 11`),
    /// where Intel SDM Vol. 2A Table 2-36 specifies `EVEX.X = ~rm[4]` (for `zmm16..zmm31` as `src2`!).
    #[allow(clippy::too_many_arguments)]
    fn evex_reg(&mut self, map: u8, pp: u8, ll: u8, w: bool, reg: u8, vvvv: u8, rm: u8, opmask: u8, zeroing: bool) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let r2_inv = (!((reg >> 4) & 1)) & 1;
        let x_inv = (!((rm >> 4) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        let v2_inv = (!((vvvv >> 4) & 1)) & 1;
        let p0 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (r2_inv << 4) | (map & 0x0F);
        let p1 = ((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | 0x04 | (pp & 3);
        let p2 = ((zeroing as u8) << 7) | ((ll & 3) << 5) | (v2_inv << 3) | (opmask & 7);
        self.emit(0x62);
        self.emit(p0);
        self.emit(p1);
        self.emit(p2);
    }

    pub fn vzeroupper(&mut self) {
        self.emit(0xC5);
        self.emit(0xF8);
        self.emit(0x77);
    }

    /// `kmovw k_dst, r32` (VEX.L0.0F.W0 92 /r) — sets AVX-512 opmask register `k1..k7`!
    pub fn kmovw_kr(&mut self, k: u8, src: Reg) {
        self.vex3(1, 0, false, false, k, 0, 0, src as u8);
        self.emit(0x92);
        self.emit(0xC0 | ((k & 7) << 3) | src.lo());
    }

    /// `kmovw r32, k_src` (VEX.L0.0F.W0 93 /r)
    pub fn kmovw_rk(&mut self, dst: Reg, k: u8) {
        self.vex3(1, 0, false, false, dst as u8, 0, 0, k);
        self.emit(0x93);
        self.emit(0xC0 | (dst.lo() << 3) | (k & 7));
    }

    /// F16: Parameterized SIB scale (`1|2|4|8`) ZMM vector load/store!
    pub fn vmov_load_sib_scale_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, scale: u8, disp: i32, aligned64: bool, opmask: u8, zeroing: bool) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.evex(1, 0, 2, false, zmm, 0, idx as u8, base as u8, opmask, zeroing);
        self.emit(if aligned64 { 0x28 } else { 0x10 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
        Ok(())
    }

    pub fn vmov_store_sib_scale_zmm(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, zmm: u8, aligned64: bool, opmask: u8) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.evex(1, 0, 2, false, zmm, 0, idx as u8, base as u8, opmask, false);
        self.emit(if aligned64 { 0x29 } else { 0x11 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
        Ok(())
    }

    /// `vmovups zmm{k}{z}, [base + idx*4 + disp]` (EVEX.512.0F.W0 10 /r)
    pub fn vmovps_load_sib_disp_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, disp: i32, aligned64: bool, opmask: u8, zeroing: bool) {
        let _ = self.vmov_load_sib_scale_zmm(zmm, base, idx, 4, disp, aligned64, opmask, zeroing);
    }

    /// `vmovups [base + idx*4 + disp]{k}, zmm` (EVEX.512.0F.W0 11 /r)
    pub fn vmovps_store_sib_disp_zmm(&mut self, base: Reg, idx: Reg, disp: i32, zmm: u8, aligned64: bool, opmask: u8) {
        let _ = self.vmov_store_sib_scale_zmm(base, idx, 4, disp, zmm, aligned64, opmask);
    }

    fn emit_evex_mem_sib(&mut self, reg_field: u8, base: Reg, idx: Reg, scale: u8, disp: i32, scale_n: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let ss = match scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 0 };
        let b = base.lo();
        let sib = (ss << 6) | (idx.lo() << 3) | b;
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | 4);
            self.emit(sib);
        } else if disp % scale_n == 0 && (-128..=127).contains(&(disp / scale_n)) {
            self.emit(0x40 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit((disp / scale_n) as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit_i32(disp);
        }
    }

    pub fn vmovps_load_sib_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, aligned64: bool, opmask: u8, zeroing: bool) {
        self.vmovps_load_sib_disp_zmm(zmm, base, idx, 0, aligned64, opmask, zeroing);
    }

    pub fn vmovps_store_sib_zmm(&mut self, base: Reg, idx: Reg, zmm: u8, aligned64: bool, opmask: u8) {
        self.vmovps_store_sib_disp_zmm(base, idx, 0, zmm, aligned64, opmask);
    }

    /// `vmovups zmm, [base + disp]` (for stack spills or pointer base)
    pub fn vmovups_load_disp_zmm(&mut self, zmm: u8, base: Reg, disp: i32) {
        // Note: EVEX disp8 is compressed (disp8 * 64); use disp32 when not 64B multiple, or emit clean SIB/disp32
        self.evex(1, 0, 2, false, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x10);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    pub fn vmovups_store_disp_zmm(&mut self, base: Reg, disp: i32, zmm: u8) {
        self.evex(1, 0, 2, false, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x11);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }

    fn emit_evex_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32, scale_n: i32) {
        let b = base.lo();
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
        } else if disp % scale_n == 0 && (-128..=127).contains(&(disp / scale_n)) {
            self.emit(0x40 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit((disp / scale_n) as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit_i32(disp);
        }
    }

    /// `vbroadcastss zmm, xmm` (EVEX.512.66.0F38.W0 18 /r)
    pub fn vbroadcastss_zmm(&mut self, dst_zmm: u8, src_xmm: u8) {
        self.evex_reg(2, 1, 2, false, dst_zmm, 0, src_xmm, 0, false);
        self.emit(0x18);
        self.emit(0xC0 | ((dst_zmm & 7) << 3) | (src_xmm & 7));
    }

    /// 3-operand AVX-512F `f32` op: `vaddps(0x58)`, `vsubps(0x5C)`, `vmulps(0x59)`, `vdivps(0x5E)`, `vminps(0x5D)`, `vmaxps(0x5F)`
    pub fn vps_bin_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 0, 2, false, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// `vfmadd231ps dst, src1, src2` => `dst = src1 * src2 + dst` (EVEX.512.66.0F38.W0 B8 /r)
    pub fn vfmadd231ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0xB8);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// `vsqrtps dst, src` (EVEX.512.0F.W0 51 /r)
    pub fn vsqrtps_zmm(&mut self, dst: u8, src: u8) {
        self.evex_reg(1, 0, 2, false, dst, 0, src, 0, false);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// `vcmpps k_dst, zmm1, zmm2, imm8` (EVEX.512.0F.W0 C2 /r ib) (imm8: 1 = LT_OS, 2 = LE_OS, 0 = EQ_OQ)
    pub fn vcmpps_k_zmm(&mut self, k_dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.evex_reg(1, 0, 2, false, k_dst, src1, src2, 0, false);
        self.emit(0xC2);
        self.emit(0xC0 | ((k_dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// Masked register move `vmovaps dst{k}, src` (EVEX.512.0F.W0 28 /r) for branchless `simd::select`!
    pub fn vmovaps_masked_zmm(&mut self, dst: u8, src: u8, opmask: u8) {
        self.evex_reg(1, 0, 2, false, dst, 0, src, opmask, false);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// AVX-512 integer 32-bit ops (`vpaddd` 0xFE, `vpsubd` 0xFA, `vpandd` 0xDB, `vpord` 0xEB, `vpxord` 0xEF)
    pub fn vpi32_bin_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vpmulld dst, src1, src2` (EVEX.512.66.0F38.W0 40 /r)
    pub fn vpmulld_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0x40);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vmovdqu32 zmm, [base + idx*4]` (EVEX.512.F3.0F.W0 6F /r) / store (0x7F)
    pub fn vmovdqu32_load_sib_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, opmask: u8, zeroing: bool) {
        self.evex(1, 2, 2, false, zmm, 0, idx as u8, base as u8, opmask, zeroing);
        self.emit(0x6F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 4, 0, 64);
    }
    pub fn vmovdqu32_store_sib_zmm(&mut self, base: Reg, idx: Reg, zmm: u8, opmask: u8) {
        self.evex(1, 2, 2, false, zmm, 0, idx as u8, base as u8, opmask, false);
        self.emit(0x7F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 4, 0, 64);
    }

    // ---- AVX2 256-bit VEX Equivalents (for `--cpu avx2` / EPYC 50.55) ----

    pub fn vmov_load_sib_scale_ymm(&mut self, ymm: u8, base: Reg, idx: Reg, scale: u8, disp: i32) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.vex3(1, 0, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x10);
        self.emit_mem_sib(ymm & 7, base, idx, scale, disp);
        Ok(())
    }
    pub fn vmov_store_sib_scale_ymm(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, ymm: u8) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.vex3(1, 0, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x11);
        self.emit_mem_sib(ymm & 7, base, idx, scale, disp);
        Ok(())
    }
    pub fn vmovups_load_sib_disp_ymm(&mut self, ymm: u8, base: Reg, idx: Reg, disp: i32) {
        let _ = self.vmov_load_sib_scale_ymm(ymm, base, idx, 4, disp);
    }
    pub fn vmovups_store_sib_disp_ymm(&mut self, base: Reg, idx: Reg, disp: i32, ymm: u8) {
        let _ = self.vmov_store_sib_scale_ymm(base, idx, 4, disp, ymm);
    }
    /// F17: AVX2 integer 32-bit YMM ops (`vpaddd` 0xFE, `vpsubd` 0xFA, `vpand` 0xDB, `vpor` 0xEB, `vpxor` 0xEF)
    pub fn vpi32_bin_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// F17: AVX2 `vpmulld ymm, ymm1, ymm2` (VEX.256.66.0F38.WIG 40 /r)
    pub fn vpmulld_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(0x40);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vmovups_load_sib_ymm(&mut self, ymm: u8, base: Reg, idx: Reg) {
        self.vmovups_load_sib_disp_ymm(ymm, base, idx, 0);
    }
    pub fn vmovups_store_sib_ymm(&mut self, base: Reg, idx: Reg, ymm: u8) {
        self.vmovups_store_sib_disp_ymm(base, idx, 0, ymm);
    }
    pub fn vmovups_load_disp_ymm(&mut self, ymm: u8, base: Reg, disp: i32) {
        self.vex3(1, 0, true, false, ymm, 0, 0, base as u8);
        self.emit(0x10);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vmovups_store_disp_ymm(&mut self, base: Reg, disp: i32, ymm: u8) {
        self.vex3(1, 0, true, false, ymm, 0, 0, base as u8);
        self.emit(0x11);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vbroadcastss_ymm(&mut self, dst_ymm: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst_ymm, 0, 0, src_xmm);
        self.emit(0x18);
        self.emit(0xC0 | ((dst_ymm & 7) << 3) | (src_xmm & 7));
    }
    pub fn vps_bin_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vmovaps_rr_ymm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.vex3(1, 0, true, false, dst, 0, 0, src);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn vfmadd231ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(0xB8);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vsqrtps_ymm(&mut self, dst: u8, src: u8) {
        self.vex3(1, 0, true, false, dst, 0, 0, src);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn vextractf32x4(&mut self, dst_xmm: u8, src_zmm: u8, lane_quad: u8) {
        // EVEX.512.66.0F3A.W0 19 /r ib (dst is r/m!; must use evex_reg so EVEX.X = ~dst_xmm[4] for xmm16..xmm31)
        self.evex_reg(3, 1, 2, false, src_zmm, 0, dst_xmm, 0, false);
        self.emit(0x19);
        self.emit(0xC0 | ((src_zmm & 7) << 3) | (dst_xmm & 7));
        self.emit(lane_quad & 3);
    }
    pub fn vextractf128(&mut self, dst_xmm: u8, src_ymm: u8, half: u8) {
        self.vex3(3, 1, true, false, src_ymm, 0, 0, dst_xmm);
        self.emit(0x19);
        self.emit(0xC0 | ((src_ymm & 7) << 3) | (dst_xmm & 7));
        self.emit(half & 1);
    }
    pub fn vaddps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0x58);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vhaddps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 3, false, false, dst, src1, 0, src2);
        self.emit(0x7C);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// Horizontal sum of 16-lane `f32` ZMM (`src_zmm`) into `xmm_dst` (uses `xmm_tmp` scratch)
    pub fn hsum_f32_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 3);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
    }
    pub fn vmaxps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0x5F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vshufps_xmm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0xC6);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }
    /// F18: Horizontal max of 16-lane `f32` ZMM (`src_zmm`) into `xmm_dst`
    pub fn hmax_f32_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 3);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0x4E); // swap high/low 64b
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0xB1); // swap adjacent 32b
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// F18: Horizontal max of 8-lane `f32` YMM (`src_ymm`) into `xmm_dst`
    pub fn hmax_f32_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0x4E);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0xB1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// Horizontal sum of 8-lane `f32` YMM (`src_ymm`) into `xmm_dst`
    pub fn hsum_f32_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
    }
}
