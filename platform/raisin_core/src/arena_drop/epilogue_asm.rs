// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Concrete 3-ISA native machine-code `SYS_munmap` epilogue emitters for lexical `ArenaScope`
//! across x86-64 (`syscall` #11), AArch64 (`svc #0` #215), and RV64 (`ecall` #215) (RSN-Z-005).

use crate::abi_layout::target_abi::TargetAbi;
use crate::arena_drop::scope_ir::{ARENA_HDR_OFF_BASE, ARENA_HDR_OFF_MAPPED_LEN};

/// Emits real x86-64 machine code for a single lexical `ArenaScope` `SYS_munmap` epilogue:
/// ```asm
/// mov rdi, [rbp + hdr_off]        ; base ptr
/// test rdi, rdi
/// jz .skip
/// mov rsi, [rbp + hdr_off + 24]   ; mapped_len (>= page_size)
/// mov eax, 11                     ; SYS_munmap (x86-64)
/// syscall
/// mov qword ptr [rbp + hdr_off], 0 ; poison base -> idempotent double-drop safety
/// cmp rax, -4095
/// jb .skip
/// ud2                             ; deterministic trap on kernel -errno
/// .skip:
/// ```
pub fn emit_x86_64_munmap_epilogue(hdr_rbp_off: i32) -> Vec<u8> {
    let mut b = Vec::with_capacity(64);
    let base_disp = hdr_rbp_off + ARENA_HDR_OFF_BASE;
    let len_disp = hdr_rbp_off + ARENA_HDR_OFF_MAPPED_LEN;

    // mov rdi, qword ptr [rbp + base_disp]  (48 8B BD disp32)
    b.extend_from_slice(&[0x48, 0x8B, 0xBD]);
    b.extend_from_slice(&base_disp.to_le_bytes());

    // test rdi, rdi (48 85 FF)
    b.extend_from_slice(&[0x48, 0x85, 0xFF]);

    // jz rel8 (.skip) — placeholder patched below
    b.extend_from_slice(&[0x74, 0x00]);
    let jz_patch_idx = b.len() - 1;

    // mov rsi, qword ptr [rbp + len_disp]   (48 8B B5 disp32)
    b.extend_from_slice(&[0x48, 0x8B, 0xB5]);
    b.extend_from_slice(&len_disp.to_le_bytes());

    // mov eax, 11 (B8 0B 00 00 00)
    b.extend_from_slice(&[0xB8]);
    b.extend_from_slice(&11u32.to_le_bytes());

    // syscall (0F 05)
    b.extend_from_slice(&[0x0F, 0x05]);

    // mov qword ptr [rbp + base_disp], 0    (48 C7 85 disp32 00 00 00 00)
    b.extend_from_slice(&[0x48, 0xC7, 0x85]);
    b.extend_from_slice(&base_disp.to_le_bytes());
    b.extend_from_slice(&0u32.to_le_bytes());

    // cmp rax, -4095  (48 3D 01 F0 FF FF)
    b.extend_from_slice(&[0x48, 0x3D]);
    b.extend_from_slice(&(-4095i32).to_le_bytes());

    // jb +2 (72 02) — skip ud2 if unsigned rax < -4095
    b.extend_from_slice(&[0x72, 0x02]);

    // ud2 (0F 0B)
    b.extend_from_slice(&[0x0F, 0x0B]);

    let skip_rel = (b.len() - (jz_patch_idx + 1)) as u8;
    b[jz_patch_idx] = skip_rel;
    b
}

/// Emits real AArch64 (ARMv8-A) 32-bit instruction words for lexical `ArenaScope` `SYS_munmap`:
/// ```asm
/// ldur x0, [x29, #base_off]   ; base ptr
/// cbz  x0, +7                 ; skip 7 insns if null
/// ldur x1, [x29, #len_off]    ; mapped_len
/// movz x8, #215               ; SYS_munmap (Linux asm-generic/aarch64)
/// svc  #0
/// stur xzr, [x29, #base_off]  ; poison base = 0
/// cmn  x0, #4095              ; compare against -4095
/// b.lo +2                     ; skip trap if success
/// brk  #1                     ; deterministic trap on kernel -errno
/// ```
pub fn emit_aarch64_munmap_epilogue(hdr_fp_off: i16) -> Result<Vec<u32>, String> {
    let base_off = hdr_fp_off + ARENA_HDR_OFF_BASE as i16;
    let len_off = hdr_fp_off + ARENA_HDR_OFF_MAPPED_LEN as i16;
    if !(-256..=255).contains(&base_off) || !(-256..=255).contains(&len_off) {
        return Err(format!("AArch64 LDUR/STUR offset out of [-256, 255]: {}", hdr_fp_off));
    }
    let imm9 = |v: i16| -> u32 { ((v as u32) & 0x1FF) << 12 };
    let ldur_x0 = 0xF840_0000 | imm9(base_off) | (29 << 5) | 0;
    let cbz_x0_skip = 0xB400_0000 | ((8u32 & 0x7_FFFF) << 5) | 0;
    let ldur_x1 = 0xF840_0000 | imm9(len_off) | (29 << 5) | 1;
    let movz_x8_215 = 0xD280_0000 | (215u32 << 5) | 8;
    let svc_0 = 0xD400_0001u32;
    let stur_xzr = 0xF800_0000 | imm9(base_off) | (29 << 5) | 31;
    let cmn_x0_4095 = 0xB100_001F | (4095u32 << 10) | (0 << 5);
    let b_lo_2 = 0x5400_0003 | (2u32 << 5); // cond=0x3 (LO/CC), imm19=+2
    let brk_1 = 0xD420_0020u32;

    Ok(vec![
        ldur_x0,
        cbz_x0_skip,
        ldur_x1,
        movz_x8_215,
        svc_0,
        stur_xzr,
        cmn_x0_4095,
        b_lo_2,
        brk_1,
    ])
}

/// Emits real RISC-V 64 (RV64I) 32-bit instruction words for lexical `ArenaScope` `SYS_munmap`:
/// ```asm
/// ld   a0, base_off(s0)       ; base ptr (a0 = x10, s0 = x8)
/// beq  a0, x0, +28            ; skip 7 insns (28 bytes) if null
/// ld   a1, len_off(s0)        ; mapped_len (a1 = x11)
/// addi a7, x0, 215            ; SYS_munmap (Linux asm-generic/riscv64, a7 = x17)
/// ecall
/// sd   x0, base_off(s0)       ; poison base = 0
/// addi t0, x0, -4095          ; t0 = x5 = -4095
/// bltu a0, t0, +8             ; skip ebreak if unsigned a0 < -4095
/// ebreak                      ; deterministic trap on kernel -errno
/// ```
pub fn emit_rv64_munmap_epilogue(hdr_fp_off: i16) -> Result<Vec<u32>, String> {
    let base_off = hdr_fp_off + ARENA_HDR_OFF_BASE as i16;
    let len_off = hdr_fp_off + ARENA_HDR_OFF_MAPPED_LEN as i16;
    if !(-2048..=2047).contains(&base_off) || !(-2048..=2047).contains(&len_off) {
        return Err(format!("RV64 LD/SD offset out of [-2048, 2047]: {}", hdr_fp_off));
    }
    let i_type = |imm: i16, rs1: u32, funct3: u32, rd: u32, opcode: u32| -> u32 {
        (((imm as u32) & 0xFFF) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | opcode
    };
    let s_type = |imm: i16, rs2: u32, rs1: u32, funct3: u32, opcode: u32| -> u32 {
        let u = (imm as u32) & 0xFFF;
        ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | ((u & 0x1F) << 7) | opcode
    };
    let b_type = |imm: i16, rs2: u32, rs1: u32, funct3: u32, opcode: u32| -> u32 {
        let u = (imm as u32) & 0x1FFF;
        let b12 = (u >> 12) & 1;
        let b11 = (u >> 11) & 1;
        let b10_5 = (u >> 5) & 0x3F;
        let b4_1 = (u >> 1) & 0xF;
        (b12 << 31)
            | (b10_5 << 25)
            | (rs2 << 20)
            | (rs1 << 15)
            | (funct3 << 12)
            | (b4_1 << 8)
            | (b11 << 7)
            | opcode
    };

    let ld_a0 = i_type(base_off, 8, 3, 10, 0x03);
    let beq_skip = b_type(32, 0, 10, 0, 0x63);
    let ld_a1 = i_type(len_off, 8, 3, 11, 0x03);
    let addi_a7_215 = i_type(215, 0, 0, 17, 0x13);
    let ecall = 0x0000_0073u32;
    let sd_x0 = s_type(base_off, 0, 8, 3, 0x23);
    let addi_t0_m4095 = i_type(-4095 & 0xFFF, 0, 0, 5, 0x13);
    let bltu_ok = b_type(8, 5, 10, 6, 0x63);
    let ebreak = 0x0010_0073u32;

    Ok(vec![
        ld_a0,
        beq_skip,
        ld_a1,
        addi_a7_215,
        ecall,
        sd_x0,
        addi_t0_m4095,
        bltu_ok,
        ebreak,
    ])
}

/// Dispatches byte emission across all 3 Zroid target ISAs.
pub fn emit_munmap_epilogue_bytes(target: TargetAbi, hdr_fp_off: i32) -> Result<Vec<u8>, String> {
    match target {
        TargetAbi::X86_64SysV => Ok(emit_x86_64_munmap_epilogue(hdr_fp_off)),
        TargetAbi::AArch64Aapcs64 => {
            let words = emit_aarch64_munmap_epilogue(hdr_fp_off as i16)?;
            Ok(words.iter().flat_map(|w| w.to_le_bytes()).collect())
        }
        TargetAbi::RiscV64PsAbi => {
            let words = emit_rv64_munmap_epilogue(hdr_fp_off as i16)?;
            Ok(words.iter().flat_map(|w| w.to_le_bytes()).collect())
        }
    }
}
