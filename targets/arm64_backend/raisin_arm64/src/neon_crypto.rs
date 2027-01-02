// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Shared Compact ARM64 Runtime Helper Kernels (`ARM-002`):
//! - 128-bit NEON `eq_mask_u8` (universal ARMv8.0-A)
//! - Hardware ARMv8 Crypto (`AESE`/`AESMC`, `PMULL`/`PMULL2`, `SHA256H`/`SHA256H2`/`SHA256SU0`/`SHA256SU1`,
//!   `CRC32CX`/`CRC32X`) STRICTLY gated behind runtime `AT_HWCAP` bits in `.bss[16]` under `--cpu dispatch`,
//!   with constant-time ARMv8.0-A scalar fallback (`0-SIGILL` on MikroTik Cortex-A53 / Cortex-A72!).
//! - Emitted ONCE per module ONLY when referenced (keeps static `raisin-pi` `<= 256 KiB` & FFI `.o` tiny!).

use raisin_core::codegen_common::{
    ArmCpuFeatures, ARM64_HWCAP_AES, ARM64_HWCAP_CRC32, ARM64_HWCAP_PMULL, ARM64_HWCAP_SHA2,
};
use crate::asm_arm64::{A64Cond, A64Reg, Arm64Asm};

/// Bitflags tracking which runtime helper subroutines a compiled module actually invokes.
#[derive(Debug, Default, Clone, Copy)]
pub struct UsedHelpers {
    pub memcopy: bool,
    pub crc32c: bool,
    pub crc32_ieee: bool,
    pub eq_mask_u8: bool,
    pub sha256: bool,
    pub chacha20: bool,
    pub poly1305: bool,
    pub aead_chacha: bool,
    pub aes_round: bool,
    pub aes_keygen: bool,
    pub ghash_mul: bool,
}

/// Resolved labels for emitted module-level runtime helpers.
#[derive(Debug, Default, Clone)]
pub struct HelperLabels {
    pub memcopy: Option<usize>,
    pub crc32c: Option<usize>,
    pub crc32_ieee: Option<usize>,
    pub eq_mask_u8: Option<usize>,
    pub sha256: Option<usize>,
    pub chacha20: Option<usize>,
    pub poly1305: Option<usize>,
    pub aead_chacha: Option<usize>,
    pub aes_round: Option<usize>,
    pub aes_keygen: Option<usize>,
    pub ghash_mul: Option<usize>,
}

/// Standard FIPS-197 AES S-Box (256 bytes) for `.rodata`.
pub const AES_SBOX: [u8; 256] = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
];

/// Standard FIPS 180-4 SHA-256 K256 round constants (64 x u32 LE = 256 bytes).
pub const SHA256_K: [u32; 64] = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
];

/// Emit runtime `AT_HWCAP` test from `.bss[16]`; branches to `fallback_lbl` if `(hwcap & mask) != mask`.
fn emit_hwcap_branch_if_missing(asm: &mut Arm64Asm, mask: u64, fallback_lbl: usize) {
    asm.adrp_add_bss(A64Reg::X16, 16);
    asm.ldr_uoff(A64Reg::X16, A64Reg::X16, 0, 3);
    asm.mov_imm64(A64Reg::X17, mask);
    asm.and_rr(A64Reg::X16, A64Reg::X16, A64Reg::X17, true);
    asm.cmp_rr(A64Reg::X16, A64Reg::X17, true);
    asm.b_cond(A64Cond::Ne, fallback_lbl);
}

/// Allocate helper labels ahead of function lowering so functions can emit direct `BL`.
pub fn allocate_helper_labels(asm: &mut Arm64Asm, used: &UsedHelpers) -> HelperLabels {
    let mut h = HelperLabels::default();
    if used.memcopy { h.memcopy = Some(asm.new_label()); }
    if used.crc32c { h.crc32c = Some(asm.new_label()); }
    if used.crc32_ieee { h.crc32_ieee = Some(asm.new_label()); }
    if used.eq_mask_u8 { h.eq_mask_u8 = Some(asm.new_label()); }
    if used.sha256 { h.sha256 = Some(asm.new_label()); }
    if used.chacha20 || used.aead_chacha { h.chacha20 = Some(asm.new_label()); }
    if used.poly1305 || used.aead_chacha { h.poly1305 = Some(asm.new_label()); }
    if used.aead_chacha { h.aead_chacha = Some(asm.new_label()); }
    if used.aes_round { h.aes_round = Some(asm.new_label()); }
    if used.aes_keygen { h.aes_keygen = Some(asm.new_label()); }
    if used.ghash_mul { h.ghash_mul = Some(asm.new_label()); }
    h
}

/// Emit all referenced runtime helper subroutines into `.text`.
pub fn emit_all_used_helpers(
    asm: &mut Arm64Asm,
    labels: &HelperLabels,
    features: ArmCpuFeatures,
    eqmask_ro_id: Option<u32>,
) {
    if let Some(lbl) = labels.memcopy {
        emit_helper_memcopy(asm, lbl);
    }
    if let Some(lbl) = labels.crc32c {
        emit_helper_crc32(asm, lbl, false, features);
    }
    if let Some(lbl) = labels.crc32_ieee {
        emit_helper_crc32(asm, lbl, true, features);
    }
    if let Some(lbl) = labels.eq_mask_u8 {
        emit_helper_eq_mask_u8(asm, lbl, eqmask_ro_id.unwrap());
    }
    if let Some(lbl) = labels.sha256 {
        emit_helper_sha256(asm, lbl, features);
    }
    if let Some(lbl) = labels.chacha20 {
        emit_helper_chacha20(asm, lbl);
    }
    if let Some(lbl) = labels.poly1305 {
        emit_helper_poly1305(asm, lbl);
    }
    if let Some(lbl) = labels.aead_chacha {
        emit_helper_aead_chacha(asm, lbl, labels.chacha20.unwrap(), labels.poly1305.unwrap());
    }
    if let Some(lbl) = labels.aes_round {
        emit_helper_aes_round(asm, lbl, features);
    }
    if let Some(lbl) = labels.aes_keygen {
        emit_helper_aes_keygen(asm, lbl);
    }
    if let Some(lbl) = labels.ghash_mul {
        emit_helper_ghash_mul(asm, lbl, features);
    }
}

/// `__rsn_memcopy(x0=dst, x1=src, x2=len) -> x0=len`: overlap-safe memmove using 8B + 1B loops.
fn emit_helper_memcopy(asm: &mut Arm64Asm, lbl: usize) {
    asm.bind_label(lbl);
    let done = asm.new_label();
    let bwd = asm.new_label();
    let fwd_8 = asm.new_label();
    let fwd_1 = asm.new_label();
    let bwd_1 = asm.new_label();

    asm.mov_rr(A64Reg::X9, A64Reg::X2); // save orig len
    asm.cbz(A64Reg::X2, done, true);
    asm.cmp_rr(A64Reg::X0, A64Reg::X1, true);
    asm.b_cond(A64Cond::Eq, done);
    asm.b_cond(A64Cond::Hi, bwd);

    // Forward copy: 8B loop then 1B tail
    asm.bind_label(fwd_8);
    asm.cmp_imm12(A64Reg::X2, 8, true);
    asm.b_cond(A64Cond::Cc, fwd_1);
    asm.ldr_uoff(A64Reg::X10, A64Reg::X1, 0, 3);
    asm.str_uoff(A64Reg::X10, A64Reg::X0, 0, 3);
    asm.add_imm12(A64Reg::X1, A64Reg::X1, 8, false, true);
    asm.add_imm12(A64Reg::X0, A64Reg::X0, 8, false, true);
    asm.sub_imm12(A64Reg::X2, A64Reg::X2, 8, false, true);
    asm.b(fwd_8);

    asm.bind_label(fwd_1);
    asm.cbz(A64Reg::X2, done, true);
    asm.ldr_uoff(A64Reg::X10, A64Reg::X1, 0, 0);
    asm.str_uoff(A64Reg::X10, A64Reg::X0, 0, 0);
    asm.add_imm12(A64Reg::X1, A64Reg::X1, 1, false, true);
    asm.add_imm12(A64Reg::X0, A64Reg::X0, 1, false, true);
    asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
    asm.b(fwd_1);

    // Backward copy (safe when dst > src and ranges overlap)
    asm.bind_label(bwd);
    asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X2, true);
    asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X2, true);
    asm.bind_label(bwd_1);
    asm.cbz(A64Reg::X2, done, true);
    asm.sub_imm12(A64Reg::X0, A64Reg::X0, 1, false, true);
    asm.sub_imm12(A64Reg::X1, A64Reg::X1, 1, false, true);
    asm.ldr_uoff(A64Reg::X10, A64Reg::X1, 0, 0);
    asm.str_uoff(A64Reg::X10, A64Reg::X0, 0, 0);
    asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
    asm.b(bwd_1);

    asm.bind_label(done);
    asm.mov_rr(A64Reg::X0, A64Reg::X9);
    asm.ret();
}

/// `__rsn_crc32{c,ieee}(x0=seed, x1=ptr, x2=len) -> w0=crc`:
/// Hardware `crc32cx`/`crc32x` gated by `AT_HWCAP` `HWCAP_CRC32 (1<<7)` + ARMv8.0-A scalar fallback!
fn emit_helper_crc32(asm: &mut Arm64Asm, lbl: usize, is_ieee: bool, features: ArmCpuFeatures) {
    asm.bind_label(lbl);
    asm.mov_rr32(A64Reg::X0, A64Reg::X0);
    let done = asm.new_label();
    let sw_lbl = asm.new_label();

    if features.dispatch {
        emit_hwcap_branch_if_missing(asm, ARM64_HWCAP_CRC32, sw_lbl);
    }
    if features.crc32 || features.dispatch {
        let lp8 = asm.new_label();
        let lp1 = asm.new_label();
        asm.bind_label(lp8);
        asm.cmp_imm12(A64Reg::X2, 8, true);
        asm.b_cond(A64Cond::Cc, lp1);
        asm.ldr_uoff(A64Reg::X9, A64Reg::X1, 0, 3);
        if is_ieee {
            asm.crc32x(A64Reg::X0, A64Reg::X0, A64Reg::X9);
        } else {
            asm.crc32cx(A64Reg::X0, A64Reg::X0, A64Reg::X9);
        }
        asm.add_imm12(A64Reg::X1, A64Reg::X1, 8, false, true);
        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 8, false, true);
        asm.b(lp8);

        asm.bind_label(lp1);
        asm.cbz(A64Reg::X2, done, true);
        asm.ldr_uoff(A64Reg::X9, A64Reg::X1, 0, 0);
        if is_ieee {
            asm.crc32b(A64Reg::X0, A64Reg::X0, A64Reg::X9);
        } else {
            asm.crc32cb(A64Reg::X0, A64Reg::X0, A64Reg::X9);
        }
        asm.add_imm12(A64Reg::X1, A64Reg::X1, 1, false, true);
        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
        asm.b(lp1);
    }

    if !features.crc32 || features.dispatch {
        asm.bind_label(sw_lbl);
        let poly: u64 = if is_ieee { 0xEDB8_8320 } else { 0x82F6_3B78 };
        asm.mov_imm64(A64Reg::X10, poly);
        asm.mov_imm64(A64Reg::X11, 1);
        let lp_b = asm.new_label();
        let lp_bit = asm.new_label();
        asm.bind_label(lp_b);
        asm.cbz(A64Reg::X2, done, true);
        asm.ldr_uoff(A64Reg::X9, A64Reg::X1, 0, 0);
        asm.eor_rr(A64Reg::X0, A64Reg::X0, A64Reg::X9, false);
        asm.mov_imm64(A64Reg::X12, 8);
        asm.bind_label(lp_bit);
        asm.and_rr(A64Reg::X13, A64Reg::X0, A64Reg::X11, false);
        asm.neg_rr(A64Reg::X13, A64Reg::X13, false);
        asm.and_rr(A64Reg::X13, A64Reg::X13, A64Reg::X10, false);
        asm.lsr_imm(A64Reg::X0, A64Reg::X0, 1, false);
        asm.eor_rr(A64Reg::X0, A64Reg::X0, A64Reg::X13, false);
        asm.sub_imm12(A64Reg::X12, A64Reg::X12, 1, false, true);
        asm.cbnz(A64Reg::X12, lp_bit, true);
        asm.add_imm12(A64Reg::X1, A64Reg::X1, 1, false, true);
        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
        asm.b(lp_b);
    }

    asm.bind_label(done);
    asm.ret();
}

/// `__rsn_eq_mask_u8(x0=ptr64, x1=needle) -> x0=u64_mask`:
/// 128-bit NEON parallel 64-byte equality bitmask (mandatory in ALL ARMv8.0-A CPUs, 0-SIGILL!).
/// `rodata[eqmask_ro_id]` holds 16-byte bit-weight mask `[1,2,4,8,16,32,64,128, 1,2,4,8,16,32,64,128]`.
fn emit_helper_eq_mask_u8(asm: &mut Arm64Asm, lbl: usize, eqmask_ro_id: u32) {
    asm.bind_label(lbl);
    asm.adrp_add_rodata(A64Reg::X9, eqmask_ro_id, 0);
    asm.ldr_q(5, A64Reg::X9, 0); // v5 = [1,2,4,8,16,32,64,128, 1,2,4,8,16,32,64,128]
    asm.dup_16b_gpr(0, A64Reg::X1); // v0 = 16x needle
    asm.ldr_q(1, A64Reg::X0, 0);
    asm.ldr_q(2, A64Reg::X0, 16);
    asm.ldr_q(3, A64Reg::X0, 32);
    asm.ldr_q(4, A64Reg::X0, 48);
    asm.cmeq_16b(1, 1, 0);
    asm.cmeq_16b(2, 2, 0);
    asm.cmeq_16b(3, 3, 0);
    asm.cmeq_16b(4, 4, 0);
    asm.and_16b(1, 1, 5);
    asm.and_16b(2, 2, 5);
    asm.and_16b(3, 3, 5);
    asm.and_16b(4, 4, 5);
    // 3x pairwise `addp` collapses 4x16=64 byte masks into ONE 64-bit integer in v1.d[0]!
    asm.addp_16b(1, 1, 2);
    asm.addp_16b(3, 3, 4);
    asm.addp_16b(1, 1, 3);
    asm.addp_16b(1, 1, 1);
    asm.umov_x_d(A64Reg::X0, 1, 0);
    asm.ret();
}

/// `__rsn_sha256(x0=st_u32x8, x1=data, x2=blocks, x3=k256_ptr) -> x0=blocks`:
/// ARMv8 Crypto (`SHA256H`/`SHA256H2`/`SHA256SU0`/`SHA256SU1`) gated by `HWCAP_SHA2 (1<<6)`
/// + compact ARMv8.0-A scalar FIPS 180-4 fallback!
fn emit_helper_sha256(asm: &mut Arm64Asm, lbl: usize, features: ArmCpuFeatures) {
    asm.bind_label(lbl);
    // Prologue saving FP/LR + callee-saved x19..x24 (64B) + 320B scratch = 384B (16B aligned)
    asm.stp_pre(A64Reg::X29, A64Reg::X30, A64Reg::Sp, -16);
    asm.mov_rr(A64Reg::X29, A64Reg::Sp);
    asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 384, false, true);
    asm.stp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 320);
    asm.stp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 336);
    asm.stp_signed(A64Reg::X23, A64Reg::X24, A64Reg::Sp, 352);
    asm.mov_rr(A64Reg::X19, A64Reg::X2); // orig_blocks

    let done = asm.new_label();
    let sw_lbl = asm.new_label();
    asm.cbz(A64Reg::X2, done, true);

    if features.dispatch {
        emit_hwcap_branch_if_missing(asm, ARM64_HWCAP_SHA2, sw_lbl);
    }
    if features.sha2 || features.dispatch {
        // ARMv8 Crypto SHA-256 multi-block compression (`v0 = [A,B,C,D]`, `v1 = [E,F,G,H]`)
        asm.ldr_q(0, A64Reg::X0, 0);
        asm.ldr_q(1, A64Reg::X0, 16);
        let blk_lp = asm.new_label();
        asm.bind_label(blk_lp);
        asm.ldr_q(4, A64Reg::X1, 0);
        asm.ldr_q(5, A64Reg::X1, 16);
        asm.ldr_q(6, A64Reg::X1, 32);
        asm.ldr_q(7, A64Reg::X1, 48);
        asm.rev32_16b(4, 4);
        asm.rev32_16b(5, 5);
        asm.rev32_16b(6, 6);
        asm.rev32_16b(7, 7);
        // Save H0, H1 in v2, v3 (use caller-saved v16, v17, v19 — NEVER callee-saved v8..v15!)
        asm.eor_16b(19, 19, 19);
        asm.add_4s(2, 0, 19);
        asm.add_4s(3, 1, 19);
        for q in 0..16usize {
            let m0 = (4 + (q & 3)) as u8;
            let m1 = (4 + ((q + 1) & 3)) as u8;
            let m2 = (4 + ((q + 2) & 3)) as u8;
            let m3 = (4 + ((q + 3) & 3)) as u8;
            asm.ldr_q(16, A64Reg::X3, (q as u32) * 16);
            asm.add_4s(16, 16, m0);
            asm.add_4s(17, 0, 19); // save old v0 before sha256h overwrites it
            asm.sha256h(0, 1, 16);
            asm.sha256h2(1, 17, 16);
            if q < 12 {
                asm.sha256su0(m0, m1);
                asm.sha256su1(m0, m2, m3);
            }
        }
        asm.add_4s(0, 0, 2);
        asm.add_4s(1, 1, 3);
        asm.add_imm12(A64Reg::X1, A64Reg::X1, 64, false, true);
        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
        asm.cbnz(A64Reg::X2, blk_lp, true);
        asm.str_q(0, A64Reg::X0, 0);
        asm.str_q(1, A64Reg::X0, 16);
        asm.b(done);
    }

    if !features.sha2 || features.dispatch {
        asm.bind_label(sw_lbl);
        // Compact baseline ARMv8.0-A scalar FIPS 180-4 loop: [sp+0..256] = W[64], [sp+256..288] = a..h
        let blk_lp = asm.new_label();
        let ld_lp = asm.new_label();
        let exp_lp = asm.new_label();
        let rnd_lp = asm.new_label();

        asm.bind_label(blk_lp);
        asm.mov_imm64(A64Reg::X9, 0);
        asm.bind_label(ld_lp);
        asm.ldr_reg(A64Reg::X10, A64Reg::X1, A64Reg::X9, 2, false);
        asm.rev32(A64Reg::X10, A64Reg::X10);
        asm.str_reg(A64Reg::X10, A64Reg::Sp, A64Reg::X9, 2, false);
        asm.add_imm12(A64Reg::X9, A64Reg::X9, 4, false, true);
        asm.cmp_imm12(A64Reg::X9, 64, true);
        asm.b_cond(A64Cond::Cc, ld_lp);

        asm.bind_label(exp_lp);
        asm.add_rr(A64Reg::X10, A64Reg::Sp, A64Reg::X9, true);
        asm.ldur(A64Reg::X11, A64Reg::X10, -60, 2); // W[i-15]
        asm.extr_ror_imm(A64Reg::X12, A64Reg::X11, 7, false);
        asm.extr_ror_imm(A64Reg::X13, A64Reg::X11, 18, false);
        asm.lsr_imm(A64Reg::X14, A64Reg::X11, 3, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X13, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, false); // s0

        asm.ldur(A64Reg::X11, A64Reg::X10, -8, 2); // W[i-2]
        asm.extr_ror_imm(A64Reg::X13, A64Reg::X11, 17, false);
        asm.extr_ror_imm(A64Reg::X14, A64Reg::X11, 19, false);
        asm.lsr_imm(A64Reg::X15, A64Reg::X11, 10, false);
        asm.eor_rr(A64Reg::X13, A64Reg::X13, A64Reg::X14, false);
        asm.eor_rr(A64Reg::X13, A64Reg::X13, A64Reg::X15, false); // s1

        asm.ldur(A64Reg::X14, A64Reg::X10, -64, 2); // W[i-16]
        asm.ldur(A64Reg::X15, A64Reg::X10, -28, 2); // W[i-7]
        asm.add_rr(A64Reg::X12, A64Reg::X12, A64Reg::X13, false);
        asm.add_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, false);
        asm.add_rr(A64Reg::X12, A64Reg::X12, A64Reg::X15, false);
        asm.str_uoff(A64Reg::X12, A64Reg::X10, 0, 2);
        asm.add_imm12(A64Reg::X9, A64Reg::X9, 4, false, true);
        asm.cmp_imm12(A64Reg::X9, 256, true);
        asm.b_cond(A64Cond::Cc, exp_lp);

        // Copy H[0..8] -> [sp+256..288]
        for k in 0..4u32 {
            asm.ldr_uoff(A64Reg::X10, A64Reg::X0, k * 8, 3);
            asm.str_uoff(A64Reg::X10, A64Reg::Sp, 256 + k * 8, 3);
        }

        // 64 rounds
        asm.mov_imm64(A64Reg::X9, 0);
        asm.bind_label(rnd_lp);
        asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 272, 2); // e
        asm.extr_ror_imm(A64Reg::X11, A64Reg::X10, 6, false);
        asm.extr_ror_imm(A64Reg::X12, A64Reg::X10, 11, false);
        asm.extr_ror_imm(A64Reg::X13, A64Reg::X10, 25, false);
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, false);
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, false); // S1
        asm.ldr_uoff(A64Reg::X12, A64Reg::Sp, 276, 2); // f
        asm.ldr_uoff(A64Reg::X13, A64Reg::Sp, 280, 2); // g
        asm.and_rr(A64Reg::X14, A64Reg::X10, A64Reg::X12, false);
        asm.bic_rr(A64Reg::X15, A64Reg::X13, A64Reg::X10, false);
        asm.eor_rr(A64Reg::X14, A64Reg::X14, A64Reg::X15, false); // Ch
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, false);
        asm.ldr_uoff(A64Reg::X14, A64Reg::Sp, 284, 2); // h
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, false);
        asm.ldr_reg(A64Reg::X14, A64Reg::X3, A64Reg::X9, 2, false); // K[i]
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, false);
        asm.ldr_reg(A64Reg::X14, A64Reg::Sp, A64Reg::X9, 2, false); // W[i]
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, false); // x11 = t1

        asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 256, 2); // a
        asm.extr_ror_imm(A64Reg::X12, A64Reg::X10, 2, false);
        asm.extr_ror_imm(A64Reg::X13, A64Reg::X10, 13, false);
        asm.extr_ror_imm(A64Reg::X14, A64Reg::X10, 22, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X13, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, false); // S0
        asm.ldr_uoff(A64Reg::X13, A64Reg::Sp, 260, 2); // b
        asm.ldr_uoff(A64Reg::X14, A64Reg::Sp, 264, 2); // c
        asm.eor_rr(A64Reg::X15, A64Reg::X13, A64Reg::X10, false);
        asm.eor_rr(A64Reg::X16, A64Reg::X14, A64Reg::X10, false);
        asm.and_rr(A64Reg::X15, A64Reg::X15, A64Reg::X16, false);
        asm.eor_rr(A64Reg::X15, A64Reg::X15, A64Reg::X10, false); // Maj
        asm.add_rr(A64Reg::X12, A64Reg::X12, A64Reg::X15, false); // x12 = t2

        // Shift state a..h
        asm.ldr_uoff(A64Reg::X15, A64Reg::Sp, 280, 2); asm.str_uoff(A64Reg::X15, A64Reg::Sp, 284, 2);
        asm.ldr_uoff(A64Reg::X15, A64Reg::Sp, 276, 2); asm.str_uoff(A64Reg::X15, A64Reg::Sp, 280, 2);
        asm.ldr_uoff(A64Reg::X15, A64Reg::Sp, 272, 2); asm.str_uoff(A64Reg::X15, A64Reg::Sp, 276, 2);
        asm.ldr_uoff(A64Reg::X15, A64Reg::Sp, 268, 2); asm.add_rr(A64Reg::X15, A64Reg::X15, A64Reg::X11, false); asm.str_uoff(A64Reg::X15, A64Reg::Sp, 272, 2);
        asm.str_uoff(A64Reg::X14, A64Reg::Sp, 268, 2);
        asm.str_uoff(A64Reg::X13, A64Reg::Sp, 264, 2);
        asm.str_uoff(A64Reg::X10, A64Reg::Sp, 260, 2);
        asm.add_rr(A64Reg::X15, A64Reg::X11, A64Reg::X12, false); asm.str_uoff(A64Reg::X15, A64Reg::Sp, 256, 2);

        asm.add_imm12(A64Reg::X9, A64Reg::X9, 4, false, true);
        asm.cmp_imm12(A64Reg::X9, 256, true);
        asm.b_cond(A64Cond::Cc, rnd_lp);

        for k in 0..8u32 {
            asm.ldr_uoff(A64Reg::X10, A64Reg::X0, k * 4, 2);
            asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, 256 + k * 4, 2);
            asm.add_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, false);
            asm.str_uoff(A64Reg::X10, A64Reg::X0, k * 4, 2);
        }
        asm.add_imm12(A64Reg::X1, A64Reg::X1, 64, false, true);
        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
        asm.cbnz(A64Reg::X2, blk_lp, true);
    }

    asm.bind_label(done);
    asm.mov_rr(A64Reg::X0, A64Reg::X19);
    asm.ldp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 320);
    asm.ldp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 336);
    asm.ldp_signed(A64Reg::X23, A64Reg::X24, A64Reg::Sp, 352);
    asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 384, false, true);
    asm.ldp_post(A64Reg::X29, A64Reg::X30, A64Reg::Sp, 16);
    asm.ret();
}

/// `__rsn_aes_round(x0=state16, x1=rkey16, x2=sbox256, x3=is_last) -> x0=16`:
/// Hardware ARMv8 Crypto `AESE`+`AESMC` gated behind `HWCAP_AES (1<<3)` + scalar S-box fallback!
fn emit_helper_aes_round(asm: &mut Arm64Asm, lbl: usize, features: ArmCpuFeatures) {
    asm.bind_label(lbl);
    let sw_lbl = asm.new_label();
    let done = asm.new_label();

    if features.dispatch {
        emit_hwcap_branch_if_missing(asm, ARM64_HWCAP_AES, sw_lbl);
    }
    if features.aes || features.dispatch {
        let skip_mc = asm.new_label();
        asm.ldr_q(0, A64Reg::X0, 0);
        asm.ldr_q(1, A64Reg::X1, 0);
        asm.eor_16b(2, 2, 2); // zero key for AESE so AESE(v0, 0) = ShiftRows(SubBytes(v0))!
        asm.aese(0, 2);
        asm.cbnz(A64Reg::X3, skip_mc, true);
        asm.aesmc(0, 0);
        asm.bind_label(skip_mc);
        asm.eor_16b(0, 0, 1); // AddRoundKey -> bit-exact with x86 AESENC / AESENCLAST!
        asm.str_q(0, A64Reg::X0, 0);
        asm.mov_imm64(A64Reg::X0, 16);
        asm.ret();
    }

    if !features.aes || features.dispatch {
        asm.bind_label(sw_lbl);
        asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
        const SHIFT_SRC: [u32; 16] = [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11];
        for (i, &si) in SHIFT_SRC.iter().enumerate() {
            asm.ldr_uoff(A64Reg::X9, A64Reg::X0, si, 0);
            asm.ldr_reg(A64Reg::X9, A64Reg::X2, A64Reg::X9, 0, false);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, i as u32, 0);
        }
        let do_mix = asm.new_label();
        asm.cbz(A64Reg::X3, do_mix, true);
        for i in 0..16u32 {
            asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, i, 0);
            asm.ldr_uoff(A64Reg::X10, A64Reg::X1, i, 0);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
            asm.str_uoff(A64Reg::X9, A64Reg::X0, i, 0);
        }
        asm.b(done);

        asm.bind_label(do_mix);
        asm.mov_imm64(A64Reg::X15, 0x1B);
        let emit_mix = |asm: &mut Arm64Asm, idx: u32, ra: A64Reg, rb: A64Reg, rx: A64Reg, ry: A64Reg, rz: A64Reg| {
            asm.eor_rr(A64Reg::X9, ra, rb, false);
            asm.lsr_imm(A64Reg::X10, A64Reg::X9, 7, false);
            asm.neg_rr(A64Reg::X10, A64Reg::X10, false);
            asm.and_rr(A64Reg::X10, A64Reg::X10, A64Reg::X15, false);
            asm.lsl_imm(A64Reg::X9, A64Reg::X9, 1, false);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, rx, false);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, ry, false);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, rz, false);
            asm.ldr_uoff(A64Reg::X10, A64Reg::X1, idx, 0);
            asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
            asm.str_uoff(A64Reg::X9, A64Reg::X0, idx, 0);
        };
        for c in 0..4u32 {
            let b = c * 4;
            asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, b, 0);
            asm.ldr_uoff(A64Reg::X12, A64Reg::Sp, b + 1, 0);
            asm.ldr_uoff(A64Reg::X13, A64Reg::Sp, b + 2, 0);
            asm.ldr_uoff(A64Reg::X14, A64Reg::Sp, b + 3, 0);
            emit_mix(asm, b,     A64Reg::X11, A64Reg::X12, A64Reg::X12, A64Reg::X13, A64Reg::X14);
            emit_mix(asm, b + 1, A64Reg::X12, A64Reg::X13, A64Reg::X11, A64Reg::X13, A64Reg::X14);
            emit_mix(asm, b + 2, A64Reg::X13, A64Reg::X14, A64Reg::X11, A64Reg::X12, A64Reg::X14);
            emit_mix(asm, b + 3, A64Reg::X14, A64Reg::X11, A64Reg::X11, A64Reg::X12, A64Reg::X13);
        }

        asm.bind_label(done);
        asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
        asm.mov_imm64(A64Reg::X0, 16);
        asm.ret();
    }
}

/// `__rsn_aes_keygen(x0=prev16, x1=out16, x2=rcon, x3=sbox256) -> x0=16`
fn emit_helper_aes_keygen(asm: &mut Arm64Asm, lbl: usize) {
    asm.bind_label(lbl);
    asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
    let rot_idx: [u32; 4] = [13, 14, 15, 12];
    for (j, &idx) in rot_idx.iter().enumerate() {
        asm.ldr_uoff(A64Reg::X9, A64Reg::X0, idx, 0);
        asm.ldr_reg(A64Reg::X9, A64Reg::X3, A64Reg::X9, 0, false);
        if j == 0 {
            asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X2, false);
        }
        asm.ldr_uoff(A64Reg::X10, A64Reg::X0, j as u32, 0);
        asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, j as u32, 0);
    }
    for i in 4..16u32 {
        asm.ldr_uoff(A64Reg::X9, A64Reg::X0, i, 0);
        asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, i - 4, 0);
        asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, i, 0);
    }
    asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
    asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 8, 3);
    asm.str_uoff(A64Reg::X9, A64Reg::X1, 0, 3);
    asm.str_uoff(A64Reg::X10, A64Reg::X1, 8, 3);
    asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
    asm.mov_imm64(A64Reg::X0, 16);
    asm.ret();
}

/// `__rsn_ghash_mul(x0=acc16, x1=h16) -> x0=16`:
/// Hardware `PMULL`/`PMULL2` gated behind `HWCAP_PMULL (1<<4)` + constant-time ARMv8.0-A scalar fallback!
fn emit_helper_ghash_mul(asm: &mut Arm64Asm, lbl: usize, features: ArmCpuFeatures) {
    asm.bind_label(lbl);
    let sw_lbl = asm.new_label();
    if features.dispatch {
        emit_hwcap_branch_if_missing(asm, ARM64_HWCAP_PMULL, sw_lbl);
    }
    if features.pmull || features.dispatch {
        // Hardware ARMv8 PMULL/PMULL2 GF(2^128) multiplication (exact NIST SP 800-38D bit-reflected)
        // Load BE acc & h -> byte-reverse to 128-bit reflected LE in v0, v1
        asm.ldr_uoff(A64Reg::X9, A64Reg::X0, 0, 3);
        asm.ldr_uoff(A64Reg::X10, A64Reg::X0, 8, 3);
        asm.rev64(A64Reg::X9, A64Reg::X9);   // X_hi
        asm.rev64(A64Reg::X10, A64Reg::X10); // X_lo
        asm.ins_d_x(0, 0, A64Reg::X10);
        asm.ins_d_x(0, 1, A64Reg::X9);

        asm.ldr_uoff(A64Reg::X11, A64Reg::X1, 0, 3);
        asm.ldr_uoff(A64Reg::X12, A64Reg::X1, 8, 3);
        asm.rev64(A64Reg::X11, A64Reg::X11); // Y_hi
        asm.rev64(A64Reg::X12, A64Reg::X12); // Y_lo
        asm.ins_d_x(1, 0, A64Reg::X12);
        asm.ins_d_x(1, 1, A64Reg::X11);

        // 4 carryless products via PMULL / PMULL2
        asm.pmull(2, 0, 1);  // v2 = lo = X_lo * Y_lo
        asm.pmull2(3, 0, 1); // v3 = hi = X_hi * Y_hi
        asm.ext_16b(4, 1, 1, 8); // v4 = [Y_lo, Y_hi]
        asm.pmull(5, 0, 4);  // v5 = X_lo * Y_hi
        asm.pmull2(6, 0, 4); // v6 = X_hi * Y_lo
        asm.eor_16b(5, 5, 6); // mid = m1 ^ m2

        // Extract 256-bit (h1:h0:l1:l0) into x9..x12, shift left by 1, and reduce mod g_rev
        asm.umov_x_d(A64Reg::X9, 2, 0);   // l0
        asm.umov_x_d(A64Reg::X10, 2, 1);  // l1
        asm.umov_x_d(A64Reg::X11, 3, 0);  // h0
        asm.umov_x_d(A64Reg::X12, 3, 1);  // h1
        asm.umov_x_d(A64Reg::X13, 5, 0);  // mid_lo
        asm.umov_x_d(A64Reg::X14, 5, 1);  // mid_hi
        asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X13, true);
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, true);

        // 256-bit << 1
        asm.lsr_imm(A64Reg::X13, A64Reg::X11, 63, true);
        asm.lsl_imm(A64Reg::X12, A64Reg::X12, 1, true);
        asm.orr_rr(A64Reg::X12, A64Reg::X12, A64Reg::X13, true);
        asm.lsr_imm(A64Reg::X13, A64Reg::X10, 63, true);
        asm.lsl_imm(A64Reg::X11, A64Reg::X11, 1, true);
        asm.orr_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, true);
        asm.lsr_imm(A64Reg::X13, A64Reg::X9, 63, true);
        asm.lsl_imm(A64Reg::X10, A64Reg::X10, 1, true);
        asm.orr_rr(A64Reg::X10, A64Reg::X10, A64Reg::X13, true);
        asm.lsl_imm(A64Reg::X9, A64Reg::X9, 1, true);

        // 2-step PMULL reduction with C = 0xC200_0000_0000_0000
        asm.mov_imm64(A64Reg::X15, 0xC200_0000_0000_0000);
        asm.ins_d_x(7, 0, A64Reg::X15);
        asm.ins_d_x(4, 0, A64Reg::X9);
        asm.pmull(4, 4, 7); // A = l0 * C
        asm.umov_x_d(A64Reg::X13, 4, 0); // A_lo
        asm.umov_x_d(A64Reg::X14, 4, 1); // A_hi
        asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X13, true); // l1' = l1 ^ A_lo
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, true); // h0 ^= A_hi
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X9, true);  // h0' = h0 ^ l0

        asm.ins_d_x(4, 0, A64Reg::X10);
        asm.pmull(4, 4, 7); // B = l1' * C
        asm.umov_x_d(A64Reg::X13, 4, 0); // B_lo
        asm.umov_x_d(A64Reg::X14, 4, 1); // B_hi
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, true); // h0''
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, true);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X10, true); // h1''

        asm.rev64(A64Reg::X12, A64Reg::X12);
        asm.rev64(A64Reg::X11, A64Reg::X11);
        asm.str_uoff(A64Reg::X12, A64Reg::X0, 0, 3);
        asm.str_uoff(A64Reg::X11, A64Reg::X0, 8, 3);
        asm.mov_imm64(A64Reg::X0, 16);
        asm.ret();
    }

    if !features.pmull || features.dispatch {
        asm.bind_label(sw_lbl);
        // Constant-time ARMv8.0-A scalar GF(2^128) GHASH (0 PMULL, 0 secret branches!)
        asm.mov_imm64(A64Reg::X9, 0);  // z_hi
        asm.mov_imm64(A64Reg::X10, 0); // z_lo
        asm.ldr_uoff(A64Reg::X11, A64Reg::X1, 0, 3);
        asm.rev64(A64Reg::X11, A64Reg::X11); // v_hi
        asm.ldr_uoff(A64Reg::X12, A64Reg::X1, 8, 3);
        asm.rev64(A64Reg::X12, A64Reg::X12); // v_lo
        asm.mov_imm64(A64Reg::X13, 0xE100_0000_0000_0000);
        asm.mov_imm64(A64Reg::X14, 0); // byte idx 0..16
        asm.mov_imm64(A64Reg::X3, 1);

        let outer = asm.new_label();
        let inner = asm.new_label();
        asm.bind_label(outer);
        asm.ldr_reg(A64Reg::X15, A64Reg::X0, A64Reg::X14, 0, false);
        asm.mov_imm64(A64Reg::X2, 8);

        asm.bind_label(inner);
        asm.lsr_imm(A64Reg::X16, A64Reg::X15, 7, true);
        asm.and_rr(A64Reg::X16, A64Reg::X16, A64Reg::X3, true);
        asm.neg_rr(A64Reg::X16, A64Reg::X16, true); // mask = 0 or -1
        asm.lsl_imm(A64Reg::X15, A64Reg::X15, 1, true);
        asm.and_rr(A64Reg::X17, A64Reg::X11, A64Reg::X16, true);
        asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X17, true);
        asm.and_rr(A64Reg::X17, A64Reg::X12, A64Reg::X16, true);
        asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X17, true);

        asm.and_rr(A64Reg::X16, A64Reg::X12, A64Reg::X3, true);
        asm.neg_rr(A64Reg::X16, A64Reg::X16, true); // lsb_mask
        asm.lsl_imm(A64Reg::X17, A64Reg::X11, 63, true);
        asm.lsr_imm(A64Reg::X12, A64Reg::X12, 1, true);
        asm.orr_rr(A64Reg::X12, A64Reg::X12, A64Reg::X17, true);
        asm.lsr_imm(A64Reg::X11, A64Reg::X11, 1, true);
        asm.and_rr(A64Reg::X16, A64Reg::X16, A64Reg::X13, true);
        asm.eor_rr(A64Reg::X11, A64Reg::X11, A64Reg::X16, true);

        asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
        asm.cbnz(A64Reg::X2, inner, true);
        asm.add_imm12(A64Reg::X14, A64Reg::X14, 1, false, true);
        asm.cmp_imm12(A64Reg::X14, 16, true);
        asm.b_cond(A64Cond::Cc, outer);

        asm.rev64(A64Reg::X9, A64Reg::X9);
        asm.rev64(A64Reg::X10, A64Reg::X10);
        asm.str_uoff(A64Reg::X9, A64Reg::X0, 0, 3);
        asm.str_uoff(A64Reg::X10, A64Reg::X0, 8, 3);
        asm.mov_imm64(A64Reg::X0, 16);
        asm.ret();
    }
}

/// `__rsn_chacha20(x0=key, x1=nonce, x2=ctr, x3=inp, x4=out, x5=len) -> x0=orig_len`
fn emit_helper_chacha20(asm: &mut Arm64Asm, lbl: usize) {
    asm.bind_label(lbl);
    asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 144, false, true);
    asm.str_uoff(A64Reg::X5, A64Reg::Sp, 128, 3); // orig_len
    let done = asm.new_label();
    asm.cbz(A64Reg::X5, done, true);

    // Init state [sp+0..64]: "expand 32-byte k"
    asm.mov_imm64(A64Reg::X9, 0x3320646E_61707865);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
    asm.mov_imm64(A64Reg::X9, 0x6B206574_79622D32);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 8, 3);
    for k in 0..4u32 {
        asm.ldr_uoff(A64Reg::X9, A64Reg::X0, k * 8, 3);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 16 + k * 8, 3);
    }
    asm.str_uoff(A64Reg::X2, A64Reg::Sp, 48, 2);
    for k in 0..3u32 {
        asm.ldr_uoff(A64Reg::X9, A64Reg::X1, k * 4, 2);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 52 + k * 4, 2);
    }

    let emit_qr = |asm: &mut Arm64Asm, a: u32, b: u32, c: u32, d: u32| {
        let (oa, ob, oc, od) = (64 + a * 4, 64 + b * 4, 64 + c * 4, 64 + d * 4);
        asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, oa, 2);
        asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, ob, 2);
        asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, oc, 2);
        asm.ldr_uoff(A64Reg::X12, A64Reg::Sp, od, 2);
        asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X9, false);
        asm.extr_ror_imm(A64Reg::X12, A64Reg::X12, 16, false);
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, false);
        asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, false);
        asm.extr_ror_imm(A64Reg::X10, A64Reg::X10, 20, false); // rol 12 = ror 20
        asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
        asm.eor_rr(A64Reg::X12, A64Reg::X12, A64Reg::X9, false);
        asm.extr_ror_imm(A64Reg::X12, A64Reg::X12, 24, false); // rol 8 = ror 24
        asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, false);
        asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, false);
        asm.extr_ror_imm(A64Reg::X10, A64Reg::X10, 25, false); // rol 7 = ror 25
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, oa, 2);
        asm.str_uoff(A64Reg::X10, A64Reg::Sp, ob, 2);
        asm.str_uoff(A64Reg::X11, A64Reg::Sp, oc, 2);
        asm.str_uoff(A64Reg::X12, A64Reg::Sp, od, 2);
    };

    let blk_lp = asm.new_label();
    let dr_lp = asm.new_label();
    let take_ok = asm.new_label();
    let xor_lp = asm.new_label();
    asm.bind_label(blk_lp);
    for k in 0..8u32 {
        asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, k * 8, 3);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 64 + k * 8, 3);
    }
    asm.mov_imm64(A64Reg::X13, 10);
    asm.bind_label(dr_lp);
    emit_qr(asm, 0, 4, 8, 12); emit_qr(asm, 1, 5, 9, 13); emit_qr(asm, 2, 6, 10, 14); emit_qr(asm, 3, 7, 11, 15);
    emit_qr(asm, 0, 5, 10, 15); emit_qr(asm, 1, 6, 11, 12); emit_qr(asm, 2, 7, 8, 13); emit_qr(asm, 3, 4, 9, 14);
    asm.sub_imm12(A64Reg::X13, A64Reg::X13, 1, false, true);
    asm.cbnz(A64Reg::X13, dr_lp, true);

    for k in 0..16u32 {
        asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 64 + k * 4, 2);
        asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, k * 4, 2);
        asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 64 + k * 4, 2);
    }

    asm.mov_rr(A64Reg::X14, A64Reg::X5);
    asm.cmp_imm12(A64Reg::X14, 64, true);
    asm.b_cond(A64Cond::Ls, take_ok);
    asm.mov_imm64(A64Reg::X14, 64);
    asm.bind_label(take_ok);

    asm.add_imm12(A64Reg::X15, A64Reg::Sp, 64, false, true);
    asm.mov_imm64(A64Reg::X16, 0);
    asm.bind_label(xor_lp);
    asm.ldr_reg(A64Reg::X9, A64Reg::X3, A64Reg::X16, 0, false);
    asm.ldr_reg(A64Reg::X10, A64Reg::X15, A64Reg::X16, 0, false);
    asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, false);
    asm.str_reg(A64Reg::X9, A64Reg::X4, A64Reg::X16, 0, false);
    asm.add_imm12(A64Reg::X16, A64Reg::X16, 1, false, true);
    asm.cmp_rr(A64Reg::X16, A64Reg::X14, true);
    asm.b_cond(A64Cond::Cc, xor_lp);

    asm.add_rr(A64Reg::X3, A64Reg::X3, A64Reg::X14, true);
    asm.add_rr(A64Reg::X4, A64Reg::X4, A64Reg::X14, true);
    asm.sub_rr(A64Reg::X5, A64Reg::X5, A64Reg::X14, true);
    asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 48, 2);
    asm.add_imm12(A64Reg::X9, A64Reg::X9, 1, false, false);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48, 2);
    asm.cbnz(A64Reg::X5, blk_lp, true);

    asm.bind_label(done);
    asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 128, 3);
    asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 144, false, true);
    asm.ret();
}

/// `__rsn_poly1305(x0=st40, x1=data, x2=blocks, x3=hibit) -> x0=orig_blocks`:
/// Exact radix-2^64 (`h0, h1, h2`) RFC 8439 Poly1305 using A64 `MUL`/`UMULH`/`ADDS`/`ADCS`.
fn emit_helper_poly1305(asm: &mut Arm64Asm, lbl: usize) {
    asm.bind_label(lbl);
    asm.stp_pre(A64Reg::X29, A64Reg::X30, A64Reg::Sp, -16);
    asm.mov_rr(A64Reg::X29, A64Reg::Sp);
    asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
    asm.stp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 0);
    asm.stp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 16);
    asm.stp_signed(A64Reg::X23, A64Reg::X24, A64Reg::Sp, 32);
    asm.mov_rr(A64Reg::X24, A64Reg::X2); // orig_blocks

    let done = asm.new_label();
    asm.cbz(A64Reg::X2, done, true);

    // Clamp r0 (x19), r1 (x20), s1 = r1 + (r1 >> 2) (x21)
    asm.ldr_uoff(A64Reg::X19, A64Reg::X0, 24, 3);
    asm.mov_imm64(A64Reg::X9, 0x0ffffffc_0fffffff);
    asm.and_rr(A64Reg::X19, A64Reg::X19, A64Reg::X9, true);
    asm.ldr_uoff(A64Reg::X20, A64Reg::X0, 32, 3);
    asm.mov_imm64(A64Reg::X9, 0x0ffffffc_0ffffffc);
    asm.and_rr(A64Reg::X20, A64Reg::X20, A64Reg::X9, true);
    asm.lsr_imm(A64Reg::X21, A64Reg::X20, 2, true);
    asm.add_rr(A64Reg::X21, A64Reg::X21, A64Reg::X20, true);

    // Load (h0=x4, h1=x5, h2=x6)
    asm.ldr_uoff(A64Reg::X4, A64Reg::X0, 0, 3);
    asm.ldr_uoff(A64Reg::X5, A64Reg::X0, 8, 3);
    asm.ldr_uoff(A64Reg::X6, A64Reg::X0, 16, 3);
    asm.mov_imm64(A64Reg::X22, 3);
    asm.mov_imm64(A64Reg::X23, 5);

    let blk_lp = asm.new_label();
    asm.bind_label(blk_lp);
    // h += m | (hibit << 128)
    asm.ldr_uoff(A64Reg::X9, A64Reg::X1, 0, 3);
    asm.ldr_uoff(A64Reg::X10, A64Reg::X1, 8, 3);
    asm.adds_rr(A64Reg::X4, A64Reg::X4, A64Reg::X9, true);
    asm.adcs_rr(A64Reg::X5, A64Reg::X5, A64Reg::X10, true);
    asm.adc_rr(A64Reg::X6, A64Reg::X6, A64Reg::X3, true);

    // d0 = h0*r0 + h1*s1 (128-bit in x9:x10)
    asm.mul(A64Reg::X9, A64Reg::X4, A64Reg::X19, true);
    asm.umulh(A64Reg::X10, A64Reg::X4, A64Reg::X19);
    asm.mul(A64Reg::X11, A64Reg::X5, A64Reg::X21, true);
    asm.umulh(A64Reg::X12, A64Reg::X5, A64Reg::X21);
    asm.adds_rr(A64Reg::X9, A64Reg::X9, A64Reg::X11, true);
    asm.adc_rr(A64Reg::X10, A64Reg::X10, A64Reg::X12, true);

    // d1 = h0*r1 + h1*r0 + h2*s1 + carry(d0_hi) (128-bit in x11:x12)
    asm.mul(A64Reg::X11, A64Reg::X4, A64Reg::X20, true);
    asm.umulh(A64Reg::X12, A64Reg::X4, A64Reg::X20);
    asm.mul(A64Reg::X13, A64Reg::X5, A64Reg::X19, true);
    asm.umulh(A64Reg::X14, A64Reg::X5, A64Reg::X19);
    asm.adds_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, true);
    asm.adc_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, true);
    asm.mul(A64Reg::X13, A64Reg::X6, A64Reg::X21, true);
    asm.umulh(A64Reg::X14, A64Reg::X6, A64Reg::X21);
    asm.adds_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, true);
    asm.adc_rr(A64Reg::X12, A64Reg::X12, A64Reg::X14, true);
    asm.adds_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
    asm.mov_imm64(A64Reg::X15, 0);
    asm.adc_rr(A64Reg::X12, A64Reg::X12, A64Reg::X15, true);

    // d2 = h2*r0 + carry(d1_hi)
    asm.mul(A64Reg::X13, A64Reg::X6, A64Reg::X19, true);
    asm.add_rr(A64Reg::X13, A64Reg::X13, A64Reg::X12, true);

    // Partial reduce mod 2^130 - 5: c = d2 >> 2; h2 = d2 & 3; h += c * 5
    asm.lsr_imm(A64Reg::X14, A64Reg::X13, 2, true);
    asm.and_rr(A64Reg::X6, A64Reg::X13, A64Reg::X22, true);
    asm.mul(A64Reg::X16, A64Reg::X14, A64Reg::X23, true);
    asm.umulh(A64Reg::X17, A64Reg::X14, A64Reg::X23);
    asm.adds_rr(A64Reg::X4, A64Reg::X9, A64Reg::X16, true);
    asm.adcs_rr(A64Reg::X5, A64Reg::X11, A64Reg::X17, true);
    asm.adc_rr(A64Reg::X6, A64Reg::X6, A64Reg::X15, true);

    asm.add_imm12(A64Reg::X1, A64Reg::X1, 16, false, true);
    asm.sub_imm12(A64Reg::X2, A64Reg::X2, 1, false, true);
    asm.cbnz(A64Reg::X2, blk_lp, true);

    asm.str_uoff(A64Reg::X4, A64Reg::X0, 0, 3);
    asm.str_uoff(A64Reg::X5, A64Reg::X0, 8, 3);
    asm.str_uoff(A64Reg::X6, A64Reg::X0, 16, 3);

    asm.bind_label(done);
    asm.mov_rr(A64Reg::X0, A64Reg::X24);
    asm.ldp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 0);
    asm.ldp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 16);
    asm.ldp_signed(A64Reg::X23, A64Reg::X24, A64Reg::Sp, 32);
    asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
    asm.ldp_post(A64Reg::X29, A64Reg::X30, A64Reg::Sp, 16);
    asm.ret();
}

/// `__rsn_aead_chacha(x0=args_ptr[8], x1=is_open) -> x0`:
/// `args_ptr`: `[0]=key, [8]=nonce, [16]=aad, [24]=aad_len, [32]=inp, [40]=len, [48]=out, [56]=tag`.
/// Constant-time RFC 8439 AEAD_CHACHA20_POLY1305 seal (returns `len`) & open (returns `1` valid / `0` invalid, in-place safe!).
fn emit_helper_aead_chacha(asm: &mut Arm64Asm, lbl: usize, chacha_lbl: usize, poly_lbl: usize) {
    asm.bind_label(lbl);
    asm.stp_pre(A64Reg::X29, A64Reg::X30, A64Reg::Sp, -16);
    asm.mov_rr(A64Reg::X29, A64Reg::Sp);
    // [sp+0..64]=otk64, [sp+64..112]=poly_st48, [sp+112..128]=pad16, [sp+128..160]=saved x19..x22
    asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 160, false, true);
    asm.stp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 128);
    asm.stp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 144);
    asm.mov_rr(A64Reg::X19, A64Reg::X0); // args_ptr
    asm.mov_rr(A64Reg::X20, A64Reg::X1); // is_open

    // 1. Zero otk[0..64] and generate block 0 -> otk[0..64]
    asm.mov_imm64(A64Reg::X9, 0);
    for k in 0..8u32 { asm.str_uoff(A64Reg::X9, A64Reg::Sp, k * 8, 3); }
    asm.ldr_uoff(A64Reg::X0, A64Reg::X19, 0, 3);
    asm.ldr_uoff(A64Reg::X1, A64Reg::X19, 8, 3);
    asm.mov_imm64(A64Reg::X2, 0);
    asm.mov_rr(A64Reg::X3, A64Reg::Sp);
    asm.mov_rr(A64Reg::X4, A64Reg::Sp);
    asm.mov_imm64(A64Reg::X5, 64);
    asm.bl(chacha_lbl);

    // 2. If seal (`is_open == 0`), encrypt inp -> out at ctr=1 before MAC
    let skip_seal_enc = asm.new_label();
    asm.cbnz(A64Reg::X20, skip_seal_enc, true);
    asm.ldr_uoff(A64Reg::X0, A64Reg::X19, 0, 3);
    asm.ldr_uoff(A64Reg::X1, A64Reg::X19, 8, 3);
    asm.mov_imm64(A64Reg::X2, 1);
    asm.ldr_uoff(A64Reg::X3, A64Reg::X19, 32, 3);
    asm.ldr_uoff(A64Reg::X4, A64Reg::X19, 48, 3);
    asm.ldr_uoff(A64Reg::X5, A64Reg::X19, 40, 3);
    asm.bl(chacha_lbl);
    asm.bind_label(skip_seal_enc);

    // 3. Init poly_st[0..40]: h=(0,0,0), r=otk[0..16]
    asm.mov_imm64(A64Reg::X9, 0);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 64, 3);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 72, 3);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 80, 3);
    asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
    asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 8, 3);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 88, 3);
    asm.str_uoff(A64Reg::X10, A64Reg::Sp, 96, 3);

    // Helper closure: feed (x21=ptr, x22=len) into Poly1305 with zero-padding to 16B
    let emit_poly_feed = |asm: &mut Arm64Asm| {
        let skip_full = asm.new_label();
        let skip_tail = asm.new_label();
        let copy_lp = asm.new_label();
        asm.lsr_imm(A64Reg::X2, A64Reg::X22, 4, true);
        asm.cbz(A64Reg::X2, skip_full, true);
        asm.add_imm12(A64Reg::X0, A64Reg::Sp, 64, false, true);
        asm.mov_rr(A64Reg::X1, A64Reg::X21);
        asm.mov_imm64(A64Reg::X3, 1);
        asm.bl(poly_lbl);
        asm.bind_label(skip_full);

        asm.mov_imm64(A64Reg::X9, 15);
        asm.and_rr(A64Reg::X10, A64Reg::X22, A64Reg::X9, true);
        asm.cbz(A64Reg::X10, skip_tail, true);
        asm.mov_imm64(A64Reg::X9, 0);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 112, 3);
        asm.str_uoff(A64Reg::X9, A64Reg::Sp, 120, 3);
        asm.sub_rr(A64Reg::X11, A64Reg::X22, A64Reg::X10, true);
        asm.add_rr(A64Reg::X11, A64Reg::X21, A64Reg::X11, true); // tail src ptr
        asm.add_imm12(A64Reg::X12, A64Reg::Sp, 112, false, true);
        asm.mov_imm64(A64Reg::X13, 0);
        asm.bind_label(copy_lp);
        asm.ldr_reg(A64Reg::X14, A64Reg::X11, A64Reg::X13, 0, false);
        asm.str_reg(A64Reg::X14, A64Reg::X12, A64Reg::X13, 0, false);
        asm.add_imm12(A64Reg::X13, A64Reg::X13, 1, false, true);
        asm.cmp_rr(A64Reg::X13, A64Reg::X10, true);
        asm.b_cond(A64Cond::Cc, copy_lp);

        asm.add_imm12(A64Reg::X0, A64Reg::Sp, 64, false, true);
        asm.add_imm12(A64Reg::X1, A64Reg::Sp, 112, false, true);
        asm.mov_imm64(A64Reg::X2, 1);
        asm.mov_imm64(A64Reg::X3, 1);
        asm.bl(poly_lbl);
        asm.bind_label(skip_tail);
    };

    // Feed AAD
    asm.ldr_uoff(A64Reg::X21, A64Reg::X19, 16, 3);
    asm.ldr_uoff(A64Reg::X22, A64Reg::X19, 24, 3);
    emit_poly_feed(asm);

    // Feed CT (`out` if seal, `inp` if open)
    asm.ldr_uoff(A64Reg::X9, A64Reg::X19, 48, 3); // out
    asm.ldr_uoff(A64Reg::X10, A64Reg::X19, 32, 3); // inp
    asm.cmp_imm12(A64Reg::X20, 0, true);
    asm.csel(A64Reg::X21, A64Reg::X9, A64Reg::X10, A64Cond::Eq, true);
    asm.ldr_uoff(A64Reg::X22, A64Reg::X19, 40, 3);
    emit_poly_feed(asm);

    // Feed [le64(aad_len), le64(len)]
    asm.ldr_uoff(A64Reg::X9, A64Reg::X19, 24, 3);
    asm.ldr_uoff(A64Reg::X10, A64Reg::X19, 40, 3);
    asm.str_uoff(A64Reg::X9, A64Reg::Sp, 112, 3);
    asm.str_uoff(A64Reg::X10, A64Reg::Sp, 120, 3);
    asm.add_imm12(A64Reg::X0, A64Reg::Sp, 64, false, true);
    asm.add_imm12(A64Reg::X1, A64Reg::Sp, 112, false, true);
    asm.mov_imm64(A64Reg::X2, 1);
    asm.mov_imm64(A64Reg::X3, 1);
    asm.bl(poly_lbl);

    // Finalize Poly1305: full mod (2^130 - 5) + pad otk[16..32] -> (x9=t0, x10=t1)
    asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 64, 3);  // h0
    asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 72, 3); // h1
    asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, 80, 3); // h2
    asm.lsr_imm(A64Reg::X12, A64Reg::X11, 2, true);
    asm.mov_imm64(A64Reg::X13, 3);
    asm.and_rr(A64Reg::X11, A64Reg::X11, A64Reg::X13, true);
    asm.mov_imm64(A64Reg::X13, 5);
    asm.mul(A64Reg::X12, A64Reg::X12, A64Reg::X13, true);
    asm.mov_imm64(A64Reg::X14, 0);
    asm.adds_rr(A64Reg::X9, A64Reg::X9, A64Reg::X12, true);
    asm.adcs_rr(A64Reg::X10, A64Reg::X10, A64Reg::X14, true);
    asm.adc_rr(A64Reg::X11, A64Reg::X11, A64Reg::X14, true);

    // g = h + 5; if g >= 2^130 (g2 >= 4) select g else h
    asm.adds_rr(A64Reg::X12, A64Reg::X9, A64Reg::X13, true);
    asm.adcs_rr(A64Reg::X13, A64Reg::X10, A64Reg::X14, true);
    asm.adc_rr(A64Reg::X15, A64Reg::X11, A64Reg::X14, true);
    asm.cmp_imm12(A64Reg::X15, 4, true);
    asm.csel(A64Reg::X9, A64Reg::X12, A64Reg::X9, A64Cond::Cs, true);
    asm.csel(A64Reg::X10, A64Reg::X13, A64Reg::X10, A64Cond::Cs, true);

    // Add s = otk[16..32] mod 2^128
    asm.ldr_uoff(A64Reg::X12, A64Reg::Sp, 16, 3);
    asm.ldr_uoff(A64Reg::X13, A64Reg::Sp, 24, 3);
    asm.adds_rr(A64Reg::X9, A64Reg::X9, A64Reg::X12, true);
    asm.adc_rr(A64Reg::X10, A64Reg::X10, A64Reg::X13, true);

    let do_open = asm.new_label();
    let ret_lbl = asm.new_label();
    asm.ldr_uoff(A64Reg::X11, A64Reg::X19, 56, 3); // tag_ptr
    asm.cbnz(A64Reg::X20, do_open, true);

    // Seal: store tag, return len
    asm.str_uoff(A64Reg::X9, A64Reg::X11, 0, 3);
    asm.str_uoff(A64Reg::X10, A64Reg::X11, 8, 3);
    asm.ldr_uoff(A64Reg::X0, A64Reg::X19, 40, 3);
    asm.b(ret_lbl);

    // Open: constant-time compare tag; ONLY decrypt if exact match!
    asm.bind_label(do_open);
    asm.ldr_uoff(A64Reg::X12, A64Reg::X11, 0, 3);
    asm.ldr_uoff(A64Reg::X13, A64Reg::X11, 8, 3);
    asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X12, true);
    asm.eor_rr(A64Reg::X10, A64Reg::X10, A64Reg::X13, true);
    asm.orr_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
    let bad_tag = asm.new_label();
    asm.cbnz(A64Reg::X9, bad_tag, true);
    asm.ldr_uoff(A64Reg::X0, A64Reg::X19, 0, 3);
    asm.ldr_uoff(A64Reg::X1, A64Reg::X19, 8, 3);
    asm.mov_imm64(A64Reg::X2, 1);
    asm.ldr_uoff(A64Reg::X3, A64Reg::X19, 32, 3);
    asm.ldr_uoff(A64Reg::X4, A64Reg::X19, 48, 3);
    asm.ldr_uoff(A64Reg::X5, A64Reg::X19, 40, 3);
    asm.bl(chacha_lbl);
    asm.mov_imm64(A64Reg::X0, 1);
    asm.b(ret_lbl);

    asm.bind_label(bad_tag);
    asm.mov_imm64(A64Reg::X0, 0);

    asm.bind_label(ret_lbl);
    asm.ldp_signed(A64Reg::X19, A64Reg::X20, A64Reg::Sp, 128);
    asm.ldp_signed(A64Reg::X21, A64Reg::X22, A64Reg::Sp, 144);
    asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 160, false, true);
    asm.ldp_post(A64Reg::X29, A64Reg::X30, A64Reg::Sp, 16);
    asm.ret();
}
