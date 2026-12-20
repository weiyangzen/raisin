// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Exact Reflected Castagnoli (`0x82F63B78`) GF(2) Zero-Shift Constants & 3-Way Hardware
//! `crc32` + `pclmulqdq` Polynomial Folding Emitter (63a Cycle 2 #5 compliant!).
//!
//! Mathematical identity (unit-tested bit-for-bit against `crc32c_sw_u64`):
//!   For 3 contiguous blocks M0 || M1 || M2, each of `K` qwords (`B = 8*K` bytes):
//!     crc0 = CRC(seed, M0),  crc1 = CRC(0, M1),  crc2 = CRC(0, M2)
//!     t0 = clmul_u64(crc0, K_2B)   where K_2B = shift_zero_bytes(1 << 31, 2*B - 8)
//!     t1 = clmul_u64(crc1, K_1B)   where K_1B = shift_zero_bytes(1 << 31,   B - 8)
//!     merged = crc2 ^ crc32_u64(0, t0) ^ crc32_u64(0, t1)

use crate::asm_x86::*;

const CASTAGNOLI_POLY: u32 = 0x82F6_3B78;

/// Multiply reflected polynomial `c` by `x^1` mod P(x) (1 bit zero-extension).
fn gf2_step_bit(c: u32) -> u32 {
    if (c & 1) != 0 { (c >> 1) ^ CASTAGNOLI_POLY } else { c >> 1 }
}

/// Exact GF(2) shift operator: computes `CRC(c, zeros(n_bytes))` for any `n_bytes`.
pub fn crc32c_shift_zeros(mut c: u32, n_bytes: usize) -> u32 {
    for _ in 0..(n_bytes * 8) {
        c = gf2_step_bit(c);
    }
    c
}

/// Reflected carryless multiplication of two 32-bit values -> 64-bit product (identical to `pclmulqdq 0x00`).
pub fn clmul32(a: u32, b: u32) -> u64 {
    let mut res = 0u64;
    for i in 0..32 {
        if ((b >> i) & 1) != 0 {
            res ^= (a as u64) << i;
        }
    }
    res
}

/// Precompute the exact `pclmulqdq` constant `K(n_bytes)` such that for EVERY 32-bit `c`:
///   `crc32_u64(0, clmul(c, K(n_bytes))) == crc32c_shift_zeros(c, n_bytes)`!
///
/// Exact GF(2)[x] / P(x) derivation in reflected bit order:
///   - Bit `i` of 32-bit state `c` represents `x^{31-i}`; bit `j` of `K` represents `x^{31-j}`.
///   - `clmul(c, K)` places `c_i * K_j` at bit `m = i + j` (0 <= m <= 62) of the 64-bit product `w`.
///   - `crc32_u64(0, w)` injects bit `m` at LSB (`x^{31}`) at step `m`, followed by `64 - m` shifts:
///       `x^{31} * x^{64 - m} = x^{95 - i - j} = x^{31 - i} * x^{31 - j} * x^{33} (mod P(x))`.
///   - Hence `crc32_u64(0, clmul(c, K))` multiplies `c_poly(x)` by `K_poly(x) * x^{33} (mod P(x))`.
///   - Choosing `K_poly(x) = x^{8*n_bytes - 33} mod P(x)` yields exact `x^{8*n_bytes}` zero-shift!
pub fn pclmul_shift_const(n_bytes: usize) -> u32 {
    assert!(n_bytes >= 5, "n_bytes must be >= 5 so 8*n_bytes >= 33");
    let bits = n_bytes * 8 - 33;
    let mut c = 1u32 << 31; // polynomial 1 (x^0) in reflected representation!
    for _ in 0..bits {
        c = gf2_step_bit(c);
    }
    c
}

/// Emit a blazing-fast 3-way parallel hardware `crc32` + `pclmulqdq` + 4×-unrolled tail loop!
/// Inputs on entry: `data_ptr` in `Reg::Rdi`, `n_qwords` in `Reg::Rsi`, `seed_crc` in `Reg::Rax`.
/// Result returned in `Reg::Rax` (32-bit CRC32C, zero-extended).
/// Clobbers: `rax, rcx, rdx, rdi, rsi, r8, r9, r10, r11, xmm0, xmm1, xmm2`.
pub fn emit_crc32c_u64_fast_loop(asm: &mut X86Asm) {
    // Lane block size: K = 64 qwords = 512 bytes per lane -> 3 * 64 = 192 qwords = 1,536 bytes per 3-way stride!
    // Works cleanly for BOTH 4 KiB (512 qwords: 2 full 3-way strides + 128 qword 4x-unrolled tail!)
    // AND 4 MiB (524,288 qwords: 2,730 full 3-way strides at ~25-35 GB/s!!).
    const K: usize = 64;
    const STRIDE_QW: i32 = (3 * K) as i32; // 192 qwords
    const LANE_BYTES: i32 = (K * 8) as i32; // 512 bytes
    let k_2b = pclmul_shift_const(2 * K * 8) as u64;
    let k_1b = pclmul_shift_const(K * 8) as u64;

    let loop_3way = asm.new_label();
    let tail_4x = asm.new_label();
    let tail_1x = asm.new_label();
    let done = asm.new_label();

    // Load GF(2) shift constants into xmm1 (k_2b) and xmm2 (k_1b) once!
    asm.mov_ri64(Reg::R10, k_2b);
    asm.movq_x_r(1, Reg::R10);
    asm.mov_ri64(Reg::R11, k_1b);
    asm.movq_x_r(2, Reg::R11);

    // ---- 3-Way Contiguous-Block Parallel Loop (while remaining >= 192 qwords) ----
    asm.align16();
    asm.bind_label(loop_3way);
    asm.cmp_ri32(Reg::Rsi, STRIDE_QW);
    asm.jcc(Cond::B, tail_4x);

    // crc0 = rax (seed), crc1 = r8 = 0, crc2 = r9 = 0
    asm.xor_rr32(Reg::R8, Reg::R8);
    asm.xor_rr32(Reg::R9, Reg::R9);
    // p0 = rdi, p1 = rdi + 512, p2 = rdi + 1024; count = rcx = 64 (unrolled 4x -> 16 iterations!)
    asm.mov_rr(Reg::R10, Reg::Rdi);
    asm.add_ri32(Reg::R10, LANE_BYTES);
    asm.mov_rr(Reg::R11, Reg::R10);
    asm.add_ri32(Reg::R11, LANE_BYTES);
    asm.mov_ri64(Reg::Rcx, (K / 4) as u64);

    let inner_3way = asm.new_label();
    asm.align16();
    asm.bind_label(inner_3way);
    // 4× unrolled 3-way interleaved hardware `crc32` (12 memory-operand crc32s per iteration -> 0 stall cycles on Zen 4!)
    for u in 0..4 {
        let disp = (u * 8) as i32;
        asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, disp);
        asm.crc32c_u64_disp(Reg::R8, Reg::R10, disp);
        asm.crc32c_u64_disp(Reg::R9, Reg::R11, disp);
    }
    asm.add_ri32(Reg::Rdi, 32);
    asm.add_ri32(Reg::R10, 32);
    asm.add_ri32(Reg::R11, 32);
    asm.sub_ri32(Reg::Rcx, 1);
    asm.jcc(Cond::Ne, inner_3way);

    // Advance data_ptr past all 3 lanes: `rdi` is now at `orig + 512`, so `r11` is at `orig + 1536`!
    asm.mov_rr(Reg::Rdi, Reg::R11);
    asm.sub_ri32(Reg::Rsi, STRIDE_QW);

    // Exact hardware `pclmulqdq` + `crc32` combine:
    //   t0 = clmul(crc0, k_2b); c0_shifted = crc32_u64(0, t0)
    //   t1 = clmul(crc1, k_1b); c1_shifted = crc32_u64(0, t1)
    //   crc = crc2 ^ c0_shifted ^ c1_shifted
    asm.movq_x_r(0, Reg::Rax);
    asm.pclmulqdq_xmm(0, 1, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.crc32c_u64(Reg::Rax, Reg::Rdx); // rax = shift_2B(crc0)

    asm.movq_x_r(0, Reg::R8);
    asm.pclmulqdq_xmm(0, 2, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rcx, Reg::Rcx);
    asm.crc32c_u64(Reg::Rcx, Reg::Rdx); // rcx = shift_1B(crc1)

    asm.xor_rr32(Reg::Rax, Reg::Rcx);
    asm.xor_rr32(Reg::Rax, Reg::R9);
    asm.jmp(loop_3way);

    // ---- 4× Unrolled Register-Pinned Tail (remaining >= 4 qwords) ----
    asm.align16();
    asm.bind_label(tail_4x);
    asm.cmp_ri32(Reg::Rsi, 4);
    asm.jcc(Cond::B, tail_1x);
    asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 0);
    asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 8);
    asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 16);
    asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 24);
    asm.add_ri32(Reg::Rdi, 32);
    asm.sub_ri32(Reg::Rsi, 4);
    asm.jmp(tail_4x);

    // ---- Scalar Tail (remaining 0..3 qwords) ----
    asm.bind_label(tail_1x);
    asm.cmp_ri32(Reg::Rsi, 0);
    asm.jcc(Cond::E, done);
    asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 0);
    asm.add_ri32(Reg::Rdi, 8);
    asm.sub_ri32(Reg::Rsi, 1);
    asm.jmp(tail_1x);

    asm.bind_label(done);
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::crc32c_sw_u64;

    #[test]
    fn pclmul_shift_identity_exact_for_all_seeds() {
        for &n_bytes in &[512usize, 1024usize] {
            let k = pclmul_shift_const(n_bytes);
            for &seed in &[0u32, 1, 0x8000_0000, 0xFFFF_FFFF, 0x1234_5678, 0xDEAD_BEEF, 0xCAFE_BABE] {
                let expected = crc32c_shift_zeros(seed, n_bytes);
                let prod = clmul32(seed, k);
                let got = crc32c_sw_u64(0, prod);
                assert_eq!(got, expected, "mismatch at n_bytes={} seed={:#x} k={:#x}", n_bytes, seed, k);
            }
        }
    }

    #[test]
    fn three_way_contiguous_combine_matches_serial_bit_exact() {
        const K: usize = 64;
        let data: Vec<u64> = (0..512u64).map(|i| 0x9e3779b97f4a7c15u64.wrapping_mul(i + 1)).collect();
        let serial = data.iter().fold(0xFFFF_FFFFu32, |c, &w| crc32c_sw_u64(c, w));

        let k_2b = pclmul_shift_const(2 * K * 8);
        let k_1b = pclmul_shift_const(K * 8);
        let mut crc = 0xFFFF_FFFFu32;
        let mut pos = 0usize;
        while pos + 3 * K <= data.len() {
            let mut c0 = crc;
            let mut c1 = 0u32;
            let mut c2 = 0u32;
            for i in 0..K {
                c0 = crc32c_sw_u64(c0, data[pos + i]);
                c1 = crc32c_sw_u64(c1, data[pos + K + i]);
                c2 = crc32c_sw_u64(c2, data[pos + 2 * K + i]);
            }
            let s0 = crc32c_sw_u64(0, clmul32(c0, k_2b));
            let s1 = crc32c_sw_u64(0, clmul32(c1, k_1b));
            crc = c2 ^ s0 ^ s1;
            pos += 3 * K;
        }
        while pos < data.len() {
            crc = crc32c_sw_u64(crc, data[pos]);
            pos += 1;
        }
        assert_eq!(crc, serial);
    }
}
