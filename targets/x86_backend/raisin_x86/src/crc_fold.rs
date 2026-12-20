// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Exact Reflected Castagnoli (`0x82F63B78`) GF(2) Zero-Shift Constants & Hardware CRC32C Emitters:
//! 1. AVX-512 `vpclmulqdq` 4×64-byte (256 B/iter) ZMM Parallel Polynomial Folding (`CpuTarget::Avx512`)
//! 2. 4-Way Large-Chunk (`K = 1024` qwords = 32 KiB/stride) Hardware `crc32` + `pclmulqdq` Folding
//! 3. 3-Way Contiguous-Block (`K = 64` qwords = 1,536 B/stride) Hardware `crc32` + `pclmulqdq` Folding
//! 4. 4×-Unrolled + 1× Hardware `crc32` Tail (`0..191` qwords)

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

/// Reflected carryless multiplication of two 64-bit values -> 128-bit `(lo, hi)` (identical to `vpclmulqdq`).
pub fn clmul64(a: u64, b: u64) -> (u64, u64) {
    let mut lo = 0u64;
    let mut hi = 0u64;
    for i in 0..64 {
        if ((b >> i) & 1) != 0 {
            if i == 0 {
                lo ^= a;
            } else {
                lo ^= a << i;
                hi ^= a >> (64 - i);
            }
        }
    }
    (lo, hi)
}

/// Precompute the exact `pclmulqdq` / `vpclmulqdq` constant `K(n_bytes)` such that:
/// - For 32-bit CRC state `c`: `crc32_u64(0, clmul32(c, K(n))) == crc32c_shift_zeros(c, n)`
/// - For 64-bit word `w` folded into a 128-bit lane whose end is `n` bytes past the end of `w`:
///   `CRC(0, clmul64(w, K(n))) == CRC(0, w || zeros(n))`!
///
/// Derivation in reflected bit order (`x^{31-i}` for 32b / `x^{63-i}` for 64b):
///   `Poly(clmul64(w, K)) = W(x) * K(x) * x^{33} (mod P(x))`.
///   Choosing `K(x) = x^{8*n_bytes - 33} mod P(x)` yields exact `x^{8*n_bytes}` zero-shift!
pub fn pclmul_shift_const(n_bytes: usize) -> u32 {
    assert!(n_bytes >= 5, "n_bytes must be >= 5 so 8*n_bytes >= 33");
    let bits = n_bytes * 8 - 33;
    let mut c = 1u32 << 31; // polynomial 1 (x^0) in reflected representation
    for _ in 0..bits {
        c = gf2_step_bit(c);
    }
    c
}

/// Emit the optimal hardware CRC32C loop for `cpu`:
/// - `CpuTarget::Avx512`: 4×64B ZMM `vpclmulqdq` parallel folding (256 B/iter, `>= 64` qwords)
///   followed by 3-way `K=64` + 4× tail + 1× tail.
/// - `CpuTarget::Avx2 | CpuTarget::Scalar`: 4-way `K=1024` qwords (32 KiB/stride) hardware `crc32` +
///   `pclmulqdq` folding (`>= 4096` qwords) followed by 3-way `K=64` + 4× tail + 1× tail.
///
/// Inputs on entry: `data_ptr` in `Reg::Rdi`, `n_qwords` in `Reg::Rsi`, `seed_crc` in `Reg::Rax`.
/// Result returned in `Reg::Rax` (32-bit CRC32C, zero-extended).
/// Preserves callee-saved registers (`rbx, rbp, r12..r15, rsp`).
/// Clobbers: `rax, rcx, rdx, rdi, rsi, r8, r9, r10, r11, xmm0..xmm3` (and `zmm0..zmm12` on `Avx512`).
pub fn emit_crc32c_u64_fast_loop(asm: &mut X86Asm, cpu: CpuTarget) {
    if cpu == CpuTarget::Avx512 {
        emit_avx512_vpclmul_256b_fast_path(asm);
    } else {
        emit_4way_k1024_crc_fast_path(asm);
    }
    emit_3way_k64_and_tails(asm);
}

/// AVX-512 4×64-byte (`256 B/iter` = 32 qwords/iter) `vpclmulqdq` parallel folding fast path!
/// Activates whenever `n_qwords >= 64` (`>= 512` bytes), leaving `< 32` qwords for scalar/4x tail.
fn emit_avx512_vpclmul_256b_fast_path(asm: &mut X86Asm) {
    let skip_avx512 = asm.new_label();
    asm.cmp_ri32(Reg::Rsi, 64); // need at least 2 * 256B = 64 qwords (initial 256B + >=1 fold iter)
    asm.jcc(Cond::B, skip_avx512);

    // Reserve 96 bytes on stack (16-byte aligned; `[rsp + 0..64)` for final 64B extract,
    // `[rsp + 64..80)` for `(K_lo, K_hi)` 128-bit broadcast scratch).
    asm.sub_ri32(Reg::Rsp, 96);

    // Load first 256 bytes into zmm0..zmm3 and XOR 32-bit seed `eax` into low 32 bits of zmm0!
    asm.vmovdqu64_load_disp_zmm(0, Reg::Rdi, 0);
    asm.vmovdqu64_load_disp_zmm(1, Reg::Rdi, 64);
    asm.vmovdqu64_load_disp_zmm(2, Reg::Rdi, 128);
    asm.vmovdqu64_load_disp_zmm(3, Reg::Rdi, 192);
    // Zero-extend eax to 64-bit, store 64 bytes `[eax, 0, 0, ...]`? Faster: use `movd xmm4, eax`
    // (zeroes upper 480 bits of zmm4!) -> `vpxorq zmm0, zmm0, zmm4`!
    // Wait: SSE `movd` leaves upper YMM/ZMM bits untouched; instead write `[rsp+0..64] = 0` + `[rsp+0] = eax`,
    // or `vpxorq zmm4, zmm4, zmm4` then `movd xmm4` (Wait: legacy `movd` does NOT zero upper ZMM bits!).
    // Safest 100%-EVEX way: zero `[rsp..rsp+64]` via `vpxorq zmm4,zmm4,zmm4; vmovdqu64 [rsp], zmm4`,
    // store 32-bit `eax` at `[rsp]`, reload `zmm4`, `vpxorq zmm0, zmm0, zmm4`! (Runs ONCE per call!)
    asm.vpxorq_zmm(4, 4, 4);
    asm.vmovdqu64_store_disp_zmm(Reg::Rsp, 0, 4);
    asm.mov_rr32(Reg::Rax, Reg::Rax); // zero-extend 32-bit seed in rax
    asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
    asm.vmovdqu64_load_disp_zmm(4, Reg::Rsp, 0);
    asm.vpxorq_zmm(0, 0, 4);

    asm.add_ri32(Reg::Rdi, 256);
    asm.sub_ri32(Reg::Rsi, 32);

    // Broadcast S=256 constants `(K_lo = K(264), K_hi = K(256))` into `zmm12`!
    let k256_lo = pclmul_shift_const(256 + 8) as u64;
    let k256_hi = pclmul_shift_const(256) as u64;
    asm.mov_ri64(Reg::R10, k256_lo);
    asm.mov_ri64(Reg::R11, k256_hi);
    asm.mov_store64(Reg::Rsp, 64, Reg::R10);
    asm.mov_store64(Reg::Rsp, 72, Reg::R11);
    asm.vbroadcasti32x4_zmm(12, Reg::Rsp, 64);

    // Main 256 B/iter (32 qwords/iter) parallel folding loop while `rsi >= 32`!
    let fold_loop = asm.new_label();
    let fold_done = asm.new_label();
    asm.align16();
    asm.bind_label(fold_loop);
    asm.cmp_ri32(Reg::Rsi, 32);
    asm.jcc(Cond::B, fold_done);

    asm.vmovdqu64_load_disp_zmm(8, Reg::Rdi, 0);
    asm.vmovdqu64_load_disp_zmm(9, Reg::Rdi, 64);
    asm.vmovdqu64_load_disp_zmm(10, Reg::Rdi, 128);
    asm.vmovdqu64_load_disp_zmm(11, Reg::Rdi, 192);

    asm.vpclmulqdq_zmm(4, 0, 12, 0x00);
    asm.vpclmulqdq_zmm(0, 0, 12, 0x11);
    asm.vpclmulqdq_zmm(5, 1, 12, 0x00);
    asm.vpclmulqdq_zmm(1, 1, 12, 0x11);
    asm.vpclmulqdq_zmm(6, 2, 12, 0x00);
    asm.vpclmulqdq_zmm(2, 2, 12, 0x11);
    asm.vpclmulqdq_zmm(7, 3, 12, 0x00);
    asm.vpclmulqdq_zmm(3, 3, 12, 0x11);

    asm.vpxorq_zmm(0, 0, 4);
    asm.vpxorq_zmm(0, 0, 8);
    asm.vpxorq_zmm(1, 1, 5);
    asm.vpxorq_zmm(1, 1, 9);
    asm.vpxorq_zmm(2, 2, 6);
    asm.vpxorq_zmm(2, 2, 10);
    asm.vpxorq_zmm(3, 3, 7);
    asm.vpxorq_zmm(3, 3, 11);

    asm.add_ri32(Reg::Rdi, 256);
    asm.sub_ri32(Reg::Rsi, 32);
    asm.jmp(fold_loop);

    asm.bind_label(fold_done);

    // Fold 4 ZMMs (256B) -> 2 ZMMs (128B) using S = 128 (`K(136), K(128)`):
    //   zmm2 ^= fold128(zmm0);  zmm3 ^= fold128(zmm1)
    let k128_lo = pclmul_shift_const(128 + 8) as u64;
    let k128_hi = pclmul_shift_const(128) as u64;
    asm.mov_ri64(Reg::R10, k128_lo);
    asm.mov_ri64(Reg::R11, k128_hi);
    asm.mov_store64(Reg::Rsp, 64, Reg::R10);
    asm.mov_store64(Reg::Rsp, 72, Reg::R11);
    asm.vbroadcasti32x4_zmm(12, Reg::Rsp, 64);

    asm.vpclmulqdq_zmm(4, 0, 12, 0x00);
    asm.vpclmulqdq_zmm(0, 0, 12, 0x11);
    asm.vpclmulqdq_zmm(5, 1, 12, 0x00);
    asm.vpclmulqdq_zmm(1, 1, 12, 0x11);
    asm.vpxorq_zmm(2, 2, 4);
    asm.vpxorq_zmm(2, 2, 0);
    asm.vpxorq_zmm(3, 3, 5);
    asm.vpxorq_zmm(3, 3, 1);

    // Fold 2 ZMMs (128B) -> 1 ZMM (64B) using S = 64 (`K(72), K(64)`):
    //   zmm3 ^= fold64(zmm2)
    let k64_lo = pclmul_shift_const(64 + 8) as u64;
    let k64_hi = pclmul_shift_const(64) as u64;
    asm.mov_ri64(Reg::R10, k64_lo);
    asm.mov_ri64(Reg::R11, k64_hi);
    asm.mov_store64(Reg::Rsp, 64, Reg::R10);
    asm.mov_store64(Reg::Rsp, 72, Reg::R11);
    asm.vbroadcasti32x4_zmm(12, Reg::Rsp, 64);

    asm.vpclmulqdq_zmm(4, 2, 12, 0x00);
    asm.vpclmulqdq_zmm(2, 2, 12, 0x11);
    asm.vpxorq_zmm(3, 3, 4);
    asm.vpxorq_zmm(3, 3, 2);

    // Reduce final 64 bytes (`zmm3`) via 8 hardware `crc32` qword instructions!
    asm.vmovdqu64_store_disp_zmm(Reg::Rsp, 0, 3);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    for q in 0..8 {
        asm.crc32c_u64_disp(Reg::Rax, Reg::Rsp, (q * 8) as i32);
    }

    asm.add_ri32(Reg::Rsp, 96);
    asm.bind_label(skip_avx512);
}

/// 4-way large-chunk (`K = 1024` qwords = 8 KiB/lane = 32 KiB/stride) hardware `crc32` + `pclmulqdq`
/// fast path for AVX2 / Scalar CPUs (e.g. EPYC 64C `50.55`): amortizes combine overhead 21× vs `K=64`!
fn emit_4way_k1024_crc_fast_path(asm: &mut X86Asm) {
    const K: usize = 1024;
    const STRIDE_QW: i32 = (4 * K) as i32; // 4096 qwords = 32 KiB
    const LANE_BYTES: i32 = (K * 8) as i32; // 8192 bytes
    let k_3b = pclmul_shift_const(3 * K * 8) as u64;
    let k_2b = pclmul_shift_const(2 * K * 8) as u64;
    let k_1b = pclmul_shift_const(K * 8) as u64;

    let skip_4way = asm.new_label();
    asm.cmp_ri32(Reg::Rsi, STRIDE_QW);
    asm.jcc(Cond::B, skip_4way);

    // Save callee-saved `rbx, r12, r13` (3 pushes + 8B pad = 32B -> keeps rsp 16B aligned)
    asm.sub_ri32(Reg::Rsp, 32);
    asm.mov_store64(Reg::Rsp, 0, Reg::Rbx);
    asm.mov_store64(Reg::Rsp, 8, Reg::R12);
    asm.mov_store64(Reg::Rsp, 16, Reg::R13);

    asm.mov_ri64(Reg::R10, k_3b);
    asm.movq_x_r(3, Reg::R10);
    asm.mov_ri64(Reg::R10, k_2b);
    asm.movq_x_r(1, Reg::R10);
    asm.mov_ri64(Reg::R11, k_1b);
    asm.movq_x_r(2, Reg::R11);

    let loop_4way = asm.new_label();
    let done_4way = asm.new_label();
    asm.align16();
    asm.bind_label(loop_4way);
    asm.cmp_ri32(Reg::Rsi, STRIDE_QW);
    asm.jcc(Cond::B, done_4way);

    // 4 independent CRC accumulators: rax (lane0), r8 (lane1), r9 (lane2), rbx (lane3)
    asm.xor_rr32(Reg::R8, Reg::R8);
    asm.xor_rr32(Reg::R9, Reg::R9);
    asm.xor_rr32(Reg::Rbx, Reg::Rbx);
    // 4 pointers: rdi (p0), r10 (p1), r11 (p2), r12 (p3)
    asm.mov_rr(Reg::R10, Reg::Rdi);
    asm.add_ri32(Reg::R10, LANE_BYTES);
    asm.mov_rr(Reg::R11, Reg::R10);
    asm.add_ri32(Reg::R11, LANE_BYTES);
    asm.mov_rr(Reg::R12, Reg::R11);
    asm.add_ri32(Reg::R12, LANE_BYTES);
    asm.mov_ri64(Reg::Rcx, (K / 4) as u64);

    let inner_4way = asm.new_label();
    asm.align16();
    asm.bind_label(inner_4way);
    for u in 0..4 {
        let disp = (u * 8) as i32;
        asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, disp);
        asm.crc32c_u64_disp(Reg::R8, Reg::R10, disp);
        asm.crc32c_u64_disp(Reg::R9, Reg::R11, disp);
        asm.crc32c_u64_disp(Reg::Rbx, Reg::R12, disp);
    }
    asm.add_ri32(Reg::Rdi, 32);
    asm.add_ri32(Reg::R10, 32);
    asm.add_ri32(Reg::R11, 32);
    asm.add_ri32(Reg::R12, 32);
    asm.sub_ri32(Reg::Rcx, 1);
    asm.jcc(Cond::Ne, inner_4way);

    // Advance data_ptr past all 4 lanes (`r12` is now at `orig + 4*LANE_BYTES`)
    asm.mov_rr(Reg::Rdi, Reg::R12);
    asm.sub_ri32(Reg::Rsi, STRIDE_QW);

    // Combine: merged = crc3 ^ shift_3B(crc0) ^ shift_2B(crc1) ^ shift_1B(crc2)
    asm.movq_x_r(0, Reg::Rax);
    asm.pclmulqdq_xmm(0, 3, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.crc32c_u64(Reg::Rax, Reg::Rdx); // shift_3B(crc0)

    asm.movq_x_r(0, Reg::R8);
    asm.pclmulqdq_xmm(0, 1, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rcx, Reg::Rcx);
    asm.crc32c_u64(Reg::Rcx, Reg::Rdx); // shift_2B(crc1)
    asm.xor_rr32(Reg::Rax, Reg::Rcx);

    asm.movq_x_r(0, Reg::R9);
    asm.pclmulqdq_xmm(0, 2, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::R13, Reg::R13);
    asm.crc32c_u64(Reg::R13, Reg::Rdx); // shift_1B(crc2)
    asm.xor_rr32(Reg::Rax, Reg::R13);
    asm.xor_rr32(Reg::Rax, Reg::Rbx);
    asm.jmp(loop_4way);

    asm.bind_label(done_4way);
    asm.mov_load64(Reg::Rbx, Reg::Rsp, 0);
    asm.mov_load64(Reg::R12, Reg::Rsp, 8);
    asm.mov_load64(Reg::R13, Reg::Rsp, 16);
    asm.add_ri32(Reg::Rsp, 32);
    asm.bind_label(skip_4way);
}

/// 3-way `K = 64` qwords (1,536 B/stride) + 4×-unrolled tail + 1× scalar tail.
fn emit_3way_k64_and_tails(asm: &mut X86Asm) {
    const K: usize = 64;
    const STRIDE_QW: i32 = (3 * K) as i32; // 192 qwords
    const LANE_BYTES: i32 = (K * 8) as i32; // 512 bytes
    let k_2b = pclmul_shift_const(2 * K * 8) as u64;
    let k_1b = pclmul_shift_const(K * 8) as u64;

    let loop_3way = asm.new_label();
    let tail_4x = asm.new_label();
    let tail_1x = asm.new_label();
    let done = asm.new_label();

    // Skip loading pclmul constants when remaining < 192 qwords (fast path after AVX-512 loop!)
    asm.cmp_ri32(Reg::Rsi, STRIDE_QW);
    asm.jcc(Cond::B, tail_4x);

    asm.mov_ri64(Reg::R10, k_2b);
    asm.movq_x_r(1, Reg::R10);
    asm.mov_ri64(Reg::R11, k_1b);
    asm.movq_x_r(2, Reg::R11);

    asm.align16();
    asm.bind_label(loop_3way);
    asm.cmp_ri32(Reg::Rsi, STRIDE_QW);
    asm.jcc(Cond::B, tail_4x);

    asm.xor_rr32(Reg::R8, Reg::R8);
    asm.xor_rr32(Reg::R9, Reg::R9);
    asm.mov_rr(Reg::R10, Reg::Rdi);
    asm.add_ri32(Reg::R10, LANE_BYTES);
    asm.mov_rr(Reg::R11, Reg::R10);
    asm.add_ri32(Reg::R11, LANE_BYTES);
    asm.mov_ri64(Reg::Rcx, (K / 4) as u64);

    let inner_3way = asm.new_label();
    asm.align16();
    asm.bind_label(inner_3way);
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

    asm.mov_rr(Reg::Rdi, Reg::R11);
    asm.sub_ri32(Reg::Rsi, STRIDE_QW);

    asm.movq_x_r(0, Reg::Rax);
    asm.pclmulqdq_xmm(0, 1, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.crc32c_u64(Reg::Rax, Reg::Rdx);

    asm.movq_x_r(0, Reg::R8);
    asm.pclmulqdq_xmm(0, 2, 0x00);
    asm.movq_r_x(Reg::Rdx, 0);
    asm.xor_rr32(Reg::Rcx, Reg::Rcx);
    asm.crc32c_u64(Reg::Rcx, Reg::Rdx);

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
        for &n_bytes in &[64usize, 128, 256, 512, 1024, 8192, 16384, 24576] {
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
    fn zmm_256b_vpclmul_folding_matches_serial_bit_exact() {
        let fold_lane = |acc: [u64; 2], next: [u64; 2], s_bytes: usize| -> [u64; 2] {
            let k_lo = pclmul_shift_const(s_bytes + 8) as u64;
            let k_hi = pclmul_shift_const(s_bytes) as u64;
            let (p0_lo, p0_hi) = clmul64(acc[0], k_lo);
            let (p1_lo, p1_hi) = clmul64(acc[1], k_hi);
            [next[0] ^ p0_lo ^ p1_lo, next[1] ^ p0_hi ^ p1_hi]
        };
        let fold_zmm = |acc: [[u64; 2]; 4], next: [[u64; 2]; 4], s_bytes: usize| -> [[u64; 2]; 4] {
            [
                fold_lane(acc[0], next[0], s_bytes),
                fold_lane(acc[1], next[1], s_bytes),
                fold_lane(acc[2], next[2], s_bytes),
                fold_lane(acc[3], next[3], s_bytes),
            ]
        };
        let load_zmm = |data: &[u64], qw_off: usize| -> [[u64; 2]; 4] {
            [
                [data[qw_off], data[qw_off + 1]],
                [data[qw_off + 2], data[qw_off + 3]],
                [data[qw_off + 4], data[qw_off + 5]],
                [data[qw_off + 6], data[qw_off + 7]],
            ]
        };

        for &len in &[64usize, 65, 95, 96, 127, 128, 191, 192, 513, 1025] {
            let data: Vec<u64> = (0..len as u64)
                .map(|i| 0x9e3779b97f4a7c15u64.wrapping_mul(i + 1) ^ (i << 17))
                .collect();
            let seed = 0xFFFF_FFFFu32;
            let serial = data.iter().fold(seed, |c, &w| crc32c_sw_u64(c, w));

            let mut z0 = load_zmm(&data, 0);
            let mut z1 = load_zmm(&data, 8);
            let mut z2 = load_zmm(&data, 16);
            let mut z3 = load_zmm(&data, 24);
            z0[0][0] ^= seed as u64;
            let mut pos = 32usize;
            while pos + 32 <= data.len() {
                z0 = fold_zmm(z0, load_zmm(&data, pos), 256);
                z1 = fold_zmm(z1, load_zmm(&data, pos + 8), 256);
                z2 = fold_zmm(z2, load_zmm(&data, pos + 16), 256);
                z3 = fold_zmm(z3, load_zmm(&data, pos + 24), 256);
                pos += 32;
            }
            z2 = fold_zmm(z0, z2, 128);
            z3 = fold_zmm(z1, z3, 128);
            z3 = fold_zmm(z2, z3, 64);

            let mut crc = 0u32;
            for lane in &z3 {
                crc = crc32c_sw_u64(crc, lane[0]);
                crc = crc32c_sw_u64(crc, lane[1]);
            }
            while pos < data.len() {
                crc = crc32c_sw_u64(crc, data[pos]);
                pos += 1;
            }
            assert_eq!(crc, serial, "ZMM 256B vpclmul mismatch at len={}", len);
        }
    }

    #[test]
    fn four_way_k1024_and_three_way_k64_match_serial_bit_exact() {
        const K4: usize = 1024;
        const K3: usize = 64;
        for &len in &[0usize, 1, 3, 4, 63, 191, 192, 512, 4095, 4096, 4097, 8385] {
            let data: Vec<u64> = (0..len as u64)
                .map(|i| 0x9e3779b97f4a7c15u64.wrapping_mul(i + 1))
                .collect();
            let serial = data.iter().fold(0xFFFF_FFFFu32, |c, &w| crc32c_sw_u64(c, w));

            let mut crc = 0xFFFF_FFFFu32;
            let mut pos = 0usize;
            let k4_3b = pclmul_shift_const(3 * K4 * 8);
            let k4_2b = pclmul_shift_const(2 * K4 * 8);
            let k4_1b = pclmul_shift_const(K4 * 8);
            while pos + 4 * K4 <= data.len() {
                let (mut c0, mut c1, mut c2, mut c3) = (crc, 0u32, 0u32, 0u32);
                for i in 0..K4 {
                    c0 = crc32c_sw_u64(c0, data[pos + i]);
                    c1 = crc32c_sw_u64(c1, data[pos + K4 + i]);
                    c2 = crc32c_sw_u64(c2, data[pos + 2 * K4 + i]);
                    c3 = crc32c_sw_u64(c3, data[pos + 3 * K4 + i]);
                }
                let s0 = crc32c_sw_u64(0, clmul32(c0, k4_3b));
                let s1 = crc32c_sw_u64(0, clmul32(c1, k4_2b));
                let s2 = crc32c_sw_u64(0, clmul32(c2, k4_1b));
                crc = c3 ^ s0 ^ s1 ^ s2;
                pos += 4 * K4;
            }
            let k3_2b = pclmul_shift_const(2 * K3 * 8);
            let k3_1b = pclmul_shift_const(K3 * 8);
            while pos + 3 * K3 <= data.len() {
                let (mut c0, mut c1, mut c2) = (crc, 0u32, 0u32);
                for i in 0..K3 {
                    c0 = crc32c_sw_u64(c0, data[pos + i]);
                    c1 = crc32c_sw_u64(c1, data[pos + K3 + i]);
                    c2 = crc32c_sw_u64(c2, data[pos + 2 * K3 + i]);
                }
                let s0 = crc32c_sw_u64(0, clmul32(c0, k3_2b));
                let s1 = crc32c_sw_u64(0, clmul32(c1, k3_1b));
                crc = c2 ^ s0 ^ s1;
                pos += 3 * K3;
            }
            while pos < data.len() {
                crc = crc32c_sw_u64(crc, data[pos]);
                pos += 1;
            }
            assert_eq!(crc, serial, "4-way/3-way mismatch at len={}", len);
        }
    }
}
