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

/// Emit the optimal CRC32C loop gated strictly by orthogonal `CpuFeatures` (v0.9 #7):
/// - `features.avx512 && features.vpclmul`: 4×64B ZMM `vpclmulqdq` (256 B/iter) + 3-way `K=64` + tails.
/// - `features.crc32 && features.pclmul`: 4-way `K=1024` + 3-way `K=64` + `crc32q` tails.
/// - `features.crc32 && !features.pclmul`: pure `crc32q` qword loop (no `pclmulqdq`).
/// - `!features.crc32` (pure `--cpu scalar`): pure baseline x86-64 software Castagnoli loop (zero `crc32q`!).
pub fn emit_crc32c_u64_fast_loop(asm: &mut X86Asm, features: CpuFeatures) {
    if !features.crc32 {
        // Pure baseline x86-64 software Castagnoli (0x82F63B78) over `rsi` qwords (= `rsi * 8` bytes).
        // Advances `rdi += rsi * 8` and returns updated 32-bit CRC in `eax`.
        let q_lp = asm.new_label();
        let q_done = asm.new_label();
        let bit_lp = asm.new_label();
        asm.mov_ri64(Reg::R10, 0x82F6_3B78u64);
        asm.shift_imm(4, Reg::Rsi, 3, true); // rsi = byte count
        asm.bind_label(q_lp);
        asm.test_rr(Reg::Rsi, Reg::Rsi);
        asm.jcc(Cond::E, q_done);
        asm.mov_load8_zero(Reg::Rdx, Reg::Rdi, 0);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_ri64(Reg::Rcx, 8);
        asm.bind_label(bit_lp);
        asm.mov_rr32(Reg::Rdx, Reg::Rax);
        asm.and_ri32(Reg::Rdx, 1);
        asm.neg_r(Reg::Rdx, false);
        asm.and_rr(Reg::Rdx, Reg::R10);
        asm.shift_imm(5, Reg::Rax, 1, false);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.dec_r64(Reg::Rcx);
        asm.jcc(Cond::Ne, bit_lp);
        asm.add_ri32(Reg::Rdi, 1);
        asm.dec_r64(Reg::Rsi);
        asm.jmp(q_lp);
        asm.bind_label(q_done);
        return;
    }
    if features.avx512 && features.vpclmul {
        emit_avx512_vpclmul_256b_fast_path(asm);
        emit_3way_k64_and_tails(asm);
    } else if features.pclmul {
        emit_4way_k1024_crc_fast_path(asm);
        emit_3way_k64_and_tails(asm);
    } else {
        // Hardware SSE4.2 `crc32q` without PCLMULQDQ
        let lp = asm.new_label();
        let done = asm.new_label();
        asm.bind_label(lp);
        asm.test_rr(Reg::Rsi, Reg::Rsi);
        asm.jcc(Cond::E, done);
        asm.crc32c_u64_disp(Reg::Rax, Reg::Rdi, 0);
        asm.add_ri32(Reg::Rdi, 8);
        asm.dec_r64(Reg::Rsi);
        asm.jmp(lp);
        asm.bind_label(done);
    }
}

/// AVX-512 4×64-byte (`256 B/iter` = 32 qwords/iter) `vpclmulqdq` parallel folding fast path!
/// v0.8 R3-2: 100% ZERO-STACK, ZERO-STLF (register `vmovd` seed, register constant broadcasts,
/// and in-register `64B -> 32B -> 16B` ZMM reduction -> 2 reg-reg `crc32q` instructions!).
fn emit_avx512_vpclmul_256b_fast_path(asm: &mut X86Asm) {
    let skip_avx512 = asm.new_label();
    asm.cmp_ri32(Reg::Rsi, 64); // need at least 2 * 256B = 64 qwords
    asm.jcc(Cond::B, skip_avx512);

    let emit_bcast_k = |asm: &mut X86Asm, s_bytes: usize| {
        let k_lo = pclmul_shift_const(s_bytes + 8) as u64;
        let k_hi = pclmul_shift_const(s_bytes) as u64;
        asm.mov_ri64(Reg::R10, k_lo);
        asm.mov_ri64(Reg::R11, k_hi);
        asm.vmovq_x_r(12, Reg::R10);
        asm.vpinsrq_r64(12, 12, Reg::R11, 1);
        asm.vshufi32x4_zmm(12, 12, 12, 0x00);
    };

    // Load first 256 bytes into zmm0..zmm3 and XOR 32-bit seed `eax` directly via zero-upper `vmovd`!
    asm.vmovdqu64_load_disp_zmm(0, Reg::Rdi, 0);
    asm.vmovdqu64_load_disp_zmm(1, Reg::Rdi, 64);
    asm.vmovdqu64_load_disp_zmm(2, Reg::Rdi, 128);
    asm.vmovdqu64_load_disp_zmm(3, Reg::Rdi, 192);
    asm.vmovd_x_r(4, Reg::Rax);
    asm.vpxorq_zmm(0, 0, 4);

    asm.add_ri32(Reg::Rdi, 256);
    asm.sub_ri32(Reg::Rsi, 32);

    // Broadcast S=256 constants `(K(264), K(256))` into `zmm12` in registers (0 STLF!)
    emit_bcast_k(asm, 256);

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

    // Fold 4 ZMMs (256B) -> 2 ZMMs (128B) using S = 128 (`K(136), K(128)`)
    emit_bcast_k(asm, 128);
    asm.vpclmulqdq_zmm(4, 0, 12, 0x00);
    asm.vpclmulqdq_zmm(0, 0, 12, 0x11);
    asm.vpclmulqdq_zmm(5, 1, 12, 0x00);
    asm.vpclmulqdq_zmm(1, 1, 12, 0x11);
    asm.vpxorq_zmm(2, 2, 4);
    asm.vpxorq_zmm(2, 2, 0);
    asm.vpxorq_zmm(3, 3, 5);
    asm.vpxorq_zmm(3, 3, 1);

    // Fold 2 ZMMs (128B) -> 1 ZMM (64B) using S = 64 (`K(72), K(64)`)
    emit_bcast_k(asm, 64);
    asm.vpclmulqdq_zmm(4, 2, 12, 0x00);
    asm.vpclmulqdq_zmm(2, 2, 12, 0x11);
    asm.vpxorq_zmm(3, 3, 4);
    asm.vpxorq_zmm(3, 3, 2);

    // Fold remaining 64B chunks (0..3 chunks = 0..24 qwords) while `rsi >= 8`
    let fold64_lp = asm.new_label();
    let fold64_done = asm.new_label();
    asm.bind_label(fold64_lp);
    asm.cmp_ri32(Reg::Rsi, 8);
    asm.jcc(Cond::B, fold64_done);
    asm.vmovdqu64_load_disp_zmm(8, Reg::Rdi, 0);
    asm.vpclmulqdq_zmm(4, 3, 12, 0x00);
    asm.vpclmulqdq_zmm(3, 3, 12, 0x11);
    asm.vpxorq_zmm(3, 3, 4);
    asm.vpxorq_zmm(3, 3, 8);
    asm.add_ri32(Reg::Rdi, 64);
    asm.sub_ri32(Reg::Rsi, 8);
    asm.jmp(fold64_lp);
    asm.bind_label(fold64_done);

    // R3-2: Zero-STLF in-register `64B -> 32B -> 16B` ZMM reduction -> 2 reg-reg `crc32q` instructions!
    // 64B -> 32B: fold lanes [0,1] into [2,3] using S = 32 (`K(40), K(32)`)
    emit_bcast_k(asm, 32);
    asm.vshufi32x4_zmm(2, 3, 3, 0xEE); // [lane2, lane3, ...]
    asm.vpclmulqdq_zmm(4, 3, 12, 0x00);
    asm.vpclmulqdq_zmm(3, 3, 12, 0x11);
    asm.vpxorq_zmm(3, 3, 4);
    asm.vpxorq_zmm(3, 3, 2);

    // 32B -> 16B: fold lane 0 into lane 1 using S = 16 (`K(24), K(16)`)
    emit_bcast_k(asm, 16);
    asm.vshufi32x4_zmm(2, 3, 3, 0x55); // [lane1, lane1, ...]
    asm.vpclmulqdq_zmm(4, 3, 12, 0x00);
    asm.vpclmulqdq_zmm(3, 3, 12, 0x11);
    asm.vpxorq_zmm(3, 3, 4);
    asm.vpxorq_zmm(3, 3, 2);

    // Final 16B in xmm3 -> 2 register-to-register `crc32q` instructions (0 stack memory traffic!)
    asm.vmovq_r_x(Reg::Rdx, 3);
    asm.vpsrldq_xmm(3, 3, 8);
    asm.vmovq_r_x(Reg::Rcx, 3);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.crc32c_u64(Reg::Rax, Reg::Rdx);
    asm.crc32c_u64(Reg::Rax, Reg::Rcx);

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

// ========================================================================= //
// v0.8: Hardware IEEE 802.3 CRC-32 (`0xEDB88320`, RFC 5389/8489 STUN FINGERPRINT)
// Intel Reflected PCLMULQDQ 16B Folding + 128->64->32 Barrett Reduction + LUT Tail
// ========================================================================= //

pub const IEEE_POLY_REF: u32 = 0xEDB8_8320;

/// Build 256-entry IEEE 802.3 (`0xEDB88320`) lookup table for `.rodata` (1 KiB).
pub fn build_crc32_ieee_lut() -> [u32; 256] {
    let mut lut = [0u32; 256];
    for i in 0..256 {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if (c & 1) != 0 { (c >> 1) ^ IEEE_POLY_REF } else { c >> 1 };
        }
        lut[i] = c;
    }
    lut
}

/// Emit hardware IEEE 802.3 CRC-32 (`0xEDB88320`) over `[rdi .. rdi + rsi)` starting from `eax = seed`.
/// - On `Avx512 | Avx2`: 16-byte `pclmulqdq` folding (handles 68B/88B STUN FINGERPRINT in ~5-7 ns!) +
///   exact 128b->64b->32b Barrett reduction + 256-entry `.rodata` LUT tail for `0..15` remaining bytes.
/// - On `Scalar`: compact 256-entry `.rodata` LUT byte loop.
///
/// Inputs: `rdi` = data ptr, `rsi` = byte len, `eax` = seed CRC, `r11` = `&IEEE_LUT[0]` (rodata).
/// Output: `eax` = updated raw CRC-32 state. Clobbers `rax, rcx, rdx, rdi, rsi, r8, r9, r10, xmm0..xmm4`.
pub fn emit_crc32_ieee_fast(asm: &mut X86Asm, features: CpuFeatures) {
    let lut_loop = asm.new_label();
    let done = asm.new_label();

    if features.pclmul {
        // Intel Whitepaper Reflected IEEE 802.3 (`0xEDB88320`) Constants:
        //   16B fold: rk3 = x^160 mod P (reflected 33b) = 0x1_7519_97d0, rk4 = x^96 mod P = 0x0_ccaa_009e
        //   128->64->32 Barrett: rk5 = x^64 mod P = 0x1_63cd_6124,
        //                        mu  = floor(x^64 / P) = 0x1_f701_1641,
        //                        P'  = reflected P_33  = 0x1_db71_0641
        const RK3_160: u64 = 0x1_7519_97d0;
        const RK4_96: u64 = 0x0_ccaa_009e;
        const RK5_64: u64 = 0x1_63cd_6124;
        const BARRETT_MU: u64 = 0x1_f701_1641;
        const BARRETT_POLY: u64 = 0x1_db71_0641;

        asm.cmp_ri32(Reg::Rsi, 16);
        asm.jcc(Cond::B, lut_loop);

        // R3-3: Zero-stack, zero-STLF pure-SSE4.1 register constant loads (no AVX/SSE mix, 0 stack traffic!)
        // Load first 16 bytes into xmm0 via exact 8B loads (zero STLF after 8B resp packing!) and XOR 32-bit seed `eax`
        asm.movq_load_xmm(0, Reg::Rdi, 0);
        asm.pinsrq_load_xmm(0, Reg::Rdi, 8, 1);
        asm.movd_x_r(1, Reg::Rax);
        asm.pxor_xmm(0, 1);
        asm.add_ri32(Reg::Rdi, 16);
        asm.sub_ri32(Reg::Rsi, 16);

        // Load fold constants (RK3_160, RK4_96) into xmm2 directly via GPR -> movq + pinsrq (0 STLF!)
        asm.mov_ri64(Reg::R8, RK3_160);
        asm.mov_ri64(Reg::R9, RK4_96);
        asm.movq_x_r(2, Reg::R8);
        asm.pinsrq_r64_xmm(2, Reg::R9, 1);

        // 16-byte folding loop while rsi >= 16:
        //   xmm0 = [rdi] ^ clmul(xmm0.lo, RK3_160) ^ clmul(xmm0.hi, RK4_96)
        let fold16_lp = asm.new_label();
        let fold16_done = asm.new_label();
        asm.bind_label(fold16_lp);
        asm.cmp_ri32(Reg::Rsi, 16);
        asm.jcc(Cond::B, fold16_done);
        asm.movdqa_rr_xmm(1, 0);
        asm.pclmulqdq_xmm(0, 2, 0x00); // lo * RK3_160
        asm.pclmulqdq_xmm(1, 2, 0x11); // hi * RK4_96
        asm.movq_load_xmm(3, Reg::Rdi, 0);
        asm.pinsrq_load_xmm(3, Reg::Rdi, 8, 1);
        asm.pxor_xmm(0, 1);
        asm.pxor_xmm(0, 3);
        asm.add_ri32(Reg::Rdi, 16);
        asm.sub_ri32(Reg::Rsi, 16);
        asm.jmp(fold16_lp);

        asm.bind_label(fold16_done);

        // 128-bit -> 64-bit fold:
        // Step 1: fold low 64 bits by 64 bits (RK4_96) into upper 64 bits (shifted right 8 bytes)
        asm.movdqa_rr_xmm(1, 0);
        asm.pclmulqdq_xmm(0, 2, 0x10); // xmm0.lo * xmm2.hi (RK4_96)
        asm.psrldq_xmm(1, 8);          // xmm1 = [xmm0.hi, 0]
        asm.pxor_xmm(0, 1);            // 96-bit state in xmm0[0..96)

        // Step 2: fold low 32 bits by 32 bits (RK5_64) into bits [32..96)
        asm.mov_ri64(Reg::R8, RK5_64);
        asm.movq_x_r(2, Reg::R8);
        asm.mov_ri64(Reg::R9, 0xFFFF_FFFFu64);
        asm.movq_x_r(3, Reg::R9);      // xmm3 = [0xFFFFFFFF, 0]
        asm.movdqa_rr_xmm(1, 0);
        asm.pand_xmm(0, 3);            // xmm0 = low 32 bits
        asm.psrldq_xmm(1, 4);          // xmm1 = bits [32..96)
        asm.pclmulqdq_xmm(0, 2, 0x00); // low32 * RK5_64
        asm.pxor_xmm(0, 1);            // 64-bit state in xmm0[0..64)

        // Step 3: Barrett 64-bit -> 32-bit reduction using (BARRETT_MU, BARRETT_POLY) via registers (0 STLF!)
        asm.mov_ri64(Reg::R8, BARRETT_MU);
        asm.mov_ri64(Reg::R9, BARRETT_POLY);
        asm.movq_x_r(2, Reg::R8);
        asm.pinsrq_r64_xmm(2, Reg::R9, 1); // xmm2 = [MU, POLY]

        asm.movdqa_rr_xmm(1, 0);       // save 64-bit state in xmm1
        asm.pand_xmm(0, 3);            // low 32 bits of 64-bit state
        asm.pclmulqdq_xmm(0, 2, 0x00); // q = low32 * MU
        asm.pand_xmm(0, 3);            // low 32 bits of quotient
        asm.pclmulqdq_xmm(0, 2, 0x10); // q_lo * POLY
        asm.pxor_xmm(0, 1);            // exact 32-bit CRC sits in bits [32..64) of xmm0!

        asm.movq_r_x(Reg::Rax, 0);
        asm.shift_imm(5, Reg::Rax, 32, true); // eax = bits [32..64)
    }

    // Tail (0..15B after pclmulqdq, or full buffer on Scalar) via 256-entry `.rodata` LUT (`r11`)
    asm.bind_label(lut_loop);
    asm.test_rr(Reg::Rsi, Reg::Rsi);
    asm.jcc(Cond::E, done);
    asm.mov_load8_zero(Reg::Rcx, Reg::Rdi, 0);
    asm.xor_rr32(Reg::Rcx, Reg::Rax);
    asm.and_ri32(Reg::Rcx, 0xFF);
    asm.shift_imm(5, Reg::Rax, 8, false);
    asm.mov_load_sib(Reg::Rdx, Reg::R11, Reg::Rcx, 4, 4);
    asm.xor_rr32(Reg::Rax, Reg::Rdx);
    asm.add_ri32(Reg::Rdi, 1);
    asm.sub_ri32(Reg::Rsi, 1);
    asm.jmp(lut_loop);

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

        for &len in &[64usize, 65, 95, 96, 127, 128, 151, 191, 192, 513, 1025] {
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
            while pos + 8 <= data.len() {
                z3 = fold_zmm(z3, load_zmm(&data, pos), 64);
                pos += 8;
            }
            // Mirror R3-2 in-register 64B -> 32B -> 16B reduction!
            let f32_0 = fold_lane(z3[0], z3[2], 32);
            let f32_1 = fold_lane(z3[1], z3[3], 32);
            let f16 = fold_lane(f32_0, f32_1, 16);
            let mut crc = 0u32;
            crc = crc32c_sw_u64(crc, f16[0]);
            crc = crc32c_sw_u64(crc, f16[1]);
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

    #[test]
    fn ieee_pclmul_16b_fold_and_barrett_matches_scalar_exact() {
        let lut = build_crc32_ieee_lut();
        let ieee_sw = |seed: u32, data: &[u8]| -> u32 {
            let mut c = seed;
            for &b in data {
                c = (c >> 8) ^ lut[((c ^ (b as u32)) & 0xFF) as usize];
            }
            c
        };
        let pclmul_ref = |seed: u32, data: &[u8]| -> u32 {
            if data.len() < 16 {
                return ieee_sw(seed, data);
            }
            let rk3 = 0x1_7519_97d0u64;
            let rk4 = 0x0_ccaa_009eu64;
            let rk5 = 0x1_63cd_6124u64;
            let mu = 0x1_f701_1641u64;
            let poly = 0x1_db71_0641u64;
            let mut lo = u64::from_le_bytes(data[0..8].try_into().unwrap()) ^ (seed as u64);
            let mut hi = u64::from_le_bytes(data[8..16].try_into().unwrap());
            let mut pos = 16usize;
            while pos + 16 <= data.len() {
                let (p0l, p0h) = clmul64(lo, rk3);
                let (p1l, p1h) = clmul64(hi, rk4);
                let nl = u64::from_le_bytes(data[pos..pos + 8].try_into().unwrap());
                let nh = u64::from_le_bytes(data[pos + 8..pos + 16].try_into().unwrap());
                lo = p0l ^ p1l ^ nl;
                hi = p0h ^ p1h ^ nh;
                pos += 16;
            }
            // 128 -> 96
            let (f0l, f0h) = clmul64(lo, rk4);
            let s0 = f0l ^ hi;
            let s1 = f0h;
            // 96 -> 64
            let (f1l, _f1h) = clmul64(s0 & 0xFFFF_FFFF, rk5);
            let shifted = (s0 >> 32) | (s1 << 32);
            let st64 = f1l ^ shifted;
            // Barrett 64 -> 32
            let (ql, _) = clmul64(st64 & 0xFFFF_FFFF, mu);
            let (pl, _) = clmul64(ql & 0xFFFF_FFFF, poly);
            let crc = ((pl ^ st64) >> 32) as u32;
            ieee_sw(crc, &data[pos..])
        };

        for len in 0..=260usize {
            let data: Vec<u8> = (0..len).map(|i| ((i * 37 + 13) & 0xFF) as u8).collect();
            for &seed in &[0u32, 0xFFFF_FFFF, 0x1234_5678] {
                assert_eq!(pclmul_ref(seed, &data), ieee_sw(seed, &data), "IEEE mismatch at len={} seed={:#x}", len, seed);
            }
        }
    }
}
