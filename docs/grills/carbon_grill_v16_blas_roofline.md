<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Carbon Primary-Source Grill Record — Wave-27 `v1.6-blas-roofline`

- **Reviewer**: `Gemini Carbon (High)` (Primary-source audit of `stdlib/blas.rsn`, `opt.rs`, `lower_x86.rs`, `regalloc.rs`, `asm_x86.rs`)
- **Target Host**: `192.168.50.220` (AMD Ryzen 9 7945HX Zen 4, pinned CCD1 `8-15`)
- **Verdict**: `[SIGNOFF-PASS]` — 7 compiler root causes + 5 `stdlib/blas.rsn` root causes isolated with exact line numbers and soundness invariants.

## Diagnosed Primary-Source Root Causes

### Compiler (`opt.rs`, `lower_x86.rs`, `regalloc.rs`, `asm_x86.rs`)
1. **P0-1 Auto-Vectorization & Regalloc Fallback (`lower_x86.rs:1525, 13032-13655`, `regalloc.rs:413`)**: `detect_f32_vector_loop` hardcoded `F32`, rejected affine `row + iv`, rejected `RuntimeChecked`, AND `has_specialized_loop` forced `OptLevel::O0` regalloc across the ENTIRE function.
2. **P0-2 Constant-Trip Unrolling & Small-Array SROA (`opt.rs:582-605, 2728, 3421`)**: `for i in 0..64` in `sha256` executed 512 state-shift `mov`s/block; `x[0..15]` in `chacha20` stayed in memory (`320` loads + `320` stores/block); `is_inline_param_ty` rejected `MirType::Array`.
3. **P0-3 Function-Wide `!has_call` Blocking LICM + `while`/`..=` Inversion (`lower_x86.rs:766-779, 883, 914, 969`)**: Any `ArenaInit`/`OsCall` in `main()` disabled 64-bit `movabs` LICM in all inner call-free loops (`16.8M` redundant `movabs` in `chacha20`), and `while`/`..=` loops were never bottom-tested.
4. **P0-4 Scaled SIB + `disp32` & Fused Memory Broadcast (`lower_x86.rs:2915-3086, 4411-4465`)**: `Load`/`Store` excluded `F32`/`F64` from `[base + disp]`, `SimdLoad` didn't fold `i +% 16`, and `SimdBroadcast(Load)` emitted 2 instructions instead of 1-uop `vbroadcastss/sd zmm, [mem]`.
5. **P0-5 Commutative `dst == rhs` Bounce + BMI1 `andn` (`lower_x86.rs:2589, 2634, 2716`)**: `dst == rreg` bounced through `Rax`/`xmm0` (+2 serial `mov`s/byte in `crc32`); `(~e) & g` emitted 3 instructions instead of 1-cycle BMI1 `andn`.
6. **P1-6 `[rbp + slot]` Reg-Mem ALU & Scalar `xmm2..3` (`lower_x86.rs:2700-2750, 5044-5065`, `regalloc.rs:24`)**: Spilled words bounced 3 insns via `Rax`/`Rcx`; scalar FP capped at 12 XMMs instead of 14.

### `stdlib/blas.rsn` (Confirmed by Live Round-0 16-Kernel Measurement)
1. **BLAS-1**: Scalar `RuntimeChecked` `c_tile` unpack epilogue + redundant `beta == 0` zeroing pass (~50% of GEMM time).
2. **BLAS-2**: Per-call 512 KiB `SYS_mmap` + 128 page faults + `SYS_munmap` (`arena scratch(524288u64)` > `2048B` stack-arena cap).
3. **BLAS-3**: Microkernel K-loop `imul` (`p * 12`, `p * 16`), 1x rolled loop, 2-step scalar load+broadcast, per-tile `SubSlice`.
4. **BLAS-4**: Scalar `pack_a_*`/`pack_b_*` with innermost-loop `if !trans` branch and bounds checks.
5. **BLAS-5**: Missing `requires` bounds on `sdot`/`ddot`/`saxpy`/`daxpy` AVX-512 helpers (`saxpy`/`daxpy` `1.3x` slower than Rust); scalar Blue's division in `snrm2` (`7.94x` slower!) / `dnrm2` (`2.77x` slower!); scalar `sger` (`16.45x` slower!), `dtrsv` (`1.64x` slower!), `dsyrk` (`3.06x` slower!), and strided `i,j,p` scalar `dtrsm` (`20.42x` slower!).
