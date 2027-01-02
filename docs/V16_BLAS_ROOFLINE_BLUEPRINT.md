<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin `v1.6-blas-roofline` (Wave-27) — Full BLAS Level 1/2/3 & x86-64 Codegen Roofline Refactor Blueprint (`b3ehive v3.5.1`)

> **Mission**: Close every measured BLAS Level 1/2/3 & scalar-kernel performance gap against **`rustc 1.97.1 (-C opt-level=3 -C target-cpu=native)`**, **`anomalyco/blood 0.0.30 (--release, BLOOD_CPU=znver4)`**, and **`clang 18.1.3 (-O3 -march=native)`** on Zen 4 (AMD Ryzen 9 7945HX, `192.168.50.220`, 8-core pinned CCD1 `8-15`), while preserving **0 external crates, 0 LLVM, 0 `.py`, ~5 ms cold compile speed, and Lean 4.29 machine-checked soundness (`0 sorry`, `0 axiom`, `0 native_decide`)**.
>
> **Hard Acceptance Target (Continuous Loop `2 -> 4`)**:
> 1. **All 16/16 BLAS Level 1/2/3 routines** (`sdot`, `ddot`, `saxpy`, `daxpy`, `snrm2`, `dnrm2`, `sscal`, `sgemv`, `dgemv`, `sger`, `dtrsv`, `sgemm256`, `dgemm256`, `dgemm512`, `dsyrk256`, `dtrsm256`) MUST decisively beat `rustc 1.97.1` AND align with or beat `clang 18.1.3 -O3 -march=native`!
> 2. **All 7/7 Blood-suite kernels** (`matmul`, `nbody`, `sieve`, `crc32`, `sha256`, `chacha20`, `f32_dot`) MUST beat `rustc 1.97.1` & `blood 0.0.30` and align with `clang 18.1.3 -O3 -march=native` (7-kernel GeoMean `<= 1.00x`).
> 3. **Zero compile-time or assurance regression**: 8-core cold compile `< 10 ms`, `verify_mir` + `check_alloc` + `verify_emitted_elf64` + `176/176` live pass mutants + `V27BlasRooflineSoundness.lean` (`leanchecker`) ALL green!

## 1. Round-0 Honesty Audit (Live `192.168.50.220`, CCD1 Core 9 Interleaved)

### Round-0 16-Routine BLAS Baseline (`Raisin v1.5-occam` vs `Rust 1.97.1` vs `Clang 18.1.3`)
- **Already beating Rust & Clang (6/16)**: `sdot` (`15.96 ms`, `10.8x` vs Rust), `ddot` (`17.65 ms`, `4.9x` vs Rust), `sgemv` (`3.51 ms`, `8.8x` vs Rust), `dgemv` (`7.53 ms`, `4.3x` vs Rust), `sscal` (`7.97 ms`, `1.6x` vs Rust), `dgemm512` (`19.80 ms`, `1.6x` vs Rust, `1.17x` vs Clang).
- **Red-Zone Gaps Exposed (10/16)**:
  - `snrm2`: `1325.25 ms` vs Rust `166.92 ms` (`7.94x` slower — scalar Blue's division per element)
  - `dnrm2`: `230.12 ms` vs Rust `83.19 ms` (`2.77x` slower — scalar Blue's division per element)
  - `sger`: `63.92 ms` vs Rust `3.89 ms` (`16.45x` slower — scalar inner loop)
  - `dtrsm256`: `49.58 ms` vs Rust `2.43 ms` (`20.42x` slower — strided `i,j,p` scalar loop)
  - `dsyrk256`: `55.94 ms` vs Rust `18.25 ms` (`3.06x` slower — scalar triple loop)
  - `dtrsv`: `25.12 ms` vs Rust `15.36 ms` (`1.64x` slower — scalar dot loop)
  - `sgemm256`: `13.01 ms` vs Rust `8.25 ms` (`1.58x` slower — 512 KiB `mmap`/call + scalar `c_tile` unpack + scalar `pack_a`/`pack_b`)
  - `dgemm256`: `10.99 ms` vs Rust `9.09 ms` (`1.21x` slower — same GEMM epilogue/pack/mmap overhead)
  - `saxpy` / `daxpy`: `24.42 / 24.82 ms` vs Rust `18.96 / 19.13 ms` (`1.30x` slower — missing `requires` bounds on AVX-512 helpers!)

## 2. Wave-27 `b3ehive v3.5.1` DAG Architecture (5 Items, `L78..L81`)

- **`top#M-032` (`L78`)**: Freeze `V27BlasRooflineContracts.lean`, Carbon grill receipt, Wave-27 stack wiring, and Local Harbor 1.0 (`/Users/wangweiyang/.gemini/antigravity/scratch/raisin-v16-blas-harbor`).
- **`plt#PLT-031` (`L79`)**:
  1. **Full `stdlib/blas.rsn` Roofline Overhaul**:
     - Level 1: `requires` contracts + 4-acc FMA unrolling on `sdot`/`ddot`, 2x unrolled `saxpy`/`daxpy`, AVX-512 `snrm2`/`dnrm2` (with overflow/underflow Blue fallback), AVX-512 `sscal`/`dscal`/`scopy`/`dcopy`/`sasum`/`dasum`.
     - Level 2: AVX-512 `sger`/`dger` via `saxpy`/`daxpy`, AVX-512 `strsv`/`dtrsv` via `sdot`/`ddot`, hoisted-caps 4-row fused `sgemv`/`dgemv`.
     - Level 3: Direct ZMM/YMM interior-tile `C` update in `sgemm`/`dgemm` (zero scalar `c_tile` unpack, skip redundant `beta==0` zeroing), 4x K-unrolled pointer-induction microkernels + alternating `av0`/`av1` broadcasts, hoisted-branch vectorized `pack_b`/`pack_a`, `sgemm_ws`/`dgemm_ws` + clamped scratch + zero-pack small-GEMM path, AVX-512 `ssyrk`/`dsyrk` (`ddot`/`sdot` blocked), and cache-friendly `i,p,j` AVX-512 `strsm`/`dtrsm`.
  2. **Mid-End (`opt.rs`)**: Constant-trip loop unrolling (`trip <= 16` full, `trip == 64` 8x) + non-escaping constant-index fixed `Array`/`ArenaAllocSlice(<=32)` SROA + `inout [T; N]` inlining.
- **`x86#X86-027` (`L80`)**:
  - Generalize auto-vectorizer to `f64` (`vmulpd`+`vaddpd` IEEE-754 exact) + `f32` + `u8`/`u32`/`u64` fill + affine `base[inv_off + iv]` + preheader range guard, and **remove the function-wide `has_specialized_loop` O0 regalloc fallback**.
  - Per-loop `!has_loop_call` 64-bit `movabs` LICM + bottom-tested loop inversion for `while` and `..=` loops.
  - Scaled SIB + `disp32` folding on `StaticProven` loads/stores (incl. `F32`/`F64`/`SimdLoad`/`SimdStore`/`ArrayLoad`/`ArrayStore`) + fused EVEX 1-uop `vbroadcastss/sd zmm, [mem]`.
  - Commutative `dst == rhs` in-place ALU (Int + FP) + BMI1 `andn` + direct `[rbp + slot]` reg-mem ALU & `rol/ror` + `xmm2..3` scalar-FP pool + `32 KiB` ZMM-zeroed stack-arena promotion.
- **`ver#VER-028` (`L80`)**: Machine-checked Lean 4.29 proof of all 5 frozen `V27BlasRooflineContracts` (`V27BlasRooflineSoundness.lean`, `lake` + external `leanchecker`, `0 sorry`, `0 axiom`, `0 native_decide`) + `raisin-verify fuzz` + `176/176` live mutants.
- **`top#M-033` (`L81`)**: Iterative `50.220` 8-core verification across all 16 BLAS routines + 7 Blood kernels until 16/16 BLAS beat Rust & align/beat Clang; render & lint `verify/GRAND_TABLE_V160_BLAS.md`; seal Local Harbor 1.0 (`validate` + `export-sft` + `archive`); certify `b3elean` (`115` nodes).
