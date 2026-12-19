# Cycle 1 Monitored Language Grill Audit (`gpt-6.3-astra`)

- **Model**: `gpt-6.3-astra` (`reasoning_effort = high`, single-turn read-only, anti-slop prompt)
- **Target**: `docs/LANGUAGE_SPEC.md` (language features, soundness, prover, SIMD, x86-64 ABI/codegen ONLY — zero blueprint commentary)
- **Raw Grill Log**: preserved in run scratch; distilled & audited below with explicit **ADOPT / ADAPT / REJECT** decisions.

## Audit Table (8 Findings)

| # | 63a Finding (Exact Mechanism) | Monitor Decision | Action Applied to Raisin v0.1 Spec |
|---|---|---|---|
| 1 | `inout` `noalias` forgeable via `extern fn get() -> MutSlice<u32>` returning aliased pointers | **ADOPT** | Added provenance split: `OwnedSlice<T>@r` vs `ExternSlice<T>` (`may_alias`). `extern` returns cannot bind `inout` `noalias` params without an explicit runtime `disjoint_check(a, b)` promotion. |
| 2 | `Arena::reset()` UAF via helper returning `Slice<u32>` from `inout Arena` (`let s = h(a); a.reset(); s[0]`) | **ADAPT (Reject runtime gen-check overhead on hot loads)** | Rejected per-load runtime generation checks (kills AVX-512 throughput). Adopted **1-field static region tagging (`Slice<T>@a`)** + `O(V)` liveness check: calling `a.reset()` while any `@a` slice/table is live after the reset point is a compile-time error. Zero runtime cost, zero Polonius unification. |
| 3 | DBM unsound under `u64` wrap (`j = i + 16` near `u64::MAX`) | **ADOPT** | Modeled all DBM index/bound inequalities in exact mathematical `i128`, enforced canonical 48-bit slice/table length cap (`len <= 2^48`, matching x86-64 VA width), and required `i + VL <= len` in mathematical integers before emitting vector loads/stores. |
| 4 | `vmovaps` faults (`#GP`) for non-multiple-of-16 element index `i = 1` even when column base is 64B aligned | **ADOPT** | Emit `vmovaps`/`vmovdqa64` ONLY when prover establishes `(byte_offset % 64) == 0` (64B-aligned base + induction step multiple of 16×4B / 8×8B from offset 0); otherwise emit `vmovups`/`vmovdqu64` (zero penalty when aligned on Zen 4, zero `#GP` fault). |
| 5 | SIMD `min`/`max` unspecified for NaN & `-0.0` (`vminps` chooses 2nd operand on NaN) | **ADOPT** | Split into bit-exact `fast_min`/`fast_max` (explicit `a < b ? a : b` matching x86 `vminps`/`vminpd` in `RefEval`, `MirTV`, and `X86Refinement`) and `ieee_min`/`ieee_max` (NaN-propagating lowered with compare/select). |
| 6 | AVX2 masked-store emulation (`load-blend-store`) reads OOB past buffer end (page-boundary fault) | **ADOPT** | On `--cpu avx2`, forbid OOB `load-blend-store`; scalarize tail remainders `< VL`. Reserve fault-suppressing `{k1}` masked load/store strictly for `--cpu avx512`. |
| 7 | SysV AMD64 passes 512-bit vectors in memory & caller-clobbers `zmm`/`k` across `extern`/syscalls | **ADOPT** | Separated **Internal Fast ABI** (`zmm0..zmm7` vector args, explicit call-clobber masks in regalloc) from **`extern "C"` Thunks** (SysV AMD64 memory/pointer passing for >256b values + full caller-save `zmm`/`k` spill around external calls and syscalls). |
| 8 | 3× execution speedup is physically impossible on DRAM-bandwidth-saturated kernels (`y = a*x + b`) | **ADOPT** | Added mandatory hardware roofline disclosure (GB/s bandwidth, FLOP/byte arithmetic intensity) to every benchmark; explicitly separate compute/layout/allocation-bound workloads (3×–10× over idiomatic AoS Rust/Rattle) from bandwidth-bound kernels (benchmarked against 100% hardware roofline & hand-tuned C). |

## Slop Filter Summary
- **Slop rejected**: 0 fluff paragraphs (prompt constraint held); 1 design-level overhead rejected (runtime generation tag per load/store in #2 replaced by static `@a` region tag).
- **Spec upgrade added from user refinement**: Added **Better-Lean (`RaisinTT`)** Ring-0 dependent-type & proof kernel proved in Lean 4 to be equivalent on the shared core and conservatively sound as a superset (`RaisinFormal.LeanEquivSuperset`), benchmarked head-to-head against `Lean 4.29` (`B7`).
