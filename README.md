<div align="center">

# 🍇 Raisin

**Better Rust + Better Lean — Self-Hosted Unified `.rsn` Systems Language, Formal Proof Kernel & Direct Native x86-64 / AVX-512 + AArch64 / NEON / Apple Silicon Mach-O Compiler**

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0%20(MIT%20No%20Claude)-crimson.svg)](LICENSE)
[![Ring-0 Dependencies](https://img.shields.io/badge/Ring--0-0%20External%20Crates-2ea44f.svg)](#architecture)
[![Zero Python](https://img.shields.io/badge/Toolchain-0%20Python%20Files-0969da.svg)](#quick-start)
[![Self-Hosted](https://img.shields.io/badge/Bootstrap-3--Stage%20Bit--Exact%20(4.56%20ms)-ec4899.svg)](#self-hosting-3-stage-fixed-point-bootstrap)
[![Lean 4.29](https://img.shields.io/badge/Lean%204.29-962%2B%20Theorems%20%C2%B7%200%20sorry-8957e5.svg)](#formal-assurance--differential-testing)
[![Silicon Verified](https://img.shields.io/badge/Silicon-Zen%205%20%26%20Zen%204%20%C2%B7%20EPYC%20%C2%B7%20Apple%20Silicon%20ARM64-f97316.svg)](#unified-benchmark--assurance-grand-table)
[![b3ehive Certified](https://img.shields.io/badge/b3ehive%20v3.5.1-Wave%2027%20v1.6--blas--roofline%20Certified-14b8a6.svg)](docs/00_Master_Blueprint.md)

[Why Raisin](#why-raisin) · [Unified `.rsn` Showcase](#unified-rsn-in-60-seconds) · [Self-Hosting](#self-hosting-3-stage-fixed-point-bootstrap) · [Developer Guide](docs/GUIDE.md) · [Grand Table](#unified-benchmark--assurance-grand-table) · [Architecture](#architecture) · [Quick Start](#quick-start) · [License (MITNC)](#license)

</div>

---

**Raisin `v1.3-arm64`** is a **Ring-0** (`0` crates.io dependencies, `0` LLVM, `0` Python scripts) general-purpose, numerical & systems programming language, self-hosted compiler, mechanized proof kernel, and **standalone pure-`.rsn` Lean 4.29 independent kernel proof checker (`raisin-lean`)** with **dual native backends — x86-64 / AVX2 / AVX-512 / VAES (`raisin`) AND Native AArch64 / NEON / ARMv8 Crypto / Apple Silicon Mach-O (`raisin-arm64`, `#24`)** — where **56 pure-`.rsn` stdlib modules (4-prefix Netlib BLAS + OpenBLAS/MKL/cuBLAS superset + Parallel AI-GEMM + Core LAPACK + True N-D NumPy + Full SciPy + Industrial DataFrame v2 + SIMD CSV/NDJSON/Arrow IPC + AES-128-GCM / TLS 1.3 `0x1301` & `0x1303` / RSA-2048 / DNS / HTTP1 / JSON / SlabABI v1), freestanding MikroTik ARM64 & Zen 4 Zygote runtimes (`tools/raisin_pi/`), bare-metal Linux CPU-pooled WebRTC/STUN engines, mechanized theorems, and differential tests all live natively in `.rsn`**.

- **🚀 `v1.6-blas-roofline` Full BLAS Level 1/2/3 Roofline & x86-64 Codegen Breakthrough (`Wave-27` · [`verify/GRAND_TABLE_V160_BLAS.md`](verify/GRAND_TABLE_V160_BLAS.md) · [`docs/V16_BLAS_ROOFLINE_BLUEPRINT.md`](docs/V16_BLAS_ROOFLINE_BLUEPRINT.md))**:
  - **16/16 BLAS Sweep Over Rust & 14/16 Over Clang (`50.220` Zen 4, Pinned CCD1 `8-15`, 100% Parity `OK`)**: Beats **`rustc 1.97.1 (-C opt-level=3 -C target-cpu=native)`** on **16/16** BLAS Level 1/2/3 routines (GeoMean **`3.44×`** faster: **`6.69 ms`** vs `23.00 ms`), beats **`clang 18.1.3 (-O3 -march=native)`** on **14/16** routines (GeoMean **`3.45×`** faster: **`6.69 ms`** vs `23.09 ms`), and speeds up Round-0 by **`4.18×`** GeoMean — including **`158×`** on `snrm2` (`8.39 ms`), **`27.2×`** on `dnrm2` (`8.45 ms`), **`24.8×`** on `sger` (`2.58 ms`), **`23.5×`** on 32 KiB stack-arena blocked Level-3 `dtrsm256` (`2.11 ms` vs Rust `2.42` / Clang `2.22`), **`20.1×`** on `dsyrk256` (`2.78 ms`), **`5.7×`** on `dtrsv` (`4.40 ms`), `sgemm256` (`5.66 ms` vs `8.44`/`8.02`), `dgemm256` (`5.88 ms` vs `9.73`/`8.48`), and `dgemm512` (`15.56 ms` vs `31.73`/`22.96`).
  - **x86-64 Generalized Auto-Vectorizer, Scoped RegAlloc, Mid-End Unroll/SROA & Ordinary User Kernels (`PLT-031`, `X86-027`)**: Generalized `f32`/`f64` affine `base[off + iv]` auto-vectorization (IEEE-754 non-FMA exact + `@fast_math` 4× ZMM FMA + `{k1}{z}` masked tails + hoisted O(1) preheader guard + scoped loop clobbers), per-loop `movabs` LICM, `while`/`..=` bottom-tested loop inversion, scaled SIB+`disp32`, 1-uop EVEX `vbroadcastss/sd zmm, [mem]`, BMI1 `andn`, commutative in-place ALU, `xmm2..15` scalar-FP pool, 32 KiB Tier-1 stack-arena promotion, and O3 constant-trip unrolling + small-array SROA — pushing ordinary triple-loop IEEE-754 `matmul` (**`2.94 ms`** vs Clang `3.20 ms`, **`0.918×`**) and `sieve` (**`23.31 ms`** vs `23.70 ms`, **`0.983×`**) ahead of Clang at **`2.41 ms`** cold compile (**`34.8×`** faster than Clang `83.96 ms`).
  - **Lean 4.29 Certified (`VER-028`)**: `Proofs.V27BlasRooflineSoundness.v27_all_sound` certified by external `leanchecker` (`[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 axiom`, `0 native_decide`), `35/35` debug `check_alloc` + `verify_emitted_elf64`, `176/176` live pass mutants (`0` survivors), `115` `b3elean` nodes.
- **⚡ `v1.5-occam` Clean-Room Blood-Learn Refactor, Prover Precision (`#57`/`#58`/`#59`), ARM64 `d8..d15` + NEON `4s`/`2d` & Hardened `TestConeSpec` + Batched `@test` (`Wave-26` · [`verify/GRAND_TABLE_V150_OCCAM.md`](verify/GRAND_TABLE_V150_OCCAM.md) · [`docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md`](docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md))**:
  - **Prover & Non-SSA Mid-End (`PLT-029`, `#57`/`#58`/`#59` Closed)**: Wrap-safe ternary `SubRel` (`off + len <= buf.len` -> `buf[off + i]` + call-site `f(buf, 0, n)`, rejecting wrapped runtime guards), native `f32`/`f64` 4-state IEEE-754 `FpInterval` (`else`-branch `NaN` & `-0.0` sound), `stdlib::random` `ensures` contracts, non-SSA `Vec<u64>` must-init `verify_mir`, single-def Dominator GVN, kill-safe Local DSE, and bit-exact `ConstFloat` folding.
  - **Rule-of-Two Verification, ARM64 FP/NEON & x86-64 Cone Cache / Batching (`PLT-030`, `ARM-005`, `X86-026`)**: Independent backward `check_alloc` + always-on `verify_emitted_{elf64,macho_arm64}` (vaddr-disjointness, W^X, exact A64 `x18` decoder); ARM64 `d8..d15` scalar FP RA + `neon_crypto.rs` `v16..19` fix + 16B chunked NEON `4s`/`2d` (`fmla` beating Apple `clang -O2` at `336.74 ms` vs `350.83 ms` on Apple Silicon) + live `raisin-arm64 test --diff`; x86-64 32-bit `U32`/`U8` bitwise ops + intra-block `ZBF`, hardened 8-field `TestConeSpec` warm cache (**`2.78×`** faster 57-file stdlib on Zen 4: `4,457 ms -> 1,601 ms`; **`2.22×`** on EPYC: `16,146 ms -> 7,285 ms`), and single-binary `8*(N+1)`-byte sentinel batched `@test` probes.
  - **Lean 4.29 + Exhaustive Rewrite Oracle + 176/176 Mutants (`VER-027`)**: `Proofs.V26OccamSoundness.v26_all_sound` certified by external `leanchecker` (`0 sorry`, `0 axiom`, `0 native_decide`), `65,536` `U8` + `196` `I32`/`I64` + `100` `F32`/`F64` + `64` non-SSA MIR fuzz oracle (`0` failures on Apple Silicon & Zen 4 native diff), and `176/176` live pass mutants killed (`0` survivors).
- **📊 `v1.4-usage` Dual Rust/Raisin Zero-Arena Pi-v3 Usage-Only Ledger Kernel (`Wave-25` · [`verify/GRAND_TABLE_V140_USAGE.md`](verify/GRAND_TABLE_V140_USAGE.md) · [`docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md`](docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md))**:
  - **Zero-Arena, Zero-Heap, Zero-Libc Multi-Arch FFI (`stdlib::usage_ledger` + `stdlib::slab_kernel`)**: Exports 3 4-GPR C99 functions (`raisin_usage_normalize`, `raisin_usage_encode_turn`, `raisin_usage_scan_jsonl`) across Linux `x86_64`, Linux `aarch64`, and Apple Silicon Mach-O `MH_OBJECT` (`0` Linux `svc #0`, `0` `x18`, `0 B` heap, `raisin-pi-arm64` remains `235.8 KiB` / `247.5 KiB` MikroTik `FROM scratch` tar!).
  - **0-Byte-Diff Parity with `zenpi` Rust & Lean 4.29 Certified**: Verified `0`-byte differential parity across `10,000` turns (`5.09 MB` Pi-v3 JSONL) against `zenpi --features raisin-slab` (eliminating Anthropic `cacheWrite` double-counting and replacing slow Node.js/V8 usage scrapers), certified by `Proofs.V25UsageLedgerSoundness.v25_all_sound` via `lake build` + external `leanchecker` + strict standard axiom allowlist (`0 sorry`, `0 axiom`).
- **🍓 `v1.3-arm64` Native AArch64 Backend (`#24`), MikroTik 128 MB Flash (`235.8 KiB` Static ELF64) & Apple Silicon Mach-O FFI ([`verify/GRAND_TABLE_V130_ARM64.md`](verify/GRAND_TABLE_V130_ARM64.md) · [`docs/OPEN_ISSUES_SUMMARY.md`](docs/OPEN_ISSUES_SUMMARY.md))**:
  - **MikroTik 128 MB Flash & Multi-Page `aarch64` Linux**: Zero-crate `raisin-arm64` compiles all **56/56** stdlib modules for `aarch64-linux` (`p_align = 64 KiB` across `4K`/`16K`/`64K` kernels, ARMv8.0-A `ldaxr`/`stlxr` `0-SIGILL` baseline for Cortex-A53/A72, `AT_HWCAP`-gated ARMv8 Crypto + LSE `--cpu dispatch`, `0` `x18` clobbers), producing freestanding `raisin-pi-arm64` (**`235.8 KiB`**, `19.9×` smaller than `4.5 MiB` Rust), `attach` (**`7.1 KiB`**), and a `FROM scratch` RouterOS container bundle (**`247.5 KiB`**, `0.19%` of 128 MB flash!).
  - **Native Apple Silicon (`aarch64-apple-darwin`) Mach-O `MH_OBJECT` FFI**: Direct Ring-0 Mach-O `.o` writer (`0` Linux `svc #0`, `0` `x18`) linked with Apple `cc`/`ld` and executed natively on Apple Silicon with 100% bit-exact parity across `verify/conformance/slab_abi_v1.tsv` (`raisin_slab_kernel_arm64.o`) and FIPS 180-4 SHA-256 / NIST SP 800-38D AES-128-GCM / RFC 8439 ChaCha20-Poly1305 / CRC32-IEEE / NEON `eq_mask_u8` / atomics + `[u64; 4]` / `fsqrt` under BOTH `--cpu apple-silicon` AND `--cpu baseline`!
  - **x86-64 True `--cpu dispatch` Hardening & `12/13` Issues Closed (`#7`, `#8`, `#24`, `#25`, `#49`–`#56`)**: Fixed x86-64 `--cpu dispatch` across all 5 crypto/CRC/SIMD hot kernels + AVX2-gated `vzeroupper` (`0-SIGILL` verified live on Zen 4 `50.228` & EPYC 7B12 `50.55`: **`18.1×`** SHA-256 & **`223.5×`** CRC32C on EPYC under `--cpu dispatch`, **`517×`** CRC32C & **`8.2×`** SHA-256 on Zen 4!). Certified by `Proofs.V24Arm64Refinement.v24_all_sound` (external `leanchecker` + strict axiom allowlist), `252/252` regressions, `117/117` disk twins, `170/170` live pass mutants (`0` survivors, `100.00/100`).

It compiles directly in memory from multi-file `.rsn` → Arena AST → Auto-SoA `FlatSSA-MIR` → `<3 ms` always-on `i128`-DBM/Region/Alias Prover → linear-scan register-allocated **x86-64 / VEX AVX2 / EVEX AVX-512 3-segment ELF64** machine code (`ET_EXEC` `.text`/`.rodata`/`.bss` & `ET_REL`) — driven exclusively by native Ring-0 binaries (`raisin`, `raisin-verify`, and the self-hosted `.rsn` compiler in `bootstrap/raisin_self/`).

---

## Why Raisin

- **⚡ Sub-5 ms Direct Native Compilation & `4.56 ms` Self-Host Bootstrap (No LLVM, No `cc`/`ld` Spawn)**
  Compiles 300 LOC cold in **`1.10 ms`** (**`45×`** faster than `rustc -O3`, **`50×`** faster than `gcc -O3`), 2,000 LOC cold in **`4.99 ms`** (**`18.2×`** faster than `rustc -O3`, **`54.5×`** faster than `gcc -O3`), authenticated SHA-256 incremental rebuilds in **`0.81 ms`** (**`123×`** faster than Rattle's `<100 ms` target), and self-compiles its entire 6-module `.rsn` compiler (`Stage-1 → Stage-2`) in **`4.56 ms`** (`50.165`) / **`8.78 ms`** (`50.55`)!
- **🚀 Hardware-Roofline Execution Across Systems & General-Purpose Workloads (`B2`–`B9`)**
  Unified linear-scan GPR+XMM register allocator (`0` loop-body spills on `B2`, `B4`, `B5`, `B6`), first-class `Table<T>` **Auto-SoA**, static `@r` zero-alloc **Arenas**, `@fast_math` general DAG `vfmadd`/`vfmsub`, AVX-512 `vpclmulqdq` + 4-way `K=1024` hardware CRC32C folding, and freestanding Linux syscalls (`os::*`):
  - **B2 SoA Physics**: **`772.07 µs`** (**`195.57 GB/s`** on Zen 4) — **`6.49×`** faster than idiomatic `rustc -O3` AoS (`5,009.5 µs`) and **`3.00×`** faster than `gcc -O3` AoS (`2,317.1 µs`).
  - **B3 Castagnoli CRC32C**: **`0.076 µs`** (4 KiB) / **`51.51 µs`** (4 MiB, **`81.43 GB/s`**) on Zen 4 AVX-512 — **`3.75×`** faster than `libdeflate` (`193.1 µs`), **`5.62×`** faster than `gcc -O3` HW `crc32q` (`289.3 µs`), and **`394×`** faster than `rustc -O3` (`20,326 µs`). On EPYC AVX2 (`50.55`), **`184.52 µs`** beats `libdeflate` (`394.3 µs`) by **`2.14×`** and `gcc -O3` HW (`480.2 µs`) by **`2.60×`**.
  - **B4 Fresh 4 KiB Arena**: **`0.762 µs`** (🏅 #1 overall, zero heap allocs) — beats `gcc -O3` Arena (`0.790 µs`), `rustc -O3` `Vec` (`0.798 µs`), and `gcc -O3` `malloc` (`0.800 µs`).
  - **B5 Ray-Sphere Packet**: **`312.67 µs`** (`134.15 GB/s`, 0 loop spills, beating `gcc -O3` AoS `350.5 µs` & `rustc -O3` `427.1 µs`) and **`702.65 µs`** on EPYC AVX2 (virtual tie with hand-written `gcc -O3` SoA `701.8 µs` and **`3.2×`** faster than `rustc`/`gcc` AoS).
  - **B6 ExprC & B6-Rand (LFSR)**: **`48.80 µs`** on Zen 4 (**`1.93×`** faster than Wave-2 `94.20 µs`, 0 loop spills, parity with `gcc -O3` `48.47 µs`) and **`89.15 µs`** on EPYC (**`1.76×`** faster than `rustc -O3` `157.17 µs`); `B6-Rand` **`332.94 µs`** (`50.165`) / **`647.72 µs`** (`50.55`, beating `rustc -O3` `676.86 µs`).
  - **B8 4 MiB JSON Scanner & B9 262K HashMap**: Pure general-purpose `.rsn` workloads compiled with zero C glue — `B8` **`3.38 ms`** (`1.24 GB/s` on Zen 4; **`8.61 ms`** on EPYC, beating `rustc -O3` `9.84 ms`); `B9` **`5.52 ms`** on Zen 4 (🥈 #2 overall, **beating `rustc -O3` `5.67 ms`** and within 2% of `gcc -O3` `5.41 ms`).
- **🔬 Better Lean (`RaisinTT`) + End-to-End Lean 4.29 Certification**
  - **B7 1,000-Theorem Batch**: **`2.34 ms`** — **`9.12×`** faster than live **Anthropic `AnTT` Core** (`21.35 ms`), **`60.3×`** faster than live **Anthropic `AnTT` Surface** (`141.04 ms`), and **`812×`** faster than **`Lean 4.29`** (`1,900.39 ms`) on the exact 1:1 exported theorems.
  - **Formal Kernel & Live Verification (`v0.6`)**: **`493`** public (**`615`** total) `Init`-only Lean 4.29 theorems (`0 sorry`, `{propext, Classical.choice, Quot.sound}` only; **`+32`** new `V06Soundness` theorems covering Opt-1 MIR small-function inlining `inout`/aliased-arg/multiblock refinement, conservative `AliasClass::MayAlias` reset, Opt-3 fast prover 1-hop/direct-interval/RPO/`vreg_flags` soundness, and 2-address `blake3_g`/`sipround` + 7-round static message-schedule equivalence), **`164`** typed Anti-Cartesian linear cells across **`10`** multi-hop state machines, **`166/166`** shared-corpus Rust↔Lean trace conformance (`0` mismatches), **5-way `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` differential execution** across 3 Linux x86-64 hosts (`50.249` Zen 5, `50.165` Zen 4, `50.55` EPYC), **`134/134`** selectable exact-code twin regressions + **`71/71`** disk `.rsn` twin pairs, and **`70/70`** live compiler-pass fault-injection mutants killed (`0` survivors, **`204`** total kills, **`100.00/100`** composite score).
- **📦 `v1.0-sci` Industrial DataFrame v2, Zero-Copy SIMD I/O & Complete 8-Wave Scientific Stack — 856 Lean 4.29 Theorems & 145/145 Pandas 2.3.3 Parity ([`verify/GRAND_TABLE_V100_SCI.md`](verify/GRAND_TABLE_V100_SCI.md) · [`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`](docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md))**
  - **Ring-0 DataFrame v2 & Hardware SIMD Columnar I/O (`51` Total Stdlib Modules, `0` Failures Across 145 Pandas 2.3.3 Checks)**: `stdlib::dataframe_v2` (Arrow bit-packed `validity: MutSlice<u64>` null bitmaps, `fillna`/`ffill`/`bfill`/`dropna`, relational hash joins `inner`/`left`/`right`/`outer`/`semi`/`anti`, time-series `join_asof` backward/forward/nearest with tolerance, null-aware 9-metric Welford `groupby` & composite 2-key `groupby`, `pivot`/`melt`/`concat`/`drop_duplicates`, stable multi-key `sort_values`, `rolling_std`, exact Pandas `ewm_mean`, Hinnant civil `DateTime64`, vectorized Arrow `StrColV2` ops) and `stdlib::io_table` (`simd::eq_mask_u8`+`bit::ctz64` SIMD CSV/TSV parser & writer, NDJSON columnar extractor, checksummed `RIPC` v1 binary Arrow IPC serializer & fail-closed deserializer). Completes all **8/8 waves** (`Wave-13 v0.12` → `Wave-20 v1.0-sci`), certified by **`+28`** new Lean 4.29 theorems in [`V19Soundness.lean`](formal/Specs/V19Soundness.lean) (**`856`** public / **`991`** total, `0 sorry`, **`220/220`** reg, **`97/97`** disk twins, **`144/144`** live pass mutants, **`364`** total kills, `0` survivors, **`100.00/100`** formal score, **`75/75`** `b3ehive` stack certified; [`wave20_v100_sci_dataframe_io.json`](verify/waves/wave20_v100_sci_dataframe_io.json)).
- **🧪 `v0.18` `stdlib::{optimize,integrate,interpolate,signal,spatial}` — 828 Lean 4.29 Theorems & 201/201 SciPy 1.13.1 Parity ([`verify/GRAND_TABLE_V018.md`](verify/GRAND_TABLE_V018.md))**
  - **Ring-0 Complete SciPy Domains (`49` Total Stdlib Modules, `0` Failures Across 201 SciPy 1.13.1 Checks)**: `stdlib::optimize` (`bisect`/`brentq`/`ridder`/`newton_1d`, `minimize_scalar_golden`, `bfgs_minimize`, `nelder_mead`, LM `least_squares_lm_exp`, Tableau `linprog_simplex`, O(n³) Hungarian `linear_sum_assignment`), `stdlib::integrate` (`#39` `.rodata` GK15 adaptive `quad_gk15`, `simpson_uniform`, `romb_uniform`, `cumulative_trapezoid`, Dormand-Prince `rk45_integrate_2d`, stiff `bdf1_linear_sys`), `stdlib::interpolate` (Natural `cubic_spline_natural`, Fritsch-Carlson `pchip_build`, Cox–de Boor `bspline_eval`, 2D `bilinear_grid_eval`, `rbf_fit_1d`), `stdlib::signal` (6 windows incl. `win_kaiser` via `special::i0`, `fftconvolve_1d`, `firwin_lowpass`, `lfilter`, `sosfilt`/`sosfiltfilt`, `butter2_lowpass_sos`, `periodogram_boxcar`, `hilbert_analytic`, `detrend_linear`, `find_peaks_1d`), and `stdlib::spatial` (BLAS `dgemm` Gram `cdist_f64`, `pdist_f64`, balanced Arena `KdTree`, Andrew's 2D `convex_hull_2d`, Bowyer-Watson `delaunay_2d`). Certified by **`+28`** new Lean 4.29 theorems in [`V18Soundness.lean`](formal/Specs/V18Soundness.lean) (**`828`** public / **`963`** total, `0 sorry`, **`212/212`** reg, **`97/97`** disk twins, **`136/136`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave19_v018_scipy_domains.json`](verify/waves/wave19_v018_scipy_domains.json)).
- **📊 `v0.17` `stdlib::special` & `stdlib::stats` — 800 Lean 4.29 Theorems & 126/126 SciPy 1.13.1 Parity ([`verify/GRAND_TABLE_V017.md`](verify/GRAND_TABLE_V017.md))**
  - **Ring-0 SciPy Special & Stats (`44` Total Stdlib Modules, `0` Failures Across 126 SciPy 1.13.1 Checks)**: `stdlib::special` (`#39` 64B `.rodata` Lanczos & Bernoulli tables, `erf`/`erfc`/`erfcx`/`erfinv`/`erfcinv`/`ndtr`/`ndtri`, `gammaln`/`gamma`/`digamma`/`trigamma`/`gammainc`/`gammaincc`/`gammaincinv`/`betainc`/`betaincinv`/`binom`/`comb`, Bessel `j0`/`j1`/`jn`/`y0`/`y1`/`i0`/`i1`/`k0`/`k1`, `airy_ai`, AGM `ellipk`/`ellipe`, orthogonal polys, Halley `lambertw`, Euler-Maclaurin `zeta`, `exp1`, `expit`/`logit`/`logsumexp`/`softmax`/`entr`/`rel_entr`/`kl_div`) and `stdlib::stats` (18 distributions × `{pdf/pmf,logpdf,cdf,sf,ppf}`, `skew`/`kurtosis`/`zscore`/`sem`/`rankdata_avg`/`pearsonr`/`spearmanr`/`kendalltau_b`/`linregress`/`gaussian_kde_eval`, `ttest_1samp`/`ttest_ind`/`ttest_rel`/`mannwhitneyu`/`ks_1samp_norm`/`chisquare_gof`/`f_oneway`). Certified by **`+28`** new Lean 4.29 theorems in [`V17Soundness.lean`](formal/Specs/V17Soundness.lean) (**`800`** public / **`934`** total, `0 sorry`, **`204/204`** reg, **`97/97`** disk twins, **`128/128`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave18_v017_special_stats.json`](verify/waves/wave18_v017_special_stats.json)).
- **🌊 `v0.16` `stdlib::fft`, `stdlib::sparse` & `stdlib::random` ([`verify/GRAND_TABLE_V016.md`](verify/GRAND_TABLE_V016.md))**
  - **FFT, Sparse Krylov & Bit-Exact PRNG (`42` Total Stdlib Modules, `0` Parity Failures vs `scipy.fft`/`scipy.sparse`/Random123)**: `stdlib::fft` (Radix-2 Cooley-Tukey + O(N log N) Bluestein Chirp-Z for arbitrary/prime `N`, 1D & 2D `fft`/`ifft`/`rfft`/`irfft`, Makhoul O(N log N) `dct_ii`/`idct_ii`/`dct_iii`/`dst_ii`/`idst_ii`, `fftfreq`/`rfftfreq`/`fftshift`/`ifftshift`), `stdlib::sparse` (`CSR`/`CSC`/duplicate-merging `coo_to_csr`, `csr_to_csc`, `csr_transpose`, `csr_spmv`, `csr_spmm`, `csr_add`, `csr_ilu0`/`csr_ilu0_apply`, Krylov `csr_cg`/`csr_pcg_jacobi`/`csr_bicgstab`/`csr_gmres`/`csr_minres`), and `stdlib::random` (`SplitMix64`, 128-bit `Pcg64`, `Xoshiro256PP`, Random123-exact `Philox4x32-10` + 16 continuous/discrete samplers incl. Marsaglia-Tsang `gamma`, Cholesky `multivariate_normal`, Fisher-Yates `shuffle_u64`). Certified by **`+28`** new Lean 4.29 theorems in [`V16Soundness.lean`](formal/Specs/V16Soundness.lean) (**`772`** public / **`905`** total, `0 sorry`, **`198/198`** reg, **`97/97`** disk twins, **`122/122`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave17_v016_fft_sparse_random.json`](verify/waves/wave17_v016_fft_sparse_random.json)).
- **🧊 `v0.15` True N-D NumPy Tensor Engine (`ndarray_nd`, `ndarray_ops`) ([`verify/GRAND_TABLE_V015.md`](verify/GRAND_TABLE_V015.md))**
  - **General N-D Strided NumPy Engine (`39` Total Stdlib Modules, `0` Parity Failures vs NumPy 2.0.2 Across 1D–5D Tensors at `< 1e-11`)**: `stdlib::ndarray_nd` (`NdMeta` `ndim <= 8`, C/F-order contiguity, O(1)-alloc right-aligned broadcasting with stride-0 virtual axes, zero-copy `reshape`/`ravel`/`transpose`/`swapaxes`/`moveaxis`/`squeeze`/`expand_dims`/`slice_axis`, multi-dtype `NdF64`/`NdF32`/`NdI64`/`NdU64`/`NdBool`/`NdC64`, `arange`/`linspace`/`logspace`/`geomspace`/`meshgrid`/`diag`/`tril`/`triu`, broadcasted binary ufuncs, `concatenate`/`stack`/`vstack`/`hstack`/`split`/`tile`/`repeat`/`pad`/`roll`/`flip`/`rot90`) and `stdlib::ndarray_ops` (BLAS-backed batched N-D `matmul`, general `tensordot`, pair `einsum` lowering to `transpose` + `blas::dgemm` & 4D multi-head attention, `kron`/`outer`/`inner`/`cross`, axis & `nan*` reductions, `median`/`percentile`/`quantile`, `unique`/`searchsorted`/`isin`/`bincount`/`histogram`/`interp`/`convolve`/`correlate`/`diff`/`gradient`/`trapezoid`). Certified by **`+28`** new Lean 4.29 theorems in [`V15Soundness.lean`](formal/Specs/V15Soundness.lean) (**`744`** public / **`877`** total, `0 sorry`, **`192/192`** reg, **`97/97`** disk twins, **`116/116`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave16_v015_nd_numpy.json`](verify/waves/wave16_v015_nd_numpy.json)).
- **📐 `v0.14` Complete Pure-`.rsn` Core LAPACK (`linalg_factor`, `linalg_svd`, `linalg_eig`, `linalg_high`) ([`verify/GRAND_TABLE_V014.md`](verify/GRAND_TABLE_V014.md))**
  - **Complete Ring-0 LAPACK (`37` Total Stdlib Modules, `0` Parity Failures vs SciPy 1.13.1 / LAPACK 3.12 at `< 1e-11`)**: `stdlib::linalg_factor` (blocked `dgetrf`/`dgetrs`/`dgetri`, `dpotrf`/`dpotrs`/`dpotri`, symmetric indefinite `dsytrf_ldlt`/`dsytrs_ldlt`, Householder `dgeqrf`/`dorgqr`/`dormqr`, column-pivoted `dgeqp3`), `stdlib::linalg_svd` (`dgebrd`, thin tall & wide `dgesvd`/`dgesdd`, `svdvals`), `stdlib::linalg_eig` (`dsytrd`, Wilkinson-shifted implicit QL `dsteqr`, `dsyevd`, generalized SPD `dsygv`, upper Hessenberg `dgehrd`, Francis double-shift implicit QR `dgeev_eigvals` for real & complex-conjugate spectra), and `stdlib::linalg_high` (`pinv`, `lstsq`, `cond`, `matrix_rank`, `orth`, `null_space`, Higham Padé-[13/13] `expm` with `#39` `.rodata` coefficients, Denman-Beavers `sqrtm`, inverse scaling & squaring `logm`, tridiagonal `dgtsv`/`dptsv`, pivoted banded `dgbsv`). Certified by **`+28`** new Lean 4.29 theorems in [`V14Soundness.lean`](formal/Specs/V14Soundness.lean) (**`716`** public / **`849`** total, `0 sorry`, **`186/186`** reg, **`97/97`** disk twins, **`110/110`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave15_v014_core_lapack.json`](verify/waves/wave15_v014_core_lapack.json)).
- **🧵 `v0.13` Multi-Core Parallel BLAS (`#8` Native Atomics + Freestanding Linux Threads/Futex) & Low-Precision AI-GEMM ([`verify/GRAND_TABLE_V013.md`](verify/GRAND_TABLE_V013.md))**
  - **Language & Backend (`#8` Atomics/Threads)**: Hardware `atomic::{load,store,fetch_add,cas}_{u32,u64}` + `atomic::fence` (`lock xadd`/`lock cmpxchg`/`mfence`, proven bounds/mutability/no-UAF), freestanding Linux `os::{thread_spawn_raw,thread_exit,futex_wait,futex_wake}` (`SYS_clone`/`SYS_exit`/`SYS_futex`), `F16C` (`vcvtph2ps`/`vcvtps2ph`), `AVX512_VNNI` (`vpdpbusd`), `AVX512_BF16` (`vdpbf16ps`), and 9-bit runtime `CPUID` dispatch.
  - **Concurrency & AI-GEMM Stdlib (`33` Total Stdlib Modules, `0` Bit-Exact Parity Failures vs NumPy 2.0.2)**: `stdlib::sync` (SpinLock, 3-state FutexMutex, Generation Barrier, CountDown Latch, lock-free SPSC Ring), `stdlib::parallel` (disjoint worker BLIS `dgemm_mt`/`sgemm_mt` & NUMA first-touch), and `stdlib::blas_ai` (bit-exact `f16`/`bf16` conversions, `hgemm`, `shgemm`, `sbgemm`, `igemm_i8_i32`, VNNI `igemm_u8_i8_i32`, `sgemm_batched`/`dgemm_batched`). Certified by **`+28`** new Lean 4.29 theorems in [`V13Soundness.lean`](formal/Specs/V13Soundness.lean) (**`688`** public / **`820`** total, `0 sorry`, **`180/180`** reg, **`97/97`** disk twins, **`104/104`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave14_v013_parallel_ai_gemm.json`](verify/waves/wave14_v013_parallel_ai_gemm.json)).
- **🔢 `v0.12` Complete 4-Prefix Netlib BLAS (`S`/`D`/`C`/`Z`), Full C99 `libm`, Quake III `Q_rsqrt` & `#39` 64B-Aligned `.rodata` Numeric Slices ([`verify/GRAND_TABLE_V012.md`](verify/GRAND_TABLE_V012.md) · [`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`](docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md))**
  - **Language & Backend (`#39` Closed)**: 64-byte aligned `.rodata` constant numeric slices (`const T: Slice<f32|f64|u64|...> = [...]` with static `.len` & `Aligned64` proofs on both `ET_EXEC` & `ET_REL`), zero-memory `MirInst::BitCast` (`movd`/`movq`) + Quake III `Q_rsqrt` (`0x5f3759df` / `0x5fe6eb50c7b537a9`), plus AVX2/AVX-512 `vfmaddsub231ps`/`vfmaddsub231pd` and `rsqrtss` encoders.
  - **Full Freestanding C99 `libm` & 4-Prefix Netlib BLAS (`30` Total Stdlib Modules, `0` Parity Failures vs NumPy 2.0.2 / SciPy 1.13.1)**: `stdlib::math` (full C99 `libm`: `pow`/`cbrt`/`hypot`/`expm1`/`log1p`/`log2`/`log10`/`tan`/`asin`/`acos`/`atan`/`sinh`/`cosh`/`asinh`/`acosh`/`atanh`/`frexp`/`ldexp`/`nextafter`/`fmod`/`remainder`/`trunc`/`round`/`copysign`/`isnan`/`isinf`), `stdlib::complex` (`Complex32`/`Complex64` + Smith's division + transcendentals), `stdlib::blas_ext` (strided `incx`/`incy` L1, Banded/Packed L2, Blocked L3), and `stdlib::blas_complex` (full `C`/`Z` L1/L2/L3 + 3M Gauss BLIS `cgemm`/`zgemm`). Certified by **`+28`** new Lean 4.29 theorems in [`V12Soundness.lean`](formal/Specs/V12Soundness.lean) (**`660`** public / **`792`** total, `0 sorry`, **`172/172`** twin regressions, **`93/93`** disk twins, **`98/98`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave13_v012_blas_complete.json`](verify/waves/wave13_v012_blas_complete.json)).
- **🧮 `v0.11` Pure-`.rsn` Complete BLAS + NumPy/SciPy/Pandas Stack, 0-Spill Vector RegAlloc, Runtime Dispatch & 23-Issue Closure ([`verify/GRAND_TABLE_V011.md`](verify/GRAND_TABLE_V011.md) · [`docs/V011_BLAS_BLUEPRINT.md`](docs/V011_BLAS_BLUEPRINT.md) · [`docs/learn/blas_numpy_scipy_pandas_jedec_1to1.md`](docs/learn/blas_numpy_scipy_pandas_jedec_1to1.md))**
  - **Complete Numerical Stdlib (`27` Total Stdlib Modules, `0` Parity Failures vs NumPy 2.0.2 / SciPy 1.13.1 / Pandas 2.3.3)**: `stdlib::blas` (Level 1 `11×2`, Level 2 `7×2`, Level 3 `6×2`, plus OpenBLAS/MKL/cuBLAS superset `6×2` with GotoBLAS/BLIS 5-loop Arena micro-panel packing & JEDEC 4K-skew strides `1024 -> 1040`, `512 -> 520`), `stdlib::ndarray` (zero-copy views & zero-alloc contiguous broadcasting), `stdlib::linalg` (`cholesky`, `cho_solve`, `lu_factor`/`lu_solve`, `solve`, `det`, `inv`, `qr`, `solve_triangular`), `stdlib::dataframe` (Arrow-style contiguous `StrCol`, SIMD compare+`ctz64` predicates `#37`, hash GroupBy `#45`, rolling/cov/corr/stable `argsort`), `stdlib::math` (hardware `sqrtss`/`sqrtsd` + transcendentals `#38`), and `stdlib::hashmap` (`fnv1a_bytes`, `hm_get` `#45`).
  - **0-Spill 28-ZMM / 12-YMM Vector RegAlloc, `--cpu dispatch` (`#7`) & DWARF v4 `--debug-info` (`#9`)**: Unified linear-scan YMM/ZMM allocator (`zmm16..31, zmm4..15`) + `opt.rs` SIMD copy-coalescing emit **24** `vfmadd231ps`/`vfmadd231pd` (`12×32`/`12×16` AVX-512) and **8** `vfmadd231ps`/`vfmadd231pd` (`4×16`/`4×8` AVX2) per `K`-loop iteration with **`0` vector stack spills** and **`0` reg-to-reg vector moves** (`objdump -d` audited). `--cpu dispatch` embeds safe `CPUID`+`OSXSAVE`+`XGETBV` runtime selection in **`32.0 KiB`** (`35.1 KiB` with DWARF v4 `.debug_line`, `25.6 KiB` `ET_REL` `.o`; **`39.9–40.5 ms`** full numerical stack cold compile); fixed `--cpu scalar|avx2|avx512` targets statically prune dead wider-ISA helpers.
  - **23 Community Issues Closed (`#23`, `#26`–`#38`, `#40`–`#48`) & Certified in Lean 4.29**: Prover/frontend/backend fixes (`#23` post-state `inout` `ensures`, `#26` multi-slice `ProductBound`, `#31`/`#33` interval mul + intersection, `#32`/`#48` dominator back-edge + unsigned widen, `#42`/`#44` returned struct/slice provenance, `#43` contract overflow check, `#47` LICM preheader reachability) certified by **`+28`** new theorems in [`V11Soundness.lean`](formal/Specs/V11Soundness.lean) (**`632`** public / **`762`** total Lean theorems, `0 sorry`, `0 warnings`, **`164/164`** twin regressions, **`89/89`** disk twins, **`92/92`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave12_v011_blas.json`](verify/waves/wave12_v011_blas.json)).
- **💎 `v0.10` Minimalist High-Leverage Hardening & Pareto Performance ([`verify/GRAND_TABLE_V010.md`](verify/GRAND_TABLE_V010.md) · [`docs/V010_MINIMALIST_BLUEPRINT.md`](docs/V010_MINIMALIST_BLUEPRINT.md))**
  - **6 Minimalist Pareto Performance Levers (`P-01`–`P-06`, Live Zen 4 `95.169.166.5` Silicon Verified)**: `O(K*(F+A))` prefix-sum `finalize_relaxed` accelerates `tools/raisin_lean/main.rsn` (7.3K LOC) cold compilation **`10.4×–11.5×`** (`1,022 ms -> 89.04–98.08 ms`, **`52.3×`** `codegen_us`); `vzeroupper` before `Call`/SHA-NI lifts AVX-512 SHA-256 1K **`+42.8%`** (`1,767.2 -> 2,523.0 MB/s`) alongside single-instruction `cmp_rm64` bounds checks; Granlund–Montgomery `MulHiU64` constant `u64` `Div`/`Rem` runs **`3.18×–3.56×`** faster (`1,760–1,991 M/s` vs `550–571 M/s` hardware `div`); STLF-free direct-register param prologues + sparse stack slots deliver **`465–485 M calls/s`** (`2.06 ns/call`); natural-loop 64-bit LICM hoists `movabs` constants out of hot loops; and zero-`MirType` `u64` hardware primitives (`simd::eq_mask_u8`, `bit::ctz64`, `mem::prefetch_r0`) accelerate 4 MiB JSON quote scanning **`4.14×–4.51×`** (`9.13–10.37 GB/s` vs `2.19–2.30 GB/s` scalar loop).
  - **Sibling P0 Soundness, ABI, Frontend & Stdlib Sealing (`S1`–`S5`, `A1`–`A12`, `M1`–`M8`, `B2`–`B5`)**: Eliminated unchecked `!fits` `ProductBound` & tautological `u8` `.min(phi)`, aliasing `inout` call-contract leakage & callee struct-field `ensures`, RaisinTT flat-Nat precedence `(a+b)*c`, O3 Peephole A & non-GPR/multi-var CMOV miscompiles, width-exact C-ABI `inout` stores (`dword ptr`), 9th+ float stack arg spills, `ET_REL` `STB_LOCAL` helper visibility + C99 header keyword sanitization, `E_BAD_MAIN_SIG`, nested struct SROA assign, single-eval `base[lo..]`, `for` bound snapshots, payload-enum `==` & `float <-> bool` cast rejection, RFC 3550/8285 SRTP CSRC+extension AAD (`stdlib::webrtc_stun`), TLS 1.3 `key_share`/record hardening, and strict X.690 DER (`stdlib::crypto_p256`). Certified with **`+24`** new Lean 4.29 theorems in [`V10Soundness.lean`](formal/Specs/V10Soundness.lean) (**`604`** public / **`734`** total Lean theorems, `0 sorry`, **`152/152`** twin regressions, **`81/81`** disk twins, **`84/84`** live pass mutants, `0` survivors, **`100.00/100`** formal score; [`wave11_v010_silicon.json`](verify/waves/wave11_v010_silicon.json)).
- **🛡️ `v0.9` Community Issue Hardening, Orthogonal x86-64 ISA Decoupling & AVX2 4-Block ChaCha20/AEAD ([`verify/GRAND_TABLE_V09.md`](verify/GRAND_TABLE_V09.md))**
  - **Orthogonal ISA & AVX2 Crypto (`#7`)**: Decoupled `CpuFeatures` (`--cpu auto|scalar|avx2|avx512`, `--cpu-features +sha,-vpclmul`), `0`-spill 16-YMM AVX2 4-block ChaCha20/AEAD (**`3,224–3,257 MB/s`** ChaCha20 = **`6.2×`** vs scalar; **`1,385–1,408 MB/s`** AEAD = **`3.17×`** vs scalar), decoupled AVX2+SHA-NI (**`2,470 MB/s`** SHA-256 = **`9.28×`** vs scalar), Skylake-SP safe `-sha,-vpclmul` (`0` illegal ops), and pure baseline `--cpu scalar` (`0` SSE4.2/AVX ops), all silicon-verified at `0`-byte parity on Zen 4 (`95.169.166.5`; [`wave10_v09_multi_host.json`](verify/waves/wave10_v09_multi_host.json)).
  - **Correctness, Prover, Interop & Ergonomics (`#6`, `#8`–`#21`)**: RFC 8489 20-byte plain Chromium/Firefox STUN Binding (`100–116 M/s`) + sequential TLV `FINGERPRINT` (`#6`); fixed `#19` multi-use compare-branch/CMOV elision & shared-block `cmov_skip`; true short-circuit `&&`/`||` CFG lowering (`#14`); strict `const` type/range checks (`#18`); hygienic contract folding, by-value `mut` entry snapshots, monotone 2D row-major `y * w + x`, tail sub-slice `s[6..]` length propagation, and struct-field contracts `self.cells[y * self.w + x]` (`#11`, `#12`, `#16`, `#20`, `#21`); iterative heap-frame `RefEval` (`--recursion-limit 8192`, `#17`); `build.rs`-fingerprinted cache keys (`#13`); `E_NO_MAIN` (`#10`); deduplicated caret diagnostics (`#15`); `@must_use` & bidirectional literal inference (`#8`); PIE-clean `.note.GNU-stack` `ET_REL`, `--symbols` on `ET_EXEC` (`+2.8 KiB`), and `--emit header` C99 FFI generation (`#9`). Certified with **`+24`** new Lean 4.29 theorems in [`V09Soundness.lean`](formal/Specs/V09Soundness.lean) (**`580`** public Lean theorems, `0 sorry`, **`144/144`** twin regressions, **`78/78`** live pass mutants, `0` survivors, **`100.00/100`** formal score).
- **🌐 `v0.8` CPU-Pooled WebRTC & STUN Hardware Acceleration ([`verify/GRAND_TABLE_V08_WEBRTC.md`](verify/GRAND_TABLE_V08_WEBRTC.md))**
  - **Language & Backend (`v0.8`)**: Freestanding Linux CPU affinity `os::pin_cpu` (`SYS_sched_setaffinity`), zero-stack AVX-512 `vpclmulqdq` CRC-32C + SSE4.1/PCLMULQDQ IEEE 802.3 CRC-32 (`crc::crc32c_slice`, `crc::crc32_ieee`), zero-copy fused single-pass RFC 8439 AVX-512BW ChaCha20-Poly1305 AEAD (`crypto::aead_chacha20_poly1305_{seal,open}`), zero-STLF SHA-NI & ZMM stack-arena zeroing, and `stdlib::webrtc_stun` (`23` stdlib modules) verified differentially (`ref_eval == scalar == avx2 == avx512`, `0`-byte diff 3-way RFC parity) across **4 physical Linux hosts (`50.249` Zen 5, `50.165` Zen 4, `50.55` EPYC, `95.169.166.5` 7950X WAN VPS)** and 3-round Carbon audit (**`GO: 0 P0 / 0 P1`**; [`wave9_v08_webrtc_stun.json`](verify/waves/wave9_v08_webrtc_stun.json)).
  - **Headline Numbers (`50.249` Zen 5 vs Fair Rust `ring` ASM & Python 3.12 OpenSSL)**: **`49 ms`** cold compile (**`102.3×`** vs Rust `5,012 ms`, `228 KiB` zero-libc binary), **`6.13 M/s`** RFC 8489 STUN Auth+FP (**`2.40×`** vs Rust `2.55 M/s`, **`19.2×`** vs Python; **`2.78×–2.88×`** on Zen 4 & 7950X VPS), **`45.85–47.55 GB/s`** WebRTC SCTP CRC-32C (**`64.4×`** vs safe Rust LUT, **`2,282×`** vs Python), **`3,756–3,857 MB/s`** 1,200B DTLS-SRTP AEAD (**`1.38×–1.42×`** vs Rust `ring` BoringSSL AVX-512 ASM, **`13.9×`** vs Python), **`58.60–59.04 Gbps`** live 8-core 64-peer SFU (**`+12.2%`** vs Rust `52.25 Gbps`, **`4.30×`** vs Python `13.62 Gbps`), and **`1,672.4 kRPS`** live 8-core UDP STUN (`P99 0.1517 ms`, **`424 KiB` PSS** — **`+10.8%` kRPS / `-11.4%` P99 / `1.85×` smaller PSS** vs Rust `1,509.3 kRPS` and **`2.87×` kRPS / `76.6×` smaller PSS** vs Python `581.9 kRPS`).
- **🏛️ `v0.7.1` Pure-`.rsn` Native Lean 4.29 Independent Kernel Proof Checker (`tools/raisin_lean/` · [`verify/GRAND_TABLE_V071.md`](verify/GRAND_TABLE_V071.md))**
  - **Zero-Libc Freestanding ELF64 (`448 KiB`, `0` Shared Libs — `424×` Smaller Than Lean 4.29's `185.6 MiB` Runtime)**: 7 pure-`.rsn` modules (`7,298` LOC: `arena_layout`, `bignat`, `level`, `whnf`, `checker`, `parser`, `main`) compiled directly by `raisin` (`O3 AVX-512` / `O3 Scalar`) into a single statically freestanding x86-64 ELF64 binary (`raisin-lean`) that independently typechecks full Lean 4.29 kernel `.export` proofs from the empty environment — no `libc`, no C/C++, no Rust runtime!
  - **Self-Certifying Loop & `6,539 decls/s` on Zen 5 (`50.249`)**: Independently verifies **all `11,197` transitive declarations (`7.32M` hash-consed `Expr`s)** across all 4 real Lean 4.29 proof suites in **`1,712.4 ms`** under `--strict-axioms` (exact AST pinning of `{propext, Classical.choice, Quot.sound}` only): `V06Soundness` (`2,125` decls, **`173.3 ms`**), `V07Soundness` (`2,689` decls, **`456.0 ms`**), `AntiCartesian` (`4,309` decls incl. 3 mutual `2 4 2` blocks + nested `Lean.Syntax`, **`933.6 ms`**), and **`V071Soundness` itself (`2,074` decls, `149.5 ms`)**! Diff-verified OFAT ablations confirm **`68.4×`** speedup on `V06` from 64K `DAG_MEMO_OFF`, **`1.47×`** on `V07` from split-epoch ground caching, and **`2.19×`** from Raisin's `O3` optimizer.
  - **3-Round Adversarial Carbon Security Sign-Off (`GO: 0 P0 / 0 P1 / 0 P2`)**: Zero finite probes (`9` universal symbolic Peano equations over FVars + `6` hardware SHA-NI 256-bit SHA-256 transitive structural Merkle DAG pins), complete normal/reflexive/mutual/nested inductive & recursor verifier, three-regime `Prop`/`Maybe-Prop`/`Type` large-elimination gate, dense non-zero `BLK_POS_VIS` strict positivity, strict RFC-3629 UTF-8, **`39/39`** adversarial torture suite ([`verify/tests/lean4_torture_20.sh`](verify/tests/lean4_torture_20.sh)), and **`+30`** new Lean 4.29 theorems in [`V071Soundness.lean`](formal/Specs/V071Soundness.lean) (**`556`** public / **`686`** total, `0 sorry`, `0 warnings`, `39/39` `b3ehive` gates; [`wave8_v071_50249.json`](verify/waves/wave8_v071_50249.json)).
- **⚡ `v0.7` Hardware-Accelerated Cryptography, Backward Live-Root DCE, `disp32` Addressing & Production TLS 1.3 Stack ([`verify/GRAND_TABLE_V07.md`](verify/GRAND_TABLE_V07.md))**
  - **Language & Compiler (`v0.7`)**: Unaligned Big-Endian `mem::load_u{16,32,64}_be` / `store_u{16,32,64}_be`, `MulHiU64`, overlap-safe zero-GPR-clobber SIMD `MemCopy` (`1..=256B`), `StaticProven` direct `[base + disp32]` addressing, hardware SHA-NI `Sha256Compress`, AVX-512 16-block `ChaCha20Xor` + 8-way radix-`2^26` / 2-way `Poly1305`, backward mark-sweep live-root DCE, whole-function Struct SROA, Cooper–Harvey–Kennedy dominators, Cast/Copy dead-operand coalescing, and whole-program DFE.
  - **Pure-`.rsn` RFC Cryptography Stdlib (`22` stdlib modules)**: `stdlib::crypto_sha256`, `stdlib::crypto_chacha`, `stdlib::crypto_x25519` (`82 µs` Zen 5), `stdlib::crypto_p256` (`105 µs` CT 4-comb sign / `171 µs` Jacobian inversion-free verify), and `stdlib::crypto_tls13` (RFC 8446 strict; `5,617.6 MB/s` 16 KiB ChaCha20-Poly1305 AEAD, **`1.57×`** faster than Rust `ring`), certified by **`+33`** new Lean 4.29 theorems in [`V07Soundness.lean`](formal/Specs/V07Soundness.lean) (**`526`** public / **`655`** total, `0 sorry`, `0 warnings`, `35/35` `b3ehive` gates; [`wave7_v07_50249.json`](verify/waves/wave7_v07_50249.json)).
- **⚡ `v0.6` Certified `A1 + A3` — Sound MIR Small-Function Inlining, Register-Resident Crypto & Fast RPO Prover ([`verify/GRAND_TABLE_V06.md`](verify/GRAND_TABLE_V06.md))**
  - **Opt-1 MIR Inlining + Zero-Arena Register-Resident BLAKE3/SipHash (`A1`)**: Acyclic single- & multi-block inlining with `arg_unique` copy-setup (eliminating `f(z, z)` aliasing) and conservative `AliasClass::MayAlias` reset accelerates **`RFC SipHash-2-4` 96B** to **`36.26–40.82 M ops/s`** (**`4.02×–4.38×`** over v0.5, matching/beating `gcc -O3` `39.40` & `rustc -O3` `40.26`) and **`RFC BLAKE3-256` 256B** to **`4.25–4.29 M ops/s`** (**`3.24×–10.69×`**, reaching `90.3%` of `gcc -O3` `4.75`) on Zen 5 (`50.249`) while staying 100% `@verify(strict)`.
  - **Opt-3 Fast Static Prover (`A3`)**: Reverse-Post-Order priority-heap fixpoint, in-place lattice meet/widen, dense `vreg_flags` O(1) `kill_vreg`, FNV-1a `FastMap`, `u128` `RegionSet`, and cached-consistency + 1-hop + direct-interval `proves_diff_fast` cut prover latency to **`6.13–8.00 ms`** (**`3.51×–18.6×`** faster), keeping full cold compilation at **`31.50 ms`** (**`3.1×–4.2×`** faster than `gcc`/`rustc`) and freestanding static binaries at **`96 KiB`** ([`wave6_v06_50249.json`](verify/waves/wave6_v06_50249.json)).
- **🌐 `v0.5` Native Bare-Metal RPC, Zero-Parse LE Memory & Hardware Rotate ([`verify/GRAND_TABLE_V05.md`](verify/GRAND_TABLE_V05.md))**
  - **Zero-Parse Unaligned LE Byte-Memory & Single-Instruction `ROL`/`ROR`**: Dedicated `mem::load_u16_le`/`u32_le`/`u64_le` (`MOVZX 0F B7` / `MOV`, DBM `[0, 65535]` seeding), `mem::store_u16_le`/`u32_le`/`u64_le` (`66 [REX] 89` with wrap-safe `@verify(checked)` guard), and `bit::rotl32`/`rotr32`/`rotl64`/`rotr64` (`C1`/`D3` imm8 & `CL`) deliver **`3.35×–12.63×`** CRC-16 speedup and **`2.94×–3.35×`** SipHash-2-4 speedup over v0.4 software shifts across Zen 5, Zen 4, and EPYC.
  - **Freestanding Linux `sendmmsg`/`recvmmsg` + `SO_REUSEPORT` + `fork`/`wait4`**: 11 zero-libc syscalls (`os::monotonic_ns`, `os::udp_bind`/`local_port`/`sendto`/`recvfrom`/`sendmmsg`/`recvmmsg`/`poll`, `os::fd_close`, `os::fork`, `os::waitpid`) achieve **`508.14 kRPS`** (Zen 5) / **`200.82 kRPS`** (Zen 4) / **`59.38 kRPS`** (EPYC) on 64-packet loopback UDP RPCs — matching `gcc -O3` glibc `sendmmsg` (`510.09` / `201.20` / `59.44 kRPS`), beating `rustc -O3` `std::net::UdpSocket` (`+4.6%` / `+16.7%` / `+2.5%`), compiling **`6×–8×` faster** (`15.93 ms` on Zen 5), and producing **`44 KiB`** static freestanding binaries (**`8.2×`** smaller than stripped `rustc`, **`15.9×`** smaller than stripped `gcc -O3 -static`).
  - **Verified `stdlib::net` RFC Crypto**: `@verify(strict)` 256-entry CRC-16/CCITT-FALSE LUT, Aumasson-Bernstein SipHash-2-4 + branchless `normalize_nonzero_mac`, and single/multi-chunk Merkle BLAKE3-256 + KDF (`hsrp_derive_siphash_key`), audited via 2-round Carbon Grill ([`carbon_grill_v05_rpc.md`](docs/grills/carbon_grill_v05_rpc.md)) and 3-host receipts ([`wave5_v05_50249.json`](verify/waves/wave5_v05_50249.json), [`wave5_v05_50165.json`](verify/waves/wave5_v05_50165.json), [`wave5_v05_5055.json`](verify/waves/wave5_v05_5055.json), [`wave5_conformance.json`](verify/waves/wave5_conformance.json)).

---

## Unified `.rsn` in 60 Seconds

Multi-file `import`, byte-strings `b"..."`, sub-slices `buf[lo..hi]`, payload `enum`s, bounded generics, Auto-SoA `Table<T>`, `@r` Arenas, freestanding Linux `os::*` syscalls, mechanized `RaisinTT` theorems, and `@test` harnesses all live cleanly in **one `.rsn` language**:

```rust
module physics_and_proofs;

// 1. Native RaisinTT proofs checked deterministically & exportable 1:1 to Lean 4.29
theorem soa_stride_bytes : (3 * 4 + 3 * 4 + 3 * 4) == 36 := by refl;
theorem xor_roundtrip(a: u32, mask: u32) : ((a ^ mask) ^ mask) == a := by bv_norm;
theorem loop_in_bounds : dbm([(0, 1, -1), (1, 2, 0)] |- (0, 2, -1)) := by dbm_decide;

// 2. Law-1 Auto-SoA Table<Particle>: flattened into contiguous 64B-aligned columns
struct Vec3 { x: f32, y: f32, z: f32 }
struct Particle { pos: Vec3, vel: Vec3, mass: f32 }

@fast_math
@export("raisin_physics_step")
fn physics_step(n: u64, dt: f32, p: inout Table<Particle>) -> void
    effect(pure)
    requires(p.len >= n)
{
    // Always-on <3ms prover eliminates 100% of bounds checks & certifies AVX-512/AVX2 vectorization
    for i in 0..n {
        p[i].pos.x = p[i].pos.x + p[i].vel.x * dt;
        p[i].pos.y = p[i].pos.y + p[i].vel.y * dt;
        p[i].pos.z = p[i].pos.z + p[i].vel.z * dt;
    }
}

// 3. First-class @test executed differentially across RefEval(O0/O2/O3) == Native(Scalar/AVX2/AVX-512)
@test
fn test_physics_arena_zero_alloc() -> u64 effect(pure) {
    arena scratch(65536u64) {
        let p = scratch.alloc_table::<Particle>(17u64); // Odd length exercises EVEX {k1} masked tail
        for i in 0..17u64 {
            p[i].pos.x = 1.0f32;
            p[i].vel.x = 2.0f32;
        }
        physics_step(17u64, 0.5f32, p);
        if p[16u64].pos.x == 2.0f32 { return 0u64; }
    }
    return 1u64;
}
```

### Language Ergonomics & Developer Guide

New to `.rsn`? Read the **[10-Minute Language Usability & Developer Guide (`docs/GUIDE.md`)](docs/GUIDE.md)** and run the verified starter programs in [`examples/`](examples/):

- **General-Purpose, Bare-Metal Networking & Interactive App Ready (`v0.5`)**: Multi-file hygienic `import` (module-scoped `const`/`fn`/`struct`/`enum` shadowing + CWD-independent `stdlib::` discovery & `--stdlib <dir>`), `.rodata` string/byte literals, `const`, `loop`/`break`/`continue`, `|` or-patterns, zero-cost `impl` inherent methods & associated constructors (`Type::new(...)`), generic `enum`s (`Option<T>`, `Result<T, E>`), sub-slices `s[lo..hi]`, generalized `inout` (scalars, enums, structs, mutable fields), unaligned LE `mem::load_u*_le`/`store_u*_le`, hardware `bit::rot*`, freestanding Linux UDP/RPC (`sendmmsg`/`recvmmsg`/`SO_REUSEPORT`/`fork`/`wait4`) & interactive TUI `os::*` syscalls, and **17 standard library modules** (`stdlib::net`, `stdlib::option`, `stdlib::result`, `stdlib::ringbuf`, `stdlib::os`, `stdlib::buf`, `stdlib::str`, `stdlib::hashmap`, `stdlib::json`, `stdlib::slice`, `stdlib::arena`, `stdlib::soa`, `stdlib::simd`, `stdlib::crc`, `stdlib::math`, `stdlib::crypto_hash`, `stdlib::algorithms`).
- **Runnable Starters**:
  - [`examples/01_basics_types_and_match.rsn`](examples/01_basics_types_and_match.rsn) — types, SROA structs, exhaustive `match`, `@verify(strict)` vs `@verify(checked)`, `main()`, `@test`
  - [`examples/02_arena_soa_and_simd.rsn`](examples/02_arena_soa_and_simd.rsn) — Auto-SoA `Table<T>`, portable `v8f32` SIMD, lexical `arena`, `lease`, `reset()`, C-ABI `@export`
  - [`examples/03_proofs_traps_and_lean.rsn`](examples/03_proofs_traps_and_lean.rsn) — inline `RaisinTT` `theorem ... := by ...;` proofs, Lean 4.29 export, `@expect_trap`
  - [`examples/04_cli_json_tool.rsn`](examples/04_cli_json_tool.rsn) — multi-file `import`, `.rodata` strings, sub-slices, JSON scanner, freestanding Linux `os::*` I/O
  - [`examples/05_generics_and_payload_enums.rsn`](examples/05_generics_and_payload_enums.rsn) — bounded generics `<T>`, payload `enum`s, `ArenaBuf<T>`, `HashMap64`
  - [`examples/06_design_patterns_and_tui.rsn`](examples/06_design_patterns_and_tui.rsn) — **all 14 classic & systems design patterns** (Builder, Factory, Arena/Lease RAII, Zero-Copy View, Auto-SoA ECS, Adapter/Cursor, FSM, Static Strategy, Command + `RingBuf<T>`, Visitor, Iterator, Observer, `Option<T>`/`Result<T, E>`, Interactive TUI Event Loop; see [`docs/V04_SPEC_AND_PATTERNS.md`](docs/V04_SPEC_AND_PATTERNS.md))

---

## Self-Hosting 3-Stage Fixed-Point Bootstrap

Raisin v0.3 includes a **modular 6-file self-hosted compiler written purely in `.rsn`** ([`bootstrap/raisin_self/`](bootstrap/raisin_self/): `lexer.rsn`, `parser.rsn`, `prover.rsn`, `codegen_x86.rsn`, `elf64.rsn`, `main.rsn`) with canonical lexicographically sorted symbol emission (`canonSort_perm_eq`), zero timestamps, zero build paths, and direct 3-segment Linux x86-64 ELF64 output.

Verified live on **both** `sansha-165` (Zen 4 AVX-512) and `sansha-55` (EPYC Zen 2 AVX2) ([`wave3_bootstrap_50165.json`](verify/waves/wave3_bootstrap_50165.json), [`wave3_bootstrap_5055.json`](verify/waves/wave3_bootstrap_5055.json)):
- **`Stage-0` → `Stage-1`**: `sha256 = 8942d881e6d5237e856723304f1050d44bde26f465bbdac73a341a61145a52b9` (cross-host identical)
- **`Stage-1` → `Stage-2`**: `sha256 = 6a26d5734211ae07cbbd091130071f54e88cf5d0aae2f112cd7134a96c128593` (`131,690` bytes, **`4.56 ms`** on `50.165` / **`8.78 ms`** on `50.55`)
- **`Stage-2` → `Stage-3`**: `sha256 = 6a26d5734211ae07cbbd091130071f54e88cf5d0aae2f112cd7134a96c128593` (**BIT-EXACT FIXED-POINT `Stage-2 == Stage-3` across BOTH hosts!**)
- **External Program Parity**: `raisin-stage2` compiles 3 unseen external `.rsn` programs (`ext1_fib`, `ext2_collatz`, `ext3_cli_arena` with `Arena` + `SubSlice` + `os::stdout_write`) matching `Stage-0` stdout and exit codes identically.

---

## Unified Benchmark & Assurance Grand Table

Mechanically rendered and verified via Ring-0 native `raisin table --schema v03 --verify` (canonical output saved in [`verify/GRAND_TABLE_V03.md`](verify/GRAND_TABLE_V03.md); Wave-2 archive preserved in [`verify/GRAND_TABLE.md`](verify/GRAND_TABLE.md)) from live pinned (`taskset -c 0`, ABBA/BAAB interleaved, `P1-03` NaN/canary/4 MiB/odd-tail verified) measurements on:
- **`50.165`**: AMD Ryzen 9 7945HX (16C/32T Zen 4, **AVX-512** + `vpclmulqdq`), `Lean 4.29.0`, `libdeflate`, live built `anthropics/rattle` `AnTT`.
- **`50.55`**: AMD EPYC 7B12 (64C Zen 2, **AVX2** + `pclmulqdq`), `libdeflate`.

All 18 comparable numeric metrics sit side-by-side in **one single unified table**; every column is independently ranked (`🏅` 1st, `🥈` 2nd, `🥉` 3rd, competition ranking `1, 1, 3`).

| System / Compiler Version | B1 300L O3 (ms) ↓ | B1 2KL O3 (ms) ↓ | B1 Incr (ms) ↓ | B2 Physics (µs) ↓ | B3 CRC 4K (µs) ↓ | B3 CRC 4M (µs) ↓ | B4 Arena (µs) ↓ | B5 RayTrace (µs) ↓ | B6 ExprC (µs) ↓ | B6-Rand (µs) ↓ | B8 JSON 4M (µs) ↓ | B9 HashMap 262K (µs) ↓ | B10 SelfHost (ms) ↓ | B7 1K Thms (ms) ↓ | Lean Thms ↑ | Typed Cells ↑ | Machines ↑ | Mut Kills ↑ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin v0.3 Wave-3 (50.165 AVX-512)** | 🥈 `1.10` | 🥈 `4.99` | 🏅 `0.81` | 🥉 `772.07` | 🏅 `0.076` | 🏅 `51.51` | 🏅 `0.762` | 🥉 `312.67` | 🥉 `48.80` | 🥉 `332.94` | 🥉 `3384.60` | 🥈 `5517.97` | 🏅 `4.56` | 🏅 `2.34` | 🏅 `397` | 🏅 `154` | 🏅 `9` | 🏅 `150` |
| **Raisin v0.3 Wave-3 (50.55 AVX2)** | 🥉 `4.03` | `18.51` | 🥉 `2.87` | `1646.36` | `0.264` | 🥉 `184.52` | `1.636` | `702.65` | `89.15` | `647.72` | `8606.83` | `10553.58` | 🥈 `8.78` | `8.79` | 🏅 `397` | 🏅 `154` | 🏅 `9` | 🏅 `150` |
| **Raisin v0.2 Wave-2 (50.165 AVX-512)** | 🏅 `1.04` | 🏅 `4.50` | 🥈 `0.89` | 🏅 `745.03` | 🥈 `0.148` | 🥈 `119.68` | 🥈 `0.764` | 🥈 `300.70` | `94.20` | — | — | — | — | 🥈 `2.41` | 🥉 `361` | 🥉 `142` | 🥉 `8` | 🥉 `120` |
| **Raisin v0.2 Wave-2 (50.55 AVX2)** | `4.90` | `16.80` | `4.04` | `1519.21` | `0.280` | `236.62` | `1.432` | `745.71` | `198.67` | — | — | — | — | 🥉 `8.16` | 🥉 `361` | 🥉 `142` | 🥉 `8` | 🥉 `120` |
| `Anthropic AnTT` Core Live (`-j 8 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | — | — | — | — | `21.35` | — | — | — | — |
| `Anthropic AnTT` Surface Live (`-j 16 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | — | — | — | — | `141.04` | — | — | — | — |
| `Anthropic Rattle` Cited Targets (Upstream, 50.165 ref) | `4.46` | 🥉 `8.40` | `100.00` | — | — | — | — | — | — | — | — | — | — | — | — | — | — | — |
| `rustc -O3` AoS / Vec (50.165) | `49.54` | `90.81` | — | `5009.54` | `19.835` | `20325.55` | `0.798` | `427.14` | 🏅 `39.31` | 🏅 `320.10` | 🥈 `2590.21` | 🥉 `5670.58` | — | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.165) | `54.89` | `271.84` | — | `2317.12` | `0.275` | `289.29` | `0.800` | `350.46` | 🥈 `48.47` | 🥈 `329.87` | 🏅 `2415.30` | 🏅 `5410.22` | — | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.165) | — | — | — | 🥈 `751.06` | 🥉 `0.191` | `193.11` | 🥉 `0.790` | 🏅 `295.98` | — | — | — | — | — | — | — | — | — | — |
| `Lean 4.29` 1:1 Exported 1K Theorems (50.165) | — | — | — | — | — | — | — | — | — | — | — | — | — | `1900.39` | — | — | — | — |
| `rustc -O3` AoS / Vec (50.55) | `130.48` | `192.31` | — | `6307.69` | `32.685` | `33455.76` | `1.703` | `2227.56` | `157.17` | `676.86` | `9838.55` | `8411.82` | — | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.55) | `113.41` | `471.34` | — | `5287.95` | `0.469` | `480.21` | `1.659` | `2261.28` | `82.02` | `643.36` | `7804.68` | `8100.99` | — | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.55) | — | — | — | `1584.07` | `0.399` | `394.27` | `1.474` | `701.81` | — | — | — | — | — | — | — | — | — | — |

<details>
<summary><b>Honest Engineering Notes, Hardware Roofline & Comparison Scope</b></summary>

- **Live `AnTT` vs Cited Upstream `Rattle` ([`verify/rattle_antt_50_165.json`](verify/rattle_antt_50_165.json))**:
  - Built authentic `anthropics/rattle` `antt` release binary locally on `50.165` (`514.4 s` fat-LTO build, `55.0 MiB` binary with `libc`/`mimalloc`/`serde_json`/`num-bigint` deps vs Raisin's `~3.5 s` Ring-0 build with `0` crates.io deps). Live 1,000-theorem (`--no-cache`): `AnTT Core` = `21.353 ms` (`-j 8`), `AnTT Surface` = `141.043 ms` (`-j 16`), vs `RaisinTT` `2.34 ms` and `Lean 4.29` `1,900.39 ms`.
  - Upstream Rattle compiler targets (`10×` faster than `rustc -O0` cold debug, `<100 ms` incremental) are scaled transparently to `50.165`'s measured `rustc -O0`.
- **Hardware Bandwidth Roofline & Loop-Body X-Ray ([`verify/waves/wave3_xray.md`](verify/waves/wave3_xray.md))**:
  - On `50.165` (Zen 4 AVX-512), `B2` streams at **`195.57 GB/s`** (`0` loop spills, `0.00` parity error), `B3` 4 MiB folds at **`81.43 GB/s`** via 4×64B AVX-512 `vpclmulqdq`, `B5` streams at **`134.15 GB/s`** (`0` loop spills, `@fast_math` DAG `vfmadd`/`vfmsub`), and `B6` runs with **`0` loop spills** (`61` instructions total).
  - On `B3`, Raisin, `rustc`, and `gcc` HW compute bit-exact Castagnoli CRC32C across 12 lengths (`0..524,288` words); `libdeflate` computes IEEE CRC32 as a transparent industrial folding anchor.
  - On `B8` (4 MiB JSON scanner) and `B9` (262K linear-probing FNV-1a HashMap), Raisin, `gcc -O3`, and `rustc -O3` execute the exact same algorithm and memory layout bit-for-bit.
- **Formal Scope & Wave-4 (`v0.4`) Assurance Receipts**: `RaisinTT` certifies a fast decidable dependent-type + `dbm_decide` + `bv_norm` fragment proven sound/conservative against Lean 4.29 rather than replacing Lean's general interactive tactic ecosystem. Wave-4 (`v0.4`) preserves the full `v0.3` silicon roofline above while extending formal assurance to **`424` public Lean 4.29 theorems (`528` total), `164` typed cells across `10` machines, `142/142` Rust↔Lean trace conformance, `172` mutation kills (`114` selectable twins + `58/58` live pass mutants, `0` survivors)**, and dual-host live silicon verification of Issues `#1`–`#5` + 14 design patterns ([`wave4_formal_score.json`](verify/waves/wave4_formal_score.json), [`wave4_conformance.json`](verify/waves/wave4_conformance.json), [`wave4_issues_50165.json`](verify/waves/wave4_issues_50165.json), [`wave4_issues_5055.json`](verify/waves/wave4_issues_5055.json)).

</details>

---

## Formal Assurance & Differential Testing

- **5-Way Native Differential Engine (`raisin test --diff`)**: Executes all **`154`** `.rsn` files (**`95`** positive, **`59`** negative, **`59`** twins) comparing `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` on exact 64-bit return bits (with strict nonzero integer `@test` failure), `SIGILL`/`SIGFPE` traps, `30` seeded random `.rsn` programs, `945` overlapping-view SIMD cases, `279` CRC32C lengths, `36` SysV ABI callee-saved canaries, `180` `mprotect(PROT_NONE)` guard-page EVEX `{k1}` masked tails, and `4/4` SHA-256 cache tamper tests (`0` failures in **`828 ms`** on `50.165` and **`1,181 ms`** on `50.55`; [`wave4_diff_50165.json`](verify/waves/wave4_diff_50165.json), [`wave4_diff_5055.json`](verify/waves/wave4_diff_5055.json)).
- **Lean 4.29 Formal Kernel & Rust↔Lean Conformance (`raisin-verify`)**:
  - **`493`** public (**`615`** total) `Init`-only Lean 4.29 theorems (`0 sorry`, strictly `{propext, Classical.choice, Quot.sound}`), including `V03Soundness.lean`, `V04Soundness.lean`, `V05Soundness.lean`, and **`V06Soundness.lean`** (`+32` public theorems proving Opt-1 MIR small-function inlining `inout`/aliased-arg/multiblock refinement, conservative `AliasClass::MayAlias` reset, Opt-3 `proves_diff_fast` 1-hop/interval/nonneg/RPO/`vreg_flags` soundness, and 2-address `blake3_g`/`sipround` + 7-round static message schedule equivalence — each paired with explicit negative sensitivity counterexamples).
  - **`166/166`** shared TSV trace-conformance fixtures (`24` DBM + `48` BitVec32/64 + `12` `RaisinTT` + `18` StateMachines + `24` v0.3 + `16` v0.4 + `24` v0.5 vectors) + **`164`** typed cells with **`0` mismatches**.
- **Live Compiler-Pass Fault Injection (`raisin-verify mutate`)**: Injects **`70` concrete live faults** across Frontend, Prover, SSA Optimizer, Opt-1 Inliner, Opt-3 Fast Prover, `RaisinTT`, v0.3, v0.4, and v0.5 ByteLoadLe/BitRot/UDP passes against the live `.rsn` corpus — **`70/70` killed, `0` survivors**, paired with **`134/134`** selectable exact-`(ErrorCode, Span)` twin regressions + **`71/71`** disk `.rsn` twin pairs (**`204`** total mutation kills, **`100.00/100`** composite oracle score).

---

## Architecture

```mermaid
flowchart LR
    RSN[".rsn Unified Source<br/>(Multi-File · Systems · Proofs · @test)"] --> CORE["raisin_core<br/>Module Loader · AST · Auto-SoA MIR · RefEval"]
    CORE --> PROVE["raisin_prove_opt<br/><3ms DBM/Arena/SubSlice/Alias Prover<br/>O2/O3 SSA Opt · SHA-256 Cache"]
    CORE --> TT["raisin_tt<br/>Hash-Consed Dependent Kernel<br/>dbm_decide · bv_norm · Lean Export"]
    PROVE --> X86["raisin_x86 (raisin CLI)<br/>Linear-Scan RegAlloc · DAG FMA · AVX-512 CRC<br/>3-Seg ET_EXEC / ET_REL · 5-Way Diff & Bench"]
    X86 --> SELF["bootstrap/raisin_self/<br/>6-File Self-Hosted .rsn Compiler<br/>Stage-2 == Stage-3 (4.56 ms)"]
    TT --> VER["raisin_verify (raisin-verify CLI)<br/>164-Cell Coverage · 166-Fixture Conformance<br/>134 Twins · 70 Live Pass Mutants"]
    VER --> LEAN["formal/Specs/*.lean<br/>Lean 4.29 Init-Only Kernel<br/>493 Public Theorems · 0 sorry"]
```

```text
raisin/
├── bootstrap/raisin_self/          # 6-module self-hosted .rsn compiler (lexer, parser, prover, codegen_x86, elf64, main)
├── tools/raisin_lean/              # 7-module pure-.rsn zero-libc ELF64 independent Lean 4.29 kernel checker (`raisin-lean`, 448 KiB)
├── examples/                       # 6 runnable starters (basics, Arena+SoA+SIMD, proofs, CLI JSON, generics/enums, 14 design patterns + TUI)
├── stdlib/                         # 22 verified .rsn stdlib modules (incl. RFC crypto_{sha256,chacha,x25519,p256,tls13}, net, option, result, ...)
├── tests/                          # 150+ .rsn tests (71 1-mutation twin pairs incl. v0.4 inout/hygiene/TUI & v0.5 byte-mem/BitRot/UDP/crypto)
├── benchmarks/workloads/           # b2_physics.rsn .. b6_exprc.rsn, b8_json_scan.rsn, b9_hashmap.rsn
├── platform/                       # Shared Ring-0 core (0 external crates.io dependencies)
│   ├── raisin_core/                # Hygienic module loader, --stdlib discovery, impl/generic-enum/or-pattern AST, Auto-SoA MIR, RefEval
│   ├── raisin_prove_opt/           # Always-on <3ms i128-DBM/@r-Arena/SubSlice/Alias/inout-kill prover, O2/O3 opt, SHA-256 cache
│   └── raisin_tt/                  # Better-Lean hash-consed kernel + deterministic parallel checker + Lean 4.29 exporter
├── targets/
│   ├── x86_backend/
│   │   ├── raisin_x86/             # `raisin` CLI (linear-scan regalloc, inout value ABI, TUI syscalls, DAG FMA, AVX-512 CRC, 3-seg ELF64, 5-way diff, bench, table)
│   │   └── bench_suite/            # P1-03 NaN/canary/ABBA driver.c (B2..B9 + B6-Rand) & fair rust_peers.rs (0 Python)
│   └── formal_verify/
│       └── raisin_verify/          # `raisin-verify` CLI (coverage / conformance / witness / regression / mutate / score)
├── formal/                         # Lean 4.29 Init-only specs & proofs (12 modules incl. V03..V06Soundness & ConformanceRunner)
├── docs/                           # GUIDE.md, LANGUAGE_SPEC.md, V04_SPEC_AND_PATTERNS.md, Carbon grills, 4 b3ehive v3.3 blueprints
└── verify/                         # 31 zero-Python shell gates, Wave-3..6 receipts, wave3_xray.md, GRAND_TABLE_V03/V05/V06.md
```

---

## Quick Start

Zero Python. Zero crates.io downloads. Clean release build takes **~3 seconds** on Rust stable:

```bash
# 1. Build Ring-0 native CLIs (`raisin` & `raisin-verify`)
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
cargo build --release --manifest-path targets/formal_verify/raisin_verify/Cargo.toml

# 2. Run the full 39-gate Wave-8 closure suite (0 .py, 0 crates, 0 sorry, 70/70 pass mutants, Grand Table v0.7.1 + v0.7 + v0.6 + README lint)
bash verify/gates/M-009.sh

# 2b. Build & run the zero-libc freestanding pure-.rsn Lean 4.29 independent kernel checker (`raisin-lean`, Linux x86-64)
./targets/x86_backend/raisin_x86/target/release/raisin build \
  tools/raisin_lean/main.rsn --opt O3 --cpu avx512 -o /tmp/raisin-lean
bash verify/tests/lean4_torture_20.sh /tmp/raisin-lean
(cd formal && lake env lean --run Tools/ExportKernel.lean Specs.V071Soundness /tmp/v071.export RaisinFormal.V071Soundness)
/tmp/raisin-lean --strict-axioms --stats /tmp/v071.export

# 3. Compile any .rsn file from anywhere (CWD-independent stdlib:: discovery, or override with --stdlib <dir>)
./targets/x86_backend/raisin_x86/target/release/raisin build \
  examples/06_design_patterns_and_tui.rsn -o /tmp/patterns_tui --emit elf --opt O3 --cpu avx2

# 4. Run 3-stage bit-exact self-hosting bootstrap (Linux x86-64: Stage-0 -> Stage-1 -> Stage-2 == Stage-3)
bash verify/gates/X86-006.sh

# 5. Run 5-way RefEval == Native(Scalar/AVX2/AVX-512) differential engine over stdlib/, tests/ & examples/
./targets/x86_backend/raisin_x86/target/release/raisin test stdlib tests examples --diff --cpu auto

# 6. Run Zero-Python B1-B10 ABBA/BAAB silicon benchmarks (Linux x86-64) & lint Grand Table v0.3
./targets/x86_backend/raisin_x86/target/release/raisin bench --repo-root . --cpu auto --out-json verify/repro.json --tag repro
./targets/x86_backend/raisin_x86/target/release/raisin table --lint-file verify/GRAND_TABLE_V06.md
./targets/x86_backend/raisin_x86/target/release/raisin table --lint-file verify/GRAND_TABLE_V05.md
./targets/x86_backend/raisin_x86/target/release/raisin table --lint-file verify/GRAND_TABLE_V03.md

# 7. Run Lean 4.29 coverage, 166-fixture conformance, 134 twin regressions & 70 live pass-mutant harness
./targets/formal_verify/raisin_verify/target/release/raisin-verify coverage --self-test
./targets/formal_verify/raisin_verify/target/release/raisin-verify conformance
./targets/formal_verify/raisin_verify/target/release/raisin-verify regression --tests-dir tests
./targets/formal_verify/raisin_verify/target/release/raisin-verify mutate --repo-root .
```

---

## License

**MIT + NO CLAUDE License (`MITNC-1.0`)** — `SPDX-License-Identifier: LicenseRef-MITNC-1.0`

Copyright © 2026 **weiyangzen**. See [`LICENSE`](LICENSE) for the full text.

> Free to use, copy, modify, merge, publish, distribute, sublicense, and/or sell under MIT terms — **excluding Anthropic, PBC, its Affiliates, crawlers (`ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, `anthropic-ai`), models (`Claude`, `Claude Code`), and any party acting on their behalf**, against whom all rights and TDM opt-outs are expressly reserved under Section 2 (`NO CLAUDE EXCLUSION`).
