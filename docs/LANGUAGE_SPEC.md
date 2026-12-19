# Raisin v0.1 — Language, Proof Kernel (`RaisinTT`) & Native x86-64 Compiler Specification

> **Core Philosophy — Better Rust + Better Lean**:
> 1. **Better Rust (`Raisin` `.rsn`)**: Ring-0 (`0` external crates) verified systems language with Rust-familiar ergonomics, built-in Auto-SoA `Table<T>`, zero-alloc region-tagged `Arena`, lexical `lease`/disjointness, verified portable `simd<T, N>`, always-on `<3 ms` decidable DBM/interval proving, and direct in-memory x86-64/AVX-512 ELF64 codegen (**≥3× faster compilation** than Anthropic Rattle's `<100ms` incremental & `10× rustc debug` claims → **`<15 ms` cold edit-to-ELF64, `<3 ms` incremental, ≥30× faster than `rustc`**; **≥3× execution geomean** over idiomatic AoS Rust/Rattle `-O3` on compute/layout/allocation-bound systems kernels, with honest roofline GB/s reporting on bandwidth-bound kernels).
> 2. **Better Lean (`RaisinTT` `.rtt` / contract kernel)**: Ring-0, arena-allocated, hash-consed, parallel dependent-type & proof checker embedded directly in `raisin`, targeting **≥3×–20× faster proof checking than Lean 4.29** while being **mechanically proved in Lean 4 (`0 sorry`, standard axioms `{propext, Classical.choice, Quot.sound}` only)** to be **equivalent on the shared dependent-type/BitVec/Nat core and a conservatively sound superset** for fast built-in DBM/BV/x86-refinement certificates!

---

## 1. Design Constraints & Non-Goals

1. **Ring-0 Compiler & Proof Kernel (`0` external crates)**: Both `raisin` (systems compiler) and `raisin_tt` (dependent-type proof kernel) build with standard `rustc`/`cargo` in `<2 s`, zero external crates, single `<2 MiB` binary, zero Bazel, zero LLVM, zero `as`/`ld` spawn.
2. **Always-On Safety (No Unsafe `--unproved` Cliff)**: Unlike Rattle (where `--unproved` disables all memory safety), Raisin's default build ALWAYS runs its `<3 ms` decidable static prover. There is NO mode that silently turns off bounds, region, or alias safety.
3. **Roofline Honesty (Zero Slop, Adopted from Cycle 1 `63a` Grill #8)**: Every benchmark reports achieved memory bandwidth (GB/s), arithmetic intensity (FLOP/byte), and compares against BOTH idiomatic AoS Rust/C (`rustc -O3`, `gcc -O3`) AND hand-tuned SoA/C ceilings (`libdeflate`, `zlib`, SoA C `-O3 -march=native`). Bandwidth-saturated kernels are judged against hardware roofline, not impossible 3× claims.

---

## 2. Better Rust — Language, Memory, Provenance & SIMD Semantics

### 2.1 Keywords (22)
`module`, `fn`, `struct`, `enum`, `let`, `mut`, `inout`, `if`, `else`, `for`, `in`, `while`, `match`, `return`, `requires`, `ensures`, `invariant`, `lease`, `effect`, `arena`, `simd`, `extern`

### 2.2 Scalars, Exact Integer Safety & Canonical Length Cap
- **Scalars**: `u8`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `bool`, `void`.
- Standard `+`, `-`, `*` on integers require static non-overflow proofs in `@verify(strict)` (or explicit modular operators `+%`, `-%`, `*%` for wrapping hash/checksum arithmetic). Shifts mask shift counts modulo bitwidth (`& 31` / `& 63`).
- **Canonical 48-bit Length Invariant (Adopted from `63a` #3)**: All `Slice`/`MutSlice`/`Table` lengths satisfy `len <= (1 << 48)` (matching x86-64 48-bit canonical virtual address space). All DBM bounds & index inequalities are evaluated in **exact mathematical integers (`i128` inside prover)**, and every vector access proves `0 <= i` and `i + VL <= len` in mathematical integers BEFORE forming the pointer offset — eliminating `u64` wraparound unsoundness.

### 2.3 Auto-SoA `Table<T>`, Zero-Alloc `Arena`, Static `@r` Regions & Provenance
- **Flat Value Structs & ADTs (`struct`, `enum`)**: Non-recursive aggregates.
- **`Table<T>` (Auto-SoA)**: `T` must satisfy `FlatCols(T)` (Anti-Cartesian Law 1: recursive ADTs banned in `Table<T>`). Flattens leaf fields into independent **64-byte aligned** contiguous columns.
- **Zero-Runtime-Cost Static Region Tagging (`@a`) for `Arena` (Adapted from `63a` #2)**:
  - `Arena` is a linear bump workspace `(base: u64, cursor: u64, cap: u64)` with `arena.alloc_slice<T>(n)`, `arena.alloc_table<T>(n)`, and 1-instruction `arena.reset()`.
  - Every `Slice<T>@a` / `MutSlice<T>@a` / `Table<T>@a` allocated from arena `a` carries a **1-field compile-time region identifier `@a`** (propagated through helper returns `fn h(a: inout Arena) -> Slice<u32>@a` and local copies in `O(V)` dataflow — zero Polonius unification, **zero runtime generation check overhead**!).
  - **Arena Reset Law (Anti-Cartesian Law 2)**: Calling `a.reset()` or exiting `a`'s creating scope while ANY value tagged `@a` is live afterward is a **compile-time error** (`E_ARENA_USE_AFTER_RESET`).
- **Unforgeable Aliasing Provenance (`Owned` vs `ExternMayAlias`, Adopted from `63a` #1)**:
  - Slices carry static provenance: `Owned(RegionId)` (from `Arena`, `Table`, or distinct caller roots) vs `ExternMayAlias` (returned by `extern` FFI).
  - **Law 3 (Exclusive Mutability)**: Two `inout` `MutSlice` parameters of a function are `noalias` ONLY for proven-distinct `Owned` roots or disjoint sub-slices (`r1 <= l2 || r2 <= l1`). Passing `ExternMayAlias` slices to multiple `inout` params requires an explicit `disjoint_check(a, b)` guard that emits a 2-instruction runtime non-overlap check before entering the `noalias` vectorized body.
  - Inside `lease(s) { ... }`, `s` and its backing `Arena` cannot be reset, rebound, or mutably aliased.

### 2.4 Verified Portable SIMD (`simd<T, N>`) — Bit-Exact Semantics
- Vector types: `v16f32`, `v8f64`, `v16i32`, `v16u32`, `v8i64`, `v8u64`, `v64u8` (512-bit) and `v8f32`, `v8i32`, `v4u64`, `v32u8` (256-bit).
- **Exact NaN & `-0.0` Min/Max Semantics (Adopted from `63a` #5)**:
  - `fast_min(a, b)` / `fast_max(a, b)`: explicitly defined lane-wise as `if a < b { a } else { b }` (and `if a > b { a } else { b }`), matching x86 `vminps`/`vmaxps` bit-for-bit across `RefEval`, `MirTV`, `X86Refinement`, and silicon!
  - `ieee_min(a, b)` / `ieee_max(a, b)`: IEEE-754 NaN-propagating / signed-zero deterministic min/max lowered via explicit compare + blend.
- **Exact Alignment & Masked-Tail Rules (Adopted from `63a` #4 & #6)**:
  - `vmovaps`/`vmovdqa64` is emitted ONLY when the static prover proves `(byte_offset % 64) == 0` (64B-aligned base + induction start `0` + step multiple of `64 / elem_size`). Arbitrary indices ALWAYS emit `vmovups`/`vmovdqu64` (zero `#GP` fault, zero cycle penalty on Zen 4 when aligned).
  - On `--cpu avx512`: loop tails `< VL` use hardware fault-suppressing EVEX opmask `{k1}` (`vmovups zmm{k1}{z}, [addr]`).
  - On `--cpu avx2`: OOB `load-blend-store` emulation is **FORBIDDEN**; loop tails `< VL` lower to an exact scalar remainder loop (zero page-boundary OOB reads).

---

## 3. Better Lean — `RaisinTT` Dependent-Type & Proof Kernel (`raisin_tt`)

Why Anthropic built AnTT (and why Lean 4 feels heavy for agentic verification):
- Lean 4's elaborator + meta-framework + single-file serialization spends tens to hundreds of milliseconds per file startup and slows down on huge `BitVec` / arithmetic / refinement batches.
- **RaisinTT (`platform/raisin_tt/`)** is a **Ring-0, zero-dependency, arena hash-consed dependent type theory + certified decision kernel** built directly into `raisin`:
  1. **Core Type Theory (Shared Fragment Equivalent to Lean 4 Core)**:
     - Dependent products `(x : A) -> B`, lambdas `fun x : A => t`, application `f a`, universes `Type u`, `Prop`, inductive types (`Nat`, `Bool`, `BitVec n`, `Vec`, `Eq` with `refl`/`subst`), structural recursion (`rec`), definitional βιζ-reduction with **arena hash-consing + O(1) pointer equality + call-by-need WHNF cache**!
     - **Parallel Module & Theorem Checking**: Independent theorem declarations check across worker threads with a SHA-256 content-addressed proof cache.
  2. **Conservative Superset Extensions (Sound Decision Oracles)**:
     - Built-in reflective **Linear-Integer / DBM decision tactic (`dbm_decide`)** discharging slice bounds & overflow goals in `< 50 µs`.
     - Built-in **Bit-Blasting / Algebraic BitVec Normalizer (`bv_norm`)** discharging `MirTV` & `X86Refinement` goals in `< 100 µs`.
  3. **Mechanized Lean 4 Equivalence & Superset Proof (`formal/Specs/LeanEquivSuperset.lean`, `0 sorry`, standard axioms only)**:
     - Defines the exact embedding `toLean : RaisinTT.Expr -> LeanCore.Expr` and proves:
       - **Equivalence on Shared Core (`raisintt_core_equiv_lean`)**: For every judgment in the shared core fragment, `RaisinTT.HasType Γ t A ↔ LeanCore.HasType (toLeanCtx Γ) (toLean t) (toLean A)` and definitional reduction `RaisinTT.DefEq t₁ t₂ ↔ LeanCore.DefEq (toLean t₁) (toLean t₂)`!
       - **Sound Superset Theorem (`raisintt_superset_sound`)**: Every extended judgment accepted by `RaisinTT` (including `dbm_decide`, `bv_norm`, `AutoSoA`, `ArenaRegion`, and `X86BlockRefines`) implies validity in Lean 4's standard semantics (and `raisin prove --export-lean` emits standalone `.lean` certificates independently checked by `lean` / `leanchecker` with `0 sorry` and `{propext, Classical.choice, Quot.sound}`!).

---

## 4. Direct Ring-0 Compiler Pipeline & ABI (Adopted from `63a` #7)

```
.rsn Source ─► Zero-Alloc Arena Lexer/Parser ─► FlatAST (u32 indices)
            ─► Typeck + Auto-SoA + @r Region  ─► FlatSSA-MIR (contiguous Vec slabs)
            ─► Layer-1 DBM(i128)/Alias/Effect Prover (<3 ms, always ON)
            ─► Mid-End Opt (ConstFold, GVN/CSE, LICM, StrengthRed, BoundsStrip,
               LoopFusion, AVX-512/AVX2 Auto-Vectorize w/ k1-mask or scalar tail)
            ─► [RaisinTT fast proof check (<5 ms) + optional --export-lean Lean 4 cert]
            ─► Linear-Scan RegAlloc (16 GPR, 32 ZMM / 16 YMM, k1..k7, exact call clobbers)
            ─► Direct x86-64 REX/VEX/EVEX Machine-Code Encoder
            ─► Direct In-Memory Linux ELF64 Writer (or JIT/OBJ C-ABI thunk)
```

- **Internal Fast ABI**: Internal Raisin functions pass scalars/slice-ptrs/lens in `rdi, rsi, rdx, rcx, r8, r9`, floats/vectors in `xmm0..xmm7` / `zmm0..zmm7`, with exact per-call clobber sets tracked by the register allocator (live caller-saved `zmm`/`k` registers are spilled across calls).
- **`extern "C"` & Linux Syscall Boundary Thunks**: Strictly obey SysV AMD64 (`>256`-bit vectors passed by hidden pointer; `syscall` clobbers `rcx`, `r11`, `rax` and preserves callee-saved GPRs; external C calls clobber all caller-saved GPR/ZMM/k regs).
- **Minimal Freestanding ELF64 Runtime**: ~128-byte `_start` + direct `sys_read/write/mmap/munmap/clock_gettime/exit_group` — ~4–12 KB executable, `<0.15 ms` cold start, `<5–15 ms` cold compile, `<3 ms` incremental compile!

---

## 5. NGP Experimental Loop Governance (Cycles 1 → 2 → 3)

1. **Cycle 1 (`Parent P0`)**: Complete end-to-end working compiler (`raisin_core` + `raisin_prove_opt` + `raisin_tt` + `raisin_x86`) + Lean 4 kernel proofs (`AntiCartesian`, `LeanEquivSuperset`, `MirTV`, `X86Refinement`) + 16/16 mutation-kill gate + full B1–B7 benchmark suite (B1 Compile Speed, B2 Auto-SoA Physics, B3 Checksum/Scanner, B4 LZ-Class Codec, B5 Ray-Tracer, B6 ExprC/Pipeline, B7 RaisinTT vs Lean 4 Proof Speed) on `sansha-165` (`50.165`, Zen 4 AVX-512) & `sansha-55` (`50.55`, EPYC 64C AVX2).
2. **X-Ray Forensics (`perf stat` + compile-phase µs + `objdump -d`)** after every cycle.
3. **Cycles 2 & 3**: Minor-append `b3ehive v3.3` blueprint items → Monitored `gpt-6.3-astra` targeted grill on measured bottlenecks → OFAT / 2×2 ablations with 1-wave kill → CPU benchmark verification → Mechanically verified Single Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table (`render_grand_table.py --verify`).
