# Raisin v0.2 — Unified `.rsn` Language, `RaisinTT` Proof Kernel & Zero-Python Native x86-64 Compiler Specification

> **Core Philosophy — Unified `.rsn` ("Better Rust + Better Lean" in ONE Language, Zero Python Glue)**:
> 1. **Better Rust + Better Lean in `.rsn`**: Raisin's single source format is **`.rsn`**. A `.rsn` module natively expresses verified systems code (`fn`, `struct`, `enum`, `match`, Auto-SoA `Table<T>`, region-tagged `Arena`, lexical `lease`, portable `simd<T, N>`), embedded `RaisinTT` proofs (`theorem <name>(...) : <prop> := by <tactic>;` replacing any separate `.rtt` format), and first-class `@test` / `@expect_err("E_CODE")` / `@expect_trap` verification suites.
> 2. **Ring-0 Zero-External-Crate, Zero-Python Toolchain**: Both `raisin` and `raisin-verify` build with `rustc`/`cargo` in `<2 s` with `0` crates.io dependencies and **`0` Python scripts** in compilation, testing, coverage auditing, conformance checking, benchmarking, or Grand Table verification.
> 3. **Performance & Assurance Targets**: `<3 ms` cold 2KL edit-to-ELF64, `<1 ms` authenticated incremental cache, `≥3×–20×` faster deterministic proof checking than Lean 4.29 & live Anthropic `AnTT`, `≥3×` execution geomean over idiomatic AoS Rust/C `-O3` on `192.168.50.165` (Zen 4 AVX-512) and `192.168.50.55` (EPYC 64C AVX2), and **0 unexplained divergences** across `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` and Rust ↔ Lean 4.29 executable conformance.

---

## 1. Design Constraints & Non-Goals

1. **Zero External Crates & Zero Python**: `Cargo.lock` contains zero `registry+` entries; the repository contains zero `.py` files in production, test, formal-verify, or benchmark paths.
2. **Always-On Safety (No Unsafe `--unproved` Cliff)**: Every `raisin check` / `build` / `test` runs the `<3 ms` decidable `i128`-DBM / `@r`-region / provenance-alias / effect static prover.
3. **Fail-Closed CLI & Authenticated Cache (`P1-01`, `P1-08`)**:
   - Every CLI flag supports both `--flag val` and `--flag=val` (`--cpu`, `--opt`, `--emit`, `--threads`, `--cache-dir`, `--export-lean`, `--json`, `--xray`, `--diff`). Any unknown or malformed flag exits immediately with status `2` (never silently ignored).
   - Incremental cache entries wrap payload bytes in an authenticated frame `(magic: [u8; 8], version_tag: [u8; 16], payload_len: u64, payload_sha256: [u8; 32], payload: [u8])`, written atomically via temp-file rename. Truncated or corrupted cache entries are rejected and transparently rebuilt.
4. **Roofline Honesty**: Every benchmark reports achieved memory bandwidth (GB/s), arithmetic intensity (FLOP/byte), explicit `!isnan`/`!isinf` bit/ULP parity, non-power-of-two tail lengths, and compares against both AoS Rust/C `-O3` and hand-tuned SoA/C ceilings.

---

## 2. Unified `.rsn` Language Semantics

### 2.1 Keywords & Directives
- **Keywords (25)**: `module`, `fn`, `struct`, `enum`, `let`, `mut`, `inout`, `if`, `else`, `for`, `in`, `while`, `match`, `return`, `requires`, `ensures`, `invariant`, `lease`, `effect`, `arena`, `simd`, `extern`, `theorem`, `by`, `forall`
- **First-Class Verification Attributes**:
  - `@test` — marks a zero-argument (or harness-invoked) `.rsn` function as an executable test case for `raisin test` & 5-way differential execution.
  - `@expect_err("E_CODE")` / `@expect_err("E_CODE", line, col)` — marks a negative `.rsn` module/function that MUST fail compilation with exact diagnostic code (and optional line/col), paired with a 1-mutation compiling positive twin (`P1-07`).
  - `@expect_trap` — marks an executable `.rsn` function that MUST trap identically in `RefEval` and native x86-64 (`SIGILL` via `ud2` or `SIGFPE`).
  - `@verify(strict)` / `@verify(checked)` / `@unroll(k)` / `@simd_width(w)` / `@fast_math`.

### 2.2 Scalars, Exhaustive Operator Legality & Aggregates (`P0-04`)
- **Scalars**: `u8`, `i32`, `u32`, `i64`, `u64`, `f32`, `f64`, `bool`, `void`.
- **Exhaustive Type & Operator Legality (Zero Silent Fabrication)**:
  - Logical `&&` and `||` strictly require `bool` operands (`E_LOGIC_NON_BOOL`); integer or float operands are rejected at compile time (eliminating `RefEval` vs native divergence).
  - Unary `-` requires signed integer or float (`i32`, `i64`, `f32`, `f64`); unary `!` requires `bool` or integer bitwise NOT (`u8`, `i32`, `u32`, `i64`, `u64`). Non-primitive unary operands (e.g., `-slice`) MUST reject with `E_UNARY_NON_PRIMITIVE` (never silently fabricating `I64`).
  - Binary arithmetic/bitwise/comparison ops enforce exact matching operand types (`E_BINOP_TYPE_MISMATCH`); standard `+`, `-`, `*` require non-overflow proofs under `@verify(strict)`, while `+%`, `-%`, `*%` perform exact modular wrapping; shifts mask count modulo bitwidth (`& 31` / `& 63`).
  - `Cast` supports every primitive-to-primitive pair with exact documented width/sign/float semantics matching `RefEval` and native x86-64.
  - **Structs & Enums**: `struct` literals (`S { f1: v1, ... }`) validate struct existence, field names, types, and completeness (never silently lowering to `ConstInt(0)`!). `enum` unit/tagged variants and `match` arms lower to verified integer tag switches with exhaustiveness checks.
- **Canonical 48-bit Length Invariant**: All `Slice`/`MutSlice`/`Table` lengths satisfy `len <= (1 << 48)`; DBM bounds inequalities evaluate in exact `i128` mathematical integers.

### 2.3 Auto-SoA `Table<T>`, Returned-Arena `@r` Regions & Overlap-Safe Provenance (`P0-01`, `P0-02`, `P0-03`)
- **`Table<T>` (Auto-SoA)**: `T` satisfies `FlatCols(T)` (non-recursive flat struct), flattening leaf fields into independent 64-byte aligned columns.
- **Static `@r` Regions & Returned/External Arena Propagation (`P0-02`)**:
  - `Arena` is `(base: u64, cursor: u64, cap: u64)` with `a.alloc_slice::<T>(n)`, `a.alloc_table::<T>(n)`, and `a.reset()`.
  - Every `Slice`/`MutSlice`/`Table` allocated from `a` carries static region origin `@a`.
  - Any `Arena` value returned by an internal function, an `extern "C"` function (`extern "C" fn id(a: Arena) -> Arena`), a local copy, or an `if`/`match` join conservatively inherits the **union** of input arena `@r` origins (unless freshly constructed with proven-fresh provenance). Calling `b.reset()` invalidates ALL handles whose origin set intersects `b`'s origin set (`E_ARENA_USE_AFTER_RESET`).
- **Exclusivity Including `Arena` (`P0-03`)**:
  - Formal `inout` exclusivity applies to `MutSlice`, `Table`, AND `Arena` parameters. Passing aliased/duplicate arenas `f(a, a)` where either parameter is `inout Arena` MUST reject with `E_ALIAS_DUPLICATE_INOUT` even when `f` contains zero `reset()` calls.
- **Overlap-Safe Vectorization (`P0-01`)**:
  - Formal `Slice`/`MutSlice`/`Table` parameters without caller-side `NoAlias` proof carry `ExternMayAlias` provenance directly into MIR loop/memory metadata.
  - Auto-vectorization (`O3` AVX-512 / AVX2) NEVER vectorizes across two `ExternMayAlias` read/write buffers without either (a) a prover-certified static disjointness witness (`NoAlias` / distinct `@r` roots / `disjoint_check(a, b)`), or (b) an emitted runtime pointer-range non-overlap branch (`d_end <= s_start || s_end <= d_start`) falling back to exact sequential scalar execution when buffers overlap!

### 2.4 Verified Portable SIMD (`simd<T, N>`) & Exact Tail Semantics
- Vector types: `v16f32`, `v8f64`, `v16i32`, `v16u32`, `v8i64`, `v8u64`, `v64u8` (AVX-512) and `v8f32`, `v8i32`, `v4u64`, `v32u8` (AVX2).
- `fast_min`/`fast_max` follow exact x86 `if a < b { a } else { b }` semantics; `vmovaps`/`vmovdqa64` only when `(byte_offset % 64) == 0` is statically proven, else `vmovups`/`vmovdqu64`.
- On `--cpu avx512`: remainder tails `1..VL-1` use exact fault-suppressing EVEX opmask `{k1}` (`(1 << rem) - 1`) verified never to touch inactive lanes across page boundaries.
- On `--cpu avx2`: remainder tails `1..VL-1` lower to an exact scalar loop (OOB load-blend-store forbidden).

---

## 3. Embedded Better Lean — `.rsn` `theorem` / `RaisinTT` Kernel (`P1-05`, `P1-06`)

- **Native `.rsn` Proof Declarations**:
  ```rsn
  theorem bv_add_zero(x: u64) : (x +% 0u64) == x := by bv_norm;
  theorem dbm_trans(a: i64, b: i64, c: i64) : dbm([(0,1,3), (1,2,4)] |- (0,2,7)) := by dbm_decide;
  theorem nat_refl : (2 + 3) == 5 := by refl;
  ```
- **Core Equivalence & Sound Superset**: Hash-consed arena kernel (`Sort`, `Var`, `Const`, `Pi`, `Lam`, `App`, `Let`, `Nat`, `BitVec32/64`, `Eq`, `Refl`, `Symm`, `Trans`, `DbmProof`, `BvNormProof`) with `env_gen`-invalidated WHNF cache and mechanized Lean 4.29 proof (`0 sorry`, `{propext, Classical.choice, Quot.sound}`).
- **Thread-Count-Invariant Parallel Batching (`P1-05`)**: Before worker sharding across `--threads N`, `RaisinTT` performs a deterministic global symbol-uniqueness & dependency-order pass so `--threads ∈ {1, 2, 4, 8, N+1}` always yield bit-identical accepted/rejected sets and Lean exports.
- **Canonical DBM Negative-Cycle vs Overflow Precedence (`P1-06`)**: `prover.rs`, `raisin_tt::kernel.rs`, and `formal/Specs/StateMachines.lean` share ONE exact canonical evaluation order across all edge permutations and `i128` boundary weights (`±2^100`).

---

## 4. Zero-Python Native Toolchain & Verification Pipeline

```text
.rsn Source ─► Zero-Copy Lexer/Parser ─► FlatAST (Systems + theorem/by + @test)
            ─► Exhaustive Typeck + Auto-SoA + @r Region ─► FlatSSA-MIR
            ─► Always-On <3ms Interproc DBM/Arena/Alias/Effect Prover
            ─► Pass-Isolated SSA Optimizer (O0 / O2 scalar / O3 vec+LICM+CMOV+CRC)
            ─► RaisinTT Deterministic Parallel Proof Kernel (+ --export-lean)
            ─► 5/8/11-Pool RegAlloc + Direct x86-64 REX/VEX/EVEX Encoder
            ─► Direct In-Memory ELF64 (ET_EXEC / ET_REL w/ R_X86_64_PLT32)
```

- **Native `raisin` CLI (`targets/x86_backend/raisin_x86/`)**:
  - `raisin check <path.rsn|dir>` — frontend + static prover (`--json` supported)
  - `raisin prove <path.rsn|dir> [--threads N] [--export-lean out.lean]` — `.rsn` `RaisinTT` proof checker
  - `raisin build <file.rsn> --cpu <scalar|avx2|avx512> --opt <O0|O2|O3> --emit <bin|obj> [-o out] [--cache-dir dir] [--xray]`
  - `raisin test <dir|file.rsn> [--diff] [--cpu ...]` — Zero-Python 5-way differential & trap runner (`RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)`)
  - `raisin bench [--suite all|b1..b7]` & `raisin table --verify` — Zero-Python ABBA/BAAB silicon benchmark driver & verified Single Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table renderer
- **Native `raisin-verify` CLI (`targets/formal_verify/raisin_verify/`)**:
  - `raisin-verify coverage [--self-test]` — Zero-Python Schema v3 `CoverageOracle.lean` emitter, Lean 4.29 exact-set axiom auditor, and real 4/4 corrupted-manifest negative self-tests (`P1-02`)
  - `raisin-verify conformance` — Automated Rust ↔ Lean 4.29 142-cell / DBM / BitVec / `RaisinTT` shared-corpus executable trace equivalence (`P1-06`, `P1-09`)
  - `raisin-verify witness <file.rsn>` — Multi-block `.rsn` → Lean 4.29 witness verification
  - `raisin-verify regression [--id K]` & `raisin-verify mutate` — Individually selectable 1-mutation-twin regressions + `≥32` live compiler-pass fault-injection mutants (`0` survivors)
