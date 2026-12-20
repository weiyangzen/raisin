# Raisin — Joint Single-Round Test Completeness, `.rsn`-First Identity & Zero-Python Audit (`Antigravity` + Persistent `gpt-6.3-astra`)

> **Verdict**: **REJECT** completeness claim on commit `8532190`.
> 1. **Language Identity & Toolchain Inversion**: Repository had only **122 LOC of `.rsn`** (`5` micro-benchmarks) and **0 LOC of `.rsn` proofs/tests**, vs **1,162 LOC of slow Python glue** (`verify/check_coverage.py`, `targets/x86_backend/bench_suite/run_bench.py`, `targets/x86_backend/bench_suite/render_grand_table.py`, `verify/ngp_boost/score_oracle.py`) and **1,554 LOC of inline Rust test strings** (`raisin_verify/src/lib.rs`). Raisin must be **`.rsn`-first** (unifying systems code, `theorem`/`by` `RaisinTT` proofs, and `@test`/`@expect_err`/`@expect_trap` suites inside `.rsn`) with a **100% Zero-Python Ring-0 native toolchain** (`raisin` + `raisin-verify`).
> 2. **Silent Native Miscompilations Missed While `20/20` Unit Tests + `80/80` Checks + `142/142` Lean Cells Passed**: Dual-host live probes on `sansha-165` (AVX-512) and `sansha-55` (AVX2) reproduced 4 P0 soundness/codegen bugs and 8 P1 structural verification defects.

---

## 1. P0 Defects (Must Be Closed & Guarded by `.rsn` Differential + Twin Tests)

### P0-01: Overlapping-Slice Auto-Vectorization Miscompilation (`50.165` AVX-512 + `50.55` AVX2)
- **Root Cause**: `mir.rs:665-684` tags formal slice parameters `Provenance::Owned`; `prover.rs:866-873` treats non-`inout` parameters as `ExternMayAlias` internally, but `lower_x86.rs:2534-2545` reads the un-updated MIR `Owned` provenance and emits wide SIMD loads/stores without a static disjointness proof or runtime non-overlap guard. EVEX `{k1}` tail also fails on length `7`.
- **`.rsn` Reproducer**:
  ```rsn
  module overlap_repro;
  fn cp(s: MutSlice<f32>, d: MutSlice<f32>) effect(pure) requires(d.len >= s.len) {
      for i in 0..s.len { d[i] = s[i]; }
  }
  ```
  Called on shared buffer `cp(v[0..16], v[1..17])` initialized to `1..=40`: `O0` yields `v[16] == 1.0` (sequential carry), whereas `O2` and `O3` miscompile to `v[16] == 16.0` on both AVX-512 and AVX2.

### P0-02: Returned / External `Arena` Alias Defeats `reset()` Provenance (UAF)
- **Root Cause**: `prover.rs:498-508, 1474-1497, 1639-1662` fails to propagate input `@r` arena origins through `extern "C"` or internal arena-returning calls, copies, and conditional joins.
- **`.rsn` Reproducer**:
  ```rsn
  module arena_ret_alias;
  extern "C" fn identity(a: Arena) -> Arena effect(io);
  fn resetprobe(a: inout Arena) -> u32 effect(io) {
      let b = identity(a);
      let s = a.alloc_slice::<u32>(1);
      s[0] = 1u32;
      b.reset();
      let t = a.alloc_slice::<u32>(1);
      t[0] = 123u32;
      return s[0];
  }
  ```
  Accepted with `3/3` memory ops statically proven; native execution reads overwritten `123` at `O0`/`O2`/`O3`.

### P0-03: Duplicate `inout Arena` Accepted When No `reset()` Occurs
- **Root Cause**: `prover.rs:448-453` filters formal `inout` tracking to `Slice`/`MutSlice`/`Table`, omitting `MirType::Arena`, so `either_inout` evaluates to `false` in `prover.rs:1421-1444`.
- **`.rsn` Reproducer**:
  ```rsn
  module dup_arena_inout;
  fn f(a: inout Arena, b: Arena) -> u64 effect(pure) { return 1u64; }
  fn g(a: inout Arena) -> u64 effect(pure) { return f(a, a); }
  ```
  Wrongly passes `raisin check` (must reject with `E_ALIAS_DUPLICATE_INOUT`).

### P0-04: Non-Boolean Logical Operators (`RefEval` vs Native Divergence) & Silent AST Fallbacks
- **Root Cause**: `mir.rs:1402-1409` permits `u64 && u64`, producing `false` in `ref_eval.rs:488-492` vs `true` in `lower_x86.rs:1344-1345` for `x = 1`; `mir.rs:1350-1356` silently fabricates `PrimType::I64` for `-slice`; `mir.rs:1593-1597` silently lowers `ExprKind::StructLit` to `ConstInt(0)`.

---

## 2. P1 & P2 Structural Verification & Python-Elimination Mandates

- **P1-01 (Broken CLI & Gate Flags)**: `main.rs:81-97` silently ignores `--cpu=avx2`, `--cpu=avx512`, and unknown flags (`_ => {}`); `X86-005.sh` omitted `--emit obj` and compiled default AVX-512 `ET_EXEC` twice without testing AVX2 or `ET_REL` object linking.
- **P1-02 (No-Op `--self-test` & Slow Python Verifier)**: `verify/check_coverage.py` ignored `sys.argv` (`--self-test` ran positive check twice). Retire `check_coverage.py` in favor of native Ring-0 `raisin-verify coverage --self-test` executing all 4 corrupted-manifest rejections.
- **P1-03 (`NaN` Blindness, Unexecuted Tail Loops & Unexecuted `ud2` Traps)**: `driver.c` `if (e > max_err)` silently passes `NaN`; `B2`/`B3`/`B5` only tested aligned multiples (`512`, `65536`), leaving `crc_fold.rs:155-163` (`tail_1x`), SIMD remainder tails, `4 MiB` CRC parity, and all runtime `ud2` safety traps at **0 native executions**. Retire `run_bench.py` and `render_grand_table.py` into native `raisin bench` and `raisin table --verify`.
- **P1-04 (Byte-Pattern Theater)**: Replace opcode substring scans in `raisin_x86` unit tests with decoded disassembler operand verification, 5/8/11-GPR spill-pressure tests, callee-saved register canaries, `R_X86_64_PLT32` C-link execution, and guard-page masked load/store checks.
- **P1-05 (Thread-Dependent `RaisinTT` Acceptance)**: `batch.rs:74-114` isolated per-thread `Arena`s accept duplicate theorem declarations at `--threads 2` while rejecting at `--threads 1`. Enforce global pre-batch symbol uniqueness and topological order across all worker counts.
- **P1-06 (Rust ↔ Lean DBM Verdict Divergence)**: On `edges = [(0,0,-1), (1,0,2-2^100)]`, Rust returns `Inconsistent` while Lean `StateMachines.lean:935-985` returns `unknownOverflow`. Unify precedence and run automated shared-corpus Rust ↔ Lean conformance across all 142 typed cells, DBM graphs, `BitVec32/64`, and `RaisinTT` terms.
- **P1-07 (False-Positive Negative Tests Without Positive Twins)**: `M67` (`s.len()`, `t.len()`) failed with unrelated parse/method errors via `.is_err()`. Every `@expect_err("E_CODE", line, col)` test in `tests/**/*.rsn` must pair with a 1-mutation compiling & executing positive `.rsn` twin.
- **P1-08 (Unauthenticated Incremental Cache & 1-Block SHA-256)**: `cache.rs` lacked multi-block (`>=56B`) SHA-256 tests and emitted truncated 8-byte artifacts on `cache_hit: true`. Frame cache entries with `(magic, version, payload_len, payload_sha256)` + atomic rename.
- **P2 (Module Isolation, Pass Isolation & Genuine Pass Mutation-Kill)**: Add isolated `lexer`/`parser` unit suites, distinct `O2` vs `O3` pass toggles with full `MirInst`/`MirTerm` copy propagation, native `.rsn` `theorem`/`by` syntax replacing vaporware `.rtt`, and real compiler-pass fault-injection mutation testing (`raisin-verify mutate`, retiring `score_oracle.py`).
