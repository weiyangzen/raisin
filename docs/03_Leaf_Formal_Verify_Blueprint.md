# Raisin — Lean 4.29 Formal Kernel, Conformance & Pass-Mutation Leaf Blueprint (`ver`)

```yaml
blueprint_id: ver
role: leaf
same_name_gantt: docs/03_Leaf_Formal_Verify_Gantt.md
stable_id_pattern: ^VER-\d{3}$
revision: v3.5.1
budget_enforcement: empirical
```

> Leaf blueprint owning Lean 4.29 formal specifications & proofs (`0 sorry`, strict standard-axiom allowlist `{propext, Classical.choice, Quot.sound}`), the **Zero-Python `raisin-verify` Native Formal Tool** (`coverage`, `conformance`, `witness`, `regression`, `mutate`), executable Rust ↔ Lean 142-cell / DBM / BitVec / `RaisinTT` trace conformance, and genuine compiler-pass fault-injection mutation testing. Strictly zero Python scripts and zero sibling imports from `x86`.

## Checklist

- [x] [VER-001] Lean 4.29 Core Equivalence, Conservative Superset & Overlap/Arena-Sound Pipeline Refinement Kernel (`formal/Specs/`): `0 sorry`, Standard Axioms Only Across `AntiCartesian.lean`, `StateMachines.lean`, `LeanEquivSuperset.lean`, `MirTV.lean`, `X86Refinement.lean`, and `PipelineRefinement.lean`; Align Executable Lean Transitions Bit-for-Bit with Rust Returned-Arena `@r` Invalidation (`P0-02`), `inout Arena` Exclusivity (`P0-03`), Overlap-Guarded Vectorization (`P0-01`), Canonical DBM Negative-Cycle vs Overflow Precedence (`P1-06`), and Multi-Block Loop/Memory Pipeline Refinement (`P1-09`)
  - layer: L3
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: formal/Specs/AntiCartesian.lean, formal/Specs/StateMachines.lean, formal/Specs/LeanEquivSuperset.lean, formal/Specs/MirTV.lean, formal/Specs/X86Refinement.lean, formal/Specs/PipelineRefinement.lean, verify/gates/VER-001.sh
  - oracle: verify/gates/VER-001.sh
  - tier: T3
  - budget: loc<4900
  - est_loc: 4450
  - estimate_basis: incremental formal/Specs alignment & multi-block pipeline/arena/overlap/DBM-precedence theorems across 6 Lean modules (~4,380 active spec/proof scope) + verify/gates/VER-001.sh (~70 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-002] Anti-Cartesian Typed Linear Cell Partition (`TypedCoverage.lean` + `coverage_obligations.json` Schema v3 Across All 8 Multi-Hop Machines) & Zero-Python Native Coverage Oracle Verifier (`raisin-verify coverage --self-test`): Delete `verify/check_coverage.py`; Emit & Kernel-Check `CoverageOracle.lean` with Exact Manifest Bijection, 17-Conjunct Master Theorem Type Assertion, and Exact-Set `#print axioms` Audit; Close `P1-02` by Executing Real 4/4 Corrupted-Manifest Negative Self-Tests (`delete_row`, `mutate_guard`, `string_bool`, `spoof_master_theorem`) Inside `raisin-verify coverage --self-test`
  - layer: L4
  - depends_on: [VER-001]
  - owned_paths: formal/Specs/TypedCoverage.lean, formal/Specs/CoverageOracle.lean, formal/coverage_obligations.json, targets/formal_verify/raisin_verify/src/coverage.rs, targets/formal_verify/raisin_verify/src/main.rs, targets/formal_verify/raisin_verify/src/lib.rs, verify/check_coverage.py, verify/gates/VER-002.sh
  - oracle: verify/gates/VER-002.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3850
  - estimate_basis: TypedCoverage.lean + coverage_obligations.json updates (~3,100 LOC) + native Ring-0 raisin-verify coverage & 4/4 negative self-test runner (~680 LOC, replacing deleted 420-LOC verify/check_coverage.py) + verify/gates/VER-002.sh (~70 LOC)
  - canon: [C-VURO-CORE, C-NGP-EXP]

- [x] [VER-003] Executable Rust ↔ Lean 4.29 Shared-Corpus Trace Conformance & Multi-Block `.rsn` Witness Verifier (`raisin-verify conformance` & `raisin-verify witness`): Close `P1-06` & `P1-09` by Feeding Identical Serialized Fixtures (All Applicable 142 Typed Cells, Permuted/Disconnected/Overflow DBM Graphs Including `[(0,0,-1),(1,0,2-2^100)]`, `BitVec32`/`BitVec64` Full Op Matrix, `RaisinTT` Nested-Binder Shift/Subst/WHNF Cases, and Multi-Block `.rsn` Corpus Programs) Through Both Production Rust and `lake env lean --run`, Asserting 100% Verdict & State Equality
  - layer: L4
  - depends_on: [VER-002, plt#PLT-004]
  - owned_paths: formal/Specs/ConformanceRunner.lean, targets/formal_verify/raisin_verify/src/conformance.rs, verify/gates/VER-003.sh
  - oracle: verify/gates/VER-003.sh
  - tier: T3
  - budget: loc<4500
  - est_loc: 2450
  - estimate_basis: executable Lean JSON/TSV conformance runner in formal/Specs/ConformanceRunner.lean (~650 LOC) + Rust raisin-verify conformance & multi-block .rsn Lean witness emitter (~1,720 LOC) + verify/gates/VER-003.sh (~80 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-004] Individually Selectable 1-Mutation-Twin Regression Suite & Genuine Compiler-Pass Fault-Injection Mutation-Kill Harness (`raisin-verify regression` & `raisin-verify mutate`): Delete `verify/ngp_boost/score_oracle.py`; Close `P1-07` & `P2` by Splitting Monolithic `mutation_kill_80_of_80` into Individually Addressable Exact-`(ErrorCode, Span)` + Compiling-Positive-Twin Checks (Fixing `M67` & All `.is_err()` False Positives), Injecting ≥32 Live Compiler-Pass Mutants Across Typeck/Prover/SSA-Opt/`RaisinTT`, and Enforcing `0` Surviving Mutants Against the `.rsn` Corpus
  - layer: L6
  - depends_on: [top#M-002]
  - owned_paths: targets/formal_verify/raisin_verify/src/regression.rs, targets/formal_verify/raisin_verify/src/mutate.rs, verify/ngp_boost/, verify/gates/VER-004.sh
  - oracle: verify/gates/VER-004.sh
  - tier: T3
  - budget: loc<4600
  - est_loc: 2750
  - estimate_basis: refactored per-ID exact-diagnostic + positive-twin regression runner (~1,450 LOC) + >=32 live compiler-pass fault-injection mutant trials & native Ring-0 oracle scorer (~1,220 LOC, replacing deleted 166-LOC score_oracle.py) + verify/gates/VER-004.sh (~80 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE, C-RATTLE-GAP]

- [x] [VER-005] Lean 4.29 v0.3 Non-Vacuous Formal Extension, Extended Rust↔Lean Conformance & ≥48-Mutant Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize with Negative Sensitivity Counterexamples (`0 sorry`, `{propext, Classical.choice, Quot.sound}` Only): Sub-Slice `(root, lo, hi-lo, gen, mut)` Provenance + `(Slice, inout MutSlice)` Overlap Rejection + Odd-Offset `Aligned64` Clearing, Tagged-Union Payload `enum` Exhaustive `match` Totality, Linear-Scan RegAlloc Spill-Slot Disjointness + `Call`/`syscall`(`rcx,r11`) Clobber Preservation (`linear_scan_interference_refines_mir`), and `List.Perm` Permutation-Confluent 3-Stage Bootstrap Determinism; Extend Authoritative `coverage_obligations.json` + `ConformanceRunner.lean` (`0` Mismatches), `raisin-verify regression` (`>= 96` Exact-Code Twin Checks), and `raisin-verify mutate` (`>= 48` Live Pass Mutants Including ≥8 Targeted v0.3 Faults, `0` Survivors)
  - layer: L9
  - depends_on: [VER-004, plt#PLT-005]
  - owned_paths: formal/Specs/V03Soundness.lean, formal/Specs/TypedCoverage.lean, formal/Specs/ConformanceRunner.lean, formal/coverage_obligations.json, targets/formal_verify/raisin_verify/src/conformance.rs, targets/formal_verify/raisin_verify/src/regression.rs, targets/formal_verify/raisin_verify/src/mutate.rs, verify/gates/VER-005.sh
  - oracle: verify/gates/VER-005.sh
  - tier: T3
  - budget: loc<4600
  - est_loc: 2550
  - estimate_basis: incremental delta over VER-001..004: Lean 4.29 v0.3 specs, proofs & negative counterexamples across formal/Specs/ (~1,080 LOC) + extended coverage_obligations.json & ConformanceRunner.lean fixtures (~420 LOC) + regression.rs (>=96 cases) & mutate.rs (>=48 live pass mutants) + score oracle update (~970 LOC) + gate VER-005.sh (~80 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-006] Lean 4.29 `v0.4` Non-Vacuous Soundness Extension, Extended Rust↔Lean Conformance & ≥56-Mutant Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize with Negative Sensitivity Counterexamples (`0 sorry`, `{propext, Classical.choice, Quot.sound}` Only): (1) Generalized `inout` Scalar/Enum Write-Back, Duplicate-`inout` Aliasing Rejection & Caller Fact Invalidation Across `inout` Calls; (2) Hygienic Module-Scoped Symbol Resolution (Local `const` Shadowing Without Cross-Module Collision vs Flat-Merge Collision Counterexample); (3) Generic `Option<T>`/`Result<T, E>` + `|` Or-Pattern Match Exhaustiveness & Static `impl` Dispatch Refinement; (4) Interactive `os::*` `effect(io)` & Stale-Buffer Isolation; Extend Authoritative `coverage_obligations.json` + `TypedCoverage.lean` + `ConformanceRunner.lean` (`0` Mismatches), `raisin-verify regression` (`>= 112` Exact-Code Twin Cases), and `raisin-verify mutate` (`>= 56` Live Pass Mutants Including ≥8 Targeted `v0.4` Faults, `0` Survivors)
  - layer: L13
  - depends_on: [VER-005, plt#PLT-006]
  - owned_paths: formal/lakefile.toml, formal/Specs/V04Soundness.lean, formal/Specs/TypedCoverage.lean, formal/Specs/ConformanceRunner.lean, formal/coverage_obligations.json, targets/formal_verify/raisin_verify/src/conformance.rs, targets/formal_verify/raisin_verify/src/regression.rs, targets/formal_verify/raisin_verify/src/mutate.rs, verify/gates/VER-006.sh
  - oracle: verify/gates/VER-006.sh
  - tier: T3
  - budget: loc<4200
  - est_loc: 2150
  - estimate_basis: incremental delta over VER-005: formal/Specs/V04Soundness.lean proofs & negative counterexamples (~620 LOC) + TypedCoverage.lean/coverage_obligations.json/ConformanceRunner.lean v0.4 cells & vectors (~460 LOC) + conformance.rs/regression.rs (>=112 cases)/mutate.rs (>=56 live pass mutants) (~970 LOC) + gate VER-006.sh (~100 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-007] Lean 4.29 `v0.5` Soundness Proofs (LE Byte-Memory Bounds, `mmsghdr` Stride Non-Overlap & `BitVec` Rotate Refinement), Extended Conformance & Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V05Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only) with Negative Counterexamples: (1) `readU16LE`/`writeU16LE`/`U32LE`/`U64LE` Roundtrip, Disjoint-Offset Non-Interference & Wrap-Safe DBM `off + width <= len` Bounds Safety; (2) `BitVec.rotateLeft`/`rotateRight` Modulo-Width Hardware Count-Mask Refinement (`k & 31` / `k & 63`, Including `k = 0`); (3) `sendmmsg`/`recvmmsg` Batch Stride Bounds Safety (`i < count ∧ len_i <= stride ∧ stride * count <= buf_len -> i * stride + len_i <= buf_len`) & Non-Overlap Disjointness; Preserve `formal/coverage_obligations.json` Untouched for `M-005.sh` While Extending `raisin-verify` Conformance (`0` Mismatches), Regression (`>= 124` Twin Cases) & Pass-Mutation (`>= 62` Live Mutants, `0` Survivors)
  - layer: L16
  - depends_on: [VER-006, plt#PLT-007]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/gates/VER-007.sh
  - oracle: verify/gates/VER-007.sh
  - tier: T3
  - budget: loc<2600
  - est_loc: 1850
  - estimate_basis: incremental delta over VER-006: formal/Specs/V05Soundness.lean & lakefile.toml (~640 LOC) + raisin_verify conformance/regression (>=124)/mutate (>=62) extensions (~1,080 LOC) + gate VER-007.sh (~130 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-008] Lean 4.29 `v0.6` Soundness Proofs (MIR Inlining `inout` & Alias Refinement, Fast-Prover 1-Hop/Interval/RPO Equivalence, 2-Address `blake3_g`/`sipround` & 7-Round Schedule), Extended Regression (`>=134`) & Live Pass-Mutation Suite (`>=70`) (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V06Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only) with Negative Sensitivity Counterexamples: (1) Opt-1 MIR Small-Function Inlining Direct vs Copy-Setup Refinement (`f(z, z)` Aliasing Counterexample) & Multi-Block Branch Refinement; (2) Inlined Memory/SubSlice Conservative `AliasClass::MayAlias` Reset Soundness (`NoAlias(0)` vs `NoAlias(1)` Collision Counterexample); (3) Opt-3 Fast Prover `proves_diff_fast` 1-Hop + Direct-Interval + Non-Neg Skip + RPO Post-Fixpoint + Dense `vreg_flags` Equivalence with `dbmDecideQuery` (Disconnected Negative-Cycle, Overflow & Missing-Flag Counterexamples); (4) 2-Address `blake3_g`/`sipround` Equivalence over `BitVec 32`/`BitVec 64` + 16-Register Non-Interference + 7-Round Static Message Schedule Exactness; Preserve `formal/coverage_obligations.json` & `VER-007.sh` Untouched While Extending `raisin-verify` Regression (`>=134` Twins) & Pass-Mutation (`>=70` Live Mutants, `0` Survivors)
  - layer: L19
  - depends_on: [VER-007, plt#PLT-008]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/gates/VER-008.sh
  - oracle: verify/gates/VER-008.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1350
  - estimate_basis: incremental delta over VER-007: formal/Specs/V06Soundness.lean & lakefile.toml (~560 LOC) + raisin_verify regression (>=134 cases) & mutate (>=70 live pass mutants + v0.6 score markers) (~650 LOC) + gate VER-008.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-011] Lean 4.29 `v0.9` Soundness Proofs (`formal/Specs/V09Soundness.lean`), Extended Regression Twins & Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V09Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only, `>= 20` Public Theorems) with Negative Sensitivity Counterexamples: (1) Short-Circuit `&&`/`||` CFG Equivalence & Trap-Avoidance vs Eager-Trap Counterexample (`#14`); (2) Strict `const` Type/Range Soundness vs `300 % 256 = 44` Truncation Counterexample (`#18`); (3) Contract Constant Folding, By-Value `mut`-Param Entry Snapshot & Call-Site `ensures` Injection Soundness vs Mutated-Param/`inout` Unsoundness Counterexamples (`#11`, `#16`); (4) Non-Wrapping Monotone Row-Major `y * w + x < len` & Zero-Overflow Bound (`w > 0` Derived From `x < w`) vs `MulWrap` (`2^32 *% 2^32 = 0`) & `w = 0` Counterexamples (`#12`); (5) Orthogonal `CpuFeatures` Feature-Gate Safety on Skylake-SP (`avx512=true, sha_ni=false`) vs Monolithic-Gate Illegal-Instruction Counterexample (`#7`); Preserve `formal/coverage_obligations.json` & `VER-007.sh`–`VER-010.sh` Untouched While Extending `raisin-verify` Regression & Live Pass-Mutation Suite (`0` Survivors, `100.00/100`)
  - layer: L22
  - depends_on: [VER-008, plt#PLT-011]
  - owned_paths: formal/Specs/V09Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-011.sh
  - oracle: verify/gates/VER-011.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1250
  - estimate_basis: incremental delta over VER-008: formal/Specs/V09Soundness.lean & lakefile.toml (~460 LOC) + raisin_verify v0.9 regression twins & live pass-mutant cases (~670 LOC) + gate VER-011.sh (~120 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-012] Lean 4.29 `v0.10` Soundness Proofs (`formal/Specs/V10Soundness.lean`), Extended Regression Twins & Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V10Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only, `>= 20` Public Theorems) with Negative Sensitivity Counterexamples: (1) `S1`/`S3` Overflow-Free `ProductBound` vs Unchecked `MulWrap`/`u8` `.min(phi)` Counterexamples; (2) `S2` Mutated-`inout` Call-Contract Exclusion vs Aliasing `sneak(x, x)` Counterexample; (3) `S4` Parenthesized Nat Precedence `(a + b) * c` vs Flat `a + b * c` Counterexample; (4) `A2`/`A3` Pure-Int Single-Arm CMOV Non-Interference vs Multi-Var/Slice Counterexample; (5) `P-03` Granlund–Montgomery `MulHiU64` Constant Division Exactness; (6) `P-04` BitAnd Mask (`x & m <= m`) & `Rem` (`x % m < m`) Bounds Soundness; (7) `P-06` `eq_mask_u8` Bitmask & `ctz64` Exactness; Preserve `formal/coverage_obligations.json` & `VER-007.sh`–`VER-011.sh` Untouched While Extending `raisin-verify` Twins (`>= 152`) & Live Pass Mutants (`>= 84`, `0` Survivors, `100.00/100`)
  - layer: L25
  - depends_on: [VER-011, plt#PLT-012]
  - owned_paths: formal/Specs/V10Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-012.sh
  - oracle: verify/gates/VER-012.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 950
  - estimate_basis: incremental delta over VER-011: formal/Specs/V10Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify v0.10 regression twins & live pass-mutant cases (~450 LOC) + gate VER-012.sh (~120 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-013] Lean 4.29 `v0.11` BLAS, JEDEC Packing, Dominator/Unsigned-Widen, `inout` Post-State & CPUID Dispatch Soundness Proofs (`formal/Specs/V11Soundness.lean`), Extended Regression Twins & Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V11Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Dominator Back-Edge & Unsigned `widen >= 0` Soundness vs Negative-Widen Counterexample (`#32`/`#48`); (2) LICM Non-Bypassed Preheader Reachability vs Empty-Preheader Stale-Reg Counterexample (`#47`); (3) Contract Constant-Folding Range Check vs `2^62 * 4` Wrap Counterexample (`#43`); (4) Post-State `inout` `ensures` & Returned-Struct `result.field.len` Soundness (`#23`/`#42`); (5) Multi-Slice `ProductBound` & Interval-Intersection Tightness (`#26`/`#31`/`#33`); (6) GotoBLAS/BLIS Contiguous Micro-Panel Packing Bijectivity (`packA`/`packB`), JEDEC 4K-Skew Non-Aliasing (`(skew_stride * elem) % 4096 != 0`), and Contiguous Broadcast Exactness; (7) `CPUID` + `XGETBV` (`OSXSAVE` & `XCR0[7:5,2:1]`) Runtime Dispatch Safety vs Unguarded-ZMM SIGILL Counterexample (`#7`); Preserve `formal/coverage_obligations.json` & `VER-007.sh`–`VER-012.sh` Untouched While Extending `raisin-verify` Twins (`>= 164`) & Live Pass Mutants (`>= 92`, `0` Survivors, `100.00/100`)
  - layer: L28
  - depends_on: [VER-012, plt#PLT-013]
  - owned_paths: formal/Specs/V11Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-013.sh
  - oracle: verify/gates/VER-013.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1180
  - estimate_basis: incremental delta over VER-012: formal/Specs/V11Soundness.lean & lakefile.toml (~460 LOC) + raisin_verify v0.11 regression twins (>=164) & live pass-mutant cases (>=92) (~580 LOC) + gate VER-013.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-014] Lean 4.29 `v0.12` Complete 4-Prefix BLAS, `.rodata` Numeric Slice Alignment (`#39`), Banded/Packed Indexing, Strided `incx` Bounds & Complex 3M Algebraic Soundness Proofs (`formal/Specs/V12Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V12Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) `#39` 64B-Aligned `.rodata` Typed Slice Element Length & Byte-Offset Bounds vs Misaligned/Mutable Counterexample; (2) Upper/Lower Packed Triangular Index Bijectivity (`packed_idx(i,j) < n*(n+1)/2`) & Banded Matrix `(kl + ku + i - j, j)` Bounds; (3) Strided `incx`/`incy` L1 Access Bounds (`(n - 1) * inc < len`) vs Zero-Stride/Overflow Counterexample; (4) Complex 3M Gauss Multiplication Identity (`(a+bi)(c+di) = (ac-bd) + ((a+b)(c+d)-ac-bd)i`) & Conjugate/Hermitian Symmetry; (5) IEEE-754 `BitCast` (`f32<->u32`, `f64<->u64`) Roundtrip & Quake III `0x5f3759df` Bit-Shift Positivity; (6) Blocked L3 `trsm`/`syrk`/`symm` Panel Partition Equivalence; Preserve `formal/coverage_obligations.json` & `VER-007.sh`–`VER-013.sh` Untouched While Extending `raisin-verify` Twins (`>= 172`) & Live Pass Mutants (`>= 98`, `0` Survivors, `100.00/100`)
  - layer: L31
  - depends_on: [VER-013, plt#PLT-014]
  - owned_paths: formal/Specs/V12Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-014.sh
  - oracle: verify/gates/VER-014.sh
  - tier: T3
  - budget: loc<2000
  - est_loc: 960
  - estimate_basis: formal/Specs/V12Soundness.lean & lakefile.toml (~420 LOC) + raisin_verify v0.12 regression twins (>=172) & live pass mutants (>=98) (~400 LOC) + VER-014.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-015] Lean 4.29 `v0.13` Parallel BLIS Tile Disjointness, Atomic Barrier Phase Separation, `f16`/`bf16` Conversion & INT8×INT8 Accumulator Overflow-Freedom Proofs (`formal/Specs/V13Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V13Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Disjoint Worker Tile Ownership `C[ic..ic+mc, jc..jc+nc]` Proving Data-Race Freedom Across `P` Threads; (2) `packB` Read-Only Barrier Phase Separation & Futex Counter Monotonicity; (3) IEEE-754 `bf16` Truncation/Rounding & `f16` Exponent Bias Conversion Bounds; (4) `i8 * i8 -> i32` Accumulator Overflow-Freedom for `K <= 131072` vs `K = 131073` Counterexample; (5) Batched GEMM Offset Disjointness & SPSC Ring-Buffer Wraparound Safety; Extend `raisin-verify` Regressions (`>= 180`), Disk Twins (`>= 97`), Live Pass Mutants (`>= 104`, `0` Survivors, `100.00/100`) + `VER-015.sh`
  - layer: L34
  - depends_on: [VER-014, plt#PLT-015]
  - owned_paths: formal/Specs/V13Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-015.sh
  - oracle: verify/gates/VER-015.sh
  - tier: T3
  - budget: loc<2000
  - est_loc: 920
  - estimate_basis: formal/Specs/V13Soundness.lean & lakefile.toml (~400 LOC) + raisin_verify M173..M180 & MUT-99..MUT-104 (~380 LOC) + VER-015.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-016] Lean 4.29 `v0.14` Core LAPACK Soundness Proofs — Householder Orthogonality, Givens Norm Preservation, Blocked WY Panel Equivalence, Symmetric Tridiagonal & Banded/Thomas Indexing (`formal/Specs/V14Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V14Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Householder Reflection Symmetry & Involution (`H^2 = I`, `H^T H = I` over exact rings); (2) Givens 2x2 Rotation Orthogonality (`c^2 + s^2 = 1 => det = 1` & norm invariance `(c*x+s*y)^2 + (-s*x+c*y)^2 = x^2+y^2`); (3) Blocked LU/Cholesky Trailing Schur Complement Index Bounds & Non-Aliasing; (4) Tridiagonal Thomas Forward/Backward Sweep Bounds & Banded `dgbsv` Storage Bounds (`2*kl + ku + 1`); (5) SVD Low-Rank & Pseudoinverse Dimension Contracts; Extend `raisin-verify` Regressions (`>= 186`), Live Pass Mutants (`>= 110`, `0` Survivors, `100.00/100`) + `VER-016.sh`
  - layer: L37
  - depends_on: [VER-015, plt#PLT-016]
  - owned_paths: formal/Specs/V14Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-016.sh
  - oracle: verify/gates/VER-016.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V14Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M181..M186 & MUT-105..MUT-110 (~360 LOC) + VER-016.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-017] Lean 4.29 `v0.15` True N-D NumPy Tensor Soundness Proofs — Broadcast Compatibility, N-D Flat-Offset Bounds, Reshape Volume Invariance & `einsum`→`gemm` Contraction Bijection (`formal/Specs/V15Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V15Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) NumPy Broadcast Compatibility Reflexivity, Symmetry & Associativity (`bcastDim`); (2) N-D C-Order Stride Flat-Offset Bounds (`flat_idx < numel`) & Unravel/Ravel Roundtrip; (3) Zero-Copy `reshape` Volume Invariance & Axis-Permutation Bijection (`transpose`/`swapaxes`); (4) `einsum`/`tensordot` → `gemm` Free/Contracted Index Bijection; (5) `searchsorted` Monotonicity, `histogram` Bin Bounds & `pad` Reflection Index Safety; Extend `raisin-verify` Regressions (`>= 192`), Live Pass Mutants (`>= 116`, `0` Survivors, `100.00/100`) + `VER-017.sh`
  - layer: L40
  - depends_on: [VER-016, plt#PLT-017]
  - owned_paths: formal/Specs/V15Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-017.sh
  - oracle: verify/gates/VER-017.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V15Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M187..M192 & MUT-111..MUT-116 (~360 LOC) + VER-017.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-018] Lean 4.29 `v0.16` FFT, Sparse & Random Soundness Proofs — Bit-Reversal Involution, Bluestein Chirp Padding, Parseval Algebraic Identity, CSR `indptr` Monotonicity & PRNG Determinism (`formal/Specs/V16Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V16Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Radix-2 Bit-Reversal Involution & Butterfly Pair Disjointness (`j < j + half < n`); (2) Bluestein Convolution Length `M >= 2*N - 1` Avoiding Circular Wraparound vs `M = N` Aliasing Counterexample; (3) Exact 2-Point & 4-Point DFT Parseval Energy Identity (`|X0|^2 + |X1|^2 = 2(|x0|^2 + |x1|^2)`); (4) CSR `indptr` Monotonicity, Row-Slice Bounds & `coo_to_csr` Total NNZ Conservation; (5) PCG64 128-bit LCG Determinism, `u64_mul_128` Exact Carry Composition & `Xoshiro256PP` Bit-Width Soundness; Extend `raisin-verify` Regressions (`>= 198`), Live Pass Mutants (`>= 122`, `0` Survivors, `100.00/100`) + `VER-018.sh`
  - layer: L43
  - depends_on: [VER-017, plt#PLT-018]
  - owned_paths: formal/Specs/V16Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-018.sh
  - oracle: verify/gates/VER-018.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V16Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M193..M198 & MUT-117..MUT-122 (~360 LOC) + VER-018.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-019] Lean 4.29 `v0.17` Special Functions & Statistics Soundness Proofs — Domain-Split Coverage, CDF/SF Complementarity, `logsumexp` Shift Invariance, `rankdata` Tie-Averaging Bounds & Binomial/Pascal Identities (`formal/Specs/V17Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V17Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Domain-Split Range Reduction Coverage Without Gaps (`erf`/`gammainc`/`betainc`/`bessel`); (2) Probability Complementarity `cdf + sf = 1` & `[0, 1]` Clamping Invariants; (3) `logsumexp` Shift Invariance & Overflow-Free Non-Positive Shifted Exponents (`x_i - m <= 0`); (4) `rankdata` 1-Based Tie-Averaging Bounds & Rank-Sum Identity `sum(1..n) = n*(n+1)/2`; (5) Binomial Symmetry, Pascal Recurrence, Welch-Satterthwaite DOF Bounds & Lanczos `.rodata` Table Bounds; Extend `raisin-verify` Regressions (`>= 204`), Live Pass Mutants (`>= 128`, `0` Survivors, `100.00/100`) + `VER-019.sh`
  - layer: L46
  - depends_on: [VER-018, plt#PLT-019]
  - owned_paths: formal/Specs/V17Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-019.sh
  - oracle: verify/gates/VER-019.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V17Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M199..M204 & MUT-123..MUT-128 (~360 LOC) + VER-019.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-020] Lean 4.29 `v0.18` SciPy Domains Soundness Proofs — Brent Bracket Invariant, L-BFGS Circular Ring, GK15 Symmetry, SOS Biquad Bounds, `cdist` Gram Identity, KDTree Partition & 2D Orientation (`formal/Specs/V18Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V18Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 24` Public Theorems) with Negative Sensitivity Counterexamples: (1) Bisection/Brent Sign-Bracket Preservation & Halving Progress; (2) L-BFGS Circular History Ring Modular Indexing & Hungarian Bijection Bounds; (3) GK15 `.rodata` Table Bounds & Simpson Even-Interval Requirement; (4) Cox–de Boor Knot Span Bounds & SOS Biquad `6*s + 5` Storage Bounds; (5) Euclidean `cdist` Gram Identity `||x - y||^2 = ||x||^2 + ||y||^2 - 2<x,y>`, `pdist` Condensed Index `n*(n-1)/2`, KDTree Partition Disjointness & 2D CCW Cross-Product Anti-Symmetry; Extend `raisin-verify` Regressions (`>= 212`), Live Pass Mutants (`>= 136`, `0` Survivors, `100.00/100`) + `VER-020.sh`
  - layer: L49
  - depends_on: [VER-019, plt#PLT-020]
  - owned_paths: formal/Specs/V18Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-020.sh
  - oracle: verify/gates/VER-020.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V18Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M205..M212 & MUT-129..MUT-136 (~360 LOC) + VER-020.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-021] Lean 4.29 `v1.0-sci` DataFrame v2 & SIMD Columnar I/O Soundness Proofs — Arrow Null-Bitmap Word/Bit Safety, Hash-Join Key-Equality & Capacity Bounds, `join_asof` Monotonicity, CSV Quote-Parity XOR Involution & Arrow IPC Frame Offset Bounds (`formal/Specs/V19Soundness.lean`, `targets/formal_verify/raisin_verify/`): Mechanize in `formal/Specs/V19Soundness.lean` (`0 sorry`, `0 axiom`, Standard Axioms Only, `>= 28` Public Theorems -> `>= 856` Total Public Lean Theorems) with Negative Sensitivity Counterexamples: (1) Arrow Null-Bitmap Word/Bit Index Bounds (`row / 64 < (n + 63) / 64`, `row % 64 < 64`) & `set_valid`/`is_valid` Roundtrip; (2) Relational Hash Join Output Capacity & Key-Equality Soundness; (3) Time-Series `join_asof` Sorted-Key Monotonicity & Tolerance Non-Negativity; (4) `melt_2d` Cardinality `n_rows * n_cols` & `ewm_mean` Weight Positivity; (5) CSV Quote-Parity XOR Involution (`b ^^ true ^^ true = b`) & SIMD 64B Block Boundary Safety; (6) Binary Arrow IPC Header/Column Offset Non-Overlap & Checksum Framing; Extend `raisin-verify` Regressions (`>= 220`), Live Pass Mutants (`>= 144`, `0` Survivors, `100.00/100`) + `VER-021.sh`
  - layer: L52
  - depends_on: [VER-020, plt#PLT-021]
  - owned_paths: formal/Specs/V19Soundness.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-021.sh
  - oracle: verify/gates/VER-021.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: formal/Specs/V19Soundness.lean & lakefile.toml (~380 LOC) + raisin_verify M213..M220 & MUT-137..MUT-144 (~360 LOC) + VER-021.sh (~140 LOC)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-022] Lean 4.29 `v1.0.1` Executable Prover Hardening Soundness Proofs Fulfilling Read-Only `V20_22Contracts.lean` (`formal/Proofs/V20ProverHardening.lean`, `targets/formal_verify/raisin_verify/`): prove ALL frozen Wave-21 contracts in `formal/Specs/Contracts/V20_22Contracts.lean` (read-only, strictly outside worker `owned_paths`!) with ZERO tautological `Nat` `omega` theater (`0 sorry`, `0 axiom`, `{propext, Classical.choice, Quot.sound}` only): (1) executable `DbmGraph` 1-pivot Fourier-Motzkin elimination (`dbm_pivot_elim_preserves_entailment`) + negative `naive_edge_drop_loses_transitivity` (`decide` witness, `#52`); (2) finite-lattice `meetSliceLenIntervals` convergence & soundness (`#49`); (3) 1-hop diff-interval tightening (`#50`); (4) `BitVec 64` unsigned `ushr`/`ushl` soundness + negative signed (`-1#64`) & shift-mask (`k=64`) counterexamples (`#51`); (5) `Ne` + `Le` -> `Lt` refinement (`#53`) & `List.Perm` `ingestFixpoint` order invariance (`#56`); verify via `verify_lean.py oracle lean:Proofs.V20ProverHardening.v20_all_sound --project formal --spec-dir formal/Specs/Contracts` (`lake build` + external `leanchecker` + `#print axioms`) AND live `raisin-verify score` (NO `--skip-lean`!, `>= 228` reg, `>= 150` live pass mutants, `0` survivors, `100.00/100`) + `VER-022.sh`
  - layer: L56
  - depends_on: [plt#PLT-022]
  - owned_paths: formal/Proofs/V20ProverHardening.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-022.sh
  - oracle: verify/gates/VER-022.sh
  - tier: T3
  - budget: loc<1600
  - est_loc: 780
  - estimate_basis: formal/Proofs/V20ProverHardening.lean & lakefile.toml (~350) + raisin_verify M221..M228 & MUT-145..MUT-150 (~290) + VER-022.sh incl. leanchecker & live conformance (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-023] Lean 4.29 `v1.1-mem` Shared Cross-Repo `ExtentFreezeMachine`, `SlabAbiV1`, `ProfileCascadeV1`, `LineageGcV1` & `[T; N]` Proofs + Live TSV Conformance (`formal/Proofs/V21ExtentAndSlabAbi.lean`, `targets/formal_verify/raisin_verify/`): prove ALL frozen Wave-22 contracts in read-only `formal/Specs/Contracts/V20_22Contracts.lean` certifying BOTH `raisin` AND `../zenpi`: (1) `ExtentFreezeMachine`: `extent_lease_blocks_direct_and_aliased_unmap` (+ negative `F02` aliased unmap witness), `arena_freeze_rejects_stack_tier1_and_aliased_mutslice_call` (+ negative `F02` `sneak_write` counterexample proving static `E_ARENA_WRITE_FROZEN` before `SIGSEGV`), `non_shrinking_worm_inode_zero_sigbus`, and `[T; N]` packed/strided bounds (`#8`); (2) shared `SlabAbiV1` executable byte codecs (`decode (encode x) = some x`, overflow-free `RelSpan32` frame containment, torn-tail prefix recovery); (3) `ProfileCascadeV1` (`effective_profile_non_escalation`) & `LineageGcV1` (`lineage_hardlink_gc_preserves_live_prefixes`, `depth8_coalesce_vma_bound`); wire live `ConformanceRunner.lean` to shared `verify/conformance/slab_abi_v1.tsv`; verify via `verify_lean.py oracle lean:Proofs.V21ExtentAndSlabAbi.v21_all_sound --project formal --spec-dir formal/Specs/Contracts` (`leanchecker` + `#print axioms`) AND live `raisin-verify score` (NO `--skip-lean`!, `>= 236` reg, `>= 158` mutants, `0` survivors, `100.00/100`) + `VER-023.sh`
  - layer: L60
  - depends_on: [plt#PLT-024]
  - owned_paths: formal/Proofs/V21ExtentAndSlabAbi.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-023.sh
  - oracle: verify/gates/VER-023.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 940
  - estimate_basis: formal/Proofs/V21ExtentAndSlabAbi.lean & ConformanceRunner TSV wiring (~440) + raisin_verify M229..M236 & MUT-151..MUT-158 (~360) + VER-023.sh incl. leanchecker (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-024] Lean 4.29 `v1.2-pi` AES-GCM, `tls13_seal_gather` KV-Cache Prefix Equivalence & Zygote Post-Fork Zero-CoW/FD/Nonce Isolation Proofs (`formal/Proofs/V22AesAndZygote.lean`, `targets/formal_verify/raisin_verify/`): prove ALL frozen Wave-23 contracts in read-only `formal/Specs/Contracts/V20_22Contracts.lean`: (1) `aes128_gcm_ctr32_non_overlap` (`len <= 2^36 - 32` avoids 32-bit counter wrap, `#7`); (2) `tls13_seal_gather_plaintext_equivalence` (`concatPlaintext (sealGather chunks) = concat chunks`, guaranteeing 100% upstream LLM KV-cache byte identity across dynamic `cache_control` splicing); (3) `zygote_post_fork_zero_cow_dirty_on_frozen_pages` + `post_fork_fd_and_entropy_isolation` (proving `0` writes to frozen prefix pages and disjoint child `epfd`/`sigfd`/`getrandom` nonce state); verify via `verify_lean.py oracle lean:Proofs.V22AesAndZygote.v22_all_sound --project formal --spec-dir formal/Specs/Contracts` (`leanchecker` + `#print axioms`) AND live `raisin-verify score` (NO `--skip-lean`!, `>= 244` reg, `>= 164` mutants, `0` survivors, `100.00/100`) + `VER-024.sh`
  - layer: L64
  - depends_on: [plt#PLT-026]
  - owned_paths: formal/Proofs/V22AesAndZygote.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-024.sh
  - oracle: verify/gates/VER-024.sh
  - tier: T3
  - budget: loc<1600
  - est_loc: 820
  - estimate_basis: formal/Proofs/V22AesAndZygote.lean & lakefile.toml (~380) + raisin_verify M237..M244 & MUT-159..MUT-164 (~300) + VER-024.sh incl. leanchecker (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-025] Lean 4.29 `v1.3-arm64` AAPCS64, ARMv8.0-A MikroTik No-LSE Safety, Multi-Page `AT_PAGESZ` `ArenaFreeze` & `SlabABI v1` Cross-Arch Parity Proofs (`formal/Proofs/V24Arm64Refinement.lean`, `targets/formal_verify/raisin_verify/`): prove ALL frozen Wave-24 contracts in read-only `formal/Specs/Contracts/V24Arm64Contracts.lean` (strictly outside worker `owned_paths`!, `0 sorry`, `0 axiom`, standard axioms only): (1) `aapcs64_sp_16byte_alignment_preserved` + `x18_darwin_platform_reg_never_clobbered` + callee-saved `x19..x28, d8..d15` preservation; (2) `arm64_ll_sc_v80_baseline_no_lse_sigill` (proving baseline ARMv8.0-A emits 0 LSE opcodes for MikroTik Cortex-A53/A72 + negative LSE-on-v8.0 counterexample) & `arm64_hwcap_crypto_dispatch_fallback_sound`; (3) `arm64_page_align_64k_elf_loads_on_4k_16k_64k` (`∀ p ∈ {4096, 16384, 65536}, p ∣ 65536`) + runtime `AT_PAGESZ` `ArenaFreeze` alignment soundness; (4) `arm64_linux_syscall_asm_generic_sound` (verified `x8` syscall table, `0` legacy x86-only numbers) & `arm64_slab_abi_v1_le_parity` against shared `verify/conformance/slab_abi_v1.tsv`; verify via `verify_lean.py oracle lean:Proofs.V24Arm64Refinement.v24_all_sound --project formal --spec-dir formal/Specs/Contracts` (`lake build` + external `leanchecker` + `#print axioms`) AND live `raisin-verify score` (NO `--skip-lean`!, `>= 252` reg, `>= 170` live pass mutants, `0` survivors, `100.00/100`) + `VER-025.sh`
  - layer: L69
  - depends_on: [plt#PLT-027]
  - owned_paths: formal/Proofs/V24Arm64Refinement.lean, formal/lakefile.toml, targets/formal_verify/raisin_verify/, verify/gates/VER-025.sh
  - oracle: verify/gates/VER-025.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 860
  - estimate_basis: formal/Proofs/V24Arm64Refinement.lean & lakefile.toml (~410) + raisin_verify M245..M252 & MUT-165..MUT-170 (~310) + VER-025.sh incl. leanchecker (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-026] Lean 4.29 `v1.4-usage` Pi-v3 Usage Ledger Conservation, Zero-Skip & `<= 6`-GPR ABI Proofs (`formal/Proofs/V25UsageLedgerSoundness.lean`, `formal/lakefile.toml`): prove ALL frozen Wave-25 contracts in read-only `formal/Specs/Contracts/V25UsageLedgerContracts.lean` (strictly outside worker `owned_paths`!, `0 sorry`, `0 axiom`, `{propext, Classical.choice, Quot.sound}` only): `OutputConservationProp`, `InputConservationProp` (zero Anthropic `cacheWrite` double-billing), `RoundTripScanProp`, `ZeroSkipProp`, `Wave25GprBudgetProp`, plus negative double-count counterexample (`decide` witness); certify via `verify_lean.py oracle lean:Proofs.V25UsageLedgerSoundness.v25_all_sound --project formal --spec-dir formal/Specs/Contracts` (`lake build` + external `leanchecker` + `#print axioms`) via `verify/gates/VER-026.sh`
  - layer: L72
  - depends_on: [plt#PLT-028]
  - owned_paths: formal/Proofs/V25UsageLedgerSoundness.lean, formal/lakefile.toml, verify/gates/VER-026.sh
  - oracle: verify/gates/VER-026.sh
  - tier: T2
  - budget: loc<700
  - est_loc: 260
  - estimate_basis: formal/Proofs/V25UsageLedgerSoundness.lean & lakefile.toml (~180) + verify/gates/VER-026.sh (~80)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-027] Wave-26 `v1.5-occam` Exhaustive `U8`/`I32`/`I64`/`F32`/`F64` Rewrite Oracle, Non-SSA Random MIR Pass-Diff Fuzzer & `PassConfig` Bisector, Live Pass Mutants (`MUT-171..176`) & Lean 4.29 `V26OccamSoundness.lean` Certification: implement `raisin_verify/src/fuzz_oracle.rs` (exhaustive `256x256` `U8` + `14x14` signed `I32`/`I64` + IEEE-754 `F32`/`F64` boundary rewrite oracle + seeded non-SSA/`let mut`/`inout`/`SubSlice` random MIR pass-diff fuzzer checking `verify_mir` + `RefEval(O0/O2/O3)` + CLI-subprocess native diff + automatic `PassConfig` single-pass bisector); add live pass fault-injection mutants `MUT-171..176` (`SubRel`, `PrvFpBound`, `GVN`, `LocalDSE`, `check_alloc`, `ZBF`) in `mutate.rs` (`0` survivors); prove ALL 5 frozen contracts + negative counterexamples in read-only `formal/Specs/Contracts/V26OccamContracts.lean` inside `formal/Proofs/V26OccamSoundness.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `{propext, Classical.choice, Quot.sound}` only) and certify via `verify_lean.py oracle lean:Proofs.V26OccamSoundness.v26_all_sound --project formal --spec-dir formal/Specs/Contracts` (`lake build` + external `leanchecker`) via `verify/gates/VER-027.sh`
  - layer: L76
  - depends_on: [VER-026, plt#PLT-030]
  - owned_paths: targets/formal_verify/raisin_verify/src/, formal/Proofs/V26OccamSoundness.lean, formal/lakefile.toml, verify/gates/VER-027.sh
  - oracle: verify/gates/VER-027.sh
  - tier: T3
  - budget: loc<2000
  - est_loc: 1320
  - estimate_basis: raisin_verify/src/fuzz_oracle.rs exhaustive 256x256 U8 + 14x14 I32/I64 + F32/F64 lattice + non-SSA/inout/SubSlice random MIR generator + verify_mir/RefEval/CLI-subprocess diff + PassConfig bisector (~680) + mutate.rs MUT-171..176 targeting SubRel/PrvFpBound/GVN/DSE/check_alloc/ZBF (~180) + formal/Proofs/V26OccamSoundness.lean + lakefile.toml proving all 5 V26OccamContracts + negative counterexamples via external leanchecker (~320) + VER-027.sh (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [VER-028] Wave-27 Lean 4.29 `V27BlasRooflineSoundness.lean` Certification & Exhaustive Fuzz/Mutation Non-Regression: prove ALL 5 frozen contracts in read-only `formal/Specs/Contracts/V27BlasRooflineContracts.lean` inside `formal/Proofs/V27BlasRooflineSoundness.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `{propext, Classical.choice, Quot.sound}` only): `LaneAxpyChunkProp`, `PreheaderRangeGuardProp`, `SibDispRingIdentityProp`, `Bmi1AndnEquivProp`, and `CommutativeInPlaceAluProp`; certify via `verify_lean.py oracle lean:Proofs.V27BlasRooflineSoundness.v27_all_sound --project formal --spec-dir formal/Specs/Contracts` (`lake build` + external `leanchecker`); re-run `raisin-verify fuzz` + `176/176` live pass mutants via `verify/gates/VER-028.sh`
  - layer: L80
  - depends_on: [VER-027, plt#PLT-031]
  - owned_paths: formal/Proofs/V27BlasRooflineSoundness.lean, formal/lakefile.toml, verify/gates/VER-028.sh
  - oracle: verify/gates/VER-028.sh
  - tier: T2
  - budget: loc<600
  - est_loc: 220
  - estimate_basis: formal/Proofs/V27BlasRooflineSoundness.lean (~140) + VER-028.sh (~80)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]
