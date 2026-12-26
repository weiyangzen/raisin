# Raisin — Lean 4.29 Formal Kernel, Conformance & Pass-Mutation Leaf Blueprint (`ver`)

```yaml
blueprint_id: ver
role: leaf
same_name_gantt: docs/03_Leaf_Formal_Verify_Gantt.md
stable_id_pattern: ^VER-\d{3}$
revision: v3.3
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
  - depends_on: [top#M-002, VER-003]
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
