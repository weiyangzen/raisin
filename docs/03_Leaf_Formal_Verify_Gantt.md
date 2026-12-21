# 03_Leaf_Formal_Verify — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/03_Leaf_Formal_Verify_Blueprint.md` (`blueprint_id: ver`, `sha256: 82a7dffdbff7240d`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **6** | Accepted `[x]`: **6** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **18,200**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L13` | `[x]` | `VER-006` | Lean 4.29 `v0.4` Non-Vacuous Soundness Extension, Extended Rust↔Lean Conformance & ≥56-Mutant Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize with Negative Sensitivity Counterexamples (`0 sorry`, `{propext, Classical.choice, Quot.sound}` Only): (1) Generalized `inout` Scalar/Enum Write-Back, Duplicate-`inout` Aliasing Rejection & Caller Fact Invalidation Across `inout` Calls; (2) Hygienic Module-Scoped Symbol Resolution (Local `const` Shadowing Without Cross-Module Collision vs Flat-Merge Collision Counterexample); (3) Generic `Option<T>`/`Result<T, E>` + `|` Or-Pattern Match Exhaustiveness & Static `impl` Dispatch Refinement; (4) Interactive `os::*` `effect(io)` & Stale-Buffer Isolation; Extend Authoritative `coverage_obligations.json` + `TypedCoverage.lean` + `ConformanceRunner.lean` (`0` Mismatches), `raisin-verify regression` (`>= 112` Exact-Code Twin Cases), and `raisin-verify mutate` (`>= 56` Live Pass Mutants Including ≥8 Targeted `v0.4` Faults, `0` Survivors) | `2,150 / loc<4200` | `[VER-005, plt#PLT-006]` | `verify/gates/VER-006.sh` |
| `L3` | `[x]` | `VER-001` | Lean 4.29 Core Equivalence, Conservative Superset & Overlap/Arena-Sound Pipeline Refinement Kernel (`formal/Specs/`): `0 sorry`, Standard Axioms Only Across `AntiCartesian.lean`, `StateMachines.lean`, `LeanEquivSuperset.lean`, `MirTV.lean`, `X86Refinement.lean`, and `PipelineRefinement.lean`; Align Executable Lean Transitions Bit-for-Bit with Rust Returned-Arena `@r` Invalidation (`P0-02`), `inout Arena` Exclusivity (`P0-03`), Overlap-Guarded Vectorization (`P0-01`), Canonical DBM Negative-Cycle vs Overflow Precedence (`P1-06`), and Multi-Block Loop/Memory Pipeline Refinement (`P1-09`) | `4,450 / loc<4900` | `[plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/VER-001.sh` |
| `L4` | `[x]` | `VER-002` | Anti-Cartesian Typed Linear Cell Partition (`TypedCoverage.lean` + `coverage_obligations.json` Schema v3 Across All 8 Multi-Hop Machines) & Zero-Python Native Coverage Oracle Verifier (`raisin-verify coverage --self-test`): Delete `verify/check_coverage.py`; Emit & Kernel-Check `CoverageOracle.lean` with Exact Manifest Bijection, 17-Conjunct Master Theorem Type Assertion, and Exact-Set `#print axioms` Audit; Close `P1-02` by Executing Real 4/4 Corrupted-Manifest Negative Self-Tests (`delete_row`, `mutate_guard`, `string_bool`, `spoof_master_theorem`) Inside `raisin-verify coverage --self-test` | `3,850 / loc<4800` | `[VER-001]` | `verify/gates/VER-002.sh` |
| `L4` | `[x]` | `VER-003` | Executable Rust ↔ Lean 4.29 Shared-Corpus Trace Conformance & Multi-Block `.rsn` Witness Verifier (`raisin-verify conformance` & `raisin-verify witness`): Close `P1-06` & `P1-09` by Feeding Identical Serialized Fixtures (All Applicable 142 Typed Cells, Permuted/Disconnected/Overflow DBM Graphs Including `[(0,0,-1),(1,0,2-2^100)]`, `BitVec32`/`BitVec64` Full Op Matrix, `RaisinTT` Nested-Binder Shift/Subst/WHNF Cases, and Multi-Block `.rsn` Corpus Programs) Through Both Production Rust and `lake env lean --run`, Asserting 100% Verdict & State Equality | `2,450 / loc<4500` | `[VER-002, plt#PLT-004]` | `verify/gates/VER-003.sh` |
| `L6` | `[x]` | `VER-004` | Individually Selectable 1-Mutation-Twin Regression Suite & Genuine Compiler-Pass Fault-Injection Mutation-Kill Harness (`raisin-verify regression` & `raisin-verify mutate`): Delete `verify/ngp_boost/score_oracle.py`; Close `P1-07` & `P2` by Splitting Monolithic `mutation_kill_80_of_80` into Individually Addressable Exact-`(ErrorCode, Span)` + Compiling-Positive-Twin Checks (Fixing `M67` & All `.is_err()` False Positives), Injecting ≥32 Live Compiler-Pass Mutants Across Typeck/Prover/SSA-Opt/`RaisinTT`, and Enforcing `0` Surviving Mutants Against the `.rsn` Corpus | `2,750 / loc<4600` | `[top#M-002, VER-003]` | `verify/gates/VER-004.sh` |
| `L9` | `[x]` | `VER-005` | Lean 4.29 v0.3 Non-Vacuous Formal Extension, Extended Rust↔Lean Conformance & ≥48-Mutant Live Pass-Mutation Suite (`formal/`, `targets/formal_verify/raisin_verify/`): Mechanize with Negative Sensitivity Counterexamples (`0 sorry`, `{propext, Classical.choice, Quot.sound}` Only): Sub-Slice `(root, lo, hi-lo, gen, mut)` Provenance + `(Slice, inout MutSlice)` Overlap Rejection + Odd-Offset `Aligned64` Clearing, Tagged-Union Payload `enum` Exhaustive `match` Totality, Linear-Scan RegAlloc Spill-Slot Disjointness + `Call`/`syscall`(`rcx,r11`) Clobber Preservation (`linear_scan_interference_refines_mir`), and `List.Perm` Permutation-Confluent 3-Stage Bootstrap Determinism; Extend Authoritative `coverage_obligations.json` + `ConformanceRunner.lean` (`0` Mismatches), `raisin-verify regression` (`>= 96` Exact-Code Twin Checks), and `raisin-verify mutate` (`>= 48` Live Pass Mutants Including ≥8 Targeted v0.3 Faults, `0` Survivors) | `2,550 / loc<4600` | `[VER-004, plt#PLT-005]` | `verify/gates/VER-005.sh` |

```mermaid
flowchart LR
    VER_001["VER-001 [x]"]
    VER_002["VER-002 [x]"]
    VER_003["VER-003 [x]"]
    VER_004["VER-004 [x]"]
    VER_005["VER-005 [x]"]
    VER_006["VER-006 [x]"]
    VER_001 --> VER_002
    VER_002 --> VER_003
    VER_003 --> VER_004
    VER_004 --> VER_005
    VER_005 --> VER_006
```
