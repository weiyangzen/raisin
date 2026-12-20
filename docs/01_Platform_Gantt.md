# 01_Platform — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/01_Platform_Blueprint.md` (`blueprint_id: plt`, `sha256: f9a0766312f80f11`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **5** | Accepted `[x]`: **5** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **18,200**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L1` | `[x]` | `PLT-001` | Unified `.rsn` Zero-Copy Frontend, Exhaustive Typechecker, `FlatSSA-MIR` Lowering, and Shared-Buffer Offset-View `RefEval` (`platform/raisin_core/`): Parse Systems Items + Native `.rsn` `theorem`/`by` Proofs + `@test`/`@expect_err`/`@expect_trap` Directives; Close `P0-04` (Strict `Bool`-Only `&&`/`||`, Reject Non-Primitive Unary Ops Without `I64` Fabrication, Real `StructLit` & `enum`/`match` Lowering); Add Isolated `lexer`/`parser` Unit Suites & Exhaustive `PrimType × Op / Cast` Matrix; Extend `RefEval` with Shared Backing Allocations & Overlapping Sub-Slice Views | `4,150 / loc<4800` | `[top#M-001]` | `verify/gates/PLT-001.sh` |
| `L2` | `[x]` | `PLT-002` | Interprocedural `i128`-DBM / Returned-Arena `@r` / Exclusivity / Vector-Alias Static Prover, Pass-Isolated `O0`/`O2`/`O3` Flat-Vec SSA Optimizer, and Authenticated SHA-256 Incremental Cache (`platform/raisin_prove_opt/`): Close `P0-01` (Export Prover `NoAlias` vs `ExternMayAlias` Annotations to MIR Loops/MemOps), `P0-02` (Propagate Input `@r` Arena Origins Across `extern "C"` & Internal Return Values/Copies/Branches), `P0-03` (Enforce `MirType::Arena` `inout` Exclusivity Without `reset()`), `P1-06` (Canonical DBM Negative-Cycle vs Overflow Precedence), `P1-08` (Multi-Block FIPS 180-4 SHA-256 + Authenticated `(magic, ver, len, sha256)` Atomic Cache), and `P2` (Distinct `O2` vs `O3` Pipeline + Full-Operand CopyProp/Coalesce + Per-Pass Isolation Entrypoints) | `3,450 / loc<4800` | `[PLT-001]` | `verify/gates/PLT-002.sh` |
| `L2` | `[x]` | `PLT-003` | Deterministic Parallel `.rsn` Proof Kernel & Full-Fidelity Lean 4.29 Exporter (`RaisinTT` in `platform/raisin_tt/`): Elaborate Native `.rsn` `theorem`/`by` & Contract Obligations Directly (Zero Separate `.rtt` Vaporware); Close `P1-05` (Global Pre-Batch Symbol Uniqueness & Topological Dependency Check Ensuring Identical Verdicts Across `--threads 1..N+1`), `P1-06` (Exact DBM Verdict Parity with `prover.rs` & Lean 4.29), and `P2` (Fine-Grained Universe `imax`, Nested-Binder De Bruijn Capture Avoidance, `Symm`/`Trans`, `env_gen` WHNF Invalidation, and Symbolic-Shift/Sparse-Var `export_to_lean4` Verified Live by `lean`) | `2,350 / loc<4500` | `[PLT-002]` | `verify/gates/PLT-003.sh` |
| `L3` | `[x]` | `PLT-004` | Dogfooded `.rsn` Standard Verification Library & Fine-Grained 1-Mutation Twin `.rsn` Corpus (`stdlib/`, `tests/`): Author ≥3,000 LOC of Real `.rsn` Modules Covering Auto-SoA `Table<T>`, `@r` `Arena` Lifecycle & Returned Aliases, Portable `simd<T,N>`, `RaisinTT` `theorem` Suites, Optimizer Pass Fixtures, Overlapping-Slice Views (`{-VL,-1,0,+1,+VL}`), Tail Boundary Lengths (`0..193`), Runtime `@expect_trap` Cases, and Paired Positive/Negative 1-Mutation `@expect_err("E_CODE", line, col)` Twins (`P1-07`) | `3,600 / loc<4800` | `[PLT-003]` | `verify/gates/PLT-004.sh` |
| `L8` | `[x]` | `PLT-005` | General-Purpose `.rsn` v0.3 Frontend, SOTA Single-Thread Dense Prover/Opt, Multi-File `RaisinTT`, General-Purpose Stdlib (`buf`/`str`/`hashmap`/`os`/`json`), Real-World Apps, v0.3 Twin Corpus & Developer Guide (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `platform/raisin_tt/`, `stdlib/`, `examples/`, `tests/`, `docs/GUIDE.md`): Add Decoded `"..."`/`b"..."`/`b'x'` (`MirModule.rodata`), `break`/`continue`/`const`, `MirInst::SubSlice` Tracking `(root, lo, hi-lo, gen, mut)` (Exact Root Provenance, `is_handle_reset`, Odd-Offset `Aligned64` Clearing, ALL `(inout, Any Aliasing)` Pair Checks), Canonical-Path DAG `import` Loader (`module_loader.rs`, Diamond Dedup, `E_IMPORT_CYCLE`) + Backward-Compatible `Span.file_id` & Caret `SourceMap`; Support Internal SROA `struct` ABI, Tagged-Union Payload `enum` + Exhaustive Destructuring `match`, `PrimType`-Monomorphized Generics (Gating `extern "C"` via `E_EXTERN_ABI_UNSUPPORTED`), and `MirInst::OsCall` (`effect(io)`, `i64` Bytes/`-errno`, Embedded-NUL Rejection) in MIR & `RefEval`; Replace `mir.rs`/`parser.rs`/`prover.rs:463-594` Hot `HashMap<String, _>` with Dense `FnId`/`StructId` `Vec` Tables (Single-Threaded on `B1` 2KL; Parallel Strictly `>= 512` Funcs) + Imported `RaisinTT` Theorem Dedup; Author `stdlib/{buf,str,hashmap,os,json}.rsn`, `examples/04_cli_json_tool.rsn`, `examples/05_generics_and_payload_enums.rsn`, ≥18 v0.3 Positive/Negative Twin Pairs (`(Slice, inout MutSlice)` Overlap, Odd-Offset `Aligned64`, Sub-Slice UAF, Import Cycle, Payload-Enum Non-Exhaustive, `extern "C"` Aggregate Rejection, `os::*` Effect Violation) & Refresh `docs/GUIDE.md` | `4,650 / loc<4950` | `[PLT-004]` | `verify/gates/PLT-005.sh` |

```mermaid
flowchart LR
    PLT_001["PLT-001 [x]"]
    PLT_002["PLT-002 [x]"]
    PLT_003["PLT-003 [x]"]
    PLT_004["PLT-004 [x]"]
    PLT_005["PLT-005 [x]"]
    PLT_001 --> PLT_002
    PLT_002 --> PLT_003
    PLT_003 --> PLT_004
    PLT_004 --> PLT_005
```
