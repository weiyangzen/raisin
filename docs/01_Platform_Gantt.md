# 01_Platform — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/01_Platform_Blueprint.md` (`blueprint_id: plt`, `sha256: d87f95cdd7ffad8e`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **6** | Accepted `[x]`: **6** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **19,550**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L1` | `[x]` | `PLT-001` | Ring-0 Arena-Allocated Frontend, Typechecker, Auto-SoA `Table<T>` / `Arena` / `simd<T,N>` Lowering, Contiguous `FlatSSA-MIR`, and Bit-Exact `RefEval` Interpreter (`platform/raisin_core/`) | `3,200 / loc<4800` | `[top#M-001]` | `verify/gates/PLT-001.sh` |
| `L2` | `[x]` | `PLT-002` | Ring-0 Always-On `<3 ms` Decidable `i128`-DBM/Interval/Static-`@r`-Region/Provenance-Alias/Effect Static Prover, Mid-End SSA Optimizer (ConstFold, GVN/CSE, LICM, StrengthRed, BoundsStrip, LoopFusion, Aligned/Unaligned AVX-512/AVX2 Auto-Vec), and SHA-256 Per-Function Incremental Cache (`platform/raisin_prove_opt/`) | `2,900 / loc<4800` | `[PLT-001]` | `verify/gates/PLT-002.sh` |
| `L2` | `[x]` | `PLT-003` | Ring-0 Better-Lean Dependent-Type & Proof Kernel (`RaisinTT` in `platform/raisin_tt/`): arena hash-consed dependent product/lambda/inductive/`Eq`/`Nat`/`BitVec` typechecker, O(1) WHNF cache, built-in certified `dbm_decide` & `bv_norm` decision oracles, parallel multi-threaded batch checking, content-addressed proof cache, and standalone Lean 4 certificate exporter (`--export-lean`) | `2,400 / loc<4500` | `[PLT-002]` | `verify/gates/PLT-003.sh` |
| `L5` | `[x]` | `PLT-004` | Cycle 2 Zero-HashMap Flat-Vec Compiler & Proof Engine Upgrade (`H2.4`): replace per-block `HashMap`/`HashSet` in `raisin_prove_opt` with dense `Vec`-indexed bitsets/tables, pre-size `AstArena`/`MirFn` slabs, add `BranchlessSelect` (`cmov`) diamond recognizer + `Crc32cStream` pattern metadata for 3-way parallel hardware CRC folding (`<2.2 ms` cold 2KL compile) | `3,400 / loc<4800` | `[top#M-002, PLT-001, PLT-002]` | `verify/gates/PLT-004.sh` |
| `L7` | `[x]` | `PLT-005` | Cycle 3 Zero-Copy Frontend & Safe Single-Def MIR Copy-Coalescing (`H3.1`): eliminate per-identifier `String` allocations & `HashMap` scope lookups in `raisin_core` (`parser.rs`, `mir.rs`) and add safe single-use SSA copy-coalescing in `raisin_prove_opt` (`<2.3 ms` cold 2KL compile, 30%+ fewer MIR copies) | `3,750 / loc<4800` | `[top#M-003, PLT-004]` | `verify/gates/PLT-005.sh` |
| `L9` | `[x]` | `PLT-006` | NGP-Boost R1–R3 Ring-0 Frontend, Interprocedural Prover, and `RaisinTT` Soundness Hardening (`F01`–`F10`, `P0-1`, `P0-3`–`P0-6`): duplicate decl rejection, checked contracts/casts/conditions/indices/`.len`, lexical `lease` LIFO return unwinding + balanced-stack check, interprocedural cross-param arena reset & duplicate `inout` alias rejection, exact `RefEval` IEEE-754/physical-64B parity, full 128-bit DBM proposition reification, and unified compact-node super-source Bellman-Ford DBM parity across `prover.rs` & `kernel.rs` | `3,900 / loc<4800` | `[top#M-004, PLT-005, PLT-003]` | `verify/gates/PLT-006.sh` |

```mermaid
flowchart LR
    PLT_001["PLT-001 [x]"]
    PLT_002["PLT-002 [x]"]
    PLT_003["PLT-003 [x]"]
    PLT_004["PLT-004 [x]"]
    PLT_005["PLT-005 [x]"]
    PLT_006["PLT-006 [x]"]
    PLT_001 --> PLT_002
    PLT_002 --> PLT_003
    PLT_001 --> PLT_004
    PLT_002 --> PLT_004
    PLT_004 --> PLT_005
    PLT_005 --> PLT_006
    PLT_003 --> PLT_006
```
