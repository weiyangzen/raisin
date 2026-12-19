# Raisin — Platform Blueprint (`plt`)

```yaml
blueprint_id: plt
role: platform
same_name_gantt: docs/01_Platform_Gantt.md
stable_id_pattern: ^PLT-\d{3}$
revision: v3.3
budget_enforcement: empirical
```

> Shared Ring-0 (`0` external crates) compiler core consumed by BOTH `x86` (native backend + benchmarks) and `ver` (Lean 4 formal verification + differential/mutation oracles), strictly satisfying Rule-of-Two and zero reverse dependencies.

## Checklist

- [x] [PLT-001] Ring-0 Arena-Allocated Frontend, Typechecker, Auto-SoA `Table<T>` / `Arena` / `simd<T,N>` Lowering, Contiguous `FlatSSA-MIR`, and Bit-Exact `RefEval` Interpreter (`platform/raisin_core/`)
  - layer: L1
  - depends_on: [top#M-001]
  - owned_paths: platform/raisin_core/, verify/gates/PLT-001.sh
  - oracle: verify/gates/PLT-001.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3200
  - estimate_basis: anchored to vuro platform/vuro_v15_unified (4,419 LOC): lexer/parser FlatAST (~900) + typeck/Auto-SoA/Arena/SIMD (~1,000) + FlatSSA-MIR lowering (~700) + RefEval + unit tests (~600)
  - capability: raisin_core_frontend_flatir
  - canon: [C-VURO-CORE, C-LEARN-OPT]

- [x] [PLT-002] Ring-0 Always-On `<3 ms` Decidable `i128`-DBM/Interval/Static-`@r`-Region/Provenance-Alias/Effect Static Prover, Mid-End SSA Optimizer (ConstFold, GVN/CSE, LICM, StrengthRed, BoundsStrip, LoopFusion, Aligned/Unaligned AVX-512/AVX2 Auto-Vec), and SHA-256 Per-Function Incremental Cache (`platform/raisin_prove_opt/`)
  - layer: L2
  - depends_on: [PLT-001]
  - owned_paths: platform/raisin_prove_opt/, verify/gates/PLT-002.sh
  - oracle: verify/gates/PLT-002.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 2900
  - estimate_basis: anchored to vuro platform/linear_contract_checker (3,147 LOC): i128 DBM/@r region/provenance/effect prover (~1,200) + SSA opt/fusion/auto-vec (~1,100) + SHA-256 incremental cache + tests (~600)
  - capability: raisin_static_prover_ssa_opt
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-RATTLE-GAP]

- [x] [PLT-003] Ring-0 Better-Lean Dependent-Type & Proof Kernel (`RaisinTT` in `platform/raisin_tt/`): arena hash-consed dependent product/lambda/inductive/`Eq`/`Nat`/`BitVec` typechecker, O(1) WHNF cache, built-in certified `dbm_decide` & `bv_norm` decision oracles, parallel multi-threaded batch checking, content-addressed proof cache, and standalone Lean 4 certificate exporter (`--export-lean`)
  - layer: L2
  - depends_on: [PLT-002]
  - owned_paths: platform/raisin_tt/, verify/gates/PLT-003.sh
  - oracle: verify/gates/PLT-003.sh
  - tier: T2
  - budget: loc<4500
  - est_loc: 2400
  - estimate_basis: Ring-0 arena hash-consed kernel (~850) + WHNF/defeq/inductive checker (~650) + dbm_decide/bv_norm + parallel cache + Lean 4 emitter & tests (~900)
  - capability: raisintt_better_lean_kernel
  - canon: [C-VURO-CORE, C-RATTLE-GAP]

- [x] [PLT-004] Cycle 2 Zero-HashMap Flat-Vec Compiler & Proof Engine Upgrade (`H2.4`): replace per-block `HashMap`/`HashSet` in `raisin_prove_opt` with dense `Vec`-indexed bitsets/tables, pre-size `AstArena`/`MirFn` slabs, add `BranchlessSelect` (`cmov`) diamond recognizer + `Crc32cStream` pattern metadata for 3-way parallel hardware CRC folding (`<2.2 ms` cold 2KL compile)
  - layer: L5
  - depends_on: [top#M-002, PLT-001, PLT-002]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, verify/gates/PLT-004.sh
  - oracle: verify/gates/PLT-004.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3400
  - estimate_basis: measured platform/raisin_core + platform/raisin_prove_opt incremental flat-Vec refactor (~500 delta over 2,700 existing LOC)
  - capability: raisin_zero_hashmap_flat_pipeline
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-VURO-CORE]

- [x] [PLT-005] Cycle 3 Zero-Copy Frontend & Safe Single-Def MIR Copy-Coalescing (`H3.1`): eliminate per-identifier `String` allocations & `HashMap` scope lookups in `raisin_core` (`parser.rs`, `mir.rs`) and add safe single-use SSA copy-coalescing in `raisin_prove_opt` (`<2.3 ms` cold 2KL compile, 30%+ fewer MIR copies)
  - layer: L7
  - depends_on: [top#M-003, PLT-004]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, verify/gates/PLT-005.sh
  - oracle: verify/gates/PLT-005.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3750
  - estimate_basis: measured platform/raisin_core + platform/raisin_prove_opt (~3,400 LOC) + fast flat scope/interner + safe copy-coalescing pass (~350 delta LOC)
  - capability: raisin_zero_copy_frontend_coalesce
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-VURO-CORE]

- [x] [PLT-006] NGP-Boost R1–R3 Ring-0 Frontend, Interprocedural Prover, and `RaisinTT` Soundness Hardening (`F01`–`F10`, `P0-1`, `P0-3`–`P0-6`): duplicate decl rejection, checked contracts/casts/conditions/indices/`.len`, lexical `lease` LIFO return unwinding + balanced-stack check, interprocedural cross-param arena reset & duplicate `inout` alias rejection, exact `RefEval` IEEE-754/physical-64B parity, full 128-bit DBM proposition reification, and unified compact-node super-source Bellman-Ford DBM parity across `prover.rs` & `kernel.rs`
  - layer: L9
  - depends_on: [top#M-004, PLT-005, PLT-003]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, platform/raisin_tt/, verify/gates/PLT-006.sh
  - oracle: verify/gates/PLT-006.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3900
  - estimate_basis: incremental soundness hardening delta across platform/raisin_core (~1,150 LOC), platform/raisin_prove_opt (~1,650 LOC), platform/raisin_tt (~1,050 LOC), and gate script (~50 LOC)
  - capability: raisin_ngp_r3_sound_prover_and_tt
  - canon: [C-NGP-EXP, C-VURO-CORE, C-RATTLE-GAP]
