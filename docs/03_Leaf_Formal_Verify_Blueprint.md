# Raisin — Formal Verification & Mutation-Kill Leaf Blueprint (`ver`)

```yaml
blueprint_id: ver
role: leaf
same_name_gantt: docs/03_Leaf_Formal_Verify_Gantt.md
stable_id_pattern: ^VER-\d{3}$
revision: v3.3
budget_enforcement: empirical
```

> Leaf blueprint owning Lean 4 formal specifications & proofs (`0 sorry`, strict standard-axiom allowlist), Alive2-style per-program `MirTV` emitter, executable `X86Refinement` semantic model, and mandatory `>= 16/16` Compiler Mutation-Kill Gate. Strictly zero sibling imports from `x86`.

## Checklist

- [x] [VER-001] Lean 4 Formal Kernel (`AntiCartesian.lean`, `LeanEquivSuperset.lean`, `MirTV.lean`, `X86Refinement.lean` — 0 `sorry`, strict 3-axiom allowlist proving `RaisinTT` core equivalence & conservative superset over Lean 4 plus MIR & x86-64 refinement), Real Per-Program Lean Witness Emitter (`raisin_verify`), and Mandatory `16/16` Compiler Mutation-Kill Gate
  - layer: L3
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/gates/VER-001.sh
  - oracle: verify/gates/VER-001.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3400
  - estimate_basis: anchored to vuro formal/V15Specs + platform/verify_ir_tv (4,203 LOC): Lean specs/proofs incl LeanEquivSuperset (~1,450) + per-program MirTV/X86Refinement witness emitter (~1,150) + 16-bug mutation-kill suite & gate (~800)
  - canon: [C-VURO-CORE, C-RATTLE-GAP]

- [x] [VER-002] Cycle 2 Lean 4.29 Soundness Extension (`CMOV` branchless refinement, GPR register-allocation preservation, `crc32c` XOR-linearity folding theorem in `X86Refinement.lean`, `0 sorry`) + Expanded `20/20` Compiler Mutation-Kill Gate
  - layer: L5
  - depends_on: [top#M-002, VER-001, plt#PLT-004]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/gates/VER-002.sh
  - oracle: verify/gates/VER-002.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3800
  - estimate_basis: existing VER-001 (~1,150 LOC) + CMOV/regalloc/CRC-linearity Lean proofs (~200 LOC) + 4 new mutation tests (~150 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE]

- [x] [VER-003] Cycle 3 Lean 4.29 Formal Soundness (`x86_inverted_loop_equiv`, `x86_licm_const_hoist_sound`, `x86_copy_coalesce_sound` in `X86Refinement.lean`, `0 sorry`, standard axioms only) + Expanded `24/24` Compiler Mutation-Kill Gate
  - layer: L7
  - depends_on: [top#M-003, VER-002, plt#PLT-005]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/gates/VER-003.sh
  - oracle: verify/gates/VER-003.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 4100
  - estimate_basis: existing VER-002 (~1,500 LOC) + inverted-loop/LICM/copy-coalesce Lean proofs (~180 LOC) + 4 new mutation tests (~140 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE]

- [x] [VER-004] NGP-Boost R1–R3 Lean 4.29 Full Anti-Cartesian Linear Coverage (`142` Typed Cells: `101` Reachable + `41` Unreachable across `8` Multi-Hop State Machines, `354` Public / `442` Total Theorems, `0 sorry`, Standard Axioms Only), Fail-Closed `check_coverage.py` (`221/221` Exact-Set Axiom Audits + 17-Conjunct Canonical Master Lock + 4/4 Negative Self-Tests), Architectural RSP Coherence & Column-Pointer Transfer, Positive Lean 4.29 Disproof (`M64`), and `80/80` Mutation-Kill Gate
  - layer: L9
  - depends_on: [top#M-004, VER-003, plt#PLT-006]
  - owned_paths: formal/, targets/formal_verify/raisin_verify/, verify/check_coverage.py, verify/gates/VER-004.sh
  - oracle: verify/gates/VER-004.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 4600
  - estimate_basis: Schema v3 TypedCoverage + StateMachines + PipelineRefinement + CoverageOracle + check_coverage.py + 80/80 mutation suite incremental delta (~4,600 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE, C-RATTLE-GAP]
