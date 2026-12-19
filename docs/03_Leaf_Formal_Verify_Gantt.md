# 03_Leaf_Formal_Verify — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/03_Leaf_Formal_Verify_Blueprint.md` (`blueprint_id: ver`, `sha256: dc77119c859962c0`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **4** | Accepted `[x]`: **4** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **15,900**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L3` | `[x]` | `VER-001` | Lean 4 Formal Kernel (`AntiCartesian.lean`, `LeanEquivSuperset.lean`, `MirTV.lean`, `X86Refinement.lean` — 0 `sorry`, strict 3-axiom allowlist proving `RaisinTT` core equivalence & conservative superset over Lean 4 plus MIR & x86-64 refinement), Real Per-Program Lean Witness Emitter (`raisin_verify`), and Mandatory `16/16` Compiler Mutation-Kill Gate | `3,400 / loc<4800` | `[plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/VER-001.sh` |
| `L5` | `[x]` | `VER-002` | Cycle 2 Lean 4.29 Soundness Extension (`CMOV` branchless refinement, GPR register-allocation preservation, `crc32c` XOR-linearity folding theorem in `X86Refinement.lean`, `0 sorry`) + Expanded `20/20` Compiler Mutation-Kill Gate | `3,800 / loc<4800` | `[top#M-002, VER-001, plt#PLT-004]` | `verify/gates/VER-002.sh` |
| `L7` | `[x]` | `VER-003` | Cycle 3 Lean 4.29 Formal Soundness (`x86_inverted_loop_equiv`, `x86_licm_const_hoist_sound`, `x86_copy_coalesce_sound` in `X86Refinement.lean`, `0 sorry`, standard axioms only) + Expanded `24/24` Compiler Mutation-Kill Gate | `4,100 / loc<4800` | `[top#M-003, VER-002, plt#PLT-005]` | `verify/gates/VER-003.sh` |
| `L9` | `[x]` | `VER-004` | NGP-Boost R1–R3 Lean 4.29 Full Anti-Cartesian Linear Coverage (`142` Typed Cells: `101` Reachable + `41` Unreachable across `8` Multi-Hop State Machines, `354` Public / `442` Total Theorems, `0 sorry`, Standard Axioms Only), Fail-Closed `check_coverage.py` (`221/221` Exact-Set Axiom Audits + 17-Conjunct Canonical Master Lock + 4/4 Negative Self-Tests), Architectural RSP Coherence & Column-Pointer Transfer, Positive Lean 4.29 Disproof (`M64`), and `80/80` Mutation-Kill Gate | `4,600 / loc<4800` | `[top#M-004, VER-003, plt#PLT-006]` | `verify/gates/VER-004.sh` |

```mermaid
flowchart LR
    VER_001["VER-001 [x]"]
    VER_002["VER-002 [x]"]
    VER_003["VER-003 [x]"]
    VER_004["VER-004 [x]"]
    VER_001 --> VER_002
    VER_002 --> VER_003
    VER_003 --> VER_004
```
