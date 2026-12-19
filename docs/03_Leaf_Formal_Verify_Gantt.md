# 03_Leaf_Formal_Verify — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/03_Leaf_Formal_Verify_Blueprint.md` (`blueprint_id: ver`, `sha256: 5226022a5ae044c6`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **3** | Accepted `[x]`: **3** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **11,300**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L3` | `[x]` | `VER-001` | Lean 4 Formal Kernel (`AntiCartesian.lean`, `LeanEquivSuperset.lean`, `MirTV.lean`, `X86Refinement.lean` — 0 `sorry`, strict 3-axiom allowlist proving `RaisinTT` core equivalence & conservative superset over Lean 4 plus MIR & x86-64 refinement), Real Per-Program Lean Witness Emitter (`raisin_verify`), and Mandatory `16/16` Compiler Mutation-Kill Gate | `3,400 / loc<4800` | `[plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/VER-001.sh` |
| `L5` | `[x]` | `VER-002` | Cycle 2 Lean 4.29 Soundness Extension (`CMOV` branchless refinement, GPR register-allocation preservation, `crc32c` XOR-linearity folding theorem in `X86Refinement.lean`, `0 sorry`) + Expanded `20/20` Compiler Mutation-Kill Gate | `3,800 / loc<4800` | `[top#M-002, VER-001, plt#PLT-004]` | `verify/gates/VER-002.sh` |
| `L7` | `[x]` | `VER-003` | Cycle 3 Lean 4.29 Formal Soundness (`x86_inverted_loop_equiv`, `x86_licm_const_hoist_sound`, `x86_copy_coalesce_sound` in `X86Refinement.lean`, `0 sorry`, standard axioms only) + Expanded `24/24` Compiler Mutation-Kill Gate | `4,100 / loc<4800` | `[top#M-003, VER-002, plt#PLT-005]` | `verify/gates/VER-003.sh` |

```mermaid
flowchart LR
    VER_001["VER-001 [x]"]
    VER_002["VER-002 [x]"]
    VER_003["VER-003 [x]"]
    VER_001 --> VER_002
    VER_002 --> VER_003
```
