# 00_Master — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/00_Master_Blueprint.md` (`blueprint_id: top`, `sha256: afd33ea42a33e415`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **5** | Accepted `[x]`: **5** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **2,890**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L0` | `[x]` | `M-001` | Lock `canon/manifest.tsv`, author `docs/LANGUAGE_SPEC.md`, and complete monitored Cycle 1 `gpt-6.3-astra` language-semantics grill audit (`docs/grills/grill_cycle1_63a.md`) | `420 / loc<1500` | `[]` | `verify/gates/M-001.sh` |
| `L10` | `[x]` | `M-005` | NGP-Boost Rounds 1–3 Closure (`F01`–`F15` + Turn-5 `P0-1`..`P0-8`, Full Anti-Cartesian Linear Coverage & 8 Multi-Hop State Machines, Live Anthropic `AnTT` + Dual-Host Silicon Benchmarks, Verified Single Unified Per-Column Medal Grand Table, and Public `weiyangzen/raisin` Release) | `950 / loc<4800` | `[M-004, plt#PLT-006, x86#X86-005, ver#VER-004]` | `verify/gates/M-005.sh` |
| `L4` | `[x]` | `M-002` | Cycle 1 Closure (`Parent P0`): validate `b3ehive v3.3` stack & Lean 4 certification, execute full B1-B7 benchmark (compile, systems kernels, and RaisinTT vs Lean 4 proof speed) & `perf stat` X-Ray forensics on `sansha-165` (`50.165`) and `sansha-55` (`50.55`), and freeze verified Cycle 1 Single-Table Medal Grand Table | `380 / loc<1200` | `[M-001, plt#PLT-003, x86#X86-002, ver#VER-001]` | `verify/gates/M-002.sh` |
| `L6` | `[x]` | `M-003` | Cycle 2 Closure (`Parent P1`): complete monitored Cycle 2 `gpt-6.3-astra` grill (`docs/grills/grill_cycle2_63a.md`), run OFAT ablation (`H2.1..H2.4`) on `50.165` & `50.55`, verify 20/20 mutation kill + 0-sorry Lean 4 proofs, and publish verified Cycle 1 vs Cycle 2 Single-Table Medal Grand Table | `460 / loc<1500` | `[M-002, plt#PLT-004, x86#X86-003, ver#VER-002]` | `verify/gates/M-003.sh` |
| `L8` | `[x]` | `M-004` | Cycle 3 Closure (`Parent P2`, Final Release): complete monitored Cycle 3 `gpt-6.3-astra` grill (`docs/grills/grill_cycle3_63a.md`), verify `24/24` mutation kill + 0-sorry Lean 4.29 proofs + full dual-host silicon benchmarks on `50.165` & `50.55`, render verified Cycle 1 vs Cycle 2 vs Cycle 3 Single-Table Per-Column Medal Grand Table, write honest `README.md`, and push to `weiyangzen/raisin` | `680 / loc<1800` | `[M-003, plt#PLT-005, x86#X86-004, ver#VER-003]` | `verify/gates/M-004.sh` |

```mermaid
flowchart LR
    M_001["M-001 [x]"]
    M_002["M-002 [x]"]
    M_003["M-003 [x]"]
    M_004["M-004 [x]"]
    M_005["M-005 [x]"]
    M_001 --> M_002
    M_002 --> M_003
    M_003 --> M_004
    M_004 --> M_005
```
