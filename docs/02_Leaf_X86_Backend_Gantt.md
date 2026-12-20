# 02_Leaf_X86_Backend — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/02_Leaf_X86_Backend_Blueprint.md` (`blueprint_id: x86`, `sha256: 3194d8c7ccf743d5`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **4** | Accepted `[x]`: **4** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **10,400**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L3` | `[x]` | `X86-001` | Direct Ring-0 x86-64 / VEX AVX2 / EVEX AVX-512 Encoder with Decoded Disassembly Oracle, Freestanding `ET_EXEC` + Relocatable `ET_REL` (`SHN_UNDEF`, `R_X86_64_PLT32` Addend `-4`) ELF64 Writer, and Fail-Closed `raisin` CLI (`targets/x86_backend/raisin_x86/`): Close `P1-01` & `P1-04` by Hard-Rejecting Unknown/Malformed CLI Flags (Supporting `--cpu`/`--cpu=`, `--opt`/`--opt=`, `--emit`/`--emit=`), Verifying Emitted ELF Types & Relocations Against C-Linked Executables, and Decoding Every Emitted Instruction Form (`rax..r15`, `xmm0..zmm31`, `k1..k7`, `rbp`/`r13` disp0, `rsp`/`r12` SIB, `disp8`/`disp32`) Against System Disassembler Output | `2,350 / loc<4200` | `[plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/X86-001.sh` |
| `L4` | `[x]` | `X86-002` | Sound MIR-to-x86-64 / AVX2 / AVX-512 Lowering, 5/8/11-Pool GPR & Vector Register Allocator, and Hardware `crc32c` + `pclmulqdq` Emitter (`targets/x86_backend/raisin_x86/`): Close `P0-01` (Consume Prover Alias Tags; Emit Runtime Non-Overlap Guard on `ExternMayAlias` Slice Pairs & Fix EVEX `{k1}` Masked Tail for Arbitrary Remainder Lengths `1..VL-1`), `P1-03` & `P1-04` (5/8/11-GPR Pool Spill-Pressure Matrix Preserving `rbx, rbp, r12..r15, rsp` Across Nested Calls, Guard-Page Inactive-Lane Masked Load/Store Safety, Trap-Safe `CMOV` Cost Model, 64-Bit Const `LICM` + Inverted Loop Latches, `crc_fold.rs` `tail_4x`/`tail_1x`, and `ud2` Safety Traps) | `3,450 / loc<4800` | `[X86-001, plt#PLT-002]` | `verify/gates/X86-002.sh` |
| `L4` | `[x]` | `X86-003` | Zero-Python Native `.rsn` Test & 5-Way Differential Execution Engine (`raisin test [--diff]` in `targets/x86_backend/raisin_x86/`): Execute `stdlib/` & `tests/` `.rsn` Corpus Comparing `RefEval(O0)` == `RefEval(O2)` == `RefEval(O3)` == `Native(Scalar)` == `Native(AVX2)` == `Native(AVX-512)` on `{ReturnBits, FullBackingMemory, ArenaCursor, Return|Trap(SIGILL/SIGFPE)}` Across Integer/Shift/Div/NaN Boundaries, SIMD/CRC Lengths `0..193`, Overlapping Views `{-VL,-1,0,+1,+VL}`, Cold==Warm Authenticated Cache Recovery, and 1-Mutation Positive/Negative Twins | `2,150 / loc<4200` | `[X86-002, plt#PLT-004]` | `verify/gates/X86-003.sh` |
| `L6` | `[x]` | `X86-004` | Zero-Python Native ABBA/BAAB Silicon Benchmark Driver (`raisin bench`) & Verified Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table Renderer (`raisin table --verify`): Delete `run_bench.py` & `render_grand_table.py`; Close `P1-03` in `driver.c` & Native Runner with Explicit `!isnan`/`!isinf` Checks, Full-Column & Untouched-Region Checks, `4 KiB` + `4 MiB` + Non-Power-of-Two Tail Parity (`513`, `65537`, `131075`) on `.rsn` Workloads `B1`–`B7`, Fail-Closed `B7` Lean Verification, Live Anthropic `AnTT` Peer Timing, and Roofline GB/s + `perf stat` X-Ray Collection | `2,450 / loc<4600` | `[top#M-002, X86-003, plt#PLT-004]` | `verify/gates/X86-004.sh` |

```mermaid
flowchart LR
    X86_001["X86-001 [x]"]
    X86_002["X86-002 [x]"]
    X86_003["X86-003 [x]"]
    X86_004["X86-004 [x]"]
    X86_001 --> X86_002
    X86_002 --> X86_003
    X86_003 --> X86_004
```
