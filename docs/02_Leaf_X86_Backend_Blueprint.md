# Raisin — Native x86-64 Backend, Differential Runner & Silicon Benchmark Leaf Blueprint (`x86`)

```yaml
blueprint_id: x86
role: leaf
same_name_gantt: docs/02_Leaf_X86_Backend_Gantt.md
stable_id_pattern: ^X86-\d{3}$
revision: v3.3
budget_enforcement: empirical
```

> Leaf blueprint owning direct Ring-0 x86-64 / VEX AVX2 / EVEX AVX-512 machine-code emission, freestanding `ET_EXEC` & relocatable `ET_REL` ELF64 generation, the **Zero-Python `raisin` Native CLI** (`check`, `prove`, `build`, `run`, `test`, `bench`, `table`, `xray`), the 5-way `RefEval` ↔ Native differential execution engine, and the `B1`–`B7` silicon benchmark suite. Strictly zero Python scripts and zero sibling imports from `ver`.

## Checklist

- [x] [X86-001] Direct Ring-0 x86-64 / VEX AVX2 / EVEX AVX-512 Encoder with Decoded Disassembly Oracle, Freestanding `ET_EXEC` + Relocatable `ET_REL` (`SHN_UNDEF`, `R_X86_64_PLT32` Addend `-4`) ELF64 Writer, and Fail-Closed `raisin` CLI (`targets/x86_backend/raisin_x86/`): Close `P1-01` & `P1-04` by Hard-Rejecting Unknown/Malformed CLI Flags (Supporting `--cpu`/`--cpu=`, `--opt`/`--opt=`, `--emit`/`--emit=`), Verifying Emitted ELF Types & Relocations Against C-Linked Executables, and Decoding Every Emitted Instruction Form (`rax..r15`, `xmm0..zmm31`, `k1..k7`, `rbp`/`r13` disp0, `rsp`/`r12` SIB, `disp8`/`disp32`) Against System Disassembler Output
  - layer: L3
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-001.sh
  - oracle: verify/gates/X86-001.sh
  - tier: T2
  - budget: loc<4200
  - est_loc: 2350
  - estimate_basis: measured asm_x86.rs (958 LOC) + elf64.rs (232 LOC) + strict CLI parser & cache envelope verifier (~420 LOC) + exhaustive objdump/llvm-mc decoded operand & C-relocation unit suite (~740 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-RATTLE-GAP]

- [x] [X86-002] Sound MIR-to-x86-64 / AVX2 / AVX-512 Lowering, 5/8/11-Pool GPR & Vector Register Allocator, and Hardware `crc32c` + `pclmulqdq` Emitter (`targets/x86_backend/raisin_x86/`): Close `P0-01` (Consume Prover Alias Tags; Emit Runtime Non-Overlap Guard on `ExternMayAlias` Slice Pairs & Fix EVEX `{k1}` Masked Tail for Arbitrary Remainder Lengths `1..VL-1`), `P1-03` & `P1-04` (5/8/11-GPR Pool Spill-Pressure Matrix Preserving `rbx, rbp, r12..r15, rsp` Across Nested Calls, Guard-Page Inactive-Lane Masked Load/Store Safety, Trap-Safe `CMOV` Cost Model, 64-Bit Const `LICM` + Inverted Loop Latches, `crc_fold.rs` `tail_4x`/`tail_1x`, and `ud2` Safety Traps)
  - layer: L4
  - depends_on: [X86-001, plt#PLT-002]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-002.sh
  - oracle: verify/gates/X86-002.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3450
  - estimate_basis: measured lower_x86.rs (2,992 LOC) + crc_fold.rs (214 LOC) refactored with overlap-guarded vectorization, exact EVEX k1 tail fix, and 5/8/11-pool spill/ABI canary tests (~244 net delta LOC)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-LEARN-ELF, C-VURO-CORE]

- [x] [X86-003] Zero-Python Native `.rsn` Test & 5-Way Differential Execution Engine (`raisin test [--diff]` in `targets/x86_backend/raisin_x86/`): Execute `stdlib/` & `tests/` `.rsn` Corpus Comparing `RefEval(O0)` == `RefEval(O2)` == `RefEval(O3)` == `Native(Scalar)` == `Native(AVX2)` == `Native(AVX-512)` on `{ReturnBits, FullBackingMemory, ArenaCursor, Return|Trap(SIGILL/SIGFPE)}` Across Integer/Shift/Div/NaN Boundaries, SIMD/CRC Lengths `0..193`, Overlapping Views `{-VL,-1,0,+1,+VL}`, Cold==Warm Authenticated Cache Recovery, and 1-Mutation Positive/Negative Twins
  - layer: L4
  - depends_on: [X86-002, plt#PLT-004]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-003.sh
  - oracle: verify/gates/X86-003.sh
  - tier: T3
  - budget: loc<4200
  - est_loc: 2150
  - estimate_basis: native Ring-0 fork-exec/mmap C-ABI differential & SIGILL/SIGFPE trap harness (~1,350 LOC) + randomized seeded .rsn expression/loop/memory generator (~550 LOC) + CLI/cache/twin integration assertions & gate X86-003.sh (~250 LOC)
  - canon: [C-NGP-EXP, C-LEARN-ELF, C-VURO-CORE]

- [x] [X86-004] Zero-Python Native ABBA/BAAB Silicon Benchmark Driver (`raisin bench`) & Verified Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table Renderer (`raisin table --verify`): Delete `run_bench.py` & `render_grand_table.py`; Close `P1-03` in `driver.c` & Native Runner with Explicit `!isnan`/`!isinf` Checks, Full-Column & Untouched-Region Checks, `4 KiB` + `4 MiB` + Non-Power-of-Two Tail Parity (`513`, `65537`, `131075`) on `.rsn` Workloads `B1`–`B7`, Fail-Closed `B7` Lean Verification, Live Anthropic `AnTT` Peer Timing, and Roofline GB/s + `perf stat` X-Ray Collection
  - layer: L6
  - depends_on: [top#M-002, X86-003, plt#PLT-004]
  - owned_paths: targets/x86_backend/raisin_x86/, targets/x86_backend/bench_suite/, benchmarks/workloads/, verify/gates/X86-004.sh
  - oracle: verify/gates/X86-004.sh
  - tier: T3
  - budget: loc<4600
  - est_loc: 2450
  - estimate_basis: NaN-safe multi-size driver.c + rust_peers.rs (~620 LOC) + expanded .rsn workloads B1-B7 (~380 LOC) + native Ring-0 raisin bench ABBA/perf runner (~850 LOC) + native raisin table --verify unified per-column medal renderer/linter (~520 LOC) + gate (~80 LOC), minus deleted Python scripts (-576 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-OPT]
