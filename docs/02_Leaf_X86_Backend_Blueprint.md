# Raisin — Native x86-64 Backend & CPU Benchmark Leaf Blueprint (`x86`)

```yaml
blueprint_id: x86
role: leaf
same_name_gantt: docs/02_Leaf_X86_Backend_Gantt.md
stable_id_pattern: ^X86-\d{3}$
revision: v3.3
budget_enforcement: empirical
```

> Leaf blueprint owning direct Ring-0 x86-64 / AVX2 / AVX-512 EVEX machine-code emission, in-memory Linux ELF64 executable generation, the `raisin` CLI, and the B1–B6 CPU benchmark & `perf stat` X-Ray suite. Strictly zero sibling imports from `ver`.

## Checklist

- [x] [X86-001] Direct Ring-0 Native x86-64 + AVX2/AVX-512 EVEX Assembler, Linear-Scan Register Allocator (`GPR + XMM/YMM/ZMM + k1..k7`, Internal Fast ABI + SysV C-ABI Thunks), MIR-to-x86-64 Lowering (`vmovups` default / proven-64B `vmovaps`, AVX-512 `{k1}` tail vs AVX2 scalar tail), Freestanding Linux ELF64 Writer, and `raisin` CLI (`check`, `prove`, `build`, `run`, `xray`)
  - layer: L3
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-001.sh
  - oracle: verify/gates/X86-001.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3500
  - estimate_basis: measured encoder/ELF scope: x86-64 REX/VEX/EVEX encoder (~1,100) + regalloc/ABI & MIR lowering (~1,300) + freestanding ELF64 & syscall runtime (~450) + CLI (`check/prove/build/run/xray`) + tests (~650)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-RATTLE-GAP]

- [x] [X86-002] Real Systems & Proof-Speed Benchmark Suite (`B1` Compile Speed, `B2` Auto-SoA Physics, `B3` Checksum/Byte-Scanner, `B4` LZ-Class Codec, `B5` Ray-Tracer, `B6` ExprC/Pipeline, `B7` RaisinTT vs Lean 4.29 Proof Speed), ABBA/BAAB Interleaved Harness, Roofline GB/s + `perf stat` X-Ray Collector, and Verified Single-Table Medal Generator (`render_grand_table.py --verify`)
  - layer: L3
  - depends_on: [X86-001, plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: targets/x86_backend/bench_suite/, benchmarks/workloads/, verify/gates/X86-002.sh
  - oracle: verify/gates/X86-002.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3100
  - estimate_basis: 7 workloads x (~220 LOC .rsn/.rtt + fair Rust/C/Lean4 peers) = ~2,000 LOC + ABBA/BAAB perf/roofline runner & render_grand_table.py (~1,100 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-OPT]

- [x] [X86-003] Cycle 2 Physical GPR Register Allocator, Immediate ALU/Shift/Mul, Branchless `CMOV` Lowering, 2x/4x AVX-512 Loop Unrolling, and 3-Way Parallel `crc32` + `pclmulqdq` Polynomial Folding (`H2.1 + H2.2 + H2.3` attacking the 67% scalar stack-spill & serial CRC bottlenecks)
  - layer: L5
  - depends_on: [top#M-002, X86-001, X86-002, plt#PLT-004]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-003.sh
  - oracle: verify/gates/X86-003.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3800
  - estimate_basis: measured targets/x86_backend/raisin_x86 (~1,950 LOC) + GPR linear-scan regalloc (~750) + branchless CMOV & immediate ALU (~400) + 3-way pclmulqdq CRC32C folding & 2x AVX-512 unroll (~700)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-LEARN-ELF]

- [x] [X86-004] Cycle 3 Profitability-Gated `CMOV` Cost Model, Loop-Invariant 64-Bit Constant Hoisting (`LICM`), Inverted Bottom-Tested Loop Latches, and 2x Unrolled AVX2 Emitter (`H3.2` attacking `B6` `177 us` -> `~35-45 us`, `B4` `<0.68 us` / `<1.55 us`, and `50.55` AVX2 `B2`/`B5`)
  - layer: L7
  - depends_on: [top#M-003, X86-003, plt#PLT-005]
  - owned_paths: targets/x86_backend/raisin_x86/, verify/gates/X86-004.sh
  - oracle: verify/gates/X86-004.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 4100
  - estimate_basis: measured targets/x86_backend/raisin_x86 (~3,450 LOC) + CMOV profitability cost model (~80) + 64-bit const LICM & inverted loop latch (~280) + 2x AVX2 unroll (~290)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-LEARN-ELF]

- [x] [X86-005] NGP-Boost R1–R3 Native x86-64/AVX-512/AVX2 Soundness & Pure-Leaf 11-GPR Pool (`P0-2`–`P0-5`, `F05`–`F07`): loop-carried recurrence & live-out rejection in `detect_f32_vector_loop`, backend operand/ABI/label-uniqueness/`SliceLen` validation, physical 64B arena alignment + overflow guards, 11-GPR pure-leaf register pool (`r8/r9/r11` scratch-safe separation), and unified 14-column per-column medal `render_grand_table.py --verify`
  - layer: L9
  - depends_on: [top#M-004, X86-004, plt#PLT-006]
  - owned_paths: targets/x86_backend/raisin_x86/, targets/x86_backend/bench_suite/, verify/gates/X86-005.sh
  - oracle: verify/gates/X86-005.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 1450
  - estimate_basis: incremental x86_backend hardening & 11-GPR pure-leaf pool (~1,150 LOC delta) + unified 14-column render_grand_table.py (~250 LOC) + gate script (~50 LOC)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-LEARN-ELF]
