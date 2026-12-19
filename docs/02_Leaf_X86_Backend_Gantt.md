# 02_Leaf_X86_Backend — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/02_Leaf_X86_Backend_Blueprint.md` (`blueprint_id: x86`, `sha256: 281c66ad7e1fa1fb`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **4** | Accepted `[x]`: **4** | Submitted `[_]`: **0** | Open `[ ]`: **0** | Total Est LOC: **14,500**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L3` | `[x]` | `X86-001` | Direct Ring-0 Native x86-64 + AVX2/AVX-512 EVEX Assembler, Linear-Scan Register Allocator (`GPR + XMM/YMM/ZMM + k1..k7`, Internal Fast ABI + SysV C-ABI Thunks), MIR-to-x86-64 Lowering (`vmovups` default / proven-64B `vmovaps`, AVX-512 `{k1}` tail vs AVX2 scalar tail), Freestanding Linux ELF64 Writer, and `raisin` CLI (`check`, `prove`, `build`, `run`, `xray`) | `3,500 / loc<4800` | `[plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/X86-001.sh` |
| `L3` | `[x]` | `X86-002` | Real Systems & Proof-Speed Benchmark Suite (`B1` Compile Speed, `B2` Auto-SoA Physics, `B3` Checksum/Byte-Scanner, `B4` LZ-Class Codec, `B5` Ray-Tracer, `B6` ExprC/Pipeline, `B7` RaisinTT vs Lean 4.29 Proof Speed), ABBA/BAAB Interleaved Harness, Roofline GB/s + `perf stat` X-Ray Collector, and Verified Single-Table Medal Generator (`render_grand_table.py --verify`) | `3,100 / loc<4800` | `[X86-001, plt#PLT-001, plt#PLT-002, plt#PLT-003]` | `verify/gates/X86-002.sh` |
| `L5` | `[x]` | `X86-003` | Cycle 2 Physical GPR Register Allocator, Immediate ALU/Shift/Mul, Branchless `CMOV` Lowering, 2x/4x AVX-512 Loop Unrolling, and 3-Way Parallel `crc32` + `pclmulqdq` Polynomial Folding (`H2.1 + H2.2 + H2.3` attacking the 67% scalar stack-spill & serial CRC bottlenecks) | `3,800 / loc<4800` | `[top#M-002, X86-001, X86-002, plt#PLT-004]` | `verify/gates/X86-003.sh` |
| `L7` | `[x]` | `X86-004` | Cycle 3 Profitability-Gated `CMOV` Cost Model, Loop-Invariant 64-Bit Constant Hoisting (`LICM`), Inverted Bottom-Tested Loop Latches, and 2x Unrolled AVX2 Emitter (`H3.2` attacking `B6` `177 us` -> `~35-45 us`, `B4` `<0.68 us` / `<1.55 us`, and `50.55` AVX2 `B2`/`B5`) | `4,100 / loc<4800` | `[top#M-003, X86-003, plt#PLT-005]` | `verify/gates/X86-004.sh` |

```mermaid
flowchart LR
    X86_001["X86-001 [x]"]
    X86_002["X86-002 [x]"]
    X86_003["X86-003 [x]"]
    X86_004["X86-004 [x]"]
    X86_001 --> X86_002
    X86_001 --> X86_003
    X86_002 --> X86_003
    X86_003 --> X86_004
```
