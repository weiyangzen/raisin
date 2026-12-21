# Zroid_Lang_Patch — Read-Only Gantt Projection

> **READ-ONLY PROJECTION** generated from `docs/blueprints/Zroid_Lang_Patch_Blueprint.md` (`blueprint_id: raisin_zroid_patch`, `sha256: 0ab4b08545855731`).
> Do not edit manually or parse back as authority (b3ehive Law 1).

- Items: **15** | Accepted `[x]`: **11** | Submitted `[_]`: **0** | Open `[ ]`: **4** | Total Est LOC: **40,550**

| Layer | Mark | ID | Title | Est / Budget | Depends On | Oracle |
|:---:|:---:|:---:|---|:---:|---|---|
| `L1` | `[x]` | `RSN-Z-001` | Backend-Neutral `MachineIR` & Direct Native AArch64 (`EM_AARCH64=183`) Encoder/Lowering (Closes Zroid Blocker `R1`, triggered by `plt#PLT-002`) | `3,800 / loc<4950` | `[]` | `verify/gates/RSN-Z-001.sh` |
| `L1` | `[x]` | `RSN-Z-002` | Complete Systems Scalar & Pointer Type System (`i8/i16/u16/u128`, Raw/Volatile `MmioPtr<T>`, Tagged Unions) (Closes Zroid Blocker `R2`, triggered by `plt#PLT-004`) | `2,400 / loc<3200` | `[]` | `verify/gates/RSN-Z-002.sh` |
| `L2` | `[x]` | `RSN-Z-003` | `@repr(C)` / `@repr(packed)` / `[T; N]` Exact Kernel-UAPI Struct Layout & `sizeof`/`offsetof` Tactics (Closes Zroid Blocker `R3`, triggered by `plt#PLT-004`) | `2,200 / loc<3000` | `[RSN-Z-002]` | `verify/gates/RSN-Z-003.sh` |
| `L2` | `[x]` | `RSN-Z-004` | 3-ISA Hardware Atomics (`SeqCst`/`AcqRel` + Futex) & `@realtime` Static Zero-Alloc Prover (Closes Zroid Blocker `R4`, triggered by `plt#PLT-005`) | `2,400 / loc<3200` | `[RSN-Z-001, RSN-Z-002]` | `verify/gates/RSN-Z-004.sh` |
| `L2` | `[x]` | `RSN-Z-005` | Lexical `ArenaScope` Deterministic `SYS_munmap` Epilogue Lowering (Closes Zroid Blocker `R5`, triggered by `plt#PLT-004`) | `1,500 / loc<2200` | `[RSN-Z-002]` | `verify/gates/RSN-Z-005.sh` |
| `L2` | `[x]` | `RSN-Z-006` | 16 KiB-Aligned `ET_DYN` PIE, Shared `.so` (`DT_RELR`, `PT_GNU_RELRO`, `.data`/`.bss`), TLS & DWARF5 Line Tables (Closes Zroid Blocker `R6`, triggered by `plt#PLT-002`) | `2,300 / loc<3200` | `[RSN-Z-001]` | `verify/gates/RSN-Z-006.sh` |
| `L2` | `[x]` | `RSN-Z-007` | Symbol-Mangled Hierarchical Module System, Separate Parallel `.rmeta`/`.o` Compilation & `mmap` `RSNCV34` Cache (Closes Zroid Blocker `R7`, triggered by `plt#PLT-006`) | `3,500 / loc<4400` | `[RSN-Z-003, RSN-Z-006]` | `verify/gates/RSN-Z-007.sh` |
| `L2` | `[x]` | `RSN-Z-008` | Eliminate `regalloc.rs:255` Spill Bailout + Portable 128-Bit NEON/SVE2/AVX2 SIMD Intrinsics (Closes Zroid Blocker `R8`, triggered by `plt#PLT-005`) | `2,700 / loc<3500` | `[RSN-Z-001, RSN-Z-004]` | `verify/gates/RSN-Z-008.sh` |
| `L2` | `[x]` | `RSN-Z-009` | Direct Native RISC-V 64 (`RV64GC` + `RVV 1.0`, `EM_RISCV=243`) Backend & Relocation Emitter (Closes Zroid Blocker `R9`, triggered by `plt#PLT-003`) | `3,900 / loc<4700` | `[RSN-Z-001, RSN-Z-006]` | `verify/gates/RSN-Z-009.sh` |
| `L3` | `[x]` | `RSN-Z-010` | Multi-Arch 3-Stage Bit-Exact Self-Hosting Bootstrap (`sha256(stage2) == sha256(stage3)`) (Closes Zroid Blocker `R10`, triggered by `plt#PLT-007`) | `3,600 / loc<4500` | `[RSN-Z-007, RSN-Z-008, RSN-Z-009]` | `verify/gates/RSN-Z-010.sh` |
| `L4` | `[x]` | `RSN-Z-011` | Wave-2 NGP-Boost Compiler Optimization Passes: Live-Range Split Cost Tuner, ARM64 `LDP`/`STP` Pair Coalescer, NEON/AVX2 Auto-Vectorization Unroll Heuristic & Critical-Path `.rmeta` Work-Stealing Shard Scheduler (Triggered by `plt#PLT-023`) | `2,100 / loc<3200` | `[RSN-Z-001, RSN-Z-007, RSN-Z-008, RSN-Z-010]` | `verify/gates/RSN-Z-011.sh` |
| `L4` | `[ ]` | `RSN-Z-012` | Linux Ring-0 Generic Syscall & Raw-Memory Intrinsics (`os::syscall0..6`, Polymorphic `os::slice_ptr<T>` / `os::mut_slice_ptr<T>`, `os::mmap_fd`, `os::munmap_slice`, `os::mem_load/store_{u8,u16,u32,u64}` Across x86-64/AArch64/RV64) (Triggered by `plt#PLT-027`) | `2,500 / loc<3600` | `[RSN-Z-002, RSN-Z-005, RSN-Z-011]` | `verify/gates/RSN-Z-012.sh` |
| `L5` | `[ ]` | `RSN-Z-013` | End-to-End Frontend-to-Codegen Wiring of `types_sys` (`i8/i16/u16`, `MmioPtr<T>`, `[T; N]`), `abi_layout` (`@repr(C)`/`@repr(packed)`), and `arena_drop` Deterministic `SYS_munmap` Epilogue Into `parser -> mir -> lower_x86/aarch64/rv64` (Zero Unwired Orphan Modules) (Triggered by `plt#PLT-004`) | `2,650 / loc<3800` | `[RSN-Z-002, RSN-Z-003, RSN-Z-005, RSN-Z-012]` | `verify/gates/RSN-Z-013.sh` |
| `L5` | `[ ]` | `RSN-Z-014` | Wire `raisin_elf64` (`.note.zroid.lang` `PT_NOTE` Provenance via `--lang-note <TAG>`, 16 KiB PIE/Dynamic `.bss`), `atomics_rt` (`LOCK XADD`/`CMPXCHG`/`MFENCE` + LSE/RV64-A), and `raisin_regalloc_simd` (Eliminating `regalloc.rs:255` Bailout) Into Live `raisin` CLI & Backends (Triggered by `plt#PLT-002`) | `2,700 / loc<3800` | `[RSN-Z-004, RSN-Z-006, RSN-Z-008, RSN-Z-011]` | `verify/gates/RSN-Z-014.sh` |
| `L5` | `[ ]` | `RSN-Z-015` | Wire `raisin_mod_cache` Multi-Root `-I <dir>` Module Loader & Module-Qualified Symbol Mangling Into Live `raisin` Compiler Pipeline + Zero-Orphan Compiler Audit Gate (Triggered by `plt#PLT-006`) | `2,300 / loc<3400` | `[RSN-Z-007, RSN-Z-011, RSN-Z-013, RSN-Z-014]` | `verify/gates/RSN-Z-015.sh` |

```mermaid
flowchart LR
    RSN_Z_001["RSN-Z-001 [x]"]
    RSN_Z_002["RSN-Z-002 [x]"]
    RSN_Z_003["RSN-Z-003 [x]"]
    RSN_Z_004["RSN-Z-004 [x]"]
    RSN_Z_005["RSN-Z-005 [x]"]
    RSN_Z_006["RSN-Z-006 [x]"]
    RSN_Z_007["RSN-Z-007 [x]"]
    RSN_Z_008["RSN-Z-008 [x]"]
    RSN_Z_009["RSN-Z-009 [x]"]
    RSN_Z_010["RSN-Z-010 [x]"]
    RSN_Z_011["RSN-Z-011 [x]"]
    RSN_Z_012["RSN-Z-012 [ ]"]
    RSN_Z_013["RSN-Z-013 [ ]"]
    RSN_Z_014["RSN-Z-014 [ ]"]
    RSN_Z_015["RSN-Z-015 [ ]"]
    RSN_Z_002 --> RSN_Z_003
    RSN_Z_001 --> RSN_Z_004
    RSN_Z_002 --> RSN_Z_004
    RSN_Z_002 --> RSN_Z_005
    RSN_Z_001 --> RSN_Z_006
    RSN_Z_003 --> RSN_Z_007
    RSN_Z_006 --> RSN_Z_007
    RSN_Z_001 --> RSN_Z_008
    RSN_Z_004 --> RSN_Z_008
    RSN_Z_001 --> RSN_Z_009
    RSN_Z_006 --> RSN_Z_009
    RSN_Z_007 --> RSN_Z_010
    RSN_Z_008 --> RSN_Z_010
    RSN_Z_009 --> RSN_Z_010
    RSN_Z_001 --> RSN_Z_011
    RSN_Z_007 --> RSN_Z_011
    RSN_Z_008 --> RSN_Z_011
    RSN_Z_010 --> RSN_Z_011
    RSN_Z_002 --> RSN_Z_012
    RSN_Z_005 --> RSN_Z_012
    RSN_Z_011 --> RSN_Z_012
    RSN_Z_002 --> RSN_Z_013
    RSN_Z_003 --> RSN_Z_013
    RSN_Z_005 --> RSN_Z_013
    RSN_Z_012 --> RSN_Z_013
    RSN_Z_004 --> RSN_Z_014
    RSN_Z_006 --> RSN_Z_014
    RSN_Z_008 --> RSN_Z_014
    RSN_Z_011 --> RSN_Z_014
    RSN_Z_007 --> RSN_Z_015
    RSN_Z_011 --> RSN_Z_015
    RSN_Z_013 --> RSN_Z_015
    RSN_Z_014 --> RSN_Z_015
```
