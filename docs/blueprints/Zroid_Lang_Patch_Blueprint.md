# Raisin Language — Zroid Co-Evolution Patch Blueprint (`raisin_zroid_patch`, Branch `zroid`)

> **TEMPLATE (Drop into `~/Github/raisin/docs/blueprints/Zroid_Lang_Patch_Blueprint.md` immediately upon opening branch `zroid` from `main@b62b68fbaa80e2961b1d26260d96a2b09e7075d0`)**
> Governed by Zroid Law Z8 (`docs/lang_patches/LANGUAGE_COEVOLUTION_PROTOCOL.md`). Every newly discovered Raisin incompleteness during Zroid Waves 1–4 MUST append a new `RSN-Z-NNN` item here, pass both existing Raisin tests AND its extracted minimal Zroid reproducer gate, mark `[x]`, and pin the resulting commit SHA back into Zroid's `docs/lang_patches/upstream_lang_lock.json` and `lang_patch_ledger.tsv`.

```yaml
blueprint_id: raisin_zroid_patch
role: master
same_name_gantt: docs/blueprints/Zroid_Lang_Patch_Gantt.md
stable_id_pattern: ^RSN-Z-\d{3}$
revision: v3.3-zroid-patch
budget_enforcement: empirical
```

## Mandatory Patch Item Contract

1. **Zero Regression**: Every `verify/gates/RSN-Z-NNN.sh` MUST run both the minimal Zroid reproducer AND Raisin's full upstream regression suite (`cargo test` / self-host check).
2. **Zero External Crates in Ring-0 Compiler/Runtime**: Preserve Raisin's zero-external-crate / zero-LLVM invariant.
3. **Sync Gantt & Pin SHA**: After updating this file on branch `zroid`, run `b3ehive gantt` in `~/Github/raisin`, commit on branch `zroid`, and pin the 40-hex commit SHA into Zroid's `docs/lang_patches/upstream_lang_lock.json` + `lang_patch_ledger.tsv`.

## Initial Seeded Blockers (`RSN-Z-001..RSN-Z-010`, Mirroring Zroid `R1..R10`)

- [x] [RSN-Z-001] Backend-Neutral `MachineIR` & Direct Native AArch64 (`EM_AARCH64=183`) Encoder/Lowering (Closes Zroid Blocker `R1`, triggered by `plt#PLT-002`)
  - layer: L1
  - depends_on: []
  - owned_paths: targets/aarch64_backend/raisin_aarch64/, verify/gates/RSN-Z-001.sh
  - oracle: verify/gates/RSN-Z-001.sh
  - tier: T3
  - budget: loc<4950
  - est_loc: 3800
  - estimate_basis: anchored to targets/x86_backend/raisin_x86/src/{asm_x86.rs,regalloc.rs,lower_x86.rs} for AArch64 ARMv8.5-A NEON + PAC/BTI + RefEval differential oracle

- [x] [RSN-Z-002] Complete Systems Scalar & Pointer Type System (`i8/i16/u16/u128`, Raw/Volatile `MmioPtr<T>`, Tagged Unions) (Closes Zroid Blocker `R2`, triggered by `plt#PLT-004`)
  - layer: L1
  - depends_on: []
  - owned_paths: platform/raisin_core/src/types_sys/, verify/gates/RSN-Z-002.sh
  - oracle: verify/gates/RSN-Z-002.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 2400
  - estimate_basis: MIR scalar/pointer extensions anchored to platform/raisin_core/src/mir.rs:35 + RaisinTT soundness checks + kernel-UAPI reproducer gate

- [x] [RSN-Z-003] `@repr(C)` / `@repr(packed)` / `[T; N]` Exact Kernel-UAPI Struct Layout & `sizeof`/`offsetof` Tactics (Closes Zroid Blocker `R3`, triggered by `plt#PLT-004`)
  - layer: L2
  - depends_on: [RSN-Z-002]
  - owned_paths: platform/raisin_core/src/abi_layout/, verify/gates/RSN-Z-003.sh
  - oracle: verify/gates/RSN-Z-003.sh
  - tier: T3
  - budget: loc<3000
  - est_loc: 2200
  - estimate_basis: replaces uniform 8B struct slot lowering in targets/x86_backend/raisin_x86/src/lower_x86.rs:55-82 across x86-64/AArch64/RV64 Linux ioctl UAPIs

- [x] [RSN-Z-004] 3-ISA Hardware Atomics (`SeqCst`/`AcqRel` + Futex) & `@realtime` Static Zero-Alloc Prover (Closes Zroid Blocker `R4`, triggered by `plt#PLT-005`)
  - layer: L2
  - depends_on: [RSN-Z-001, RSN-Z-002]
  - owned_paths: platform/raisin_core/src/atomics_rt/, verify/gates/RSN-Z-004.sh
  - oracle: verify/gates/RSN-Z-004.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 2400
  - estimate_basis: x86 LOCK / AArch64 LSE / RV64 A-ext atomics + static @realtime callgraph zero-alloc prover

- [x] [RSN-Z-005] Lexical `ArenaScope` Deterministic `SYS_munmap` Epilogue Lowering (Closes Zroid Blocker `R5`, triggered by `plt#PLT-004`)
  - layer: L2
  - depends_on: [RSN-Z-002]
  - owned_paths: platform/raisin_core/src/arena_drop/, verify/gates/RSN-Z-005.sh
  - oracle: verify/gates/RSN-Z-005.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1500
  - estimate_basis: closes targets/x86_backend/raisin_x86/src/lower_x86.rs:2471 missing SYS_munmap VMA leak + 100K-iteration VMA conservation soak oracle

- [x] [RSN-Z-006] 16 KiB-Aligned `ET_DYN` PIE, Shared `.so` (`DT_RELR`, `PT_GNU_RELRO`, `.data`/`.bss`), TLS & DWARF5 Line Tables (Closes Zroid Blocker `R6`, triggered by `plt#PLT-002`)
  - layer: L2
  - depends_on: [RSN-Z-001]
  - owned_paths: platform/raisin_elf64/, verify/gates/RSN-Z-006.sh
  - oracle: verify/gates/RSN-Z-006.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 2300
  - estimate_basis: removes fixed 4KiB .bss cap in targets/x86_backend/raisin_x86/src/elf64.rs:109 and adds 16KiB PIE/ET_DYN/DWARF5 emission

- [x] [RSN-Z-007] Symbol-Mangled Hierarchical Module System, Separate Parallel `.rmeta`/`.o` Compilation & `mmap` `RSNCV34` Cache (Closes Zroid Blocker `R7`, triggered by `plt#PLT-006`)
  - layer: L2
  - depends_on: [RSN-Z-003, RSN-Z-006]
  - owned_paths: platform/raisin_mod_cache/, verify/gates/RSN-Z-007.sh
  - oracle: verify/gates/RSN-Z-007.sh
  - tier: T3
  - budget: loc<4400
  - est_loc: 3500
  - estimate_basis: eliminates flat module symbol collisions in platform/raisin_core/src/module_loader.rs and scales clean builds to 823K-LOC Zroid workspaces

- [x] [RSN-Z-008] Eliminate `regalloc.rs:255` Spill Bailout + Portable 128-Bit NEON/SVE2/AVX2 SIMD Intrinsics (Closes Zroid Blocker `R8`, triggered by `plt#PLT-005`)
  - layer: L2
  - depends_on: [RSN-Z-001, RSN-Z-004]
  - owned_paths: platform/raisin_regalloc_simd/, verify/gates/RSN-Z-008.sh
  - oracle: verify/gates/RSN-Z-008.sh
  - tier: T3
  - budget: loc<3500
  - est_loc: 2700
  - estimate_basis: full stack-slot live-range splitting fixing targets/x86_backend/raisin_x86/src/regalloc.rs:255 + portable 128b SIMD lowering across 3 ISAs

- [x] [RSN-Z-009] Direct Native RISC-V 64 (`RV64GC` + `RVV 1.0`, `EM_RISCV=243`) Backend & Relocation Emitter (Closes Zroid Blocker `R9`, triggered by `plt#PLT-003`)
  - layer: L2
  - depends_on: [RSN-Z-001, RSN-Z-006]
  - owned_paths: targets/rv64_backend/raisin_rv64/, verify/gates/RSN-Z-009.sh
  - oracle: verify/gates/RSN-Z-009.sh
  - tier: T3
  - budget: loc<4700
  - est_loc: 3900
  - estimate_basis: RV64GC + RVV 1.0 encoder, psABI regalloc, R_RISCV_* relocations & RefEval parity oracle

- [x] [RSN-Z-010] Multi-Arch 3-Stage Bit-Exact Self-Hosting Bootstrap (`sha256(stage2) == sha256(stage3)`) (Closes Zroid Blocker `R10`, triggered by `plt#PLT-007`)
  - layer: L3
  - depends_on: [RSN-Z-007, RSN-Z-008, RSN-Z-009]
  - owned_paths: bootstrap/raisin_self_zroid/, verify/gates/RSN-Z-010.sh
  - oracle: verify/gates/RSN-Z-010.sh
  - tier: T3
  - budget: loc<4500
  - est_loc: 3600
  - estimate_basis: extends bootstrap/raisin_self/*.rsn to emit AArch64/x86-64/RV64 deterministic stage2==stage3 fixed point

## Dynamic Escalation Section (`RSN-Z-011+`)

<!-- Append newly discovered Wave 1-4 Raisin language/compiler/stdlib/harvest patches here before writing fix code. -->

- [x] [RSN-Z-011] Wave-2 NGP-Boost Compiler Optimization Passes: Live-Range Split Cost Tuner, ARM64 `LDP`/`STP` Pair Coalescer, NEON/AVX2 Auto-Vectorization Unroll Heuristic & Critical-Path `.rmeta` Work-Stealing Shard Scheduler (Triggered by `plt#PLT-023`)
  - layer: L4
  - depends_on: [RSN-Z-001, RSN-Z-007, RSN-Z-008, RSN-Z-010]
  - owned_paths: platform/raisin_regalloc_simd/src/ngp_tuner.rs, targets/aarch64_backend/raisin_aarch64/src/pair_coalesce.rs, platform/raisin_mod_cache/src/shard_sched.rs, verify/gates/RSN-Z-011.sh
  - oracle: verify/gates/RSN-Z-011.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 2100
  - estimate_basis: NGP-Boost live-range split cost tuner + remat/pair-pack + NEON/AVX2 unroll planner (~600 LOC) + ARM64 LDP/STP pair peephole coalescer with branch repatching (~600 LOC) + LPT critical-path work-stealing .rmeta shard scheduler (~500 LOC) + multi-arch objdump & regression gate (~400 LOC)

- [ ] [RSN-Z-012] Linux Ring-0 Generic Syscall & Raw-Memory Intrinsics (`os::syscall0..6`, Polymorphic `os::slice_ptr<T>` / `os::mut_slice_ptr<T>`, `os::mmap_fd`, `os::munmap_slice`, `os::mem_load/store_{u8,u16,u32,u64}` Across x86-64/AArch64/RV64) (Triggered by `plt#PLT-027`)
  - layer: L4
  - depends_on: [RSN-Z-002, RSN-Z-005, RSN-Z-011]
  - owned_paths: platform/raisin_core/src/os_sys/, targets/x86_backend/raisin_x86/src/sys_lower.rs, targets/aarch64_backend/raisin_aarch64/src/sys_lower.rs, targets/rv64_backend/raisin_rv64/src/sys_lower.rs, verify/gates/RSN-Z-012.sh
  - oracle: verify/gates/RSN-Z-012.sh
  - tier: T3
  - budget: loc<3600
  - est_loc: 2500
  - estimate_basis: closes Zroid Rev3.3 grill smoking gun #1: generic Linux syscall0..6 ABI lowering (x86-64 rax/rdi/rsi/rdx/r10/r8/r9, AArch64 x8/x0..x5, RV64 a7/a0..a5), slice/mut_slice pointer extraction, mmap_fd/munmap_slice, and typed volatile/raw 1/2/4/8-byte loads/stores + live Linux ELF syscall reproducer gate

- [ ] [RSN-Z-013] End-to-End Frontend-to-Codegen Wiring of `types_sys` (`i8/i16/u16`, `MmioPtr<T>`, `[T; N]`), `abi_layout` (`@repr(C)`/`@repr(packed)`), and `arena_drop` Deterministic `SYS_munmap` Epilogue Into `parser -> mir -> lower_x86/aarch64/rv64` (Zero Unwired Orphan Modules) (Triggered by `plt#PLT-004`)
  - layer: L5
  - depends_on: [RSN-Z-002, RSN-Z-003, RSN-Z-005, RSN-Z-012]
  - owned_paths: platform/raisin_core/src/mir.rs, platform/raisin_core/src/parser.rs, targets/x86_backend/raisin_x86/src/lower_x86.rs, verify/gates/RSN-Z-013.sh
  - oracle: verify/gates/RSN-Z-013.sh
  - tier: T3
  - budget: loc<3800
  - est_loc: 2650
  - estimate_basis: wires previously orphaned RSN-Z-002/003/005 modules into live MIR PrimType/StructLayout and x86-64/AArch64/RV64 lowering so @repr(C) ioctl structs pack to exact byte offsets and lexical ArenaScope emits real SYS_munmap without VMA leaks over 100K daemon loop iterations

- [ ] [RSN-Z-014] Wire `raisin_elf64` (`.note.zroid.lang` `PT_NOTE` Provenance via `--lang-note <TAG>`, 16 KiB PIE/Dynamic `.bss`), `atomics_rt` (`LOCK XADD`/`CMPXCHG`/`MFENCE` + LSE/RV64-A), and `raisin_regalloc_simd` (Eliminating `regalloc.rs:255` Bailout) Into Live `raisin` CLI & Backends (Triggered by `plt#PLT-002`)
  - layer: L5
  - depends_on: [RSN-Z-004, RSN-Z-006, RSN-Z-008, RSN-Z-011]
  - owned_paths: targets/x86_backend/raisin_x86/src/elf64.rs, targets/x86_backend/raisin_x86/src/regalloc.rs, targets/x86_backend/raisin_x86/src/atomics_lower.rs, targets/x86_backend/raisin_x86/src/main.rs, verify/gates/RSN-Z-014.sh
  - oracle: verify/gates/RSN-Z-014.sh
  - tier: T3
  - budget: loc<3800
  - est_loc: 2700
  - estimate_basis: wires RSN-Z-004/006/008 into live raisin x86-64 CLI so every compiled ELF emits verifiable .note.zroid.lang PT_NOTE provenance (RAISIN_V04/VURO_V16_BRIDGE), supports >4KiB .bss/PIE, lowers hardware SeqCst/AcqRel atomics, and allocates >32 live values without regalloc bailout

- [ ] [RSN-Z-015] Wire `raisin_mod_cache` Multi-Root `-I <dir>` Module Loader & Module-Qualified Symbol Mangling Into Live `raisin` Compiler Pipeline + Zero-Orphan Compiler Audit Gate (Triggered by `plt#PLT-006`)
  - layer: L5
  - depends_on: [RSN-Z-007, RSN-Z-011, RSN-Z-013, RSN-Z-014]
  - owned_paths: platform/raisin_core/src/module_loader.rs, platform/raisin_mod_cache/src/driver_wire.rs, verify/gates/RSN-Z-015.sh
  - oracle: verify/gates/RSN-Z-015.sh
  - tier: T3
  - budget: loc<3400
  - est_loc: 2300
  - estimate_basis: wires RSN-Z-007 module cache + multi-root -I <dir> resolution and module-qualified mangling into raisin build so multi-file Zroid Ring-0 daemons import platform/zroid_rsn_std/*.rsn cleanly with 0 orphaned RSN-Z-* modules
