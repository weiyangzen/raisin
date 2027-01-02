<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin — Native AArch64 (`arm64`) Backend, MikroTik 128 MB Flash & Apple Silicon Mach-O Leaf Blueprint (`arm`)

```yaml
blueprint_id: arm
role: leaf
same_name_gantt: docs/04_Leaf_Arm64_Backend_Gantt.md
stable_id_pattern: ^ARM-\d{3}$
revision: v3.5.1
budget_enforcement: empirical
```

> Leaf blueprint owning direct Ring-0 AArch64 (`ARMv8.0-A` baseline + optional NEON / ARMv8 Crypto / LSE dispatch) machine-code emission (`targets/arm64_backend/raisin_arm64/`), freestanding Linux `aarch64` static `ET_EXEC` (`<= 256 KiB`, `p_align = 64 KiB`) + `ET_REL` `.o` + `FROM scratch` MikroTik RouterOS 128 MB flash container packaging, and Apple Silicon `aarch64-apple-darwin` Mach-O `MH_OBJECT` `.o` FFI emission (honestly closing `#24` across all 3 phases). Reuses `platform/raisin_core/src/codegen_common.rs` (`PLT-027`) with **strictly ZERO Python scripts, ZERO external crates, ZERO `x86 <-> arm` sibling imports, and ZERO `ver <-> arm` sibling imports**.

## Checklist

- [x] [ARM-001] Wave-24 Phase 1 — Core AAPCS64 Codegen, Baseline ARMv8.0-A LL/SC Atomics (`0-SIGILL` on MikroTik Cortex-A53/A72), Linux `aarch64` `asm-generic` Syscalls & Freestanding Static ELF64 (`targets/arm64_backend/raisin_arm64/`): build standalone zero-crate `raisin-arm64` CLI consuming `raisin_core::codegen_common` (`PLT-027`) with: (1) direct A64 instruction encoder (`asm_arm64.rs`: ALU/shift/mul/div, `adrp`+`add`, `ldr`/`str` scaled & unscaled, `b`/`bl`/`blr`/`cbz`/`cbnz`/`b.cond`, `svc #0`, `brk #0`, FP `fadd`/`fsub`/`fmul`/`fdiv`/`fmadd`/`fcvt`); (2) AAPCS64 linear-scan regalloc (`regalloc_arm64.rs`: `x0..x7` args, `x9..x15` temps, `x19..x28` callee-saved, `x29=FP`, `x30=LR`, `sp % 16 == 0` invariant, **NEVER clobbering `x18`** for Darwin/Android safety); (3) full MIR lowering (`lower_arm64.rs`) incl. `#8` packed `[T; N]` & strided `Table<T>`, `ExtentPool`/`with_extent`, `ArenaFreeze` (using `codegen_common::compute_frozen_arena_exclusions` to forbid stack-arena promotion, aligning `SYS_mprotect` to runtime `AT_PAGESZ` in `.bss[24]`, **ZERO `SYS_mseal`**), baseline ARMv8.0-A `ldaxr`/`stlxr` + `dmb ish` atomics (zero unconditional ARMv8.1 LSE!), and 100% Linux `aarch64` `asm-generic` `svc #0` syscalls (`openat=56`, `fstat=80`, `unlinkat=35`, `linkat=37`, `mmap=222`, `munmap=215`, `mprotect=226`, `madvise=233`, `mseal=462`, `memfd_create=279`, `epoll_create1=20`, `signalfd4=74`, `rt_sigprocmask=135`, `eventfd2=19`, `timerfd_*=85/86`, `setsockopt/getsockopt=208/209`, `sendmsg/recvmsg=211/212`, `clone=220`, `futex=98`, `getrandom=278`, `exit_group=94` — zero legacy x86-only syscalls!); (4) `_start` `auxv` walker populating `.bss[16]` (`AT_HWCAP`) & `.bss[24]` (`AT_PAGESZ`) + `p_align = 64 KiB` Linux `aarch64` `ET_EXEC` & PIE `ET_REL` `.o` (`R_AARCH64_CALL26`, `R_AARCH64_ADR_PREL_PG_HI21`, `R_AARCH64_ADD_ABS_LO12_NC`) + `--emit header` + `--emit macho-obj` stub (`macho_arm64.rs`); verify decoded `llvm-objdump` / `aarch64` disassembly oracle & 100% `RefEval` parity across core + `slab_abi_v1.tsv` + `tools/raisin_pi/` via `ARM-001.sh`
  - layer: L68
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003, plt#PLT-004, plt#PLT-027]
  - owned_paths: targets/arm64_backend/raisin_arm64/Cargo.toml, targets/arm64_backend/raisin_arm64/src/asm_arm64.rs, targets/arm64_backend/raisin_arm64/src/regalloc_arm64.rs, targets/arm64_backend/raisin_arm64/src/lower_arm64.rs, targets/arm64_backend/raisin_arm64/src/elf64_arm64.rs, targets/arm64_backend/raisin_arm64/src/macho_arm64.rs, targets/arm64_backend/raisin_arm64/src/main.rs, verify/gates/ARM-001.sh
  - oracle: verify/gates/ARM-001.sh
  - tier: T3
  - budget: loc<4600
  - est_loc: 3250
  - estimate_basis: asm_arm64.rs (~780) + regalloc_arm64.rs (~420) + lower_arm64.rs (~1,280) + elf64_arm64.rs & macho_arm64.rs stub (~340) + main.rs/Cargo.toml (~210) + ARM-001.sh disasm & parity gate (~220)
  - capability: raisin_v130_arm64_mikrotik_linux_elf64
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [ARM-002] Wave-24 Phase 2 — 128-Bit NEON, ARMv8 Crypto (`AES`/`PMULL`/`SHA256`/`CRC32C`), `AT_HWCAP` `--cpu dispatch` & MikroTik ARM64 128 MB Flash Packaging (`targets/arm64_backend/raisin_arm64/`): emit 128-bit NEON SIMD (`simd<T,N>`, `cmeq`+`addv`/`pmull` `eq_mask_u8`, `rbit`+`clz` `ctz64`, `prfm pldl1keep`), ARMv8 Crypto (`aese`/`aesmc`/`aesd`/`aesimc`, `pmull`/`pmull2` GHASH, `sha256h`/`sha256h2`/`sha256su0`/`sha256su1`, `crc32cx`), and optional ARMv8.1 LSE (`ldaddal`/`casal`) strictly gated behind runtime `AT_HWCAP` bits in `.bss[16]` (`HWCAP_AES=1<<3`, `HWCAP_PMULL=1<<4`, `HWCAP_SHA2=1<<6`, `HWCAP_CRC32=1<<7`, `HWCAP_ATOMICS=1<<8`) with constant-time scalar fallback (`0-SIGILL` on every ARMv8.0-A MikroTik router: RB5009, CCR2004/2116/2216, hAP ax³!); add `mikrotik_pkg.rs` emitting a zero-libc `FROM scratch` RouterOS OCI/tar container bundle (`raisin-pi` static `aarch64` ELF64 **`<= 256 KiB`** [target `<= 192 KiB`, `>= 18×` smaller than `4.5 MB` Rust!], `raisin-pi-attach` **`<= 64 KiB`**, compact `catalog.roslab` with SPKI pins -> total flash footprint **`<= 512 KiB`**, **`< 0.4%` of 128 MB on-board flash!**); verify all 51 pure-`.rsn` stdlib modules + `tools/raisin_pi/` compile cleanly for `aarch64-linux` and pass `RefEval == ARM64` + binary-size/PSS budget gates via `ARM-002.sh`
  - layer: L69
  - depends_on: [ARM-001]
  - owned_paths: targets/arm64_backend/raisin_arm64/src/asm_arm64.rs, targets/arm64_backend/raisin_arm64/src/lower_arm64.rs, targets/arm64_backend/raisin_arm64/src/neon_crypto.rs, targets/arm64_backend/raisin_arm64/src/mikrotik_pkg.rs, verify/gates/ARM-002.sh
  - oracle: verify/gates/ARM-002.sh
  - tier: T3
  - budget: loc<2800
  - est_loc: 1580
  - estimate_basis: neon_crypto.rs NEON + AES/PMULL/SHA256/CRC32C/LSE dispatch (~740) + asm_arm64.rs & lower_arm64.rs wiring (~380) + mikrotik_pkg.rs FROM-scratch RouterOS tar & size checks (~240) + ARM-002.sh (~220)
  - capability: raisin_v130_arm64_neon_crypto_dispatch
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [ARM-003] Wave-24 Phase 3 — Native Apple Silicon `arm64` Mach-O `MH_OBJECT` `.o` FFI Emission & Live macOS Differential Execution (`targets/arm64_backend/raisin_arm64/src/macho_arm64.rs`, `tests/v130/macho/`): implement Ring-0 in-memory Mach-O 64-bit `MH_OBJECT` writer (`CPU_TYPE_ARM64=0x0100000C`, `LC_SEGMENT_64` `__TEXT,__text` + 64B `__TEXT,__const`, `LC_BUILD_VERSION` `PLATFORM_MACOS`, `LC_SYMTAB` with `_`-prefixed global C symbols, `ARM64_RELOC_BRANCH26`/`PAGE21`/`PAGEOFF12`, strictly `0` `x18` clobbers and `0` Linux `svc #0` in FFI objects); emit native Apple Silicon `raisin_slab_kernel_arm64.o` + `--emit header` `raisin_slab_kernel.h` (`<= 6` AAPCS64 GPRs/export); link with Apple `cc`/`ld` and execute natively on macOS `aarch64-apple-darwin` proving `0`-byte differential parity against `RefEval` and shared `verify/conformance/slab_abi_v1.tsv` (unlocking native macOS `--features raisin-slab` FFI in `../zenpi#ZPM-012`!) via `ARM-003.sh`
  - layer: L69
  - depends_on: [ARM-001]
  - owned_paths: targets/arm64_backend/raisin_arm64/src/macho_arm64.rs, tests/v130/macho/, verify/gates/ARM-003.sh
  - oracle: verify/gates/ARM-003.sh
  - tier: T2
  - budget: loc<1600
  - est_loc: 780
  - estimate_basis: macho_arm64.rs MH_OBJECT + relocs + LC_BUILD_VERSION (~440) + tests/v130/macho/ native Apple Silicon C/Rust FFI harness (~190) + ARM-003.sh (~150)
  - capability: raisin_v130_arm64_macos_macho_ffi
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [ARM-004] Wave-25 ARM64 Apple Silicon Mach-O `raisin_slab_kernel_arm64.o` + Linux `aarch64` `raisin_slab_kernel_linux_arm64.o` + `raisin-pi-arm64` Rebuild & Live Native macOS FFI Parity (`verify/artifacts/`, `tests/v140/macho/`): rebuild Apple Silicon Mach-O `MH_OBJECT` (`0 svc #0`, `0 x18`), Linux `aarch64` `ET_REL`, C99 header `raisin_slab_kernel_arm64.h`, and freestanding `raisin-pi-arm64` (`<= 256 KiB`) + `raisin-pi-mikrotik-arm64.tar` (`<= 512 KiB`); link & execute native Apple Silicon C FFI harness `tests/v140/macho/test_usage_ffi_arm64.c` proving `0`-byte parity on `verify/conformance/usage_ledger_pi_v3.tsv` + encode/scan round-trip + 10,000-line throughput via `verify/gates/ARM-004.sh`
  - layer: L72
  - depends_on: [plt#PLT-028]
  - owned_paths: verify/artifacts/raisin_slab_kernel_arm64.o, verify/artifacts/raisin_slab_kernel_linux_arm64.o, verify/artifacts/raisin_slab_kernel_arm64.h, verify/artifacts/raisin-pi-arm64, verify/artifacts/raisin-pi-mikrotik-arm64.tar, tests/v140/macho/, verify/gates/ARM-004.sh
  - oracle: verify/gates/ARM-004.sh
  - tier: T2
  - budget: loc<700
  - est_loc: 280
  - estimate_basis: tests/v140/macho/test_usage_ffi_arm64.c (~160) + verify/gates/ARM-004.sh (~120)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [ARM-005] Wave-26 `v1.5-occam` ARM64 `d8..d15` Scalar FP RA + `neon_crypto.rs` `v8..v10->v16,17,19` Fix + Value-`inout` Disjoint Slot Fix + 16B Chunk-Looped NEON `4s`/`2d` + 16B Loop Align + Intra-Block `ZBF` + `check_alloc`/`verify_emitted` + Native `raisin-arm64 test --diff` (macOS Mach-O & Linux `aarch64`): fix `emit_helper_sha256` clobbering callee-saved `v8..v10` (`neon_crypto.rs:331-351`) -> `v16,17,19`; exclude value-`inout` call args from `vreg_reg`/`fp_reg` (eliminating `[x29+16]` saved-`x19` collision), fix `visit_inst_vregs` exhaustiveness, and allocate top 8 scalar `F32`/`F64` VRegs into AAPCS64 callee-saved `d8..d15` (`stp d8, d9` 16B-aligned frame, `q0..q3` strictly for 128-bit NEON) in `regalloc_arm64.rs` + `lower_arm64.rs`; emit 16B chunk-looped NEON `4s`/`2d` `SimdBin`/`SimdFma` (`c->q0`)/bitmask `Cmp`/`fcmgt+bsl` `FastMin`/`FastMax`, 16B inner loop align, and intra-block allocated-GPR `ZBF`; wire `codegen_common::check_alloc`, `verify_emitted_elf64`, and `verify_emitted_macho_arm64`; implement native `raisin-arm64 test --diff` (lowering macOS `ArenaInit(>4096B)`/`ArenaDestroy`/`ArenaFreeze` to 25-line `__raisin_macos_mmap`/`munmap`/`mprotect` `MAP_PRIVATE|MAP_ANON=0x1002` C shim with per-test cone pruning, zero `x86 <-> arm` imports); re-verify ARM64 Wave-25 artifacts (`<= 256 KiB`, `0 svc #0`, `0 x18`) via `tests/v150/arm64_occam/` & `verify/gates/ARM-005.sh`
  - layer: L76
  - depends_on: [ARM-004, plt#PLT-030]
  - owned_paths: targets/arm64_backend/raisin_arm64/src/, verify/artifacts/raisin_slab_kernel_arm64.o, verify/artifacts/raisin_slab_kernel_linux_arm64.o, verify/artifacts/raisin_slab_kernel_arm64.h, verify/artifacts/raisin-pi-arm64, verify/artifacts/raisin-pi-mikrotik-arm64.tar, tests/v150/arm64_occam/, verify/gates/ARM-005.sh
  - oracle: verify/gates/ARM-005.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 1080
  - estimate_basis: neon_crypto.rs v8..v10->v16,17,19 fix (~20) + regalloc_arm64.rs d8..d15 scalar FP RA + value-inout call-arg slot exclusion + exhaustive vreg visitor + check_alloc contract (~280) + lower_arm64.rs d8..d15 direct fadd/fmadd/fcmp + 16B chunk-looped NEON 4s/2d SimdBin/SimdFma/FastMin/Cmp + 16B loop align + intra-block ZBF + macOS TargetArch __raisin_macos_mmap/munmap/mprotect lowering (~360) + elf64_arm64.rs & macho_arm64.rs verify_emitted (~40) + main.rs raisin-arm64 test --diff (per-test cone prune + 25-line Darwin MAP_ANON=0x1002 C shim + Linux ELF64 runner) (~240) + tests/v150/arm64_occam/ & ARM-005.sh (~140)
  - capability: [raisin_v150_occam_codegen_verify_rule_of_two, raisin_v150_occam_arm64_fp_neon_diff]
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]
