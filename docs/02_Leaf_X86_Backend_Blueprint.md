# Raisin — Native x86-64 Backend, Differential Runner & Silicon Benchmark Leaf Blueprint (`x86`)

```yaml
blueprint_id: x86
role: leaf
same_name_gantt: docs/02_Leaf_X86_Backend_Gantt.md
stable_id_pattern: ^X86-\d{3}$
revision: v3.5.1
budget_enforcement: empirical
```

> Leaf blueprint owning direct Ring-0 x86-64 / VEX AVX2 / EVEX AVX-512 machine-code emission, freestanding `ET_EXEC` & relocatable `ET_REL` ELF64 generation, the **Zero-Python `raisin` Native CLI** (`check`, `prove`, `build`, `run`, `test`, `bench`, `table`, `xray`), the 5-way `RefEval` ↔ Native differential execution engine, and the `B1`–`B7` silicon benchmark suite. Strictly zero Python scripts and zero sibling imports from `ver`.

## Checklist

- [x] [X86-001] Direct Ring-0 x86-64 / VEX AVX2 / EVEX AVX-512 Encoder with Decoded Disassembly Oracle, Freestanding `ET_EXEC` + Relocatable `ET_REL` (`SHN_UNDEF`, `R_X86_64_PLT32` Addend `-4`) ELF64 Writer, and Fail-Closed `raisin` CLI (`targets/x86_backend/raisin_x86/`): Close `P1-01` & `P1-04` by Hard-Rejecting Unknown/Malformed CLI Flags (Supporting `--cpu`/`--cpu=`, `--opt`/`--opt=`, `--emit`/`--emit=`), Verifying Emitted ELF Types & Relocations Against C-Linked Executables, and Decoding Every Emitted Instruction Form (`rax..r15`, `xmm0..zmm31`, `k1..k7`, `rbp`/`r13` disp0, `rsp`/`r12` SIB, `disp8`/`disp32`) Against System Disassembler Output
  - layer: L3
  - depends_on: [plt#PLT-001, plt#PLT-002, plt#PLT-003]
  - owned_paths: targets/x86_backend/raisin_x86/src/asm_x86.rs, targets/x86_backend/raisin_x86/src/elf64.rs, targets/x86_backend/raisin_x86/src/disasm_oracle.rs, targets/x86_backend/raisin_x86/src/main.rs, verify/gates/X86-001.sh
  - oracle: verify/gates/X86-001.sh
  - tier: T2
  - budget: loc<4200
  - est_loc: 2350
  - estimate_basis: measured asm_x86.rs (958 LOC) + elf64.rs (232 LOC) + strict CLI parser & cache envelope verifier (~420 LOC) + exhaustive objdump/llvm-mc decoded operand & C-relocation unit suite (~740 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-RATTLE-GAP]

- [x] [X86-002] Sound MIR-to-x86-64 / AVX2 / AVX-512 Lowering, 5/8/11-Pool GPR & Vector Register Allocator, and Hardware `crc32c` + `pclmulqdq` Emitter (`targets/x86_backend/raisin_x86/`): Close `P0-01` (Consume Prover Alias Tags; Emit Runtime Non-Overlap Guard on `ExternMayAlias` Slice Pairs & Fix EVEX `{k1}` Masked Tail for Arbitrary Remainder Lengths `1..VL-1`), `P1-03` & `P1-04` (5/8/11-GPR Pool Spill-Pressure Matrix Preserving `rbx, rbp, r12..r15, rsp` Across Nested Calls, Guard-Page Inactive-Lane Masked Load/Store Safety, Trap-Safe `CMOV` Cost Model, 64-Bit Const `LICM` + Inverted Loop Latches, `crc_fold.rs` `tail_4x`/`tail_1x`, and `ud2` Safety Traps)
  - layer: L4
  - depends_on: [X86-001]
  - owned_paths: targets/x86_backend/raisin_x86/src/lower_x86.rs, targets/x86_backend/raisin_x86/src/crc_fold.rs, verify/gates/X86-002.sh
  - oracle: verify/gates/X86-002.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3450
  - estimate_basis: measured lower_x86.rs (2,992 LOC) + crc_fold.rs (214 LOC) refactored with overlap-guarded vectorization, exact EVEX k1 tail fix, and 5/8/11-pool spill/ABI canary tests (~244 net delta LOC)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-LEARN-ELF, C-VURO-CORE]

- [x] [X86-003] Zero-Python Native `.rsn` Test & 5-Way Differential Execution Engine (`raisin test [--diff]` in `targets/x86_backend/raisin_x86/`): Execute `stdlib/` & `tests/` `.rsn` Corpus Comparing `RefEval(O0)` == `RefEval(O2)` == `RefEval(O3)` == `Native(Scalar)` == `Native(AVX2)` == `Native(AVX-512)` on `{ReturnBits, FullBackingMemory, ArenaCursor, Return|Trap(SIGILL/SIGFPE)}` Across Integer/Shift/Div/NaN Boundaries, SIMD/CRC Lengths `0..193`, Overlapping Views `{-VL,-1,0,+1,+VL}`, Cold==Warm Authenticated Cache Recovery, and 1-Mutation Positive/Negative Twins
  - layer: L4
  - depends_on: [X86-002, plt#PLT-004]
  - owned_paths: targets/x86_backend/raisin_x86/src/test_runner.rs, verify/gates/X86-003.sh
  - oracle: verify/gates/X86-003.sh
  - tier: T3
  - budget: loc<4200
  - est_loc: 2150
  - estimate_basis: native Ring-0 fork-exec/mmap C-ABI differential & SIGILL/SIGFPE trap harness (~1,350 LOC) + randomized seeded .rsn expression/loop/memory generator (~550 LOC) + CLI/cache/twin integration assertions & gate X86-003.sh (~250 LOC)
  - canon: [C-NGP-EXP, C-LEARN-ELF, C-VURO-CORE]

- [x] [X86-004] Zero-Python Native ABBA/BAAB Silicon Benchmark Driver (`raisin bench`) & Verified Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table Renderer (`raisin table --verify`): Delete `run_bench.py` & `render_grand_table.py`; Close `P1-03` in `driver.c` & Native Runner with Explicit `!isnan`/`!isinf` Checks, Full-Column & Untouched-Region Checks, `4 KiB` + `4 MiB` + Non-Power-of-Two Tail Parity (`513`, `65537`, `131075`) on `.rsn` Workloads `B1`–`B7`, Fail-Closed `B7` Lean Verification, Live Anthropic `AnTT` Peer Timing, and Roofline GB/s + `perf stat` X-Ray Collection
  - layer: L6
  - depends_on: [top#M-002]
  - owned_paths: targets/x86_backend/raisin_x86/src/bench_runner.rs, targets/x86_backend/raisin_x86/src/grand_table.rs, targets/x86_backend/bench_suite/, benchmarks/workloads/, verify/gates/X86-004.sh
  - oracle: verify/gates/X86-004.sh
  - tier: T3
  - budget: loc<4600
  - est_loc: 2450
  - estimate_basis: NaN-safe multi-size driver.c + rust_peers.rs (~620 LOC) + expanded .rsn workloads B1-B7 (~380 LOC) + native Ring-0 raisin bench ABBA/perf runner (~850 LOC) + native raisin table --verify unified per-column medal renderer/linter (~520 LOC) + gate (~80 LOC), minus deleted Python scripts (-576 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-OPT]

- [x] [X86-005] SOTA x86-64 / AVX2 / AVX-512 Backend (`targets/x86_backend/raisin_x86/`): Unified Linear-Scan Live-Interval Register Allocator (`regalloc.rs`, GPR + XMM/YMM/ZMM with Explicit `Call`/`syscall`(`rcx,r11`)/`div`/`shift`/`crc`/`vec` Clobber Masks & Parallel-Move Cycle Breaking, 0 Loop-Body Spills Measured by Loop-Scoped X-Ray), 3-Segment ELF64 `ET_EXEC` (`.text` RX + `.rodata` R + `.bss` RW 16B `argc/argv` Preserving `rsp%16==0`) & `ET_REL` (`STT_SECTION` Local-First + `R_X86_64_PC32`), Freestanding Linux Syscalls (`openat` Stack-NUL `<4096`/No-Embedded-NUL + Short-`read`/`write`/`EINTR` Loops + `exit_group=231`), Sound `(NoAlias, MayAlias)` Vector Guard + Dominator `DisjointCheck`, `SubSlice`/`PayloadEnum`/Internal-SROA Lowering, `B6 ExprC` Zero-Spill Constant-LICM + Empirically Selected Dispatch (`<45 µs`, Fixing R4 Regression & Beating `rustc`/`gcc -O3`), `B5 RayTrace` `@fast_math`-Gated General DAG `vfmadd`/`vfmsub` + Zero-Copy `132`/`213` (`<265 µs` `50.165` / `<640 µs` `50.55`, Beating `gcc -O3` Hand-SoA), & 4-Way Full-Buffer-Accumulate CRC32C (`B3` 4 MiB `<95 µs`, Bit-Exact `0..524288`)
  - layer: L9
  - depends_on: [X86-004, plt#PLT-005]
  - owned_paths: targets/x86_backend/raisin_x86/src/regalloc.rs, targets/x86_backend/raisin_x86/src/asm_x86.rs, targets/x86_backend/raisin_x86/src/elf64.rs, targets/x86_backend/raisin_x86/src/lower_x86.rs, targets/x86_backend/raisin_x86/src/crc_fold.rs, targets/x86_backend/raisin_x86/src/main.rs, targets/x86_backend/raisin_x86/src/test_runner.rs, verify/gates/X86-005.sh
  - oracle: verify/gates/X86-005.sh
  - tier: T3
  - budget: loc<4900
  - est_loc: 2950
  - estimate_basis: incremental delta over X86-004: linear-scan regalloc.rs with clobber masks & parallel moves (~780 LOC) + 3-segment ET_EXEC (.text/.rodata/.bss) & ET_REL STT_SECTION/PC32 + lea_rip_disp32 (~340 LOC) + freestanding Linux syscalls (openat NUL-copy, short-IO/EINTR, exit_group=231) (~340 LOC) + SubSlice/PayloadEnum/SROA lowering & (NoAlias,MayAlias) fix (~440 LOC) + B6 zero-spill LICM/dispatch + B5 DAG vfmadd/vfmsub 132/213 + 4-way full-buffer CRC32C (~720 LOC) + loop-body disasm metric, single-thread dense codegen & gate X86-005.sh (~330 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-006] Self-Hosted `.rsn` Compiler (`bootstrap/raisin_self/`) with 3-Stage Fixed-Point Bootstrap (`Stage-0 -> Stage-1 -> Stage-2 == Stage-3` + ≥3 Unseen External `.rsn` Programs) & SOTA `B1`–`B10` Benchmark / `--schema v03` Grand Table Suite: Author Modular `.rsn` Compiler (`lexer.rsn`, `parser.rsn`, `prover.rsn`, `codegen_x86.rsn`, `elf64.rsn`, `main.rsn`) in Frozen Deterministic SoA Slab-Arena Subset (Pinned `--cpu`, Sorted Symbol Tables, Zero Timestamps/Paths, Freestanding `os::*` Syscalls), Prove `sha256(raisin-stage2) == sha256(raisin-stage3)` Bit-for-Bit + External Program Parity on Linux x86-64 Silicon; Add Fair Head-to-Head `B6-Rand` (LFSR), `B8` (4 MiB JSON Scanner), `B9` (262K Identical FNV-1a Linear-Probing HashMap), and `B10` (Stage-1→Stage-2 Bootstrap Latency) to `benchmarks/workloads/`, `driver.c`, `rust_peers.rs`, `raisin bench`, and `raisin table --schema v03 --verify` (Preserving Frozen Wave-2 `GRAND_TABLE.md`)
  - layer: L10
  - depends_on: [X86-005]
  - owned_paths: bootstrap/raisin_self/, benchmarks/workloads/, targets/x86_backend/bench_suite/, targets/x86_backend/raisin_x86/src/bench_runner.rs, targets/x86_backend/raisin_x86/src/grand_table.rs, verify/gates/X86-006.sh
  - oracle: verify/gates/X86-006.sh
  - tier: T3
  - budget: loc<4900
  - est_loc: 4650
  - estimate_basis: self-hosted .rsn compiler modules in frozen SoA slab subset (lexer/parser/prover/codegen_x86/elf64/main, ~3,050 LOC) + B8/B9 .rsn workloads + driver.c/rust_peers.rs B6-rand/B8/B9 parity (~780 LOC) + bench_runner.rs B8-B10 & grand_table.rs --schema v03 linter (~720 LOC) + 3-stage fixed-point & bench gate X86-006.sh (~100 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-007] Raisin `v0.4` x86-64 Backend, CLI & Test-Runner Closure (`targets/x86_backend/raisin_x86/`): Resolve Issues `#1`/`#2`/`#3`/`#5` End-to-End on Native Linux x86-64: (1) Fix `test_runner.rs` So Integer-Returning `@test` Functions Returning Nonzero (`!= 0`) Fail Loudly with Nonzero Exit Code While Preserving `RefEval(O0/O2/O3)` == `Native` Differential Parity; (2) Wire `--stdlib <dir>` / `--stdlib=<dir>` Across `check`/`build`/`prove`/`run`/`test`/`xray` and Verify Out-of-Repo `/tmp` `stdlib::` Compilation; (3) Implement Native x86-64 `inout` Scalar & Unit-Enum Pointer ABI (`inout_ptr_slot`, Pre-Call Flush & Post-Call Register Reload, Callee Prologue Deref + `InoutWriteBack` Store for Int/Bool/Enum/F32/F64 & Forwarding Chains); (4) Emit Freestanding Linux x86-64 Syscalls for `os::monotonic_ms` (`clock_gettime=228`), `os::sleep_ms` (`nanosleep=35` + `EINTR`), `os::stdin_read_timeout` (`ppoll=271` + `read=0` + `EINTR`), and `os::stdin_raw` (`ioctl=16` `TCGETS`/`TCSETS` with `.bss[16..88]` Save/Restore, `lea_rip_bss` + 128B `ET_REL` `.bss` + `disasm_oracle` Coverage)
  - layer: L13
  - depends_on: [X86-006, plt#PLT-006]
  - owned_paths: targets/x86_backend/raisin_x86/src/asm_x86.rs, targets/x86_backend/raisin_x86/src/elf64.rs, targets/x86_backend/raisin_x86/src/lower_x86.rs, targets/x86_backend/raisin_x86/src/disasm_oracle.rs, targets/x86_backend/raisin_x86/src/main.rs, targets/x86_backend/raisin_x86/src/test_runner.rs, verify/gates/X86-007.sh
  - oracle: verify/gates/X86-007.sh
  - tier: T3
  - budget: loc<3500
  - est_loc: 1450
  - estimate_basis: incremental delta over X86-006: asm_x86 lea_rip_bss + elf64 128B ET_REL bss + disasm_oracle checks (~140 LOC) + lower_x86 inout scalar/enum ABI & 4 freestanding TUI syscalls (~540 LOC) + main.rs/test_runner.rs --stdlib flag & nonzero @test enforcement + unit tests (~490 LOC) + dual-mode gate X86-007.sh (~280 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-008] Raisin `v0.5` x86-64 Freestanding Networking (`sendmmsg`/`recvmmsg`/`SO_REUSEPORT`/`fork`/`wait4`), Unscaled LE Byte-Memory & Hardware `ROL`/`ROR` Codegen (`targets/x86_backend/raisin_x86/`): Emit Single-Instruction Unscaled `[base + off*1]` `MOVZX r32, word ptr` (`0F B7`), `MOV r32`/`r64` Loads, and `0x66`-Before-`REX` `MOV word ptr` (`66 [REX] 89`) Stores with Wrap-Safe `RuntimeChecked` Fallback (`cmp off, len; ja; sub; cmp width; jb`); Emit Single-Instruction Immediate (`C1 /0`, `C1 /1`) & `CL` (`D3 /0`, `D3 /1`) `ROL`/`ROR` for `MirInst::BitRot` (Eliminating Software Rotation Loops in BLAKE3/SipHash-2-4); Emit Zero-Libc Freestanding Linux x86-64 Syscalls for `clock_gettime` ns (`228`), `socket` (`41`), `setsockopt` (`54`, `SO_REUSEADDR`/`SO_REUSEPORT`/`SO_RCVBUF`/`SO_SNDBUF`), `bind` (`49`), `getsockname` (`51`), `sendto` (`44`), `recvfrom` (`45`), Stack-Allocated 64-Entry `mmsghdr[64]` (`64B` Stride, `MSG_DONTWAIT=0x40`, `timeout=NULL`, Fail-Closed `count<=64` & `lens[i]<=stride`) `sendmmsg` (`307`) / `recvmmsg` (`299`), `ppoll` µs (`271`), `close` (`3`), `fork` (`57`), and `wait4` (`61`, `EINTR` Retry) with `regalloc.rs` & `disasm_oracle.rs` Verification
  - layer: L16
  - depends_on: [X86-007, plt#PLT-007]
  - owned_paths: targets/x86_backend/raisin_x86/src/asm_x86.rs, targets/x86_backend/raisin_x86/src/lower_x86.rs, targets/x86_backend/raisin_x86/src/regalloc.rs, targets/x86_backend/raisin_x86/src/disasm_oracle.rs, verify/gates/X86-008.sh
  - oracle: verify/gates/X86-008.sh
  - tier: T3
  - budget: loc<2800
  - est_loc: 2150
  - estimate_basis: incremental delta over X86-007: asm_x86 16b SIB/0x66-REX/rol-ror (~240 LOC) + lower_x86 ByteLoadLe/ByteStoreLe/BitRot & 11 freestanding net/fork/wait4 syscalls (~1,420 LOC) + regalloc/disasm_oracle checks & unit tests (~340 LOC) + gate X86-008.sh (~150 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-011] Raisin `v0.9` Orthogonal x86-64 `CpuFeatures`, AVX2 4-Block YMM ChaCha20/AEAD, Single-Use `cmp+jcc`/`cmov` Fusion, `E_NO_MAIN`, Versioned Cache Key, Crisp Test Diagnostics & `--symbols`/`--emit header`/PIE Polish (`targets/x86_backend/raisin_x86/`): Resolve Issues `#7` (P0 ISA-decouple + P1 AVX2 ChaCha20/AEAD), `#9` (P2-light), `#10`, `#13`, `#15` (test_runner), `#17` (CLI flag), `#19` (O2/O3 fused `cmp+jcc`/`cmov` multi-use miscompile) per Carbon-Locked `docs/V09_REFACTOR_BLUEPRINT.md`: (1) Orthogonal `CpuFeatures { avx2, avx512, sha_ni, pclmul, vpclmul, crc32 }`, `--cpu-features` overrides, unified `.split_whitespace()` `detect_host()` across `main.rs`/`test_runner.rs`/`bench_runner.rs`, `crc32q` gated off pure Scalar, and `--cpu all` host feature intersection (`#7`); (2) `disasm_oracle`-verified VEX.256 YMM encoders + 4-block (256B/iter) dual-group interleaved row-wise YMM (0 stack spills in 20 rounds) + 2-block YMM + 1-block XMM + `vzeroupper` ChaCha20 & fused ChaCha20-Poly1305 AEAD (`#7`); (3) Gate BOTH `fused_branch_cmp` and `detect_cmov_chain` on function-wide `use_counts[cond] == 1` (`#19`) + reject missing `main` on `emit_elf64_exec` (`E_NO_MAIN`) & clean `raisin run --ref` diagnostic + update `disasm_oracle.rs` (`#10`); (4) Deterministic zero-dep `build.rs` hashing sorted `.rs` paths from `CARGO_MANIFEST_DIR` + `CARGO_PKG_VERSION` + `CODEGEN_ABI_VERSION` + `CpuFeatures` bits + comment-safe import scan (`#13`); (5) Preserve exact `RefEval`/Native trap reasons + deduplicated caret diagnostics in `test_runner.rs` (`#15`) + `--recursion-limit <N>` (`#17`); (6) Emit `.note.GNU-stack` on `ET_REL` (PIE-clean), opt-in `--symbols` on `ET_EXEC` with virtual `st_value = 0x401000 + stub_len + fi.offset` + `_start` + `Shdr`s, and exact `compute_fn_abi` `--emit header` (`#9`)
  - layer: L22
  - depends_on: [X86-008, plt#PLT-011]
  - owned_paths: targets/x86_backend/raisin_x86/build.rs, targets/x86_backend/raisin_x86/src/, benchmarks/webrtc_stun/, verify/gates/X86-011.sh
  - oracle: verify/gates/X86-011.sh
  - tier: T3
  - budget: loc<3400
  - est_loc: 2300
  - estimate_basis: incremental delta over X86-008: orthogonal CpuFeatures + unified detect_host + crc32q gate (~290 LOC) + VEX.256 YMM encoders + 4-block/2-block/1-block AVX2 ChaCha20 & AEAD + disasm_oracle (~980 LOC) + E_NO_MAIN, .note.GNU-stack, ET_EXEC --symbols vaddr Shdr & --emit header C-ABI (~440 LOC) + build.rs versioned cache salt, --recursion-limit & test_runner trap/caret rendering (~390 LOC) + gate X86-011.sh (~200 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-012] Raisin `v0.10` Minimalist Backend Sealing (`A1–A12`), Linear-Time `finalize_relaxed` (`P-01`), STLF-Free Direct Param Prologue & Sparse Frames (`P-02`), Natural-Loop LICM (`P-04`), Memory-Operand Bounds/`vzeroupper` (`P-05`) & `u64` Hardware Primitives (`P-06`) (`targets/x86_backend/raisin_x86/`): Execute Cut-1 & Cut-2 x86-64 layers per `docs/V010_MINIMALIST_BLUEPRINT.md`: (1) Seal `A1` (`!no_coalesce.contains(a1)`), `A2+A3` (`f.params` `def_count` init, integer-only CMOV `Copy`, disjoint single-arm writes), `A4` (unified width-exact `emit_typed_mem_load`/`store` for callee/caller/`extern` `inout` & narrow reload), `A5` (9th+ float stack arg flush), `A7+A8+A10` (`detect_host()` build default, `"auto"` bench passthrough, `-pclmul` clears `vpclmul`), `A11` (`E_BAD_MAIN_SIG` + void `xor eax, eax`), and `A12` (`STB_LOCAL` private funcs in `ET_REL` + duplicate `@export` check + C99 keyword escaping in `emit_c_header`); (2) Land `P-01` `O(K*(F+A))` prefix-sum `finalize_relaxed` + `fn_map` + hoisted `pred_counts` + drop `O(B^3)` loop prop; (3) Land `P-02` direct register param prologue (zero STLF) + sparse stack slots; (4) Land `P-04` CHK natural-loop LICM & loop inversion; (5) Land `P-05` single-insn `cmp reg, [rbp+loff]` bounds checks + `vzeroupper` before `Call`/SHA-NI + VEX-clean AVX2 tails; (6) Land `P-06` `simd::eq_mask_u8` (AVX-512 64B `kmovq` / AVX2 32B `vpmovmskb` / scalar), `bit::ctz64` (`tzcnt`/`bsf`), and `mem::prefetch_r0` (`prefetcht0`) with `disasm_oracle` tests + `X86-012.sh`
  - layer: L25
  - depends_on: [X86-011, plt#PLT-012]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-012.sh
  - oracle: verify/gates/X86-012.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 980
  - estimate_basis: incremental delta over X86-011: asm_x86 prefix-sum finalize_relaxed + eq_mask_u8/tzcnt/prefetch/vmovss/cmp_rm (~180 LOC) + lower_x86 A1-A5 sealing, P-01 quadratic fixes, P-02 direct prologue & sparse frames, P-04 natural-loop LICM, P-05 vzeroupper/mem-bounds & P-06 emission (~460 LOC) + elf64/main/bench_runner A7/A8/A11/A12 (~140 LOC) + disasm_oracle/unit tests & X86-012.sh (~200 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-013] Raisin `v0.11` x86-64 Backend — `#47` O3 LICM Preheader Fix, Unified YMM/ZMM Vector Register Allocator (`ymm4..15` / `zmm4..31`), Full `f64` SIMD + `#37` AVX2 Compare, HW `sqrtss`/`sqrtsd`, `#7` Runtime `--cpu dispatch` (`CPUID`+`XGETBV`) & `#9` Minimal DWARF v4 `.debug_line` (`--debug-info`) (`targets/x86_backend/raisin_x86/`): Execute Cut-2 x86-64 layers per `docs/V011_BLAS_BLUEPRINT.md`: (1) Fix `#47` P0 O3 silent miscompile by preventing `thread_target` from bypassing blocks in `hoisted_at_bb` and guarding LICM against `cmov_skip` preheaders; (2) Extend `regalloc.rs` & `lower_x86.rs` to allocate `MirType::Simd` VRegs into `ymm4..15` (AVX2, 12 regs) and `zmm4..31` (AVX-512, 28 regs) with zero per-op stack spills in `SimdLoad`/`SimdStore`/`SimdBroadcast`/`SimdBin`/`SimdFma`/`SimdUnary`/`SimdReduce`/`SimdSelect`/`Copy`; (3) Implement `#37` AVX2 `vcmpps ymm + vmovmskps` and full `v4f64`/`v8f64` double-precision SIMD encoders (`vaddpd`/`vsubpd`/`vmulpd`/`vdivpd`/`vminpd`/`vmaxpd`/`vsqrtpd`/`vfmadd231pd`/`vcmppd`/`vmovmskpd`/`vbroadcastsd`/`vmovupd`/`vblendmpd`/`vblendvpd`/`hsum`/`hmax`) + scalar `sqrtss`/`sqrtsd` (`#38`); (4) Implement `#7` single-binary `--cpu dispatch` emitting `CPUID` + `XGETBV` OSXSAVE/XCR0 probe in `_start` (`.bss[16]`) + `OsOp::CpuCaps` runtime feature query + runtime-dispatched hot kernels; (5) Implement `#9` opt-in `--debug-info` DWARF v4 `.debug_line` emission on `ET_EXEC` & `ET_REL` with `disasm_oracle` tests & `X86-013.sh`
  - layer: L28
  - depends_on: [X86-012, plt#PLT-013]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-013.sh
  - oracle: verify/gates/X86-013.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 1850
  - estimate_basis: incremental delta over X86-012: asm_x86 v*pd/vcmpps+vmovmskps/sqrtss+sqrtsd/cpuid+xgetbv encoders (~380 LOC) + regalloc.rs YMM/ZMM vector pool & lower_x86 #47 fix, register-resident Simd ops, f64 SIMD, #37 AVX2 cmp, CpuCaps dispatch & line-table capture (~840 LOC) + elf64.rs/main.rs --cpu dispatch stub & --debug-info DWARF v4 .debug_line writer (~380 LOC) + disasm_oracle tests & gate X86-013.sh (~250 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-014] Raisin `v0.12` x86-64 Backend — 64B-Aligned `.rodata` Numeric Slices (`#39` `ET_EXEC` & `ET_REL`), Complex `vfmaddsub231ps`/`pd` & `rsqrtss` Encoders, and 4-Prefix BLAS Cross-Compile Verification (`targets/x86_backend/raisin_x86/`): Execute Wave-13 x86-64 Backend per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) Align every `.rodata` entry and `.rodata` ELF64 section (`ET_EXEC` & `ET_REL`) to 64 bytes so `#39` `const T: Slice<f32|f64|...>` supports aligned AVX-512/AVX2 vector loads directly from `.rodata` with zero runtime init; (2) Add VEX/EVEX `vfmaddsub231ps`/`vfmaddsub231pd` (complex FMA) and `rsqrtss` hardware encoders in `asm_x86.rs` + `disasm_oracle.rs` tests verifying `#39` `.rodata` alignment, complex BLAS, and 4-mode (`scalar`/`avx2`/`avx512`/`dispatch`) cross-compilation + `X86-014.sh`
  - layer: L31
  - depends_on: [X86-013, plt#PLT-014]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-014.sh
  - oracle: verify/gates/X86-014.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 520
  - estimate_basis: 64B rodata alignment in lower_x86.rs & elf64.rs (~40 LOC) + vfmaddsub231ps/pd & rsqrtss encoders in asm_x86.rs (~120 LOC) + disasm_oracle tests (~220 LOC) + X86-014.sh (~140 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-015] Raisin `v0.13` x86-64 Backend — `lock xadd`/`lock cmpxchg`/`mfence` Atomics, Linux `SYS_clone`/`SYS_futex`/`SYS_exit` Thread Codegen, `F16C`/`AVX512_VNNI`/`AVX512_BF16` Encoders & Extended `CPUID` Dispatch (`targets/x86_backend/raisin_x86/`): Execute Wave-14 x86-64 Backend per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) Lower `MirInst::Atomic` to x86-64 TSO `mov`, `lock xadd`, `lock cmpxchg`, and `mfence` + Linux `SYS_clone` (`56`), `SYS_futex` (`202`), and `SYS_exit` (`60`); (2) Add `F16C` (`vcvtph2ps`/`vcvtps2ph`), `AVX512_VNNI` (`vpdpbusd`), and `AVX512_BF16` (`vdpbf16ps`) encoders in `asm_x86.rs` + extend runtime `CPUID` probe (`bits 6..8`: F16C/VNNI/BF16) in `--cpu dispatch`; (3) Verify via `disasm_oracle` & 4-mode cross-compile + `X86-015.sh`
  - layer: L34
  - depends_on: [X86-014, plt#PLT-015]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-015.sh
  - oracle: verify/gates/X86-015.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 920
  - estimate_basis: asm_x86 lock xadd/cmpxchg/mfence & F16C/VNNI/BF16 encoders (~260 LOC) + lower_x86 atomic & clone/futex/exit lowering + CPUID bits 6..8 (~360 LOC) + disasm_oracle tests (~180 LOC) + X86-015.sh (~120 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-016] Raisin `v0.14` x86-64 Backend — Core LAPACK 4-Mode Cross-Compilation & Zero-Spill BLAS-Delegated Panel Audit (`targets/x86_backend/raisin_x86/`): Verify all 4 Core LAPACK modules (`linalg_factor`, `linalg_svd`, `linalg_eig`, `linalg_high`) compile cleanly across all 4 CPU profiles (`scalar`, `avx2`, `avx512`, `dispatch` + `--debug-info` `ET_EXEC` & `ET_REL`) with `0` spills in delegated BLIS GEMM/panel kernels, ISA hygiene (`0` YMM/ZMM in `scalar`, `0` ZMM in `avx2`), and full corpus differential test + `X86-016.sh`
  - layer: L37
  - depends_on: [X86-015, plt#PLT-016]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-016.sh
  - oracle: verify/gates/X86-016.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 220
  - estimate_basis: X86-016.sh 4-mode LAPACK cross-compile & ISA audit (~120 LOC) + disasm_oracle LAPACK Householder/WY kernel check (~100 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-017] Raisin `v0.15` x86-64 Backend — True N-D NumPy Engine 4-Mode Cross-Compilation, ISA Hygiene & BLAS-Delegated Contraction Audit (`targets/x86_backend/raisin_x86/`): Verify `stdlib/ndarray_nd.rsn` & `stdlib/ndarray_ops.rsn` compile cleanly across `scalar`, `avx2`, `avx512`, `dispatch` (`ET_EXEC` + `--debug-info` + `ET_REL`) with strict ISA hygiene (`0` YMM/ZMM in `scalar`, `0` ZMM in `avx2`) and full differential corpus execution + `X86-017.sh`
  - layer: L40
  - depends_on: [X86-016, plt#PLT-017]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-017.sh
  - oracle: verify/gates/X86-017.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 180
  - estimate_basis: X86-017.sh 4-mode N-D NumPy cross-compile & ISA hygiene audit (~180 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-018] Raisin `v0.16` x86-64 Backend — FFT, Sparse & Random 4-Mode Cross-Compilation & ISA Hygiene Audit (`targets/x86_backend/raisin_x86/`): Verify `stdlib/{fft,sparse,random}.rsn` compile cleanly across `scalar`, `avx2`, `avx512`, `dispatch` (`ET_EXEC` + `--debug-info` + `ET_REL`) with strict ISA hygiene (`0` YMM/ZMM in `scalar`, `0` ZMM in `avx2`), hardware `rol`/`ror` lowering in `Xoshiro256PP`, and full differential corpus execution + `X86-018.sh`
  - layer: L43
  - depends_on: [X86-017, plt#PLT-018]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-018.sh
  - oracle: verify/gates/X86-018.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 180
  - estimate_basis: X86-018.sh 4-mode FFT/Sparse/Random cross-compile & ISA audit (~180 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-019] Raisin `v0.17` x86-64 Backend — `stdlib::special` & `stdlib::stats` 4-Mode Cross-Compilation, `#39` `.rodata` Table Audit & ISA Hygiene (`targets/x86_backend/raisin_x86/`): Verify `stdlib/{special,stats}.rsn` compile cleanly across `scalar`, `avx2`, `avx512`, `dispatch` (`ET_EXEC` + `--debug-info` + `ET_REL`) with 64B-aligned `.rodata` Lanczos/Bernoulli tables, strict ISA hygiene (`0` YMM/ZMM in `scalar`, `0` ZMM in `avx2`), and full differential corpus execution + `X86-019.sh`
  - layer: L46
  - depends_on: [X86-018, plt#PLT-019]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-019.sh
  - oracle: verify/gates/X86-019.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 180
  - estimate_basis: X86-019.sh 4-mode Special/Stats cross-compile & ISA audit (~180 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-020] Raisin `v0.18` x86-64 Backend — 5 SciPy Domain Modules 4-Mode Cross-Compilation, GK15 `.rodata` Table & BLAS-Delegated `cdist` ISA Audit (`targets/x86_backend/raisin_x86/`): Verify `stdlib/{optimize,integrate,interpolate,signal,spatial}.rsn` compile cleanly across `scalar`, `avx2`, `avx512`, `dispatch` (`ET_EXEC` + `--debug-info` + `ET_REL`) with 64B-aligned `.rodata` GK15 quadrature tables, BLAS `dgemm`-backed `cdist`, strict ISA hygiene, and full differential corpus execution + `X86-020.sh`
  - layer: L49
  - depends_on: [X86-019, plt#PLT-020]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-020.sh
  - oracle: verify/gates/X86-020.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 180
  - estimate_basis: X86-020.sh 4-mode 5-domain cross-compile & ISA audit (~180 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-021] Raisin `v1.0-sci` x86-64 Backend — DataFrame v2 & SIMD `eq_mask_u8`/`ctz64` CSV/Arrow-IPC 4-Mode Cross-Compilation & ISA Hygiene Audit (`targets/x86_backend/raisin_x86/`): Verify `stdlib/{dataframe_v2,io_table}.rsn` and full scientific stack compile cleanly across `scalar`, `avx2`, `avx512`, `dispatch` (`ET_EXEC` + `--debug-info` + `ET_REL`) with hardware `simd::eq_mask_u8`+`bit::ctz64` CSV scanning, strict ISA hygiene (`0` YMM/ZMM in `scalar`, `0` ZMM in `avx2`), and full corpus differential test + `X86-021.sh`
  - layer: L52
  - depends_on: [X86-020, plt#PLT-021]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-021.sh
  - oracle: verify/gates/X86-021.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 180
  - estimate_basis: X86-021.sh 4-mode DataFrame v2 + SIMD I/O cross-compile & ISA audit (~180 LOC)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-022] Wave-21 `v1.0.1` x86-64 Differential Parity & Live Linux Verification for Issues `#49`–`#56` (`targets/x86_backend/raisin_x86/`): Verify 5-way `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512/Dispatch)` across all 8 closed issue repros (`#52` `>= 32` 4-field struct bindings, `#49`/`#50`/`#51` incl. negative signed/`k=64`/`#53`/`#56`, `#55` HTTP/1.1 ALPN wire bytes + `EncryptedExtensions`, `#54` all 6 readers & RFC-8259 JSON escapes) with strict ISA hygiene + `X86-022.sh`
  - layer: L56
  - depends_on: [plt#PLT-022]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-022.sh
  - oracle: verify/gates/X86-022.sh
  - tier: T2
  - budget: loc<800
  - est_loc: 220
  - estimate_basis: X86-022.sh 5-way differential & ISA verification for Wave-21 (~220)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-023] Wave-22 `v1.1-mem` x86-64 Backend — Packed `[T; N]` (`#8`), Non-Stack-Promoted `ArenaFreeze` (`0` `SYS_mseal`), `ExtentMapRo`, Complete `#25` GSO/GRO/Signal/UDS Syscalls & PIE `ET_REL` `raisin_slab_kernel.o` (`targets/x86_backend/raisin_x86/`): Lower packed `MirType::Array` runtime `ArrayLoad`/`ArrayStore` & strided `Table<T>` (`#8`); **exclude any `ArenaInit` reaching `ArenaFreeze` (locally or via `fn_freezes` / extern `inout Arena`) from Tier-1 `arena_stack_buf` promotion (`lower_x86.rs:751`)**, assert `(base & 4095) == 0` (`ud2`), emit `SYS_mprotect(base, align_up_4096(max(cap, 4096)), PROT_READ)` with `ud2` on nonzero return and **ZERO `SYS_mseal`** (expose `os::mseal_permanent` separately for Zygote singletons); lower `ExtentMapRo` (Mode-1 sealed `memfd` + `close(fd)`; Mode-2 non-shrinking WORM `close(fd)` OR retained-FD `flock` until `ExtentUnmap`), complete `#25` (`rt_sigprocmask`, `signalfd`, `eventfd`, `timerfd_*`, `setsockopt`/`getsockopt`, `UDP_SEGMENT`/`UDP_GRO`, `AF_UNIX`, `sendmsg_scm_rights`/`recvmsg_scm_rights`), and emit PIE `ET_REL` `raisin_slab_kernel.o` + `--emit header` `raisin_slab_kernel.h` (`<= 6` SysV GPRs/export) verified against `verify/conformance/slab_abi_v1.tsv` + live Linux `smaps_rollup` multi-process PSS (`<= 450 KiB` marginal PSS/proc) + `X86-023.sh`
  - layer: L60
  - depends_on: [plt#PLT-024]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-023.sh
  - oracle: verify/gates/X86-023.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 840
  - estimate_basis: lower_x86.rs packed [T;N] + non-stack ArenaFreeze + ExtentMapRo + complete #25 GSO/GRO/UDS (~610) + X86-023.sh ET_REL FFI emit & Linux smaps_rollup PSS test (~230)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-024] Wave-23 `v1.2-pi` x86-64 Backend — Hardware `AES-NI` + 4-Block `VAES` + `PCLMULQDQ`/`VPCLMULQDQ` Lowering (`#7`), Freestanding `raisin-pi` Build & 200-Process Zygote Silicon PSS Benchmark (`targets/x86_backend/raisin_x86/`): Emit `AESENC`/`AESENCLAST`/`AESKEYGENASSIST` + 4-block `VAESENC`/`VAESENCLAST` + `PCLMULQDQ`/`VPCLMULQDQ` GHASH (gated cleanly behind `CpuFeatures` + `--cpu dispatch` scalar fallback so baseline `--cpu scalar` stays `0-SIGILL`, honestly closing `#7`!); compile freestanding `tools/raisin_pi/` (`raisin-pi` & `raisin-pi-attach` `<= 96 KiB` static ELF64); benchmark live Linux `1` Main `100 MiB` + `20` `/btw` + `50` Idle + `200`-Proc Zygote `os::fork()` fleet measuring `/proc/<pid>/smaps_rollup` `Pss`/`Shared_Clean`/`Private_Dirty` (`<= 450 KiB` marginal PSS/proc, `0` CoW dirtying on frozen pages) + `X86-024.sh`
  - layer: L64
  - depends_on: [plt#PLT-026]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/gates/X86-024.sh
  - oracle: verify/gates/X86-024.sh
  - tier: T3
  - budget: loc<1600
  - est_loc: 680
  - estimate_basis: asm_x86.rs & lower_x86.rs AES-NI/VAES/VPCLMULQDQ encoders (~440) + X86-024.sh 200-proc Zygote smaps_rollup benchmark (~240)
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-025] Wave-25 x86-64 `raisin_slab_kernel_x86_64.o` + `raisin_slab_kernel.h` + `raisin-pi-x86_64` Rebuild & SysV `<= 6`-GPR Audit (`verify/artifacts/raisin_slab_kernel_x86_64.o`, `verify/artifacts/raisin_slab_kernel.h`, `verify/artifacts/raisin-pi-x86_64`): rebuild x86-64 PIE `ET_REL` object, C99 header, and freestanding `raisin-pi-x86_64` including `raisin_usage_normalize`, `raisin_usage_encode_turn`, and `raisin_usage_scan_jsonl`; verify all 7 exported C-ABI symbols obey `<= 6` SysV GPRs and zero external relocations via `verify/gates/X86-025.sh`
  - layer: L72
  - depends_on: [plt#PLT-028]
  - owned_paths: verify/artifacts/raisin_slab_kernel_x86_64.o, verify/artifacts/raisin_slab_kernel.h, verify/artifacts/raisin-pi-x86_64, verify/gates/X86-025.sh
  - oracle: verify/gates/X86-025.sh
  - tier: T2
  - budget: loc<600
  - est_loc: 110
  - estimate_basis: verify/gates/X86-025.sh (~110) + rebuilt binary/header artifacts
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-026] Wave-26 `v1.5-occam` x86-64 Codegen Verification (`check_alloc` + `verify_emitted_elf64`), 32-Bit `U32`/`U8` Bitwise Ops & Intra-Block `ZBF`, Hardened `TestConeSpec` Warm Cache & Single-Binary `8*(N+1)`-Byte Sentinel Batched `@test` Harness: wire `InstRegContract` + `codegen_common::check_alloc` into `regalloc.rs`/`lower_x86.rs` and always-on `verify_emitted_elf64` into `elf64.rs`; emit 32-bit `and_rr32`/`or_rr32`/`xor_rr32` (`U32`) / `0xFF` mask (`U8`) and strictly intra-block allocated-GPR `ZBF` peephole; wire 8-field `TestConeSpec` warm verdict cache (exact `TestReport` counters, always running `prove_module`/`@expect_err`/`theorems` on source change, never caching `OsCall`/`is_extern` execution, `--no-cache` bypass) and single-binary batched `_start` harness writing `8*(N+1)` exact return bits + sentinel `0x5253_4E5F_4241_5431` via one `SYS_write(1, ...)` into `test_runner.rs`; re-verify x86-64 Wave-25 artifacts & dual-CPU (`Zen 4` + `EPYC 7B12` + `VirtualApple`) parity via `tests/v150/x86_occam/` & `verify/gates/X86-026.sh`
  - layer: L76
  - depends_on: [X86-025, plt#PLT-030]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/artifacts/raisin_slab_kernel_x86_64.o, verify/artifacts/raisin_slab_kernel.h, verify/artifacts/raisin-pi-x86_64, tests/v150/x86_occam/, verify/gates/X86-026.sh
  - oracle: verify/gates/X86-026.sh
  - tier: T3
  - budget: loc<1400
  - est_loc: 820
  - estimate_basis: regalloc.rs + lower_x86.rs InstRegContract wiring + check_alloc gate + 32-bit U32/U8 bitwise ops + allocated-reg intra-block ZBF (~260) + elf64.rs always-on verify_emitted_elf64 (~40) + test_runner.rs 8-field TestConeSpec warm replay (exact TestReport counters, always prove/theorems/IO-live, --no-cache) + single-binary 8*(N+1)-byte sentinel batched @test probe (~340) + tests/v150/x86_occam/ & X86-026.sh (~180)
  - capability: [raisin_v150_occam_codegen_verify_rule_of_two, raisin_v150_occam_x86_cone_batch_zbf]
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [X86-027] Wave-27 x86-64 Generalized Auto-Vectorizer (`f64`/`f32`/`u8`/`u32`/`u64` + Affine Row Offsets + Preheader Guard + Scoped Regalloc), Per-Loop `movabs` LICM, `while`/`..=` Inversion, Scaled SIB+`disp32` + Fused EVEX Memory Broadcast, Commutative In-Place ALU + BMI1 `andn`, Direct `[rbp+slot]` Reg-Mem ALU & 32 KiB ZMM-Zeroed Stack Arena: generalize `detect_f32_vector_loop` to `f64` (IEEE-754 exact `vmulpd`+`vaddpd`), `f32`, and `u8`/`u32`/`u64` fill/copy with affine `base[inv_off + iv]` and hoisted preheader range+disjoint guard, removing the function-wide `has_specialized_loop` O0 regalloc fallback (`regalloc.rs:413`); fix per-loop `!has_loop_call` LICM and generalize bottom-tested loop inversion to `while`/`..=` loops; add scaled SIB+`disp32` folding on `StaticProven` loads/stores (incl. `F32`/`F64`/`SimdLoad`/`SimdStore`/`ArrayLoad`/`ArrayStore`) and 1-uop EVEX `vbroadcastss/sd zmm, [mem]`; eliminate commutative `dst == rhs` `Rax`/`xmm0` bounce, fuse `(~a) & b` into BMI1 `andn`, add `[rbp+slot]` reg-mem ALU & `rol/ror`, unlock `xmm2..3` for scalar-FP functions, and raise stack-arena promotion to `<= 32 KiB` with AVX-512 zero-fill, verified via `verify/gates/X86-027.sh`
  - layer: L80
  - depends_on: [X86-026, plt#PLT-031]
  - owned_paths: targets/x86_backend/raisin_x86/src/, tests/v160/x86_roofline/, verify/gates/X86-027.sh
  - oracle: verify/gates/X86-027.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 840
  - estimate_basis: lower_x86.rs generalized f64/f32/u8 auto-vec + per-loop LICM + while/..= inversion + SIB+disp32 + fused broadcast + commutative ALU + BMI1 andn + [rbp+slot] reg-mem + 32KiB ZMM stack arena (~560) + regalloc.rs scoped specialized-loop clobbers + xmm2..3 + dead-rhs coalescing (~120) + asm_x86.rs EVEX/BMI1/SIB encoders (~80) + X86-027.sh (~80)
  - capability: raisin_v160_x86_autovec_licm_sib_andn_stack32k
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]
