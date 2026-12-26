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
  - depends_on: [top#M-002, X86-003]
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
