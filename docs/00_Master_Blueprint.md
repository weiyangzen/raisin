# Raisin — Master Blueprint (`top`)

```yaml
blueprint_id: top
role: master
same_name_gantt: docs/00_Master_Gantt.md
stable_id_pattern: ^M-\d{3}$
revision: v3.5.1
budget_enforcement: empirical
```

> **Mission**: Build **Raisin** (`weiyangzen/raisin`), an MITNC-1.0 (MIT No Claude), Ring-0 (`0` external crates, **`0` Python scripts**) **`.rsn`-first "Better Rust + Better Lean"** language, proof kernel (`RaisinTT`), native differential test engine (`raisin test`), and direct x86-64 / AVX2 / AVX-512 ELF64 compiler. `.rsn` natively unifies systems programming (`fn`, `struct`, `enum`, `match`, Auto-SoA `Table<T>`, `@r` `Arena`, `lease`, `simd<T,N>`), mechanized `RaisinTT` proofs (`theorem`, `by dbm_decide | bv_norm | refl | symm | trans`), and fine-grained `@test` / `@expect_err` / `@expect_trap` suites in one language — targeting **≥3× faster compilation** than Anthropic Rattle (`<3 ms` cold 2KL edit-to-ELF64, `<1 ms` authenticated incremental), **≥3×–20× faster deterministic proof checking** than Lean 4.29 & live Anthropic `AnTT` with mechanized Lean 4.29 equivalence/superset & 142-cell Rust↔Lean trace conformance, and **≥3× execution geomean** over idiomatic AoS Rust/C `-O3` on `192.168.50.165` (Zen 4 AVX-512) and `192.168.50.55` (EPYC 64C AVX2) with zero silent miscompilation.

## Frozen `DECIDE` Ledger

```text
DECIDE unified_source_lang=dot_rsn_systems_proofs_tests because Raisin is .rsn unifying systems code, RaisinTT theorem/by proofs, and @test/@expect_err/@expect_trap suites in one grammar; else fragmented .rs inline strings and vaporware .rtt files
DECIDE zero_python_toolchain=ring0_native_cli_and_rsn_corpus because 1162 LOC of .py scripts added 10x more Python than .rsn and 50-300ms interpreter overhead; else slow Python test/coverage/bench/table glue
DECIDE repo_slug=weiyangzen/raisin because public MITNC-1.0 repo lives at ~/Github/raisin; else scattered local scratch directories
DECIDE compiler_ring0=zero_external_crates because zero crates.io dependencies guarantee <2s clean bootstrap and <2MiB native binaries; else multi-hour LLVM/Bazel bootstrap
DECIDE safety_floor=always_on_interproc_dbm_arena_alias_prover because every build proves i128-DBM bounds, returned/extern @r arena provenance, Arena+Slice inout exclusivity, and vectorization non-overlap in <3ms; else Rattle --unproved cliff or overlapping-slice SIMD miscompilation
DECIDE native_codegen=direct_x86_64_vex_evex_elf64 because direct in-memory REX/VEX/EVEX encoding + ET_EXEC/ET_REL ELF64 emission achieves <3ms edit-to-binary; else ~85ms external cc/ld spawn
DECIDE assurance_standard=5way_native_diff_plus_pass_mutation_plus_lean4_conformance because RefEval(O0/O2/O3)==Native(Scalar/AVX2/AVX-512) differential testing, 1-mutation twins, live pass fault-injection, and Rust-Lean 142-cell conformance catch real miscompilations; else compile-only byte-pattern theater
DECIDE primary_bench_cpu=sansha_165_zen4_avx512_plus_sansha_55_epyc64_avx2 because dual-host silicon execution validates both EVEX AVX-512 and VEX AVX2 with perf stat X-Ray and one unified per-column medal Grand Table; else single-host or non-executing checks
DECIDE v03_general_purpose_surface=rodata_subslice_import_sroa_payload_generics_os_syscalls because general-purpose systems/CLI/compiler development requires byte-strings, sub-slices, multi-file imports, payload enums, monomorphized generics, and freestanding OS I/O without sacrificing <3ms safety proofs; else micro-kernel-only toy language
DECIDE self_hosting_bootstrap=3stage_bitexact_fixedpoint_rsn_compiler because compiling bootstrap/raisin_self in .rsn across Stage-0(Rust)->Stage-1(.rsn)->Stage-2(.rsn)==Stage-3(.rsn) proves real language completeness and eliminates hidden host-compiler crutches; else unverifiable self-hosting claims
DECIDE sota_perf_envelope=linear_scan_regalloc_plus_dense_compile_plus_b1_to_b10 because eliminating 22%-32% loop-body stack spills, hoisting 64-bit consts/broadcasts, 4-way CRC folding, and zero-HashMap parallel compile close every gap against rustc/gcc -O3 (B1-B10) and AnTT/Lean; else leaving B6/B5 behind gcc/rustc
DECIDE v04_hygiene_inout_tui_patterns=module_scoped_symbols_general_inout_tui_syscalls_and_impl_generics because real external .rsn programs (interactive TUI/games, multi-module apps, builders/FSMs/Result-Option) require cross-module const/fn/struct/enum hygiene, CWD-independent --stdlib discovery, true scalar/enum/field inout write-back with prover/opt invalidation, strict nonzero @test failure, freestanding clock_gettime/nanosleep/ppoll/ioctl syscalls, and zero-cost impl methods + generic Option/Result + loop/or-patterns; else silent miscompiles and toy single-file ergonomics
DECIDE v09_issue_refactor_hardening=short_circuit_cfg_strict_const_orthogonal_isa_avx2_4block_rfc8489_20b_stun_and_prover_contracts because community issues #6-#18 expose critical soundness (eager &&/||, unchecked const, missing-main ET_EXEC), portability (Avx512-coupled SHA-NI SIGILL, AVX2 scalar ChaCha20), interop (20B Chromium STUN rejected), and prover/DX gaps (contract folding, callee ensures, monotone a*w+b, RefEval depth 64, v0.4 cache salt, trap diagnostics) locked via 1-round Carbon Grill (docs/grills/carbon_grill_v09_refactor.md)
DECIDE v010_minimalist_core=single_point_invariants_plus_six_pareto_cuts because 7 single-point invariants seal all 24 live-verified P0 soundness/codegen/ABI/frontend bugs and 6 minimalist compiler cuts (0 new MirType, 0 regalloc rewrite) deliver 5x-15x large-module compile speedups, universal STLF-free prologues, MulHiU64 constant div/rem, natural-loop LICM, memory-operand bounds checks, and u64-bitmask byte-SIMD/ctz/prefetch without LLVM/13-GPR/io_uring complexity
DECIDE v011_blas_and_ac_occam=jedec_contiguous_blas_simd_regalloc_f64_cpuid_dwarf_plus_20_issues because unifying all 6 P0 fixes (#47/#43/#32/#48/#37/#46), 13 Prover/Contract P1s (#23/#26/#27/#29/#30/#31/#33/#34/#35/#36/#40/#41/#42/#44), #7 runtime --cpu dispatch, #9 minimal DWARF .debug_line, YMM/ZMM vector regalloc, and f64 SIMD parity directly powers a complete JEDEC-aware OpenBLAS/MKL/cuBLAS superset + 1:1 NumPy/SciPy/Pandas pure-.rsn stack while cleanly keeping strictly non-BLAS work (#7 AES-NI, #8 [T;N]/threads, #9 ET_DYN, #24 ARM64, #25 daemon syscalls, #39) OPEN
DECIDE zenpi_branch_occam_shared_mem=extent_pool_freeze_arena_plus_11_of_13_honest_closure_carbon_locked because locking all 19 Carbon audit findings (read-only formal/Specs/Contracts/V20_22Contracts.lean + shared slab_abi_v1.tsv, 1-pivot FM DBM splice, finite slice_len_intervals, MirType::Array runtime+SoA, non-stack-promoted ArenaFreeze with F02 sibling-alias check and 0 SYS_mseal, complete #25 UDP GSO/GRO + rt_sigprocmask + recvmsg_scm_rights, complete #7 AES-NI + 4-block VAES + 16B-key TLS 1.3 + tls13_seal_gather + SPKI pins + post-fork FD/entropy isolation) honestly closes 11/13 issues while delivering Lean-4-certified raisin_slab_kernel.o FFI and freestanding Zygote raisin-pi (<=450 KiB PSS) on branch zenpi leaving main untouched and #9/#24 cleanly deferred
DECIDE arm64_mikrotik_128mb_flash_and_apple_macho=promote_issue_24_wave24_leaf_arm_with_rule_of_two_platform because MikroTik ARM64 routers only carry 128 MB on-board flash where a 4.5 MB Rust binary plus rootfs/dirty RSS is prohibitive; adding isolated leaf blueprint arm (targets/arm64_backend/, zero x86<->arm imports, reusing promoted platform/raisin_core/src/codegen_common.rs) delivers a <=256 KiB (target <=192 KiB, >=18x smaller) freestanding ARMv8.0-A LL/SC static aarch64 ELF64 raisin-pi + <=512 KiB FROM-scratch RouterOS container tar AND native Apple Silicon Mach-O raisin_slab_kernel_arm64.o FFI, honestly closing 12/13 open issues (leaving only #9 ET_DYN deferred)
DECIDE v15_occam_blood_learn_refactor=keep_mir_zero_llvm_and_extract_pareto_1pct_from_blood_792k_after_3round_carbon_grill because 1:1 primary-source audit of anomalyco/blood (0349e79, 792,060 LOC backend+linker: 50.9% tests, 145K C11/LLVM-IR parity, 62K dynamic system linker, 30K dual RA+TPDE) proves Raisin should keep its 73.7K zero-crate compiler + Lean 4.29 soundness moat, cut Pillar G (own_lite/view/5-effects = 0 LOC) and already-shipped #9 .symtab/x86 FoldPlan, and extract only the high-ROI ~5.3K-LOC Occam core (wrap-safe #59 SubRel + native f32/f64 4-corner #58 PrvFpBound + #57 random ensures, non-SSA bitset verify_mir + single-def GVN + kill-safe local DSE + ConstFloat, Rule-of-Two check_alloc + vaddr/A64-x18 verify_emitted, ARM64 d8..d15 FP RA + neon_crypto v8..v10 fix + value-inout slot fix + 16B NEON 4s/2d + native raisin-arm64 test --diff, 8-field TestConeSpec + 8*(N+1)-byte sentinel batched @test, exhaustive U8/I32/I64/FP rewrite oracle + non-SSA pass-diff fuzzer + Lean 4.29 V26OccamSoundness) under b3ehive v3.5.1 with standalone Local Harbor 1.0
```

## Checklist

- [x] [M-001] Freeze Unified `.rsn` Grammar & Zero-Python Toolchain Specification (`docs/LANGUAGE_SPEC.md`), Pin Engineering Canon (`canon/manifest.tsv`), Archive Joint Test-Completeness Grill Baseline (`docs/grills/grill_test_completeness_63a.md`), and Enforce Specification Gate
  - layer: L0
  - depends_on: []
  - owned_paths: canon/manifest.tsv, docs/LANGUAGE_SPEC.md, docs/grills/grill_test_completeness_63a.md, verify/gates/M-001.sh
  - oracle: verify/gates/M-001.sh
  - tier: T1
  - budget: loc<1500
  - est_loc: 540
  - estimate_basis: docs/LANGUAGE_SPEC.md unified .rsn systems+theorem+@test spec (~260 LOC) + grill_test_completeness_63a.md (~210 LOC) + canon/manifest.tsv (8 LOC) + verify/gates/M-001.sh (~60 LOC)
  - canon: [C-LEARN-ELF, C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [M-002] Wave-1 Dual-Host Differential, Conformance & Zero-P0/P1 Closure (`50.165` AVX-512 + `50.55` AVX2): Execute Full `.rsn` Standard & Twin Corpus via `raisin test --diff` Across `O0`/`O2`/`O3` & `Scalar`/`AVX2`/`AVX-512` (Closing `P0-01`..`P0-04` and `P1-01`..`P1-08`), Verify `raisin-verify coverage --self-test` & `raisin-verify conformance` (142 Cells + DBM/BitVec/TT Parity), and Record Signed Dual-Host Differential Receipts
  - layer: L5
  - depends_on: [x86#X86-003, ver#VER-003]
  - owned_paths: verify/waves/wave1_diff_50165.json, verify/waves/wave1_diff_5055.json, verify/waves/wave1_conformance.json, verify/gates/M-002.sh
  - oracle: verify/gates/M-002.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1150
  - estimate_basis: dual-host 5-way differential JSON receipts (~420 x 2 LOC) + 142-cell/DBM/BitVec/TT Rust-Lean conformance receipt (~230 LOC) + verify/gates/M-002.sh (~80 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE, C-LEARN-OPT]

- [x] [M-003] Wave-2 Zero-Python Silicon Roofline, Live Pass-Mutation Kill & Public Release Closure: Execute Fresh Dual-Host `.rsn` Workloads `B1`–`B7` + Live Anthropic `AnTT` via Native `raisin bench`, Verify 0 Surviving Mutants in `raisin-verify mutate`, Render Verified Single Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table via Native `raisin table --verify`, Enforce `0` `.py` Files & `0` External Crates Across Entire Repo, and Update `README.md`
  - layer: L7
  - depends_on: [x86#X86-004, ver#VER-004]
  - owned_paths: verify/bench_r4_50_165.json, verify/bench_r4_50_55.json, verify/rattle_antt_50_165.json, verify/GRAND_TABLE.md, verify/waves/wave2_xray.md, README.md, verify/gates/M-003.sh
  - oracle: verify/gates/M-003.sh
  - tier: T3
  - budget: loc<2600
  - est_loc: 1480
  - estimate_basis: fresh dual-host + AnTT native benchmark JSONs (~680 LOC) + verified unified 14-col medal GRAND_TABLE.md (~180 LOC) + perf stat/objdump X-Ray (~260 LOC) + README.md (~280 LOC) + zero-.py/zero-crate gate M-003.sh (~80 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-004] Wave-3 Dual-Host SOTA Roofline (`B1`–`B10`), 3-Stage Self-Hosting Fixed-Point (`sha256(stage2) == sha256(stage3)` + ≥3 Unseen External `.rsn` Parity), Extended Lean 4.29 Certification & `MITNC-1.0` Public Release (`50.165` AVX-512 + `50.55` AVX2): Verify Full v0.3 `.rsn` Corpus Across `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)`, Record Dual-Host 3-Stage Bootstrap Receipts, Execute Fresh Dual-Host `raisin bench` (`B1`–`B10` + Live `AnTT` + `rustc -O3` + `gcc -O3` + `libdeflate` + `Lean 4.29`), Render & Lint `verify/GRAND_TABLE_V03.md` (Preserving Frozen `verify/GRAND_TABLE.md` for `M-003.sh`), Capture Extended Lean Coverage + Conformance + ≥48/48 Live Pass-Mutation Receipts, Update `README.md` & `docs/GUIDE.md`, Enforce `0` `.py` / `0` Crates / `0` `sorry`, and Certify `20/20` `b3ehive` + `b3elean` Stack
  - layer: L11
  - depends_on: [M-003, x86#X86-006, ver#VER-005]
  - owned_paths: verify/waves/wave3_diff_50165.json, verify/waves/wave3_diff_5055.json, verify/waves/wave3_bootstrap_50165.json, verify/waves/wave3_bootstrap_5055.json, verify/waves/wave3_conformance.json, verify/bench_v03_50_165.json, verify/bench_v03_50_55.json, verify/GRAND_TABLE_V03.md, verify/waves/wave3_xray.md, verify/waves/wave3_formal_score.json, README.md, docs/GUIDE.md, verify/gates/M-004.sh
  - oracle: verify/gates/M-004.sh
  - tier: T3
  - budget: loc<3800
  - est_loc: 2850
  - estimate_basis: dual-host v0.3 diff/bootstrap/bench JSON receipts (~1,620 LOC) + verified unified GRAND_TABLE_V03.md & wave3 X-Ray/formal score (~580 LOC) + updated README.md & docs/GUIDE.md (~550 LOC) + zero-.py/zero-crate/20-gate M-004.sh (~100 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-005] Wave-4 Issue Closure (`#1`–`#5`), Language Hygiene & Design-Pattern Coverage Release (`v0.4`, Dual-Host `50.165` AVX-512 + `50.55` AVX2): Verify Full `v0.4` `.rsn` Corpus Across `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` (Including All 14 Classic & Systems Design Patterns in `examples/06_design_patterns_and_tui.rsn` + `stdlib/{option,result,ringbuf,os}.rsn`), Execute Live Linux Silicon Checks for Issues `#1`–`#5` (Real `clock_gettime`/`nanosleep`/`ppoll+read`/`ioctl`, Native `inout` Scalar/Enum/Field Write-Back, Nonzero `@test` Failure, Cross-Module `const`/`fn`/`struct`/`enum` Shadowing, Out-of-Repo `/tmp` `stdlib::` Resolution & `--stdlib`), Record Wave-4 Conformance & Formal Score Receipts, Refresh `README.md` (Passing `raisin table --lint-file`) & `docs/GUIDE.md`, Preserve `M-004.sh` 100% Green, and Certify `24/24` `b3ehive` + `b3elean` Stack
  - layer: L14
  - depends_on: [M-004, x86#X86-007, ver#VER-006]
  - owned_paths: verify/waves/wave4_diff_50165.json, verify/waves/wave4_diff_5055.json, verify/waves/wave4_issues_50165.json, verify/waves/wave4_issues_5055.json, verify/waves/wave4_conformance.json, verify/waves/wave4_formal_score.json, README.md, docs/GUIDE.md, verify/gates/M-005.sh
  - oracle: verify/gates/M-005.sh
  - tier: T3
  - budget: loc<2800
  - est_loc: 1650
  - estimate_basis: dual-host v0.4 diff/issues/conformance/formal JSON receipts (~980 LOC) + README.md & docs/GUIDE.md v0.4 updates (~560 LOC) + zero-.py/zero-crate/24-gate M-005.sh (~110 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-006] Wave-5 `v0.5` Native Bare-Metal RPC & Networking Silicon Closure (`50.55` AVX2 + `50.165` Zen 4 AVX-512 + `50.249` Zen 5 AVX-512): Verify Full `v0.5` `.rsn` Corpus Across `RefEval` == Native x86-64 ELF64 (Including Real Kernel `sendmmsg`/`recvmmsg`/`SO_REUSEPORT`/`fork`/`wait4` Loopback & LAN Parity, Hardware `ROL`/`ROR` Disasm Audit, RFC CRC-16/SipHash-2-4/BLAKE3-256 Vector Parity), Record Multi-Host Silicon Receipts & `verify/GRAND_TABLE_V05.md` (`raisin table --lint-file`), Preserve `M-005.sh` 100% Untouched & Green (`0` `.py`, `0` Crates, `0` `sorry`), and Certify `28/28` `b3ehive` + `b3elean` Stack
  - layer: L17
  - depends_on: [M-005, x86#X86-008, ver#VER-007]
  - owned_paths: verify/waves/wave5_v05_50165.json, verify/waves/wave5_v05_5055.json, verify/waves/wave5_v05_50249.json, verify/waves/wave5_conformance.json, verify/GRAND_TABLE_V05.md, README.md, docs/GUIDE.md, verify/gates/M-006.sh
  - oracle: verify/gates/M-006.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 1150
  - estimate_basis: 3-host v0.5 silicon & conformance JSON receipts (~520 LOC) + verified unified medal GRAND_TABLE_V05.md (~180 LOC) + README.md/GUIDE.md v0.5 updates (~330 LOC) + zero-.py/28-gate M-006.sh (~120 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-007] Wave-6 `v0.6` Certified `A1 + A3` Promotion (`Opt-1` MIR Inlining + Register-Resident BLAKE3/SipHash + `Opt-3` Fast Prover, Excluding `Opt-2` `io_uring`) Silicon & Formal Closure (`50.249` Zen 5 AVX-512): Record Verified Zen 5 `50.249` Ablation Receipt (`verify/waves/wave6_v06_50249.json`: SipHash `36.26–40.82 M/s` `4.02×–4.38×`, BLAKE3 `4.25–4.29 M/s` `3.24×–10.69×`, `prove_ms 6.13–8.0 ms` `3.51×–18.6×`, `compile_ms 31.5 ms`, `96 KiB` static binary, `V06Soundness` theorems, `70/70` live pass mutants), Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V06.md` & `README.md` (`raisin table --lint-file`), Preserve `M-005.sh`/`M-006.sh`/`VER-007.sh`/`coverage_obligations.json` 100% Untouched & Green (`0` `.py`, `0` Crates, `0` `sorry`), and Certify `31/31` `b3ehive` + `b3elean` Stack
  - layer: L20
  - depends_on: [M-006, ver#VER-008]
  - owned_paths: verify/waves/wave6_v06_50249.json, verify/GRAND_TABLE_V06.md, README.md, verify/gates/M-007.sh
  - oracle: verify/gates/M-007.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 950
  - estimate_basis: wave6_v06_50249.json Zen 5 ablation & formal receipt (~240 LOC) + verified unified per-column medal GRAND_TABLE_V06.md (~180 LOC) + README.md v0.6 highlights (~420 LOC) + zero-.py/31-gate M-007.sh (~110 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-011] Wave-10 `v0.9` Community Issue Refactor & Hardening Closure (`#6`–`#21`, Carbon-Locked `docs/V09_REFACTOR_BLUEPRINT.md`): Execute Full v0.9 Platform, x86-64 ISA/AVX2/CLI, and Lean 4.29 Formal Verification Stack (`plt#PLT-011` + `x86#X86-011` + `ver#VER-011`), Record Verified Verification & Benchmark Receipt (`verify/waves/wave10_v09_multi_host.json`), Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V09.md` (`raisin table --lint-file`), Update `docs/GUIDE.md` & `README.md`, Preserve `M-001.sh`–`M-010.sh` / `VER-007.sh`–`VER-010.sh` / `formal/coverage_obligations.json` Untouched & Green (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`), and Certify Full `b3ehive` Stack
  - layer: L23
  - depends_on: [M-007, x86#X86-011, ver#VER-011]
  - owned_paths: verify/waves/wave10_v09_multi_host.json, verify/GRAND_TABLE_V09.md, docs/GUIDE.md, README.md, verify/gates/M-011.sh
  - oracle: verify/gates/M-011.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 1050
  - estimate_basis: wave10_v09_multi_host.json verification/silicon receipt (~240 LOC) + verified unified per-column medal GRAND_TABLE_V09.md (~180 LOC) + docs/GUIDE.md & README.md v0.9 updates (~490 LOC) + M-011.sh gate chaining M-010/M-009 & b3ehive stack validation (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-012] Wave-11 `v0.10` Minimalist High-Leverage Hardening & Pareto Performance Closure (`docs/V010_MINIMALIST_BLUEPRINT.md`): Execute Full v0.10 Minimalist Stack (`plt#PLT-012` + `x86#X86-012` + `ver#VER-012`), Run Live Zen 4 Silicon OFAT Ablation & Parity Verification (`95.169.166.5`: `raisin_lean`/`webrtc_stun` compile speedup, STLF-free prologue, `MulHiU64` constant div/rem, natural-loop LICM, `eq_mask_u8`/`ctz64`/`prefetch_r0` separate-track benchmarks, `0`-byte parity across `Scalar`/`AVX2`/`AVX-512` == `RefEval`), Record `verify/waves/wave11_v010_silicon.json`, Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V010.md` & `README.md` (`raisin table --lint-file`), Preserve `M-001.sh`–`M-011.sh` / `VER-007.sh`–`VER-011.sh` / `formal/coverage_obligations.json` Untouched & Green (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`), and Certify Full `b3ehive` Stack
  - layer: L26
  - depends_on: [M-011, x86#X86-012, ver#VER-012]
  - owned_paths: verify/waves/wave11_v010_silicon.json, verify/GRAND_TABLE_V010.md, README.md, docs/GUIDE.md, verify/gates/M-012.sh
  - oracle: verify/gates/M-012.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 920
  - estimate_basis: wave11_v010_silicon.json OFAT silicon receipt (~220 LOC) + verified unified per-column medal GRAND_TABLE_V010.md (~160 LOC) + README.md & docs/GUIDE.md v0.10 updates (~420 LOC) + M-012.sh chaining PLT-012/X86-012/VER-012/M-011 & b3ehive validate (~120 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-013] Wave-12 `v0.11` Complete JEDEC-Aware BLAS (OpenBLAS/MKL/cuBLAS Superset), 1:1 NumPy/SciPy/Pandas Ergonomics, YMM/ZMM Vector Regalloc, Runtime `--cpu dispatch`, DWARF `.debug_line` & A+C 20-Issue Closure (`docs/V011_BLAS_BLUEPRINT.md`, `docs/learn/blas_numpy_scipy_pandas_jedec_1to1.md`): Execute Full v0.11 Stack (`plt#PLT-013` + `x86#X86-013` + `ver#VER-013`), Run Differential & Numerical Benchmark Suite (BLAS L1/L2/L3 `SGEMM`/`DGEMM`/Strided-Batched/Packed/Bias+Act, Contiguous Broadcast & JEDEC Skew-Stride Packing, SciPy `linalg` LU/Cholesky/QR/TRSM, Pandas/Polars Columnar Filter+GroupBy, `0`-Error Parity Across `RefEval` & `Scalar`/`AVX2`/`AVX-512`/`Dispatch`), Record `verify/waves/wave12_v011_blas.json`, Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V011.md` & `README.md` (`raisin table --lint-file`), Update `docs/GUIDE.md`, Preserve `M-001.sh`–`M-012.sh` / `VER-007.sh`–`VER-012.sh` / `formal/coverage_obligations.json` Untouched & Green (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`), and Certify Full `b3ehive` Stack
  - layer: L29
  - depends_on: [M-012, x86#X86-013, ver#VER-013]
  - owned_paths: verify/waves/wave12_v011_blas.json, verify/GRAND_TABLE_V011.md, README.md, docs/GUIDE.md, verify/gates/M-013.sh
  - oracle: verify/gates/M-013.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 960
  - estimate_basis: wave12_v011_blas.json verification & benchmark receipt (~240 LOC) + verified unified per-column medal GRAND_TABLE_V011.md (~180 LOC) + README.md & docs/GUIDE.md v0.11 BLAS/NumPy/SciPy/Pandas/FFI updates (~420 LOC) + M-013.sh chaining PLT-013/X86-013/VER-013/M-012 & b3ehive validate (~120 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-014] Wave-13 `v0.12` Complete 4-Prefix Netlib BLAS (`S`/`D`/`C`/`Z`), Full C99 `libm`, `#39` 64B-Aligned `.rodata` Const Numeric Slices & Blocked L3 (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.12 Stack (`plt#PLT-014` + `x86#X86-014` + `ver#VER-014`), Close `#39` (`const T: Slice<f32|f64|u64|...> = [...]` in 64B-aligned `.rodata`), Run Out-of-Tree Netlib CBLAS/OpenBLAS & C99 `libm` Differential Parity Audit (`0` Failures Across `S`/`D`/`C`/`Z` L1/L2/L3 + Banded/Packed + Full `math`), Record `verify/waves/wave13_v012_blas_complete.json`, Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V012.md` & `README.md`, Preserve `M-001.sh`–`M-013.sh` / `VER-007.sh`–`VER-013.sh` / `formal/coverage_obligations.json` Untouched & Green (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`), and Certify Full `b3ehive` Stack
  - layer: L32
  - depends_on: [M-013, x86#X86-014, ver#VER-014]
  - owned_paths: verify/waves/wave13_v012_blas_complete.json, verify/GRAND_TABLE_V012.md, README.md, docs/GUIDE.md, verify/gates/M-014.sh
  - oracle: verify/gates/M-014.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 880
  - estimate_basis: wave13_v012_blas_complete.json receipt (~220 LOC) + verified unified GRAND_TABLE_V012.md (~160 LOC) + README.md & docs/GUIDE.md v0.12 updates (~360 LOC) + M-014.sh chaining PLT-014/X86-014/VER-014/M-013 (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-015] Wave-14 `v0.13` Multi-Core Parallel BLAS (`#8` Native Atomics + Freestanding Linux `SYS_clone`/`SYS_futex` Threads + `stdlib::sync`/`stdlib::parallel`) & Low-Precision AI-GEMM (`f16`/`bf16`/`i8` + `gemm_batched`) (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.13 Stack (`plt#PLT-015` + `x86#X86-015` + `ver#VER-015`), Deliver `#8` Atomics (`lock xadd`/`lock cmpxchg`/`mfence`) & Freestanding Linux Threads (`SYS_clone`/`SYS_futex`/`SYS_exit`), Arena-Isolated `stdlib::sync`/`stdlib::parallel` + Multi-Core Parallel BLIS Tiling + Low-Precision `stdlib::blas_ai` (`f16`/`bf16`/`i8` GEMM + `gemm_batched`/`gemm_ex`), Run Out-of-Tree NumPy `f16`/`bf16`/`i8`/Batched Parity (`0` Failures), Record `verify/waves/wave14_v013_parallel_ai_gemm.json`, Render & Lint Unified Per-Column Medal `verify/GRAND_TABLE_V013.md` & `README.md`, and Certify Full `b3ehive` Stack
  - layer: L35
  - depends_on: [M-014, x86#X86-015, ver#VER-015]
  - owned_paths: verify/waves/wave14_v013_parallel_ai_gemm.json, verify/GRAND_TABLE_V013.md, README.md, verify/gates/M-015.sh
  - oracle: verify/gates/M-015.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 720
  - estimate_basis: wave14_v013_parallel_ai_gemm.json (~180 LOC) + GRAND_TABLE_V013.md (~140 LOC) + README.md update (~260 LOC) + M-015.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-016] Wave-15 `v0.14` Complete Core LAPACK (`stdlib::linalg_factor`, `stdlib::linalg_svd`, `stdlib::linalg_eig`, `stdlib::linalg_high`) (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.14 Stack (`plt#PLT-016` + `x86#X86-016` + `ver#VER-016`), Deliver Complete Pure-`.rsn` Core LAPACK (Blocked LU/Cholesky/LDLT/WY-QR/Column-Pivoted QR, Golub-Kahan Bidiagonal + Implicit QR SVD `gesvd`/`gesdd`, Symmetric Tridiagonal QR/Jacobi Eigen `syevd`/`sygv`, General Hessenberg + Francis Double-Shift QR Schur `gehrd`/`hseqr`/`geev`, `lstsq`/`pinv`/`cond`/`matrix_rank`/`null_space`/`orth`, Matrix Functions `expm` Padé-13/`logm`/`sqrtm`, Banded & Tridiagonal `gbsv`/`gtsv`/`ptsv`), Verify `< 1e-11` Residual & Orthogonality Parity Against `scipy.linalg` / LAPACK 3.12 (`0` Failures), Record `verify/waves/wave15_v014_core_lapack.json`, Render & Lint `verify/GRAND_TABLE_V014.md` & `README.md`, and Certify `b3ehive` Stack
  - layer: L38
  - depends_on: [M-015, x86#X86-016, ver#VER-016]
  - owned_paths: verify/waves/wave15_v014_core_lapack.json, verify/GRAND_TABLE_V014.md, README.md, verify/gates/M-016.sh
  - oracle: verify/gates/M-016.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: wave15_v014_core_lapack.json (~160 LOC) + GRAND_TABLE_V014.md (~140 LOC) + README.md update (~240 LOC) + M-016.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-017] Wave-16 `v0.15` True N-D NumPy Tensor Engine (`stdlib::ndarray_nd`, `stdlib::ndarray_ops`) (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.15 Stack (`plt#PLT-017` + `x86#X86-017` + `ver#VER-017`), Deliver General N-D `NdMeta` (`ndim <= 8`, Arbitrary `shape`/`strides`, General NumPy Broadcasting, Zero-Copy Views/Permutes/Slicing), Multi-DType Support (`f64`/`f32`/`i64`/`u64`/`bool`/`c64`), `concatenate`/`stack`/`split`/`tile`/`repeat`/`pad`/`roll`/`flip`/`rot90`, BLAS-Backed Batched `matmul`/`tensordot`/`einsum`/`kron`/`outer`/`cross`, `nan*` Reductions & `median`/`percentile`/`quantile`, `unique`/`searchsorted`/`isin`/`bincount`/`histogram`/`interp`/`convolve`/`correlate`/`diff`/`gradient`/`trapezoid`, Verify `< 1e-12` Parity Against NumPy 2.0.2 Across 1D–5D Tensors (`0` Failures), Record `verify/waves/wave16_v015_nd_numpy.json`, Render & Lint `verify/GRAND_TABLE_V015.md` & `README.md`, and Certify `b3ehive` Stack
  - layer: L41
  - depends_on: [M-016, x86#X86-017, ver#VER-017]
  - owned_paths: verify/waves/wave16_v015_nd_numpy.json, verify/GRAND_TABLE_V015.md, README.md, verify/gates/M-017.sh
  - oracle: verify/gates/M-017.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: wave16_v015_nd_numpy.json (~160 LOC) + GRAND_TABLE_V015.md (~140 LOC) + README.md update (~240 LOC) + M-017.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-018] Wave-17 `v0.16` `stdlib::fft`, `stdlib::sparse` & `stdlib::random` (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.16 Stack (`plt#PLT-018` + `x86#X86-018` + `ver#VER-018`), Deliver Mixed-Radix/Bluestein 1D/2D `fft`/`ifft`/`rfft`/`irfft`/`dct`/`idct`/`dst`/`idst`/`fftfreq`/`fftshift`, Sparse `CSR`/`CSC`/`COO` + `spmv`/`spmm`/`add`/`ilu0` + Krylov `cg`/`pcg`/`bicgstab`/`gmres`/`minres`, and Reproducible `SplitMix64`/`Pcg64`/`Xoshiro256++`/`Philox4x32` + 16 Statistical Samplers (`normal`/`gamma`/`beta`/`poisson`/`multivariate_normal`/etc.), Verify `< 1e-11` Parity Against `scipy.fft`/`scipy.sparse` & Exact Statistical/Stream Parity Against `numpy.random` (`0` Failures), Record `verify/waves/wave17_v016_fft_sparse_random.json`, Render & Lint `verify/GRAND_TABLE_V016.md` & `README.md`, and Certify `b3ehive` Stack
  - layer: L44
  - depends_on: [M-017, x86#X86-018, ver#VER-018]
  - owned_paths: verify/waves/wave17_v016_fft_sparse_random.json, verify/GRAND_TABLE_V016.md, README.md, verify/gates/M-018.sh
  - oracle: verify/gates/M-018.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: wave17_v016_fft_sparse_random.json (~160 LOC) + GRAND_TABLE_V016.md (~140 LOC) + README.md update (~240 LOC) + M-018.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-019] Wave-18 `v0.17` `stdlib::special` & `stdlib::stats` (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.17 Stack (`plt#PLT-019` + `x86#X86-019` + `ver#VER-019`), Deliver Pure-`.rsn` `stdlib::special` (`erf`/`erfc`/`erfcx`/`erfinv`/`erfcinv`/`ndtr`/`ndtri`, Lanczos `.rodata` `gamma`/`gammaln`/`digamma`/`trigamma`/`gammainc`/`gammaincc`/`gammaincinv`/`beta`/`betaln`/`betainc`/`betaincinv`/`binom`, Bessel `j0`/`j1`/`jn`/`y0`/`y1`/`i0`/`i1`/`k0`/`k1`, `airy_ai`, AGM `ellipk`/`ellipe`, orthogonal polys `chebyt`/`legendre`/`hermite`/`laguerre`, `lambertw`, `zeta`, `exp1`/`expi`/`sici`, `expit`/`logit`/`logsumexp`/`softmax`/`entr`/`rel_entr`/`kl_div`) and `stdlib::stats` (18 distributions × `{pdf/pmf,logpdf,cdf,sf,ppf,mean,var}`, `skew`/`kurtosis`/`zscore`/`iqr`/`sem`/`rankdata`/`pearsonr`/`spearmanr`/`kendalltau`/`linregress`/`gaussian_kde`, and 10 hypothesis tests `ttest_1samp`/`ttest_ind`/`ttest_rel`/`mannwhitneyu`/`wilcoxon`/`ks_1samp`/`ks_2samp`/`chisquare_gof`/`f_oneway`/`kruskal`), Verify `< 1e-10` Parity Against `scipy.special` & `scipy.stats` (`0` Failures), Record `verify/waves/wave18_v017_special_stats.json`, Render & Lint `verify/GRAND_TABLE_V017.md` & `README.md`, and Certify `b3ehive` Stack
  - layer: L47
  - depends_on: [M-018, x86#X86-019, ver#VER-019]
  - owned_paths: verify/waves/wave18_v017_special_stats.json, verify/GRAND_TABLE_V017.md, README.md, verify/gates/M-019.sh
  - oracle: verify/gates/M-019.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: wave18_v017_special_stats.json (~160 LOC) + GRAND_TABLE_V017.md (~140 LOC) + README.md update (~240 LOC) + M-019.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-020] Wave-19 `v0.18` `stdlib::{optimize,integrate,interpolate,signal,spatial}` (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Full v0.18 Stack (`plt#PLT-020` + `x86#X86-020` + `ver#VER-020`), Deliver Pure-`.rsn` `stdlib::optimize` (`bisect`/`brentq`/`ridder`/`newton`, `minimize_scalar`, `nelder_mead`/`bfgs`/`l_bfgs`, `least_squares_lm`, Revised Simplex `linprog`, exact Hungarian `linear_sum_assignment`), `stdlib::integrate` (`#39` `.rodata` GK15 adaptive `quad`, `simpson`/`romb`/`cumulative_trapezoid`, `RK23`/`RK45` Dormand-Prince & stiff `BDF1`/`BDF2`), `stdlib::interpolate` (Natural/Clamped/Not-a-Knot `CubicSpline`, `PCHIP`, `Akima`, Cox–de Boor `BSpline`, 2D `bilinear_grid`, `RBF`), `stdlib::signal` (`fftconvolve`, 7 windows incl. Kaiser via `special::i0`, `firwin`/`lfilter`/`sosfilt`/`sosfiltfilt`/`butter_lowpass_sos`, `periodogram`/`welch`/`hilbert`/`detrend`/`find_peaks`/`savgol_filter`), and `stdlib::spatial` (BLAS `dgemm`-accelerated `cdist`/`pdist`, balanced `KDTree` k-NN & ball search, Andrew's 2D `convex_hull`, Bowyer-Watson `delaunay_2d`), Verify Parity Against `scipy.{optimize,integrate,interpolate,signal,spatial}` (`0` Failures), Record `verify/waves/wave19_v018_scipy_domains.json`, Render & Lint `verify/GRAND_TABLE_V018.md` & `README.md`, and Certify `b3ehive` Stack
  - layer: L50
  - depends_on: [M-019, x86#X86-020, ver#VER-020]
  - owned_paths: verify/waves/wave19_v018_scipy_domains.json, verify/GRAND_TABLE_V018.md, README.md, verify/gates/M-020.sh
  - oracle: verify/gates/M-020.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: wave19_v018_scipy_domains.json (~160 LOC) + GRAND_TABLE_V018.md (~140 LOC) + README.md update (~240 LOC) + M-020.sh (~140 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-021] Wave-20 `v1.0-sci` Industrial Pandas/Polars DataFrame v2 (`stdlib::dataframe_v2`), Zero-Copy SIMD I/O (`stdlib::io_table`: CSV/TSV/NDJSON/Arrow IPC) & Final Scientific Stack Grand Audit (`docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`): Execute Final v1.0-sci Stack (`plt#PLT-021` + `x86#X86-021` + `ver#VER-021`), Deliver Ring-0 Pure-`.rsn` Multi-Column Arrow-Validity `DataFrame` (Null Bitmaps, `fillna`/`ffill`/`bfill`/`dropna`, Relational Hash Joins `inner`/`left`/`right`/`outer`/`semi`/`anti`, Time-Series `join_asof`, Multi-Key Multi-Agg `groupby`, `pivot`/`melt`/`concat`/`drop_duplicates`, Multi-Key `sort_values`, `rolling`/`ewm`, Civil `DateTime64`, Vectorized `StrColV2` Ops) and `stdlib::io_table` (`simd::eq_mask_u8`+`bit::ctz64` SIMD CSV/TSV Parser & Writer, NDJSON Columnar Reader, Checksummed Binary Arrow IPC Frame Roundtrip), Verify `0` Failures Against Pandas 2.3.3 Differential Oracle, Record `verify/waves/wave20_v100_sci_dataframe_io.json`, Render & Lint Unified Per-Column Medal `verify/GRAND_TABLE_V100_SCI.md` & `README.md`, Audit All 8 Scientific Waves (`M-014`–`M-021`, `0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`), and Certify Complete `75/75` `b3ehive v3.3` Stack
  - layer: L53
  - depends_on: [M-020, x86#X86-021, ver#VER-021]
  - owned_paths: verify/waves/wave20_v100_sci_dataframe_io.json, verify/GRAND_TABLE_V100_SCI.md, README.md, verify/gates/M-021.sh
  - oracle: verify/gates/M-021.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 760
  - estimate_basis: wave20_v100_sci_dataframe_io.json (~180 LOC) + unified 8-wave GRAND_TABLE_V100_SCI.md (~180 LOC) + README.md v1.0-sci closure (~240 LOC) + M-021.sh final Grand Audit (~160 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-022] Freeze Read-Only Wave-21..23 Lean 4 Formal Contracts, Shared Cross-Repo `SlabABI v1` Golden Corpus & Carbon Audit Lock-In (`formal/Specs/Contracts/V20_22Contracts.lean`, `verify/conformance/slab_abi_v1.tsv`, `docs/grills/carbon_grill_v11_zenpi_shared_mem.md`): freeze read-only theorem signatures & operational machine contracts (`DbmGraph` pivot elimination, `ExtentFreezeMachine`, `SlabAbiV1`, `ProfileCascadeV1`, `LineageGcV1`, `AesGcmZygoteMachine`) strictly outside `VER-022..024` `owned_paths` so verification workers cannot weaken contracts; lock canonical `verify/conformance/slab_abi_v1.tsv` golden vectors consumed by BOTH `../zenpi` (`tests/slab_prefix_cache.rs`, `tests/v6_slab_interop.rs`) and `raisin` (`ConformanceRunner.lean`); run `verify_lean.py self-check` + `verify_lean.py stack` and enforce `0` `.py`, `0` crates, `SPDX` clean via `verify/gates/M-022.sh`
  - layer: L54
  - depends_on: [M-021]
  - owned_paths: docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md, docs/grills/carbon_grill_v11_zenpi_shared_mem.md, formal/Specs/Contracts/V20_22Contracts.lean, formal/lakefile.toml, verify/conformance/slab_abi_v1.tsv, verify/gates/M-022.sh
  - oracle: verify/gates/M-022.sh
  - tier: T1
  - budget: loc<1000
  - est_loc: 460
  - estimate_basis: V20_22Contracts.lean read-only contracts (~220) + slab_abi_v1.tsv golden vectors (~110) + carbon_grill & M-022.sh (~130)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-023] Wave-21 `v1.0.1` Prover Hardening, TLS ALPN & Full Zero-Alloc JSON Closure (`8/13` Open Issues Honestly Closed: `#52`, `#49`–`#51`, `#53`–`#56`; `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`): Execute Full Wave-21 Stack (`plt#PLT-022` + `x86#X86-022` + `ver#VER-022`), Verify All 8 Group-A Repros (`>= 32` 4-field structs via 1-pivot FM DBM splice, finite `slice_len_intervals` CFG meet, shift unsigned/width guard, ALPN + `EncryptedExtensions` check, 6 JSON readers + RFC-8259-escaping writers), Run External `leanchecker` + Live `ConformanceRunner` (`0` `--skip-lean`) + `verify_lean.py self-check` + `verify_lean.py stack`, Record `verify/waves/wave21_v101_issue_closure.json`, Update `docs/OPEN_ISSUES_SUMMARY.md`, Preserve `M-001.sh`–`M-022.sh` (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`)
  - layer: L57
  - depends_on: [x86#X86-022, ver#VER-022]
  - owned_paths: verify/waves/wave21_v101_issue_closure.json, docs/OPEN_ISSUES_SUMMARY.md, verify/gates/M-023.sh
  - oracle: verify/gates/M-023.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 420
  - estimate_basis: wave21_v101_issue_closure.json (~180) + OPEN_ISSUES_SUMMARY.md (~100) + M-023.sh incl. b3elean --cert (~140)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-024] Wave-22 `v1.1-mem` Complete `#8` `[T; N]`, Complete `#25` (incl. UDP GSO/GRO + `rt_sigprocmask` + `recvmsg_scm_rights`), `ExtentPool`/`ArenaFreeze` & `raisin_slab_kernel.o` FFI Closure (`10/13` Open Issues Honestly Closed): Execute Full Wave-22 Stack (`plt#PLT-023` + `plt#PLT-024` + `x86#X86-023` + `ver#VER-023`), Deliver Lean-4-Certified PIE `ET_REL` `raisin_slab_kernel.o` + `raisin_slab_kernel.h` (`<= 6` SysV GPRs/export) for `../zenpi#ZPM-012` FFI Linking, Verify Live Linux Multi-Process `smaps_rollup` PSS (`100%` Shared Prefix Page-Cache Hit at `<= 450 KiB` Marginal PSS/Proc), Shared `slab_abi_v1.tsv` Lean Conformance + `verify_lean.py self-check` + `verify_lean.py stack`, Record `verify/waves/wave22_v110_extent_ffi.json`, Update `docs/OPEN_ISSUES_SUMMARY.md`, and Preserve `M-001.sh`–`M-023.sh`
  - layer: L61
  - depends_on: [x86#X86-023, ver#VER-023]
  - owned_paths: verify/waves/wave22_v110_extent_ffi.json, docs/OPEN_ISSUES_SUMMARY.md, verify/gates/M-024.sh
  - oracle: verify/gates/M-024.sh
  - tier: T3
  - budget: loc<1400
  - est_loc: 480
  - estimate_basis: wave22_v110_extent_ffi.json multi-proc PSS + FFI parity receipt (~220) + OPEN_ISSUES_SUMMARY.md (~100) + M-024.sh incl. b3elean --cert (~160)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-025] Wave-23 `v1.2-pi` Complete `#7` (`AES-NI` + 4-Block `VAES` + `16B`-Key `TLS_AES_128_GCM_SHA256`), Freestanding x86-64 Zygote `raisin-pi`, Unified Medal Grand Table & Pre-ARM64 Checkpoint (`11/13` Open Issues Honestly Closed): Execute Full Wave-23 Stack (`plt#PLT-025` + `plt#PLT-026` + `x86#X86-024` + `ver#VER-024`), Render & Mechanically Lint Unified Per-Column Medal `verify/GRAND_TABLE_V120_PI.md` (`🏅 🥈 🥉`) Comparing `raisin-pi` vs `zenpi v6` vs `agy` (`1` Main `100 MiB` + `20` `/btw` + `50` Idle + `200`-Proc Zygote Fleet), Certify `verify_lean.py self-check` + `verify_lean.py stack`, Record `verify/waves/wave23_v120_raisin_pi.json`, Update `docs/OPEN_ISSUES_SUMMARY.md`, and Preserve `M-001.sh`–`M-024.sh` (`0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`)
  - layer: L65
  - depends_on: [x86#X86-024, ver#VER-024]
  - owned_paths: verify/waves/wave23_v120_raisin_pi.json, verify/GRAND_TABLE_V120_PI.md, docs/OPEN_ISSUES_SUMMARY.md, verify/gates/M-025.sh
  - oracle: verify/gates/M-025.sh
  - tier: T3
  - budget: loc<1600
  - est_loc: 680
  - estimate_basis: wave23_v120_raisin_pi.json silicon fleet benchmark (~240) + GRAND_TABLE_V120_PI.md (~180) + OPEN_ISSUES_SUMMARY.md (~100) + M-025.sh (~160)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-026] Freeze Wave-24 Read-Only ARM64 Formal Contracts & MikroTik 128 MB Flash / Apple Silicon Mach-O Canon (`formal/Specs/Contracts/V24Arm64Contracts.lean`, `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`): freeze read-only Lean 4 theorem signatures & ARM64 machine contracts (`Aapcs64CallFrame` SP-16B & `x18`-preservation, ARMv8.0-A baseline no-LSE LL/SC safety, `64 KiB` ELF `p_align` divisibility across `4K`/`16K`/`64K` pages + runtime `AT_PAGESZ` `ArenaFreeze`, `asm-generic` Linux `aarch64` syscall table, and `SlabABI v1` LE parity) strictly outside `VER-025` `owned_paths`; enforce `0` `.py`, `0` crates, `SPDX` clean, and `verify_lean.py self-check` + `verify_lean.py stack` via `verify/gates/M-026.sh`
  - layer: L66
  - depends_on: [M-025]
  - owned_paths: formal/Specs/Contracts/V24Arm64Contracts.lean, formal/lakefile.toml, docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md, verify/gates/M-026.sh
  - oracle: verify/gates/M-026.sh
  - tier: T1
  - budget: loc<800
  - est_loc: 340
  - estimate_basis: V24Arm64Contracts.lean (~190) + V11 addendum (~60) + M-026.sh (~90)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-027] Wave-24 `v1.3-arm64` MikroTik ARM64 (128 MB Flash `<= 256 KiB` Static ELF64 vs `4.5 MB` Rust) + Apple Silicon Mach-O Closure (`#24` Honestly Closed -> `12/13` Open Issues Closed!), Multi-Arch Medal Grand Table, Frozen `well-v1` Rubric Score & Final Safe-Merge Audit (`zenpi -> main`): Execute Full Wave-24 Stack (`plt#PLT-027` + `arm#ARM-001..003` + `ver#VER-025`), Verify MikroTik RouterOS `FROM scratch` Container Bundle (`<= 512 KiB`, `< 0.4%` of 128 MB flash) & Native Apple Silicon `raisin_slab_kernel_arm64.o` FFI Parity for `../zenpi#ZPM-012`, Render & Mechanically Lint Unified Multi-Arch Per-Column Medal `verify/GRAND_TABLE_V130_ARM64.md` (`🏅 🥈 🥉` comparing `raisin-pi arm64` vs `raisin-pi x86-64` vs `zenpi Rust 4.5 MB` vs `agy`), Score Against Frozen `../zenpi/verify/rubrics/v6_rubric.json` (`--expected-sha bac169ce01037d4ba83c5b1c995e3bb9aa62de59df421dc3605aed6e1795b452`, `21` criteria / `17` vetoes, `target >= 94.0`, `0` vetoes), Certify `verify_lean.py self-check` + `verify_lean.py stack`, Record `verify/waves/wave24_v130_arm64_mikrotik.json`, Update `README.md` & `docs/OPEN_ISSUES_SUMMARY.md` (ONLY `#9 ET_DYN` Deferred), and Pass Full Safe-Merge Audit (`M-001..027.sh`, `ARM-001..003.sh`, `VER-007..025.sh`, `0` `x86 <-> arm` Imports, `0` `.py`, `0` Crates, `0` `IoUring`, `0` `sorry`, `SPDX` Clean, `main` Untouched Until Explicit Merge)
  - layer: L70
  - depends_on: [arm#ARM-002, arm#ARM-003, ver#VER-025]
  - owned_paths: verify/waves/wave24_v130_arm64_mikrotik.json, verify/GRAND_TABLE_V130_ARM64.md, README.md, docs/OPEN_ISSUES_SUMMARY.md, verify/gates/M-027.sh
  - oracle: verify/gates/M-027.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 860
  - estimate_basis: wave24_v130_arm64_mikrotik.json flash/PSS/Mach-O receipt (~240) + GRAND_TABLE_V130_ARM64.md (~190) + README.md & OPEN_ISSUES_SUMMARY.md (~250) + M-027.sh final safe-merge & well-v1 rubric gate (~180)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-028] Freeze Wave-25 `v1.4-usage` Zero-Arena Pi-v3 Usage Ledger Canon, Read-Only Lean 4 Contract & Conformance Vectors (`docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md`, `formal/Specs/Contracts/V25UsageLedgerContracts.lean`, `verify/conformance/usage_ledger_pi_v3.tsv`): freeze exact `<= 5`-GPR C-ABI signatures (`raisin_usage_normalize` 2 GPRs, `raisin_usage_encode_turn` 5 GPRs, `raisin_usage_scan_jsonl` 3 GPRs using fixed `[u64; N]` arrays, zero `MirType::Struct`, zero `arena` blocks for `0 svc #0` Mach-O safety), exact Pi-v3 `cacheRead`+`cacheWrite` conservation law (eliminating Anthropic `cacheWrite` double-count), and shared TSV conformance vectors consumed by both `raisin` and `../zenpi#ZPP-024`; enforce `0` `.py`, `SPDX`, fresh Gantts, and `verify_lean.py stack` via `verify/gates/M-028.sh`
  - layer: L71
  - depends_on: [M-027]
  - owned_paths: blueprint_stack.json, docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md, formal/Specs/Contracts/V25UsageLedgerContracts.lean, verify/conformance/usage_ledger_pi_v3.tsv, verify/gates/M-028.sh
  - oracle: verify/gates/M-028.sh
  - tier: T1
  - budget: loc<700
  - est_loc: 340
  - estimate_basis: V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md (~80) + V25UsageLedgerContracts.lean (~115) + usage_ledger_pi_v3.tsv (~20) + blueprint_stack.json (~10) + M-028.sh (~115)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-029] Wave-25 `v1.4-usage` Multi-Arch Pi-v3 Usage Ledger Kernel Closure, Unified Medal Grand Table & Cross-Repo Parity (`verify/waves/wave25_v140_usage_ledger.json`, `verify/GRAND_TABLE_V140_USAGE.md`, `README.md`): verify `plt#PLT-028`, `x86#X86-025`, `arm#ARM-004`, and `ver#VER-026` all pass; confirm multi-arch `raisin_slab_kernel_{x86_64,linux_arm64,arm64}.o` + `raisin-pi-{x86_64,arm64}` (still `<= 256 KiB` / `<= 512 KiB` MikroTik tar) export and execute all 3 usage C-ABI functions with `0` `svc #0`, `0` `x18`, `0`-byte TSV/encode/scan parity, and Lean 4 `V25UsageLedgerSoundness` certified (`0` `sorry`); emit unified per-column medal `verify/GRAND_TABLE_V140_USAGE.md` comparing Raisin Native FFI vs Pure Rust vs Node/JS parser throughput & heap allocations; pass `verify/gates/M-029.sh`
  - layer: L73
  - depends_on: [x86#X86-025, arm#ARM-004, ver#VER-026]
  - owned_paths: verify/waves/wave25_v140_usage_ledger.json, verify/GRAND_TABLE_V140_USAGE.md, README.md, verify/gates/M-029.sh
  - oracle: verify/gates/M-029.sh
  - tier: T3
  - budget: loc<900
  - est_loc: 420
  - estimate_basis: wave25_v140_usage_ledger.json (~120) + GRAND_TABLE_V140_USAGE.md (~90) + README.md (~60) + M-029.sh (~150)
  - capability: raisin_v140_usage_ledger_pi_v3
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-030] Freeze Wave-26 `v1.5-occam` 1:1 Blood-Learn Refactor Architecture, 3-Round Carbon Grill Record, Read-Only Lean 4.29 Contracts (`V26OccamContracts.lean`) & Local Harbor Pin (`docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md`, `docs/grills/carbon_grill_v15_occam_3rounds.md`, `formal/Specs/Contracts/V26OccamContracts.lean`): freeze all 18 Carbon Round-1/2/3 P0/P1 invariants (wrap-safe `#59` `SubRel` vs runtime wrapped guard, native `f32`/`f64` 4-corner `#58` `PrvFpBound` + `#57` `stdlib/random.rsn`, non-SSA bitset `verify_mir` + single-def GVN + kill-safe local DSE + `ConstFloat`, Rule-of-Two `check_alloc` + vaddr/A64-`x18` `verify_emitted`, ARM64 `d8..d15` + `neon_crypto` `v8..v10` fix + value-`inout` slot fix + 16B NEON `4s`/`2d`, 8-field `TestConeSpec` + `8*(N+1)`-byte sentinel batched `@test`), verify `lake build V26OccamContracts && lake env leanchecker Specs.Contracts.V26OccamContracts`, `0` `.py`, `SPDX`, fresh Gantts, `b3ehive validate stack|boundaries`, `verify-lean stack`, and standalone Local Harbor (`B3_HARBOR=on`, `--storage local`) via `verify/gates/M-030.sh`
  - layer: L74
  - depends_on: [M-029]
  - owned_paths: blueprint_stack.json, docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md, docs/grills/carbon_grill_v15_occam_3rounds.md, formal/Specs/Contracts/V26OccamContracts.lean, formal/lakefile.toml, verify/gates/M-030.sh
  - oracle: verify/gates/M-030.sh
  - tier: T1
  - budget: loc<1200
  - est_loc: 780
  - estimate_basis: V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md (~210) + carbon_grill_v15_occam_3rounds.md (~190) + V26OccamContracts.lean (~250) + blueprint_stack.json & lakefile.toml (~25) + M-030.sh (~105)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP]

- [x] [M-031] Wave-26 `v1.5-occam` Multi-Host Silicon Roofline (`50.228` Zen 4 + `50.55` EPYC 7B12 + Apple Silicon `aarch64`), OFAT Single Unified Medal Grand Table (`verify/GRAND_TABLE_V150_OCCAM.md`), Open Issue Closure (`#57`, `#58`, `#59`), Harbor 1.0 Seal (`--strict-posttrain` + `export-sft`) & `b3ehive v3.5.1` Certification: verify `plt#PLT-029`, `plt#PLT-030`, `x86#X86-026`, `arm#ARM-005`, and `ver#VER-027` all pass with zero regression on Wave-25 (`M-029.sh`, `raisin-pi-arm64 <= 256 KiB`, `0 svc #0`, `0 x18`); render and mechanically lint `verify/GRAND_TABLE_V150_OCCAM.md` (`raisin table --lint-file`, 1 unified 16-col OFAT table with per-column `🏅 🥈 🥉` medals); update `docs/OPEN_ISSUES_SUMMARY.md` & `README.md`; materialize & seal Local Harbor (`SHA256SUMS` + `harbor validate`) and enforce `0` `.py` / `0` crates / `0` `sorry` / `110` `b3elean` nodes via `verify/gates/M-031.sh`
  - layer: L77
  - depends_on: [M-030, x86#X86-026, arm#ARM-005, ver#VER-027]
  - owned_paths: verify/waves/wave26_v150_occam.json, verify/GRAND_TABLE_V150_OCCAM.md, docs/OPEN_ISSUES_SUMMARY.md, README.md, verify/gates/M-031.sh
  - oracle: verify/gates/M-031.sh
  - tier: T3
  - budget: loc<1000
  - est_loc: 520
  - estimate_basis: wave26_v150_occam.json multi-host + Apple Silicon receipts (~160) + verified 1-table 16-col OFAT GRAND_TABLE_V150_OCCAM.md (~120) + docs/OPEN_ISSUES_SUMMARY.md & README.md (~80) + M-031.sh zero-.py/zero-crate/zero-sorry/Harbor/stack gate (~160)
  - capability: raisin_v150_occam_formal_fuzz_closure
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

- [x] [M-032] Freeze Wave-27 `v1.6-blas-roofline` Full BLAS Level 1/2/3 & x86-64 Codegen Roofline Blueprint, Carbon Primary-Source Grill Record (`docs/grills/carbon_grill_v16_blas_roofline.md`), Read-Only Lean 4.29 Contracts (`formal/Specs/Contracts/V27BlasRooflineContracts.lean`) & Local Harbor 1.0 Pin: record Round-0 live `50.220` 16-routine BLAS baseline (`Raisin` vs `Rust 1.97.1` vs `Clang 18.1.3`), freeze all 5 Lean 4.29 soundness contracts (`LaneAxpyChunkProp`, `PreheaderRangeGuardProp`, `SibDispRingIdentityProp`, `Bmi1AndnEquivProp`, `CommutativeInPlaceAluProp`) strictly outside `VER-028` `owned_paths`, verify `lake build V27BlasRooflineContracts && lake env leanchecker Specs.Contracts.V27BlasRooflineContracts`, refresh all 5 read-only Gantts, validate `b3ehive` stack/boundaries/b3elean, and initialize Local Harbor (`B3_HARBOR=on`, `--storage local`) via `verify/gates/M-032.sh`
  - layer: L78
  - depends_on: [M-031]
  - owned_paths: blueprint_stack.json, docs/V16_BLAS_ROOFLINE_BLUEPRINT.md, docs/grills/carbon_grill_v16_blas_roofline.md, formal/Specs/Contracts/V27BlasRooflineContracts.lean, formal/lakefile.toml, verify/gates/M-032.sh
  - oracle: verify/gates/M-032.sh
  - tier: T1
  - budget: loc<1000
  - est_loc: 480
  - estimate_basis: V16_BLAS_ROOFLINE_BLUEPRINT.md (~90) + carbon_grill_v16_blas_roofline.md (~50) + V27BlasRooflineContracts.lean (~65) + blueprint_stack/lakefile/M-032.sh (~275)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP]

- [x] [M-033] Wave-27 `v1.6-blas-roofline` Iterative `50.220` 8-Core BLAS Level 1/2/3 & 7-Kernel Roofline Closure (`verify/GRAND_TABLE_V160_BLAS.md`), Local Harbor 1.0 Seal & `b3ehive v3.5.1` Certification: verify `plt#PLT-031`, `x86#X86-027`, and `ver#VER-028` pass with zero regression on Wave-26 (`M-031.sh`); verify on `192.168.50.220` (AMD Ryzen 9 7945HX Zen 4, pinned CCD1 `8-15`) that 16/16 BLAS routines beat `rustc 1.97.1` & align with/beat `clang 18.1.3 -O3 -march=native` AND 7/7 Blood-suite kernels beat `rustc 1.97.1` & `blood 0.0.30`; render and lint `verify/GRAND_TABLE_V160_BLAS.md` (`raisin table --lint-file`, 1 unified table with per-column `🏅 🥈 🥉` medals); materialize, validate, export masked SFT, and archive Local Harbor 1.0 (`SHA256SUMS` + `harbor validate` `valid: true, error_count: 0`) and enforce `0` `.py` / `0` crates / `0` `sorry` / `115` `b3elean` nodes via `verify/gates/M-033.sh`
  - layer: L81
  - depends_on: [M-032, x86#X86-027, ver#VER-028]
  - owned_paths: verify/waves/wave27_v160_blas_roofline.json, verify/GRAND_TABLE_V160_BLAS.md, README.md, verify/gates/M-033.sh
  - oracle: verify/gates/M-033.sh
  - tier: T3
  - budget: loc<1000
  - est_loc: 460
  - estimate_basis: wave27_v160_blas_roofline.json (~150) + GRAND_TABLE_V160_BLAS.md (~110) + README.md (~60) + M-033.sh (~140)
  - capability: raisin_v160_blas_roofline_formal_closure
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]
