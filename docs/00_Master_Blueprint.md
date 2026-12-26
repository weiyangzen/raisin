# Raisin — Master Blueprint (`top`)

```yaml
blueprint_id: top
role: master
same_name_gantt: docs/00_Master_Gantt.md
stable_id_pattern: ^M-\d{3}$
revision: v3.3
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
