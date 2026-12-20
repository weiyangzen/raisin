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
  - depends_on: [M-001, plt#PLT-004, x86#X86-003, ver#VER-003]
  - owned_paths: verify/waves/wave1_diff_50165.json, verify/waves/wave1_diff_5055.json, verify/waves/wave1_conformance.json, verify/gates/M-002.sh
  - oracle: verify/gates/M-002.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1150
  - estimate_basis: dual-host 5-way differential JSON receipts (~420 x 2 LOC) + 142-cell/DBM/BitVec/TT Rust-Lean conformance receipt (~230 LOC) + verify/gates/M-002.sh (~80 LOC)
  - canon: [C-NGP-EXP, C-VURO-CORE, C-LEARN-OPT]

- [x] [M-003] Wave-2 Zero-Python Silicon Roofline, Live Pass-Mutation Kill & Public Release Closure: Execute Fresh Dual-Host `.rsn` Workloads `B1`–`B7` + Live Anthropic `AnTT` via Native `raisin bench`, Verify 0 Surviving Mutants in `raisin-verify mutate`, Render Verified Single Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table via Native `raisin table --verify`, Enforce `0` `.py` Files & `0` External Crates Across Entire Repo, and Update `README.md`
  - layer: L7
  - depends_on: [M-002, x86#X86-004, ver#VER-004]
  - owned_paths: verify/bench_r4_50_165.json, verify/bench_r4_50_55.json, verify/rattle_antt_50_165.json, verify/GRAND_TABLE.md, verify/waves/wave2_xray.md, README.md, verify/gates/M-003.sh
  - oracle: verify/gates/M-003.sh
  - tier: T3
  - budget: loc<2600
  - est_loc: 1480
  - estimate_basis: fresh dual-host + AnTT native benchmark JSONs (~680 LOC) + verified unified 14-col medal GRAND_TABLE.md (~180 LOC) + perf stat/objdump X-Ray (~260 LOC) + README.md (~280 LOC) + zero-.py/zero-crate gate M-003.sh (~80 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]
