# Raisin — Master Blueprint (`top`)

```yaml
blueprint_id: top
role: master
same_name_gantt: docs/00_Master_Gantt.md
stable_id_pattern: ^M-\d{3}$
revision: v3.3
budget_enforcement: empirical
```

> **Mission**: Build **Raisin** (`weiyangzen/raisin`), an Apache-2.0, Ring-0 (`0` external crates) **"Better Rust + Better Lean"** language, proof kernel (`RaisinTT`), and direct native x86-64/AVX-512 ELF64 compiler combining `learn_compiler` native-toolchain engineering, `Vuro v1.5` Auto-SoA & `<3 ms` decidable linear verification, and Lean 4 formal equivalence/superset certification (`0 sorry`, standard axioms only) — targeting **≥3× faster compilation** than Anthropic Rattle's stated goals (`<15 ms` cold edit-to-ELF64, `<3 ms` incremental, ≥30× faster than `rustc`), **≥3×–20× faster proof checking than Lean 4.29** (`RaisinTT`), and **≥3× faster execution** over idiomatic AoS Rust/Rattle `-O3` on compute/layout/allocation-bound systems kernels (with honest hardware GB/s roofline reporting), iterated via **NGP experimental discipline** on `192.168.50.165` (Zen 4 AVX-512) and `192.168.50.55` (EPYC 64C).

## Frozen `DECIDE` Ledger

```text
DECIDE repo_slug=weiyangzen/raisin because user specified public OSS repo and ~/Github/raisin local dir
DECIDE better_rust_plus_better_lean=raisin_plus_raisintt because user mandated Better Rust + Better Lean with mechanized Lean 4 equivalence/superset proof
DECIDE compiler_ring0=zero_external_crates because zero Cargo dependency graph guarantees <2s bootstrap and <2MiB binary vs Rattle 4-6h bootstrap
DECIDE safety_floor=always_on_decidable_prover because Rattle --unproved disables ALL safety; Raisin proves i128-DBM bounds, @r arena regions, ExternMayAlias provenance, and effects in <3ms on every build
DECIDE native_codegen=direct_x86_64_evex_elf64 because spawning cc/ld costs ~85ms (Vuro C11); direct in-memory x86-64 + AVX-512/AVX2 + ELF64 achieves <5ms edit-to-binary
DECIDE formal_kernel=lean4_init_only_bv_decide_plus_raisintt_equiv because 0-sorry Lean 4 proofs of RaisinTT core equivalence & conservative superset + MirTV + X86Refinement + 16/16 mutation-kill gate prevent verification theater
DECIDE primary_bench_cpu=sansha-165_zen4_avx512_plus_sansha-55_epyc64 because 50.165 is idle (load 0.03) with full AVX-512 matching Rattle Zen5 ISA class and 50.55 validates AVX2/64C portability
DECIDE iteration_loop=ngp_experimental_discipline because Cycle 1->2->3 uses locked parent, X-Ray forensics (compile us + perf stat + objdump), OFAT ablations, 1-wave kill, and monitored 63a grills
```

## Checklist

- [x] [M-001] Lock `canon/manifest.tsv`, author `docs/LANGUAGE_SPEC.md`, and complete monitored Cycle 1 `gpt-6.3-astra` language-semantics grill audit (`docs/grills/grill_cycle1_63a.md`)
  - layer: L0
  - depends_on: []
  - owned_paths: canon/manifest.tsv, docs/LANGUAGE_SPEC.md, docs/grills/grill_cycle1_63a.md, verify/gates/M-001.sh
  - oracle: verify/gates/M-001.sh
  - tier: T1
  - budget: loc<1500
  - est_loc: 420
  - estimate_basis: measured docs/LANGUAGE_SPEC.md (160 LOC) + canon/manifest.tsv (6 LOC) + docs/grills/grill_cycle1_63a.md (35 LOC) + verify/gates/M-001.sh (~45 LOC)
  - canon: [C-LEARN-ELF, C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] [M-002] Cycle 1 Closure (`Parent P0`): validate `b3ehive v3.3` stack & Lean 4 certification, execute full B1-B7 benchmark (compile, systems kernels, and RaisinTT vs Lean 4 proof speed) & `perf stat` X-Ray forensics on `sansha-165` (`50.165`) and `sansha-55` (`50.55`), and freeze verified Cycle 1 Single-Table Medal Grand Table
  - layer: L4
  - depends_on: [M-001, plt#PLT-003, x86#X86-002, ver#VER-001]
  - owned_paths: verify/waves/cycle1_receipt.json, verify/waves/cycle1_xray.md, verify/gates/M-002.sh
  - oracle: verify/gates/M-002.sh
  - tier: T3
  - budget: loc<1200
  - est_loc: 380
  - estimate_basis: anchored to vuro verify/waves receipts (~250 LOC JSON + ~90 LOC X-Ray summary + ~40 LOC gate script)
  - canon: [C-NGP-EXP, C-RATTLE-GAP]

- [x] [M-003] Cycle 2 Closure (`Parent P1`): complete monitored Cycle 2 `gpt-6.3-astra` grill (`docs/grills/grill_cycle2_63a.md`), run OFAT ablation (`H2.1..H2.4`) on `50.165` & `50.55`, verify 20/20 mutation kill + 0-sorry Lean 4 proofs, and publish verified Cycle 1 vs Cycle 2 Single-Table Medal Grand Table
  - layer: L6
  - depends_on: [M-002, plt#PLT-004, x86#X86-003, ver#VER-002]
  - owned_paths: docs/grills/grill_cycle2_63a.md, verify/waves/cycle2_receipt.json, verify/waves/cycle2_xray.md, verify/gates/M-003.sh
  - oracle: verify/gates/M-003.sh
  - tier: T3
  - budget: loc<1500
  - est_loc: 460
  - estimate_basis: Cycle 2 grill audit (~60 LOC) + OFAT receipt JSON (~240 LOC) + X-Ray report (~120 LOC) + gate script (~40 LOC)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-RATTLE-GAP]

- [x] [M-004] Cycle 3 Closure (`Parent P2`, Final Release): complete monitored Cycle 3 `gpt-6.3-astra` grill (`docs/grills/grill_cycle3_63a.md`), verify `24/24` mutation kill + 0-sorry Lean 4.29 proofs + full dual-host silicon benchmarks on `50.165` & `50.55`, render verified Cycle 1 vs Cycle 2 vs Cycle 3 Single-Table Per-Column Medal Grand Table, write honest `README.md`, and push to `weiyangzen/raisin`
  - layer: L8
  - depends_on: [M-003, plt#PLT-005, x86#X86-004, ver#VER-003]
  - owned_paths: docs/grills/grill_cycle3_63a.md, verify/waves/cycle3_receipt.json, verify/waves/cycle3_xray.md, verify/gates/M-004.sh, README.md
  - oracle: verify/gates/M-004.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 680
  - estimate_basis: Cycle 3 grill audit (~80 LOC) + receipt/xray (~320 LOC) + gate (~50 LOC) + final README.md (~230 LOC)
  - canon: [C-NGP-EXP, C-LEARN-OPT, C-RATTLE-GAP, C-VURO-CORE]

- [x] [M-005] NGP-Boost Rounds 1–3 Closure (`F01`–`F15` + Turn-5 `P0-1`..`P0-8`, Full Anti-Cartesian Linear Coverage & 8 Multi-Hop State Machines, Live Anthropic `AnTT` + Dual-Host Silicon Benchmarks, Verified Single Unified Per-Column Medal Grand Table, and Public `weiyangzen/raisin` Release)
  - layer: L10
  - depends_on: [M-004, plt#PLT-006, x86#X86-005, ver#VER-004]
  - owned_paths: verify/rattle_antt_50_165.json, verify/bench_ngp_r3_50_165.json, verify/bench_ngp_r3_50_55.json, verify/GRAND_TABLE_NGP_R3.md, verify/ngp_boost/, verify/gates/M-005.sh, README.md
  - oracle: verify/gates/M-005.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 950
  - estimate_basis: NGP-Boost R1-R3 ledger/oracle JSONs (~420 LOC) + live AnTT & dual-host benchmark JSONs (~310 LOC) + verified unified Grand Table & updated README (~170 LOC) + gate script (~50 LOC)
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-VURO-CORE]
