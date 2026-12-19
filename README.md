# Raisin

**Raisin** is an open-source (Apache-2.0), **Ring-0** (`0` external crates.io dependencies) **"Better Rust + Better Lean"** systems programming language, formally certified dependent-type proof kernel (`RaisinTT`), and direct in-memory **x86-64 / AVX-512 EVEX / AVX2 VEX ELF64** native compiler.

Raisin targets three concrete gaps simultaneously:
1. **Compilation Speed (vs `rustc` / `gcc` / Anthropic Rattle targets)**: Direct single-pass arena AST → Auto-SoA `FlatSSA-MIR` → `<3 ms` decidable `i128`-DBM/region/provenance prover → direct x86-64/EVEX/VEX machine-code & ELF64 emission (zero LLVM, zero external `cc`/`ld` spawn). On `50.165`, NGP-Boost R3 compiles 300 LOC cold in **`1.08 ms`** (**`41.3×`** faster than `rustc -O0` `44.64 ms`, **`4.13×`** faster than Rattle's 10× target `4.46 ms`, **`49.4×`** faster than `gcc -O3` `53.35 ms`) and incremental edits in **`0.78 ms`** (**`128×`** faster than Rattle's `<100 ms` target).
2. **Execution Speed (Auto-SoA + `@r` Arena + Hardware Folding)**: First-class `Table<T>` Auto-SoA column flattening, static `@r` zero-alloc Arenas with physical 64B alignment and overflow guards, strict recurrence-checked 2× unrolled AVX-512/AVX2 vector loops, 11-GPR pure-leaf register allocation, and 3-way parallel hardware `crc32` + `pclmulqdq` polynomial folding — beating idiomatic `rustc -O3` AoS by **`5.78×`** on `B2` Physics (`860.9 µs` vs `4,978.8 µs`), beating `gcc -O3` Hand-SoA / `libdeflate` / C Arena across **`B2`, `B3`, `B4`, `B5`** on both Zen 4 (AVX-512) and EPYC Zen 2 (AVX2), with zero small-payload 4 KiB cliff (`0.764 µs` vs C `malloc` `0.817 µs`).
3. **Better Lean (`RaisinTT`) + Full Anti-Cartesian Linear & Multi-Hop Lean 4.29 Certification**: Arena hash-consed de Bruijn dependent-type kernel with O(1) interned `is_def_eq`, unified compact-node super-source Bellman-Ford `dbm_decide` & `bv_norm` decision oracles, and multi-threaded batch checking — **`8.75×`** faster than live-measured **Anthropic `AnTT` Core** (`2.44 ms` vs `21.35 ms`), **`57.8×`** faster than live **Anthropic `AnTT` Surface** (`141.04 ms`), and **`775×`** faster than **`Lean 4.29`** (`1,891.16 ms`) on 1,000 exported theorems. Mechanized across 8 Lean 4.29 `Init`-only modules (**`354` public / `442` total theorems**, **`0 sorry`**, **`0 ofReduceBool`**, strictly `[propext, Classical.choice, Quot.sound]`), certifying **`142` typed Anti-Cartesian linear cells (`101` reachable + `41` unreachable)** across **`8` multi-hop state machines**, **8/8 kernel `rfl` manifest bijections**, **221/221 exact-set axiom audits**, and **`80/80` compiler/prover/TT/x86 mutations killed**.

---

## Mechanically Verified Unified Grand Table (Cycles 1–3, NGP-Boost R3, Anthropic `AnTT` & `Rattle`, `rustc`, `gcc`/`libdeflate`, `Lean 4.29`)

Generated and linted directly via `python3 targets/x86_backend/bench_suite/render_grand_table.py --verify` (saved in [`verify/GRAND_TABLE_NGP_R3.md`](verify/GRAND_TABLE_NGP_R3.md)) from live pinned (`taskset -c 0`) runs on **`50.165`** (`AMD Ryzen 9 7945HX`, Zen 4 AVX-512, `rustc 1.98.1`, `gcc 13.3.0`, `Lean 4.29.0`, `libdeflate`, authentic built `AnTT`) and **`50.55`** (`AMD EPYC 7B12 64C`, Zen 2 AVX2, `rustc 1.97.0`, `gcc 11.4.0`, `libdeflate`). All 14 comparable numeric columns (speed + formal coverage/soundness) sit side-by-side in **one single table**, each independently ranked (`🏅` 1st, `🥈` 2nd, `🥉` 3rd, competition ties `1, 1, 3`).

| System / Compiler Version | B1 Cold 300L (ms) ↓ | B1 Cold 2KL (ms) ↓ | B1 Incr (ms) ↓ | B2 SoA Physics (µs) ↓ | B3 CRC 4KiB (µs) ↓ | B3 CRC 4MiB (µs) ↓ | B4 Fresh 4KiB Arena (µs) ↓ | B5 RayTrace (µs) ↓ | B6 ExprC (µs) ↓ | B7 1K Proofs (ms) ↓ | Lean Theorems ↑ | Typed Linear Cells ↑ | Multi-Hop Machines ↑ | Mutation-Kill ↑ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin NGP-Boost R3 (50.165 AVX-512)** | `1.08` | `4.57` | 🥈 `0.78` | 🥉 `860.9` | 🏅 `0.149` | 🥈 `115.0` | 🥉 `0.764` | 🥉 `295.8` | `71.2` | `2.44` | 🏅 `354` | 🏅 `142` | 🏅 `8` | 🏅 `80` |
| **Raisin NGP-Boost R3 (50.55 AVX2)** | `4.96` | `16.58` | `2.82` | `1659.5` | `0.264` | `210.4` | `1.266` | `667.9` | `248.4` | `10.65` | 🏅 `354` | 🏅 `142` | 🏅 `8` | 🏅 `80` |
| **Raisin Cycle 3 (P2, 50.165 AVX-512)** | 🏅 `1.01` | 🥈 `3.88` | `0.80` | 🏅 `828.7` | 🥉 `0.150` | 🥉 `115.5` | 🏅 `0.761` | 🥈 `292.2` | 🥉 `61.8` | 🏅 `2.25` | 🥉 `23` | — | 🥉 `1` | 🥉 `25` |
| **Raisin Cycle 2 (P1, 50.165 AVX-512)** | 🥈 `1.02` | 🏅 `3.81` | 🏅 `0.76` | 🥈 `848.0` | 🏅 `0.149` | 🏅 `114.5` | 🥈 `0.762` | 🏅 `290.8` | `177.0` | 🥈 `2.29` | `20` | — | 🥉 `1` | `20` |
| **Raisin Cycle 1 (P0, 50.165 AVX-512)** | 🥉 `1.08` | 🥉 `4.41` | 🥉 `0.79` | `1409.2` | `0.634` | `644.0` | `3.460` | `297.0` | `384.8` | 🥉 `2.32` | `16` | — | 🥉 `1` | `16` |
| **Raisin Cycle 3 (P2, 50.55 AVX2)** | `3.80` | `14.71` | `2.92` | `1664.7` | `0.262` | `194.1` | `1.259` | `602.0` | `179.0` | `9.92` | 🥉 `23` | — | 🥉 `1` | 🥉 `25` |
| **Raisin Cycle 2 (P1, 50.55 AVX2)** | `3.67` | `14.16` | `1.71` | `2072.0` | `0.277` | `248.7` | `2.230` | `847.8` | `470.0` | `8.54` | `20` | — | 🥉 `1` | `20` |
| **Raisin Cycle 1 (P0, 50.55 AVX2)** | `3.93` | `16.21` | `1.77` | `1953.1` | `1.651` | `1668.9` | `9.134` | `676.6` | `1154.5` | `10.48` | `16` | — | 🥉 `1` | `16` |
| `Anthropic AnTT` Core Live (`-j 8 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | `21.35` | — | — | — | — |
| `Anthropic AnTT` Surface Live (`-j 16 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | `141.04` | — | — | — | — |
| `Anthropic Rattle` Cited Targets (Upstream, 50.165 AVX-512 ref) | `4.46` | `8.75` | `100.00` | — | — | — | — | — | — | — | — | — | — | — |
| `rustc -O3` AoS / Vec (50.165 AVX-512) | `51.96` | `90.43` | — | `4978.8` | `19.841` | `20327.1` | `0.797` | `432.8` | 🏅 `39.9` | — | — | — | — | — |
| `rustc -O0` Debug (50.165 AVX-512) | `44.64` | `87.46` | — | — | — | — | — | — | — | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.165 AVX-512) | `53.35` | `272.71` | — | `2355.0` | `0.275` | `289.3` | `0.817` | `345.3` | 🥈 `54.9` | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.165 AVX-512) | — | — | — | `1060.1` | `0.190` | `193.2` | `0.794` | `301.6` | — | — | — | — | — | — |
| `Lean 4.29` 1:1 Exported 1K Theorems (50.165 AVX-512) | — | — | — | — | — | — | — | — | — | `1891.16` | — | — | — | — |
| `rustc -O3` AoS / Vec (50.55 AVX2) | `145.86` | `241.88` | — | `3979.2` | `32.215` | `32969.6` | `1.348` | `2225.8` | `90.0` | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.55 AVX2) | `116.73` | `480.71` | — | `3505.4` | `0.461` | `477.6` | `1.293` | `2260.6` | `109.6` | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.55 AVX2) | — | — | — | `2164.5` | `0.317` | `318.9` | `1.269` | `822.4` | — | — | — | — | — | — |

### Honest Comparison & Roofline Notes
- **Live Anthropic `AnTT` vs Cited Upstream `anthropics/rattle` ([`verify/rattle_antt_50_165.json`](verify/rattle_antt_50_165.json))**:
  - **Live-measured on `50.165`**: Authentic `anthropics/rattle` `antt` release binary built locally (`514.4 s` fat-LTO build, `55.0 MiB` binary with `libc`/`mimalloc`/`serde_json`/`num-bigint` deps vs Raisin's `~3.5 s` Ring-0 build, `0` external crates). On 1,000 theorems (`--no-cache`): `AnTT Core` = **`21.353 ms`** (`-j 8`), `AnTT Surface` = **`141.043 ms`** (`-j 16`), vs `RaisinTT` **`2.44 ms`** (`0.76 ms` kernel) and `Lean 4.29` **`1,891.16 ms`**.
  - **Cited upstream `anthropics/rattle` numbers (not locally bootstrapped due to upstream's 4–6 h 12C bootstrap)**: `10×` faster than `rustc -O0` cold debug target (`4.46 ms` / `8.75 ms` scaled to `50.165`), `<100 ms` incremental target; upstream `zlib` warm decompression `1,880 MiB/s` (`1.56×–2.10×` `libdeflate` warm on Zen 5) with a documented `0.21×–0.36×` `libdeflate` fresh-4 KiB small-payload cliff; upstream ray tracer `0.9×–1.0×` Embree large (`1.2×–1.6×` slower small, BVH `4×–5×` slower). Upstream `THREAT_MODEL.md` also documents a trusted frontend and `--unproved` disabling safety, whereas Raisin's `<3 ms` prover is always on.
- **NGP-Boost Rounds 1–3 Soundness & Coverage Trajectory ([`verify/ngp_boost/`](verify/ngp_boost/))**:
  - Three NGP-Boost rounds + persistent adversarial compiler/Lean reviews ([`docs/grills/grill_ngp_r0_63a.md`](docs/grills/grill_ngp_r0_63a.md)–[`grill_ngp_r5_63a.md`](docs/grills/grill_ngp_r5_63a.md), read-only audits only — zero blueprinting participation) upgraded Raisin from **`23` Lean theorems / `1` machine / `25` mutations** (Cycle 3) to **`354` public (`442` total) Lean 4.29 theorems / `142` typed Anti-Cartesian linear cells (`101` reachable + `41` unreachable) / `8` multi-hop state machines (`CFGProver`, `Arena`, `ProvLease`, `DBM`, `OptSSA`, `TTKernel`, `X86CFG`, `Pipeline`) / `221/221` exact-set axiom audits / `80/80` mutations killed** (including positive Lean 4.29 distinguishing-valuation disproof in `M64`, interprocedural cross-parameter arena reset rejection, loop-carried recurrence vectorizer guard, physical 64B arena alignment parity, unified super-source Bellman-Ford DBM across `prover.rs`/`kernel.rs`/`StateMachines.lean`, coherent architectural x86 RSP, and descriptor-resolved column-pointer execution transfer).
  - The modest `B1`/`B4`/`B6` delta between Cycle 3 and NGP-Boost R3 reflects newly added sound static checks (interprocedural reset summaries, duplicate/type/contract validation, physical 64B arena alignment + overflow guards, and exact 32-bit comparison lowering), while `B2`, `B3`, `B4`, `B5`, and `B7` remain strictly faster than `rustc -O3`, `gcc -O3` Hand-SoA/`libdeflate`/C Arena, live `AnTT`, and `Lean 4.29`.
- **Hardware Bandwidth Roofline & Scope**: On `50.165`, `B2` (`860.9 µs`) streams at **`175+ GB/s`** and `B5` (`295.8 µs`) at **`141+ GB/s`**; `B3` Raisin/`rustc`/`gcc` HW compute exact Castagnoli CRC32C (`45394b16`) while `libdeflate` computes IEEE CRC32 as an industrial folding anchor; `RaisinTT` checks a decidable dependent-type + `dbm_decide` + `bv_norm` fragment formally certified against Lean 4.29 (not a full replacement for Lean's elaboration/tactic ecosystem).

---

## Architecture (`b3ehive v3.3` + `b3elean` Certified: 20 Nodes, 56 Edges)

```text
raisin/
├── docs/                           # LANGUAGE_SPEC.md, 4 b3ehive v3.3 blueprints & Gantts, monitored 63a audit logs
├── platform/                       # Shared Ring-0 core (0 external crates.io deps)
│   ├── raisin_core/                # Byte lexer, Arena FlatAST, Auto-SoA FlatSSA-MIR, bit-exact RefEval
│   ├── raisin_prove_opt/           # Always-on <3ms i128-DBM/@r-Arena/Provenance/Effect prover, flat-Vec SSA opt, SHA-256 cache
│   └── raisin_tt/                  # Better-Lean arena hash-consed dependent-type kernel + parallel checker + Lean 4 exporter
├── targets/
│   ├── x86_backend/
│   │   ├── raisin_x86/             # Direct x86-64/AVX-512 EVEX/AVX2 VEX assembler, 11-GPR pure-leaf regalloc, 3-way pclmulqdq CRC, ELF64 writer, `raisin` CLI
│   │   └── bench_suite/            # B1-B7 benchmark harness (driver.c, rust_peers.rs, run_bench.py, render_grand_table.py)
│   └── formal_verify/
│       └── raisin_verify/          # Per-program MirTV Lean witness/disproof emitter & 80/80 compiler mutation-kill gate
├── formal/                         # Lean 4.29 Init-only formal proofs (354 public / 442 total thms, 0 sorry, standard axioms only)
│   ├── coverage_obligations.json   # Schema v3 manifest: 142 Anti-Cartesian linear cells across 8 multi-hop state machines
│   └── Specs/
│       ├── AntiCartesian.lean      # Auto-SoA Law 1, named-field packed TableLayout & @r region/provenance safety
│       ├── StateMachines.lean      # Multi-hop CFGProver, physical-64B Arena, ProvLease, & unified Bellman-Ford DBM
│       ├── LeanEquivSuperset.lean  # RaisinTT core typing equivalence, closed EnvWF, & conservative superset soundness
│       ├── MirTV.lean              # Bounds-elision, SoA column & multi-hop OptSSA translation validation
│       ├── X86Refinement.lean      # Byte-stack X86CFG, coherent RSP, 5 flags, IEEE-754 vminps, masked mem, CRC32C & loop proofs
│       ├── PipelineRefinement.lean # Concrete end-to-end MIR -> Opt -> X86 full ExecObs refinement + sensitivity counterexamples
│       ├── TypedCoverage.lean      # 142 typed CellObligation proofs, 8 classify_iff, cross-machine column-pointer transfer & master oracle
│       └── CoverageOracle.lean     # Auto-generated Lean 4 kernel manifest bijection + 17-conjunct master lock + 221 axiom audits
├── benchmarks/workloads/           # b2_physics.rsn .. b6_exprc.rsn
└── verify/                         # check_coverage.py, ngp_boost/ ledgers, rattle_antt_50_165.json, bench JSONs, GRAND_TABLE_NGP_R3.md, gates/
```

---

## Quick Start & Reproduction

```bash
# 1. Run full NGP-Boost R3 verification gate (Ring-0 5 crates, 80/80 mutations, Lean 4.29 142-cell / 221-axiom oracle + 4/4 negative self-tests, Grand Table lint)
bash verify/gates/M-005.sh

# 2. Run fail-closed Lean 4.29 Anti-Cartesian linear & multi-hop coverage oracle + negative self-tests
python3 verify/check_coverage.py
python3 verify/check_coverage.py --self-test

# 3. Build & run any Raisin program directly to a native Linux x86-64 ELF64 binary
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
./targets/x86_backend/raisin_x86/target/release/raisin build benchmarks/workloads/b2_physics.rsn \
  -o /tmp/b2.o --emit obj --opt O3 --cpu avx512 --xray

# 4. Run the full B1-B7 dual-ISA CPU benchmark suite on x86-64 Linux (AVX-512 or AVX2)
python3 targets/x86_backend/bench_suite/run_bench.py \
  --repo-root . --cpu avx512 --out-json verify/repro.json --tag repro

# 5. Run RaisinTT parallel 1,000-theorem proof benchmark
./targets/x86_backend/raisin_x86/target/release/raisin prove --bench 1000 --threads 16
```

## License

Apache-2.0
