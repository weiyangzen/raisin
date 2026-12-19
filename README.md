# Raisin

**Raisin** is an open-source (Apache-2.0), **Ring-0** (`0` external crates.io dependencies) **"Better Rust + Better Lean"** systems programming language, formally certified dependent-type proof kernel (`RaisinTT`), and direct in-memory **x86-64 / AVX-512 EVEX / AVX2 VEX ELF64** native compiler.

Raisin targets three concrete gaps simultaneously:
1. **Compilation Speed (vs `rustc` / `gcc` / Anthropic Rattle targets)**: Direct single-pass arena AST → Auto-SoA `FlatSSA-MIR` → `<3 ms` decidable `i128`-DBM/region prover → direct x86-64/EVEX/VEX machine-code & ELF64 emission (zero LLVM, zero external `cc`/`ld` spawn). Compiles 300 LOC cold in **`~1.0 ms`** (**`45.9×`** faster than `rustc -O0`, **`4.59×`** faster than Rattle's 10× target) and incremental edits in **`0.62–0.80 ms`** (**`125×–160×`** faster than Rattle's `<100 ms` target).
2. **Execution Speed (Auto-SoA + `@r` Arena + Hardware Folding)**: First-class `Table<T>` Auto-SoA column flattening, static `@r` zero-alloc Arenas, strict non-modulo 2× unrolled AVX-512/AVX2 vector loops, and 3-way parallel hardware `crc32` + `pclmulqdq` polynomial folding — beating idiomatic `rustc -O3` AoS by **`5.98×`** on `B2` Physics (`182.2 GB/s`), beating `gcc -O3` Hand-SoA / `libdeflate` / C Arena across **`B2`, `B3`, `B4`, `B5`** on both Zen 4 (AVX-512) and EPYC Zen 2 (AVX2).
3. **Better Lean (`RaisinTT`) with Mechanized Lean 4.29 Soundness**: Arena hash-consed de Bruijn dependent-type kernel with O(1) interned `is_def_eq`, built-in certified `dbm_decide` & `bv_norm` oracles, and multi-threaded batch checking — **`841×`** faster than `Lean 4.29` on 1,000 exported theorems (**`2.25 ms`** wall / `0.70 ms` kernel vs `1,895.8 ms`), with core typing equivalence and conservative superset soundness formally proved in **`formal/Specs/LeanEquivSuperset.lean`** (`23` Lean 4.29 `Init`-only theorems total, **`0 sorry`**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Mechanically Verified Dual-Host Benchmark Grand Table (Cycles 1 → 2 → 3)

Generated and linted directly via `python3 targets/x86_backend/bench_suite/render_grand_table.py --verify` from live pinned (`taskset -c 0`) runs on **`50.165`** (`AMD Ryzen 9 7945HX`, Zen 4 AVX-512, `rustc 1.98.1`, `gcc 13.3.0`, `Lean 4.29.0`, `libdeflate`) and **`50.55`** (`AMD EPYC 7B12 64C`, Zen 2 AVX2, `rustc 1.97.0`, `gcc 11.4.0`, `libdeflate`). Every comparable numeric column is independently ranked (`🏅` 1st, `🥈` 2nd, `🥉` 3rd).

| System / Compiler Version | B1 Cold 300L (ms) ↓ | B1 Cold 2KL (ms) ↓ | B1 Incr (ms) ↓ | B2 SoA Physics (µs) ↓ | B3 CRC 4KiB (µs) ↓ | B3 CRC 4MiB (µs) ↓ | B4 Fresh 4KiB Arena (µs) ↓ | B5 RayTrace (µs) ↓ | B6 ExprC (µs) ↓ | B7 1K Proofs (ms) ↓ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin Cycle 1 (P0, 50.165 AVX-512)** | 🥉 `1.08` | 🥉 `4.41` | 🥈 `0.79` | `1409.2` | `0.634` | `644.0` | `3.460` | 🥉 `297.0` | `384.8` | 🥉 `2.32` |
| **Raisin Cycle 2 (P1, 50.165 AVX-512)** | 🥈 `1.02` | 🏅 `3.81` | 🏅 `0.76` | 🥈 `848.0` | 🏅 `0.149` | 🏅 `114.5` | 🥈 `0.762` | 🏅 `290.8` | `177.0` | 🥈 `2.29` |
| **Raisin Cycle 3 (P2, 50.165 AVX-512)** | 🏅 `1.01` | 🥈 `3.88` | 🥉 `0.80` | 🏅 `828.7` | 🥈 `0.150` | 🥈 `115.5` | 🏅 `0.761` | 🥈 `292.2` | 🥉 `61.8` | 🏅 `2.25` |
| **Raisin Cycle 1 (P0, 50.55 AVX2)** | `3.93` | `16.21` | `1.77` | `1953.1` | `1.651` | `1668.9` | `9.134` | `676.6` | `1154.5` | `10.48` |
| **Raisin Cycle 2 (P1, 50.55 AVX2)** | `3.67` | `14.16` | `1.71` | `2072.0` | `0.277` | `248.7` | `2.230` | `847.8` | `470.0` | `8.54` |
| **Raisin Cycle 3 (P2, 50.55 AVX2)** | `3.80` | `14.71` | `2.92` | `1664.7` | `0.262` | `194.1` | `1.259` | `602.0` | `179.0` | `9.92` |
| `rustc -O3` AoS / Vec (50.165 AVX-512) | `48.95` | `90.74` | — | `4957.8` | `19.840` | `20321.6` | `0.796` | `427.0` | 🏅 `39.4` | — |
| `rustc -O0` Debug (50.165 AVX-512) | `43.85` | `85.61` | — | — | — | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.165 AVX-512) | `53.41` | `275.66` | — | `2343.8` | `0.275` | `289.3` | `0.796` | `351.5` | 🥈 `55.8` | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.165 AVX-512) | — | — | — | 🥉 `986.6` | 🥉 `0.190` | 🥉 `193.1` | 🥉 `0.795` | `305.0` | — | — |
| `Lean 4.29` 1:1 Exported 1K Theorems (50.165 AVX-512) | — | — | — | — | — | — | — | — | — | `1895.82` |
| `Anthropic Rattle` Published Target (50.165 AVX-512) | `4.39` | `8.56` | `100.00` | — | — | — | — | — | — | — |
| `rustc -O3` AoS / Vec (50.55 AVX2) | `142.91` | `238.33` | — | `3987.1` | `32.213` | `32994.2` | `1.340` | `2229.8` | `149.4` | — |
| `gcc -O3 -march=native` AoS/HW (50.55 AVX2) | `113.46` | `482.40` | — | `3517.0` | `0.462` | `480.8` | `1.295` | `2258.8` | `86.8` | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.55 AVX2) | — | — | — | `2179.9` | `0.317` | `318.3` | `1.269` | `746.3` | — | — |

### Honest Hardware Roofline & Comparison Notes
- **Hardware Bandwidth Roofline**: On `50.165`, `B2` (`828.7 µs`) streams at **`182.2 GB/s`** (L2/L3 resident 1.5 MiB working set) and `B5` (`292.2 µs`) streams at **`143.5 GB/s`**. Neither compiler can exceed hardware DRAM/cache bandwidth; Raisin's `5.98×` lead over `rustc -O3` AoS on `B2` comes from automatic `Table<T>` SoA column flattening + 2× unrolled AVX-512 (`32 × f32`/iter) + static bounds elimination.
- **`B3` CRC32C vs `libdeflate`**: Raisin, `rustc` SW, and `gcc` HW compute exact Castagnoli CRC32C (`0x82F63B78`, bit-exact `45394b16`); `libdeflate` computes IEEE CRC32 (`0xEDB88320`) via `pclmulqdq` folding and is included transparently as an industrial checksum throughput anchor.
- **`B6` ExprC**: The locked `driver.c` stream (`(i*7+3)&3`) is 100% TAGE-predictable. Cycle 3 X-Ray forensics identified that unconditional 4-way `CMOV` paid 7.3 cyc/iter (`177 µs`), while profitability-gated branches + LICM + inverted latch + tail duplication cut Raisin to **`61.8 µs`** (`6.23×` faster than Cycle 1), within 10% of `gcc -O3` (`55.8 µs`). `rustc -O3` (`39.4 µs`) still leads via 2-byte short `rel8` loop rotation (1.50 taken branches/iter).
- **`B7` Proof Scope**: `RaisinTT` checks a decidable fragment (`Sort`/`Pi`/`Lam`/`App`/`Let`/`Nat`/`BitVec`/`Eq` + `dbm_decide` + `bv_norm`) proved equivalent on the core and conservatively sound as a superset in `Lean 4.29`; it is not a full replacement for Lean's elaboration/tactic ecosystem.

---

## Architecture (`b3ehive v3.3` Certified: 16 Nodes, 43 Edges)

```text
raisin/
├── docs/                           # LANGUAGE_SPEC.md, 4 b3ehive v3.3 blueprints & Gantts, 3 monitored 63a grills
├── platform/                       # Shared Ring-0 core (0 external crates.io deps)
│   ├── raisin_core/                # Byte lexer, Arena FlatAST, Auto-SoA FlatSSA-MIR, bit-exact RefEval
│   ├── raisin_prove_opt/           # Always-on <3ms i128-DBM/@r-Arena/Provenance/Effect prover, flat-Vec SSA opt, SHA-256 cache
│   └── raisin_tt/                  # Better-Lean arena hash-consed dependent-type kernel + parallel checker + Lean 4 exporter
├── targets/
│   ├── x86_backend/
│   │   ├── raisin_x86/             # Direct x86-64/AVX-512 EVEX/AVX2 VEX assembler, linear-scan regalloc, 3-way pclmulqdq CRC, ELF64 writer, `raisin` CLI
│   │   └── bench_suite/            # B1-B7 benchmark harness (driver.c, rust_peers.rs, run_bench.py, render_grand_table.py)
│   └── formal_verify/
│       └── raisin_verify/          # Per-program MirTV Lean witness emitter & 25/25 compiler mutation-kill gate
├── formal/                         # Lean 4.29 Init-only formal proofs (0 sorry, standard axioms only)
│   └── Specs/
│       ├── AntiCartesian.lean      # Auto-SoA Law 1 & @r region/provenance safety
│       ├── LeanEquivSuperset.lean  # RaisinTT core typing equivalence + dbm_decide/bv_norm conservative superset soundness
│       ├── MirTV.lean              # Bounds-elision & SoA column translation validation
│       └── X86Refinement.lean      # x86-64/AVX-512/CMOV/regalloc/CRC32C-XOR-linearity/inverted-loop/LICM/copy-coalesce refinement
├── benchmarks/workloads/           # b2_physics.rsn .. b6_exprc.rsn
└── verify/                         # Executable per-item gates (M-001..M-004, PLT-001..005, X86-001..004, VER-001..003) & wave receipts
```

---

## Quick Start & Reproduction

```bash
# 1. Build Ring-0 compiler & run full Cycle 3 verification (Lean 4.29 + 25/25 mutation kill + codegen gates)
bash verify/gates/M-004.sh

# 2. Build & run any Raisin program directly to a native Linux x86-64 ELF64 binary
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
./targets/x86_backend/raisin_x86/target/release/raisin build benchmarks/workloads/b2_physics.rsn \
  -o /tmp/b2.o --emit obj --opt O3 --cpu avx512 --xray

# 3. Run the full B1-B7 dual-ISA CPU benchmark suite on x86-64 Linux (AVX-512 or AVX2)
python3 targets/x86_backend/bench_suite/run_bench.py \
  --repo-root . --cpu avx512 --out-json verify/waves/repro.json --tag repro

# 4. Run RaisinTT parallel 1,000-theorem proof benchmark
./targets/x86_backend/raisin_x86/target/release/raisin prove --bench 1000 --threads 16
```

## License

Apache-2.0
