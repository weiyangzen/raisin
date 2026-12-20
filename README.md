# Raisin

**Raisin** is an Apache-2.0, **Ring-0** (`0` external crates.io dependencies, **`0` Python scripts**) **`.rsn`-first "Better Rust + Better Lean"** systems programming language, formally certified dependent-type proof kernel (`RaisinTT`), 5-way differential test engine (`raisin test --diff`), and direct in-memory **x86-64 / AVX-512 EVEX / AVX2 VEX ELF64** native compiler.

Every piece of Raisin — systems kernels (`fn`, `struct`, `enum`, `match`, Auto-SoA `Table<T>`, `@r` `Arena`, `lease`, `simd<T,N>`), mechanized `RaisinTT` proofs (`theorem ... := by dbm_decide | bv_norm | refl`), and fine-grained `@test` / `@expect_err` / `@expect_trap` test suites — is written natively in **`.rsn`** (`90` `.rsn` files across `stdlib/`, `tests/`, and `benchmarks/workloads/`) and driven exclusively by two Ring-0 native binaries (`raisin` and `raisin-verify`).

Raisin delivers on three fronts simultaneously:
1. **Compilation Speed (vs `rustc` / `gcc` / Anthropic Rattle targets)**: Direct single-pass arena AST → Auto-SoA `FlatSSA-MIR` → `<3 ms` always-on `i128`-DBM/region/provenance/alias prover → direct x86-64/EVEX/VEX machine-code & ELF64 emission (zero LLVM, zero external `cc`/`ld` spawn). On `50.165` (Zen 4), `Raisin v3.3 R4` compiles 300 LOC cold in **`1.04 ms`** (**`44.9×`** faster than `rustc -O0` `46.71 ms`, **`4.49×`** faster than Rattle's 10× target `4.67 ms`, **`51.8×`** faster than `gcc -O3` `53.84 ms`), 2,000 LOC cold in **`4.50 ms`** (**`19.3×`** faster than `rustc -O0`, **`60.8×`** faster than `gcc -O3`), and authenticated SHA-256 incremental rebuilds in **`0.89 ms`** (**`112×`** faster than Rattle's `100 ms` incremental target).
2. **Execution Speed (Auto-SoA + `@r` Arena + Hardware Folding, P1-03 Verified)**: First-class `Table<T>` Auto-SoA column flattening, static `@r` zero-alloc Arenas with physical 64B alignment and overflow guards, overlap-guarded 2× unrolled AVX-512/AVX2 vector loops with exact `{k1}` masked tails, 5/8/11-GPR register allocation, and 3-way parallel hardware `crc32` + `pclmulqdq` polynomial folding — beating idiomatic `rustc -O3` AoS by **`6.62×`** on `B2` Physics (`745.0 µs` at **`202.67 GB/s`** vs `4,931.2 µs`, also beating hand-written `gcc -O3` SoA `748.0 µs`), beating `libdeflate` by **`1.29×`–`1.62×`** on `B3` CRC32C (`0.148 µs` 4 KiB / `119.7 µs` 4 MiB at **`35.05 GB/s`**), beating `rustc`/`gcc`/C Arena on `B4` Fresh 4 KiB Arena (`0.764 µs`, zero heap allocs), and beating `rustc -O3` AoS on `B5` Ray-Sphere by **`1.45×`** on `50.165` (`300.7 µs` at **`139.49 GB/s`**) and **`3.16×`** on `50.55` AVX2 (`745.7 µs` vs `2,358.4 µs`).
3. **Better Lean (`RaisinTT`) + Full Lean 4.29 Equivalence, 142-Cell Rust↔Lean Conformance & Live Pass-Mutation Assurance**: Arena hash-consed de Bruijn dependent-type kernel with deterministic thread-count-invariant checking (`P1-05`), canonical `i128`-DBM (`P1-06`), and `bv_norm` — **`8.86×`** faster than live **Anthropic `AnTT` Core** (`2.41 ms` vs `21.35 ms`), **`58.5×`** faster than live **Anthropic `AnTT` Surface** (`141.04 ms`), and **`798×`** faster than **`Lean 4.29`** (`1,923.03 ms`) on the exact 1:1 exported 1,000 theorems. Mechanized across 8 Lean 4.29 `Init`-only modules (**`361` public / `454` total theorems**, **`0 sorry`**, **`0 ofReduceBool`**, strictly `{propext, Classical.choice, Quot.sound}`), certifying **`142` typed Anti-Cartesian linear cells (`101` reachable + `41` unreachable)** across **`8` multi-hop state machines**, **`102/102`** shared-corpus Rust↔Lean trace conformance (`0` mismatches), **5-way `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` differential testing** on both `50.165` (`1,773` native silicon checks in `696 ms`) and `50.55` (`1,218` native checks in `1,228 ms`), **`84/84`** individually selectable exact-`(ErrorCode, Span)` + compiling-positive-twin regressions + **`34/34`** disk `.rsn` twin pairs, and **`36/36`** genuine live compiler-pass fault-injection mutants killed (`0` survivors, **`120`** total verified kills).

---

## Mechanically Verified Unified Grand Table (`raisin table --verify`)

Rendered and mechanically linted via Ring-0 native `raisin table --verify` (saved in [`verify/GRAND_TABLE.md`](verify/GRAND_TABLE.md)) from live pinned (`taskset -c 0`, ABBA/BAAB interleaved, P1-03 NaN/canary/4 MiB/odd-tail verified) runs on **`50.165`** (`AMD Ryzen 9 7945HX`, Zen 4 AVX-512, `Lean 4.29.0`, `libdeflate`, live built `AnTT`) and **`50.55`** (`AMD EPYC 7B12 64C`, Zen 2 AVX2, `libdeflate`). All 14 comparable numeric columns sit side-by-side in **strictly ONE unified table**, each independently ranked (`🏅` 1st, `🥈` 2nd, `🥉` 3rd, competition ties `1, 1, 3`).

| System / Compiler Version | B1 Cold 300L (ms) ↓ | B1 Cold 2KL (ms) ↓ | B1 Incr (ms) ↓ | B2 SoA Physics (µs) ↓ | B3 CRC 4KiB (µs) ↓ | B3 CRC 4MiB (µs) ↓ | B4 Fresh 4KiB Arena (µs) ↓ | B5 RayTrace (µs) ↓ | B6 ExprC (µs) ↓ | B7 1K Proofs (ms) ↓ | Lean Theorems ↑ | Typed Linear Cells ↑ | Multi-Hop Machines ↑ | Mutation-Kill ↑ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin v3.3 R4 (50.165 AVX-512)** | 🏅 `1.04` | 🏅 `4.50` | 🥈 `0.89` | 🏅 `745.0` | 🏅 `0.148` | 🥈 `119.7` | 🏅 `0.764` | 🥉 `300.7` | `94.2` | 🏅 `2.41` | 🏅 `361` | 🏅 `142` | 🏅 `8` | 🏅 `120` |
| **Raisin v3.3 R4 (50.55 AVX2)** | `4.90` | `16.80` | `4.04` | `1519.2` | `0.280` | `236.6` | `1.432` | `745.7` | `198.7` | 🥉 `8.16` | 🏅 `361` | 🏅 `142` | 🏅 `8` | 🏅 `120` |
| **Raisin NGP-Boost R3 (50.165 AVX-512)** | 🥈 `1.08` | 🥈 `4.57` | 🏅 `0.78` | 🥉 `860.9` | 🥈 `0.149` | 🏅 `115.0` | 🏅 `0.764` | 🏅 `295.8` | 🥉 `71.2` | 🥈 `2.44` | 🥉 `354` | 🏅 `142` | 🏅 `8` | 🥉 `80` |
| **Raisin NGP-Boost R3 (50.55 AVX2)** | `4.96` | `16.58` | 🥉 `2.82` | `1659.5` | `0.264` | `210.4` | `1.266` | `667.9` | `248.4` | `10.65` | 🥉 `354` | 🏅 `142` | 🏅 `8` | 🥉 `80` |
| `Anthropic AnTT` Core Live (`-j 8 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | `21.35` | — | — | — | — |
| `Anthropic AnTT` Surface Live (`-j 16 --no-cache`, 50.165) | — | — | — | — | — | — | — | — | — | `141.04` | — | — | — | — |
| `Anthropic Rattle` Cited Targets (Upstream, 50.165 ref) | 🥉 `4.67` | 🥉 `8.69` | `100.00` | — | — | — | — | — | — | — | — | — | — | — |
| `rustc -O3` AoS / Vec (50.165) | `49.81` | `93.15` | — | `4931.2` | `19.838` | `20328.9` | `0.796` | `435.5` | 🏅 `49.0` | — | — | — | — | — |
| `rustc -O0` Debug (50.165) | `46.71` | `86.92` | — | — | — | — | — | — | — | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.165) | `53.84` | `273.80` | — | `2314.1` | `0.275` | `289.3` | `0.813` | `348.2` | 🥈 `49.4` | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.165) | — | — | — | 🥈 `748.0` | 🥉 `0.191` | 🥉 `194.0` | 🥉 `0.793` | 🥈 `297.1` | — | — | — | — | — | — |
| `Lean 4.29` 1:1 Exported 1K Theorems (50.165) | — | — | — | — | — | — | — | — | — | `1923.03` | — | — | — | — |
| `rustc -O3` AoS / Vec (50.55) | `154.07` | `245.67` | — | `5206.2` | `33.455` | `34263.3` | `1.483` | `2358.4` | `140.9` | — | — | — | — | — |
| `gcc -O3 -march=native` AoS/HW (50.55) | `117.62` | `482.32` | — | `4964.4` | `0.475` | `484.2` | `1.432` | `2314.5` | `119.0` | — | — | — | — | — |
| `gcc -O3` Hand-SoA / `libdeflate` / Arena (50.55) | — | — | — | `1447.9` | `0.339` | `336.9` | `1.319` | `701.0` | — | — | — | — | — | — |

### Honest Comparison & Verification Notes
- **Live Anthropic `AnTT` vs Cited Upstream `anthropics/rattle` ([`verify/rattle_antt_50_165.json`](verify/rattle_antt_50_165.json))**:
  - **Live-measured on `50.165`**: Authentic `anthropics/rattle` `antt` release binary built locally (`514.4 s` fat-LTO build, `55.0 MiB` binary with `libc`/`mimalloc`/`serde_json`/`num-bigint` deps vs Raisin's `~3.5 s` Ring-0 build, `0` external crates). On 1,000 theorems (`--no-cache`): `AnTT Core` = **`21.353 ms`** (`-j 8`), `AnTT Surface` = **`141.043 ms`** (`-j 16`), vs `RaisinTT` **`2.41 ms`** and `Lean 4.29` **`1,923.03 ms`**.
  - **Cited upstream `anthropics/rattle` targets**: `10×` faster than `rustc -O0` cold debug (`4.67 ms` / `8.69 ms` scaled to `50.165`), `<100 ms` incremental target; upstream `zlib` warm `1,880 MiB/s` with a documented `0.21×–0.36×` `libdeflate` fresh-4 KiB alloc cliff; upstream `THREAT_MODEL.md` documents a trusted frontend and `--unproved` disabling safety, whereas Raisin's `<3 ms` prover is always on.
- **Wave-1 & Wave-2 P0/P1 Soundness Closure ([`docs/grills/grill_test_completeness_63a.md`](docs/grills/grill_test_completeness_63a.md))**:
  - Closed all `P0-01`..`P0-04` and `P1-01`..`P1-09`: non-`inout` `ExternMayAlias` overlap-guarded vectorization + exact EVEX `{k1}` masked tail (105 overlap cases × opt × CPU + 20 `mprotect(PROT_NONE)` guard-page tail checks); returned/extern `@r` arena invalidation; `inout Arena` exclusivity; exhaustive op legality + SROA `StructLit`/`enum`/`match`; fail-closed CLI exit-code-2 parsing; 4/4 real corrupted-manifest `coverage --self-test`; NaN-safe (`!isfinite`) + 4 MiB + odd-tail (`513`, `65537`, `131075`) + canary + ABBA/BAAB `driver.c`; `objdump` decoded instruction oracle; deterministic `RaisinTT` batch checking; canonical DBM precedence aligned bit-for-bit across Rust prover, `RaisinTT`, and Lean 4.29; authenticated SHA-256 cache tamper tests; and multi-block Lean 4.29 witness & pipeline refinement (`concrete_multiblock_loop_pipeline_soundness`).
- **Roofline Bandwidth & Scope ([`verify/waves/wave2_xray.md`](verify/waves/wave2_xray.md))**: On `50.165`, `B2` streams at **`202.67 GB/s`** and `B5` at **`139.49 GB/s`**; `B3` computes exact Castagnoli CRC32C (`45394b16` 4 KiB, `524,288`-word 4 MiB verified bit-exact) with `libdeflate` IEEE CRC32 reported transparently as an industrial folding anchor; `RaisinTT` checks a decidable dependent-type + `dbm_decide` + `bv_norm` fragment formally certified against Lean 4.29.

---

## Architecture (`b3ehive v3.3` + `b3elean` Certified: 15 Nodes, Zero Python, Ring-0)

```text
raisin/
├── docs/                           # LANGUAGE_SPEC.md, 4 b3ehive v3.3 blueprints & Gantts, grill baselines
├── stdlib/                         # 8 verified .rsn stdlib modules (math, slice, arena, soa, simd, crc, algorithms, crypto_hash)
├── tests/                          # 77 .rsn tests (34 1-mutation twin pairs, backend, opt, prover, runtime_traps, RaisinTT)
├── benchmarks/workloads/           # b2_physics.rsn .. b6_exprc.rsn (with inline RaisinTT theorems)
├── platform/                       # Shared Ring-0 core (0 external crates.io deps)
│   ├── raisin_core/                # Unified .rsn lexer/parser/Auto-SoA MIR/RefEval + SROA StructLit + enum/match
│   ├── raisin_prove_opt/           # Always-on <3ms i128-DBM/@r-Arena/Alias prover, pass-isolated O2/O3 opt, SHA-256 cache
│   └── raisin_tt/                  # Better-Lean hash-consed kernel + deterministic parallel checker + Lean 4.29 exporter
├── targets/
│   ├── x86_backend/
│   │   ├── raisin_x86/             # Direct x86-64/AVX2/AVX-512 ELF64 compiler + `raisin` CLI (check/build/prove/run/test/bench/table/xray)
│   │   └── bench_suite/            # P1-03 NaN/canary/ABBA driver.c & rust_peers.rs (0 Python scripts)
│   └── formal_verify/
│       └── raisin_verify/          # `raisin-verify` CLI (coverage/conformance/witness/regression/mutate/score; 0 Python scripts)
├── formal/                         # Lean 4.29 Init-only specs & proofs (361 public / 454 total thms, 0 sorry, standard axioms)
│   ├── coverage_obligations.json   # Schema v3 manifest: 142 Anti-Cartesian linear cells across 8 multi-hop machines
│   └── Specs/                      # AntiCartesian, StateMachines, LeanEquivSuperset, MirTV, X86Refinement, PipelineRefinement, TypedCoverage, ConformanceRunner, CoverageOracle
└── verify/                         # 15 zero-Python shell gates, Wave-1/Wave-2 receipts, rattle_antt_50_165.json, GRAND_TABLE.md
```

---

## Quick Start & Reproduction (Zero Python, Ring-0)

```bash
# 1. Run full Wave-2 master gate (0 .py files, 0 external crates, all 14 leaf/wave gates, 36/36 live pass mutants, Grand Table lint)
bash verify/gates/M-003.sh

# 2. Build Ring-0 native `raisin` and `raisin-verify` CLIs (~3s, 0 crates.io deps)
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
cargo build --release --manifest-path targets/formal_verify/raisin_verify/Cargo.toml

# 3. Run 5-way RefEval == Native(Scalar/AVX2/AVX-512) differential suite over stdlib/ & tests/
./targets/x86_backend/raisin_x86/target/release/raisin test --diff --cpu auto

# 4. Run Zero-Python B1-B7 ABBA/BAAB silicon benchmarks & render verified Grand Table (Linux x86-64)
./targets/x86_backend/raisin_x86/target/release/raisin bench --repo-root . --cpu auto --out-json verify/repro.json --tag repro
./targets/x86_backend/raisin_x86/target/release/raisin table --lint-file verify/GRAND_TABLE.md

# 5. Run Lean 4.29 142-cell coverage oracle (+4/4 self-tests), 102-fixture Rust<->Lean conformance, 84 regressions & 36 pass mutants
./targets/formal_verify/raisin_verify/target/release/raisin-verify coverage --self-test
./targets/formal_verify/raisin_verify/target/release/raisin-verify conformance
./targets/formal_verify/raisin_verify/target/release/raisin-verify regression --id M67
./targets/formal_verify/raisin_verify/target/release/raisin-verify mutate
```

## License

Apache-2.0
