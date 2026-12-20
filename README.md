<div align="center">

# 🍇 Raisin

**Better Rust + Better Lean — Unified `.rsn` Systems Language, Formal Proof Kernel & Direct Native x86-64 / AVX-512 Compiler**

[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0%20(MIT%20No%20Claude)-crimson.svg)](LICENSE)
[![Ring-0 Dependencies](https://img.shields.io/badge/Ring--0-0%20External%20Crates-2ea44f.svg)](#architecture)
[![Zero Python](https://img.shields.io/badge/Toolchain-0%20Python%20Files-0969da.svg)](#quick-start)
[![Lean 4.29](https://img.shields.io/badge/Lean%204.29-361%20Theorems%20%C2%B7%200%20sorry-8957e5.svg)](#formal-assurance--differential-testing)
[![Silicon Verified](https://img.shields.io/badge/Silicon-Zen%204%20AVX--512%20%26%20EPYC%20AVX2-f97316.svg)](#unified-benchmark--assurance-grand-table)
[![b3ehive Certified](https://img.shields.io/badge/b3ehive%20v3.3-15%2F15%20Certified-14b8a6.svg)](docs/00_Master_Blueprint.md)

[Why Raisin](#why-raisin) · [Unified `.rsn` Showcase](#unified-rsn-in-60-seconds) · [Developer Guide](docs/GUIDE.md) · [Grand Table](#unified-benchmark--assurance-grand-table) · [Architecture](#architecture) · [Quick Start](#quick-start) · [License (MITNC)](#license)

</div>

---

**Raisin** is a **Ring-0** (`0` crates.io dependencies, `0` LLVM, `0` Python scripts) systems programming language and proof kernel where **systems kernels, mechanized theorems, and fine-grained differential tests all live natively in `.rsn`**.

It compiles directly in memory from `.rsn` → Arena AST → Auto-SoA `FlatSSA-MIR` → `<3 ms` always-on `i128`-DBM/Region/Alias Prover → direct **x86-64 / VEX AVX2 / EVEX AVX-512 ELF64** machine code (`ET_EXEC` & `ET_REL`) — driven exclusively by two ~2 MiB native binaries (`raisin` and `raisin-verify`).

---

## Why Raisin

- **⚡ Sub-5 ms Direct Native Compilation (No LLVM, No `cc`/`ld` Spawn)**
  Compiles 300 LOC cold in **`1.04 ms`** (**`44.9×`** faster than `rustc -O0`, **`4.49×`** faster than Rattle's `10×` target), 2,000 LOC cold in **`4.50 ms`** (**`19.3×`** faster than `rustc -O0`, **`60.8×`** faster than `gcc -O3`), and authenticated SHA-256 incremental rebuilds in **`0.89 ms`** (**`112×`** faster than Rattle's `<100 ms` target).
- **🚀 Hardware-Roofline Execution with Zero Small-Payload Cliff**
  First-class `Table<T>` **Auto-SoA** column flattening, static `@r` zero-alloc **Arenas** (64 B physical alignment + overflow traps), overlap-guarded 2× unrolled AVX-512/AVX2 loops with exact `{k1}` masked tails, and 3-way hardware `crc32` + `pclmulqdq` folding:
  - **B2 SoA Physics**: **`745.0 µs`** (**`202.67 GB/s`** on Zen 4) — **`6.62×`** faster than idiomatic `rustc -O3` AoS (`4,931.2 µs`), beating even hand-written `gcc -O3` SoA (`748.0 µs`).
  - **B3 Castagnoli CRC32C**: **`0.148 µs`** (4 KiB) / **`119.7 µs`** (4 MiB, **`35.05 GB/s`**) — **`1.29×–1.62×`** faster than `libdeflate` and **`2.42×`** faster than `gcc -O3` HW `crc32q`.
  - **B4 Fresh 4 KiB Arena**: **`0.764 µs`** (zero heap allocs) — beats `rustc` `Vec`, `gcc` `malloc`, and manual C Arena, eliminating Rattle's `0.21×` fresh-4 KiB allocation cliff.
  - **B5 Ray-Sphere Packet**: **`300.7 µs`** (**`139.49 GB/s`** on Zen 4) and **`745.7 µs`** on EPYC AVX2 (**`3.16×`** faster than `rustc -O3` AoS `2,358.4 µs`).
- **🔬 Better Lean (`RaisinTT`) + End-to-End Lean 4.29 Certification**
  Hash-consed de Bruijn dependent-type kernel with deterministic thread-count-invariant parallel checking, canonical `i128`-DBM (`dbm_decide`), and bitvector normalization (`bv_norm`):
  - **B7 1,000-Theorem Batch**: **`2.41 ms`** — **`8.86×`** faster than live **Anthropic `AnTT` Core** (`21.35 ms`), **`58.5×`** faster than live **Anthropic `AnTT` Surface** (`141.04 ms`), and **`798×`** faster than **`Lean 4.29`** (`1,923.03 ms`) on the exact 1:1 exported theorems.
  - **Formal Kernel & Live Verification**: **`361`** public (**`454`** total) `Init`-only Lean 4.29 theorems (`0 sorry`, `{propext, Classical.choice, Quot.sound}` only), **`142`** typed Anti-Cartesian linear cells across **`8`** multi-hop state machines, **`102/102`** shared-corpus Rust↔Lean trace conformance (`0` mismatches), **5-way `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` differential execution**, **`84/84`** selectable exact-code twin regressions + **`34/34`** disk `.rsn` twin pairs, and **`36/36`** live compiler-pass fault-injection mutants killed (`0` survivors, **`120`** total kills).

---

## Unified `.rsn` in 60 Seconds

Systems kernels, Auto-SoA layouts, zero-alloc `@r` Arenas, mechanized `RaisinTT` theorems, and differential `@test` harnesses live cleanly in **one `.rsn` language** — zero inline string hacks, zero Python glue:

```rust
module physics_and_proofs;

// 1. Native RaisinTT proofs checked deterministically & exportable 1:1 to Lean 4.29
theorem soa_stride_bytes : (3 * 4 + 3 * 4 + 3 * 4) == 36 := by refl;
theorem xor_roundtrip(a: u32, mask: u32) : ((a ^ mask) ^ mask) == a := by bv_norm;
theorem loop_in_bounds : dbm([(0, 1, -1), (1, 2, 0)] |- (0, 2, -1)) := by dbm_decide;

// 2. Law-1 Auto-SoA Table<Particle>: flattened into contiguous 64B-aligned columns
struct Vec3 { x: f32, y: f32, z: f32 }
struct Particle { pos: Vec3, vel: Vec3, mass: f32 }

@fast_math
@export("raisin_physics_step")
fn physics_step(n: u64, dt: f32, p: inout Table<Particle>) -> void
    effect(pure)
    requires(p.len >= n)
{
    // Always-on <3ms prover eliminates 100% of bounds checks & certifies AVX-512/AVX2 vectorization
    for i in 0..n {
        p[i].pos.x = p[i].pos.x + p[i].vel.x * dt;
        p[i].pos.y = p[i].pos.y + p[i].vel.y * dt;
        p[i].pos.z = p[i].pos.z + p[i].vel.z * dt;
    }
}

// 3. First-class @test executed differentially across RefEval(O0/O2/O3) == Native(Scalar/AVX2/AVX-512)
@test
fn test_physics_arena_zero_alloc() -> u64 effect(pure) {
    arena scratch(65536u64) {
        let p = scratch.alloc_table::<Particle>(17u64); // Odd length exercises EVEX {k1} masked tail
        for i in 0..17u64 {
            p[i].pos.x = 1.0f32;
            p[i].vel.x = 2.0f32;
        }
        physics_step(17u64, 0.5f32, p);
        if p[16u64].pos.x == 2.0f32 { return 0u64; }
    }
    return 1u64;
}
```

### Language Ergonomics & Developer Guide

New to `.rsn`? Read the **[10-Minute Language Usability & Developer Guide (`docs/GUIDE.md`)](docs/GUIDE.md)** and run the verified starter programs in [`examples/`](examples/):

- **Zero-Ceremony Safety**: No Rust `'a` lifetime annotations or borrow-checker fighting — lexical `arena ws(cap) { ... }`, `lease(a) { ... }`, `a.reset()`, and `inout` exclusivity handle memory statically.
- **Gradual Verification (`@verify(strict)` vs `@verify(checked)`)**: Write `requires(s.len >= n)` for zero-cost statically proven hot paths, or add `@verify(checked)` while prototyping to get safe automatic runtime trap checks instead of UB.
- **Explicit, Predictable Syntax**: Explicit widths & wrapping (`+%`, `-%`, `*%`), `.len` field access, strict boolean conditions, local SROA structs (`Table<T>` across functions), exhaustive `match`, and a 10-entry **Compiler Error → 1-Line Fix** cookbook in [`docs/GUIDE.md`](docs/GUIDE.md#4-common-compiler-errors--1-line-fixes).
- **Runnable Starters**:
  - [`examples/01_basics_types_and_match.rsn`](examples/01_basics_types_and_match.rsn) — types, SROA structs, exhaustive `match`, `@verify(strict)` vs `@verify(checked)`, `main()`, `@test`
  - [`examples/02_arena_soa_and_simd.rsn`](examples/02_arena_soa_and_simd.rsn) — Auto-SoA `Table<T>`, portable `v8f32` SIMD, lexical `arena`, `lease`, `reset()`, C-ABI `@export`
  - [`examples/03_proofs_traps_and_lean.rsn`](examples/03_proofs_traps_and_lean.rsn) — inline `RaisinTT` `theorem ... := by ...;` proofs, Lean 4.29 export, `@expect_trap`
- **Honest Scope & Self-Hosting**: See [`docs/GUIDE.md#5`](docs/GUIDE.md#5-honest-current-scope-v02--self-hosting-roadmap) for current v0.2 boundaries (no `String`/`Vec`/generics/multi-file `import` yet; Ring-0 Rust host compiler today with a 5-step path to full 3-stage self-hosting).

---

## Unified Benchmark & Assurance Grand Table

Mechanically rendered and verified via Ring-0 native `raisin table --verify` (canonical output saved in [`verify/GRAND_TABLE.md`](verify/GRAND_TABLE.md)) from live pinned (`taskset -c 0`, ABBA/BAAB interleaved, `P1-03` NaN/canary/4 MiB/odd-tail verified) measurements on:
- **`50.165`**: AMD Ryzen 9 7945HX (16C/32T Zen 4, **AVX-512**), `Lean 4.29.0`, `libdeflate`, live built `anthropics/rattle` `AnTT`.
- **`50.55`**: AMD EPYC 7B12 (64C Zen 2, **AVX2**), `libdeflate`.

All 14 comparable numeric metrics sit side-by-side in **one single unified table**; every column is independently ranked (`🏅` 1st, `🥈` 2nd, `🥉` 3rd, competition ranking `1, 1, 3`).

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

<details>
<summary><b>Honest Engineering Notes, Hardware Roofline & Comparison Scope</b></summary>

- **Live `AnTT` vs Cited Upstream `Rattle` ([`verify/rattle_antt_50_165.json`](verify/rattle_antt_50_165.json))**:
  - Built authentic `anthropics/rattle` `antt` release binary locally on `50.165` (`514.4 s` fat-LTO build, `55.0 MiB` binary with `libc`/`mimalloc`/`serde_json`/`num-bigint` deps vs Raisin's `~3.5 s` Ring-0 build with `0` crates.io deps). Live 1,000-theorem (`--no-cache`): `AnTT Core` = `21.353 ms` (`-j 8`), `AnTT Surface` = `141.043 ms` (`-j 16`), vs `RaisinTT` `2.41 ms` and `Lean 4.29` `1,923.03 ms`.
  - Upstream Rattle compiler targets (`10×` faster than `rustc -O0` cold debug, `<100 ms` incremental) are scaled transparently to `50.165`'s measured `rustc -O0`. Upstream `THREAT_MODEL.md` notes a trusted frontend and `--unproved` dropping safety; Raisin keeps its `<3 ms` prover always on.
- **Hardware Bandwidth Roofline ([`verify/waves/wave2_xray.md`](verify/waves/wave2_xray.md))**:
  - On `50.165` (Zen 4), `B2` streams at **`202.67 GB/s`** (`0.00` parity error across `[513, 65536, 65537]` + untouched columns + canary tails) and `B5` at **`139.49 GB/s`**.
  - On `B3`, Raisin, `rustc`, and `gcc` HW compute bit-exact Castagnoli CRC32C across 12 lengths (`0..524,288` words, 4 KiB `45394b16`, 4 MiB verified); `libdeflate` computes IEEE CRC32 as a transparent industrial folding anchor.
- **Formal Scope**: `RaisinTT` certifies a fast decidable dependent-type + `dbm_decide` + `bv_norm` fragment proven sound/conservative against Lean 4.29 rather than replacing Lean's general interactive tactic ecosystem.

</details>

---

## Formal Assurance & Differential Testing

Every P0/P1 soundness defect archived in [`docs/grills/grill_test_completeness_63a.md`](docs/grills/grill_test_completeness_63a.md) is closed and continuously verified:

- **5-Way Native Differential Engine (`raisin test --diff`)**: Executes the full `.rsn` stdlib & test corpus comparing `RefEval(O0/O2/O3)` == `Native(Scalar/AVX2/AVX-512)` on exact 64-bit return bits, `SIGILL`/`SIGFPE` traps, 30 seeded random `.rsn` programs, 105 overlapping-view SIMD cases (`-VL..+VL`), 31 CRC32C lengths (`0..1025`), 5/8/11-GPR SysV ABI callee-saved canaries, 20 `mprotect(PROT_NONE)` guard-page EVEX `{k1}` masked load/store tails, and 4/4 authenticated SHA-256 cache tamper tests (`1,773` native silicon checks in **`696 ms`** on `50.165`; `1,218` checks in **`1,228 ms`** on `50.55`).
- **Lean 4.29 Formal Kernel & Rust↔Lean Conformance (`raisin-verify`)**:
  - `361` public (`454` total) `Init`-only Lean 4.29 theorems (`0 sorry`, `227` exact-set `#print axioms` audits, `4/4` corrupted-manifest negative self-tests in `coverage --self-test`).
  - `102/102` shared TSV trace-conformance fixtures (`24` DBM graphs including canonical `P1-06` edge-order parity, `48` `BitVec32/64` ops, `12` `RaisinTT` binder/shift/WHNF cases, `18` StateMachine transitions) + 142-cell partition (`101` reachable + `41` unreachable proofs) with **`0` mismatches**.
  - Multi-block `if/else` per-program Lean 4.29 MirTV witnesses (`raisin-verify witness`) + multi-block loop/memory 4-stage pipeline refinement (`concrete_multiblock_loop_pipeline_soundness`).
- **Live Compiler-Pass Fault Injection (`raisin-verify mutate`)**: Injects **36 concrete faults** across Frontend/Typeck (`11`), Static Prover (`8`), SSA Optimizer (`9`), and `RaisinTT` (`8`) against the real 90-file `.rsn` corpus — **`36/36` killed, `0` survivors**, paired with **`84/84`** individually selectable exact-`(ErrorCode, Span)` + compiling-positive-twin regressions and **`34/34`** disk `.rsn` twin pairs.

---

## Architecture

```mermaid
flowchart LR
    RSN[".rsn Unified Source<br/>(Systems + Theorems + @test)"] --> CORE["raisin_core<br/>Lexer · AST · Auto-SoA MIR · RefEval"]
    CORE --> PROVE["raisin_prove_opt<br/><3ms DBM/Arena/Alias Prover<br/>O2/O3 SSA Opt · SHA-256 Cache"]
    CORE --> TT["raisin_tt<br/>Hash-Consed Dependent Kernel<br/>dbm_decide · bv_norm · Lean Export"]
    PROVE --> X86["raisin_x86 (raisin CLI)<br/>REX/VEX/EVEX Encoder · 3-Way pclmulqdq<br/>ET_EXEC / ET_REL ELF64 · 5-Way Diff & Bench"]
    TT --> VER["raisin_verify (raisin-verify CLI)<br/>142-Cell Coverage · 102-Fixture Conformance<br/>Multi-Block Witnesses · 36-Mutant Fault Injection"]
    VER --> LEAN["formal/Specs/*.lean<br/>Lean 4.29 Init-Only Kernel<br/>361 Public Theorems · 0 sorry"]
```

```text
raisin/
├── examples/                       # 3 runnable starter walkthroughs (basics/match, Arena+SoA+SIMD, proofs+traps)
├── stdlib/                         # 8 verified .rsn stdlib modules (math, slice, arena, soa, simd, crc, algorithms, crypto_hash)
├── tests/                          # 77 .rsn tests (34 1-mutation twin pairs, backend, opt, prover, runtime_traps, RaisinTT)
├── benchmarks/workloads/           # b2_physics.rsn .. b6_exprc.rsn (with inline RaisinTT theorems)
├── platform/                       # Shared Ring-0 core (0 external crates.io dependencies)
│   ├── raisin_core/                # Unified .rsn lexer/parser/Auto-SoA MIR/RefEval + SROA StructLit + enum/match
│   ├── raisin_prove_opt/           # Always-on <3ms i128-DBM/@r-Arena/Alias prover, pass-isolated O2/O3 opt, SHA-256 cache
│   └── raisin_tt/                  # Better-Lean hash-consed kernel + deterministic parallel checker + Lean 4.29 exporter
├── targets/
│   ├── x86_backend/
│   │   ├── raisin_x86/             # `raisin` CLI (check / prove / build / run / test / bench / table / xray)
│   │   └── bench_suite/            # P1-03 NaN/canary/ABBA driver.c & fair rust_peers.rs (0 Python scripts)
│   └── formal_verify/
│       └── raisin_verify/          # `raisin-verify` CLI (coverage / conformance / witness / regression / mutate / score)
├── formal/                         # Lean 4.29 Init-only specs & proofs (8 modules + ConformanceRunner + CoverageOracle)
├── docs/                           # GUIDE.md (developer ergonomics), LANGUAGE_SPEC.md, 4 b3ehive v3.3 blueprints & Gantts
└── verify/                         # 15 zero-Python shell gates, dual-host receipts, wave2_xray.md, GRAND_TABLE.md
```

---

## Quick Start

Zero Python. Zero crates.io downloads. Clean release build takes **~3 seconds** on Rust stable:

```bash
# 1. Build Ring-0 native CLIs (`raisin` & `raisin-verify`)
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
cargo build --release --manifest-path targets/formal_verify/raisin_verify/Cargo.toml

# 2. Run the full 15-gate closure suite (0 .py files, 0 external crates, 0 sorry, 36/36 pass mutants, Grand Table lint)
bash verify/gates/M-003.sh

# 3. Compile any .rsn file directly to x86-64/AVX-512 ELF64 with compile-phase X-Ray
./targets/x86_backend/raisin_x86/target/release/raisin build \
  benchmarks/workloads/b2_physics.rsn -o /tmp/b2.o --emit obj --opt O3 --cpu avx512 --xray

# 4. Run 5-way RefEval == Native(Scalar/AVX2/AVX-512) differential test engine over stdlib/ & tests/
./targets/x86_backend/raisin_x86/target/release/raisin test --diff --cpu auto

# 5. Run Zero-Python B1-B7 ABBA/BAAB silicon benchmarks (Linux x86-64) & lint Grand Table
./targets/x86_backend/raisin_x86/target/release/raisin bench --repo-root . --cpu auto --out-json verify/repro.json --tag repro
./targets/x86_backend/raisin_x86/target/release/raisin table --lint-file verify/GRAND_TABLE.md

# 6. Run Lean 4.29 coverage (+4/4 self-tests), Rust<->Lean conformance, selectable regressions & pass-mutation harness
./targets/formal_verify/raisin_verify/target/release/raisin-verify coverage --self-test
./targets/formal_verify/raisin_verify/target/release/raisin-verify conformance
./targets/formal_verify/raisin_verify/target/release/raisin-verify regression --id M67
./targets/formal_verify/raisin_verify/target/release/raisin-verify mutate
```

---

## License

**MIT + NO CLAUDE License (`MITNC-1.0`)** — `SPDX-License-Identifier: LicenseRef-MITNC-1.0`

Copyright © 2026 **weiyangzen**. See [`LICENSE`](LICENSE) for the full text.

> Free to use, copy, modify, merge, publish, distribute, sublicense, and/or sell under MIT terms — **excluding Anthropic, PBC, its Affiliates, crawlers (`ClaudeBot`, `Claude-Web`, `Claude-User`, `Claude-SearchBot`, `anthropic-ai`), models (`Claude`, `Claude Code`), and any party acting on their behalf**, against whom all rights and TDM opt-outs are expressly reserved under Section 2 (`NO CLAUDE EXCLUSION`).
