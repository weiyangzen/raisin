# Cycle 1 (`Parent P0`) X-Ray Forensics & NGP Bottleneck Diagnosis

## 1. Verified Cycle 1 Single-Table Grand Table (`50.165` AMD Ryzen 9 7945HX, AVX-512)

Generated mechanically by `render_grand_table.py --verify` (`table_count == 1`, independent per-column `🏅 🥈 🥉`).

| System / Compiler Version | B1 Cold 300L (ms) ↓ | B1 Cold 2KL (ms) ↓ | B1 Incr (ms) ↓ | B2 SoA Physics (µs) ↓ | B3 CRC 4KiB (µs) ↓ | B3 CRC 4MiB (µs) ↓ | B4 Fresh 4KiB Arena (µs) ↓ | B5 RayTrace (µs) ↓ | B6 ExprC (µs) ↓ | B7 1K Proofs (ms) ↓ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin Cycle 1 (P0, AVX-512)** | 🏅 `1.04` | 🏅 `4.41` | 🏅 `0.79` | 🏅 `1409.2` | 🥉 `0.634` | 🥉 `644.1` | `3.460` | 🏅 `297.0` | 🥉 `384.8` | 🏅 `2.32` |
| `rustc -O3` (Idiomatic AoS / Vec) | `49.70` | `92.44` | — | `7133.4` | `19.839` | `20337.1` | 🥈 `0.805` | `432.1` | 🏅 `40.9` | — |
| `rustc -O0` (Debug Baseline) | 🥉 `46.99` | 🥉 `86.69` | — | — | — | — | — | — | — | — |
| `gcc -O3 -march=native` (AoS / malloc) | `53.30` | `271.77` | — | 🥉 `3385.0` | 🥈 `0.275` | 🥈 `289.3` | 🥈 `0.805` | 🥉 `344.4` | 🥈 `56.6` | — |
| `gcc -O3 -march=native` (Hand-SoA / Arena Ceiling) | — | — | — | 🥈 `1518.4` | 🏅 `0.190` | 🏅 `193.0` | 🏅 `0.801` | 🥈 `301.0` | — | — |
| `Lean 4.29` (1:1 Exported 1K Theorems) | — | — | — | — | — | — | — | — | — | 🥈 `1864.52` |
| `Anthropic Rattle` (Published Target Anchor) | 🥈 `4.70` | 🥈 `8.67` | 🥈 `100.00` | — | — | — | — | — | — | — |

### Cross-CPU Portability Check (`50.55` AMD EPYC 7B12 64C, `--cpu avx2`)
- `B2 Physics`: Raisin `1,953.1 µs` (`77.31 GB/s`) beats Rust AoS `5,677.5 µs` (**`2.91×`**), C AoS `5,296.3 µs` (**`2.71×`**), AND C Hand-SoA `1,997.6 µs` (**`1.02×`**).
- `B5 RayTrace`: Raisin `676.6 µs` (`61.99 GB/s`) beats Rust AoS `2,559.1 µs` (**`3.78×`**), C AoS `2,305.7 µs` (**`3.41×`**), AND C Hand-SoA `776.0 µs` (**`1.15×`**).
- `B3/B4/B6`: Identical scalar stack-spill pattern (`63.2%–67.8%` stack memory ops).

## 2. X-Ray Forensics Diagnosis (Load-Bearing Strengths vs. Top Bottlenecks)

### Load-Bearing Strengths to Protect ("扬长" Non-Regression Floors)
1. **Compile Speed**: 300L cold `1.04 ms` (`4.5×` faster than Rattle 10×-Rust goal), incremental `0.79 ms` (`126×` faster than `<100ms` goal).
2. **Better-Lean `RaisinTT`**: `2.32 ms` wall (`0.63 ms` kernel) vs `Lean 4.29` `1,864.5 ms` (**`803×` faster**), backed by `0`-sorry Lean 4 equivalence & conservative superset proof (`LeanEquivSuperset.lean`).
3. **Auto-SoA AVX-512/AVX2 Codegen**: `B2` (`107–150 GB/s`, `5.06×` Rust AoS) and `B5` (`141 GB/s`, beats hand-tuned C SoA on both CPUs!).
4. **Formal & Mutation Soundness**: 4/4 Lean 4.29 modules `0 sorry` (`[propext, Quot.sound]` only), `16/16` compiler mutations killed.

### Top 4 Measured Bottlenecks to Attack in Cycle 2 ("避短" OFAT Hypotheses)
| ID | Bottleneck (Measured X-Ray Evidence) | Root Cause | Cycle 2 OFAT Hypothesis & Expected Gain |
|---|---|---|---|
| **H2.1** | `B3` (`67.7%` spills, `644 µs`), `B4` (`67.8%` spills, `3.46 µs`), `B6` (`63.2%` spills, `385 µs`) | `lower_x86.rs` spills EVERY scalar VReg to `[rbp-xx]` on every MIR instruction! | **Physical GPR Linear-Scan Register Allocator (`rbx, r12..r15, r8..r11, rsi, rdi, rdx`) + Direct Register-to-Register MIR Lowering + Immediate ALU Encoding** (`add r, imm`, `cmp r, imm`, `shl r, imm`, `imul r, r, imm`). Expected: **4×–10× speedup on B3/B4/B6**, cutting stack spills from `67%` to `<5%`! |
| **H2.2** | `B6` (`385 µs`, `14` branches) uses 3 sequential `if/else if` branch chains per element | Branch misprediction + jump chain overhead on pseudo-random 4-way opcodes | **Compact Switch/Branchless `CMOV` + Register-Pinned Hot-Loop Lowering** (`cmov` on pure value-selecting `if/else` + immediate comparisons!). Expected: match/beat Rust `40.8 µs` & C `56.6 µs`! |
| **H2.3** | `B3` (`644 µs`, `6.51 GB/s`) limited by single-stream 3-cycle `crc32` serial latency | Single `crc32` accumulator cannot exploit Zen 4's 3-cycle latency / 1-cycle throughput pipeline | **4× Unrolled + 3-Way Parallel Hardware `crc32` + `pclmulqdq` Polynomial Folding** (`vpclmulqdq` / `pclmulqdq` + 3 independent `crc32` streams!). Expected: `< 160 µs` on 4 MiB (`> 26 GB/s`, beating BOTH `c_hw` `289 µs` AND `libdeflate` `193 µs`!!). |
| **H2.4** | `B1 2,000 LOC` cold compile `4.41 ms` (`2.0×` faster than Rattle 10×-Rust goal; target `>= 3.0×`, i.e., `< 2.8 ms`!) | `mir_us=1316` + `opt_us=593` + `prove_us=331` due to per-function `HashMap`/`HashSet` allocations | **Flat `Vec`-Indexed Optimizer/Prover Tables (Zero `HashMap`/`HashSet` in hot loops)** + Single-Pass Copy Elimination. Expected: `2KL` cold `< 2.2 ms` (`> 3.9×` faster than Rattle 10×-Rust goal!). |
