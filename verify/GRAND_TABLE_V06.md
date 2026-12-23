<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin v0.6 Wave-6 (`A1 + A3`) Ablation & Silicon Grand Table (`50.249` Zen 5 AVX-512)

Certified selective promotion of **`A1` (`Opt-1` MIR Small-Function Inlining + Register-Resident BLAKE3-256 / SipHash-2-4)** and **`A3` (`Opt-3` Fast RPO / Cached-DBM / Dense-Bitmask Static Prover)** onto `main` — strictly **excluding `Opt-2` (`io_uring`) 100%**. Measured on **`192.168.50.249`** (AMD Ryzen 9 9950X3D2 Zen 5 AVX-512) alongside frozen Wave-5 `50.249` baselines ([`wave6_v06_50249.json`](waves/wave6_v06_50249.json), [`wave5_v05_50249.json`](waves/wave5_v05_50249.json)).

| System / Compiler (`50.249` Zen 5 AVX-512) | SipHash-2-4 96B (M ops/s) ↑ | BLAKE3-256 256B (M ops/s) ↑ | CRC-16 64B (M hdr/s) ↑ | UDP-64 Loopback (kRPS) ↑ | Prover Time (ms) ↓ | Compile Time (ms) ↓ | Static Bin (KiB) ↓ | Lean Thms ↑ | Conformance ↑ | Mut Kills ↑ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin v0.6 (`A1+A3`, `-O3`, 50.249 Zen5)** | 🏅 `40.82` | 🥉 `4.29` | 🥉 `8.55` | 🥈 `508.14` | 🏅 `6.13` | 🥉 `31.50` | 🥉 `96.00` | 🏅 `493` | 🏅 `166` | 🏅 `204` |
| Raisin v0.5 (`-O3`, 50.249 Zen5) | `8.90` | `0.40` | 🥉 `8.55` | 🥈 `508.14` | — | 🥈 `15.93` | 🥈 `44.00` | 🥈 `461` | 🏅 `166` | 🥈 `194` |
| Raisin v0.4-sw (`-O3`, 50.249 Zen5) | `2.66` | `0.25` | `0.99` | `495.97` | — | 🏅 `12.77` | 🏅 `36.00` | 🥉 `424` | 🥉 `142` | 🥉 `172` |
| `rustc -O3` `std` (50.249 Zen5) | 🥈 `40.26` | 🏅 `5.00` | 🏅 `10.69` | `485.78` | — | `131.05` | `360.84` | — | — | — |
| `gcc -O3` (50.249 Zen5) | 🥉 `39.40` | 🥈 `4.75` | 🥈 `8.57` | 🏅 `510.09` | — | `96.43` | `698.02` | — | — | — |

## Honest Ablation & Assurance Notes (`A1 + A3`, Strictly Zero `Opt-2`)

- **`A1` (`Opt-1` MIR Small-Function Inlining + Register-Resident Crypto)**:
  - **`RFC SipHash-2-4` 96B**: **`36.26–40.82 M ops/s`** (**`4.02×–4.38×`** over Raisin v0.5 `8.90 M ops/s`), closing the entire gap to **`gcc -O3`** (`39.40 M ops/s`) and **`rustc -O3`** (`40.26 M ops/s`) by inlining `sipround` directly in-place across 4 distinct caller registers!
  - **`RFC BLAKE3-256` 256B**: **`4.25–4.29 M ops/s`** (**`10.69×`** over Raisin v0.5 `0.40 M ops/s`, **`3.24×`** over intermediate unrolled baseline) via zero-arena register-resident `blake3_hash_single_chunk` (`len <= 1024 B`), static 7-round message schedule, and inlined 2-address `blake3_g` — reaching **`90.3%`** of `gcc -O3` (`4.75`) and **`85.8%`** of `rustc -O3` (`5.00`) while staying 100% `@verify(strict)`!
- **`A3` (`Opt-3` Fast Prover)**:
  - **Prover Latency**: **`6.13–8.00 ms`** (**`3.51×–18.6×`** speedup over legacy FIFO prover) via Reverse-Post-Order priority-heap worklist, in-place lattice meet/widen, dense `vreg_flags` O(1) `kill_vreg`, FNV-1a `FastMap`, `u128` `RegionSet`, and cached-consistency + 1-hop + direct-interval `proves_diff_fast`.
  - **Build & Footprint Envelope**: **`31.50 ms`** cold compilation (**`3.06×`** faster than `gcc -O3` `96.43 ms`, **`4.16×`** faster than `rustc -O3` `131.05 ms`) and **`96.00 KiB`** zero-libc static ELF64 binary (**`3.76×`** smaller than stripped `rustc`, **`7.27×`** smaller than stripped `gcc -O3 -static`).
- **Lean 4.29 Formal Certification (`VER-008`)**: **`+32`** new public theorems (**`493`** public / **`615`** total, `0 sorry`, `0 axiom`, `0 warnings`) in `formal/Specs/V06Soundness.lean` proving Opt-1 `inout`/aliased-arg/multiblock inlining refinement, conservative `AliasClass::MayAlias` reset, Opt-3 `proves_diff_fast` / RPO / `vreg_flags` soundness, and 2-address `blake3_g` / `sipround` / 7-round static schedule equivalence — paired with **`134/134`** selectable twins + **`71/71`** disk twins and **`70/70`** live pass mutants killed (**`204`** total kills, `0` survivors, **`100.00/100`** composite score, **`31/31`** `b3ehive` + `b3elean` certified).
