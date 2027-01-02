<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin `v1.5-occam` (Wave-26 Blood-Learn Clean-Room Refactor) — Multi-Host Silicon OFAT & Assurance Grand Table

> **Live Multi-Host Silicon Measurements (`Wave-26`, `M-030` + `PLT-029` + `PLT-030` + `VER-027` + `ARM-005` + `X86-026` + `M-031`)**:
> - **Clean-Room Occam Architecture**: Distilled high-ROI compiler verification, mid-end non-SSA GVN/Local DSE/`ConstFloat`, prover precision (`#57`, `#58`, `#59`), ARM64 `d8..d15` scalar FP RA + 16B chunked NEON `4s`/`2d` + native Apple Silicon `raisin-arm64 test --diff`, and hardened 8-field `TestConeSpec` warm caching + single-binary `8*(N+1)`-byte batched `@test` harness into **~78.9K LOC** (`0` crates, `0` `.py`, `0` LLVM) vs `anomalyco/blood` (`0349e79`: `792,060` LOC backend+linker).
> - **3-Host Live Silicon Receipts**: AMD Ryzen 9 7945HX Zen 4 (`192.168.50.228`, AVX-512+VAES+SHA-NI), AMD EPYC 7B12 Zen 2 (`192.168.50.55`, AVX2+SHA-NI, no AVX-512), and Apple Silicon (`aarch64-apple-darwin`, Mach-O `MH_OBJECT`, `0 svc #0`, `0 x18`, NEON `fmla` beating Apple `clang -O2` at `336.74 ms` vs `350.83 ms`).
> - **Lean 4.29 & Fuzz Assurance**: `Proofs.V26OccamSoundness.v26_all_sound` (`0 sorry`, `0 axiom`, `0 native_decide`, external `leanchecker` certified), exhaustive `65,536` `U8` + `196` `I32` + `196` `I64` + `100` `F32` + `100` `F64` + `64` non-SSA MIR fuzz oracle (`0` failures on both Apple Silicon & Zen 4 native diff), and `176/176` live pass mutants killed (`0` survivors).
> - **Verification**: Mechanically linted via `raisin table --lint-file verify/GRAND_TABLE_V150_OCCAM.md` (`1` unified table, competition ranking `1, 1, 3`, independent per-column `🏅 🥈 🥉` medals).

| Configuration / Host | 57-File Stdlib Time (ms) ↓ | Native Test Runs ↑ | Cone Cache Hits ↑ | Batched Binaries ↑ | ARM64 NEON F32 (ms) ↓ | RaisinTT Theorems ↑ | Live Mutants Killed ↑ | Exhaustive Fuzz Pairs ↑ | Compiler LOC ↓ | External Crates ↓ | Lean 4 `sorry` ↓ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Raisin `v1.5-occam` Zen 4 Warm (`50.228`, AVX-512 + `TestConeSpec`)** | 🏅 `1601` | 🏅 `579` | 🏅 `69` | `0` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` Zen 4 VirtualApple (`50.228`, `avx2 -sha`)** | 🥈 `3905` | `174` | 🥉 `0` | 🥉 `27` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` Zen 4 Cold Batched (`50.228`, `scalar+avx2+avx512`)** | 🥉 `4457` | 🏅 `579` | 🥉 `0` | 🏅 `87` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` EPYC 7B12 Warm (`50.55`, AVX2 + `TestConeSpec`)** | `7285` | 🥉 `348` | 🏅 `69` | `0` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` EPYC 7B12 Cold Batched (`50.55`, `scalar+avx2`)** | `16146` | 🥉 `348` | 🥉 `0` | 🥈 `54` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` EPYC VirtualApple (`50.55`, `avx2 -sha`)** | `17163` | `174` | 🥉 `0` | 🥉 `27` | — | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| **Raisin `v1.5-occam` Apple Silicon (`aarch64-apple-darwin`, `d8..d15` + NEON)** | — | `72` | — | — | 🏅 `336.74` | 🏅 `565` | 🏅 `176` | 🏅 `66128` | 🏅 `78900` | 🏅 `0` | 🏅 `0` |
| Apple `clang -O2` (`aarch64-apple-darwin`, 65K×2000 F32 Dot Reference) | — | — | — | — | 🥈 `350.83` | — | — | — | — | — | — |
| `anomalyco/blood` (`0349e79` Backend+Linker Structural Reference) | — | — | — | — | — | `0` | `0` | `0` | `792060` | — | — |
