<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin v0.7.1 Wave-8 — Pure-`.rsn` Native Lean 4.29 Independent Kernel Checker (`raisin-lean`) OFAT Ablation Grand Table (`50.249` Zen 5)

Certified `b3ehive v3.3` Wave-8 (**Raisin v0.7.1**) release of **`raisin-lean`** ([`tools/raisin_lean/*.rsn`](../tools/raisin_lean/main.rsn)): a **100% pure-`.rsn` zero-libc freestanding x86-64 ELF64 independent Lean 4.29 kernel proof checker** (7 modules, `0` external shared libraries, `448 KiB` static binary, `--strict-axioms` exact AST pinning, 9 universal symbolic Peano equations + 6 hardware SHA-NI 256-bit SHA-256 transitive structural Merkle pins, complete normal/reflexive/mutual/nested inductive & recursor verifier). Measured pinned (`taskset -c 0`, 5-run median) on **`192.168.50.249`** (AMD Ryzen 9 9950X3D2 Zen 5) across **all 4 real Lean 4.29 kernel exports** (`11,197` total transitive declarations, `7.32M` hash-consed `Expr` nodes, including the self-certifying `V071Soundness` loop; [`wave8_v071_50249.json`](waves/wave8_v071_50249.json)).

| Kernel Arm / Configuration | Cold Compile (ms ↓) | Bin/Lib Size (KiB ↓) | Shared Libs (↓) | Torture (/39 ↑) | V06 2,125d (ms ↓) | V07 2,689d (ms ↓) | AntiCart 4,309d (ms ↓) | V071 Self-Cert 2,074d (ms ↓) | Total 4-Exp (ms ↓) | Throughput (decls/s ↑) | Peak RSS V071 (KiB ↓) | Peak RSS AntiCart (KiB ↓) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **raisin-lean (O3 AVX-512 Full)** | 916.0 | 🥉 448.0 | 🏅 0 | 🏅 39 | 🏅 173.3 | 🏅 456.0 | 🥉 933.6 | 🏅 149.5 | 🥈 1712.4 | 🥈 6538.8 | 🥈 118360.0 | 202104.0 |
| **raisin-lean (O3 Scalar)** | 🥈 887.0 | 🥈 444.0 | 🏅 0 | 🏅 39 | 🥈 173.6 | 🥈 458.0 | 🥈 930.2 | 🥈 150.2 | 🏅 1712.0 | 🏅 6540.3 | 🥈 118360.0 | 🥈 202096.0 |
| **raisin-lean (O0 Scalar, No Opt)** | 🏅 186.0 | 🏅 336.0 | 🏅 0 | 🏅 39 | 359.2 | 1027.9 | 2050.5 | 306.4 | 3744.0 | 2990.7 | 🏅 117932.0 | 🏅 200748.0 |
| **raisin-lean (OFAT: No Split-Epoch)** | 897.0 | 🥉 448.0 | 🏅 0 | 🏅 39 | 🥉 184.5 | 671.8 | 1162.1 | 🥉 158.5 | 🥉 2176.9 | 🥉 5143.6 | 118380.0 | 202488.0 |
| **raisin-lean (OFAT: No DAG-Memo)** | 🥉 894.0 | 🥉 448.0 | 🏅 0 | 🏅 39 | 11846.5 | 🥉 515.6 | 1289.8 | 174.5 | 13826.4 | 809.8 | 118364.0 | 🥉 202100.0 |
| **Lean 4.29 Official (Leaf-Only Ref)** | — | 190054.4 | — | — | 1203.0 | 2136.0 | 🏅 784.0 | 584.0 | 4707.0 | — | — | — |

## Honest Wave-8 Verification, OFAT Ablation & Self-Certification Notes (`VER-010` / `M-009`)

- **End-to-End Self-Certifying Loop & Independent Lean 4.29 Verification**:
  - `raisin-lean` (`448 KiB` static freestanding ELF64, `0` shared libraries — **`424×`** smaller than Lean 4.29's `185.6 MiB` `lean` + `libleanshared` runtime) independently verifies **all `11,197` transitive Lean 4.29 declarations from the empty environment** in **`1,712.4 ms`** (`6,538.8 decls/s`), strictly under `--strict-axioms` (exact AST pinning of `{propext, Classical.choice, Quot.sound}` only):
    - `Specs.V06Soundness` (`2,125` decls, `943K` exprs, `nat_fast=0x7fff`): **`173.3 ms`** (`119.8 MiB` RSS)
    - `Specs.V07Soundness` (`2,689` decls, `1.86M` exprs, `nat_fast=0x7fff`): **`456.0 ms`** (`144.0 MiB` RSS)
    - `Specs.AntiCartesian` (`4,309` decls, `3.74M` exprs, 3 mutual `2 4 2` blocks + nested `Lean.Syntax`, `nat_fast=0x6fff`): **`933.6 ms`** (`197.4 MiB` RSS)
    - `Specs.V071Soundness` (**self-certifying loop**, `2,074` decls, `783K` exprs, `nat_fast=0x47ff`): **`149.5 ms`** (`115.6 MiB` RSS)
- **Diff-Verified OFAT Ablation Findings**:
  - **64K O(1)-Flush `DAG_MEMO_OFF` (`whnf.rsn`)**: Removing DAG memoization blows `V06Soundness` (`blake3_g_state16_refines_ref` 13-deep shared `let`-DAG) up from **`173.3 ms`** to **`11,846.5 ms`** (**`68.4×`** slowdown!) and slows total 4-export throughput by **`8.07×`** (`6,538.8` -> `809.8 decls/s`).
  - **Split-Epoch Ground Cache (`HDR_CACHE_GEN` vs `HDR_INFER_GEN`, `arena_layout.rsn`)**: Flushing ground `WHNF`/`DefEq` entries on every declaration slows `V07Soundness` by **`1.47×`** (`456.0` -> `671.8 ms`) and `AntiCartesian` by **`1.24×`** (`933.6` -> `1,162.1 ms`).
  - **Raisin `O3` Optimizer (`O0` vs `O3`)**: Raisin's direct native `O3` optimizer speeds up pure-`.rsn` symbolic kernel verification by **`2.19×`** (`3,744.0` -> `1,712.0–1,712.4 ms`), while `O3 AVX-512` and `O3 Scalar` sit within **`0.02%`** (`0.4 ms` noise) because dependent typechecking is pointer-chasing dominated (with `O3 AVX-512` accelerating the 6 SHA-NI Merkle roots).
  - **Comparison Scope Honesty**: `Lean 4.29 Official` measurements reflect `lake env lean` checking only the leaf `.lean` files against pre-compiled `Init` `.olean`s on Apple Silicon (full parser + elaborator + C++ kernel), whereas `raisin-lean` verifies 100% of transitive `Init` + module kernel proof terms from the empty environment on Zen 5 x86-64.
- **3-Round Adversarial `Gemini Carbon (High)` Security Audit & Formal Assurance (`VER-010`)**:
  - Audited across **3 adversarial rounds** (`R1` -> `R2` -> `R3`) to final **`GO (0 P0 / 0 P1 / 0 P2)`** sign-off, backed by **`39/39`** passing adversarial negative soundness & corner-case torture tests ([`verify/tests/lean4_torture_20.sh`](tests/lean4_torture_20.sh): `T01`–`T32` + `P00`–`P01`).
  - Mechanized in [`formal/Specs/V071Soundness.lean`](../formal/Specs/V071Soundness.lean) (**`+30`** new public theorems, **`556`** public / **`686`** total `Init`-only Lean 4.29 theorems, `0 sorry`, `0 axiom`, `0 warnings`, standard axioms `{propext, Classical.choice, Quot.sound}` only, **`100.00/100`** composite oracle score, **`39/39`** `b3ehive` certified gates).
