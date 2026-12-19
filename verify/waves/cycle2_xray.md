# Raisin Cycle 2 (`Parent P1`) X-Ray Forensics Report (`50.165` Zen 4 AVX-512 & `50.55` EPYC 64C AVX2)

> Grounded strictly in live runs `verify/waves/cycle2_50165.json` and `verify/waves/cycle2_5055.json` (100% bit-exact parity across B1–B7, Lean 4.29 `0 sorry`, 20/20 mutation kill).

## 1. Cycle 1 (`P0`) → Cycle 2 (`P1`) Measured Impact (`sansha-165`, AMD Ryzen 9 7945HX AVX-512)

| Workload / Metric | Cycle 1 (`P0`) | Cycle 2 (`P1`) | Delta (`P1 vs P0`) | Peer Benchmark (`50.165`) |
| --- | ---: | ---: | ---: | --- |
| `B1` 300L Cold Compile (`ms`) | `1.040` | **`0.988`** | **`1.05×` faster** | `rustc -O0` `45.04 ms` (**`45.6×`**), Rattle 10× goal (**`4.56×`**) |
| `B1` 2KL Cold Compile (`ms`) | `4.410` | **`3.536`** | **`1.25×` faster** | `rustc -O0` `88.09 ms` (**`24.9×`**), Rattle 10× goal (**`2.49×`**) |
| `B1` 300L Incremental (`ms`) | `0.790` | **`0.590`** | **`1.34×` faster** | Rattle `<100 ms` goal (**`169.5×`** faster!) |
| `B2` Physics Auto-SoA (`µs`) | `1,409.0` | **`847.95`** | **`1.66×` faster** (`178.1 GB/s`) | `rustc -O3` AoS `4,961.8` (**`5.85×`**), `gcc -O3` SoA `1,089.5` (**`1.29×`**) |
| `B3` CRC32C 4 KiB (`µs`) | `0.634` | **`0.149`** | **`4.26×` faster** | `c_hw` `0.275` (**`1.85×`**), `libdeflate` `0.190` (**`1.28×`**) |
| `B3` CRC32C 4 MiB (`µs`) | `644.0` | **`114.53`** | **`5.62×` faster** (`36.6 GB/s`) | `c_hw` `289.2` (**`2.53×`**), `libdeflate` `193.0` (**`1.69×`**) |
| `B4` Fresh 4 KiB Arena (`µs`) | `3.460` | **`0.762`** | **`4.54×` faster** | `c_arena` `0.795` (**`1.04×`**), `rust_alloc` `0.795` (**`1.04×`**) |
| `B5` Ray-Tracer Auto-SoA (`µs`) | `297.0` | **`290.76`** | **`1.02×` faster** (`144.3 GB/s`) | `c_soa` `297.9` (**`1.02×`**), `rust_aos` `426.0` (**`1.47×`**) |
| `B6` ExprC Stream (`µs`) | `385.0` | **`177.00`** | **`2.18×` faster** | `rustc -O3` `39.08`, `gcc -O3` `55.68` |
| `B7` RaisinTT 1K Thms (`ms`) | `2.320` | **`2.288`** (`0.600` kernel) | **`1.01×` faster** | `Lean 4.29` `1,891.55 ms` (**`826.7×`** faster!) |

## 2. Disassembly & Stage X-Ray Diagnosis for Cycle 3

1. **`B6` ExprC (`177.0 µs` vs `rustc -O3` `39.08 µs`, `gcc -O3` `55.68 µs`) — Root Cause Exposed by `objdump`:**
   - Cycle 2 eliminated 100% of inner-loop stack spills and 100% of inner branches via full 4-way `CMOV`.
   - Disassembling `rust_b6_expr_eval` on `50.165` proved WHY `rustc` hit `39.08 µs`: `B6`'s stream `ops[i] = (i*7+3)&3` is periodic (100% TAGE-predictable), so `rustc` kept branches (`cmp; je`), hoisted `0x100000001b3` out of the loop, and inverted the loop latch (`inc rcx; cmp rdi, rcx; jne`), executing only the **1 active arm** (~1.5 cycles/iter), whereas unconditional 4-way `CMOV` executed **all 4 arms** including 3-cycle `imul` + 3-cycle shift/xor + 3 serial `cmove`s (~7.3 cycles/iter)!
   - **Cycle 3 Action (`H3.1`):** Add an LLVM-grade **`CMOV` profitability cost model** (convert `<= 2` cheap pure arms without `Mul`/`Shl` chains to branchless `CMOV` by default, keep multi-way/heavy chains as compact branch-and-merge), PLUS **Loop-Invariant Constant Hoisting (`LICM`)** (`0x100000001b3` hoisted once pre-loop) + **Copy-Coalescing** + **Inverted Loop Latch** (`add iv, 1; cmp iv, n; jb body`). Target: drop `B6` from `177 µs` → **`~32–45 µs`** (matching/beating `rustc -O3` & `gcc -O3`!).
2. **`B1` 2KL Cold Compile (`3.536 ms` on `50.165`, `2.49×` Rattle 10× goal — push past `3.5×`!):**
   - Stage X-Ray of `2KL` (`3,387 µs` internal): `mir_us = 1,430` (42%), `parse_us = 727` (21%), `codegen_us = 410` (12%), `lex_us = 217` (6%), `opt_us = 199` (6%), `prove_us = 117` (3.5%).
   - `parse + mir` dominates **63%** due to per-identifier `String` cloning and `HashMap<String, ...>` scope/struct/fn lookups.
   - **Cycle 3 Action (`H3.2`):** Introduce a flat byte-slice **Symbol Interner (`SymId(u32)`)** and indexed `Vec` symbol/scope tables in `raisin_core` (`parser.rs` + `mir.rs`) plus zero-copy token slices. Target: cut `parse + mir` by >50% → push `B1` 2KL cold `< 2.2 ms` (`> 3.5×` Rattle 10× goal, `> 38×` `rustc -O0`!).
3. **`B4` 4KiB Arena (`0.762 µs` on `50.165`, `2.23 µs` on `50.55`) & `B2`/`B5` AVX2 (`50.55`):**
   - `b4_arena_lz` still emits redundant `Copy` register moves (`mov r14, r8`, `mov r12, rsi`) and a non-inverted 2-branch loop (`cmp+jae` + `jmp`). Copy-coalescing + inverted loop latch cuts loop body size ~35% (pushing `50.165` `< 0.65 µs` and `50.55` `< 1.50 µs`!).
   - On `50.55` (AVX2), `B2` (`2,072 µs`) and `B5` (`848 µs`) still run a 1× unrolled AVX2 loop while AVX-512 got 2× unrolling in Cycle 2. **Cycle 3 Action (`H3.3`):** Add **2× unrolled AVX2 loop emission** (using `ymm0..15` carefully within 16-register budget!) so `50.55` gets the same memory-level parallelism boost!
