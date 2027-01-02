<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin Wave-26 (`v1.5-occam`) — 1:1 Blood-Learn Occam Refactor Blueprint

> **Canon ID**: `C-V15-OCCAM-REFACTOR`
> **Protocol**: `b3ehive v3.5.1` (`core v2` + `loop v2`, `budget_enforcement: empirical`, `dag_ordered`, zero `x86 <-> arm <-> ver` sibling leaf imports, zero `.py`, zero external crates, Lean 4.29 external `leanchecker`, Harbor 1.0 + lossless `ATIF-v2` + `export-sft`, `SPDX-License-Identifier: LicenseRef-MITNC-1.0`)
> **Local Harbor**: `B3_HARBOR=on`, `--storage local`, standalone dir `/Users/wangweiyang/.gemini/antigravity/scratch/raisin-v15-occam-harbor`
> **Carbon 3-Round Grill**: `[SIGNOFF-PASS]` — full record in `docs/grills/carbon_grill_v15_occam_3rounds.md`

---

## 1. 1:1 Primary-Source Learn Verdict: Why Anomaly Co `blood` (`0349e79`) Is 792K LOC & What Raisin Extracts

Direct primary-source audit of `anomalyco/blood` (`0349e79`, `backend/` 501 files / 681,325 LOC + `linker/` 128 files / 110,735 LOC = **792,060 LOC**):

- **50.9% (403,281 LOC) is pure test files** (`*_tests.blood`; `backend/opt/equiv_tests.blood` alone = 20,823 LOC). Real production code in `backend+linker` is **388,779 LOC** (`311,989` backend + `76,790` linker).
- **~145K prod LOC is C11/LLVM-IR drop-in parity** (`backend/ll/` 27.2K prod LLVM IR parser/emitter + 89K prod long-tail passes: SLP, auto-vectorize, 10-file InstCombine, LTO/ThinLTO/PGO, jump-threading, loop idioms + 3.4K PTX).
- **~62K prod LOC of `linker/` is system dynamic linking** (`.tbd` Apple stubs, ObjC stubs, `LC_DYLD_CHAINED_FIXUPS`, `DT_RELR`, GLIBC version scripts, thin archives, 64-shard `ET_REL` ingestion) — unnecessary for Raisin's direct freestanding ELF64/Mach-O emission.
- **~30K prod LOC is dual backend engines per ISA** (17.7K Ion backtracking RA + 11.5K separate TPDE `-O0` emitter).

**Occam's-Razor Extraction for Raisin (`~5,290`–`7,710` budget LOC, `<1%` of Blood's 792K LOC, keeping Raisin's 73.7K zero-crate compiler + Lean 4.29 soundness moat untouched)**:
1. **Keep & Do NOT Rewrite**: Keep `MirModule`, direct x86-64/ARM64 machine-code emitters, zero LLVM, zero external crates, zero `.py`, and existing `Arena`/`ExtentPool`/`lease` safety model. **CUT Pillar G** (`own_lite`, `view T`, `FactsSig` SCC, 5-effect split, `thread_scope`) = **0 LOC** (saves 3,500–5,000 LOC of anti-Occam churn across 57 stdlib modules). **CUT phantom `#9` `--symbols` `.symtab`** (already shipped in `elf64.rs:213-286` and `elf64_arm64.rs:224-273`) and duplicate x86 `FoldPlan`/`align16` (already in `lower_x86.rs`).
2. **Close 100% of Open Language/Prover Issues (`#57`, `#58`, `#59`)** using Blood's `SubRel` + `PrvFpBound` distilled into Raisin's existing `prover.rs`.
3. **Add Missing Pareto Optimizer & Verification Core**: non-SSA `verify_mir`, single-def pure Dominator GVN/CSE, non-SSA kill-safe intra-block DSE, bit-exact `ConstFloat` folding, Rule-of-Two `check_alloc` + `verify_emitted` (`ELF64`/`Mach-O` + A64 GPR `x18` decoder), hardened 8-field `TestConeSpec` incremental cache + single-binary batched `@test` harness, exhaustive `U8`+`I32`/`I64`/`F32`/`F64` rewrite oracle + non-SSA random MIR pass-diff fuzzer with `PassConfig` bisector.
4. **Unlock Highest-ROI Silicon Gem Found in Grill**: ARM64 `d8..d15` callee-saved scalar FP RA + `neon_crypto.rs` `v8..v10 -> v16,17,19` fix + `regalloc_arm64.rs` value-`inout` disjoint slot fix + 16B chunk-looped NEON `4s`/`2d` + 16B inner loop align + native `raisin-arm64 test --diff` on Apple Silicon & Linux `aarch64`.

---

## 2. Locked Invariants (All 18 Carbon Round-1/2/3 Traps Sealed Before Code)

1. **Wrap-Safe `#59` `SubRel` (`[P0-TRAP-01/02]`)**:
   - Separate mathematical `ContractExpr` (`requires(a + b <= c)`) from runtime `MirInst::Binary(Add | AddWrap)` guards (`if (a + b) <= c` records `SubRel` ONLY when `ia.hi.checked_add(ib.hi) <= Some(prim_bounds(ty).1)` or `no_overflow_proven`, NEVER merely because `c <= 2^48`).
   - Override `!fits` in `apply_binary_transfer` when `SubRel` proves `idx - base_len <= k + d <= 0` so `lo <= res` (`off - idx <= -i.lo`) still emits for `integers_u64`.
   - Dedicate `FLAG_SUB_REL = 1 << 7` in `vreg_flags` (`prover.rs`), keep `{a, b, c}` in `prune_dead_dbm_nodes`, and hook all 6 `ProofEnv` lifecycle methods (`PartialEq`, `kill_vreg_mode`, `prune_dead_dbm_nodes`, `meet_in_place`, `widen_in_place_typed`, `widen_to_top_in_place_typed`).
2. **Bit-Tight 4-State IEEE-754 `#58` `PrvFpBound` & `#57` `stdlib/random.rsn` (`[P0-TRAP-03]`)**:
   - Add `ContractExpr::Float { ty: PrimType, bits: u64 }` in `mir.rs`.
   - Evaluate 4-corner arithmetic natively in Rust `f32` (`is_f32`) / `f64` (`!is_f32`) under fixed IEEE-754 `roundTiesToEven` (NO `f64::next_up` bloat on `Mul`, which broke `uniform01 < 1.0`!). Normalize strict guards `< c` / `> c` directly into closed endpoints via `next_down` / `next_up`.
   - `then` of `x >= 0.0` proves `can_be_nan = false` while preserving `can_be_neg_zero = true`; `else` ALWAYS keeps `can_be_nan = true`.
   - Add `fp_le: Vec<(VReg, VReg, bool)>` (cap 32) for symbolic float order + clamp in `uniform_range`; clamp `lim = if n > arr.len { arr.len } else { n }` in `shuffle_u64`; use disjunctive `ensures((hi <= lo && result == lo) || (result >= lo && result < hi))` on `integers_u64` with infeasible-disjunct pruning.
3. **Non-SSA Mid-End Hygiene (`[P0-TRAP-06/07/08]`)**:
   - `verify_mir` uses flat `Vec<u64>` bitset must-init dataflow (no false "unnamed => single-def" check, which breaks short-circuit `&&`/`||`).
   - Dominator GVN counts `f.params` (+ `len_vreg`), secondary `len_dst`, and `extern` `inout`s (fixing `opt.rs:463,519`), keys `ConstFloat` by `(PrimType, u64 /* to_bits */)`, and uses O(I) DFS undo stack (no `HashMap::clone`).
   - Local DSE kills `pending_store` on any `for_each_mir_def` redefining `base`/`idx` AND on every memory-touching or potentially-trapping instruction.
4. **ARM64 & Codegen Verification Safety (`[P0-TRAP-04/05/06/08]`)**:
   - Fix `neon_crypto.rs:331-351` (`emit_helper_sha256` clobbering callee-saved `v8, v9, v10` -> caller-saved `16, 17, 19`).
   - Fix `regalloc_arm64.rs:95` (`vreg_off = 16` colliding with `callee_save_off = 16` on value-`inout` call args); restrict `d8..d15` strictly to scalar `F32`/`F64`; keep 128-bit NEON chunk-loop (`4s`/`2d`, `fmla` `c->q0`, bitmask `Cmp`, `fcmgt+bsl` `FastMin`/`FastMax`) strictly on caller-saved `q0..q3`.
   - `verify_emitted_elf64` checks virtual-address page disjointness (`p_offset % p_align == p_vaddr % p_align`, skip file overlap on `p_filesz == 0`), `!(PF_W && PF_X)`, and `e_entry`; `verify_emitted_macho_arm64` checks `MH_OBJECT` section flags (not segment `initprot=7`), `0 svc #0`, and exact A64 instruction-class GPR `x18` decoding (`Rd`/`Rt`/`Rn`/`Rt2`/`Ra`/`Rs`/`Rm` incl. `CBZ`/`ADR`/`LDR q`).
   - `ZBF` strictly intra-block on allocated GPRs, killed at labels/calls/redefs, after fixing `lower_x86.rs:2657-2659` 32-bit `U32`/`U8` bitwise ops.
5. **Zero-Poisoning Incremental Cache & Batched/ARM64 Native Testing (`[P0-TRAP-09/10]`)**:
   - 8-field `TestConeSpec` includes `OnceLock` `sha256(current_exe())`, env toggles (`RAISIN_NO_INLINE`/`RAISIN_LEGACY_PROVER`), CPU features, and canonical cone hash with inlined `rodata[rodata_id]` + layouts + contracts; always runs `prove_module`/`@expect_err`/`theorems`; never replays cached PASS for `OsCall`/`is_extern` cones.
   - Single-binary batched `@test` harness batches only pure non-IO/non-extern/non-trap `@test`s and writes `8 * (N + 1)` return bits + sentinel `0x5253_4E5F_4241_5431` via one `SYS_write(1, ...)` (no 8-bit exit-code wraparound!).
   - `raisin-arm64 test --diff` on macOS lowers `ArenaInit(>4096B)`/`ArenaDestroy`/`ArenaFreeze` to `__raisin_macos_mmap`/`munmap`/`mprotect` C shim (`MAP_PRIVATE | MAP_ANON = 0x1002`, `getpagesize() = 16384`), prunes per-test cones, and preserves zero `x86 <-> arm` imports.

---

## 3. Authoritative Wave-26 (`L74..L77`) Execution Checklist (Harbor-Normative Format)

- [x] `top#M-030` — Freeze Wave-26 `v1.5-occam` Refactor Architecture, 3-Round Carbon Grill Record, Read-Only Lean 4.29 Contracts (`V26OccamContracts.lean`) & Local Harbor Pin
  - layer: L74
  - depends_on: [top#M-029]
  - owned_paths: blueprint_stack.json, docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md, docs/grills/carbon_grill_v15_occam_3rounds.md, formal/Specs/Contracts/V26OccamContracts.lean, formal/lakefile.toml, verify/gates/M-030.sh
  - oracle: verify/gates/M-030.sh
  - tier: T1
  - budget: loc<1200
  - est_loc: 780
  - estimate_basis: V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md (~210) + carbon_grill_v15_occam_3rounds.md (~190) + V26OccamContracts.lean (~250) + blueprint_stack.json & lakefile.toml (~25) + M-030.sh (~105)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP]

- [x] `plt#PLT-029` — Prover Precision & Soundness (`#57`, `#58`, `#59`) + Non-SSA Mid-End (`verify_mir`, Single-Def GVN, Safe Local DSE, Bit-Exact `ConstFloat`)
  - layer: L74
  - depends_on: [plt#PLT-028, top#M-030]
  - owned_paths: platform/raisin_core/src/mir.rs, platform/raisin_core/src/lib.rs, platform/raisin_core/src/diag.rs, platform/raisin_prove_opt/src/prover.rs, platform/raisin_prove_opt/src/opt.rs, platform/raisin_prove_opt/src/lib.rs, stdlib/random.rsn, tests/v150/prover_midend/, verify/gates/PLT-029.sh
  - oracle: verify/gates/PLT-029.sh
  - tier: T2
  - budget: loc<2800
  - est_loc: 2090
  - estimate_basis: mir.rs/lib.rs/diag.rs ContractExpr::Float + lower_contract + bitset non-SSA verify_mir (~440) + prover.rs wrap-safe SubRel (FLAG_SUB_REL=1<<7, !fits override, 6 ProofEnv lifecycle hooks, call-site entailment) + native f32/f64 4-corner PrvFpBound + fp_le + U64->F64 cast + disjunct pruning (~860) + opt.rs/lib.rs single-def GVN (params/len_dst/extern inout, u64 raw float bits, O(I) undo stack) + non-SSA kill-safe local DSE + bit-exact ConstFloat (~500) + stdlib/random.rsn shuffle_u64 clamp & ensures (~70) + tests/v150/prover_midend/ & PLT-029.sh (~220)
  - capability: raisin_v150_occam_prover_midend
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] `plt#PLT-030` — Rule-of-Two Codegen Verification (`check_alloc`, `verify_emitted_elf64`, `verify_emitted_macho_arm64` w/ Exact A64 `x18` Decoder) & Hardened 8-Field `TestConeSpec` Canonical Cone Hasher
  - layer: L75
  - depends_on: [plt#PLT-029]
  - owned_paths: platform/raisin_core/src/codegen_common.rs, platform/raisin_core/src/lib.rs, platform/raisin_prove_opt/src/cache.rs, platform/raisin_prove_opt/src/lib.rs, tests/v150/codegen_verify/, verify/gates/PLT-030.sh
  - oracle: verify/gates/PLT-030.sh
  - tier: T2
  - budget: loc<1800
  - est_loc: 1120
  - estimate_basis: codegen_common.rs/lib.rs InstRegContract + backward non-SSA check_alloc + vaddr-page/p_filesz=0 verify_emitted_elf64 + MH_OBJECT/A64 GPR-class x18 decoder verify_emitted_macho_arm64 (~680) + cache.rs/lib.rs OnceLock current_exe() fingerprint + 8-field TestConeSpec + inlined rodata/layout/contract canonical SHA-256 cone hasher + pure-cone IO/extern gate (~240) + tests/v150/codegen_verify/ & PLT-030.sh (~200)
  - capability: raisin_v150_occam_codegen_verify_rule_of_two
  - canon: [C-VURO-CORE, C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP]

- [x] `x86#X86-026` — x86-64 Integration of `check_alloc` + `verify_emitted_elf64` + 32-Bit `U32`/`U8` Bitwise Ops & Intra-Block `ZBF` + Hardened `TestConeSpec` Cache + Single-Binary Batched `8*(N+1)`-Byte `@test` Harness
  - layer: L76
  - depends_on: [x86#X86-025, plt#PLT-030]
  - owned_paths: targets/x86_backend/raisin_x86/src/, verify/artifacts/raisin_slab_kernel_x86_64.o, verify/artifacts/raisin_slab_kernel.h, verify/artifacts/raisin-pi-x86_64, tests/v150/x86_occam/, verify/gates/X86-026.sh
  - oracle: verify/gates/X86-026.sh
  - tier: T3
  - budget: loc<1400
  - est_loc: 820
  - estimate_basis: regalloc.rs + lower_x86.rs InstRegContract wiring + check_alloc gate + 32-bit U32/U8 bitwise ops + allocated-reg intra-block ZBF (~260) + elf64.rs always-on verify_emitted_elf64 (~40) + test_runner.rs 8-field TestConeSpec warm replay (exact TestReport counters, always prove/theorems/IO-live, --no-cache) + single-binary 8*(N+1)-byte sentinel batched @test probe (~340) + tests/v150/x86_occam/ & X86-026.sh (~180)
  - capability: [raisin_v150_occam_codegen_verify_rule_of_two, raisin_v150_occam_x86_cone_batch_zbf]
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] `arm#ARM-005` — ARM64 `d8..d15` Scalar FP RA + `neon_crypto.rs` `v8..v10->v16,17,19` Fix + Value-`inout` Disjoint Slot Fix + 16B Chunk-Looped NEON `4s`/`2d` + 16B Loop Align + Intra-Block `ZBF` + `check_alloc`/`verify_emitted` + Native `raisin-arm64 test --diff`
  - layer: L76
  - depends_on: [arm#ARM-004, plt#PLT-030]
  - owned_paths: targets/arm64_backend/raisin_arm64/src/, verify/artifacts/raisin_slab_kernel_arm64.o, verify/artifacts/raisin_slab_kernel_linux_arm64.o, verify/artifacts/raisin_slab_kernel_arm64.h, verify/artifacts/raisin-pi-arm64, verify/artifacts/raisin-pi-mikrotik-arm64.tar, tests/v150/arm64_occam/, verify/gates/ARM-005.sh
  - oracle: verify/gates/ARM-005.sh
  - tier: T3
  - budget: loc<1800
  - est_loc: 1080
  - estimate_basis: neon_crypto.rs v8..v10->v16,17,19 fix (~20) + regalloc_arm64.rs d8..d15 scalar FP RA + value-inout call-arg slot exclusion + exhaustive vreg visitor + check_alloc contract (~280) + lower_arm64.rs d8..d15 direct fadd/fmadd/fcmp + 16B chunk-looped NEON 4s/2d SimdBin/SimdFma/FastMin/Cmp + 16B loop align + intra-block ZBF + macOS TargetArch __raisin_macos_mmap/munmap/mprotect lowering (~360) + elf64_arm64.rs & macho_arm64.rs verify_emitted (~40) + main.rs raisin-arm64 test --diff (per-test cone prune + 25-line Darwin MAP_ANON=0x1002 C shim + Linux ELF64 runner) (~240) + tests/v150/arm64_occam/ & ARM-005.sh (~140)
  - capability: [raisin_v150_occam_codegen_verify_rule_of_two, raisin_v150_occam_arm64_fp_neon_diff]
  - canon: [C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] `ver#VER-027` — Exhaustive `U8` (`256x256`) + Signed `14x14` (`I32`/`I64`) + IEEE-754 Lattice Rewrite Oracle + Non-SSA Random MIR Pass-Diff Fuzzer & `PassConfig` Bisector + Live Pass Mutants (`MUT-171..176`) + Lean 4.29 `V26OccamSoundness.lean` Certification
  - layer: L76
  - depends_on: [ver#VER-026, plt#PLT-030]
  - owned_paths: targets/formal_verify/raisin_verify/src/, formal/Proofs/V26OccamSoundness.lean, formal/lakefile.toml, verify/gates/VER-027.sh
  - oracle: verify/gates/VER-027.sh
  - tier: T3
  - budget: loc<2000
  - est_loc: 1320
  - estimate_basis: raisin_verify/src/fuzz_oracle.rs exhaustive 256x256 U8 + 14x14 I32/I64 + F32/F64 lattice + non-SSA/inout/SubSlice random MIR generator + verify_mir/RefEval/CLI-subprocess diff + PassConfig bisector (~680) + mutate.rs MUT-171..176 targeting SubRel/PrvFpBound/GVN/DSE/check_alloc/ZBF (~180) + formal/Proofs/V26OccamSoundness.lean + lakefile.toml proving all 5 V26OccamContracts + negative counterexamples via external leanchecker (~320) + VER-027.sh (~140)
  - canon: [C-VURO-CORE, C-RATTLE-GAP, C-NGP-EXP]

- [x] `top#M-031` — Wave-26 `v1.5-occam` Multi-Host Silicon Roofline (`50.228` Zen 4 + `50.55` EPYC 7B12 + Apple Silicon `aarch64`), OFAT Single Unified Medal Grand Table (`GRAND_TABLE_V150_OCCAM.md`), Issue Closure (`#57`, `#58`, `#59`), Harbor 1.0 Seal (`--strict-posttrain` + `export-sft`) & `b3ehive v3.5.1` Certification
  - layer: L77
  - depends_on: [top#M-030, x86#X86-026, arm#ARM-005, ver#VER-027]
  - owned_paths: verify/waves/wave26_v150_occam.json, verify/GRAND_TABLE_V150_OCCAM.md, docs/OPEN_ISSUES_SUMMARY.md, README.md, verify/gates/M-031.sh
  - oracle: verify/gates/M-031.sh
  - tier: T3
  - budget: loc<1000
  - est_loc: 520
  - estimate_basis: wave26_v150_occam.json multi-host + Apple Silicon receipts (~160) + verified 1-table 16-col OFAT GRAND_TABLE_V150_OCCAM.md (~120) + docs/OPEN_ISSUES_SUMMARY.md & README.md (~80) + M-031.sh zero-.py/zero-crate/zero-sorry/Harbor/stack gate (~160)
  - capability: raisin_v150_occam_formal_fuzz_closure
  - canon: [C-NGP-EXP, C-RATTLE-GAP, C-LEARN-ELF, C-LEARN-OPT, C-VURO-CORE]

---

## 4. Mandatory OFAT Ablation Grand Table Contract (`verify/GRAND_TABLE_V150_OCCAM.md`)

Strictly **ONE unified Markdown table** (`raisin table --lint-file` verified, independent per-column `🏅 🥈 🥉` medals):
- **Rows**: `Raisin v1.4.0 (Wave-25 Parent)` → `+T1 (Prover #57/#58/#59)` → `+T2 (verify_mir+GVN+DSE+ConstFloat)` → `+T3 (check_alloc+verify_emitted)` → `+T4 (ARM64 d8..d15+NEON 4s/2d+Align16+ZBF)` → `+T5 (TestConeSpec+Batched @test)` → `Raisin v1.5.0-occam (Full)` → Peer Baselines (`rustc -O3`, `clang -O3`, `Anthropic AnTT`).
- **16 Columns**: `B1 Cold 300L (ms) ↓`, `B1 Cold 2KL/BLAS (ms) ↓`, `Cold Test Suite --no-cache (ms) ↓`, `Warm Incremental 1-Fn Edit (ms) ↓`, `B2 Physics x86 (µs) ↓`, `B2 Physics ARM64 (µs) ↓`, `B5 RayTrace x86 (µs) ↓`, `B5 RayTrace ARM64 (µs) ↓`, `BLAS SGEMM ARM64 (µs) ↓`, `B3/B4/B6 Core GeoMean (µs) ↓`, `B7 1K Proofs (ms) ↓`, `StaticProven Ops (%) ↑`, `ARM64 Native Diff Tests ↑`, `Fuzz+Exhaustive Oracle Cases ↑`, `Lean 4.29 Theorems ↑`, `Mutation-Kill ↑`.
