<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Carbon 3-Round Adversarial Grill Record — Raisin `v1.5-occam` (Wave-26) Refactor

> **Source Learn Baseline**: `anomalyco/blood` (`0349e79`, `backend/` 681,325 LOC + `linker/` 110,735 LOC = 792,060 LOC; 388,779 prod LOC + 403,281 test LOC) vs `weiyangzen/raisin` (`db8b37d`, 73,695 `.rs` LOC, 0 external crates, 0 LLVM, 35 `.lean` files / 980+ theorems).
> **Harbor Session Binding**: All 4 verbatim subagent transcripts (`blood-792k-deep-learner`, `carbon-round1`, `carbon-round2`, `carbon-round3`) archived under `/Users/wangweiyang/.gemini/antigravity/scratch/raisin-v15-occam-harbor/rawsessions/`.

---

## Round 1 — Occam Architecture & Cut/Keep Audit (`a6adb566-ac15-4a4e-aa98-f6a36aff8e93`)

**Headline Verdict**: Draft-1 rightly rejected Blood's 792K LLVM/linker/vectorizer bloat, but imported 3 false Blood assumptions (strict SSA `VReg`s, post-RA Machine-IR, `i8` `PrimType`), double-counted already-shipped `#9` `--symbols` `.symtab` & x86 `align16`, missed 8 P0 traps, and missed ARM64's biggest codegen bottleneck.

- **`[CUT/DEFER]` Pillar G (`own_lite` / `view T` / `FactsSig` SCC / `thread_scope` / 5-effect split) -> 0 LOC**:
  - Raisin already has lexical `Arena`/`ExtentPool` provenance + LIFO `lease_stack` + `inout` disjointness. Adding a second borrow type system costs 3,500–5,000 LOC solving 0 open issues; `MirInst::Call` has no closures so `thread_scope(worker_fn)` is impossible without adding closures; 5-effect split churns all 57 stdlib modules.
- **`[CUT/DEFER]` Phantom `#9` `--symbols` `.symtab` & Duplicate x86 `FoldPlan`**:
  - Already shipped in `elf64.rs:213-286`, `elf64_arm64.rs:224-273`, and `lower_x86.rs:432,1846,1942-1975`.
- **8 Round-1 P0 Traps Locked**:
  1. Non-SSA `MirModule` (`let mut` redefs) breaks naive SSA `verify_mir` and Dominator GVN.
  2. `#59` `SubRel` unsigned wraparound on `buf[off +% i]` if width/bounds unchecked.
  3. `#58`/`#57` 4 IEEE-754 hazards (`-0.0`, `else`-`NaN`, `±inf`, `f32`) + `shuffle_u64` wrapping `i +% 1u64`.
  4. Local DSE aliasing across overlapping `SubSlice` views & trapping ops.
  5. `check_alloc` requires explicit per-instruction `InstRegContract` (no post-RA Machine-IR).
  6. `verify_emitted` raw `[4:0]==18` scan falsely rejects `BL`/`v18`, and file-page disjointness rejects compact 64 KiB ARM64 `ET_EXEC`.
  7. `TestConeSpec` poisoning without `RAISIN_COMPILER_FINGERPRINT`, `.rodata`/layout inlining, and `OsCall`/`is_extern` bypass.
  8. `ZBF` miscompilation on `extern "C"` narrow returns & `I32` `sxtw`.
- **4 High-ROI `[MISSING-GEM]`s Absorbed**:
  1. ARM64 `d8..d15` callee-saved scalar FP RA + direct 128-bit NEON `4s`/`2d` + 16B loop align (~380 LOC → 3x–6x ARM64 speedup).
  2. Native ARM64 differential runner (`raisin-arm64 test --diff`, strictly inside `arm` leaf with 0 `x86 <-> arm` imports).
  3. Single-binary module `@test` batching (~120 LOC → 10x–20x faster cold `raisin test`).
  4. Bit-exact `ConstFloat` constant folding in `opt.rs` (~90 LOC).

---

## Round 2 — Safety, Formal Soundness, Coverage & Performance Audit (`8ba45075-3dcd-41e7-a2a8-21d092fb8caf`)

**Headline Verdict**: Caught **10 concrete `[P0-TRAP]` bugs** + **6 `[P1-FIX]` refinements** in Draft-2, all sealed into Draft-3:

- **`[P0-TRAP-01]` Runtime Wrapped Guard `if a + b <= c`**: `(5 + (2^64-3)) mod 2^64 == 2 <= 10` enters `then` -> OOB `StaticProven` R/W. **Fix**: Separate mathematical `requires(a + b <= c)` from runtime `if (a + b) <= c` (requires `no_overflow_proven` or `ia.hi.checked_add(ib.hi) <= max`).
- **`[P0-TRAP-02]` `integers_u64` `!fits` Override & `SubRel` Lifecycle**: `lo +% rem_v` hits `!fits` when `hi.hi == u64::MAX`, dropping `result >= lo`, and `SubRel` dies across `for _tries in 0..64` unless wired into `FLAG_SUB_REL = 1 << 7`, `prune_dead_dbm_nodes`, `PartialEq`, `meet_in_place`, and `widen_*`.
- **`[P0-TRAP-03]` `f64::next_up` Breaks `uniform01 < 1.0` + `F32` Double-Rounding + `uniform_range` Symbolic Bounds**: `(2^53-1) * 2^-53` is exact `0x1.fffffffffffffp-1`; calling `next_up` rounds up to `1.0`! **Fix**: Native Rust `f32`/`f64` 4-corner evaluation under fixed IEEE-754 `roundTiesToEven` + `fp_le` partial order + `uniform_range` clamp.
- **`[P0-TRAP-04]` `neon_crypto.rs:331-351` Clobbers Callee-Saved `v8..v10`**: `emit_helper_sha256` touches `v8, v9, v10` without saving them! **Fix**: Switch to caller-saved `v16, v17, v19`.
- **`[P0-TRAP-05]` `regalloc_arm64.rs:95` `vreg_off = 16` Collides with Saved `x19`**: Value-`inout` local call args spill to `[x29 + 16]` = `callee_save_off`! **Fix**: Exclude value-`inout` call args from `vreg_reg`/`fp_reg` + disjoint slots + keep NEON `4s`/`2d` on `q0..q3`.
- **`[P0-TRAP-06]` `verify_mir` False Rejects Short-Circuit `&&`/`||`**: `mir.rs:3892` emits 2 defs to unnamed `res`. **Fix**: Drop unnamed single-def check; keep flat `Vec<u64>` bitset must-init dataflow.
- **`[P0-TRAP-07]` Non-SSA Local DSE**: Kill `pending_store` on any `for_each_mir_def` redefining `base`/`idx` AND on every memory-touching/trapping op.
- **`[P0-TRAP-08]` Non-SSA GVN**: Count `f.params` (+ `len_vreg`), secondary `len_dst`, and `extern` `inout`s (`opt.rs:463,519`); key `ConstFloat` by `(PrimType, u64 /* to_bits */)`.
- **`[P0-TRAP-09]` Batched `@test` Exit Code `100 + failing_idx` Wraps Mod 256 (`156 -> 0` FALSE PASS)**: **Fix**: Batch pure non-IO/non-extern/non-trap `@test`s writing `8 * (N + 1)` return bits + sentinel `0x5253_4E5F_4241_5431` via one `SYS_write(1, ...)`.
- **`[P0-TRAP-10]` macOS Apple Silicon `raisin-arm64 test --diff` `E_MACHO_LINUX_SVC`**: **Fix**: Lower `ArenaInit(>4096B)`/`ArenaDestroy`/`ArenaFreeze` to `__raisin_macos_mmap`/`munmap`/`mprotect` C shim (`MAP_PRIVATE | MAP_ANON = 0x1002`, `getpagesize() = 16384`) when `TargetArch::Arm64MacOS`.
- **6 `[P1-FIX]`s Locked**: Chunk-loop `32B`/`64B` `SimdType`s (`v8f32`/`v4f64`/`v16f32`/`v8f64`) with `fmla` `c->q0` & `FastMin` `fcmgt+bsl`; x86 32-bit `and_rr32`/`or_rr32`/`xor_rr32`; `verify_emitted` `MH_OBJECT` `initprot=7` + `.bss` `p_filesz=0` + A64 `CBZ`/`ADR`/`LDR q` GPR bits; `OnceLock` `current_exe()` fingerprint; `Vec<u64>` bitsets & O(I) GVN undo stack; non-tautological `Init`-only Lean 4.29 `FpVal`/`ConeProjection`/`Arm64FpFrameAlignProp` contracts.

---

## Round 3 — Final `b3ehive v3.5.1` Stack, Rule-of-Two, Budget & Harbor 1.0 Signoff (`13d1f472-b6ec-4391-8c28-843fb395b426`)

**Final Verdict**: **`[SIGNOFF-PASS]`** — Simulated against live `b3ehive 3.5.1` `validate_blueprint_stack.py` (`stack` + `boundaries` + `--strict-budget`), `render_stack_gantt.py`, and `b3elean check`: **`b3elean CERTIFIED: 110 nodes, 193 edges (checkStack_sound)`**.

**5 Mechanical Tightenings Folded Into Final Stack & Harbor**:
1. Added `platform/raisin_core/src/{lib,diag}.rs` and `platform/raisin_prove_opt/src/lib.rs` to `PLT-029` / `PLT-030` `owned_paths`.
2. Added `formal/lakefile.toml` to `M-030` `owned_paths` so `M-030.sh` runs `lake build V26OccamContracts && lake env leanchecker Specs.Contracts.V26OccamContracts` before freezing it read-only.
3. Added disjoint `verify/artifacts/*` paths and dual-leaf Rule-of-Two `capability: [raisin_v150_occam_codegen_verify_rule_of_two, ...]` tags on `X86-026` and `ARM-005`.
4. Added `docs/OPEN_ISSUES_SUMMARY.md` to `M-031` `owned_paths` and preserved untracked `docs/HANDOFF_SLIPSTREAM_ISSUE1_FLEET_ISA_AND_QUIC.md`.
5. Used backticked Harbor-native checklist grammar (``- [ ] `top#M-030` — ...``) in `docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md` while keeping bracketed `validate_blueprint_stack.py` grammar (`- [ ] [M-030] ...`) in `docs/00..04_*_Blueprint.md`, binding all 4 subagent transcripts under `top#M-030` (`0` orphan sessions in Harbor).
