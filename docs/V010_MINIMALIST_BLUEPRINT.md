<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Raisin v0.10 Minimalist High-Leverage Hardening & Pareto Performance Blueprint (Wave-11)

> **Philosophy**: Minimum change, maximum coverage ("极简理念：减法优于加法、单点不变式封死整类缺陷、零 IR/RegAlloc 架构入侵、只打全域复利与 `u64` 标量硬件原语"). Locked after full live Zen 4 silicon repro verification (`50bc2ae`) and 1-round non-author adversarial architecture audit.

## Scope & Frozen `DECIDE` Ledger

```text
DECIDE v010_minimalist_core=single_point_invariants_plus_six_pareto_cuts because 7 single-point invariants seal all 24 live-verified P0 soundness/codegen/ABI/frontend bugs and 6 minimalist compiler cuts (~360 LOC, 0 new MirType, 0 regalloc rewrite) deliver 5x-15x large-module compile speedups, universal STLF-free prologues, MulHiU64 constant div/rem, natural-loop LICM, memory-operand bounds checks, and u64-bitmask byte-SIMD/ctz/prefetch without LLVM/13-GPR/io_uring complexity
DECIDE v010_pruned_antigoals=no_13gpr_no_iouring_no_branchless_b6_no_vmovaps because lower_x86.rs hardcodes Rcx(508)/Rdx(467) as scratch, io_uring lacks atomic fences and is explicitly forbidden by M-011, @branchless on shared B6 regresses B6 3x, and vmovaps/arena-zero-elision have ~0% silicon ROI
DECIDE v010_fair_ablation=ofat_zen4_separate_tracks because same-algorithm scalar improvements and u64 byte-SIMD/prefetch kernels must be benchmarked on separate, transparently disclosed tracks in one mechanically linted Single Unified Grand Table (verify/GRAND_TABLE_V010.md)
```

---

## Cut 1 — Minimalist P0 Root-Cause Sealing (Platform + Backend + Stdlib Security)

### 1.1 Prover & `RaisinTT` Soundness (`plt#PLT-012`)
- **`S1 + S3` (Net `-4` LOC, `prover.rs:1738-1865`)**: Remove unsound `insert_product_bound` in `!fits` `@verify(checked)` branch and remove tautological `.min(phi)` / `.unwrap_or(phi)` in `row_major_bound` & `mul_le_bound`.
- **`S2 + S2-ext1 + S2-ext2` (`prover.rs:1255-1335, 1936-1959, 2745-3003, 3555-3597`)**: Add `extern_value_inout_flags` to `InterprocTables`; unify call-site mutated VReg collection (`collect_call_mutated_vregs`) covering internal `inout`, `extern` `inout`, `ret_dst`, and `call_ret_lens[ret_dst]` (kill before contract injection, exclude from `build_call_contract_maps`); block stale struct-field `ensures` on mutated `inout` struct params; detect `MutSlice`/`Arena` inside structs for duplicate-`inout` aliasing.
- **`S4` (`mir.rs:1309-1321`, `raisin_tt/src/batch.rs:238-260`)**: Parenthesize `format_nat_expr` binary ops and replace 13-line `split_once` `parse_simple_nat` with a 25-line balanced-parenthesis recursive-descent parser (simultaneously fixing `RaisinTT` false-theorem soundness and `export_to_lean4`).
- **`S5` (`prover.rs:1450-1467, 3383-3391`)**: Add `MirInst::Unary { op: UnaryOp::Neg, .. }` to `needs_full_prover`, emit `E_ARITH_OVERFLOW` when `ty.is_signed() && src_iv.lo <= plo` in `@verify(strict)`, and propagate exact negated interval `[-hi, -lo]`.

### 1.2 Frontend, `RefEval` & High-Risk Stdlib Security (`plt#PLT-012`)
- **`M1` (`mir.rs:2652-2669`)**: Nested struct field assignment delegates to `copy_sroa_into_existing` / `copy_agg_into_existing_sroa`.
- **`M2` (`mir.rs:3176-3180`)**: Reject `==`/`!=` on payload enums (`max_payload_slots > 0`) with `E_BINOP_INVALID_TYPE`.
- **`M3` (`ast.rs`, `parser.rs:902-928`, `mir.rs:3435`)**: Make `ExprKind::SubSlice.hi: Option<ExprId>`; lower `base` once and emit `MirInst::SliceLen` when `hi` is `None` (fixes both `expr[..]` and `expr[lo..]`).
- **`M4` (`mir.rs:2037-2093`)**: Snapshot both `start` (`s_r`) and `end` (`e_r`) into fresh immutable `U64` VRegs before `LoopHint` and `header_bb`.
- **`M5` (`ast.rs`, `parser.rs:815-822`, `mir.rs:2292-2394`)**: Preserve sign/suffix/overflow in `MatchPat::Int`; validate range & suffix against scrutinee type (`E_LIT_OVERFLOW`/`E_TYPE_MISMATCH`) and detect duplicates cleanly.
- **`M6` (`ref_eval.rs:1013`)**: Resolve backing root buffers via `heap.resolve_root` before bad-tag zeroing in `AeadChaCha20Poly1305`.
- **`M7` (`mir.rs:3233-3262`)**: Reject `F32`/`F64 <-> Bool` casts cleanly with `E_CAST_INVALID`.
- **`M8` (`mir.rs:2673-2703`)**: Enforce primitive operator legality in `apply_assign_op` (`E_BINOP_INVALID_TYPE`).
- **`B3` (`stdlib/webrtc_stun.rsn:720-820`, sibling of `#6`)**: Parse RFC 3550 CSRC (`4 * CC`) and RFC 8285 RTP header extension (`4 + 4 * ext_words` when `X == 1`) into cleartext AAD `hdr_len` + validate slice lengths before SRTP seal/open.
- **`B4` (`stdlib/crypto_tls13.rsn`)**: Clamp `key_share` `kend = min(p + 2 + kslen, p + elen)`, validate `pt_off`/`pt_len` and intrinsic return codes in `tls13_seal_record`, verify all 3 length bytes (`0, 0, 32`) in `Finished`, fix EOF off-by-one in `x509_extract_p256_pubkey`.
- **`B5` (`stdlib/crypto_p256.rsn:1213-1237`)**: Enforce strict X.690 minimal positive DER INTEGER encoding for ECDSA `(r, s)`.

### 1.3 Backend, ABI, ISA & Linker Sealing (`x86#X86-012`)
- **`A1` (`lower_x86.rs:621-635, 1416-1464, 9487`)**: Store `no_coalesce` in `FnLayout`; gate Peephole A on `!layout.no_coalesce.contains(a1)`; deduplicate nested-loop `licm_cands`; honor `hoisted_consts` in `emit_pure_scalar_inst`.
- **`A2 + A3` (`lower_x86.rs:483-522, 9259-9485`)**: Initialize `def_count[p.vreg] += 1` for all `f.params`; restrict `detect_cmov_chain` & `is_pure_total_inst` `Copy` strictly to integer/bool/unit-enum GPR primitives; require every arm-written `d` to have `def_count[d] == 1`, zero outside-arm uses, and disjoint arm writes.
- **`A4` (`lower_x86.rs:985-1032, 2642-2828, 3157-3195`, `opt.rs:76`)**: Unified `emit_typed_mem_load`/`store` for width-exact 1B/4B/8B/`f32`/`f64` prologue, `InoutWriteBack`, and post-call reload; wire `extern` `inout` pointer passing & `opt.rs` `extern` inout masks.
- **`A5` (`lower_x86.rs:2681-2755`)**: Flush XMM-allocated 9th+ float args before pushing `stack_plan`.
- **`A7 + A8 + A10` (`main.rs:217`, `bench_runner.rs:50-57`, `asm_x86.rs:119`)**: Default `parse_build_args` to `CpuFeatures::detect_host().1`; preserve `"auto"` in `bench_runner.rs`; make `-pclmul` also clear `vpclmul`.
- **`A11` (`elf64.rs:28-56`, `lower_x86.rs:267`)**: Validate `fn main` signature (0 params, integer/bool/void return -> `E_BAD_MAIN_SIG`) and zero `eax` when `main` returns `void`.
- **`A12` (`elf64.rs:236-305, 395-408`)**: Emit non-`@export` functions in `ET_REL` `.o` as `STB_LOCAL` before `first_global_sym` (`sh_info`), reject duplicate `@export("sym")`, and sanitize C99 keywords/identifiers in `emit_c_header`.

---

## Cut 2 — Six Minimalist High-Leverage Performance Cuts (`~360 LOC`)

1. **`P-01` Linear-Time Backend (`asm_x86.rs:312-430`, `lower_x86.rs:503, 527-545, 724/9288, 1194`)**: Prefix-sum `O(K · (F + A))` `finalize_relaxed` (retaining safety unrelax pass) + prebuilt `fn_map` + hoist `pred_counts` out of `detect_cmov_chain` + eliminate `O(B^3)` loop propagation & `O(B·L)` scan (`raisin_lean` `~1,022 ms -> < 100 ms`, `webrtc_stun` `~99 ms -> < 25 ms`).
2. **`P-02` Direct Register Parameter Prologue & Sparse Stack Slots (`lower_x86.rs:370-445, 956-1055`)**: Direct register-to-register parameter moves (eliminating unconditional spill-then-reload STLF stalls on GPR/XMM/Slice params) + allocate stack slots only for spilled/escaped/aggregate/inout VRegs (shrinking frames & unlocking `disp8`).
3. **`P-03` Granlund–Montgomery Non-Pow2 Constant `Div`/`Rem` (`opt.rs:713-730`)**: Reuse existing `MirInst::MulHiU64` (`0` backend changes!) to strength-reduce unsigned `u32`/`u64` constant division & remainder (`% 10`, `/ 10`, prime buckets) into `MulHiU64 + Shr` (`5×–15×`).
4. **`P-04` Natural-Loop LICM & Inversion + Minimalist Prover Rules (`lower_x86.rs:580-670`, `prover.rs:1578-1895, 2081, 3126`)**: Feed CHK natural loops into existing 64-bit `movabs` LICM & bottom-tested loop inversion; unify `tighten_with_aliases` across `<`/`<=`/`>`/`>=`/`==` (`P1`), add variable-mask `BitAnd` (`0 <= x & m <= m`), `Div`/`Rem` bounds (`P6`), `for lo..hi` `set_diff(start, iv, 0)` (`P5`), and `SubSlice` DBM `diff(lo, hi)` (`P3`).
5. **`P-05` Memory-Operand Bounds Checks & `vzeroupper` Hygiene (`lower_x86.rs:1671, 2146, 2205, 2790, 4169, 10506`)**: Emit single-instruction `cmp ireg, [rbp+loff]` for `RuntimeChecked` bounds checks; emit `vzeroupper` before `Call` and legacy-SSE `sha256rnds2` when `used_avx == true`; use VEX `vmovss`/`vaddss`/`vmulss` in AVX2 vectorizer remainder tails.
6. **`P-06` Three Zero-`MirType` `u64` Hardware Primitives (`mir.rs`, `ref_eval.rs`, `lower_x86.rs`, `asm_x86.rs`)**:
   - `simd::eq_mask_u8(slice, off, byte) -> u64` (AVX-512 64B `vpbroadcastb+vpcmpeqb+kmovq`, AVX2 32B `vpmovmskb`, scalar fallback; fails closed `-0` / prover-checked bounds).
   - `bit::ctz64(x) -> u64` (single `tzcnt`/`bsf`, returns `64` on `0` consistently across RefEval/x86).
   - `mem::prefetch_r0(slice, off) -> void` (single `prefetcht0`, pure hint).

---

## Certification & Deliverables (`ver#VER-012` + `top#M-012`)

- **Lean 4.29 (`formal/Specs/V10Soundness.lean`)**: `>= 18` new public theorems (`0 sorry`, standard axioms only) covering `S1/S3` overflow-free `ProductBound`, `S2` mutated-`inout` aliasing exclusion, `S4` parenthesized Nat precedence, `A2/A3` pure-int CMOV non-interference, `P-03` Granlund–Montgomery `MulHiU64` constant division identity, `P-04` `BitAnd`/`Rem` bounds, and `P-06` `eq_mask_u8` / `ctz64` bitmask equivalence + negative sensitivity counterexamples.
- **Verification**: Extended selectable twins & live pass mutants (`0` survivors, `100.00/100`), full `raisin test stdlib tests examples --diff`, live Zen 4 silicon OFAT ablation (`95.169.166.5`, `verify/waves/wave11_v010_silicon.json`), mechanically linted Single Unified Grand Table (`verify/GRAND_TABLE_V010.md`), and `M-012.sh` chaining `PLT-012`, `X86-012`, `VER-012`, `M-011`, `M-010`, `M-009` + `b3ehive validate`.
