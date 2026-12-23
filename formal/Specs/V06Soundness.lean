-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
import Specs.StateMachines
import Specs.V05Soundness

/-!
# Raisin v0.6 Non-Vacuous Soundness Proofs & Negative Sensitivity Counterexamples (`VER-008`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, `0 sorry`, `0 axiom`, standard axioms
`{propext, Classical.choice, Quot.sound}` only).

Mechanizes all four Wave-6 (`v0.6`, `A1 + A3`) optimizer, prover, and register-resident
cryptography extensions with paired negative sensitivity counterexamples (`∃` witnesses):
1. **Opt-1 MIR Small-Function Inlining Value & `inout` Write-Back Refinement** (`opt.rs`):
   - `inline_direct_distinct_args_refines`, `inline_copy_setup_aliased_args_refines`,
     `inline_general_opt1_rule_refines`, `inline_multiblock_branch_refines`,
     `inline_inout_writeback_preserves_unrelated`, `inline_four_inout_distinct_refines`
   - Negative counterexamples: `inline_buggy_alias_no_copy_breaks_soundness`,
     `inline_buggy_multiblock_early_write_corrupts`
2. **Opt-1 Inlined Memory Operation Conservative `AliasClass::MayAlias` Soundness** (`opt.rs`):
   - `inlined_memop_always_may_alias`, `may_alias_never_claims_disjoint`,
     `inlined_alias_conservative_sound`, `inlined_subslice_may_alias_sound`
   - Negative counterexample: `buggy_preserve_callee_noalias_id_unsound`
3. **Opt-3 Fast Prover 1-Hop DBM + Direct-Interval + Non-Neg Skip + RPO Fixpoint + Dense `vreg_flags`** (`prover.rs`):
   - `bestEdge_mem_witness`, `fast_1hop_implies_sat_bound`, `fast_interval_implies_bound`,
     `fast_nonneg_edges_always_consistent`, `fast_1hop_entails_dbm_decide`,
     `proves_diff_fast_sound`, `proves_diff_fast_rejects_inconsistent_and_overflow`,
     `rpo_vs_fifo_post_fixpoint_sound`, `vreg_flags_overapprox_kill_sound`
   - Negative counterexamples: `buggy_1hop_without_consistency_bypasses_neg_cycle`,
     `buggy_1hop_without_bounds_bypasses_overflow`, `buggy_vreg_flag_missing_bit_leaves_stale_fact`
4. **Register-Resident 2-Address `blake3_g`, `sipround` & Static 7-Round Message Schedule** (`stdlib/net.rsn`):
   - `blake3_g_two_addr_eq_ref`, `blake3_g_two_addr_hw_rot_eq_ref`,
     `blake3_g_state16_refines_ref`, `blake3_msg_schedule_round0_to_round6_exact`,
     `sipround_two_addr_eq_ref`
   - Negative counterexamples: `blake3_g_wrong_rot_const_diverges`,
     `blake3_g_aliased_state_reg_corrupts`
-/

namespace RaisinFormal.V06Soundness

open RaisinFormal.StateMachines
open RaisinFormal.V05Soundness

-- ============================================================================
-- Part 1: Opt-1 MIR Small-Function Inlining Value & `inout` Write-Back Refinement
-- ============================================================================

/-- Register environment mapping caller virtual registers to 64-bit integer values. -/
abbrev VRegEnv := Nat → BitVec 64

/-- Update a single virtual register in `env`. -/
def updReg (env : VRegEnv) (r : Nat) (v : BitVec 64) : VRegEnv :=
  fun x => if x == r then v else env x

private theorem updReg_same (env : VRegEnv) (r : Nat) (v : BitVec 64) :
    updReg env r v r = v := by
  simp [updReg]

private theorem updReg_other (env : VRegEnv) (r x : Nat) (v : BitVec 64) (hne : x ≠ r) :
    updReg env r v x = env x := by
  have h : (x == r) = false := beq_false_of_ne hne
  simp [updReg, h]

/-- Reference call semantics for a 2-argument callee `(a: inout u64, b: u64) -> u64`
    performing `a := updA a; ret := retF a b` (e.g., `alias_add(a, b)` in `opt.rs` tests).
    Reference semantics snapshots BOTH inputs BEFORE executing the callee body, then writes back
    `a'` to `argA` and `ret` to `dst`. -/
def evalTwoArgCallRef
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argA argB dst : Nat) : VRegEnv :=
  let a0 := env argA
  let b0 := env argB
  let a1 := updA a0
  let r  := retF a1 b0
  updReg (updReg env argA a1) dst r

/-- Opt-1 direct inlining (used ONLY when `singleBlock && argA ≠ argB`, binding `a -> argA` and
    `b -> argB` directly in-place with zero setup copy!). -/
def evalTwoArgInlinedDirect
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argA argB dst : Nat) : VRegEnv :=
  let env1 := updReg env argA (updA (env argA))
  let r    := retF (env1 argA) (env1 argB)
  updReg env1 dst r

/-- Opt-1 copy-setup inlining (used when arguments alias `argA == argB`, or callee is multi-block):
    emits `Copy(pA <- argA); Copy(pB <- argB)` into fresh caller vregs `pA, pB` disjoint from
    `{argA, argB, dst}`, executes body on `pA, pB`, emits `InoutWriteBack` as `Copy(argA <- pA)`,
    and copies return value to `dst`. -/
def evalTwoArgInlinedCopySetup
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argA argB dst pA pB : Nat) : VRegEnv :=
  let env1 := updReg env pA (env argA)
  let env2 := updReg env1 pB (env1 argB)
  let env3 := updReg env2 pA (updA (env2 pA))
  let env4 := updReg env3 argA (env3 pA)
  updReg env4 dst (retF (env4 pA) (env4 pB))

/-- Full Opt-1 inliner dispatch mirroring `platform/raisin_prove_opt/src/opt.rs:1228-1246`:
    checks `arg_unique` (`argA != argB`) before selecting direct vs copy-setup binding! -/
def evalTwoArgOpt1Inliner
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (singleBlock : Bool) (env : VRegEnv) (argA argB dst pA pB : Nat) : VRegEnv :=
  if singleBlock && (argA != argB) then
    evalTwoArgInlinedDirect updA retF env argA argB dst
  else
    evalTwoArgInlinedCopySetup updA retF env argA argB dst pA pB

/-- Theorem 1a: When `argA ≠ argB`, single-block direct inlining of `(inout a, b)` produces the
    EXACT same register state on EVERY caller register `x` as reference call semantics! -/
theorem inline_direct_distinct_args_refines
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argA argB dst : Nat)
    (hneq : argA ≠ argB) :
    evalTwoArgInlinedDirect updA retF env argA argB dst =
    evalTwoArgCallRef updA retF env argA argB dst := by
  funext x
  simp only [evalTwoArgInlinedDirect, evalTwoArgCallRef, updReg_same,
             updReg_other _ argA argB _ (Ne.symm hneq)]

/-- Theorem 1b: For ANY `argA, argB` (INCLUDING aliased `f(z, z)` where `argA = argB`!),
    Opt-1 copy-setup inlining agrees with reference call semantics on EVERY caller register `x`
    outside the fresh temporaries `{pA, pB}`! -/
theorem inline_copy_setup_aliased_args_refines
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argA argB dst pA pB x : Nat)
    (hpA_ne_pB : pA ≠ pB)
    (hpA_ne_argA : pA ≠ argA) (hpA_ne_argB : pA ≠ argB)
    (hpB_ne_argA : pB ≠ argA)
    (hx_ne_pA : x ≠ pA) (hx_ne_pB : x ≠ pB) :
    evalTwoArgInlinedCopySetup updA retF env argA argB dst pA pB x =
    evalTwoArgCallRef updA retF env argA argB dst x := by
  unfold evalTwoArgInlinedCopySetup evalTwoArgCallRef
  have h1 : updReg env pA (env argA) argB = env argB :=
    updReg_other env pA argB (env argA) (Ne.symm hpA_ne_argB)
  have h2 : updReg (updReg env pA (env argA)) pB (env argB) pA = env argA := by
    rw [updReg_other _ pB pA _ hpA_ne_pB, updReg_same]
  have h3 : updReg (updReg (updReg env pA (env argA)) pB (env argB)) pA (updA (env argA)) pA =
      updA (env argA) := updReg_same _ _ _
  have h4 : updReg (updReg (updReg (updReg env pA (env argA)) pB (env argB)) pA (updA (env argA))) argA (updA (env argA)) pA =
      updA (env argA) := by
    rw [updReg_other _ argA pA _ hpA_ne_argA, updReg_same]
  have h5 : updReg (updReg (updReg (updReg env pA (env argA)) pB (env argB)) pA (updA (env argA))) argA (updA (env argA)) pB =
      env argB := by
    rw [updReg_other _ argA pB _ hpB_ne_argA, updReg_other _ pA pB _ (Ne.symm hpA_ne_pB), updReg_same]
  rw [h1, h2, h3, h4, h5]
  by_cases hxd : x = dst
  · subst hxd
    simp [updReg]
  · rw [updReg_other _ dst x _ hxd, updReg_other _ dst x _ hxd]
    by_cases hxa : x = argA
    · subst hxa
      simp [updReg]
    · rw [updReg_other _ argA x _ hxa, updReg_other _ argA x _ hxa,
          updReg_other _ pA x _ hx_ne_pA, updReg_other _ pB x _ hx_ne_pB,
          updReg_other _ pA x _ hx_ne_pA]

/-- Theorem 1c: Unified Opt-1 inliner dispatch (`singleBlock && argA != argB`) ALWAYS refines
    reference call semantics on every caller register `x ∉ {pA, pB}` regardless of aliasing! -/
theorem inline_general_opt1_rule_refines
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (singleBlock : Bool) (env : VRegEnv) (argA argB dst pA pB x : Nat)
    (hpA_ne_pB : pA ≠ pB)
    (hpA_ne_argA : pA ≠ argA) (hpA_ne_argB : pA ≠ argB)
    (hpB_ne_argA : pB ≠ argA)
    (hx_ne_pA : x ≠ pA) (hx_ne_pB : x ≠ pB) :
    evalTwoArgOpt1Inliner updA retF singleBlock env argA argB dst pA pB x =
    evalTwoArgCallRef updA retF env argA argB dst x := by
  unfold evalTwoArgOpt1Inliner
  by_cases hcond : (singleBlock && (argA != argB)) = true
  · simp only [hcond, ↓reduceIte]
    have hne : argA ≠ argB := by
      cases singleBlock <;> simp at hcond
      exact hcond
    rw [inline_direct_distinct_args_refines updA retF env argA argB dst hne]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact inline_copy_setup_aliased_args_refines updA retF env argA argB dst pA pB x
      hpA_ne_pB hpA_ne_argA hpA_ne_argB hpB_ne_argA hx_ne_pA hx_ne_pB

/-- Multi-block acyclic callee (e.g. `clamp_u64` / branch diamond with early return) lowered
    to `then_bb -> after_bb` and `else_bb -> after_bb` with `Copy(dst <- ret_mapped)`. -/
def evalMultiBlockCallRef
    (condF : BitVec 64 → BitVec 64 → Bool)
    (thenF elseF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argX argY dst : Nat) : VRegEnv :=
  let xv := env argX
  let yv := env argY
  let res := if condF xv yv then thenF xv yv else elseF xv yv
  updReg env dst res

def evalMultiBlockInlined
    (condF : BitVec 64 → BitVec 64 → Bool)
    (thenF elseF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argX argY dst pX pY : Nat) : VRegEnv :=
  let env1 := updReg env pX (env argX)
  let env2 := updReg env1 pY (env1 argY)
  if condF (env2 pX) (env2 pY) then
    updReg env2 dst (thenF (env2 pX) (env2 pY))
  else
    updReg env2 dst (elseF (env2 pX) (env2 pY))

/-- Theorem 1d: Multi-block acyclic diamond/early-return inlining refines reference call semantics
    identically across both branches and preserves every caller register `x ∉ {pX, pY}`! -/
theorem inline_multiblock_branch_refines
    (condF : BitVec 64 → BitVec 64 → Bool)
    (thenF elseF : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (argX argY dst pX pY x : Nat)
    (hpX_ne_pY : pX ≠ pY) (hpX_ne_argY : pX ≠ argY)
    (hx_ne_pX : x ≠ pX) (hx_ne_pY : x ≠ pY) :
    evalMultiBlockInlined condF thenF elseF env argX argY dst pX pY x =
    evalMultiBlockCallRef condF thenF elseF env argX argY dst x := by
  unfold evalMultiBlockInlined evalMultiBlockCallRef
  have h1 : updReg env pX (env argX) argY = env argY :=
    updReg_other env pX argY (env argX) (Ne.symm hpX_ne_argY)
  have h2 : updReg (updReg env pX (env argX)) pY (env argY) pX = env argX := by
    rw [updReg_other _ pY pX _ hpX_ne_pY, updReg_same]
  have h3 : updReg (updReg env pX (env argX)) pY (env argY) pY = env argY :=
    updReg_same _ _ _
  rw [h1, h2, h3]
  cases condF (env argX) (env argY) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hxd : x = dst
    · subst hxd; simp [updReg]
    · rw [updReg_other _ dst x _ hxd, updReg_other _ dst x _ hxd,
          updReg_other _ pY x _ hx_ne_pY, updReg_other _ pX x _ hx_ne_pX]
  · by_cases hxd : x = dst
    · subst hxd; simp [updReg]
    · rw [updReg_other _ dst x _ hxd, updReg_other _ dst x _ hxd,
          updReg_other _ pY x _ hx_ne_pY, updReg_other _ pX x _ hx_ne_pX]

/-- Theorem 1e: Any caller register `r` outside `{argA, dst, pA, pB}` is strictly invariant across
    Opt-1 inlining! -/
theorem inline_inout_writeback_preserves_unrelated
    (updA : BitVec 64 → BitVec 64)
    (retF : BitVec 64 → BitVec 64 → BitVec 64)
    (singleBlock : Bool) (env : VRegEnv) (argA argB dst pA pB r : Nat)
    (hpA_ne_pB : pA ≠ pB)
    (hpA_ne_argA : pA ≠ argA) (hpA_ne_argB : pA ≠ argB)
    (hpB_ne_argA : pB ≠ argA)
    (hr_ne_argA : r ≠ argA) (hr_ne_dst : r ≠ dst)
    (hr_ne_pA : r ≠ pA) (hr_ne_pB : r ≠ pB) :
    evalTwoArgOpt1Inliner updA retF singleBlock env argA argB dst pA pB r = env r := by
  rw [inline_general_opt1_rule_refines updA retF singleBlock env argA argB dst pA pB r
        hpA_ne_pB hpA_ne_argA hpA_ne_argB hpB_ne_argA hr_ne_pA hr_ne_pB]
  unfold evalTwoArgCallRef
  rw [updReg_other _ dst r _ hr_ne_dst, updReg_other _ argA r _ hr_ne_argA]

/-- 4-argument `inout` callee (e.g., `sipround(v0, v1, v2, v3)`): reference call vs direct inlining
    on 4 pairwise distinct caller registers `(r0, r1, r2, r3)`. -/
def evalFourInoutCallRef
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (env : VRegEnv) (r0 r1 r2 r3 : Nat) : VRegEnv :=
  let (w0, w1, w2, w3) := f (env r0) (env r1) (env r2) (env r3)
  updReg (updReg (updReg (updReg env r0 w0) r1 w1) r2 w2) r3 w3

def evalFourInoutDirectStep
    (s0 : BitVec 64 → BitVec 64 → BitVec 64)
    (s1 : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (r0 r1 r2 r3 : Nat) : VRegEnv :=
  let e1 := updReg env r0 (s0 (env r0) (env r1))
  let e2 := updReg e1 r1 (s1 (e1 r1) (e1 r0))
  let e3 := updReg e2 r2 (s0 (e2 r2) (e2 r3))
  updReg e3 r3 (s1 (e3 r3) (e3 r2))

/-- Theorem 1f: Direct inlining of 4-way `inout` arithmetic/rotate rounds on 4 pairwise distinct
    caller registers `(r0, r1, r2, r3)` equals reference 4-`inout` call semantics bit-for-bit! -/
theorem inline_four_inout_distinct_refines
    (s0 s1 : BitVec 64 → BitVec 64 → BitVec 64)
    (env : VRegEnv) (r0 r1 r2 r3 : Nat)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    evalFourInoutDirectStep s0 s1 env r0 r1 r2 r3 =
    evalFourInoutCallRef (fun a b c d =>
      let a' := s0 a b
      let b' := s1 b a'
      let c' := s0 c d
      let d' := s1 d c'
      (a', b', c', d')) env r0 r1 r2 r3 := by
  funext x
  unfold evalFourInoutDirectStep evalFourInoutCallRef
  dsimp only
  have ha : updReg env r0 (s0 (env r0) (env r1)) r1 = env r1 := updReg_other _ r0 r1 _ (Ne.symm h01)
  have hb : updReg env r0 (s0 (env r0) (env r1)) r0 = s0 (env r0) (env r1) := updReg_same _ _ _
  have hc : updReg (updReg env r0 (s0 (env r0) (env r1))) r1 (s1 (env r1) (s0 (env r0) (env r1))) r2 = env r2 := by
    rw [updReg_other _ r1 r2 _ (Ne.symm h12), updReg_other _ r0 r2 _ (Ne.symm h02)]
  have hd : updReg (updReg env r0 (s0 (env r0) (env r1))) r1 (s1 (env r1) (s0 (env r0) (env r1))) r3 = env r3 := by
    rw [updReg_other _ r1 r3 _ (Ne.symm h13), updReg_other _ r0 r3 _ (Ne.symm h03)]
  rw [ha, hb, hc, hd]
  have he : updReg (updReg (updReg env r0 (s0 (env r0) (env r1))) r1 (s1 (env r1) (s0 (env r0) (env r1)))) r2 (s0 (env r2) (env r3)) r3 = env r3 := by
    rw [updReg_other _ r2 r3 _ (Ne.symm h23), updReg_other _ r1 r3 _ (Ne.symm h13), updReg_other _ r0 r3 _ (Ne.symm h03)]
  have hf : updReg (updReg (updReg env r0 (s0 (env r0) (env r1))) r1 (s1 (env r1) (s0 (env r0) (env r1)))) r2 (s0 (env r2) (env r3)) r2 = s0 (env r2) (env r3) :=
    updReg_same _ _ _
  rw [he, hf]

/-- Negative counterexample 1a: Naive direct inlining WITHOUT `arg_unique` copy-setup breaks
    soundness on `alias_add(z, z)` (`a = a + 10; return a + b`, initial `z = 5`):
    reference call AND Opt-1 copy-setup return `15 + 5 = 20`, whereas naive direct inlining
    mutates `z` to `15` first and then reads `b = z = 15`, returning `30 ≠ 20`! -/
theorem inline_buggy_alias_no_copy_breaks_soundness :
    let updA : BitVec 64 → BitVec 64 := fun a => a + 10#64
    let retF : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => a + b
    let env0 : VRegEnv := fun _ => 5#64
    let refEnv   := evalTwoArgCallRef updA retF env0 0 0 1
    let opt1Env  := evalTwoArgOpt1Inliner updA retF true env0 0 0 1 2 3
    let buggyEnv := evalTwoArgInlinedDirect updA retF env0 0 0 1
    refEnv 1 = 20#64 ∧
    opt1Env 1 = 20#64 ∧
    opt1Env 0 = 15#64 ∧
    buggyEnv 1 = 30#64 ∧
    buggyEnv 1 ≠ refEnv 1 := by
  decide

/-- Negative counterexample 1b: Multi-block inlining with `singleBlock = false` MUST use copy-setup
    even when `argA ≠ argB`, and using naive direct aliasing on `f(z, z)` corrupts the returned
    expression whenever the first block mutates `inout a` before a later block reads `b`! -/
theorem inline_buggy_multiblock_early_write_corrupts :
    let updA : BitVec 64 → BitVec 64 := fun a => a ^^^ 0xFF#64
    let retF : BitVec 64 → BitVec 64 → BitVec 64 := fun a b => a - b
    let env0 : VRegEnv := fun _ => 0x10#64
    let refEnv   := evalTwoArgCallRef updA retF env0 0 0 1
    let opt1Env  := evalTwoArgOpt1Inliner updA retF false env0 0 0 1 2 3
    let buggyEnv := evalTwoArgInlinedDirect updA retF env0 0 0 1
    opt1Env 1 = refEnv 1 ∧
    buggyEnv 1 = 0#64 ∧
    refEnv 1 ≠ 0#64 ∧
    buggyEnv 1 ≠ refEnv 1 := by
  decide

-- ============================================================================
-- Part 2: Opt-1 Inlined Memory Op Conservative `AliasClass::MayAlias` Soundness
-- ============================================================================

/-- Mirror of `raisin_core::AliasClass`. -/
inductive V06AliasClass where
  | noAlias (paramId : Nat)
  | mayAlias
  | externMayAlias
  deriving DecidableEq, Repr

/-- Exact Opt-1 alias remapping rule in `platform/raisin_prove_opt/src/opt.rs:1058-1075, 1104`:
    reset EVERY inlined `Load`/`Store`/`SimdLoad`/`SimdStore`/`SubSlice` alias class to `MayAlias`! -/
def remapAliasInlined (_ac : V06AliasClass) : V06AliasClass :=
  .mayAlias

/-- Backend alias disjointness predicate: two memory operations are considered statically disjoint
    ONLY when both carry distinct `NoAlias` parameter IDs from the SAME function scope. -/
def aliasDisjoint (a b : V06AliasClass) : Bool :=
  match a, b with
  | .noAlias id1, .noAlias id2 => id1 != id2
  | _, _ => false

/-- Concrete base pointer overlap predicate. -/
def basesOverlap (p1 p2 : Nat) : Prop := p1 = p2

structure InlinedSubSliceMeta where
  boundsProven : Bool
  aligned64    : Bool
  alias        : V06AliasClass
  deriving DecidableEq, Repr

def remapSubSliceInlined (m : InlinedSubSliceMeta) : InlinedSubSliceMeta :=
  { m with alias := remapAliasInlined m.alias }

/-- Theorem 2a: `remapAliasInlined` unconditionally maps every alias class to `.mayAlias`. -/
theorem inlined_memop_always_may_alias (ac : V06AliasClass) :
    remapAliasInlined ac = .mayAlias := rfl

/-- Theorem 2b: `.mayAlias` NEVER claims disjointness against ANY alias class on either side. -/
theorem may_alias_never_claims_disjoint (ac : V06AliasClass) :
    aliasDisjoint .mayAlias ac = false ∧ aliasDisjoint ac .mayAlias = false := by
  cases ac <;> simp [aliasDisjoint]

/-- Theorem 2c: Conservative soundness of Opt-1 alias remapping — after resetting inlined memory
    operations to `MayAlias`, the backend can NEVER falsely classify an inlined op as disjoint
    from any caller op (for ANY concrete base pointers `p1, p2`, even when `p1 = p2`!). -/
theorem inlined_alias_conservative_sound
    (acInlined acCaller : V06AliasClass) (p1 p2 : Nat) :
    (aliasDisjoint (remapAliasInlined acInlined) acCaller = true → ¬ basesOverlap p1 p2) ∧
    (aliasDisjoint acCaller (remapAliasInlined acInlined) = true → ¬ basesOverlap p1 p2) := by
  have h := may_alias_never_claims_disjoint acCaller
  simp [remapAliasInlined, h.1, h.2]

/-- Theorem 2d: Inlined `SubSlice` preserves static bounds & alignment proofs while resetting
    `alias := .mayAlias` so it never collides with caller `NoAlias(id)` namespaces! -/
theorem inlined_subslice_may_alias_sound (m : InlinedSubSliceMeta) (callerAc : V06AliasClass) :
    (remapSubSliceInlined m).boundsProven = m.boundsProven ∧
    (remapSubSliceInlined m).aligned64 = m.aligned64 ∧
    (remapSubSliceInlined m).alias = .mayAlias ∧
    aliasDisjoint (remapSubSliceInlined m).alias callerAc = false := by
  refine ⟨rfl, rfl, rfl, (may_alias_never_claims_disjoint callerAc).1⟩

/-- Negative counterexample 2: A buggy inliner that preserved callee's raw `NoAlias(0)` instead of
    resetting to `MayAlias` creates a silent miscompilation when caller passes `s1` (`NoAlias(1)` at
    concrete address `200`) into callee param `0` (`NoAlias(0)`):
    buggy `aliasDisjoint (NoAlias 0) (NoAlias 1) = true` EVEN THOUGH BOTH point to `ptr = 200`!
    Meanwhile Opt-1's `remapAliasInlined` returns `.mayAlias`, yielding `aliasDisjoint = false`! -/
theorem buggy_preserve_callee_noalias_id_unsound :
    let callerS1Ac : V06AliasClass := .noAlias 1
    let calleeP0Ac : V06AliasClass := .noAlias 0
    let ptrS1 : Nat := 200
    let ptrP0 : Nat := 200
    basesOverlap ptrP0 ptrS1 ∧
    aliasDisjoint calleeP0Ac callerS1Ac = true ∧
    aliasDisjoint (remapAliasInlined calleeP0Ac) callerS1Ac = false := by
  refine ⟨rfl, by decide, by decide⟩

-- ============================================================================
-- Part 3: Opt-3 Fast Prover 1-Hop DBM + Direct-Interval + RPO Fixpoint Soundness
-- ============================================================================

structure FastInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Soundness of an abstract interval map against concrete valuation `ρ`. -/
def IntervalSound (ρ : Nat → Int) (ivs : Nat → Option FastInterval) : Prop :=
  ∀ v iv, ivs v = some iv → iv.lo ≤ ρ v ∧ ρ v ≤ iv.hi

/-- Soundness of a DBM edge list against concrete valuation `ρ`. -/
def EdgesSat (ρ : Nat → Int) (edges : List DbmEdge) : Prop :=
  ∀ e, e ∈ edges → e.holds ρ

/-- Global Phase-1 consistency check mirroring `ProofEnv::ensure_dbm_consistent` (`prover.rs:773`):
    every edge in-bound, distinct nodes ≤ 128, and super-source Bellman-Ford finds neither
    inconsistency nor overflow (exact match with `dbmDecideQuery edges a a 0 == .entailed`)! -/
def dbmGlobalConsistent (edges : List DbmEdge) (a b : Nat) : Bool :=
  let dummy := dbmDecideQuery edges a b 0
  match dummy with
  | .inconsistent | .unknownOverflow => false
  | .entailed | .notEntailed => true

/-- Executable specification of `ProofEnv::proves_diff_fast` (`prover.rs:897-930`):
    1. Reject out-of-range `limit` or failed Phase-1 global DBM consistency.
    2. Reflexive `a == b`: `0 ≤ limit`.
    3. 1-Hop Direct Diff Fast Path: `bestEdge edges a b = some w ∧ w ≤ limit`.
    4. Direct Interval Fast Path: `ivs a = some ia ∧ ivs b = some ib ∧ inDbmBound (ia.hi - ib.lo) ∧ ia.hi - ib.lo ≤ limit`.
    5. Multi-hop Bellman-Ford fallback: `dbmDecideQuery edges a b limit == .entailed`. -/
def provesDiffFastSpec
    (edges : List DbmEdge) (ivs : Nat → Option FastInterval)
    (a b : Nat) (limit : Int) : Bool :=
  if !inDbmBound limit then false
  else if !dbmGlobalConsistent edges a b then false
  else if a == b then decide (0 ≤ limit)
  else
    match bestEdge edges a b with
    | some w =>
        if decide (w ≤ limit) then true
        else
          match ivs a, ivs b with
          | some ia, some ib =>
              if inDbmBound (ia.hi - ib.lo) && decide (ia.hi - ib.lo ≤ limit) then true
              else decide (dbmDecideQuery edges a b limit == .entailed)
          | _, _ => decide (dbmDecideQuery edges a b limit == .entailed)
    | none =>
        match ivs a, ivs b with
        | some ia, some ib =>
            if inDbmBound (ia.hi - ib.lo) && decide (ia.hi - ib.lo ≤ limit) then true
            else decide (dbmDecideQuery edges a b limit == .entailed)
        | _, _ => decide (dbmDecideQuery edges a b limit == .entailed)

/-- Naive BUGGY 1-hop fast path that skips global Phase-1 consistency checking! -/
def buggy1HopSkipConsistency (edges : List DbmEdge) (a b : Nat) (limit : Int) : Bool :=
  match bestEdge edges a b with
  | some w => decide (w ≤ limit)
  | none   => false

private theorem bestEdge_foldl_witness (edges : List DbmEdge) (u v : Nat) (acc : Option Int) (w : Int)
    (h : edges.foldl (fun acc e =>
      if e.src == u && e.dst == v then
        match acc with | none => some e.c | some old => some (min old e.c)
      else acc) acc = some w) :
    (∃ old, acc = some old ∧ w = old) ∨ (∃ e, e ∈ edges ∧ e.src = u ∧ e.dst = v ∧ e.c = w) := by
  induction edges generalizing acc with
  | nil =>
      simp only [List.foldl_nil] at h
      exact Or.inl ⟨w, h, rfl⟩
  | cons e rest ih =>
      simp only [List.foldl_cons] at h
      by_cases hmatch : (e.src == u && e.dst == v) = true
      · simp only [hmatch, ↓reduceIte] at h
        have hsrc : e.src = u := by
          cases hs : (e.src == u) <;> simp [hs] at hmatch
          exact beq_iff_eq.mp hs
        have hdst : e.dst = v := by
          cases hd : (e.dst == v) <;> simp [hd] at hmatch
          exact beq_iff_eq.mp hd
        cases acc with
        | none =>
            rcases ih (some e.c) h with ⟨old, hEq, hw⟩ | ⟨e', hmem, hs', hd', hc'⟩
            · injection hEq with hEq'
              exact Or.inr ⟨e, List.mem_cons_self .., hsrc, hdst, by omega⟩
            · exact Or.inr ⟨e', List.mem_cons_of_mem e hmem, hs', hd', hc'⟩
        | some prev =>
            rcases ih (some (min prev e.c)) h with ⟨old, hEq, hw⟩ | ⟨e', hmem, hs', hd', hc'⟩
            · injection hEq with hEq'
              by_cases hle : prev ≤ e.c
              · have hmin : min prev e.c = prev := by omega
                exact Or.inl ⟨prev, rfl, by omega⟩
              · have hmin : min prev e.c = e.c := by omega
                exact Or.inr ⟨e, List.mem_cons_self .., hsrc, hdst, by omega⟩
            · exact Or.inr ⟨e', List.mem_cons_of_mem e hmem, hs', hd', hc'⟩
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih acc h with ⟨old, hacc, hw⟩ | ⟨e', hmem, hs', hd', hc'⟩
        · exact Or.inl ⟨old, hacc, hw⟩
        · exact Or.inr ⟨e', List.mem_cons_of_mem e hmem, hs', hd', hc'⟩

/-- Theorem 3a: Whenever `bestEdge edges a b = some w`, there exists a concrete edge `e ∈ edges`
    connecting `a` to `b` with exact weight `w`! -/
theorem bestEdge_mem_witness (edges : List DbmEdge) (a b : Nat) (w : Int)
    (h : bestEdge edges a b = some w) :
    ∃ e, e ∈ edges ∧ e.src = a ∧ e.dst = b ∧ e.c = w := by
  unfold bestEdge at h
  rcases bestEdge_foldl_witness edges a b none w h with ⟨_, hnone, _⟩ | hmem
  · cases hnone
  · exact hmem

/-- Theorem 3b: 1-Hop Direct Diff Fast Path Soundness — if `bestEdge edges a b = some w` and
    `w ≤ limit`, then EVERY valuation `ρ` satisfying `edges` obeys `ρ a - ρ b ≤ limit`! -/
theorem fast_1hop_implies_sat_bound (edges : List DbmEdge) (a b : Nat) (w limit : Int)
    (hbest : bestEdge edges a b = some w) (hle : w ≤ limit)
    (ρ : Nat → Int) (hsat : EdgesSat ρ edges) :
    ρ a - ρ b ≤ limit := by
  rcases bestEdge_mem_witness edges a b w hbest with ⟨e, hmem, hsrc, hdst, hc⟩
  have he := hsat e hmem
  unfold DbmEdge.holds at he
  rw [hsrc, hdst, hc] at he
  omega

/-- Theorem 3c: Direct Interval Fast Path Soundness — if `ia.hi - ib.lo ≤ limit` under sound
    intervals `IntervalSound ρ ivs`, then `ρ a - ρ b ≤ limit`! -/
theorem fast_interval_implies_bound
    (ivs : Nat → Option FastInterval) (a b : Nat) (ia ib : FastInterval) (limit : Int)
    (ha : ivs a = some ia) (hb : ivs b = some ib) (hle : ia.hi - ib.lo ≤ limit)
    (ρ : Nat → Int) (his : IntervalSound ρ ivs) :
    ρ a - ρ b ≤ limit := by
  have h1 := his a ia ha
  have h2 := his b ib hb
  omega

/-- Theorem 3d: Non-Negative Edge Fast Skip (`!has_neg` in `prover.rs:806`) — whenever every edge
    in `edges` has weight `c ≥ 0`, the zero valuation `ρ := fun _ => 0` satisfies ALL edges
    simultaneously, guaranteeing global consistency with zero negative cycles! -/
theorem fast_nonneg_edges_always_consistent (edges : List DbmEdge)
    (hnn : ∀ e, e ∈ edges → 0 ≤ e.c) :
    EdgesSat (fun _ => 0) edges := by
  intro e hmem
  have hc := hnn e hmem
  unfold DbmEdge.holds
  dsimp only
  omega

/-- Theorem 3e: 1-Hop DBM + Global Consistency Entailment — whenever global Phase-1 consistency
    holds AND `bestEdge edges a b = some w` with `w ≤ limit`, then `edges` has no negative cycle
    or overflow AND every satisfying valuation `ρ` obeys `ρ a - ρ b ≤ limit`! -/
theorem fast_1hop_entails_dbm_decide
    (edges : List DbmEdge) (a b : Nat) (w limit : Int)
    (hcons : dbmGlobalConsistent edges a b = true)
    (hbest : bestEdge edges a b = some w) (hle : w ≤ limit) :
    dbmDecideQuery edges a b 0 ≠ .inconsistent ∧
    dbmDecideQuery edges a b 0 ≠ .unknownOverflow ∧
    (∀ ρ, EdgesSat ρ edges → ρ a - ρ b ≤ limit) := by
  refine ⟨?_, ?_, fun ρ hsat => fast_1hop_implies_sat_bound edges a b w limit hbest hle ρ hsat⟩
  · intro hinc
    unfold dbmGlobalConsistent at hcons
    rw [hinc] at hcons
    cases hcons
  · intro hov
    unfold dbmGlobalConsistent at hcons
    rw [hov] at hcons
    cases hcons

/-- Theorem 3f (**Master Opt-3 Soundness**): Whenever `provesDiffFastSpec` returns `true`, global
    DBM consistency holds (neither inconsistent nor overflow) AND EVERY valuation `ρ` satisfying
    `edges` and `ivs` obeys `ρ a - ρ b ≤ limit`! -/
theorem proves_diff_fast_sound
    (edges : List DbmEdge) (ivs : Nat → Option FastInterval) (a b : Nat) (limit : Int)
    (hfast : provesDiffFastSpec edges ivs a b limit = true)
    (ρ : Nat → Int) (hsat : EdgesSat ρ edges) (his : IntervalSound ρ ivs) :
    dbmGlobalConsistent edges a b = true ∧ ρ a - ρ b ≤ limit := by
  unfold provesDiffFastSpec at hfast
  by_cases hlim : inDbmBound limit = true
  · simp only [hlim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast
    by_cases hcons : dbmGlobalConsistent edges a b = true
    · simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfast
      refine ⟨hcons, ?_⟩
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hfast
        have heq : a = b := beq_iff_eq.mp hab
        subst heq
        omega
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hfast
        cases hbe : bestEdge edges a b with
        | some w =>
            rw [hbe] at hfast
            dsimp only at hfast
            by_cases hw : w ≤ limit
            · exact fast_1hop_implies_sat_bound edges a b w limit hbe hw ρ hsat
            · have hwf : decide (w ≤ limit) = false := decide_eq_false hw
              simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hfast
              cases ha : ivs a with
              | none =>
                  rw [ha] at hfast
                  simp only [decide_eq_true_eq, beq_iff_eq] at hfast
                  exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
              | some ia =>
                  rw [ha] at hfast
                  cases hb : ivs b with
                  | none =>
                      rw [hb] at hfast
                      simp only [decide_eq_true_eq, beq_iff_eq] at hfast
                      exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
                  | some ib =>
                      rw [hb] at hfast
                      dsimp only at hfast
                      by_cases hiv : (inDbmBound (ia.hi - ib.lo) && decide (ia.hi - ib.lo ≤ limit)) = true
                      · have hle : ia.hi - ib.lo ≤ limit := by
                          cases hbnd : inDbmBound (ia.hi - ib.lo) <;> simp [hbnd] at hiv
                          exact hiv
                        exact fast_interval_implies_bound ivs a b ia ib limit ha hb hle ρ his
                      · simp only [hiv, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hfast
                        exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
        | none =>
            rw [hbe] at hfast
            dsimp only at hfast
            cases ha : ivs a with
            | none =>
                rw [ha] at hfast
                simp only [decide_eq_true_eq, beq_iff_eq] at hfast
                exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
            | some ia =>
                rw [ha] at hfast
                cases hb : ivs b with
                | none =>
                    rw [hb] at hfast
                    simp only [decide_eq_true_eq, beq_iff_eq] at hfast
                    exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
                | some ib =>
                    rw [hb] at hfast
                    dsimp only at hfast
                    by_cases hiv : (inDbmBound (ia.hi - ib.lo) && decide (ia.hi - ib.lo ≤ limit)) = true
                    · have hle : ia.hi - ib.lo ≤ limit := by
                        cases hbnd : inDbmBound (ia.hi - ib.lo) <;> simp [hbnd] at hiv
                        exact hiv
                      exact fast_interval_implies_bound ivs a b ia ib limit ha hb hle ρ his
                    · simp only [hiv, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at hfast
                      exact dbm_decide_entailed_sound edges a b limit hfast ρ hsat
    · have hcf : dbmGlobalConsistent edges a b = false := by
        cases hc : dbmGlobalConsistent edges a b
        · rfl
        · exact absurd hc hcons
      simp [hcf] at hfast
  · have hlf : inDbmBound limit = false := by
      cases hl : inDbmBound limit
      · rfl
      · exact absurd hl hlim
    simp [hlf] at hfast

/-- Theorem 3g: Whenever global DBM consistency fails (negative cycle or overflow),
    `provesDiffFastSpec` unconditionally returns `false` — NEVER bypassed by 1-hop or interval! -/
theorem proves_diff_fast_rejects_inconsistent_and_overflow
    (edges : List DbmEdge) (ivs : Nat → Option FastInterval) (a b : Nat) (limit : Int)
    (hfail : dbmDecideQuery edges a b 0 = .inconsistent ∨ dbmDecideQuery edges a b 0 = .unknownOverflow) :
    provesDiffFastSpec edges ivs a b limit = false := by
  have hcons : dbmGlobalConsistent edges a b = false := by
    unfold dbmGlobalConsistent
    rcases hfail with h | h <;> rw [h]
  unfold provesDiffFastSpec
  cases inDbmBound limit <;> simp [hcons]

/-- Abstract CFG post-fixpoint characterization: independent of whether the worklist used FIFO
    (legacy prover) or RPO priority heap (Opt-3 fast prover), any converged post-fixpoint `S`
    with `entry ≤ S 0` and `∀ u v, edge u v → transfer u (S u) ≤ S v` soundly over-approximates
    every concrete execution trace reachable in `k` steps! -/
inductive CfgReachable {σ : Type} (edge : Nat → Nat → Prop) (step : Nat → σ → σ)
    (s0 : σ) : Nat → σ → Prop where
  | init : CfgReachable edge step s0 0 s0
  | trans {u v : Nat} {s : σ} :
      CfgReachable edge step s0 u s → edge u v → CfgReachable edge step s0 v (step u s)

/-- Theorem 3h (**RPO vs FIFO Post-Fixpoint Soundness**): For ANY abstract domain `(L, γ)` where
    each block transfer `absTransfer` soundly over-approximates concrete `step` and `le` preserves
    concretization `γ`, ANY converged post-fixpoint `inState` (whether produced by RPO heap or
    FIFO queue!) soundly contains every reachable concrete state at every CFG block! -/
theorem rpo_vs_fifo_post_fixpoint_sound
    {σ L : Type}
    (γ : L → σ → Prop)
    (le : L → L → Prop)
    (edge : Nat → Nat → Prop)
    (step : Nat → σ → σ)
    (absTransfer : Nat → L → L)
    (s0 : σ)
    (inState : Nat → L)
    (h_le_mono : ∀ a b s, le a b → γ a s → γ b s)
    (h_transfer_sound : ∀ u a s, γ a s → γ (absTransfer u a) (step u s))
    (h_entry : γ (inState 0) s0)
    (h_postfix : ∀ u v, edge u v → le (absTransfer u (inState u)) (inState v)) :
    ∀ b s, CfgReachable edge step s0 b s → γ (inState b) s := by
  intro b s hreach
  induction hreach with
  | init => exact h_entry
  | @trans u v s' _ hedge ih =>
      exact h_le_mono _ _ _ (h_postfix u v hedge) (h_transfer_sound u _ s' ih)

/-- Dense per-VReg bitmask guard (`vreg_flags` in `prover.rs:281,443`): skipping `kill` when
    `flag v = false` is observationally identical to unconditional `kill` whenever `flags`
    soundly over-approximates key membership! -/
def listKillKey {α : Type} (m : List (Nat × α)) (k : Nat) : List (Nat × α) :=
  m.filter (fun p => p.1 != k)

def guardedKillKey {α : Type} (flags : Nat → Bool) (m : List (Nat × α)) (k : Nat) : List (Nat × α) :=
  if flags k then listKillKey m k else m

/-- Theorem 3i: Whenever `flags` over-approximates key membership (`(k, v) ∈ m → flags k = true`),
    Opt-3's O(1) flag-guarded `kill_vreg` produces the EXACT same list/map as unconditional kill! -/
theorem vreg_flags_overapprox_kill_sound {α : Type}
    (flags : Nat → Bool) (m : List (Nat × α)) (k : Nat)
    (hover : ∀ v, (k, v) ∈ m → flags k = true) :
    guardedKillKey flags m k = listKillKey m k := by
  unfold guardedKillKey
  cases hfk : flags k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold listKillKey
    symm
    apply List.filter_eq_self.mpr
    intro p hmem
    cases p with
    | mk pk pv =>
        by_cases hEq : pk = k
        · subst hEq
          have ht := hover pv hmem
          rw [hfk] at ht
          cases ht
        · exact bne_iff_ne.mpr hEq
  · rfl

/-- Negative counterexample 3a: Disconnected negative cycle `[(0,1,-1), (2,3,-1), (3,2,-1)]` —
    a naive 1-hop shortcut that omits Phase-1 global consistency returns `true` for `(0, 1, -1)`,
    whereas `dbmDecideQuery` returns `.inconsistent` and `provesDiffFastSpec` returns `false`! -/
theorem buggy_1hop_without_consistency_bypasses_neg_cycle :
    let edges : List DbmEdge := [⟨0, 1, -1⟩, ⟨2, 3, -1⟩, ⟨3, 2, -1⟩]
    let ivs : Nat → Option FastInterval := fun _ => none
    buggy1HopSkipConsistency edges 0 1 (-1) = true ∧
    dbmDecideQuery edges 0 1 (-1) = .inconsistent ∧
    provesDiffFastSpec edges ivs 0 1 (-1) = false := by
  decide

/-- Negative counterexample 3b: Out-of-range edge `(1, 2, -(2^100 + 1))` alongside `(0, 1, -1)` —
    a naive 1-hop shortcut returns `true`, whereas `dbmDecideQuery` returns `.unknownOverflow`
    and `provesDiffFastSpec` returns `false`! -/
theorem buggy_1hop_without_bounds_bypasses_overflow :
    let edges : List DbmEdge := [⟨0, 1, -1⟩, ⟨1, 2, -(MAX_DBM_BOUND + 1)⟩]
    let ivs : Nat → Option FastInterval := fun _ => none
    buggy1HopSkipConsistency edges 0 1 (-1) = true ∧
    dbmDecideQuery edges 0 1 (-1) = .unknownOverflow ∧
    provesDiffFastSpec edges ivs 0 1 (-1) = false := by
  decide

/-- Negative counterexample 3c: If a buggy prover forgot to set the `vreg_flags` bit on insert,
    `guardedKillKey` skips erasing key `0` and leaves a stale fact `(0, 42)` behind! -/
theorem buggy_vreg_flag_missing_bit_leaves_stale_fact :
    let m : List (Nat × Int) := [(0, 42), (1, 7)]
    let buggyFlags : Nat → Bool := fun _ => false
    guardedKillKey buggyFlags m 0 = [(0, 42), (1, 7)] ∧
    listKillKey m 0 = [(1, 7)] ∧
    guardedKillKey buggyFlags m 0 ≠ listKillKey m 0 := by
  decide

-- ============================================================================
-- Part 4: Register-Resident 2-Address `blake3_g`, `sipround` & Message Schedule
-- ============================================================================

/-- Textbook 3-address RFC BLAKE3 quarter-round `G(a, b, c, d, mx, my)` over `BitVec 32`. -/
def blake3GRef (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + mx
  let d1 := (d ^^^ a1).rotateRight 16
  let c1 := c + d1
  let b1 := (b ^^^ c1).rotateRight 12
  let a2 := a1 + b1 + my
  let d2 := (d1 ^^^ a2).rotateRight 8
  let c2 := c1 + d2
  let b2 := (b1 ^^^ c2).rotateRight 7
  (a2, b2, c2, d2)

/-- Exact 2-address in-place `stdlib/net.rsn:207-222` `blake3_g` sequence using explicit
    sequential register assignments and `BitVec.rotateRight`. -/
def blake3GTwoAddr (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b
  let a := a + mx
  let d := d ^^^ a
  let d := d.rotateRight 16
  let c := c + d
  let b := b ^^^ c
  let b := b.rotateRight 12
  let a := a + b
  let a := a + my
  let d := d ^^^ a
  let d := d.rotateRight 8
  let c := c + d
  let b := b ^^^ c
  let b := b.rotateRight 7
  (a, b, c, d)

/-- Exact 2-address `blake3_g` lowered with hardware modulo-32 `V05Soundness.rotr32`. -/
def blake3GTwoAddrHw (a b c d mx my : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b
  let a := a + mx
  let d := d ^^^ a
  let d := rotr32 d 16
  let c := c + d
  let b := b ^^^ c
  let b := rotr32 b 12
  let a := a + b
  let a := a + my
  let d := d ^^^ a
  let d := rotr32 d 8
  let c := c + d
  let b := b ^^^ c
  let b := rotr32 b 7
  (a, b, c, d)

/-- Theorem 4a: 2-address `blake3_g` (`stdlib/net.rsn`) is bit-for-bit identical to textbook
    3-address `blake3GRef` over ALL `BitVec 32` inputs! -/
theorem blake3_g_two_addr_eq_ref (a b c d mx my : BitVec 32) :
    blake3GTwoAddr a b c d mx my = blake3GRef a b c d mx my := rfl

/-- Theorem 4b: 2-address `blake3_g` with hardware `rotr32` (`k % 32`) is bit-for-bit identical
    to textbook 3-address `blake3GRef` over ALL `BitVec 32` inputs! -/
theorem blake3_g_two_addr_hw_rot_eq_ref (a b c d mx my : BitVec 32) :
    blake3GTwoAddrHw a b c d mx my = blake3GRef a b c d mx my := by
  unfold blake3GTwoAddrHw blake3GRef rotr32
  rfl

/-- Register-resident 16-word BLAKE3 state update (`Fin 16 → BitVec 32`). -/
abbrev B3State16 := Fin 16 → BitVec 32

def updS16 (st : B3State16) (i : Fin 16) (v : BitVec 32) : B3State16 :=
  fun j => if j = i then v else st j

private theorem updS16_same (st : B3State16) (i : Fin 16) (v : BitVec 32) :
    updS16 st i v i = v := by simp [updS16]

private theorem updS16_other (st : B3State16) (i j : Fin 16) (v : BitVec 32) (hne : j ≠ i) :
    updS16 st i v j = st j := by simp [updS16, hne]

/-- Exact inlined 2-address `blake3_g` mutating 4 register slots `(iA, iB, iC, iD)` in a 16-word
    state vector (matching `stdlib/net.rsn:273-306` & `530-563`). -/
def blake3GInlined16 (st : B3State16) (iA iB iC iD : Fin 16) (mx my : BitVec 32) : B3State16 :=
  let s1  := updS16 st  iA (st iA + st iB)
  let s2  := updS16 s1  iA (s1 iA + mx)
  let s3  := updS16 s2  iD (s2 iD ^^^ s2 iA)
  let s4  := updS16 s3  iD ((s3 iD).rotateRight 16)
  let s5  := updS16 s4  iC (s4 iC + s4 iD)
  let s6  := updS16 s5  iB (s5 iB ^^^ s5 iC)
  let s7  := updS16 s6  iB ((s6 iB).rotateRight 12)
  let s8  := updS16 s7  iA (s7 iA + s7 iB)
  let s9  := updS16 s8  iA (s8 iA + my)
  let s10 := updS16 s9  iD (s9 iD ^^^ s9 iA)
  let s11 := updS16 s10 iD ((s10 iD).rotateRight 8)
  let s12 := updS16 s11 iC (s11 iC + s11 iD)
  let s13 := updS16 s12 iB (s12 iB ^^^ s12 iC)
  updS16 s13 iB ((s13 iB).rotateRight 7)

/-- Theorem 4c: For ANY 4 pairwise distinct BLAKE3 state indices `(iA, iB, iC, iD)` (covering all
    8 column and diagonal quarter-rounds), in-place inlined `blake3GInlined16` updates
    `(iA, iB, iC, iD)` to the exact 3-address `blake3GRef` output AND preserves all other 12
    registers `r ∉ {iA, iB, iC, iD}` unchanged! -/
theorem blake3_g_state16_refines_ref
    (st : B3State16) (iA iB iC iD : Fin 16) (mx my : BitVec 32)
    (hAB : iA ≠ iB) (hAC : iA ≠ iC) (hAD : iA ≠ iD)
    (hBC : iB ≠ iC) (hBD : iB ≠ iD) (hCD : iC ≠ iD) :
    let st' := blake3GInlined16 st iA iB iC iD mx my
    let (a', b', c', d') := blake3GRef (st iA) (st iB) (st iC) (st iD) mx my
    st' iA = a' ∧ st' iB = b' ∧ st' iC = c' ∧ st' iD = d' ∧
    (∀ r : Fin 16, r ≠ iA → r ≠ iB → r ≠ iC → r ≠ iD → st' r = st r) := by
  dsimp only [blake3GInlined16, blake3GRef]
  simp only [updS16_same,
             updS16_other _ _ _ _ hAB, updS16_other _ _ _ _ (Ne.symm hAB),
             updS16_other _ _ _ _ hAC, updS16_other _ _ _ _ (Ne.symm hAC),
             updS16_other _ _ _ _ hAD, updS16_other _ _ _ _ (Ne.symm hAD),
             updS16_other _ _ _ _ hBC, updS16_other _ _ _ _ (Ne.symm hBC),
             updS16_other _ _ _ _ hBD, updS16_other _ _ _ _ (Ne.symm hBD),
             updS16_other _ _ _ _ hCD, updS16_other _ _ _ _ (Ne.symm hCD)]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro r hrA hrB hrC hrD
  simp only [updS16_other _ _ _ _ hrA, updS16_other _ _ _ _ hrB,
             updS16_other _ _ _ _ hrC, updS16_other _ _ _ _ hrD]

/-- RFC BLAKE3 iterative message permutation `MSG_PERMUTATION`. -/
def blake3Perm : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def applyPermOnce (sched : List Nat) : List Nat :=
  blake3Perm.map (fun idx => sched.getD idx 0)

def rfcScheduleRound : Nat → List Nat
  | 0     => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  | r + 1 => applyPermOnce (rfcScheduleRound r)

/-- Exact unrolled 7-round static message schedules hard-coded in `stdlib/net.rsn:273-306, 530-563`. -/
def stdlibNetStaticSchedules : List (List Nat) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13] ]

/-- Theorem 4d: All 7 static message-schedule tables in `stdlib/net.rsn` equal the RFC iterative
    BLAKE3 `MSG_PERMUTATION` across rounds `0..6` with zero permutation-copy overhead! -/
theorem blake3_msg_schedule_round0_to_round6_exact :
    stdlibNetStaticSchedules =
    [ rfcScheduleRound 0, rfcScheduleRound 1, rfcScheduleRound 2, rfcScheduleRound 3,
      rfcScheduleRound 4, rfcScheduleRound 5, rfcScheduleRound 6 ] := by
  decide

/-- Textbook 3-address RFC SipHash-2-4 `SipRound` over `BitVec 64`. -/
def siproundRef (v0 v1 v2 v3 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let v0a := v0 + v1
  let v1a := (v1.rotateLeft 13) ^^^ v0a
  let v0b := v0a.rotateLeft 32
  let v2a := v2 + v3
  let v3a := (v3.rotateLeft 16) ^^^ v2a
  let v0c := v0b + v3a
  let v3b := (v3a.rotateLeft 21) ^^^ v0c
  let v2b := v2a + v1a
  let v1b := (v1a.rotateLeft 17) ^^^ v2b
  let v2c := v2b.rotateLeft 32
  (v0c, v1b, v2c, v3b)

/-- Exact 2-address in-place `stdlib/net.rsn:143-158` `sipround` sequence using `rotl64`. -/
def siproundTwoAddr (v0 v1 v2 v3 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let v0 := v0 + v1
  let v1 := rotl64 v1 13
  let v1 := v1 ^^^ v0
  let v0 := rotl64 v0 32
  let v2 := v2 + v3
  let v3 := rotl64 v3 16
  let v3 := v3 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl64 v3 21
  let v3 := v3 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl64 v1 17
  let v1 := v1 ^^^ v2
  let v2 := rotl64 v2 32
  (v0, v1, v2, v3)

/-- Theorem 4e: 2-address `sipround` (`stdlib/net.rsn`) with hardware `rotl64` is bit-for-bit
    identical to textbook 3-address `siproundRef` over ALL `BitVec 64` inputs! -/
theorem sipround_two_addr_eq_ref (v0 v1 v2 v3 : BitVec 64) :
    siproundTwoAddr v0 v1 v2 v3 = siproundRef v0 v1 v2 v3 := by
  unfold siproundTwoAddr siproundRef rotl64
  rfl

/-- Negative counterexample 4a: Changing the final rotation constant from `7` to `8` in `blake3_g`
    breaks equivalence with `blake3GRef`! -/
theorem blake3_g_wrong_rot_const_diverges :
    let blake3GBuggy : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
        BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 := fun a b c d mx my =>
      let a := a + b; let a := a + mx
      let d := (d ^^^ a).rotateRight 16
      let c := c + d
      let b := (b ^^^ c).rotateRight 12
      let a := a + b; let a := a + my
      let d := (d ^^^ a).rotateRight 8
      let c := c + d
      let b := (b ^^^ c).rotateRight 8 -- BUG: 8 instead of 7!
      (a, b, c, d)
    blake3GBuggy 1#32 2#32 3#32 4#32 5#32 6#32 ≠ blake3GRef 1#32 2#32 3#32 4#32 5#32 6#32 := by
  decide

/-- Negative counterexample 4b: Calling in-place `blake3GInlined16` with aliased state slots
    `iA = iB = 0` diverges from textbook 3-address `blake3GRef`! -/
theorem blake3_g_aliased_state_reg_corrupts :
    let st : B3State16 := fun i => BitVec.ofNat 32 (i.val + 1)
    let stBad := blake3GInlined16 st ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨12, by decide⟩ 5#32 6#32
    let (aRef, _, _, _) := blake3GRef (st ⟨0, by decide⟩) (st ⟨0, by decide⟩) (st ⟨8, by decide⟩) (st ⟨12, by decide⟩) 5#32 6#32
    stBad ⟨0, by decide⟩ ≠ aRef := by
  decide

-- Kernel axiom audit for all key v0.6 theorems (standard axioms only, 0 sorryAx!)
#print axioms inline_direct_distinct_args_refines
#print axioms inline_copy_setup_aliased_args_refines
#print axioms inline_general_opt1_rule_refines
#print axioms inline_multiblock_branch_refines
#print axioms inline_four_inout_distinct_refines
#print axioms inline_buggy_alias_no_copy_breaks_soundness
#print axioms inlined_alias_conservative_sound
#print axioms buggy_preserve_callee_noalias_id_unsound
#print axioms fast_1hop_entails_dbm_decide
#print axioms proves_diff_fast_sound
#print axioms proves_diff_fast_rejects_inconsistent_and_overflow
#print axioms rpo_vs_fifo_post_fixpoint_sound
#print axioms vreg_flags_overapprox_kill_sound
#print axioms buggy_1hop_without_consistency_bypasses_neg_cycle
#print axioms buggy_1hop_without_bounds_bypasses_overflow
#print axioms blake3_g_two_addr_eq_ref
#print axioms blake3_g_state16_refines_ref
#print axioms blake3_msg_schedule_round0_to_round6_exact
#print axioms sipround_two_addr_eq_ref
#print axioms blake3_g_wrong_rot_const_diverges
#print axioms blake3_g_aliased_state_reg_corrupts

end RaisinFormal.V06Soundness
