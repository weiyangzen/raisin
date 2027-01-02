-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Wave-26 (`VER-027`): Machine-Checked Lean 4.29 Soundness Proofs for `v1.5-occam` Contracts.
-- Proves ALL 5 frozen contracts in read-only `Specs.Contracts.V26OccamContracts`:
--   0 sorry, 0 custom axiom, 0 native_decide ({propext, Classical.choice, Quot.sound} only).

import Specs.Contracts.V26OccamContracts

namespace Proofs.V26OccamSoundness

open RaisinFormal.V26Occam

/-- Proof 1a: `#59` wrap-safe `SubRel` (`off + len <= baseLen` & `i < len` => non-wrap & `< baseLen`). -/
theorem subrel_nowrap_sound : SubRelNoWrapProp := by
  intro off len baseLen i hsum hi
  have hlt : off.toNat + i.toNat < baseLen.toNat := by omega
  have hbound : off.toNat + i.toNat < 2 ^ 64 := by
    have hb := baseLen.isLt
    omega
  have hadd : (off + i).toNat = off.toNat + i.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hbound
  exact ⟨hadd, by omega⟩

/-- Proof 1b: Negative counterexample (`P0-TRAP-01`) showing runtime wrapped `(off + len) <= baseLen` is unsound. -/
theorem subrel_wrapped_guard_counterexample : SubRelWrappedGuardCounterexample := by
  refine ⟨BitVec.ofNat 64 5, BitVec.ofNat 64 (2 ^ 64 - 3), BitVec.ofNat 64 10, BitVec.ofNat 64 100, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Proof 2: `#58` IEEE-754 `else`-branch `NaN` & `-0.0` soundness. -/
theorem fp_else_nan_sound : FpElseNanSoundProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hge
    cases x with
    | nan => simp [FpVal.ieeeGeZero] at hge
    | negInf => rfl
    | finite neg mag => rfl
    | negZero => rfl
    | posZero => rfl
    | posInf => rfl
  · exact ⟨.nan, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Helper lemma: zero writes to `x` along `tr` leaves `env x` unchanged. -/
private theorem execTrace_unchanged_of_zero_writes :
    ∀ (tr : List Stmt) (env : Nat → Nat) (x : Nat),
      countWrites tr x = 0 →
      execTrace env tr x = env x := by
  intro tr
  induction tr with
  | nil =>
    intro env x _
    rfl
  | cons s rest ih =>
    intro env x hzero
    -- Unfold `countWrites (s :: rest) x`
    have hfold : ∀ (l : List Stmt) (acc : Nat),
        l.foldl (fun a st => if st.writes x then a + 1 else a) acc =
        acc + l.foldl (fun a st => if st.writes x then a + 1 else a) 0 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl iht =>
        intro acc
        simp only [List.foldl]
        cases hw : hd.writes x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [iht acc]
        · simp only [↓reduceIte]
          rw [iht (acc + 1), iht 1]
          omega
    unfold countWrites at hzero
    simp only [List.foldl] at hzero
    cases hsw : s.writes x with
    | true =>
      simp only [hsw, ↓reduceIte] at hzero
      rw [hfold rest 1] at hzero
      omega
    | false =>
      simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hzero
      have hrest : countWrites rest x = 0 := hzero
      have hstep : execStmt env s x = env x := by
        cases s with
        | assign v val =>
          simp only [Stmt.writes] at hsw
          simp only [execStmt]
          have hne : (x == v) = false := by
            cases hxv : (x == v)
            · rfl
            · have heq : x = v := eq_of_beq hxv
              subst heq
              simp at hsw
          simp [hne]
        | inoutMut v val =>
          simp only [Stmt.writes] at hsw
          simp only [execStmt]
          have hne : (x == v) = false := by
            cases hxv : (x == v)
            · rfl
            · have heq : x = v := eq_of_beq hxv
              subst heq
              simp at hsw
          simp [hne]
        | arrayStore v val =>
          simp only [Stmt.writes] at hsw
          simp only [execStmt]
          have hne : (x == v) = false := by
            cases hxv : (x == v)
            · rfl
            · have heq : x = v := eq_of_beq hxv
              subst heq
              simp at hsw
          simp [hne]
      simp only [execTrace]
      rw [ih (execStmt env s) x hrest, hstep]

/-- Proof 3: Non-SSA Dominator GVN soundness + 1-reassignment parameter counterexample (`P0-TRAP-08`). -/
theorem non_ssa_gvn_sound : NonSsaGvnSoundProp := by
  refine ⟨?_, ?_⟩
  · intro env tr x y f hx hy
    have hzx : countWrites tr x = 0 := by omega
    have hzy : countWrites tr y = 0 := by omega
    rw [execTrace_unchanged_of_zero_writes tr env x hzx, execTrace_unchanged_of_zero_writes tr env y hzy]
  · refine ⟨fun _ => 0, [Stmt.assign 0 42], 0, ?_, ?_⟩
    · rfl
    · decide

/-- Proof 4: ARM64 `d8..d15` 4-region frame alignment & pairwise disjointness (`P0-TRAP-05`). -/
theorem arm64_fp_frame_align_sound : Arm64FpFrameAlignProp := by
  intro l hfp
  unfold Arm64FrameLayout.frameSize Arm64FrameLayout.localsEnd Arm64FrameLayout.localsOff
         Arm64FrameLayout.fpEnd Arm64FrameLayout.fpOff Arm64FrameLayout.gprEnd
         Arm64FrameLayout.gprOff align16
  omega

/-- Proof 5a: Pure canonical `TestConeSpec` projection soundness by induction on `fuel`. -/
private theorem cone_projection_eq :
    ∀ (fuel : Nat) (m1 m2 : MiniModule) (reach : Nat → Bool) (root : Nat),
      reach root = true →
      CallClosed m1 reach →
      PureCone m1 reach →
      ConeEq m1 m2 reach →
      evalCone fuel m1 root = evalCone fuel m2 root := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _
    rfl
  | succ n ih =>
    intro m1 m2 reach root hreach hclosed hpure hceq
    have ⟨hfn, hro⟩ := hceq root hreach
    simp only [evalCone]
    rw [← hfn]
    cases hf1 : m1.funcs root with
    | none => rfl
    | some f =>
      have ⟨hno_os, hno_ext⟩ := hpure root f hreach hf1
      have hro_eq : m1.rodata f.rodataIdx = m2.rodata f.rodataIdx := hro f hf1
      simp only [hno_os, hno_ext, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hro_eq]
      cases hcal : f.callee with
      | none => rfl
      | some cid =>
        have hcid_reach : reach cid = true := hclosed root f cid hreach hf1 hcal
        simp only
        rw [ih m1 m2 reach cid hcid_reach hclosed hpure hceq]

/-- Proof 5: Complete `ConeCacheSoundProp` (projection soundness + missing-rodata & impure-OS counterexamples). -/
theorem cone_cache_sound : ConeCacheSoundProp := by
  refine ⟨cone_projection_eq, ?_, ?_⟩
  · -- Counterexample 1: same pure function body, differing `rodata` -> different results!
    let f0 : MiniFn := { bodyVal := 1, rodataIdx := 0, callee := none, hasOsCall := false, hasExtern := false }
    let m1 : MiniModule := { funcs := fun _ => some f0, rodata := fun _ => 10, hostWorld := 0 }
    let m2 : MiniModule := { funcs := fun _ => some f0, rodata := fun _ => 20, hostWorld := 0 }
    refine ⟨m1, m2, 0, rfl, ?_, ?_⟩
    · intro f hf
      cases hf
      exact ⟨rfl, rfl, rfl⟩
    · decide
  · -- Counterexample 2: identical `funcs` + `rodata`, but `hasOsCall = true` differs on `hostWorld`!
    let f_io : MiniFn := { bodyVal := 1, rodataIdx := 0, callee := none, hasOsCall := true, hasExtern := false }
    let m1 : MiniModule := { funcs := fun _ => some f_io, rodata := fun _ => 10, hostWorld := 100 }
    let m2 : MiniModule := { funcs := fun _ => some f_io, rodata := fun _ => 10, hostWorld := 200 }
    refine ⟨m1, m2, fun _ => true, 0, rfl, ?_, ?_, ?_⟩
    · intro _ f _ _ hf hcal
      cases hf
      cases hcal
    · intro _ _; exact ⟨rfl, fun _ _ => rfl⟩
    · decide

/-- Master Wave-26 conjunction certified by external `leanchecker` (`0 sorry`, `0 axiom`, `0 native_decide`). -/
theorem v26_all_sound :
    SubRelNoWrapProp ∧
    SubRelWrappedGuardCounterexample ∧
    FpElseNanSoundProp ∧
    NonSsaGvnSoundProp ∧
    Arm64FpFrameAlignProp ∧
    ConeCacheSoundProp :=
  ⟨subrel_nowrap_sound, subrel_wrapped_guard_counterexample, fp_else_nan_sound,
   non_ssa_gvn_sound, arm64_fp_frame_align_sound, cone_cache_sound⟩

end Proofs.V26OccamSoundness
