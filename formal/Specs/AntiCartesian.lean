/-!
SPDX-License-Identifier: Apache-2.0

# Raisin Formal Specification — Anti-Cartesian Soundness Laws

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
Mechanizes the 4 Raisin v0.1 safety & exclusion laws (incorporating Cycle 1 63a Grill fixes):
1. Law 1: `Table<T>` Auto-SoA flattening excludes recursive ADTs/structs.
2. Law 2: Static `@r` Arena region tagging excludes use-after-reset (`E_ARENA_USE_AFTER_RESET`).
3. Law 3: `ExternMayAlias` slices cannot bind `inout noalias` parameters without `disjoint_check`.
4. Law 4: Transitive effect hierarchy (`pure < mem < io`) forbids impure calls from pure kernels.
-/

namespace RaisinFormal.AntiCartesian

inductive PrimTy where
  | u8 | i32 | u32 | i64 | u64 | f32 | f64 | bool | void
  deriving DecidableEq, Repr

abbrev TyId := Nat

inductive RTy where
  | prim      : PrimTy → RTy
  | structRef : TyId → RTy
  | table     : RTy → RTy
  | slice     : PrimTy → Nat → Bool → RTy -- elem, region, isOwned
  deriving DecidableEq, Repr

inductive StructDecl where
  | flat      : List RTy → StructDecl
  | recursive : TyId → List RTy → StructDecl
  deriving DecidableEq, Repr

abbrev TyEnv := TyId → Option StructDecl

mutual
  inductive FlatCols (env : TyEnv) : RTy → Nat → Prop where
    | prim (p : PrimTy) : FlatCols env (.prim p) 1
    | flatStruct (id : TyId) (fs : List RTy) (n : Nat)
        (hdef : env id = some (.flat fs))
        (hfs : FlatListCols env fs n) : FlatCols env (.structRef id) n

  inductive FlatListCols (env : TyEnv) : List RTy → Nat → Prop where
    | nil : FlatListCols env [] 0
    | cons (t : RTy) (ts : List RTy) (n m : Nat)
        (ht : FlatCols env t n) (hts : FlatListCols env ts m) :
        FlatListCols env (t :: ts) (n + m)
end

mutual
  inductive HasRecStruct (env : TyEnv) : RTy → Prop where
    | direct (id selfId : TyId) (fs : List RTy)
        (hdef : env id = some (.recursive selfId fs)) : HasRecStruct env (.structRef id)
    | inStruct (id : TyId) (fs : List RTy)
        (hdef : env id = some (.flat fs))
        (hmem : ListHasRecStruct env fs) : HasRecStruct env (.structRef id)

  inductive ListHasRecStruct (env : TyEnv) : List RTy → Prop where
    | head (t : RTy) (ts : List RTy) (h : HasRecStruct env t) : ListHasRecStruct env (t :: ts)
    | tail (t : RTy) (ts : List RTy) (h : ListHasRecStruct env ts) : ListHasRecStruct env (t :: ts)
end

theorem flatCols_no_rec {env : TyEnv} {t : RTy} {n : Nat}
    (h : FlatCols env t n) : ¬ HasRecStruct env t :=
  @FlatCols.rec env
    (fun t _ _ => ¬ HasRecStruct env t)
    (fun ts _ _ => ¬ ListHasRecStruct env ts)
    (fun _ hc => by cases hc)
    (fun _ _ _ hdef _ ih hc => by
      cases hc with
      | direct _ _ _ hdef' => rw [hdef] at hdef'; cases hdef'
      | inStruct _ _ hdef' hmem =>
        rw [hdef] at hdef'; injection hdef' with hEq; injection hEq with hF; subst hF; exact ih hmem)
    (fun hc => by cases hc)
    (fun _ _ _ _ _ _ ihH ihT hc => by cases hc with | head _ _ h => exact ihH h | tail _ _ h => exact ihT h)
    t n h

/-- **Law 1**: Every valid Auto-SoA `Table<T>` has finite flat columns and zero recursive structs. -/
theorem law1_table_excludes_recursive (env : TyEnv) (t : RTy) (n : Nat)
    (hflat : FlatCols env t n) : ¬ HasRecStruct env t ∧ ∃ k, FlatCols env t k :=
  ⟨flatCols_no_rec hflat, ⟨n, hflat⟩⟩

-- Law 2: Static `@r` Arena region tagging excludes use-after-reset without runtime gen checks.
abbrev RegionId := Nat
abbrev ResetSet := RegionId → Bool

inductive ArenaStmt where
  | nop
  | access : RegionId → ArenaStmt
  | reset  : RegionId → ArenaStmt
  | seq    : ArenaStmt → ArenaStmt → ArenaStmt
  deriving DecidableEq, Repr

def execReset : ResetSet → ArenaStmt → ResetSet
  | rs, .nop => rs
  | rs, .access _ => rs
  | rs, .reset r => fun x => if x == r then true else rs x
  | rs, .seq s1 s2 => execReset (execReset rs s1) s2

def SafeArenaExec : ResetSet → ArenaStmt → Prop
  | _, .nop => True
  | rs, .access r => rs r = false
  | _, .reset _ => True
  | rs, .seq s1 s2 => SafeArenaExec rs s1 ∧ SafeArenaExec (execReset rs s1) s2

inductive WFRegion : ResetSet → ArenaStmt → ResetSet → Prop where
  | nop {rs} : WFRegion rs .nop rs
  | access {rs r} (hlive : rs r = false) : WFRegion rs (.access r) rs
  | reset {rs r} : WFRegion rs (.reset r) (fun x => if x == r then true else rs x)
  | seq {rs1 rs2 rs3 s1 s2}
      (h1 : WFRegion rs1 s1 rs2) (h2 : WFRegion rs2 s2 rs3) : WFRegion rs1 (.seq s1 s2) rs3

private theorem wf_exec_eq {rs1 rs2 s} (h : WFRegion rs1 s rs2) : execReset rs1 s = rs2 := by
  induction h with
  | nop => rfl
  | access _ => rfl
  | reset => rfl
  | seq _ _ ih1 ih2 => simp [execReset, ih1, ih2]

/-- **Law 2**: Well-typed `@r` region programs never access a slice after `arena.reset()`. -/
theorem law2_arena_no_use_after_reset {rs1 rs2 s} (h : WFRegion rs1 s rs2) :
    SafeArenaExec rs1 s := by
  induction h with
  | nop => trivial
  | access hlive => exact hlive
  | reset => trivial
  | seq h1 _ ih1 ih2 =>
    refine ⟨ih1, ?_⟩
    rw [wf_exec_eq h1]
    exact ih2

-- Law 3: Provenance (`Owned` vs `ExternMayAlias`) & `disjoint_check` gate for `inout noalias`.
inductive Prov where
  | owned (root : Nat)
  | externMayAlias
  deriving DecidableEq, Repr

def DisjointCertified (p1 p2 : Prov) (checked : Bool) : Prop :=
  match p1, p2 with
  | .owned r1, .owned r2 => r1 ≠ r2
  | _, _ => checked = true

/-- **Law 3**: Any `inout` call involving `ExternMayAlias` requires an explicit `disjoint_check`. -/
theorem law3_extern_alias_requires_disjoint_check (p1 p2 : Prov) (checked : Bool)
    (h : DisjointCertified p1 p2 checked)
    (hex : p1 = .externMayAlias ∨ p2 = .externMayAlias) : checked = true := by
  rcases hex with rfl | rfl
  · simpa [DisjointCertified] using h
  · cases p1 <;> simpa [DisjointCertified] using h

-- Law 4: Transitive effect hierarchy (`pure = 0 < mem = 1 < io = 2`).
inductive Effect where | pure | mem | io deriving DecidableEq, Repr

def effRank : Effect → Nat
  | .pure => 0
  | .mem  => 1
  | .io   => 2

def EffectSafe (caller callee : Effect) : Prop := effRank callee ≤ effRank caller

/-- **Law 4**: A `pure` kernel cannot call `mem` or `io` functions. -/
theorem law4_pure_cannot_call_impure (callee : Effect)
    (h : EffectSafe .pure callee) : callee = .pure := by
  cases callee <;> simp [EffectSafe, effRank] at h ⊢

/-- Unified master bundle of all 4 Raisin Anti-Cartesian Soundness Laws. -/
theorem raisin_anti_cartesian_sound
    (env : TyEnv) (t : RTy) (n : Nat) (hflat : FlatCols env t n)
    (rs1 rs2 : ResetSet) (s : ArenaStmt) (hreg : WFRegion rs1 s rs2)
    (p1 p2 : Prov) (chk : Bool) (hdisj : DisjointCertified p1 p2 chk)
    (callee : Effect) (heff : EffectSafe .pure callee) :
    (¬ HasRecStruct env t) ∧
    SafeArenaExec rs1 s ∧
    ((p1 = .externMayAlias ∨ p2 = .externMayAlias) → chk = true) ∧
    callee = .pure :=
  ⟨flatCols_no_rec hflat,
   law2_arena_no_use_after_reset hreg,
   law3_extern_alias_requires_disjoint_check p1 p2 chk hdisj,
   law4_pure_cannot_call_impure callee heff⟩

#print axioms raisin_anti_cartesian_sound

end RaisinFormal.AntiCartesian
