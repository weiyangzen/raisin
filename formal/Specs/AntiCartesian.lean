/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Raisin Formal Specification — Anti-Cartesian Soundness Laws & Checked `Table<T>` Auto-SoA Layout

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
NGP-Boost Round 3 (`R3-11` / `F29`–`F32`):
1. Law 1 (`R3-11 / F29`): Full `Table<T>` Auto-SoA `TableLayout` representing field paths,
   primitive byte widths, 64B-aligned column byte offsets, row capacity, checked total allocation size,
   pairwise column range disjointness, unique field paths, and recursive-struct exclusion
   (`law1_table_layout_excludes_recursive`, `law1_dup_field_path_impossible`,
   `law1_overlapping_column_offsets_impossible`).
2. Law 2: Static `@r` Arena region tagging (lifted to multi-hop `ArenaMachine` with `arenaId` &
   `PairwiseDisjointHandles` in `StateMachines.lean`).
3. Law 3: `ExternMayAlias` provenance & `disjoint_check` gate (lifted to range-based `ProvLeaseMachine`).
4. Law 4: Transitive effect hierarchy (`pure < mem < io`) lifted to multi-hop call graphs (`EffectCallGraph`).
-/

namespace RaisinFormal.AntiCartesian

inductive PrimTy where
  | u8 | i32 | u32 | i64 | u64 | f32 | f64 | bool | void
  deriving DecidableEq, Repr

def PrimTy.byteSize : PrimTy → Nat
  | .u8 | .bool => 1
  | .i32 | .u32 | .f32 => 4
  | .i64 | .u64 | .f64 => 8
  | .void => 0

abbrev TyId := Nat

inductive RTy where
  | prim      : PrimTy → RTy
  | structRef : TyId → RTy
  | table     : RTy → RTy
  | slice     : PrimTy → Nat → Bool → RTy -- elem, region, isOwned
  deriving DecidableEq, Repr

inductive StructDecl where
  | flat      : List (String × RTy) → StructDecl
  | recursive : TyId → List (String × RTy) → StructDecl
  deriving DecidableEq, Repr

abbrev TyEnv := TyId → Option StructDecl

def TABLE_U64_LIMIT : Nat := 18446744073709551615

def joinFieldPath (pfx name : String) : String :=
  if pfx == "" then name else pfx ++ "." ++ name

/-- Explicit Auto-SoA flattened column descriptor matching `mir.rs::SoaColumn` (`R3-11`). -/
structure SoaColSpec where
  colIdx     : Nat
  fieldPath  : String
  elem       : PrimTy
  byteOffset : Nat
  align64    : Bool
  deriving DecidableEq, Repr

def colByteSpan (rowCap : Nat) (c : SoaColSpec) : Nat :=
  rowCap * c.elem.byteSize

/-- 64-byte padded column span matching `ref_eval.rs:327-333` (`R3-11 / P1`). -/
def colPaddedSpan (rowCap : Nat) (c : SoaColSpec) : Nat :=
  ((colByteSpan rowCap c + 63) / 64) * 64

/-- Exact sum of 64B-padded column spans matching `ref_eval.rs` allocation size (`Turn-4 P1`). -/
def sumColPaddedSpans (rowCap : Nat) : List SoaColSpec → Nat
  | [] => 0
  | c :: cs => colPaddedSpan rowCap c + sumColPaddedSpans rowCap cs

/-- Explicit `Table<T>` columnar layout with field paths, column offsets, alignment padding,
    and checked total allocation size (`R3-11 / F29`). -/
structure TableLayout where
  elemTy     : RTy
  rowCap     : Nat
  totalBytes : Nat
  cols       : List SoaColSpec
  deriving DecidableEq, Repr

mutual
  /-- Named-field flattening (`Turn-4 P1`): preserves EXACT field-path identity and primitive type! -/
  inductive FlatCols (env : TyEnv) : String → RTy → List (String × PrimTy) → Prop where
    | prim (pfx : String) (p : PrimTy) (hne : pfx ≠ "") : FlatCols env pfx (.prim p) [(pfx, p)]
    | flatStruct (pfx : String) (id : TyId) (fs : List (String × RTy)) (ps : List (String × PrimTy))
        (hdef : env id = some (.flat fs))
        (hfs : FlatListCols env pfx fs ps) : FlatCols env pfx (.structRef id) ps

  inductive FlatListCols (env : TyEnv) : String → List (String × RTy) → List (String × PrimTy) → Prop where
    | nil (pfx : String) : FlatListCols env pfx [] []
    | cons (pfx fname : String) (t : RTy) (ts : List (String × RTy)) (p1 p2 : List (String × PrimTy))
        (hfne : fname ≠ "")
        (ht : FlatCols env (joinFieldPath pfx fname) t p1)
        (hts : FlatListCols env pfx ts p2) :
        FlatListCols env pfx ((fname, t) :: ts) (p1 ++ p2)
end

/-- Valid `Table<T>` layout witness (`R3-11 / Turn-4 P1`):
    - `T` flattens to exact named primitive columns `ps : List (String × PrimTy)`,
    - every column has EXACT matching `fieldPath = ps[i].1`, `elem = ps[i].2`, `colIdx = i`,
      non-empty `fieldPath`, 64B alignment (`byteOffset % 64 = 0`),
    - packed contiguous 64B-padded byte offsets (`cols[0].byteOffset = 0`,
      `cols[i+1].byteOffset = cols[i].byteOffset + colPaddedSpan rowCap cols[i]`),
    - EXACT `totalBytes = sumColPaddedSpans rowCap cols ≤ TABLE_U64_LIMIT` with `totalBytes % 64 = 0`, AND
    - all field paths are pairwise distinct! -/
inductive ValidTableLayout (env : TyEnv) : TableLayout → Prop where
  | mk (t : RTy) (rowCap totalBytes : Nat) (ps : List (String × PrimTy)) (cols : List SoaColSpec)
      (hflat : FlatCols env "" t ps ∨ (∃ p, t = .prim p ∧ ps = [("value", p)]))
      (hlen : cols.length = ps.length)
      (hcap : totalBytes ≤ TABLE_U64_LIMIT)
      (htotExact : totalBytes = sumColPaddedSpans rowCap cols)
      (htotAlign : totalBytes % 64 = 0)
      (hfirst : ∀ (h0 : 0 < cols.length), cols[0].byteOffset = 0)
      (hpacked : ∀ i (hi : i + 1 < cols.length),
        cols[i + 1].byteOffset = cols[i].byteOffset + colPaddedSpan rowCap cols[i])
      (hmatch : ∀ i (hi : i < cols.length) (hp : i < ps.length),
        cols[i].fieldPath = ps[i].1 ∧ cols[i].elem = ps[i].2 ∧ cols[i].colIdx = i ∧
        cols[i].fieldPath ≠ "" ∧ cols[i].align64 = true ∧
        cols[i].byteOffset % 64 = 0 ∧
        cols[i].byteOffset + colPaddedSpan rowCap cols[i] ≤ totalBytes)
      (hunique : ∀ i j (hi : i < cols.length) (hj : j < cols.length),
        i ≠ j → cols[i].fieldPath ≠ cols[j].fieldPath)
      (hordered : ∀ i j (hi : i < cols.length) (hj : j < cols.length),
        i < j → cols[i].byteOffset + colPaddedSpan rowCap cols[i] ≤ cols[j].byteOffset) :
      ValidTableLayout env ⟨t, rowCap, totalBytes, cols⟩

mutual
  inductive HasRecStruct (env : TyEnv) : RTy → Prop where
    | direct (id selfId : TyId) (fs : List (String × RTy))
        (hdef : env id = some (.recursive selfId fs)) : HasRecStruct env (.structRef id)
    | inStruct (id : TyId) (fs : List (String × RTy))
        (hdef : env id = some (.flat fs))
        (hmem : ListHasRecStruct env fs) : HasRecStruct env (.structRef id)

  inductive ListHasRecStruct (env : TyEnv) : List (String × RTy) → Prop where
    | head (fname : String) (t : RTy) (ts : List (String × RTy)) (h : HasRecStruct env t) :
        ListHasRecStruct env ((fname, t) :: ts)
    | tail (fname : String) (t : RTy) (ts : List (String × RTy)) (h : ListHasRecStruct env ts) :
        ListHasRecStruct env ((fname, t) :: ts)
end

theorem flatCols_no_rec {env : TyEnv} {pfx : String} {t : RTy} {ps : List (String × PrimTy)}
    (h : FlatCols env pfx t ps) : ¬ HasRecStruct env t :=
  @FlatCols.rec env
    (fun _ t _ _ => ¬ HasRecStruct env t)
    (fun _ ts _ _ => ¬ ListHasRecStruct env ts)
    (fun _ _ _ hc => by cases hc)
    (fun _ _ _ _ hdef _ ih hc => by
      cases hc with
      | direct _ _ _ hdef' => rw [hdef] at hdef'; cases hdef'
      | inStruct _ _ hdef' hmem =>
        rw [hdef] at hdef'; injection hdef' with hEq; injection hEq with hF; subst hF; exact ih hmem)
    (fun _ hc => by cases hc)
    (fun _ _ _ _ _ _ _ _ _ ihH ihT hc => by cases hc with | head _ _ _ h => exact ihH h | tail _ _ _ h => exact ihT h)
    pfx t ps h

/-- **Law 1 (`R3-11 / F29 / Turn-4 P1`)**: Every valid Auto-SoA `Table<T>` layout excludes recursive structs,
    preserves exact field paths & packed 64B offsets, and guarantees pairwise disjoint column ranges! -/
theorem law1_table_layout_excludes_recursive (env : TyEnv) (tl : TableLayout)
    (hv : ValidTableLayout env tl) :
    ¬ HasRecStruct env tl.elemTy ∧
    (∀ i (hi : i < tl.cols.length),
      tl.cols[i].align64 = true ∧ tl.cols[i].colIdx = i ∧ tl.cols[i].byteOffset % 64 = 0) ∧
    (∀ i j (hi : i < tl.cols.length) (hj : j < tl.cols.length),
      i ≠ j →
      tl.cols[i].fieldPath ≠ tl.cols[j].fieldPath ∧
      (tl.cols[i].byteOffset + colByteSpan tl.rowCap tl.cols[i] ≤ tl.cols[j].byteOffset ∨
       tl.cols[j].byteOffset + colByteSpan tl.rowCap tl.cols[j] ≤ tl.cols[i].byteOffset)) := by
  cases hv with
  | mk t rowCap totalBytes ps cols hflat hlen _ _ _ _ _ hmatch hunique hordered =>
    have hnorec : ¬ HasRecStruct env t := by
      rcases hflat with hf | ⟨p, rfl, _⟩
      · exact flatCols_no_rec hf
      · intro hc; cases hc
    refine ⟨hnorec, ?_, ?_⟩
    · intro i hi
      have hp : i < ps.length := hlen ▸ hi
      have hm := hmatch i hi hp
      exact ⟨hm.2.2.2.2.1, hm.2.2.1, hm.2.2.2.2.2.1⟩
    · intro i j hi hj hne
      refine ⟨hunique i j hi hj hne, ?_⟩
      have hpad : ∀ c : SoaColSpec, colByteSpan rowCap c ≤ colPaddedSpan rowCap c := by
        intro c; unfold colPaddedSpan; omega
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Nat.le_trans (Nat.add_le_add_left (hpad _) _) (hordered i j hi hj hlt))
      · exact Or.inr (Nat.le_trans (Nat.add_le_add_left (hpad _) _) (hordered j i hj hi hgt))

/-- Impossibility (`reachable = false`): no recursive struct can ever admit a `ValidTableLayout`. -/
theorem law1_recursive_table_impossible (env : TyEnv) (tl : TableLayout)
    (hrec : HasRecStruct env tl.elemTy) : ¬ ValidTableLayout env tl := by
  intro hv
  exact (law1_table_layout_excludes_recursive env tl hv).1 hrec

/-- **R3-11 Acceptance Criterion**: Duplicate field paths in a `TableLayout` are REJECTED! -/
theorem law1_dup_field_path_impossible (env : TyEnv) (t : RTy) (rowCap totalBytes : Nat) :
    ¬ ValidTableLayout env ⟨t, rowCap, totalBytes,
      [⟨0, "x", .f32, 0, true⟩, ⟨1, "x", .f32, 64, true⟩]⟩ := by
  intro hv
  have h := (law1_table_layout_excludes_recursive env _ hv).2.2 0 1 (by simp) (by simp) (by decide)
  exact h.1 rfl

/-- **R3-11 Acceptance Criterion**: Overlapping column byte offsets in a `TableLayout` are REJECTED! -/
theorem law1_overlapping_column_offsets_impossible (env : TyEnv) (t : RTy) (totalBytes : Nat) :
    ¬ ValidTableLayout env ⟨t, 32, totalBytes,
      [⟨0, "x", .f32, 0, true⟩, ⟨1, "y", .f32, 64, true⟩]⟩ := by
  intro hv
  have h := (law1_table_layout_excludes_recursive env _ hv).2.2 0 1 (by simp) (by simp) (by decide)
  have hdisj := h.2
  simp [colByteSpan, PrimTy.byteSize] at hdisj

/-- **Turn-3 P1 Acceptance Criterion**: Empty `fieldPath = ""` AND unpadded `totalBytes = 1`
    for single-U8 `rowCap = 1` are BOTH rejected by `ValidTableLayout` (matching `ref_eval.rs` 64B padding)! -/
theorem law1_empty_field_path_and_unpadded_bytes_impossible (env : TyEnv) :
    (¬ ValidTableLayout env ⟨.prim .u8, 1, 64, [⟨0, "", .u8, 0, true⟩]⟩) ∧
    (¬ ValidTableLayout env ⟨.prim .u8, 1, 1, [⟨0, "b", .u8, 0, true⟩]⟩) := by
  constructor
  · intro hv
    cases hv with
    | mk _ _ _ _ _ _ hlen _ _ _ _ _ hmatch _ _ =>
      have hm := hmatch 0 (by simp) (by simp at hlen; omega)
      exact hm.2.2.2.1 rfl
  · intro hv
    cases hv with
    | mk _ _ _ _ _ _ _ _ _ htot _ _ _ _ _ =>
      exact absurd htot (by decide)

/-- **Turn-4 P1 Acceptance Criterion (`63a` counterexample)**:
    For a struct `{ a: u8 }` with `rowCap = 1`, `totalBytes = 128`, `fieldPath = "bogus"`, `byteOffset = 64`
    is REJECTED on ALL THREE grounds (exact `totalBytes`, packed offset `0`, AND exact field name `"a"`)! -/
theorem law1_bogus_field_or_extra_bytes_impossible :
    let env : TyEnv := fun id => if id == 0 then some (.flat [("a", .prim .u8)]) else none
    (¬ ValidTableLayout env ⟨.structRef 0, 1, 128, [⟨0, "bogus", .u8, 64, true⟩]⟩) ∧
    (¬ ValidTableLayout env ⟨.structRef 0, 1, 64, [⟨0, "bogus", .u8, 0, true⟩]⟩) ∧
    (¬ ValidTableLayout env ⟨.structRef 0, 1, 128, [⟨0, "a", .u8, 0, true⟩]⟩) := by
  intro env
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    cases hv with
    | mk _ _ _ _ _ _ _ _ _ _ hfirst _ _ _ _ =>
      have h0 := hfirst (by simp)
      simp at h0
  · intro hv
    cases hv with
    | mk _ _ _ ps _ hflat hlen _ _ _ _ _ hmatch _ _ =>
      rcases hflat with hf | ⟨_, hEq, _⟩
      · cases hf with
        | flatStruct _ _ _ _ hdef hfs =>
          simp [env] at hdef; subst hdef
          cases hfs with
          | cons _ _ _ _ _ _ _ ht hts =>
            cases ht with
            | prim _ _ _ =>
              cases hts with
              | nil =>
                have hm := hmatch 0 (by simp) (by simp)
                simp [joinFieldPath] at hm
      · cases hEq
  · intro hv
    cases hv with
    | mk _ _ _ _ _ _ _ _ htotExact _ _ _ _ _ _ =>
      simp [sumColPaddedSpans, colPaddedSpan, colByteSpan, PrimTy.byteSize] at htotExact

-- Law 2 (legacy sequential core; full multi-hop CFG machine in StateMachines.lean)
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

-- Law 3: Provenance (`Owned` vs `ExternMayAlias`)
inductive Prov where
  | owned (root : Nat)
  | externMayAlias
  deriving DecidableEq, Repr

def DisjointCertified (p1 p2 : Prov) (checked : Bool) : Prop :=
  match p1, p2 with
  | .owned r1, .owned r2 => r1 ≠ r2
  | _, _ => checked = true

theorem law3_extern_alias_requires_disjoint_check (p1 p2 : Prov) (checked : Bool)
    (h : DisjointCertified p1 p2 checked)
    (hex : p1 = .externMayAlias ∨ p2 = .externMayAlias) : checked = true := by
  rcases hex with rfl | rfl
  · simpa [DisjointCertified] using h
  · cases p1 <;> simpa [DisjointCertified] using h

-- Law 4: Transitive effect hierarchy (`pure = 0 < mem = 1 < io = 2`) + Multi-Hop Call Graph (`F32`)
inductive Effect where | pure | mem | io deriving DecidableEq, Repr

def effRank : Effect → Nat
  | .pure => 0
  | .mem  => 1
  | .io   => 2

def EffectSafe (caller callee : Effect) : Prop := effRank callee ≤ effRank caller

theorem law4_pure_cannot_call_impure (callee : Effect)
    (h : EffectSafe .pure callee) : callee = .pure := by
  cases callee <;> simp [EffectSafe, effRank] at h ⊢

inductive CallGraphReach (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (f : Nat) : CallGraphReach edge f f
  | step {f g h : Nat} (he : edge f g) (hrest : CallGraphReach edge g h) :
      CallGraphReach edge f h

theorem law4_callgraph_star_effect_safe (edge : Nat → Nat → Prop) (effOf : Nat → Effect)
    (hgraph : ∀ u v, edge u v → EffectSafe (effOf u) (effOf v))
    {u w : Nat} (hreach : CallGraphReach edge u w) :
    EffectSafe (effOf u) (effOf w) := by
  induction hreach with
  | refl f => exact Nat.le_refl _
  | step he _ ih => exact Nat.le_trans ih (hgraph _ _ he)

theorem law4_pure_never_reaches_impure (edge : Nat → Nat → Prop) (effOf : Nat → Effect)
    (hgraph : ∀ u v, edge u v → EffectSafe (effOf u) (effOf v))
    {u w : Nat} (hpure : effOf u = .pure) (hreach : CallGraphReach edge u w) :
    effOf w = .pure := by
  have hsafe := law4_callgraph_star_effect_safe edge effOf hgraph hreach
  rw [hpure] at hsafe
  exact law4_pure_cannot_call_impure (effOf w) hsafe

theorem raisin_anti_cartesian_sound
    (env : TyEnv) (tl : TableLayout) (hv : ValidTableLayout env tl)
    (rs1 rs2 : ResetSet) (s : ArenaStmt) (hreg : WFRegion rs1 s rs2)
    (p1 p2 : Prov) (chk : Bool) (hdisj : DisjointCertified p1 p2 chk)
    (edge : Nat → Nat → Prop) (effOf : Nat → Effect)
    (hgraph : ∀ u v, edge u v → EffectSafe (effOf u) (effOf v))
    (u w : Nat) (hpure : effOf u = .pure) (hreach : CallGraphReach edge u w) :
    (¬ HasRecStruct env tl.elemTy) ∧
    SafeArenaExec rs1 s ∧
    ((p1 = .externMayAlias ∨ p2 = .externMayAlias) → chk = true) ∧
    effOf w = .pure :=
  ⟨(law1_table_layout_excludes_recursive env tl hv).1,
   law2_arena_no_use_after_reset hreg,
   law3_extern_alias_requires_disjoint_check p1 p2 chk hdisj,
   law4_pure_never_reaches_impure edge effOf hgraph hpure hreach⟩

#print axioms law1_table_layout_excludes_recursive
#print axioms law1_dup_field_path_impossible
#print axioms law1_overlapping_column_offsets_impossible
#print axioms raisin_anti_cartesian_sound

end RaisinFormal.AntiCartesian
