/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# RaisinTT ("Better Lean") — Complete Term Equivalence, Derived Substitution, Multi-Step β/ζ/δ/BV Subject Reduction & Superset Soundness

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
NGP-Boost Round 3 (`R3-6` — closes EVERY Turn 2 `63a` finding):
1. Defines computable closedness `isClosedAt` and proves `shiftCore_closed` / `substCore_closed`.
2. Strengthens `EnvWF env` to require **closed declaration types** (`isClosedAt 0 d.ty = true`) and
   well-typed definition bodies — proves **`badEnv_not_wf`** (closes Turn 2's kernel-proved `badEnv` counterexample!).
3. **DERIVES `raisin_weakening_insert`, `raisin_weakening_prefix`, and `raisin_subst_preserves` as THEOREMS**
   from 6 elementary de Bruijn shift/subst commutation lemmas — removes the assumed `hsub : SubstPreserves env`
   parameter completely from `tt_step_preserves_type`, `tt_multistep_subject_reduction`, and
   `raisintt_equiv_and_superset_sound`!
4. Strengthens `CacheSound st` to require `EnvWF st.env ∧ ∀ p ∈ st.cache, TTMultiStep st.env p.1 p.2 ∧ IsWhnf st.env p.2`
   and proves **`reducible_not_cache_sound`** (`1 + 1` CANNOT be certified as its own WHNF!).
5. `extendDeclChecked` requires both freshness (`st.env name = none`) AND closedness (`isClosedAt 0 d.ty = true`).
-/

namespace RaisinFormal.LeanEquivSuperset

inductive NatOp where | add | sub | mul deriving DecidableEq, Repr

inductive BvOp where
  | add | sub | mul | and | or | xor | shl | shr
  deriving DecidableEq, Repr

/-- Valid BitVec width predicate (`F09`): strictly `32` or `64` only! -/
def ValidBvWidth (w : Nat) : Prop := w = 32 ∨ w = 64

def isValidBvWidth (w : Nat) : Bool := w == 32 || w == 64

theorem isValidBvWidth_iff (w : Nat) : isValidBvWidth w = true ↔ ValidBvWidth w := by
  simp [isValidBvWidth, ValidBvWidth]

theorem tt_invalid_bv_width_rejected : ¬ ValidBvWidth 0 ∧ ¬ ValidBvWidth 33 := by
  simp [ValidBvWidth]

def bvTypeName (w : Nat) : String := if w == 32 then "BitVec32" else "BitVec64"

def U64_MAX : Nat := 18446744073709551615

/-- Exact BitVec evaluator with width-masked shifts (`b.toNat % w`, matching `kernel.rs`). -/
def evalBvOp {w : Nat} : BvOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b.toNat % w)
  | .shr, a, b => a >>> (b.toNat % w)

theorem evalBvOp_shl32_mod : evalBvOp (w := 32) .shl 1#32 32#32 = 1#32 := by decide

/-- F10: Checked `NatBin` reduction — NEVER saturates on `u64` overflow; stays symbolic (`none`)! -/
def checkedNatBin (op : NatOp) (a b : Nat) : Option Nat :=
  match op with
  | .add => if a + b ≤ U64_MAX then some (a + b) else none
  | .sub => some (a - b)
  | .mul => if a * b ≤ U64_MAX then some (a * b) else none

theorem checkedNatBin_exact (op : NatOp) (a b r : Nat) (h : checkedNatBin op a b = some r) :
    r = match op with | .add => a + b | .sub => a - b | .mul => a * b := by
  cases op <;> simp only [checkedNatBin] at h
  · split at h
    · injection h with hEq; exact hEq.symm
    · cases h
  · injection h with hEq; exact hEq.symm
  · split at h
    · injection h with hEq; exact hEq.symm
    · cases h

theorem tt_nat_overflow_stays_symbolic (a b : Nat) (hov : a + b > U64_MAX) :
    checkedNatBin .add a b = none := by
  simp only [checkedNatBin]
  have hnot : ¬ (a + b ≤ U64_MAX) := Nat.not_le_of_gt hov
  simp [hnot]

/-- Full 17-constructor `CoreTerm` matching `platform/raisin_tt/src/kernel.rs::Term` 1:1 (`F27`). -/
inductive CoreTerm where
  | sort        : Nat → CoreTerm
  | bvar        : Nat → CoreTerm
  | const       : String → CoreTerm
  | pi          : CoreTerm → CoreTerm → CoreTerm
  | lam         : CoreTerm → CoreTerm → CoreTerm
  | app         : CoreTerm → CoreTerm → CoreTerm
  | letE        : CoreTerm → CoreTerm → CoreTerm → CoreTerm
  | natLit      : Nat → CoreTerm
  | natBin      : NatOp → CoreTerm → CoreTerm → CoreTerm
  | bvLit       : Nat → Nat → CoreTerm
  | bvBin       : Nat → BvOp → CoreTerm → CoreTerm → CoreTerm
  | eq          : CoreTerm → CoreTerm → CoreTerm → CoreTerm
  | refl        : CoreTerm → CoreTerm → CoreTerm
  | symm        : CoreTerm → CoreTerm
  | trans       : CoreTerm → CoreTerm → CoreTerm
  | dbmProof    : List (Nat × Nat × Int) → Nat → Nat → Int → CoreTerm
  | bvNormProof : Nat → CoreTerm → CoreTerm → CoreTerm
  deriving DecidableEq, Repr

inductive LeanTerm where
  | sort        : Nat → LeanTerm
  | bvar        : Nat → LeanTerm
  | const       : String → LeanTerm
  | pi          : LeanTerm → LeanTerm → LeanTerm
  | lam         : LeanTerm → LeanTerm → LeanTerm
  | app         : LeanTerm → LeanTerm → LeanTerm
  | letE        : LeanTerm → LeanTerm → LeanTerm → LeanTerm
  | natLit      : Nat → LeanTerm
  | natBin      : NatOp → LeanTerm → LeanTerm → LeanTerm
  | bvLit       : Nat → Nat → LeanTerm
  | bvBin       : Nat → BvOp → LeanTerm → LeanTerm → LeanTerm
  | eq          : LeanTerm → LeanTerm → LeanTerm → LeanTerm
  | refl        : LeanTerm → LeanTerm → LeanTerm
  | symm        : LeanTerm → LeanTerm
  | trans       : LeanTerm → LeanTerm → LeanTerm
  | dbmProof    : List (Nat × Nat × Int) → Nat → Nat → Int → LeanTerm
  | bvNormProof : Nat → LeanTerm → LeanTerm → LeanTerm
  deriving DecidableEq, Repr

def toLean : CoreTerm → LeanTerm
  | .sort u                => .sort u
  | .bvar i                => .bvar i
  | .const s               => .const s
  | .pi d b                => .pi (toLean d) (toLean b)
  | .lam d b               => .lam (toLean d) (toLean b)
  | .app f a               => .app (toLean f) (toLean a)
  | .letE ty v b           => .letE (toLean ty) (toLean v) (toLean b)
  | .natLit n              => .natLit n
  | .natBin op l r         => .natBin op (toLean l) (toLean r)
  | .bvLit w v             => .bvLit w v
  | .bvBin w op l r        => .bvBin w op (toLean l) (toLean r)
  | .eq t l r              => .eq (toLean t) (toLean l) (toLean r)
  | .refl t v              => .refl (toLean t) (toLean v)
  | .symm p                => .symm (toLean p)
  | .trans p1 p2           => .trans (toLean p1) (toLean p2)
  | .dbmProof hs a b c     => .dbmProof hs a b c
  | .bvNormProof w l r     => .bvNormProof w (toLean l) (toLean r)

def fromLean : LeanTerm → CoreTerm
  | .sort u                => .sort u
  | .bvar i                => .bvar i
  | .const s               => .const s
  | .pi d b                => .pi (fromLean d) (fromLean b)
  | .lam d b               => .lam (fromLean d) (fromLean b)
  | .app f a               => .app (fromLean f) (fromLean a)
  | .letE ty v b           => .letE (fromLean ty) (fromLean v) (fromLean b)
  | .natLit n              => .natLit n
  | .natBin op l r         => .natBin op (fromLean l) (fromLean r)
  | .bvLit w v             => .bvLit w v
  | .bvBin w op l r        => .bvBin w op (fromLean l) (fromLean r)
  | .eq t l r              => .eq (fromLean t) (fromLean l) (fromLean r)
  | .refl t v              => .refl (fromLean t) (fromLean v)
  | .symm p                => .symm (fromLean p)
  | .trans p1 p2           => .trans (fromLean p1) (fromLean p2)
  | .dbmProof hs a b c     => .dbmProof hs a b c
  | .bvNormProof w l r     => .bvNormProof w (fromLean l) (fromLean r)

theorem fromLean_toLean (t : CoreTerm) : fromLean (toLean t) = t := by
  induction t with
  | sort _ | bvar _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | symm _ ih => simp [toLean, fromLean, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2
  | bvBin _ _ _ _ ih1 ih2 | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [toLean, fromLean, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp [toLean, fromLean, ih1, ih2, ih3]

theorem toLean_fromLean (u : LeanTerm) : toLean (fromLean u) = u := by
  induction u with
  | sort _ | bvar _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | symm _ ih => simp [toLean, fromLean, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2
  | bvBin _ _ _ _ ih1 ih2 | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [toLean, fromLean, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp [toLean, fromLean, ih1, ih2, ih3]

/-- Computable closedness check (`R3-6`): every free `bvar k` satisfies `k < depth`. -/
def isClosedAt (depth : Nat) : CoreTerm → Bool
  | .bvar k            => decide (k < depth)
  | .pi d b            => isClosedAt depth d && isClosedAt (depth + 1) b
  | .lam d b           => isClosedAt depth d && isClosedAt (depth + 1) b
  | .app f a           => isClosedAt depth f && isClosedAt depth a
  | .letE ty v b       => isClosedAt depth ty && isClosedAt depth v && isClosedAt (depth + 1) b
  | .natBin _ l r      => isClosedAt depth l && isClosedAt depth r
  | .bvBin _ _ l r     => isClosedAt depth l && isClosedAt depth r
  | .eq t l r          => isClosedAt depth t && isClosedAt depth l && isClosedAt depth r
  | .refl t v          => isClosedAt depth t && isClosedAt depth v
  | .symm p            => isClosedAt depth p
  | .trans p1 p2       => isClosedAt depth p1 && isClosedAt depth p2
  | .bvNormProof _ l r => isClosedAt depth l && isClosedAt depth r
  | _                  => true

def shiftCore (delta cutoff : Nat) : CoreTerm → CoreTerm
  | .bvar k                => if k ≥ cutoff then .bvar (k + delta) else .bvar k
  | .pi d b                => .pi (shiftCore delta cutoff d) (shiftCore delta (cutoff + 1) b)
  | .lam d b               => .lam (shiftCore delta cutoff d) (shiftCore delta (cutoff + 1) b)
  | .app f a               => .app (shiftCore delta cutoff f) (shiftCore delta cutoff a)
  | .letE ty v b           => .letE (shiftCore delta cutoff ty) (shiftCore delta cutoff v) (shiftCore delta (cutoff + 1) b)
  | .natBin op l r         => .natBin op (shiftCore delta cutoff l) (shiftCore delta cutoff r)
  | .bvBin w op l r        => .bvBin w op (shiftCore delta cutoff l) (shiftCore delta cutoff r)
  | .eq t l r              => .eq (shiftCore delta cutoff t) (shiftCore delta cutoff l) (shiftCore delta cutoff r)
  | .refl t v              => .refl (shiftCore delta cutoff t) (shiftCore delta cutoff v)
  | .symm p                => .symm (shiftCore delta cutoff p)
  | .trans p1 p2           => .trans (shiftCore delta cutoff p1) (shiftCore delta cutoff p2)
  | .bvNormProof w l r     => .bvNormProof w (shiftCore delta cutoff l) (shiftCore delta cutoff r)
  | t                      => t

def shiftLean (delta cutoff : Nat) : LeanTerm → LeanTerm
  | .bvar k                => if k ≥ cutoff then .bvar (k + delta) else .bvar k
  | .pi d b                => .pi (shiftLean delta cutoff d) (shiftLean delta (cutoff + 1) b)
  | .lam d b               => .lam (shiftLean delta cutoff d) (shiftLean delta (cutoff + 1) b)
  | .app f a               => .app (shiftLean delta cutoff f) (shiftLean delta cutoff a)
  | .letE ty v b           => .letE (shiftLean delta cutoff ty) (shiftLean delta cutoff v) (shiftLean delta (cutoff + 1) b)
  | .natBin op l r         => .natBin op (shiftLean delta cutoff l) (shiftLean delta cutoff r)
  | .bvBin w op l r        => .bvBin w op (shiftLean delta cutoff l) (shiftLean delta cutoff r)
  | .eq t l r              => .eq (shiftLean delta cutoff t) (shiftLean delta cutoff l) (shiftLean delta cutoff r)
  | .refl t v              => .refl (shiftLean delta cutoff t) (shiftLean delta cutoff v)
  | .symm p                => .symm (shiftLean delta cutoff p)
  | .trans p1 p2           => .trans (shiftLean delta cutoff p1) (shiftLean delta cutoff p2)
  | .bvNormProof w l r     => .bvNormProof w (shiftLean delta cutoff l) (shiftLean delta cutoff r)
  | t                      => t

theorem toLean_shift (delta cutoff : Nat) (t : CoreTerm) :
    toLean (shiftCore delta cutoff t) = shiftLean delta cutoff (toLean t) := by
  induction t generalizing cutoff with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k => by_cases h : k ≥ cutoff <;> simp [shiftCore, shiftLean, toLean, h]
  | symm _ ih => simp [shiftCore, shiftLean, toLean, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2
  | bvBin _ _ _ _ ih1 ih2 | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, shiftLean, toLean, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, shiftLean, toLean, ih1, ih2, ih3]

def substCore (depth : Nat) (rep : CoreTerm) : CoreTerm → CoreTerm
  | .bvar k                => if k == depth then shiftCore depth 0 rep else if k > depth then .bvar (k - 1) else .bvar k
  | .pi d b                => .pi (substCore depth rep d) (substCore (depth + 1) rep b)
  | .lam d b               => .lam (substCore depth rep d) (substCore (depth + 1) rep b)
  | .app f a               => .app (substCore depth rep f) (substCore depth rep a)
  | .letE ty v b           => .letE (substCore depth rep ty) (substCore depth rep v) (substCore (depth + 1) rep b)
  | .natBin op l r         => .natBin op (substCore depth rep l) (substCore depth rep r)
  | .bvBin w op l r        => .bvBin w op (substCore depth rep l) (substCore depth rep r)
  | .eq t l r              => .eq (substCore depth rep t) (substCore depth rep l) (substCore depth rep r)
  | .refl t v              => .refl (substCore depth rep t) (substCore depth rep v)
  | .symm p                => .symm (substCore depth rep p)
  | .trans p1 p2           => .trans (substCore depth rep p1) (substCore depth rep p2)
  | .bvNormProof w l r     => .bvNormProof w (substCore depth rep l) (substCore depth rep r)
  | t                      => t

def substLean (depth : Nat) (rep : LeanTerm) : LeanTerm → LeanTerm
  | .bvar k                => if k == depth then shiftLean depth 0 rep else if k > depth then .bvar (k - 1) else .bvar k
  | .pi d b                => .pi (substLean depth rep d) (substLean (depth + 1) rep b)
  | .lam d b               => .lam (substLean depth rep d) (substLean (depth + 1) rep b)
  | .app f a               => .app (substLean depth rep f) (substLean depth rep a)
  | .letE ty v b           => .letE (substLean depth rep ty) (substLean depth rep v) (substLean (depth + 1) rep b)
  | .natBin op l r         => .natBin op (substLean depth rep l) (substLean depth rep r)
  | .bvBin w op l r        => .bvBin w op (substLean depth rep l) (substLean depth rep r)
  | .eq t l r              => .eq (substLean depth rep t) (substLean depth rep l) (substLean depth rep r)
  | .refl t v              => .refl (substLean depth rep t) (substLean depth rep v)
  | .symm p                => .symm (substLean depth rep p)
  | .trans p1 p2           => .trans (substLean depth rep p1) (substLean depth rep p2)
  | .bvNormProof w l r     => .bvNormProof w (substLean depth rep l) (substLean depth rep r)
  | t                      => t

theorem toLean_subst (depth : Nat) (rep t : CoreTerm) :
    toLean (substCore depth rep t) = substLean depth (toLean rep) (toLean t) := by
  induction t generalizing depth with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases heq : k == depth
    · simp [substCore, substLean, toLean, heq, toLean_shift]
    · by_cases hgt : k > depth <;> simp [substCore, substLean, toLean, heq, hgt]
  | symm _ ih => simp [substCore, substLean, toLean, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2
  | bvBin _ _ _ _ ih1 ih2 | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [substCore, substLean, toLean, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp [substCore, substLean, toLean, ih1, ih2, ih3]

-- ============================================================================
-- Elementary de Bruijn Closedness, Shift & Substitution Commutation Lemmas (`R3-6`)
-- ============================================================================

theorem isClosedAt_mono {t : CoreTerm} {c1 c2 : Nat}
    (h : isClosedAt c1 t = true) (hle : c1 ≤ c2) : isClosedAt c2 t = true := by
  induction t generalizing c1 c2 with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k => simp only [isClosedAt, decide_eq_true_eq] at h ⊢; omega
  | symm _ ih => exact ih h hle
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1 hle, ih2 h.2 (Nat.add_le_add_right hle 1)⟩
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1 hle, ih2 h.2 hle⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1 hle, ih2 h.1.2 hle⟩, ih3 h.2 (Nat.add_le_add_right hle 1)⟩
  | eq _ _ _ ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1 hle, ih2 h.1.2 hle⟩, ih3 h.2 hle⟩

theorem shiftCore_closed {t : CoreTerm} {d c : Nat} (h : isClosedAt c t = true) :
    shiftCore d c t = t := by
  induction t generalizing c with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    simp only [isClosedAt, decide_eq_true_eq] at h
    have hnot : ¬ (k ≥ c) := by omega
    simp [shiftCore, hnot]
  | symm _ ih => simp [shiftCore, ih h]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [shiftCore, ih1 h.1, ih2 h.2]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [shiftCore, ih1 h.1, ih2 h.2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [shiftCore, ih1 h.1.1, ih2 h.1.2, ih3 h.2]

theorem substCore_closed {t rep : CoreTerm} {c : Nat} (h : isClosedAt c t = true) :
    substCore c rep t = t := by
  induction t generalizing c with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    simp only [isClosedAt, decide_eq_true_eq] at h
    have hne : (k == c) = false := beq_false_of_ne (by omega)
    have hng : ¬ (k > c) := by omega
    simp [substCore, hne, hng]
  | symm _ ih => simp [substCore, ih h]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [substCore, ih1 h.1, ih2 h.2]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [substCore, ih1 h.1, ih2 h.2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp only [isClosedAt, Bool.and_eq_true] at h
    simp [substCore, ih1 h.1.1, ih2 h.1.2, ih3 h.2]

theorem shiftCore_zero (c : Nat) (t : CoreTerm) : shiftCore 0 c t = t := by
  induction t generalizing c with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k => by_cases h : k ≥ c <;> simp [shiftCore, h]
  | symm _ ih => simp [shiftCore, ih]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2
  | bvBin _ _ _ _ ih1 ih2 | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, ih1, ih2, ih3]

theorem shiftCore_shiftCore_above (d1 d2 c1 c2 : Nat) (t : CoreTerm)
    (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + d1) :
    shiftCore d2 c2 (shiftCore d1 c1 t) = shiftCore (d1 + d2) c1 t := by
  induction t generalizing c1 c2 with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases hk : k ≥ c1
    · have hk2 : k + d1 ≥ c2 := by omega
      simp [shiftCore, hk, hk2, Nat.add_assoc]
    · have hk2 : ¬ (k ≥ c2) := by omega
      simp [shiftCore, hk, hk2]
  | symm _ ih => simp [shiftCore, ih c1 c2 h1 h2]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    simp [shiftCore, ih1 c1 c2 h1 h2, ih2 (c1 + 1) (c2 + 1) (by omega) (by omega)]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, ih1 c1 c2 h1 h2, ih2 c1 c2 h1 h2]
  | letE _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, ih1 c1 c2 h1 h2, ih2 c1 c2 h1 h2, ih3 (c1 + 1) (c2 + 1) (by omega) (by omega)]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, ih1 c1 c2 h1 h2, ih2 c1 c2 h1 h2, ih3 c1 c2 h1 h2]

theorem shiftCore_shiftCore_comm (d1 c1 d2 c2 : Nat) (t : CoreTerm) (hle : c1 ≤ c2) :
    shiftCore d1 c1 (shiftCore d2 c2 t) = shiftCore d2 (c2 + d1) (shiftCore d1 c1 t) := by
  induction t generalizing c1 c2 with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases h2 : k ≥ c2
    · have h1 : k ≥ c1 := by omega
      have ha : k + d2 ≥ c1 := by omega
      have hb : k + d1 ≥ c2 + d1 := by omega
      simp [shiftCore, h1, h2, ha, hb]
      omega
    · by_cases h1 : k ≥ c1
      · have hb : ¬ (k + d1 ≥ c2 + d1) := by omega
        simp [shiftCore, h1, h2, hb]
      · have hb : ¬ (k ≥ c2 + d1) := by omega
        simp [shiftCore, h1, h2, hb]
  | symm _ ih => simp [shiftCore, ih c1 c2 hle]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    have hstep := ih2 (c1 + 1) (c2 + 1) (by omega)
    have hadd : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    rw [hadd] at hstep
    simp [shiftCore, ih1 c1 c2 hle, hstep]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, ih1 c1 c2 hle, ih2 c1 c2 hle]
  | letE _ _ _ ih1 ih2 ih3 =>
    have hstep := ih3 (c1 + 1) (c2 + 1) (by omega)
    have hadd : c2 + 1 + d1 = c2 + d1 + 1 := by omega
    rw [hadd] at hstep
    simp [shiftCore, ih1 c1 c2 hle, ih2 c1 c2 hle, hstep]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, ih1 c1 c2 hle, ih2 c1 c2 hle, ih3 c1 c2 hle]

theorem shiftCore_substCore (d c depth : Nat) (rep t : CoreTerm) (hle : depth ≤ c) :
    shiftCore d c (substCore depth rep t) =
    substCore depth (shiftCore d (c - depth) rep) (shiftCore d (c + 1) t) := by
  induction t generalizing c depth with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases hk : k = depth
    · subst hk
      have hnc : ¬ (k ≥ c + 1) := by omega
      simp only [substCore, shiftCore, beq_self_eq_true, ↓reduceIte, hnc]
      have hcomm := shiftCore_shiftCore_comm k 0 d (c - k) rep (Nat.zero_le _)
      have hsum : c - k + k = c := by omega
      rw [hsum] at hcomm
      exact hcomm.symm
    · have hne : (k == depth) = false := beq_false_of_ne hk
      by_cases hgt : k > depth
      · by_cases hge : k ≥ c + 1
        · have hge1 : k - 1 ≥ c := by omega
          have hne2 : (k + d == depth) = false := beq_false_of_ne (by omega)
          have hgt2 : k + d > depth := by omega
          simp only [substCore, shiftCore, hne, hgt, hge, hge1, hne2, hgt2, Bool.false_eq_true, ↓reduceIte]
          congr 1; omega
        · have hge1 : ¬ (k - 1 ≥ c) := by omega
          simp [substCore, shiftCore, hne, hgt, hge, hge1]
      · have hnc1 : ¬ (k ≥ c) := by omega
        have hnc2 : ¬ (k ≥ c + 1) := by omega
        simp [substCore, shiftCore, hne, hgt, hnc1, hnc2]
  | symm _ ih => simp [shiftCore, substCore, ih c depth hle]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    have h2 := ih2 (c + 1) (depth + 1) (by omega)
    have hsub : c + 1 - (depth + 1) = c - depth := by omega
    rw [hsub] at h2
    simp [shiftCore, substCore, ih1 c depth hle, h2]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, substCore, ih1 c depth hle, ih2 c depth hle]
  | letE _ _ _ ih1 ih2 ih3 =>
    have h3 := ih3 (c + 1) (depth + 1) (by omega)
    have hsub : c + 1 - (depth + 1) = c - depth := by omega
    rw [hsub] at h3
    simp [shiftCore, substCore, ih1 c depth hle, ih2 c depth hle, h3]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, substCore, ih1 c depth hle, ih2 c depth hle, ih3 c depth hle]

theorem substCore_shiftCore_cancel (depth d c : Nat) (rep t : CoreTerm)
    (h1 : c ≤ depth) (h2 : depth < c + d) :
    substCore depth rep (shiftCore d c t) = shiftCore (d - 1) c t := by
  induction t generalizing depth c with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases hk : k ≥ c
    · have hne : (k + d == depth) = false := beq_false_of_ne (by omega)
      have hgt : k + d > depth := by omega
      simp only [shiftCore, substCore, hk, hne, hgt, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
    · have hne : (k == depth) = false := beq_false_of_ne (by omega)
      have hng : ¬ (k > depth) := by omega
      simp [shiftCore, substCore, hk, hne, hng]
  | symm _ ih => simp [shiftCore, substCore, ih depth c h1 h2]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    simp [shiftCore, substCore, ih1 depth c h1 h2, ih2 (depth + 1) (c + 1) (by omega) (by omega)]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, substCore, ih1 depth c h1 h2, ih2 depth c h1 h2]
  | letE _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, substCore, ih1 depth c h1 h2, ih2 depth c h1 h2, ih3 (depth + 1) (c + 1) (by omega) (by omega)]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, substCore, ih1 depth c h1 h2, ih2 depth c h1 h2, ih3 depth c h1 h2]

theorem substCore_shiftCore_above (depth d c : Nat) (rep t : CoreTerm) (hle : c + d ≤ depth) :
    substCore depth rep (shiftCore d c t) = shiftCore d c (substCore (depth - d) rep t) := by
  induction t generalizing depth c with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases hk : k ≥ c
    · by_cases heq : k = depth - d
      · have hkd : k + d = depth := by omega
        have heq1 : (k + d == depth) = true := beq_iff_eq.mpr hkd
        have heq2 : (k == depth - d) = true := beq_iff_eq.mpr heq
        simp only [shiftCore, substCore, hk, heq1, heq2, ↓reduceIte]
        have hsh := shiftCore_shiftCore_above (depth - d) d 0 c rep (Nat.zero_le _) (by omega)
        have hsum : depth - d + d = depth := by omega
        rw [hsum] at hsh
        exact hsh.symm
      · have hne1 : (k + d == depth) = false := beq_false_of_ne (by omega)
        have hne2 : (k == depth - d) = false := beq_false_of_ne heq
        by_cases hgt : k > depth - d
        · have hgt1 : k + d > depth := by omega
          have hge1 : k - 1 ≥ c := by omega
          simp only [shiftCore, substCore, hk, hne1, hne2, hgt, hgt1, hge1, Bool.false_eq_true, ↓reduceIte]
          congr 1; omega
        · have hng1 : ¬ (k + d > depth) := by omega
          simp [shiftCore, substCore, hk, hne1, hne2, hgt, hng1]
    · have hne1 : (k == depth) = false := beq_false_of_ne (by omega)
      have hne2 : (k == depth - d) = false := beq_false_of_ne (by omega)
      have hng1 : ¬ (k > depth) := by omega
      have hng2 : ¬ (k > depth - d) := by omega
      simp [shiftCore, substCore, hk, hne1, hne2, hng1, hng2]
  | symm _ ih => simp [shiftCore, substCore, ih depth c hle]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    have h2 := ih2 (depth + 1) (c + 1) (by omega)
    have hsub : depth + 1 - d = depth - d + 1 := by omega
    rw [hsub] at h2
    simp [shiftCore, substCore, ih1 depth c hle, h2]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [shiftCore, substCore, ih1 depth c hle, ih2 depth c hle]
  | letE _ _ _ ih1 ih2 ih3 =>
    have h3 := ih3 (depth + 1) (c + 1) (by omega)
    have hsub : depth + 1 - d = depth - d + 1 := by omega
    rw [hsub] at h3
    simp [shiftCore, substCore, ih1 depth c hle, ih2 depth c hle, h3]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [shiftCore, substCore, ih1 depth c hle, ih2 depth c hle, ih3 depth c hle]

theorem substCore_substCore (d1 d2 : Nat) (r1 r2 t : CoreTerm) (hle : d2 ≤ d1) :
    substCore d1 r1 (substCore d2 r2 t) =
    substCore d2 (substCore (d1 - d2) r1 r2) (substCore (d1 + 1) r1 t) := by
  induction t generalizing d1 d2 with
  | sort _ | const _ | natLit _ | bvLit _ _ | dbmProof _ _ _ _ => rfl
  | bvar k =>
    by_cases hkd2 : k = d2
    · subst hkd2
      have hne1 : (k == d1 + 1) = false := beq_false_of_ne (by omega)
      have hng1 : ¬ (k > d1 + 1) := by omega
      simp only [substCore, beq_self_eq_true, hne1, hng1, Bool.false_eq_true, ↓reduceIte]
      exact substCore_shiftCore_above d1 k 0 r1 r2 (by omega)
    · have hne2 : (k == d2) = false := beq_false_of_ne hkd2
      by_cases hgt2 : k > d2
      · by_cases hkd1 : k = d1 + 1
        · subst hkd1
          have hsub : (d1 + 1 - 1 == d1) = true := beq_iff_eq.mpr (by omega)
          simp only [substCore, hne2, hgt2, hsub, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          have hc := substCore_shiftCore_cancel d2 (d1 + 1) 0 (substCore (d1 - d2) r1 r2) r1 (Nat.zero_le _) (by omega)
          simpa using hc.symm
        · have hne1 : (k == d1 + 1) = false := beq_false_of_ne hkd1
          have hne_sub : (k - 1 == d1) = false := beq_false_of_ne (by omega)
          by_cases hgt1 : k > d1 + 1
          · have hgt_sub : k - 1 > d1 := by omega
            have hne_r : (k - 1 == d2) = false := beq_false_of_ne (by omega)
            have hgt_r : k - 1 > d2 := by omega
            simp only [substCore, hne2, hgt2, hne1, hne_sub, hgt1, hgt_sub, hne_r, hgt_r, Bool.false_eq_true, ↓reduceIte]
          · have hng_sub : ¬ (k - 1 > d1) := by omega
            simp [substCore, hne2, hgt2, hne1, hne_sub, hgt1, hng_sub]
      · have hne1 : (k == d1 + 1) = false := beq_false_of_ne (by omega)
        have hng1 : ¬ (k > d1 + 1) := by omega
        have hne_l : (k == d1) = false := beq_false_of_ne (by omega)
        have hng_l : ¬ (k > d1) := by omega
        simp [substCore, hne2, hgt2, hne1, hng1, hne_l, hng_l]
  | symm _ ih => simp [substCore, ih d1 d2 hle]
  | pi _ _ ih1 ih2 | lam _ _ ih1 ih2 =>
    have h2 := ih2 (d1 + 1) (d2 + 1) (by omega)
    have hsub : d1 + 1 - (d2 + 1) = d1 - d2 := by omega
    rw [hsub] at h2
    simp [substCore, ih1 d1 d2 hle, h2]
  | app _ _ ih1 ih2 | natBin _ _ _ ih1 ih2 | bvBin _ _ _ _ ih1 ih2
  | refl _ _ ih1 ih2 | trans _ _ ih1 ih2 | bvNormProof _ _ _ ih1 ih2 =>
    simp [substCore, ih1 d1 d2 hle, ih2 d1 d2 hle]
  | letE _ _ _ ih1 ih2 ih3 =>
    have h3 := ih3 (d1 + 1) (d2 + 1) (by omega)
    have hsub : d1 + 1 - (d2 + 1) = d1 - d2 := by omega
    rw [hsub] at h3
    simp [substCore, ih1 d1 d2 hle, ih2 d1 d2 hle, h3]
  | eq _ _ _ ih1 ih2 ih3 =>
    simp [substCore, ih1 d1 d2 hle, ih2 d1 d2 hle, ih3 d1 d2 hle]

-- ============================================================================
-- Part 1: Typing Relation & Bijective Lean 4 Equivalence (`core_typing_equiv`)
-- ============================================================================

def imax (u v : Nat) : Nat := if v == 0 then 0 else max u v

/-- Declaration environment entry matching `kernel.rs::Decl`. -/
structure DeclEntry where
  ty        : CoreTerm
  val       : Option CoreTerm
  isTheorem : Bool
  deriving DecidableEq, Repr

abbrev DeclEnv := String → Option DeclEntry

/-- Full typing relation (includes shifted bvar matching `kernel.rs`, `const` env lookup,
    `app`, `letE`, `natBin`, valid-width `bvLit`/`bvBin`, `symm`, `trans`). -/
inductive RaisinHasType (env : DeclEnv) : List CoreTerm → CoreTerm → CoreTerm → Prop where
  | sort {Γ u} : RaisinHasType env Γ (.sort u) (.sort (u + 1))
  | const {Γ name d} (hl : env name = some d) : RaisinHasType env Γ (.const name) d.ty
  | natLit {Γ n} : RaisinHasType env Γ (.natLit n) (.const "Nat")
  | natBin {Γ op l r}
      (hl : RaisinHasType env Γ l (.const "Nat"))
      (hr : RaisinHasType env Γ r (.const "Nat")) :
      RaisinHasType env Γ (.natBin op l r) (.const "Nat")
  | bvLit {Γ w v} (hw : ValidBvWidth w) :
      RaisinHasType env Γ (.bvLit w v) (.const (bvTypeName w))
  | bvBin {Γ w op l r} (hw : ValidBvWidth w)
      (hl : RaisinHasType env Γ l (.const (bvTypeName w)))
      (hr : RaisinHasType env Γ r (.const (bvTypeName w))) :
      RaisinHasType env Γ (.bvBin w op l r) (.const (bvTypeName w))
  | bvar {Γ i A} (hl : Γ[i]? = some A) : RaisinHasType env Γ (.bvar i) (shiftCore (i + 1) 0 A)
  | pi {Γ d b u v}
      (hd : RaisinHasType env Γ d (.sort u))
      (hb : RaisinHasType env (d :: Γ) b (.sort v)) :
      RaisinHasType env Γ (.pi d b) (.sort (imax u v))
  | lam {Γ d b B u}
      (hd : RaisinHasType env Γ d (.sort u))
      (hb : RaisinHasType env (d :: Γ) b B) :
      RaisinHasType env Γ (.lam d b) (.pi d B)
  | app {Γ f a d B}
      (hf : RaisinHasType env Γ f (.pi d B))
      (ha : RaisinHasType env Γ a d) :
      RaisinHasType env Γ (.app f a) (substCore 0 a B)
  | letE {Γ ty v b B u}
      (hty : RaisinHasType env Γ ty (.sort u))
      (hv : RaisinHasType env Γ v ty)
      (hb : RaisinHasType env Γ (substCore 0 v b) B) :
      RaisinHasType env Γ (.letE ty v b) B
  | eq {Γ A l r}
      (hl : RaisinHasType env Γ l A)
      (hr : RaisinHasType env Γ r A) :
      RaisinHasType env Γ (.eq A l r) (.sort 0)
  | refl {Γ A v} (hv : RaisinHasType env Γ v A) :
      RaisinHasType env Γ (.refl A v) (.eq A v v)
  | symm {Γ A l r p} (hp : RaisinHasType env Γ p (.eq A l r)) :
      RaisinHasType env Γ (.symm p) (.eq A r l)
  | trans {Γ A a b c p1 p2}
      (hp1 : RaisinHasType env Γ p1 (.eq A a b))
      (hp2 : RaisinHasType env Γ p2 (.eq A b c)) :
      RaisinHasType env Γ (.trans p1 p2) (.eq A a c)

structure LeanDeclEntry where
  ty        : LeanTerm
  val       : Option LeanTerm
  isTheorem : Bool
  deriving DecidableEq, Repr

def declToLean (d : DeclEntry) : LeanDeclEntry :=
  ⟨toLean d.ty, d.val.map toLean, d.isTheorem⟩

abbrev LeanDeclEnv := String → Option LeanDeclEntry

def envToLean (env : DeclEnv) : LeanDeclEnv := fun s => (env s).map declToLean

inductive LeanHasType (env : LeanDeclEnv) : List LeanTerm → LeanTerm → LeanTerm → Prop where
  | sort {Γ u} : LeanHasType env Γ (.sort u) (.sort (u + 1))
  | const {Γ name d} (hl : env name = some d) : LeanHasType env Γ (.const name) d.ty
  | natLit {Γ n} : LeanHasType env Γ (.natLit n) (.const "Nat")
  | natBin {Γ op l r}
      (hl : LeanHasType env Γ l (.const "Nat"))
      (hr : LeanHasType env Γ r (.const "Nat")) :
      LeanHasType env Γ (.natBin op l r) (.const "Nat")
  | bvLit {Γ w v} (hw : ValidBvWidth w) :
      LeanHasType env Γ (.bvLit w v) (.const (bvTypeName w))
  | bvBin {Γ w op l r} (hw : ValidBvWidth w)
      (hl : LeanHasType env Γ l (.const (bvTypeName w)))
      (hr : LeanHasType env Γ r (.const (bvTypeName w))) :
      LeanHasType env Γ (.bvBin w op l r) (.const (bvTypeName w))
  | bvar {Γ i A} (hl : Γ[i]? = some A) : LeanHasType env Γ (.bvar i) (shiftLean (i + 1) 0 A)
  | pi {Γ d b u v}
      (hd : LeanHasType env Γ d (.sort u))
      (hb : LeanHasType env (d :: Γ) b (.sort v)) :
      LeanHasType env Γ (.pi d b) (.sort (imax u v))
  | lam {Γ d b B u}
      (hd : LeanHasType env Γ d (.sort u))
      (hb : LeanHasType env (d :: Γ) b B) :
      LeanHasType env Γ (.lam d b) (.pi d B)
  | app {Γ f a d B}
      (hf : LeanHasType env Γ f (.pi d B))
      (ha : LeanHasType env Γ a d) :
      LeanHasType env Γ (.app f a) (substLean 0 a B)
  | letE {Γ ty v b B u}
      (hty : LeanHasType env Γ ty (.sort u))
      (hv : LeanHasType env Γ v ty)
      (hb : LeanHasType env Γ (substLean 0 v b) B) :
      LeanHasType env Γ (.letE ty v b) B
  | eq {Γ A l r}
      (hl : LeanHasType env Γ l A)
      (hr : LeanHasType env Γ r A) :
      LeanHasType env Γ (.eq A l r) (.sort 0)
  | refl {Γ A v} (hv : LeanHasType env Γ v A) :
      LeanHasType env Γ (.refl A v) (.eq A v v)
  | symm {Γ A l r p} (hp : LeanHasType env Γ p (.eq A l r)) :
      LeanHasType env Γ (.symm p) (.eq A r l)
  | trans {Γ A a b c p1 p2}
      (hp1 : LeanHasType env Γ p1 (.eq A a b))
      (hp2 : LeanHasType env Γ p2 (.eq A b c)) :
      LeanHasType env Γ (.trans p1 p2) (.eq A a c)

private theorem fromLean_shift (delta cutoff : Nat) (t : LeanTerm) :
    fromLean (shiftLean delta cutoff t) = shiftCore delta cutoff (fromLean t) := by
  have h := toLean_shift delta cutoff (fromLean t)
  rw [toLean_fromLean] at h
  have := congrArg fromLean h
  simpa [fromLean_toLean] using this.symm

private theorem fromLean_subst (depth : Nat) (rep t : LeanTerm) :
    fromLean (substLean depth rep t) = substCore depth (fromLean rep) (fromLean t) := by
  have h := toLean_subst depth (fromLean rep) (fromLean t)
  rw [toLean_fromLean, toLean_fromLean] at h
  have := congrArg fromLean h
  simpa [fromLean_toLean] using this.symm

private theorem raisin_to_lean_typing {env Γ t A} (h : RaisinHasType env Γ t A) :
    LeanHasType (envToLean env) (Γ.map toLean) (toLean t) (toLean A) := by
  induction h with
  | sort => exact LeanHasType.sort
  | const hl => exact LeanHasType.const (d := declToLean _) (by simp [envToLean, hl])
  | natLit => exact LeanHasType.natLit
  | natBin _ _ ihl ihr => exact LeanHasType.natBin ihl ihr
  | bvLit hw => exact LeanHasType.bvLit hw
  | bvBin hw _ _ ihl ihr => exact LeanHasType.bvBin hw ihl ihr
  | bvar hl =>
    rw [toLean_shift]
    exact LeanHasType.bvar (by simp [List.getElem?_map, hl])
  | pi _ _ ihd ihb => exact LeanHasType.pi ihd ihb
  | lam _ _ ihd ihb => exact LeanHasType.lam ihd ihb
  | app _ _ ihf iha => rw [toLean_subst]; exact LeanHasType.app ihf iha
  | letE _ _ _ ihty ihv ihb => rw [toLean_subst] at ihb; exact LeanHasType.letE ihty ihv ihb
  | eq _ _ ihl ihr => exact LeanHasType.eq ihl ihr
  | refl _ ihv => exact LeanHasType.refl ihv
  | symm _ ihp => exact LeanHasType.symm ihp
  | trans _ _ ih1 ih2 => exact LeanHasType.trans ih1 ih2

private theorem lean_to_raisin_typing {env Γ t A} (h : LeanHasType (envToLean env) Γ t A) :
    RaisinHasType env (Γ.map fromLean) (fromLean t) (fromLean A) := by
  induction h with
  | sort => exact RaisinHasType.sort
  | const hl =>
    simp only [envToLean, Option.map_eq_some_iff] at hl
    rcases hl with ⟨d0, hd0, rfl⟩
    simp only [declToLean, fromLean_toLean]
    exact RaisinHasType.const hd0
  | natLit => exact RaisinHasType.natLit
  | natBin _ _ ihl ihr => exact RaisinHasType.natBin ihl ihr
  | bvLit hw => exact RaisinHasType.bvLit hw
  | bvBin hw _ _ ihl ihr => exact RaisinHasType.bvBin hw ihl ihr
  | bvar hl =>
    rw [fromLean_shift]
    exact RaisinHasType.bvar (by simp [List.getElem?_map, hl])
  | pi _ _ ihd ihb => exact RaisinHasType.pi ihd ihb
  | lam _ _ ihd ihb => exact RaisinHasType.lam ihd ihb
  | app _ _ ihf iha => rw [fromLean_subst]; exact RaisinHasType.app ihf iha
  | letE _ _ _ ihty ihv ihb => rw [fromLean_subst] at ihb; exact RaisinHasType.letE ihty ihv ihb
  | eq _ _ ihl ihr => exact RaisinHasType.eq ihl ihr
  | refl _ ihv => exact RaisinHasType.refl ihv
  | symm _ ihp => exact RaisinHasType.symm ihp
  | trans _ _ ih1 ih2 => exact RaisinHasType.trans ih1 ih2

theorem core_typing_equiv (env : DeclEnv) (Γ : List CoreTerm) (t A : CoreTerm) :
    RaisinHasType env Γ t A ↔ LeanHasType (envToLean env) (Γ.map toLean) (toLean t) (toLean A) := by
  constructor
  · exact raisin_to_lean_typing
  · intro h
    have h' := lean_to_raisin_typing h
    rw [fromLean_toLean, fromLean_toLean] at h'
    have hctx : (Γ.map toLean).map fromLean = Γ := by
      rw [List.map_map]
      have hcomp : (fromLean ∘ toLean) = id := funext fromLean_toLean
      rw [hcomp, List.map_id]
    rwa [hctx] at h'

-- ============================================================================
-- Part 2: Strengthened `EnvWF`, Derived Weakening & Substitution, Subject Reduction (`R3-6`)
-- ============================================================================

/-- **R3-6 / Turn-3..Turn-5 F13 Strengthened Well-Formed Environment**:
    1. Every declaration type `d.ty` is **closed** (`isClosedAt 0 d.ty = true`) AND **well-sorted**
       (`∃ u, RaisinHasType env [] d.ty (.sort u)`), blocking both open `bvar 0` AND non-type `natLit 42`!
    2. Every declaration body `v` has its declared type `d.ty` in the empty context `[]`.
    3. Bodyless declarations (`d.val = none`) are ONLY permitted for primitive type-universe constants
       (`∃ u, d.ty = .sort u`); EVERY proposition/value declaration MUST carry a checked body `d.val = some v`
       regardless of `d.isTheorem` (closes P0-7 false equality with `isTheorem = false`)! -/
def EnvWF (env : DeclEnv) : Prop :=
  (∀ name d, env name = some d → isClosedAt 0 d.ty = true ∧ ∃ u, RaisinHasType env [] d.ty (.sort u)) ∧
  (∀ name d v, env name = some d → d.val = some v → RaisinHasType env [] v d.ty) ∧
  (∀ name d, env name = some d → (∃ u, d.ty = .sort u) ∨ (∃ v, d.val = some v))

/-- **Turn 2 Counterexample Explicitly Closed (`R3-6`)**:
    `badEnv := fun _ => some ⟨.bvar 0, none, false⟩` FAILS `EnvWF`! -/
theorem badEnv_not_wf : ¬ EnvWF (fun _ => some ⟨.bvar 0, none, false⟩) := by
  intro ⟨hclosed, _, _⟩
  have h := (hclosed "bad" ⟨.bvar 0, none, false⟩ rfl).1
  simp [isClosedAt] at h

/-- **Turn 3 Counterexample Explicitly Closed (`F13`)**:
    A declaration whose type is the numeral `42` (`⟨.natLit 42, none, false⟩`) FAILS `EnvWF`! -/
theorem natLit_ty_not_wf : ¬ EnvWF (fun _ => some ⟨.natLit 42, none, false⟩) := by
  intro ⟨hty, _, _⟩
  rcases (hty "bad" ⟨.natLit 42, none, false⟩ rfl).2 with ⟨u, h⟩
  cases h

/-- **Turn 4 & Turn 5 P0-7 Counterexamples Explicitly Closed (`F13`)**:
    A bodyless false equality `absurd : 0 = 1` FAILS `EnvWF` for BOTH `isTheorem = true` AND `isTheorem = false`! -/
theorem proofless_theorem_not_wf :
    ¬ EnvWF (fun _ => some ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1), none, true⟩) ∧
    ¬ EnvWF (fun _ => some ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1), none, false⟩) := by
  constructor
  · intro ⟨_, _, hbody⟩
    rcases hbody "absurd" _ rfl with ⟨_, hsort⟩ | ⟨_, hv⟩
    · cases hsort
    · cases hv
  · intro ⟨_, _, hbody⟩
    rcases hbody "absurd" _ rfl with ⟨_, hsort⟩ | ⟨_, hv⟩
    · cases hsort
    · cases hv

/-- Shift prefix context `Δ` when inserting a variable underneath `Δ`. -/
def shiftCtx (d : Nat) : List CoreTerm → List CoreTerm
  | [] => []
  | A :: Δ => shiftCore d Δ.length A :: shiftCtx d Δ

theorem shiftCtx_length (d : Nat) (Δ : List CoreTerm) : (shiftCtx d Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp [shiftCtx, ih]

private theorem shiftCtx_getElem?_lt (d : Nat) (Δ : List CoreTerm) (i : Nat) (hi : i < Δ.length) :
    (shiftCtx d Δ)[i]? = (Δ[i]?).map (shiftCore d (Δ.length - 1 - i)) := by
  induction Δ generalizing i with
  | nil => cases hi
  | cons A Δ ih =>
    cases i with
    | zero => simp [shiftCtx]
    | succ j =>
      simp only [List.length_cons] at hi
      have hj : j < Δ.length := by omega
      have hsub : Δ.length - 1 - j = Δ.length - (j + 1) := by omega
      simp [shiftCtx, ih j hj, hsub]

/-- **Derived General Weakening (`R3-6`)**: Inserting ANY binder `X` at depth `Δ.length`
    preserves `RaisinHasType` under `EnvWF`! -/
theorem raisin_weakening_insert {env : DeclEnv} (henv : EnvWF env)
    {Γ_all : List CoreTerm} {t A : CoreTerm} (ht : RaisinHasType env Γ_all t A) :
    ∀ (Δ Γ : List CoreTerm) (X : CoreTerm), Γ_all = Δ ++ Γ →
    RaisinHasType env (shiftCtx 1 Δ ++ X :: Γ) (shiftCore 1 Δ.length t) (shiftCore 1 Δ.length A) := by
  induction ht with
  | sort =>
    intro Δ Γ X _; exact RaisinHasType.sort
  | const hl =>
    intro Δ Γ X _
    have hcl := (henv.1 _ _ hl).1
    have hsh := shiftCore_closed (d := 1) (isClosedAt_mono hcl (Nat.zero_le Δ.length))
    rw [hsh]
    exact RaisinHasType.const hl
  | natLit => intro Δ Γ X _; exact RaisinHasType.natLit
  | natBin _ _ ihl ihr => intro Δ Γ X heq; exact RaisinHasType.natBin (ihl Δ Γ X heq) (ihr Δ Γ X heq)
  | bvLit hw => intro Δ Γ X _; exact RaisinHasType.bvLit hw
  | bvBin hw _ _ ihl ihr => intro Δ Γ X heq; exact RaisinHasType.bvBin hw (ihl Δ Γ X heq) (ihr Δ Γ X heq)
  | @bvar Γ0 i A0 hl =>
    intro Δ Γ X heq
    subst heq
    by_cases hilt : i < Δ.length
    · have hnot : ¬ (i ≥ Δ.length) := by omega
      simp only [shiftCore, hnot, ↓reduceIte]
      rw [List.getElem?_append_left hilt] at hl
      have hget : (shiftCtx 1 Δ ++ X :: Γ)[i]? = some (shiftCore 1 (Δ.length - 1 - i) A0) := by
        rw [List.getElem?_append_left (by rw [shiftCtx_length]; exact hilt)]
        rw [shiftCtx_getElem?_lt 1 Δ i hilt, hl]
        rfl
      have hcomm := shiftCore_shiftCore_comm (i + 1) 0 1 (Δ.length - 1 - i) A0 (Nat.zero_le _)
      have hsum : Δ.length - 1 - i + (i + 1) = Δ.length := by omega
      rw [hsum] at hcomm
      rw [← hcomm]
      exact RaisinHasType.bvar hget
    · have hge : i ≥ Δ.length := by omega
      simp only [shiftCore, hge, ↓reduceIte]
      rw [List.getElem?_append_right hge] at hl
      have hget : (shiftCtx 1 Δ ++ X :: Γ)[i + 1]? = some A0 := by
        rw [List.getElem?_append_right (by rw [shiftCtx_length]; omega)]
        rw [shiftCtx_length]
        have hidx : i + 1 - Δ.length = (i - Δ.length) + 1 := by omega
        rw [hidx]
        exact hl
      have habove := shiftCore_shiftCore_above (i + 1) 1 0 Δ.length A0 (Nat.zero_le _) (by omega)
      rw [habove]
      exact RaisinHasType.bvar hget
  | @pi Γ0 d b u v _ _ ihd ihb =>
    intro Δ Γ X heq
    subst heq
    have hd' := ihd Δ Γ X rfl
    have hb' := ihb (d :: Δ) Γ X rfl
    exact RaisinHasType.pi hd' hb'
  | @lam Γ0 d b B u _ _ ihd ihb =>
    intro Δ Γ X heq
    subst heq
    have hd' := ihd Δ Γ X rfl
    have hb' := ihb (d :: Δ) Γ X rfl
    exact RaisinHasType.lam hd' hb'
  | @app Γ0 f a d B _ _ ihf iha =>
    intro Δ Γ X heq
    subst heq
    have hf' := ihf Δ Γ X rfl
    have ha' := iha Δ Γ X rfl
    have hsh := shiftCore_substCore 1 Δ.length 0 a B (Nat.zero_le _)
    simp only [Nat.sub_zero] at hsh
    rw [hsh]
    exact RaisinHasType.app hf' ha'
  | @letE Γ0 ty v b B u _ _ _ ihty ihv ihb =>
    intro Δ Γ X heq
    subst heq
    have hty' := ihty Δ Γ X rfl
    have hv' := ihv Δ Γ X rfl
    have hb' := ihb Δ Γ X rfl
    have hsh := shiftCore_substCore 1 Δ.length 0 v b (Nat.zero_le _)
    simp only [Nat.sub_zero] at hsh
    rw [hsh] at hb'
    exact RaisinHasType.letE hty' hv' hb'
  | eq _ _ ihl ihr => intro Δ Γ X heq; exact RaisinHasType.eq (ihl Δ Γ X heq) (ihr Δ Γ X heq)
  | refl _ ihv => intro Δ Γ X heq; exact RaisinHasType.refl (ihv Δ Γ X heq)
  | symm _ ihp => intro Δ Γ X heq; exact RaisinHasType.symm (ihp Δ Γ X heq)
  | trans _ _ ih1 ih2 => intro Δ Γ X heq; exact RaisinHasType.trans (ih1 Δ Γ X heq) (ih2 Δ Γ X heq)

/-- **Derived Prefix Weakening (`R3-6`)**: Prepending ANY list of binders `Δ` shifts term & type by `Δ.length`. -/
theorem raisin_weakening_prefix {env : DeclEnv} (henv : EnvWF env)
    {Γ : List CoreTerm} {t A : CoreTerm} (Δ : List CoreTerm) (ht : RaisinHasType env Γ t A) :
    RaisinHasType env (Δ ++ Γ) (shiftCore Δ.length 0 t) (shiftCore Δ.length 0 A) := by
  induction Δ with
  | nil =>
    simpa [shiftCore_zero] using ht
  | cons X Δ' ih =>
    have h1 := raisin_weakening_insert henv ih [] (Δ' ++ Γ) X rfl
    simp only [shiftCtx, List.nil_append, List.length_nil] at h1
    rw [shiftCore_shiftCore_above Δ'.length 1 0 0 t (Nat.zero_le _) (Nat.zero_le _)] at h1
    rw [shiftCore_shiftCore_above Δ'.length 1 0 0 A (Nat.zero_le _) (Nat.zero_le _)] at h1
    simpa [List.length_cons] using h1

/-- Substitute `rep` through prefix context `Δ` when discharging variable `A` beneath `Δ`. -/
def substCtx (rep : CoreTerm) : List CoreTerm → List CoreTerm
  | [] => []
  | A :: Δ => substCore Δ.length rep A :: substCtx rep Δ

theorem substCtx_length (rep : CoreTerm) (Δ : List CoreTerm) : (substCtx rep Δ).length = Δ.length := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp [substCtx, ih]

private theorem substCtx_getElem?_lt (rep : CoreTerm) (Δ : List CoreTerm) (i : Nat) (hi : i < Δ.length) :
    (substCtx rep Δ)[i]? = (Δ[i]?).map (substCore (Δ.length - 1 - i) rep) := by
  induction Δ generalizing i with
  | nil => cases hi
  | cons A Δ ih =>
    cases i with
    | zero => simp [substCtx]
    | succ j =>
      simp only [List.length_cons] at hi
      have hj : j < Δ.length := by omega
      have hsub : Δ.length - 1 - j = Δ.length - (j + 1) := by omega
      simp [substCtx, ih j hj, hsub]

/-- **Derived General Substitution Lemma (`R3-6`)**: Proved directly by induction on typing! -/
theorem raisin_subst_general {env : DeclEnv} (henv : EnvWF env)
    {Γ_all : List CoreTerm} {t B : CoreTerm} (ht : RaisinHasType env Γ_all t B) :
    ∀ (Δ Γ : List CoreTerm) (arg A : CoreTerm),
      Γ_all = Δ ++ A :: Γ →
      RaisinHasType env Γ arg A →
      RaisinHasType env (substCtx arg Δ ++ Γ) (substCore Δ.length arg t) (substCore Δ.length arg B) := by
  induction ht with
  | sort => intro Δ Γ arg A _ _; exact RaisinHasType.sort
  | const hl =>
    intro Δ Γ arg A _ _
    have hcl := (henv.1 _ _ hl).1
    have hsub := substCore_closed (rep := arg) (isClosedAt_mono hcl (Nat.zero_le Δ.length))
    rw [hsub]
    exact RaisinHasType.const hl
  | natLit => intro Δ Γ arg A _ _; exact RaisinHasType.natLit
  | natBin _ _ ihl ihr =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.natBin (ihl Δ Γ arg A heq harg) (ihr Δ Γ arg A heq harg)
  | bvLit hw => intro Δ Γ arg A _ _; exact RaisinHasType.bvLit hw
  | bvBin hw _ _ ihl ihr =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.bvBin hw (ihl Δ Γ arg A heq harg) (ihr Δ Γ arg A heq harg)
  | @bvar Γ0 i X hl =>
    intro Δ Γ arg A heq harg
    subst heq
    by_cases hlt : i < Δ.length
    · have hne : (i == Δ.length) = false := beq_false_of_ne (by omega)
      have hng : ¬ (i > Δ.length) := by omega
      simp only [substCore, hne, hng, Bool.false_eq_true, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hl
      have hget : (substCtx arg Δ ++ Γ)[i]? = some (substCore (Δ.length - 1 - i) arg X) := by
        rw [List.getElem?_append_left (by rw [substCtx_length]; exact hlt)]
        rw [substCtx_getElem?_lt arg Δ i hlt, hl]
        rfl
      have habove := substCore_shiftCore_above Δ.length (i + 1) 0 arg X (by omega)
      have hsub : Δ.length - (i + 1) = Δ.length - 1 - i := by omega
      rw [hsub] at habove
      rw [habove]
      exact RaisinHasType.bvar hget
    · by_cases heqi : i = Δ.length
      · subst heqi
        simp only [substCore, beq_self_eq_true, ↓reduceIte]
        rw [List.getElem?_append_right (Nat.le_refl _)] at hl
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
        subst hl
        have hcan := substCore_shiftCore_cancel Δ.length (Δ.length + 1) 0 arg A (Nat.zero_le _) (by omega)
        simp only [Nat.add_sub_cancel] at hcan
        rw [hcan]
        have hw := raisin_weakening_prefix henv (substCtx arg Δ) harg
        rwa [substCtx_length] at hw
      · have hne : (i == Δ.length) = false := beq_false_of_ne heqi
        have hgt : i > Δ.length := by omega
        simp only [substCore, hne, hgt, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem?_append_right (by omega)] at hl
        have hidx : i - Δ.length = (i - 1 - Δ.length) + 1 := by omega
        rw [hidx, List.getElem?_cons_succ] at hl
        have hget : (substCtx arg Δ ++ Γ)[i - 1]? = some X := by
          rw [List.getElem?_append_right (by rw [substCtx_length]; omega)]
          rw [substCtx_length]
          exact hl
        have hcan := substCore_shiftCore_cancel Δ.length (i + 1) 0 arg X (Nat.zero_le _) (by omega)
        simp only [Nat.add_sub_cancel] at hcan
        rw [hcan]
        have hi1 : i - 1 + 1 = i := by omega
        rw [← hi1]
        exact RaisinHasType.bvar hget
  | @pi Γ0 d b u v _ _ ihd ihb =>
    intro Δ Γ arg A heq harg
    subst heq
    exact RaisinHasType.pi (ihd Δ Γ arg A rfl harg) (ihb (d :: Δ) Γ arg A rfl harg)
  | @lam Γ0 d b B0 u _ _ ihd ihb =>
    intro Δ Γ arg A heq harg
    subst heq
    exact RaisinHasType.lam (ihd Δ Γ arg A rfl harg) (ihb (d :: Δ) Γ arg A rfl harg)
  | @app Γ0 f a d B0 _ _ ihf iha =>
    intro Δ Γ arg A heq harg
    subst heq
    have hf' := ihf Δ Γ arg A rfl harg
    have ha' := iha Δ Γ arg A rfl harg
    have hss := substCore_substCore Δ.length 0 arg a B0 (Nat.zero_le _)
    simp only [Nat.sub_zero] at hss
    rw [hss]
    exact RaisinHasType.app hf' ha'
  | @letE Γ0 ty v b B0 u _ _ _ ihty ihv ihb =>
    intro Δ Γ arg A heq harg
    subst heq
    have hty' := ihty Δ Γ arg A rfl harg
    have hv' := ihv Δ Γ arg A rfl harg
    have hb' := ihb Δ Γ arg A rfl harg
    have hss := substCore_substCore Δ.length 0 arg v b (Nat.zero_le _)
    simp only [Nat.sub_zero] at hss
    rw [hss] at hb'
    exact RaisinHasType.letE hty' hv' hb'
  | eq _ _ ihl ihr =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.eq (ihl Δ Γ arg A heq harg) (ihr Δ Γ arg A heq harg)
  | refl _ ihv =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.refl (ihv Δ Γ arg A heq harg)
  | symm _ ihp =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.symm (ihp Δ Γ arg A heq harg)
  | trans _ _ ih1 ih2 =>
    intro Δ Γ arg A heq harg
    exact RaisinHasType.trans (ih1 Δ Γ arg A heq harg) (ih2 Δ Γ arg A heq harg)

/-- **Derived Single-Binder Substitution Theorem (`R3-6`)**: Replaces the old assumed `SubstPreserves`! -/
theorem raisin_subst_preserves {env : DeclEnv} (henv : EnvWF env)
    {Γ : List CoreTerm} {A B body arg : CoreTerm}
    (hb : RaisinHasType env (A :: Γ) body B)
    (harg : RaisinHasType env Γ arg A) :
    RaisinHasType env Γ (substCore 0 arg body) (substCore 0 arg B) :=
  raisin_subst_general henv hb [] Γ arg A rfl harg

/-- Exact one-step kernel reduction (`F28`: β, ζ, δ, checked Nat, computed BitVec, `appFun`). -/
inductive TT1Step (env : DeclEnv) : CoreTerm → CoreTerm → Prop where
  | beta (A body arg : CoreTerm) :
      TT1Step env (.app (.lam A body) arg) (substCore 0 arg body)
  | appFun {f f' a : CoreTerm} (h : TT1Step env f f') :
      TT1Step env (.app f a) (.app f' a)
  | zeta (ty v b : CoreTerm) :
      TT1Step env (.letE ty v b) (substCore 0 v b)
  | delta (name : String) (d : DeclEntry) (v : CoreTerm)
      (hl : env name = some d) (hnt : d.isTheorem = false) (hv : d.val = some v) :
      TT1Step env (.const name) v
  | natBinLit (op : NatOp) (a b r : Nat) (h : checkedNatBin op a b = some r) :
      TT1Step env (.natBin op (.natLit a) (.natLit b)) (.natLit r)
  | natBinL (op : NatOp) {l l' r : CoreTerm} (h : TT1Step env l l') :
      TT1Step env (.natBin op l r) (.natBin op l' r)
  | natBinR (op : NatOp) {l r r' : CoreTerm} (h : TT1Step env r r') :
      TT1Step env (.natBin op l r) (.natBin op l r')
  | bvBinLit (w : Nat) (op : BvOp) (a b : Nat) (hw : ValidBvWidth w) :
      TT1Step env (.bvBin w op (.bvLit w a) (.bvLit w b))
                  (.bvLit w (evalBvOp op (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat)
  | bvBinL (w : Nat) (op : BvOp) {l l' r : CoreTerm} (h : TT1Step env l l') :
      TT1Step env (.bvBin w op l r) (.bvBin w op l' r)
  | bvBinR (w : Nat) (op : BvOp) {l r r' : CoreTerm} (h : TT1Step env r r') :
      TT1Step env (.bvBin w op l r) (.bvBin w op l r')

/-- **F28 Counterexample Closed (`reachable = false`)**: `1 + 1 → 99` is IMPOSSIBLE in `TT1Step`! -/
theorem tt_bvbin_wrong_result_impossible (env : DeclEnv) :
    ¬ TT1Step env (.bvBin 32 .add (.bvLit 32 1) (.bvLit 32 1)) (.bvLit 32 99) := by
  intro h
  cases h

/-- Reflexive-transitive multi-hop kernel reduction closure (`Star TT1Step`). -/
inductive TTMultiStep (env : DeclEnv) : CoreTerm → CoreTerm → Prop where
  | refl (t : CoreTerm) : TTMultiStep env t t
  | step {t1 t2 t3 : CoreTerm} (h1 : TT1Step env t1 t2) (h2 : TTMultiStep env t2 t3) :
      TTMultiStep env t1 t3

theorem TTMultiStep.single {env t1 t2} (h : TT1Step env t1 t2) : TTMultiStep env t1 t2 :=
  TTMultiStep.step h (TTMultiStep.refl t2)

theorem TTMultiStep.trans {env a b c}
    (h1 : TTMultiStep env a b) (h2 : TTMultiStep env b c) : TTMultiStep env a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact TTMultiStep.step hs (ih h2)

/-- **One-Step Subject Reduction (`R3-6`)**: NO assumed `SubstPreserves` hypothesis! -/
theorem tt_step_preserves_type {env : DeclEnv} (henv : EnvWF env)
    {t t' A : CoreTerm}
    (ht : RaisinHasType env [] t A) (hs : TT1Step env t t') : RaisinHasType env [] t' A := by
  induction hs generalizing A with
  | beta d body arg =>
    cases ht with
    | app hf ha =>
      cases hf with
      | lam _ hb => exact raisin_subst_preserves henv hb ha
  | appFun _ ih =>
    cases ht with
    | app hf ha => exact RaisinHasType.app (ih hf) ha
  | zeta ty v b =>
    cases ht with
    | letE _ _ hb => exact hb
  | delta name d v hl _ hv =>
    cases ht with
    | const hl' =>
      rw [hl] at hl'; injection hl' with hEq; subst hEq
      exact henv.2.1 name d v hl hv
  | natBinLit op a b r _ =>
    cases ht with
    | natBin _ _ => exact RaisinHasType.natLit
  | natBinL op _ ih =>
    cases ht with
    | natBin hl hr => exact RaisinHasType.natBin (ih hl) hr
  | natBinR op _ ih =>
    cases ht with
    | natBin hl hr => exact RaisinHasType.natBin hl (ih hr)
  | bvBinLit w op a b hw =>
    cases ht with
    | bvBin _ _ _ => exact RaisinHasType.bvLit hw
  | bvBinL w op _ ih =>
    cases ht with
    | bvBin hw hl hr => exact RaisinHasType.bvBin hw (ih hl) hr
  | bvBinR w op _ ih =>
    cases ht with
    | bvBin hw hl hr => exact RaisinHasType.bvBin hw hl (ih hr)

/-- **Multi-Hop Subject Reduction (`R3-6`)**: Arbitrary multi-step β/ζ/δ/Nat/BitVec kernel reduction
    (`TTMultiStep`) preserves typing purely from `EnvWF env` (ZERO assumed substitution theorem!). -/
theorem tt_multistep_subject_reduction {env : DeclEnv} (henv : EnvWF env)
    {t t' A : CoreTerm}
    (ht : RaisinHasType env [] t A) (hms : TTMultiStep env t t') : RaisinHasType env [] t' A := by
  induction hms with
  | refl => exact ht
  | step h1 _ ih => exact ih (tt_step_preserves_type henv ht h1)

-- ============================================================================
-- Part 2b: Monotonic Closed Environment & True WHNF Cache Soundness (`R3-6`)
-- ============================================================================

/-- Actual weak-head normal form predicate: `t` has NO outgoing `TT1Step` reduction in `env`! -/
def IsWhnf (env : DeclEnv) (t : CoreTerm) : Prop :=
  ¬ ∃ u, TT1Step env t u

structure WhnfCacheState where
  envGen : Nat
  env    : DeclEnv
  cache  : List (CoreTerm × CoreTerm)

/-- **R3-6 Strengthened WHNF Cache Soundness**:
    1. Environment is well-formed (`EnvWF st.env`),
    2. Every cached `(t, w)` pair is reachable via `TTMultiStep st.env t w`, AND
    3. `w` is an ACTUAL weak-head normal form (`IsWhnf st.env w`) — reducible terms CANNOT be cached! -/
def CacheSound (st : WhnfCacheState) : Prop :=
  EnvWF st.env ∧
  ∀ p ∈ st.cache, TTMultiStep st.env p.1 p.2 ∧ IsWhnf st.env p.2

/-- **R3-6 Acceptance Criterion**: Reducible `1 + 1` CANNOT be certified as its own WHNF in `CacheSound`! -/
theorem reducible_not_cache_sound (env : DeclEnv) :
    ¬ CacheSound ⟨0, env, [(.bvBin 32 .add (.bvLit 32 1) (.bvLit 32 1),
                            .bvBin 32 .add (.bvLit 32 1) (.bvLit 32 1))]⟩ := by
  intro ⟨_, hcache⟩
  have hp := hcache _ (List.mem_cons_self ..)
  exact hp.2 ⟨.bvLit 32 (evalBvOp .add (BitVec.ofNat 32 1) (BitVec.ofNat 32 1)).toNat,
              TT1Step.bvBinLit 32 .add 1 1 (Or.inl rfl)⟩

/-- **F13 Computable Declaration-Type Validator**:
    Accepts ONLY closed, genuinely well-sorted type expressions (`Sort u`, registered type constants
    with type `Sort u`, or well-typed literal `Eq` propositions) — REJECTS `.natLit 42` & open `.bvar 0`! -/
def isValidDeclTy (env : DeclEnv) : CoreTerm → Bool
  | .sort _ => true
  | .const c =>
      match env c with
      | some d => match d.ty with | .sort _ => true | _ => false
      | none => false
  | .eq (.const cname) l r =>
      if cname == "Nat" then
        match l, r with | .natLit _, .natLit _ => true | _, _ => false
      else if cname == "BitVec32" then
        match l, r with | .bvLit w1 _, .bvLit w2 _ => (w1 == 32) && (w2 == 32) | _, _ => false
      else if cname == "BitVec64" then
        match l, r with | .bvLit w1 _, .bvLit w2 _ => (w1 == 64) && (w2 == 64) | _, _ => false
      else false
  | _ => false

theorem isValidDeclTy_sound (env : DeclEnv) (t : CoreTerm)
    (h : isValidDeclTy env t = true) :
    isClosedAt 0 t = true ∧ ∃ u, RaisinHasType env [] t (.sort u) := by
  cases t with
  | sort u => exact ⟨rfl, ⟨u + 1, RaisinHasType.sort⟩⟩
  | const c =>
    simp only [isValidDeclTy] at h
    cases hl : env c with
    | none => simp [hl] at h
    | some d =>
      simp only [hl] at h
      cases hty : d.ty with
      | sort u => exact ⟨rfl, ⟨u, by rw [← hty]; exact RaisinHasType.const hl⟩⟩
      | bvar _ | const _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | natLit _ | natBin _ _ _
      | bvLit _ _ | bvBin _ _ _ _ | eq _ _ _ | refl _ _ | symm _ | trans _ _ | dbmProof _ _ _ _ | bvNormProof _ _ _ =>
        simp [hty] at h
  | eq ty l r =>
    simp only [isValidDeclTy] at h
    cases ty with
    | const cname =>
      by_cases hnat : cname = "Nat"
      · subst hnat; cases l <;> cases r <;> simp at h
        exact ⟨rfl, ⟨0, RaisinHasType.eq RaisinHasType.natLit RaisinHasType.natLit⟩⟩
      · by_cases h32 : cname = "BitVec32"
        · subst h32; cases l <;> cases r <;> simp at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, ⟨0, RaisinHasType.eq (RaisinHasType.bvLit (Or.inl rfl)) (RaisinHasType.bvLit (Or.inl rfl))⟩⟩
        · by_cases h64 : cname = "BitVec64"
          · subst h64; cases l <;> cases r <;> simp at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, ⟨0, RaisinHasType.eq (RaisinHasType.bvLit (Or.inr rfl)) (RaisinHasType.bvLit (Or.inr rfl))⟩⟩
          · simp [hnat, h32, h64] at h
    | _ => simp at h
  | bvar _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | natLit _ | natBin _ _ _
  | bvLit _ _ | bvBin _ _ _ _ | refl _ _ | symm _ | trans _ _ | dbmProof _ _ _ _ | bvNormProof _ _ _ =>
    simp [isValidDeclTy] at h

/-- **F13 Literal-Type Compatibility Check** for typed declarations & `cacheBeta`/`cacheZeta` inputs. -/
def isLitOfTy : CoreTerm → CoreTerm → Bool
  | .natLit _, .const "Nat" => true
  | .bvLit 32 _, .const "BitVec32" => true
  | .bvLit 64 _, .const "BitVec64" => true
  | _, _ => false

theorem isLitOfTy_sound (env : DeclEnv) (v ty : CoreTerm) (h : isLitOfTy v ty = true) :
    RaisinHasType env [] v ty := by
  cases v with
  | natLit _ =>
    cases ty with
    | const cname =>
      unfold isLitOfTy at h
      by_cases hN : cname = "Nat"
      · subst hN; exact RaisinHasType.natLit
      · split at h <;> simp_all
    | _ => simp [isLitOfTy] at h
  | bvLit w _ =>
    cases ty with
    | const cname =>
      unfold isLitOfTy at h
      split at h
      · rename_i heq1 _
        cases heq1
      · rename_i _ heq1 heq2
        injection heq1 with hw _; injection heq2 with hc; subst hw; subst hc
        exact RaisinHasType.bvLit (Or.inl rfl)
      · rename_i _ heq1 heq2
        injection heq1 with hw _; injection heq2 with hc; subst hw; subst hc
        exact RaisinHasType.bvLit (Or.inr rfl)
      · cases h
    | _ => simp [isLitOfTy] at h
  | _ => simp [isLitOfTy] at h

/-- **Turn-4 F13 Computable Declaration-Value Proof Checker**:
    Checks that a declaration body `v` genuinely inhabits `ty` (ground literals OR checked `refl` proofs)!
    Rejects proofless theorems AND false `0 = 1` proofs! -/
def isValidDeclVal (v ty : CoreTerm) : Bool :=
  if isLitOfTy v ty then true
  else match ty, v with
  | .eq (.const cname) l r, .refl (.const cname') x =>
      (cname == cname') && (l == r) && (x == l) && isLitOfTy l (.const cname)
  | _, _ => false

theorem isValidDeclVal_sound (env : DeclEnv) (v ty : CoreTerm) (h : isValidDeclVal v ty = true) :
    RaisinHasType env [] v ty := by
  unfold isValidDeclVal at h
  split at h
  · rename_i hl; exact isLitOfTy_sound env v ty hl
  · cases ty with
    | eq ety l r =>
      cases ety with
      | const cname =>
        cases v with
        | refl rty x =>
          cases rty with
          | const cname' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨hc, hlr⟩, hxl⟩, hl⟩
            subst hc; subst hlr; subst hxl
            exact RaisinHasType.refl (isLitOfTy_sound env x (.const cname) hl)
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

/-- **Turn-4 F13 Computable Valid Closed Literal** (strictly `Nat`, `BitVec32`, or `BitVec64` — rejects `.bvLit 7 1`!). -/
def isValidClosedLit : CoreTerm → Bool
  | .natLit _ => true
  | .bvLit 32 _ => true
  | .bvLit 64 _ => true
  | _ => false

theorem isValidClosedLit_typed (env : DeclEnv) (t : CoreTerm) (h : isValidClosedLit t = true) :
    ∃ ty, RaisinHasType env [] t ty := by
  unfold isValidClosedLit at h
  split at h
  · exact ⟨.const "Nat", RaisinHasType.natLit⟩
  · exact ⟨.const "BitVec32", RaisinHasType.bvLit (Or.inl rfl)⟩
  · exact ⟨.const "BitVec64", RaisinHasType.bvLit (Or.inr rfl)⟩
  · cases h

/-- Monotonic closed, well-sorted & proof-checked environment extension (`F13 / R3-6 / Turn-5 P0-7`):
    1. Rejects duplicate names, open `d.ty`, and non-type `d.ty` (like `.natLit 42`),
    2. Rejects EVERY bodyless user declaration (`d.val = none`) independent of `d.isTheorem`
       (bodyless primitive sorts live strictly in the immutable builtin seed environment!), AND
    3. Verifies EVERY supplied body `d.val = some v` against `d.ty` via `isValidDeclVal`! -/
def extendDeclChecked (st : WhnfCacheState) (name : String) (d : DeclEntry) : Option WhnfCacheState :=
  match st.env name with
  | some _ => none -- reject redefinition!
  | none =>
      let valOk := match d.val with
        | none => false
        | some v => isValidDeclVal v d.ty
      if isValidDeclTy st.env d.ty && valOk then
        some { envGen := st.envGen + 1
               env    := fun s => if s == name then some d else st.env s
               cache  := [] }
      else none

def cacheInsert (st : WhnfCacheState) (t w : CoreTerm) : WhnfCacheState :=
  { st with cache := (t, w) :: st.cache }

theorem tt_cache_insert_preserves_sound (st : WhnfCacheState) (t w : CoreTerm)
    (hs : CacheSound st) (hred : TTMultiStep st.env t w) (hwhnf : IsWhnf st.env w) :
    CacheSound (cacheInsert st t w) := by
  refine ⟨hs.1, fun p hp => ?_⟩
  simp only [cacheInsert, List.mem_cons] at hp
  rcases hp with rfl | hrest
  · exact ⟨hred, hwhnf⟩
  · exact hs.2 p hrest

/-- **F11.a Impossibility (`reachable = false`)**: Redefining an existing constant NEVER succeeds! -/
theorem tt_env_redef_impossible (st : WhnfCacheState) (name : String) (d0 d1 : DeclEntry)
    (hex : st.env name = some d0) :
    extendDeclChecked st name d1 = none := by
  simp [extendDeclChecked, hex]

/-- **R3-6 Impossibility**: Extending an environment with an open declaration type (`isClosedAt 0 d.ty = false`) NEVER succeeds! -/
theorem tt_env_open_decl_impossible (st : WhnfCacheState) (name : String) (d : DeclEntry)
    (hopen : isClosedAt 0 d.ty = false) :
    extendDeclChecked st name d = none := by
  unfold extendDeclChecked
  cases st.env name with
  | some _ => rfl
  | none =>
    have hinv : isValidDeclTy st.env d.ty = false := by
      cases hv : isValidDeclTy st.env d.ty
      · rfl
      · have hcl := (isValidDeclTy_sound st.env d.ty hv).1
        rw [hopen] at hcl; cases hcl
    simp [hinv]

/-- **Turn-3/Turn-4/Turn-5 P0-7 F13 Acceptance Criteria**:
    1. Extending with `.natLit 42` as type NEVER succeeds,
    2. Extending with bodyless `absurd : 0 = 1` (`isTheorem = true`) NEVER succeeds, AND
    3. Extending with bodyless `absurd : 0 = 1` (`isTheorem = false`) NEVER succeeds! -/
theorem tt_env_natlit_ty_impossible (st : WhnfCacheState) (name : String) :
    extendDeclChecked st name ⟨.natLit 42, none, false⟩ = none ∧
    extendDeclChecked st name ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1), none, true⟩ = none ∧
    extendDeclChecked st name ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1), none, false⟩ = none := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold extendDeclChecked; cases st.env name <;> simp [isValidDeclTy])

private theorem typing_env_mono {env1 env2 : DeclEnv}
    (hsub : ∀ n d, env1 n = some d → env2 n = some d)
    {Γ t A} (ht : RaisinHasType env1 Γ t A) : RaisinHasType env2 Γ t A := by
  induction ht with
  | sort => exact RaisinHasType.sort
  | const hl => exact RaisinHasType.const (hsub _ _ hl)
  | natLit => exact RaisinHasType.natLit
  | natBin _ _ ihl ihr => exact RaisinHasType.natBin ihl ihr
  | bvLit hw => exact RaisinHasType.bvLit hw
  | bvBin hw _ _ ihl ihr => exact RaisinHasType.bvBin hw ihl ihr
  | bvar hl => exact RaisinHasType.bvar hl
  | pi _ _ ihd ihb => exact RaisinHasType.pi ihd ihb
  | lam _ _ ihd ihb => exact RaisinHasType.lam ihd ihb
  | app _ _ ihf iha => exact RaisinHasType.app ihf iha
  | letE _ _ _ ihty ihv ihb => exact RaisinHasType.letE ihty ihv ihb
  | eq _ _ ihl ihr => exact RaisinHasType.eq ihl ihr
  | refl _ ihv => exact RaisinHasType.refl ihv
  | symm _ ihp => exact RaisinHasType.symm ihp
  | trans _ _ ih1 ih2 => exact RaisinHasType.trans ih1 ih2

/-- **F11 + F11.a + R3-6 Soundness**: Extending a monotonic well-formed environment with a well-typed
    closed declaration preserves `EnvWF`, `CacheSound`, ALL prior `TT1Step` reductions, AND increments `envGen`! -/
theorem tt_env_extend_monotone_and_cache_sound (st st' : WhnfCacheState) (name : String) (d : DeclEntry)
    (hwf : EnvWF st.env)
    (_hval : ∀ v, d.val = some v → RaisinHasType st.env [] v d.ty)
    (hext : extendDeclChecked st name d = some st') :
    CacheSound st' ∧ st'.envGen = st.envGen + 1 ∧
    (∀ t1 t2, TT1Step st.env t1 t2 → TT1Step st'.env t1 t2) := by
  unfold extendDeclChecked at hext
  cases hlook : st.env name with
  | some _ => simp [hlook] at hext
  | none =>
    simp only [hlook] at hext
    by_cases hcond : (isValidDeclTy st.env d.ty &&
        match d.val with | none => false | some v => isValidDeclVal v d.ty) = true
    · simp only [hcond, ↓reduceIte] at hext
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨hvalid, hvalOk⟩
      injection hext with heq
      subst heq
      have hmono : ∀ n d0, st.env n = some d0 →
          (if n == name then some d else st.env n) = some d0 := by
        intro n d0 h0
        have hne : (n == name) = false := beq_false_of_ne (fun hEq => by subst hEq; rw [hlook] at h0; cases h0)
        simp [hne, h0]
      have hty_d := isValidDeclTy_sound st.env d.ty hvalid
      have hwf' : EnvWF (fun s => if s == name then some d else st.env s) := by
        refine ⟨?_, ?_, ?_⟩
        · intro n d0 hn
          by_cases hnm : n = name
          · subst hnm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hn; subst hn
            rcases hty_d with ⟨hcl, u, ht⟩
            exact ⟨hcl, u, typing_env_mono hmono ht⟩
          · have hne : (n == name) = false := beq_false_of_ne hnm
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hn
            rcases hwf.1 n d0 hn with ⟨hcl, u, ht⟩
            exact ⟨hcl, u, typing_env_mono hmono ht⟩
        · intro n d0 v hn hv
          by_cases hnm : n = name
          · subst hnm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hn; subst hn
            rw [hv] at hvalOk
            exact typing_env_mono hmono (isValidDeclVal_sound st.env v d.ty hvalOk)
          · have hne : (n == name) = false := beq_false_of_ne hnm
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hn
            exact typing_env_mono hmono (hwf.2.1 n d0 v hn hv)
        · intro n d0 hn
          by_cases hnm : n = name
          · subst hnm; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hn; subst hn
            cases hv : d.val with
            | none => rw [hv] at hvalOk; simp at hvalOk
            | some v => exact Or.inr ⟨v, rfl⟩
          · have hne : (n == name) = false := beq_false_of_ne hnm
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hn
            exact hwf.2.2 n d0 hn
      refine ⟨⟨hwf', fun _ hp => by cases hp⟩, rfl, ?_⟩
      intro t1 t2 hstep
      induction hstep with
      | beta A b a => exact TT1Step.beta A b a
      | appFun _ ih => exact TT1Step.appFun ih
      | zeta ty v b => exact TT1Step.zeta ty v b
      | delta nm d0 v hl hnt hv => exact TT1Step.delta nm d0 v (hmono nm d0 hl) hnt hv
      | natBinLit op a b r hc => exact TT1Step.natBinLit op a b r hc
      | natBinL op _ ih => exact TT1Step.natBinL op ih
      | natBinR op _ ih => exact TT1Step.natBinR op ih
      | bvBinLit w op a b hw => exact TT1Step.bvBinLit w op a b hw
      | bvBinL w op _ ih => exact TT1Step.bvBinL w op ih
      | bvBinR w op _ ih => exact TT1Step.bvBinR w op ih
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hext
      cases hext

theorem tt_whnf_cache_gen_sound (st st' : WhnfCacheState) (name : String) (d : DeclEntry)
    (hwf : EnvWF st.env) (hval : ∀ v, d.val = some v → RaisinHasType st.env [] v d.ty)
    (hext : extendDeclChecked st name d = some st') :
    CacheSound st' ∧ st'.envGen = st.envGen + 1 :=
  let h := tt_env_extend_monotone_and_cache_sound st st' name d hwf hval hext
  ⟨h.1, h.2.1⟩

-- ============================================================================
-- Part 3: Conservative Superset Soundness (`dbm_decide` & `bv_norm`)
-- ============================================================================

structure DbmEdge where
  src : Nat
  dst : Nat
  bound : Int
  deriving DecidableEq, Repr

abbrev IntVal := Nat → Int

def edgeHolds (ρ : IntVal) (e : DbmEdge) : Prop := ρ e.src - ρ e.dst ≤ e.bound

def allEdgesHold (ρ : IntVal) : List DbmEdge → Prop
  | [] => True
  | e :: es => edgeHolds ρ e ∧ allEdgesHold ρ es

theorem dbm_relax_sound (ρ : IntVal) (a k b : Nat) (c1 c2 : Int)
    (h1 : ρ a - ρ k ≤ c1) (h2 : ρ k - ρ b ≤ c2) :
    ρ a - ρ b ≤ c1 + c2 := by omega

inductive DbmPath (hyps : List DbmEdge) : Nat → Nat → Int → Prop where
  | refl (a : Nat) : DbmPath hyps a a 0
  | step {a k b : Nat} {c1 c2 : Int}
      (he : DbmEdge.mk a k c1 ∈ hyps)
      (hrest : DbmPath hyps k b c2) :
      DbmPath hyps a b (c1 + c2)
  | weaken {a b : Nat} {c1 c2 : Int}
      (hp : DbmPath hyps a b c1) (hle : c1 ≤ c2) :
      DbmPath hyps a b c2

private theorem mem_allEdgesHold {ρ : IntVal} {e : DbmEdge} {es : List DbmEdge}
    (hall : allEdgesHold ρ es) (hmem : e ∈ es) : edgeHolds ρ e := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    rcases hall with ⟨hx, hxs⟩
    cases hmem with
    | head => exact hx
    | tail _ hm => exact ih hxs hm

theorem superset_dbm_path_sound (hyps : List DbmEdge) (ρ : IntVal) (a b : Nat) (c : Int)
    (hall : allEdgesHold ρ hyps) (hp : DbmPath hyps a b c) :
    ρ a - ρ b ≤ c := by
  induction hp with
  | refl a => omega
  | step he _ ih =>
    have h1 := mem_allEdgesHold hall he
    simp only [edgeHolds] at h1
    omega
  | weaken _ hle ih => omega

inductive BvExpr (w : Nat) where
  | lit : BitVec w → BvExpr w
  | var : Nat → BvExpr w
  | bin : BvOp → BvExpr w → BvExpr w → BvExpr w
  deriving DecidableEq, Repr

def evalBv {w : Nat} (ρ : Nat → BitVec w) : BvExpr w → BitVec w
  | .lit v => v
  | .var i => ρ i
  | .bin op l r => evalBvOp op (evalBv ρ l) (evalBv ρ r)

def normBvBin {w : Nat} (op : BvOp) (x y : BvExpr w) : BvExpr w :=
  match x, y with
  | .lit a, .lit b => .lit (evalBvOp op a b)
  | x, y =>
    match op with
    | .add => if y = .lit 0#w then x else if x = .lit 0#w then y else .bin .add x y
    | .sub => if y = .lit 0#w then x else if x = y then .lit 0#w else .bin .sub x y
    | .mul => if y = .lit 0#w then .lit 0#w else if x = .lit 0#w then .lit 0#w else if y = .lit 1#w then x else if x = .lit 1#w then y else .bin .mul x y
    | .xor => if x = y then .lit 0#w else if y = .lit 0#w then x else if x = .lit 0#w then y else .bin .xor x y
    | .and => if y = .lit 0#w then .lit 0#w else if x = .lit 0#w then .lit 0#w else if x = y then x else .bin .and x y
    | .or  => if y = .lit 0#w then x else if x = .lit 0#w then y else if x = y then x else .bin .or x y
    | .shl => if y = .lit 0#w then x else .bin .shl x y
    | .shr => if y = .lit 0#w then x else .bin .shr x y

def normBv {w : Nat} : BvExpr w → BvExpr w
  | .lit v => .lit v
  | .var i => .var i
  | .bin op l r => normBvBin op (normBv l) (normBv r)

private theorem normBvBin_sound {w : Nat} (ρ : Nat → BitVec w) (op : BvOp) (x y : BvExpr w) :
    evalBv ρ (normBvBin op x y) = evalBvOp op (evalBv ρ x) (evalBv ρ y) := by
  unfold normBvBin
  split
  · rfl
  · cases op
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · by_cases hx : x = .lit 0#w
        · subst hx; simp [evalBv, evalBvOp, hy]
        · simp [evalBv, evalBvOp, hy, hx]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · by_cases hxy : x = y
        · subst hxy; simp [evalBv, evalBvOp, hy]
        · simp [evalBv, evalBvOp, hy, hxy]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · by_cases hx : x = .lit 0#w
        · subst hx; simp [evalBv, evalBvOp, hy]
        · by_cases hy1 : y = .lit 1#w
          · subst hy1; simp [evalBv, evalBvOp, hy, hx]
          · by_cases hx1 : x = .lit 1#w
            · subst hx1; simp [evalBv, evalBvOp, hy, hx, hy1]
            · simp [evalBv, evalBvOp, hy, hx, hy1, hx1]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · by_cases hx : x = .lit 0#w
        · subst hx; simp [evalBv, evalBvOp, hy]
        · by_cases hxy : x = y
          · subst hxy; simp [evalBvOp, hy]
          · simp [evalBv, evalBvOp, hy, hx, hxy]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · by_cases hx : x = .lit 0#w
        · subst hx; simp [evalBv, evalBvOp, hy]
        · by_cases hxy : x = y
          · subst hxy; simp [evalBvOp, hy]
          · simp [evalBv, evalBvOp, hy, hx, hxy]
    · by_cases hxy : x = y
      · subst hxy; simp [evalBv, evalBvOp]
      · by_cases hy : y = .lit 0#w
        · subst hy; simp [evalBv, evalBvOp, hxy]
        · by_cases hx : x = .lit 0#w
          · subst hx; simp [evalBv, evalBvOp, hxy, hy]
          · simp [evalBv, evalBvOp, hxy, hy, hx]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · simp [evalBv, evalBvOp, hy]
    · by_cases hy : y = .lit 0#w
      · subst hy; simp [evalBv, evalBvOp]
      · simp [evalBv, evalBvOp, hy]

theorem superset_bv_norm_sound {w : Nat} (ρ : Nat → BitVec w) (e : BvExpr w) :
    evalBv ρ (normBv e) = evalBv ρ e := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | bin op l r ihl ihr =>
    simp only [normBv, evalBv]
    rw [normBvBin_sound, ihl, ihr]

theorem bv32_mul_pow2_eq_shl (x : BitVec 32) (k : Nat) :
    x * ((1#32) <<< k) = x <<< k := by
  have h : (1#32 <<< k) = BitVec.ofNat 32 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.one_shiftLeft]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem bv64_mul_pow2_eq_shl (x : BitVec 64) (k : Nat) :
    x * ((1#64) <<< k) = x <<< k := by
  have h : (1#64 <<< k) = BitVec.ofNat 64 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.one_shiftLeft]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- **Unified `RaisinTT` Equivalence + Derived Subject Reduction + Superset Soundness (`R3-6`)**:
    NO assumed `SubstPreserves` hypothesis! -/
theorem raisintt_equiv_and_superset_sound
    (env : DeclEnv) (henv : EnvWF env)
    (t t' A : CoreTerm) (ht : RaisinHasType env [] t A) (hms : TTMultiStep env t t')
    (hyps : List DbmEdge) (ρi : IntVal) (a b : Nat) (c : Int)
    (hall : allEdgesHold ρi hyps) (hp : DbmPath hyps a b c)
    (ρb : Nat → BitVec 64) (e : BvExpr 64) :
    (RaisinHasType env [] t A ↔ LeanHasType (envToLean env) [] (toLean t) (toLean A)) ∧
    RaisinHasType env [] t' A ∧
    (ρi a - ρi b ≤ c) ∧
    (evalBv ρb (normBv e) = evalBv ρb e) :=
  ⟨core_typing_equiv env [] t A,
   tt_multistep_subject_reduction henv ht hms,
   superset_dbm_path_sound hyps ρi a b c hall hp,
   superset_bv_norm_sound ρb e⟩

#print axioms badEnv_not_wf
#print axioms raisin_weakening_insert
#print axioms raisin_subst_preserves
#print axioms reducible_not_cache_sound
#print axioms tt_bvbin_wrong_result_impossible
#print axioms tt_env_redef_impossible
#print axioms tt_env_open_decl_impossible
#print axioms tt_cache_insert_preserves_sound
#print axioms tt_env_extend_monotone_and_cache_sound
#print axioms tt_multistep_subject_reduction
#print axioms raisintt_equiv_and_superset_sound

end RaisinFormal.LeanEquivSuperset
