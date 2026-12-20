/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Raisin Executable Finite-Width Anti-Cartesian Multi-Hop State Machines (`F30`–`F32`, `F38`–`F41`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
NGP-Boost Round 2 (fixes EVERY Turn 1 `63a` counterexample on CFGProver, Arena, ProvLease, DBM):
1. `CFGProver`: 4-corner interval mul, branch-leak exclusion, strict signed `INT_MIN / -1` guard,
   sign-safe `branchJoin` (`nonzero = 0 < hull.lo || hull.hi < 0`), kill-on-`redef` (`F01.a`), multi-hop `Star`.
2. `ArenaMachine` (`F30`, `F39`): raw `cursor := next`, `h ∈ st.handles` membership on `access` & `returnHandle`,
   arbitrary finite `cap ≤ U64_LIMIT`, pairwise live-handle disjointness, multi-hop `Star` + impossibility.
3. `ProvLeaseMachine` (`F31`, `F40`): dynamic `ranges`, bump `allocOwned` **DERIVING** `ownedDisj` over `Star`
   (NEVER assumed!), `rebind` invalidating stale `checkedPairs`, strict LIFO `leaseStack`.
4. `DbmMachine` (`F06`, `F41`): checked `Int` relaxation with strict improvement + negative-cycle exclusion.
-/

namespace RaisinFormal.StateMachines

inductive Star {S : Type} (step : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Star step s s
  | tail {s1 s2 s3 : S} (h12 : Star step s1 s2) (h23 : step s2 s3) : Star step s1 s3

theorem Star.single {S : Type} {step : S → S → Prop} {s1 s2 : S} (h : step s1 s2) :
    Star step s1 s2 :=
  Star.tail (Star.refl s1) h

theorem Star.trans {S : Type} {step : S → S → Prop} {s1 s2 s3 : S}
    (h12 : Star step s1 s2) (h23 : Star step s2 s3) : Star step s1 s3 := by
  induction h23 with
  | refl => exact h12
  | tail _ hstep ih => exact Star.tail ih hstep

theorem Star.preserve {S : Type} {step : S → S → Prop} {Inv : S → Prop}
    (hpres : ∀ s1 s2, Inv s1 → step s1 s2 → Inv s2)
    {s0 s : S} (h0 : Inv s0) (htrace : Star step s0 s) : Inv s := by
  induction htrace with
  | refl => exact h0
  | tail _ hstep ih => exact hpres _ _ ih hstep

-- ============================================================================
-- Machine 1: `CFGProver` — Path-Sensitive CFG Meet, 4-Corner Mul, Strict Div
-- ============================================================================

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (x : Int) : Prop := iv.lo ≤ x ∧ x ≤ iv.hi

def Interval.hull (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩

def intervalMul4 (a b : Interval) : Interval :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

private theorem mul_between_lo_hi {x y l1 h1 l2 h2 : Int}
    (hx1 : l1 ≤ x) (hx2 : x ≤ h1) (hy1 : l2 ≤ y) (hy2 : y ≤ h2) :
    min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ x * y ∧
    x * y ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by
  have hstep1 : min (x * l2) (x * h2) ≤ x * y ∧ x * y ≤ max (x * l2) (x * h2) := by
    by_cases hxn : 0 ≤ x
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hy1 hxn),
             Int.le_trans (Int.mul_le_mul_of_nonneg_left hy2 hxn) (Int.le_max_right _ _)⟩
    · have hxn' : x ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hxn' hy2),
             Int.le_trans (Int.mul_le_mul_of_nonpos_left hxn' hy1) (Int.le_max_left _ _)⟩
  have hxl2 : min (l1 * l2) (h1 * l2) ≤ x * l2 ∧ x * l2 ≤ max (l1 * l2) (h1 * l2) := by
    by_cases hl : 0 ≤ l2
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right hx1 hl),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hx2 hl) (Int.le_max_right _ _)⟩
    · have hl' : l2 ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_right hx2 hl'),
             Int.le_trans (Int.mul_le_mul_of_nonpos_right hx1 hl') (Int.le_max_left _ _)⟩
  have hxh2 : min (l1 * h2) (h1 * h2) ≤ x * h2 ∧ x * h2 ≤ max (l1 * h2) (h1 * h2) := by
    by_cases hh : 0 ≤ h2
    · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right hx1 hh),
             Int.le_trans (Int.mul_le_mul_of_nonneg_right hx2 hh) (Int.le_max_right _ _)⟩
    · have hh' : h2 ≤ 0 := by omega
      exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_right hx2 hh'),
             Int.le_trans (Int.mul_le_mul_of_nonpos_right hx1 hh') (Int.le_max_left _ _)⟩
  constructor
  · have hmin1 : min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ min (l1 * l2) (h1 * l2) := by omega
    have hmin2 : min (min (l1 * l2) (l1 * h2)) (min (h1 * l2) (h1 * h2)) ≤ min (l1 * h2) (h1 * h2) := by omega
    omega
  · have hmax1 : max (l1 * l2) (h1 * l2) ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by omega
    have hmax2 : max (l1 * h2) (h1 * h2) ≤ max (max (l1 * l2) (l1 * h2)) (max (h1 * l2) (h1 * h2)) := by omega
    omega

theorem cfg_interval_mul_4corner_sound (a b : Interval) (x y : Int)
    (hx : a.contains x) (hy : b.contains y) :
    (intervalMul4 a b).contains (x * y) :=
  mul_between_lo_hi hx.1 hx.2 hy.1 hy.2

theorem cfg_interval_mul_neg1_pos1_covers_zero :
    (intervalMul4 ⟨-1, 1⟩ ⟨-1, 1⟩).contains 0 ∧ (intervalMul4 ⟨-1, 1⟩ ⟨-1, 1⟩).contains (-1) := by
  simp only [intervalMul4, Interval.contains]; omega

def meetDiff (d1 d2 : Option Int) : Option Int :=
  match d1, d2 with
  | some c1, some c2 => some (max c1 c2)
  | _, _ => none

theorem cfg_join_no_branch_leak (c : Int) :
    meetDiff (some c) none = none ∧ meetDiff none (some c) = none := ⟨rfl, rfl⟩

theorem cfg_join_meet_diff_sound (d1 d2 : Option Int) (diff c : Int)
    (hm : meetDiff d1 d2 = some c)
    (h1 : ∀ c1, d1 = some c1 → diff ≤ c1)
    (h2 : ∀ c2, d2 = some c2 → diff ≤ c2) : diff ≤ c := by
  cases d1 <;> cases d2 <;> simp [meetDiff] at hm
  rename_i c1 c2; subst hm; have hc1 := h1 c1 rfl; omega

def StrictDivSafe (minVal : Int) (la lb : Interval) : Prop :=
  (lb.hi < 0 ∨ 0 < lb.lo) ∧ ¬ (la.lo ≤ minVal ∧ lb.lo ≤ -1 ∧ -1 ≤ lb.hi)

theorem cfg_strict_div_excludes_trap (minVal : Int) (la lb : Interval) (a b : Int)
    (hsafe : StrictDivSafe minVal la lb) (ha : la.contains a) (hb : lb.contains b) :
    b ≠ 0 ∧ ¬ (a = minVal ∧ b = -1) := by
  rcases hsafe with ⟨hnz, hno_ovf⟩
  rcases ha with ⟨ha1, _⟩; rcases hb with ⟨hb1, hb2⟩
  constructor
  · rcases hnz with hlt | hgt <;> omega
  · intro ⟨heqa, heqb⟩; apply hno_ovf; exact ⟨by omega, by omega, by omega⟩

structure CfgState where
  iv      : Interval
  nonzero : Bool
  boundOk : Bool
  reset   : Bool
  trapped : Bool
  deriving DecidableEq, Repr

inductive CfgOp where
  | addConst (c : Int)
  | mul4 (b : Interval)
  | signedDiv (divisor : Interval)
  | redef (newIv : Interval)
  | branchJoin (other : CfgState)
  | markReset
  deriving DecidableEq, Repr

inductive CfgOutcome where
  | okStep
  | errDivTrap
  | errOverflow
  | errTrappedJoin
  deriving DecidableEq, Repr

def cfgStepFn (s : CfgState) : CfgOp → CfgState × CfgOutcome
  | .addConst c =>
      let lo := s.iv.lo + c
      let hi := s.iv.hi + c
      if -2147483648 ≤ lo && hi ≤ 2147483647 then
        ({ s with iv := ⟨lo, hi⟩, nonzero := (0 < lo || hi < 0) }, .okStep)
      else (s, .errOverflow)
  | .mul4 b =>
      let m := intervalMul4 s.iv b
      if -2147483648 ≤ m.lo && m.hi ≤ 2147483647 then
        ({ s with iv := m, nonzero := (0 < m.lo || m.hi < 0) }, .okStep)
      else (s, .errOverflow)
  | .signedDiv d =>
      let nzOk := d.hi < 0 || 0 < d.lo
      let noMinNeg1 := !(s.iv.lo ≤ -2147483648 && d.lo ≤ -1 && -1 ≤ d.hi)
      if nzOk && noMinNeg1 then (s, .okStep) else (s, .errDivTrap)
  | .redef niv =>
      -- R3-2 / R3-8: Enforce finite i32 machine bounds on redefinition (rejects 2^80!)
      if -2147483648 ≤ niv.lo && niv.lo ≤ niv.hi && niv.hi ≤ 2147483647 then
        ({ s with iv := niv, nonzero := (0 < niv.lo || niv.hi < 0), boundOk := false }, .okStep)
      else (s, .errOverflow)
  | .branchJoin s2 =>
      let h := s.iv.hull s2.iv
      if s2.trapped then (s, .errTrappedJoin)
      else if -2147483648 ≤ h.lo && h.hi ≤ 2147483647 then
        (⟨h, (0 < h.lo || h.hi < 0), s.boundOk && s2.boundOk, s.reset || s2.reset, s.trapped⟩, .okStep)
      else (s, .errOverflow)
  | .markReset =>
      ({ s with reset := true }, .okStep)

def CfgStep (s1 s2 : CfgState) : Prop :=
  ∃ op, (cfgStepFn s1 op).1 = s2

def CfgWF (s : CfgState) : Prop :=
  -2147483648 ≤ s.iv.lo ∧ s.iv.lo ≤ s.iv.hi ∧ s.iv.hi ≤ 2147483647 ∧
  s.trapped = false ∧ (s.nonzero = true → 0 < s.iv.lo ∨ s.iv.hi < 0)

theorem cfg_step_preserves_wf (s1 s2 : CfgState) (hwf : CfgWF s1) (hs : CfgStep s1 s2) :
    CfgWF s2 := by
  rcases hs with ⟨op, heq⟩
  rcases hwf with ⟨hlo, hord, hhi, hnt, hnz⟩
  cases op with
  | addConst c =>
    simp only [cfgStepFn] at heq; split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      subst heq; refine ⟨hc.1, by dsimp; omega, hc.2, hnt, ?_⟩
      intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h
    · subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩
  | mul4 b =>
    simp only [cfgStepFn] at heq; split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      subst heq; refine ⟨hc.1, by dsimp [intervalMul4]; omega, hc.2, hnt, ?_⟩
      intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h
    · subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩
  | signedDiv d =>
    simp only [cfgStepFn] at heq; split at heq <;> (subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩)
  | redef niv =>
    simp only [cfgStepFn] at heq; split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      subst heq; refine ⟨hc.1.1, hc.1.2, hc.2, hnt, ?_⟩
      intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h
    · subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩
  | branchJoin s2' =>
    simp only [cfgStepFn] at heq; split at heq
    · subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩
    · split at heq
      · rename_i _ hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        subst heq; refine ⟨hc.1, by dsimp [Interval.hull]; omega, hc.2, hnt, ?_⟩
        intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact h
      · subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩
  | markReset =>
    simp only [cfgStepFn] at heq; subst heq; exact ⟨hlo, hord, hhi, hnt, hnz⟩

theorem cfg_star_preserves_wf {s0 s : CfgState} (h0 : CfgWF s0) (ht : Star CfgStep s0 s) :
    CfgWF s :=
  Star.preserve cfg_step_preserves_wf h0 ht

theorem cfg_star_reset_monotone {s0 s : CfgState} (hreset : s0.reset = true) (ht : Star CfgStep s0 s) :
    s.reset = true := by
  induction ht with
  | refl => exact hreset
  | tail _ hs ih =>
    rcases hs with ⟨op, heq⟩
    cases op with
    | addConst _ => simp only [cfgStepFn] at heq; split at heq <;> (subst heq; exact ih)
    | mul4 _ => simp only [cfgStepFn] at heq; split at heq <;> (subst heq; exact ih)
    | signedDiv _ => simp only [cfgStepFn] at heq; split at heq <;> (subst heq; exact ih)
    | redef _ => simp only [cfgStepFn] at heq; split at heq <;> (subst heq; exact ih)
    | branchJoin _ =>
      simp only [cfgStepFn] at heq
      split at heq
      · dsimp only at heq; subst heq; exact ih
      · split at heq
        · dsimp only at heq; subst heq; simp [ih]
        · dsimp only at heq; subst heq; exact ih
    | markReset => simp only [cfgStepFn] at heq; subst heq; rfl

theorem cfg_redef_kills_nonzero (s : CfgState) :
    (cfgStepFn s (.redef ⟨0, 0⟩)).1.nonzero = false := by
  simp [cfgStepFn]

/-- **R3-8 Acceptance Criterion**: Out-of-width `redef` (`2^80`) is REJECTED with `.errOverflow`! -/
theorem cfg_redef_out_of_width_rejected (s : CfgState) :
    (cfgStepFn s (.redef ⟨0, 1208925819614629174706176⟩)).2 = .errOverflow := by
  simp [cfgStepFn]

-- ============================================================================
-- Machine 2: `ArenaMachine` — `arenaId`, `PairwiseDisjointHandles`, `errGenExhausted` (`R3-11 / F30 / F39`)
-- ============================================================================

def U64_LIMIT : Nat := 18446744073709551615

def align64 (n : Nat) : Nat := ((n + 63) / 64) * 64

theorem align64_mod (n : Nat) : align64 n % 64 = 0 := by simp [align64]
theorem align64_ge (n : Nat) : n ≤ align64 n := by unfold align64; omega

structure ArenaHandle where
  arenaId : Nat
  base    : Nat
  size    : Nat
  gen     : Nat
  isLocal : Bool
  deriving DecidableEq, Repr

structure ArenaState where
  arenaId    : Nat
  cap        : Nat
  cursor     : Nat
  gen        : Nat
  leaseDepth : Nat
  handles    : List ArenaHandle
  /-- Turn-4 F07: Physical base address (matches `lower_x86.rs` & `ref_eval.rs` physical 64B alignment!). -/
  base       : Nat := 0
  deriving DecidableEq, Repr

/-- Physical 64-byte alignment cursor relative to `base`: `align64(base + cursor) - base` (`Turn-4 F07`). -/
def physAlign64 (base cursor : Nat) : Nat :=
  align64 (base + cursor) - base

theorem physAlign64_ge (base cursor : Nat) : cursor ≤ physAlign64 base cursor := by
  unfold physAlign64; have := align64_ge (base + cursor); omega

theorem physAlign64_mod (base cursor : Nat) : (base + physAlign64 base cursor) % 64 = 0 := by
  unfold physAlign64
  have hge := align64_ge (base + cursor)
  have hadd : base + (align64 (base + cursor) - base) = align64 (base + cursor) := by omega
  rw [hadd]
  exact align64_mod (base + cursor)

inductive ArenaOutcome where
  | okAlloc (h : ArenaHandle)
  | errCapOverflow
  | okAccess
  | errInvalidOrStaleHandle
  | okReset
  | errLeasedReset
  | errGenExhausted
  | okLeaseEnter
  | okLeaseExit
  | errLeaseUnderflow
  | okReturn
  | errLocalEscape
  deriving DecidableEq, Repr

inductive ArenaOp where
  | alloc (bytes : Nat) (isLocal : Bool)
  | access (h : ArenaHandle)
  | reset
  | enterLease
  | exitLease
  | returnHandle (h : ArenaHandle)
  deriving DecidableEq, Repr

def arenaStepFn (st : ArenaState) : ArenaOp → ArenaState × ArenaOutcome
  | .alloc bytes isLocal =>
      -- Turn-4 F07: Physical-address 64B alignment matching `lower_x86.rs` & `ref_eval.rs` bit-for-bit!
      if st.base + st.cursor + 63 ≤ U64_LIMIT then
        let aligned := physAlign64 st.base st.cursor
        let next := aligned + bytes
        if next ≤ st.cap && st.base + next ≤ U64_LIMIT then
          let h : ArenaHandle := ⟨st.arenaId, aligned, bytes, st.gen, isLocal⟩
          ({ st with cursor := next, handles := h :: st.handles }, .okAlloc h)
        else (st, .errCapOverflow)
      else (st, .errCapOverflow)
  | .access h =>
      if h.arenaId == st.arenaId && st.handles.contains h && h.gen == st.gen && h.base + h.size ≤ st.cap then
        (st, .okAccess)
      else (st, .errInvalidOrStaleHandle)
  | .reset =>
      if st.leaseDepth != 0 then (st, .errLeasedReset)
      else if st.gen < U64_LIMIT then
        ({ st with cursor := 0, gen := st.gen + 1, handles := [] }, .okReset)
      else (st, .errGenExhausted)
  | .enterLease =>
      ({ st with leaseDepth := st.leaseDepth + 1 }, .okLeaseEnter)
  | .exitLease =>
      if st.leaseDepth > 0 then ({ st with leaseDepth := st.leaseDepth - 1 }, .okLeaseExit)
      else (st, .errLeaseUnderflow)
  | .returnHandle h =>
      if h.isLocal then (st, .errLocalEscape)
      else if h.arenaId == st.arenaId && st.handles.contains h && h.gen == st.gen then (st, .okReturn)
      else (st, .errInvalidOrStaleHandle)

def ArenaStep (s1 s2 : ArenaState) : Prop :=
  ∃ op, (arenaStepFn s1 op).1 = s2

/-- Pairwise half-open byte-range disjointness of ALL live handles in an arena (`R3-11 / F30`)! -/
def HandlesDisjoint (a b : ArenaHandle) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

def PairwiseDisjointHandles : List ArenaHandle → Prop
  | [] => True
  | h :: hs => (∀ x ∈ hs, HandlesDisjoint h x) ∧ PairwiseDisjointHandles hs

def ArenaWF (st : ArenaState) : Prop :=
  st.base + st.cap ≤ U64_LIMIT ∧
  st.cursor ≤ st.cap ∧
  st.gen ≤ U64_LIMIT ∧
  PairwiseDisjointHandles st.handles ∧
  ∀ h ∈ st.handles, h.arenaId = st.arenaId ∧ h.gen = st.gen ∧ (st.base + h.base) % 64 = 0 ∧ h.base + h.size ≤ st.cursor

/-- **R3-11 Acceptance Criterion**: Overlapping initial handles FAIL `ArenaWF`! -/
theorem arena_overlapping_initial_not_wf :
    ¬ ArenaWF ⟨0, 64, 16, 0, 0, [⟨0, 0, 4, 0, false⟩, ⟨0, 0, 8, 0, false⟩], 0⟩ := by
  intro ⟨_, _, _, hpd, _⟩
  have h0 := hpd.1 ⟨0, 0, 8, 0, false⟩ (List.mem_cons_self ..)
  simp [HandlesDisjoint] at h0

/-- **R3-11 Acceptance Criterion**: Foreign-arena handles (`h.arenaId ≠ st.arenaId`) are ALWAYS rejected! -/
theorem arena_foreign_handle_rejected (st : ArenaState) (h : ArenaHandle)
    (hfor : h.arenaId ≠ st.arenaId) :
    (arenaStepFn st (.access h)).2 = .errInvalidOrStaleHandle := by
  simp [arenaStepFn, beq_false_of_ne hfor]

/-- **Turn-4 F07 Physical Alignment Correspondence**:
    Unaligned physical base `0x1004`, `cursor = 0`, `cap = 64`, 16B alloc traps identically to `lower_x86.rs`
    & `ref_eval.rs` (`76 > 64`), and succeeds with `cursor = 76` & `(0x1004 + h.base) % 64 = 0` when `cap = 80`! -/
theorem arena_unaligned_base_0x1004_traps_at_cap64 :
    (arenaStepFn ⟨0, 64, 0, 0, 0, [], 0x1004⟩ (.alloc 16 false)).2 = .errCapOverflow ∧
    (arenaStepFn ⟨0, 80, 0, 0, 0, [], 0x1004⟩ (.alloc 16 false)).1.cursor = 76 := by
  decide

theorem arena_counterexamples_closed :
    (arenaStepFn ⟨0, 64, 0, 0, 0, [], 0⟩ (.access ⟨0, 0, 4, 0, false⟩)).2 = .errInvalidOrStaleHandle ∧
    (arenaStepFn ⟨0, 1, 0, 0, 0, [], 0⟩ (.alloc 1 true)).1.cursor = 1 ∧
    (arenaStepFn ⟨0, 64, 0, U64_LIMIT, 0, [], 0⟩ .reset).2 = .errGenExhausted := by
  decide

theorem arena_step_preserves_wf (s1 s2 : ArenaState) (hwf : ArenaWF s1) (hs : ArenaStep s1 s2) :
    ArenaWF s2 := by
  rcases hs with ⟨op, heq⟩
  rcases hwf with ⟨hcap, hcur, hgen, hpd, hhs⟩
  cases op with
  | alloc bytes isLocal =>
    simp only [arenaStepFn] at heq
    split at heq
    · split at heq
      · rename_i h63 hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        dsimp only at heq; subst heq
        refine ⟨hcap, hcond.1, hgen, ?_, ?_⟩
        · refine ⟨fun x hx => ?_, hpd⟩
          have hr := hhs x hx
          have hge := physAlign64_ge s1.base s1.cursor
          exact Or.inr (by dsimp only; omega)
        · intro h hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · exact ⟨rfl, rfl, physAlign64_mod s1.base s1.cursor, Nat.le_refl _⟩
          · have hr := hhs h hrest
            have hge := physAlign64_ge s1.base s1.cursor
            exact ⟨hr.1, hr.2.1, hr.2.2.1, by dsimp only; omega⟩
      · dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
    · dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
  | access h =>
    simp only [arenaStepFn] at heq; split at heq <;> (dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩)
  | reset =>
    simp only [arenaStepFn] at heq
    split at heq
    · dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
    · split at heq
      · rename_i _ hlt
        dsimp only at heq; subst heq
        refine ⟨hcap, Nat.zero_le _, by dsimp only; omega, trivial, fun _ h => by cases h⟩
      · dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
  | enterLease =>
    simp only [arenaStepFn] at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
  | exitLease =>
    simp only [arenaStepFn] at heq; split at heq <;> (dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩)
  | returnHandle h =>
    simp only [arenaStepFn] at heq
    split at heq
    · dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩
    · split at heq <;> (dsimp only at heq; subst heq; exact ⟨hcap, hcur, hgen, hpd, hhs⟩)

theorem arena_star_preserves_wf {s0 s : ArenaState} (h0 : ArenaWF s0) (ht : Star ArenaStep s0 s) :
    ArenaWF s :=
  Star.preserve arena_step_preserves_wf h0 ht

theorem arena_new_alloc_disjoint_from_live (st : ArenaState) (hwf : ArenaWF st)
    (bytes : Nat) (isLocal : Bool) (h_new : ArenaHandle)
    (hok : (arenaStepFn st (.alloc bytes isLocal)).2 = .okAlloc h_new)
    (h_old : ArenaHandle) (hmem : h_old ∈ st.handles) :
    h_old.base + h_old.size ≤ h_new.base := by
  simp only [arenaStepFn] at hok
  split at hok
  · split at hok
    · dsimp only at hok; injection hok with hEq; subst hEq
      have hr := hwf.2.2.2.2 h_old hmem
      have hge := physAlign64_ge st.base st.cursor
      change h_old.base + h_old.size ≤ physAlign64 st.base st.cursor
      omega
    · cases hok
  · cases hok

theorem arena_star_gen_monotone {s0 s : ArenaState} (ht : Star ArenaStep s0 s) :
    s0.gen ≤ s.gen := by
  induction ht with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨op, heq⟩
    cases op with
    | alloc _ _ =>
      simp only [arenaStepFn] at heq
      split at heq
      · split at heq <;> (dsimp only at heq; subst heq; exact ih)
      · dsimp only at heq; subst heq; exact ih
    | access _ =>
      simp only [arenaStepFn] at heq
      split at heq <;> (dsimp only at heq; subst heq; exact ih)
    | reset =>
      simp only [arenaStepFn] at heq
      split at heq
      · dsimp only at heq; subst heq; exact ih
      · split at heq
        · dsimp only at heq; subst heq; exact Nat.le_trans ih (Nat.le_succ _)
        · dsimp only at heq; subst heq; exact ih
    | enterLease => simp only [arenaStepFn] at heq; subst heq; exact ih
    | exitLease => simp only [arenaStepFn] at heq; split at heq <;> (dsimp only at heq; subst heq; exact ih)
    | returnHandle _ =>
      simp only [arenaStepFn] at heq
      split at heq
      · dsimp only at heq; subst heq; exact ih
      · split at heq <;> (dsimp only at heq; subst heq; exact ih)

theorem arena_star_zero_uaf_after_reset {s0 s1 s2 : ArenaState} (h : ArenaHandle)
    (hgen : h.gen = s0.gen) (hlease : s0.leaseDepth = 0) (hglt : s0.gen < U64_LIMIT)
    (hreset : (arenaStepFn s0 .reset).1 = s1)
    (htrace : Star ArenaStep s1 s2) :
    (arenaStepFn s2 (.access h)).2 ≠ .okAccess := by
  have hs1gen : s1.gen = s0.gen + 1 := by
    simp [arenaStepFn, hlease, hglt] at hreset; rw [← hreset]
  have hmono := arena_star_gen_monotone htrace
  have hlt : h.gen < s2.gen := by omega
  simp only [arenaStepFn]
  have hne : (h.gen == s2.gen) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
  simp [hne]

theorem arena_leased_reset_impossible (st : ArenaState) (hl : st.leaseDepth > 0) :
    (arenaStepFn st .reset).2 ≠ .okReset := by
  simp only [arenaStepFn]
  have hne : (st.leaseDepth != 0) = true := bne_iff_ne.mpr (Nat.ne_of_gt hl)
  simp [hne]

theorem arena_cap_overflow_impossible (st : ArenaState) (bytes : Nat) (isLocal : Bool)
    (hov : st.cap < physAlign64 st.base st.cursor + bytes) :
    ∀ h, (arenaStepFn st (.alloc bytes isLocal)).2 ≠ .okAlloc h := by
  intro h; simp only [arenaStepFn]
  split
  · have hnot : ¬ (physAlign64 st.base st.cursor + bytes ≤ st.cap) := Nat.not_le_of_gt hov
    simp [hnot]
  · simp

theorem arena_local_escape_impossible (st : ArenaState) (h : ArenaHandle) (hloc : h.isLocal = true) :
    (arenaStepFn st (.returnHandle h)).2 ≠ .okReturn := by
  simp [arenaStepFn, hloc]

-- ============================================================================
-- Machine 3: Dynamic `ProvLeaseMachine` (DERIVES `ownedDisj` over `Star`! `F31`, `F40`)
-- ============================================================================

structure SliceRange where
  id       : Nat
  root     : Nat
  base     : Nat
  len      : Nat
  elemSize : Nat
  isExtern : Bool
  deriving DecidableEq, Repr

def SliceRange.byteEnd (r : SliceRange) : Nat := r.base + r.len * r.elemSize

def RangesDisjoint (a b : SliceRange) : Prop :=
  a.byteEnd ≤ b.base ∨ b.byteEnd ≤ a.base

def checkRangesDisjoint (a b : SliceRange) : Bool :=
  decide (a.byteEnd ≤ b.base) || decide (b.byteEnd ≤ a.base)

theorem checkRangesDisjoint_sound (a b : SliceRange) (h : checkRangesDisjoint a b = true) :
    RangesDisjoint a b := by
  simp only [checkRangesDisjoint, Bool.or_eq_true, decide_eq_true_eq] at h; exact h

structure ProvLeaseState where
  nextId       : Nat
  nextBase     : Nat
  ranges       : List SliceRange
  checkedPairs : List (Nat × Nat)
  leaseStack   : List Nat
  deriving DecidableEq, Repr

def findRange (rs : List SliceRange) (id : Nat) : Option SliceRange :=
  rs.find? (fun r => r.id == id)

def isPairChecked (pairs : List (Nat × Nat)) (i j : Nat) : Bool :=
  pairs.any (fun p => (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i))

inductive ProvLeaseOp where
  | allocOwned (len elemSize : Nat)
  | externRet (base len elemSize : Nat)
  | disjointCheck (i j : Nat)
  | inoutCall (i j : Nat) (isExternCallee : Bool)
  | rebind (i : Nat) (newBase len elemSize : Nat)
  | leaseEnter (target : Nat)
  | leaseExit (target : Nat)
  deriving DecidableEq, Repr

inductive ProvLeaseOutcome where
  | okAllocated (id : Nat)
  | okDisjointCertified
  | errOverlapTrap
  | okCallAccepted
  | errAliasRejected
  | okRebound
  | okLeasePushed
  | okLeasePopped
  | errLeaseUnbalanced
  deriving DecidableEq, Repr

def provLeaseStepFn (st : ProvLeaseState) : ProvLeaseOp → ProvLeaseState × ProvLeaseOutcome
  | .allocOwned len elemSize =>
      let bytes := len * elemSize
      -- Turn-3 P1: Reject owned allocation exceeding 64-bit address limit (no unbounded `nextBase`!)
      if st.nextBase + bytes ≤ U64_LIMIT then
        let r : SliceRange := ⟨st.nextId, st.nextId, st.nextBase, len, elemSize, false⟩
        ({ st with nextId := st.nextId + 1, nextBase := st.nextBase + bytes, ranges := r :: st.ranges }, .okAllocated r.id)
      else (st, .errOverlapTrap)
  | .externRet base len elemSize =>
      -- Turn-4 P1: Enforce 64-bit endpoint overflow check matching `lower_x86.rs:1869-1872`!
      if base + len * elemSize ≤ U64_LIMIT then
        let r : SliceRange := ⟨st.nextId, 0, base, len, elemSize, true⟩
        ({ st with nextId := st.nextId + 1, ranges := r :: st.ranges }, .okAllocated r.id)
      else (st, .errOverlapTrap)
  | .disjointCheck i j =>
      match findRange st.ranges i, findRange st.ranges j with
      | some ri, some rj =>
          if checkRangesDisjoint ri rj then
            ({ st with checkedPairs := (i, j) :: st.checkedPairs }, .okDisjointCertified)
          else (st, .errOverlapTrap)
      | _, _ => (st, .errOverlapTrap)
  | .inoutCall i j _ =>
      match findRange st.ranges i, findRange st.ranges j with
      | some ri, some rj =>
          if i == j then (st, .errAliasRejected)
          else if (!ri.isExtern && !rj.isExtern && ri.root != rj.root) || isPairChecked st.checkedPairs i j then
            (st, .okCallAccepted)
          else (st, .errAliasRejected)
      | _, _ => (st, .errAliasRejected)
  | .rebind i newBase len elemSize =>
      -- R3-3 / R3-11 / Turn-4 P1: Reject unknown, leased, OR U64-overflowing handles!
      if i < st.nextId && !st.leaseStack.contains i && newBase + len * elemSize ≤ U64_LIMIT then
        let r : SliceRange := ⟨i, 0, newBase, len, elemSize, true⟩
        let cleaned := st.checkedPairs.filter (fun p => p.1 != i && p.2 != i)
        let nr := r :: st.ranges.filter (fun x => x.id != i)
        ({ st with ranges := nr, checkedPairs := cleaned }, .okRebound)
      else (st, .errAliasRejected)
  | .leaseEnter t =>
      -- R3-3 / R3-11: Target handle `t` MUST exist in `st.ranges` before entering lease!
      if (findRange st.ranges t).isSome then
        ({ st with leaseStack := t :: st.leaseStack }, .okLeasePushed)
      else (st, .errAliasRejected)
  | .leaseExit t =>
      match st.leaseStack with
      | top :: rest => if top == t then ({ st with leaseStack := rest }, .okLeasePopped) else (st, .errLeaseUnbalanced)
      | [] => (st, .errLeaseUnbalanced)

def ProvLeaseStep (s1 s2 : ProvLeaseState) : Prop :=
  ∃ op, (provLeaseStepFn s1 op).1 = s2

def ProvLeaseWF (st : ProvLeaseState) : Prop :=
  (∀ r ∈ st.ranges, r.id < st.nextId ∧ r.byteEnd ≤ U64_LIMIT ∧ (r.isExtern = false → r.byteEnd ≤ st.nextBase)) ∧
  (∀ ri rj, ri ∈ st.ranges → rj ∈ st.ranges → ri.isExtern = false → rj.isExtern = false →
    ri.root ≠ rj.root → RangesDisjoint ri rj) ∧
  (∀ p ∈ st.checkedPairs, p.1 < st.nextId ∧ p.2 < st.nextId ∧
    ∀ ri rj, findRange st.ranges p.1 = some ri → findRange st.ranges p.2 = some rj →
      RangesDisjoint ri rj)

def provLeaseInit : ProvLeaseState := ⟨0, 0, [], [], []⟩

theorem prov_init_wf : ProvLeaseWF provLeaseInit :=
  ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h)⟩

private theorem findRange_mem {rs : List SliceRange} {id : Nat} {r : SliceRange}
    (h : findRange rs id = some r) : r ∈ rs ∧ r.id = id := by
  unfold findRange at h
  have hpred : (r.id == id) = true := List.find?_some (p := fun (x : SliceRange) => x.id == id) h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hpred⟩

private theorem findRange_cons_ne {r0 : SliceRange} {rs : List SliceRange} {id : Nat}
    (hne : r0.id ≠ id) : findRange (r0 :: rs) id = findRange rs id := by
  simp [findRange, beq_false_of_ne hne]

private theorem findRange_filter_ne {rs : List SliceRange} {i k : Nat} (hne : k ≠ i) :
    findRange (rs.filter (fun x => x.id != i)) k = findRange rs k := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold findRange at ih ⊢
    simp only [List.filter_cons]
    by_cases hri : r.id = i
    · have h1 : (r.id != i) = false := by simp [hri]
      have h2 : (r.id == k) = false := beq_false_of_ne (by omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.find?_cons, h2]
      exact ih
    · have h1 : (r.id != i) = true := bne_iff_ne.mpr hri
      simp only [h1, ↓reduceIte, List.find?_cons]
      cases (r.id == k)
      · exact ih
      · rfl

theorem prov_step_preserves_wf (s1 s2 : ProvLeaseState) (hwf : ProvLeaseWF s1)
    (hs : ProvLeaseStep s1 s2) : ProvLeaseWF s2 := by
  rcases hs with ⟨op, heq⟩
  rcases hwf with ⟨hbounds, howned, hchk⟩
  cases op with
  | allocOwned len elemSize =>
    simp only [provLeaseStepFn] at heq
    split at heq
    · rename_i hov
      dsimp only at heq; subst heq
      refine ⟨?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨Nat.lt_succ_self _, hov, fun _ => Nat.le_refl _⟩
        · have hb := hbounds r hrest
          exact ⟨Nat.lt_succ_of_lt hb.1, hb.2.1, fun hex => Nat.le_trans (hb.2.2 hex) (Nat.le_add_right _ _)⟩
      · intro ri rj hi hj hei hej hroot
        simp only [List.mem_cons] at hi hj
        rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
        · exact False.elim (hroot rfl)
        · exact Or.inr ((hbounds rj hj').2.2 hej)
        · exact Or.inl ((hbounds ri hi').2.2 hei)
        · exact howned ri rj hi' hj' hei hej hroot
      · intro p hp
        have hp' := hchk p hp
        refine ⟨Nat.lt_succ_of_lt hp'.1, Nat.lt_succ_of_lt hp'.2.1, fun ri rj hfi hfj => ?_⟩
        have hne1 : s1.nextId ≠ p.1 := Nat.ne_of_gt hp'.1
        have hne2 : s1.nextId ≠ p.2 := Nat.ne_of_gt hp'.2.1
        rw [findRange_cons_ne hne1] at hfi
        rw [findRange_cons_ne hne2] at hfj
        exact hp'.2.2 ri rj hfi hfj
    · dsimp only at heq; subst heq
      exact ⟨hbounds, howned, hchk⟩
  | externRet base len elemSize =>
    simp only [provLeaseStepFn] at heq
    split at heq
    · rename_i hov
      dsimp only at heq; subst heq
      refine ⟨?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons] at hr
        rcases hr with rfl | hrest
        · exact ⟨Nat.lt_succ_self _, hov, fun h => by cases h⟩
        · have hb := hbounds r hrest; exact ⟨Nat.lt_succ_of_lt hb.1, hb.2.1, hb.2.2⟩
      · intro ri rj hi hj hei hej hroot; simp only [List.mem_cons] at hi hj
        rcases hi with rfl | hi' <;> rcases hj with rfl | hj'
        · cases hei
        · cases hei
        · cases hej
        · exact howned ri rj hi' hj' hei hej hroot
      · intro p hp
        have hp' := hchk p hp
        refine ⟨Nat.lt_succ_of_lt hp'.1, Nat.lt_succ_of_lt hp'.2.1, fun ri rj hfi hfj => ?_⟩
        rw [findRange_cons_ne (Nat.ne_of_gt hp'.1)] at hfi
        rw [findRange_cons_ne (Nat.ne_of_gt hp'.2.1)] at hfj
        exact hp'.2.2 ri rj hfi hfj
    · dsimp only at heq; subst heq
      exact ⟨hbounds, howned, hchk⟩
  | disjointCheck i j =>
    simp only [provLeaseStepFn] at heq
    cases hfi : findRange s1.ranges i with
    | none => simp [hfi] at heq; subst heq; exact ⟨hbounds, howned, hchk⟩
    | some ri0 =>
      cases hfj : findRange s1.ranges j with
      | none => simp [hfi, hfj] at heq; subst heq; exact ⟨hbounds, howned, hchk⟩
      | some rj0 =>
        simp only [hfi, hfj] at heq
        split at heq
        · rename_i hok
          subst heq
          refine ⟨hbounds, howned, ?_⟩
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hrest
          · have hi_mem := findRange_mem hfi
            have hj_mem := findRange_mem hfj
            refine ⟨hi_mem.2 ▸ (hbounds ri0 hi_mem.1).1, hj_mem.2 ▸ (hbounds rj0 hj_mem.1).1, ?_⟩
            intro ri rj h1 h2
            rw [hfi] at h1; injection h1 with h1e; subst h1e
            rw [hfj] at h2; injection h2 with h2e; subst h2e
            exact checkRangesDisjoint_sound _ _ hok
          · exact hchk p hrest
        · subst heq; exact ⟨hbounds, howned, hchk⟩
  | inoutCall i j ex =>
    simp only [provLeaseStepFn] at heq
    cases hfi : findRange s1.ranges i <;> cases hfj : findRange s1.ranges j <;> simp [hfi, hfj] at heq
    · subst heq; exact ⟨hbounds, howned, hchk⟩
    · subst heq; exact ⟨hbounds, howned, hchk⟩
    · subst heq; exact ⟨hbounds, howned, hchk⟩
    · split at heq
      · subst heq; exact ⟨hbounds, howned, hchk⟩
      · split at heq <;> (subst heq; exact ⟨hbounds, howned, hchk⟩)
  | rebind i nb len es =>
    simp only [provLeaseStepFn] at heq
    split at heq
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hilt := hcond.1.1
      have hov := hcond.2
      subst heq
      refine ⟨?_, ?_, ?_⟩
      · intro r hr; simp only [List.mem_cons, List.mem_filter] at hr
        rcases hr with rfl | ⟨hmem, _⟩
        · exact ⟨hilt, hov, fun h => by cases h⟩
        · exact hbounds r hmem
      · intro ri rj hi hj hei hej hroot
        simp only [List.mem_cons, List.mem_filter] at hi hj
        rcases hi with rfl | ⟨hi', _⟩ <;> rcases hj with rfl | ⟨hj', _⟩
        · cases hei
        · cases hei
        · cases hej
        · exact howned ri rj hi' hj' hei hej hroot
      · intro p hp
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
        rcases hp with ⟨hmem, hp1ne, hp2ne⟩
        have hp' := hchk p hmem
        refine ⟨hp'.1, hp'.2.1, fun ri rj hfi hfj => ?_⟩
        rw [findRange_cons_ne (Ne.symm hp1ne), findRange_filter_ne hp1ne] at hfi
        rw [findRange_cons_ne (Ne.symm hp2ne), findRange_filter_ne hp2ne] at hfj
        exact hp'.2.2 ri rj hfi hfj
    · subst heq; exact ⟨hbounds, howned, hchk⟩
  | leaseEnter t =>
    simp only [provLeaseStepFn] at heq
    split at heq <;> (subst heq; exact ⟨hbounds, howned, hchk⟩)
  | leaseExit t =>
    simp only [provLeaseStepFn] at heq
    cases hst : s1.leaseStack with
    | nil => simp [hst] at heq; subst heq; exact ⟨hbounds, howned, hchk⟩
    | cons top rest =>
      simp only [hst] at heq; split at heq <;> (subst heq; exact ⟨hbounds, howned, hchk⟩)

/-- **ProvLease Multi-Hop Theorem (`F31`, `F40`)**: From EMPTY initial state `provLeaseInit`,
    after ANY arbitrary multi-hop `Star ProvLeaseStep` trace (`allocOwned`, `externRet`, `disjointCheck`,
    `rebind`, `leaseEnter`/`leaseExit`, `inoutCall`), EVERY accepted `inout` call operates on
    PROVEN non-overlapping byte ranges (DERIVED, never assumed)! -/
theorem prov_star_inout_call_always_disjoint {s : ProvLeaseState}
    (ht : Star ProvLeaseStep provLeaseInit s) (i j : Nat) (isExt : Bool) (ri rj : SliceRange)
    (hfi : findRange s.ranges i = some ri) (hfj : findRange s.ranges j = some rj)
    (hok : (provLeaseStepFn s (.inoutCall i j isExt)).2 = .okCallAccepted) :
    RangesDisjoint ri rj := by
  have hwf := Star.preserve prov_step_preserves_wf prov_init_wf ht
  rcases hwf with ⟨_, howned, hchk⟩
  simp only [provLeaseStepFn, hfi, hfj] at hok
  split at hok
  · cases hok
  · split at hok
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
      rcases hcond with ⟨⟨hei, hej⟩, hroot⟩ | hpc
      · exact howned ri rj (findRange_mem hfi).1 (findRange_mem hfj).1 hei hej hroot
      · simp only [isPairChecked, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpc
        rcases hpc with ⟨p, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hchk p hmem).2.2 ri rj hfi hfj
        · have hd := (hchk p hmem).2.2 rj ri hfj hfi
          rcases hd with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
    · cases hok

theorem prov_duplicate_inout_impossible (st : ProvLeaseState) (i : Nat) (isExt : Bool) :
    (provLeaseStepFn st (.inoutCall i i isExt)).2 ≠ .okCallAccepted := by
  simp only [provLeaseStepFn]
  cases findRange st.ranges i <;> simp

theorem prov_extern_unchecked_impossible (st : ProvLeaseState) (i j : Nat) (isExt : Bool) (ri rj : SliceRange)
    (hfi : findRange st.ranges i = some ri) (hfj : findRange st.ranges j = some rj)
    (hex : ri.isExtern = true) (hnoch : isPairChecked st.checkedPairs i j = false) :
    (provLeaseStepFn st (.inoutCall i j isExt)).2 ≠ .okCallAccepted := by
  simp only [provLeaseStepFn, hfi, hfj]
  split
  · simp
  · simp [hex, hnoch]

theorem prov_lease_underflow_impossible (st : ProvLeaseState) (t : Nat) (hempty : st.leaseStack = []) :
    (provLeaseStepFn st (.leaseExit t)).2 ≠ .okLeasePopped := by
  simp [provLeaseStepFn, hempty]

/-- **Turn-3 & Turn-4 P1 Acceptance Criteria**: Owned, `externRet`, and `rebind` U64 endpoint overflows
    (including `allocOwned (2^63) 8` AND `externRet(UINT64_MAX, 2, 1)`) are ALL explicitly rejected! -/
theorem prov_alloc_u64_overflow_rejected :
    (provLeaseStepFn provLeaseInit (.allocOwned (2^63) 8)).2 = .errOverlapTrap ∧
    (provLeaseStepFn provLeaseInit (.externRet U64_LIMIT 2 1)).2 = .errOverlapTrap := by
  decide

-- ============================================================================
-- Machine 4: `DbmMachine` — Strict-Improvement Checked Closure (`F06`, `F41`)
-- ============================================================================

def MAX_DBM_BOUND : Int := 1267650600228229401496703205376 -- 2^100

structure DbmEdge where
  src : Nat
  dst : Nat
  c   : Int
  deriving DecidableEq, Repr

def DbmEdge.holds (ρ : Nat → Int) (e : DbmEdge) : Prop := ρ e.src - ρ e.dst ≤ e.c

def checkedAddBound (c1 c2 : Int) : Option Int :=
  let s := c1 + c2
  if -MAX_DBM_BOUND ≤ s ∧ s ≤ MAX_DBM_BOUND then some s else none

def bestEdge (edges : List DbmEdge) (u v : Nat) : Option Int :=
  edges.foldl (fun acc e =>
    if e.src == u && e.dst == v then
      match acc with | none => some e.c | some old => some (min old e.c)
    else acc) none

structure DbmState where
  edges    : List DbmEdge
  negCycle : Bool
  rounds   : Nat
  deriving DecidableEq, Repr

inductive DbmOp where
  | relaxStrict (a k b : Nat) (c1 c2 : Int)
  | checkNegCycle (a : Nat) (c : Int)
  | query (a b : Nat) (limit : Int)
  deriving DecidableEq, Repr

inductive DbmOutcome where
  | okRelaxed
  | errNoImprovementOrOverflow
  | okNegCycleFlagged
  | errNoNegCycle
  | okEntailed
  | errNotEntailedOrInconsistent
  deriving DecidableEq, Repr

/-- **R3-7 / F10 Executable All-Node Super-Source DBM Decision Procedure** (wired directly into `dbmStepFn`!). -/
inductive DbmVerdict where
  | entailed
  | notEntailed
  | inconsistent
  | unknownOverflow
  deriving DecidableEq, Repr

private def insertUnique (ns : List Nat) (x : Nat) : List Nat :=
  if ns.contains x then ns else x :: ns

def dbmNodes (edges : List DbmEdge) (a b : Nat) : List Nat :=
  edges.foldl (fun acc e => insertUnique (insertUnique acc e.src) e.dst) (insertUnique [a] b)

private def lookupDist (ds : List (Nat × Int)) (u : Nat) : Option Int :=
  (ds.find? (fun p => p.1 == u)).map Prod.snd

private def setDist (ds : List (Nat × Int)) (u : Nat) (d : Int) : List (Nat × Int) :=
  (u, d) :: ds.filter (fun p => p.1 != u)

private def relaxEdgeStep (acc : Option (List (Nat × Int) × Bool)) (e : DbmEdge) :
    Option (List (Nat × Int) × Bool) :=
  match acc with
  | none => none
  | some (cur, changed) =>
      match lookupDist cur e.dst with
      | none => some (cur, changed)
      | some dDst =>
          match checkedAddBound dDst e.c with
          | none => none
          | some cand =>
              match lookupDist cur e.src with
              | none => some (setDist cur e.src cand, true)
              | some dSrc =>
                  if cand < dSrc then some (setDist cur e.src cand, true)
                  else some (cur, changed)

private def relaxOnceAll (edges : List DbmEdge) (ds : List (Nat × Int)) : Option (List (Nat × Int) × Bool) :=
  edges.foldl relaxEdgeStep (some (ds, false))

private def relaxN : Nat → List DbmEdge → List (Nat × Int) → Option (List (Nat × Int))
  | 0, _, ds => some ds
  | n + 1, edges, ds =>
      match relaxOnceAll edges ds with
      | none => none
      | some (ds', false) => some ds'
      | some (ds', true) => relaxN n edges ds'

def inDbmBound (x : Int) : Bool :=
  decide (-MAX_DBM_BOUND ≤ x) && decide (x ≤ MAX_DBM_BOUND)

/-- Unified distinct-node budget matching `prover.rs` AND `kernel.rs` (`F10 / Turn-5`). -/
def MAX_DBM_NODES : Nat := 128

/-- Full all-node super-source DBM query decision procedure matching `prover.rs` & `kernel.rs` (`R3-7 / F10 / Turn-5`).
    Checks input-domain bounds (`inDbmBound limit`, all edge bounds, AND distinct node budget `≤ 128`)
    before running super-source fixpoint + backward single-source query! -/
def dbmDecideQuery (edges : List DbmEdge) (a b : Nat) (limit : Int) : DbmVerdict :=
  if !inDbmBound limit || !edges.all (fun e => inDbmBound e.c) then .unknownOverflow
  else
    let nodes := dbmNodes edges a b
    if nodes.length > MAX_DBM_NODES then .unknownOverflow
    else
      let superInit := nodes.map (fun u => (u, (0 : Int)))
      match relaxN nodes.length edges superInit with
      | none => .unknownOverflow
      | some dsSuper =>
          match relaxOnceAll edges dsSuper with
          | none => .unknownOverflow
          | some (_, true) => .inconsistent
          | some (_, false) =>
              if a == b then
                if 0 ≤ limit then .entailed else .notEntailed
              else
                match relaxN nodes.length edges [(b, (0 : Int))] with
                | none => .unknownOverflow
                | some dsQuery =>
                    match lookupDist dsQuery a with
                    | some best => if best ≤ limit then .entailed else .notEntailed
                    | none => .notEntailed

/-- **F10 Soundness of `dbmDecideQuery`**: Whenever `dbmDecideQuery` returns `.entailed` on
    ANY arbitrary edge list `edges`, EVERY satisfying assignment `ρ` satisfies `ρ a - ρ b ≤ limit`! -/
private def QueryDistValid (ρ : Nat → Int) (b : Nat) (ds : List (Nat × Int)) : Prop :=
  ∀ u d, lookupDist ds u = some d → ρ u - ρ b ≤ d

private theorem find?_filter_ne (ds : List (Nat × Int)) (u x : Nat) (hne : x ≠ u) :
    (ds.filter (fun p => p.1 != u)).find? (fun p => p.1 == x) = ds.find? (fun p => p.1 == x) := by
  induction ds with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hp : p.1 = u
    · have h1 : (p.1 != u) = false := by simp [hp]
      have h2 : (p.1 == x) = false := beq_false_of_ne (by omega)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.find?_cons, h2]
      exact ih
    · have h1 : (p.1 != u) = true := bne_iff_ne.mpr hp
      simp only [h1, ↓reduceIte, List.find?_cons]
      cases (p.1 == x)
      · exact ih
      · rfl

private theorem lookupDist_setDist (ds : List (Nat × Int)) (u : Nat) (d : Int) (x : Nat) :
    lookupDist (setDist ds u d) x = if x = u then some d else lookupDist ds x := by
  unfold lookupDist setDist
  by_cases hxu : x = u
  · subst hxu; simp
  · have hne : (u == x) = false := beq_false_of_ne (Ne.symm hxu)
    simp [hxu, hne, find?_filter_ne ds u x hxu]

private theorem setDist_preserves_queryValid {ρ : Nat → Int} {b : Nat} {ds : List (Nat × Int)}
    (hv : QueryDistValid ρ b ds) {u : Nat} {d : Int} (hd : ρ u - ρ b ≤ d) :
    QueryDistValid ρ b (setDist ds u d) := by
  intro x dx hlook
  rw [lookupDist_setDist] at hlook
  split at hlook
  · rename_i hxu; subst hxu; injection hlook with hEq; subst hEq; exact hd
  · exact hv x dx hlook

private theorem relaxFold_preserves_queryValid {ρ : Nat → Int} {b : Nat}
    (es : List DbmEdge) (hes : ∀ e ∈ es, e.holds ρ)
    (init : Option (List (Nat × Int) × Bool))
    (hinit : ∀ ds ch, init = some (ds, ch) → QueryDistValid ρ b ds)
    {ds' : List (Nat × Int)} {ch' : Bool}
    (hres : es.foldl (fun acc e =>
      match acc with
      | none => none
      | some (cur, changed) =>
          match lookupDist cur e.dst with
          | none => some (cur, changed)
          | some dDst =>
              match checkedAddBound dDst e.c with
              | none => none
              | some cand =>
                  match lookupDist cur e.src with
                  | none => some (setDist cur e.src cand, true)
                  | some dSrc =>
                      if cand < dSrc then some (setDist cur e.src cand, true)
                      else some (cur, changed)) init = some (ds', ch')) :
    QueryDistValid ρ b ds' := by
  induction es generalizing init with
  | nil => exact hinit ds' ch' hres
  | cons e rest ih =>
    simp only [List.foldl_cons] at hres
    apply ih (fun e' hm => hes e' (List.mem_cons_of_mem e hm)) _ _ hres
    intro ds1 ch1 hstep
    cases init with
    | none => cases hstep
    | some p =>
      rcases p with ⟨cur, changed⟩
      have hcur := hinit cur changed rfl
      cases hdst : lookupDist cur e.dst with
      | none =>
        simp only [hdst] at hstep; injection hstep with hEq
        have := congrArg Prod.fst hEq; subst this; exact hcur
      | some dDst =>
        simp only [hdst] at hstep
        cases hadd : checkedAddBound dDst e.c with
        | none => simp [hadd] at hstep
        | some cand =>
          have hsum : cand = dDst + e.c := by
            simp only [checkedAddBound] at hadd
            split at hadd
            · injection hadd with hEq; exact hEq.symm
            · cases hadd
          have he := hes e (List.mem_cons_self ..)
          have hdst_b := hcur e.dst dDst hdst
          have hcand : ρ e.src - ρ b ≤ cand := by
            simp only [DbmEdge.holds] at he; omega
          simp only [hadd] at hstep
          cases hsrc : lookupDist cur e.src with
          | none =>
            simp only [hsrc] at hstep; injection hstep with hEq
            have := congrArg Prod.fst hEq; subst this
            exact setDist_preserves_queryValid hcur hcand
          | some dSrc =>
            simp only [hsrc] at hstep
            split at hstep
            · injection hstep with hEq
              have := congrArg Prod.fst hEq; subst this
              exact setDist_preserves_queryValid hcur hcand
            · injection hstep with hEq
              have := congrArg Prod.fst hEq; subst this
              exact hcur

private theorem relaxN_preserves_queryValid {ρ : Nat → Int} {b : Nat}
    (n : Nat) (edges : List DbmEdge) (hes : ∀ e ∈ edges, e.holds ρ)
    (ds ds' : List (Nat × Int)) (hv : QueryDistValid ρ b ds)
    (hres : relaxN n edges ds = some ds') : QueryDistValid ρ b ds' := by
  induction n generalizing ds with
  | zero => simp only [relaxN] at hres; injection hres with hEq; subst hEq; exact hv
  | succ k ih =>
    simp only [relaxN] at hres
    cases hro : relaxOnceAll edges ds with
    | none => simp [hro] at hres
    | some p =>
      rcases p with ⟨ds1, ch⟩
      have hv1 := relaxFold_preserves_queryValid edges hes (some (ds, false))
        (fun d _ h => by injection h with hEq; have := congrArg Prod.fst hEq; subst this; exact hv) hro
      cases ch
      · simp only [hro] at hres; injection hres with hEq; subst hEq; exact hv1
      · simp only [hro] at hres; exact ih ds1 hv1 hres

private theorem mem_insertUnique {ns : List Nat} {x y : Nat} :
    y ∈ insertUnique ns x ↔ y = x ∨ y ∈ ns := by
  unfold insertUnique
  split
  · rename_i hc
    have hmem := List.contains_iff_mem.mp hc
    constructor
    · intro hy; exact Or.inr hy
    · intro h; rcases h with rfl | hy <;> assumption
  · simp [List.mem_cons]

private theorem dbmNodes_fold_mem (es : List DbmEdge) (init : List Nat) :
    (∀ u ∈ init, u ∈ es.foldl (fun acc e => insertUnique (insertUnique acc e.src) e.dst) init) ∧
    (∀ e ∈ es, e.src ∈ es.foldl (fun acc e => insertUnique (insertUnique acc e.src) e.dst) init ∧
               e.dst ∈ es.foldl (fun acc e => insertUnique (insertUnique acc e.src) e.dst) init) := by
  induction es generalizing init with
  | nil => exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | cons e rest ih =>
    simp only [List.foldl_cons]
    have hrec := ih (insertUnique (insertUnique init e.src) e.dst)
    constructor
    · intro u hu
      exact hrec.1 u (mem_insertUnique.mpr (Or.inr (mem_insertUnique.mpr (Or.inr hu))))
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact ⟨hrec.1 x.src (mem_insertUnique.mpr (Or.inr (mem_insertUnique.mpr (Or.inl rfl)))),
               hrec.1 x.dst (mem_insertUnique.mpr (Or.inl rfl))⟩
      · exact hrec.2 x hrest

private theorem lookupDist_map_zero_isSome {ns : List Nat} {u : Nat} (hu : u ∈ ns) :
    (lookupDist (ns.map (fun v => (v, (0 : Int)))) u).isSome = true := by
  induction ns with
  | nil => cases hu
  | cons a rest ih =>
    simp only [List.mem_cons] at hu
    simp only [List.map_cons, lookupDist, List.find?_cons]
    by_cases h : a = u
    · subst h; simp
    · have hne : (a == u) = false := beq_false_of_ne h
      simp only [hne]
      rcases hu with rfl | hrest
      · exact absurd rfl h
      · exact ih hrest

private theorem lookupDist_setDist_isSome (ds : List (Nat × Int)) (k u : Nat) (d : Int)
    (h : (lookupDist ds u).isSome = true) :
    (lookupDist (setDist ds k d) u).isSome = true := by
  rw [lookupDist_setDist]
  by_cases hEq : u = k
  · simp [hEq]
  · simp [hEq, h]

private theorem relaxFold_none_eq_none (es : List DbmEdge) :
    es.foldl relaxEdgeStep none = none := by
  induction es with | nil => rfl | cons _ _ ih => exact ih

private theorem relaxFold_preserves_dom (es : List DbmEdge)
    (acc : Option (List (Nat × Int) × Bool)) (ds' : List (Nat × Int)) (ch' : Bool)
    (u : Nat)
    (hu : ∀ ds ch, acc = some (ds, ch) → (lookupDist ds u).isSome = true)
    (hres : es.foldl relaxEdgeStep acc = some (ds', ch')) :
    (lookupDist ds' u).isSome = true := by
  induction es generalizing acc with
  | nil => exact hu ds' ch' hres
  | cons e rest ih =>
    simp only [List.foldl_cons] at hres
    cases acc with
    | none =>
      have hn : rest.foldl relaxEdgeStep none = none := relaxFold_none_eq_none rest
      rw [relaxEdgeStep] at hres; rw [hn] at hres; cases hres
    | some p =>
      rcases p with ⟨cur, changed⟩
      have hu_cur := hu cur changed rfl
      simp only [relaxEdgeStep] at hres
      cases hdst : lookupDist cur e.dst with
      | none =>
        simp only [hdst] at hres
        exact ih _ (fun d c h => by injection h with hEq; have := congrArg Prod.fst hEq; subst this; exact hu_cur) hres
      | some dDst =>
        simp only [hdst] at hres
        cases hadd : checkedAddBound dDst e.c with
        | none =>
          simp only [hadd] at hres
          rw [relaxFold_none_eq_none] at hres; cases hres
        | some cand =>
          simp only [hadd] at hres
          cases hsrc : lookupDist cur e.src with
          | none =>
            simp only [hsrc] at hres
            exact ih _ (fun d c h => by
              injection h with hEq; have := congrArg Prod.fst hEq; subst this
              exact lookupDist_setDist_isSome cur e.src u cand hu_cur) hres
          | some dSrc =>
            simp only [hsrc] at hres
            split at hres
            · exact ih _ (fun d c h => by
                injection h with hEq; have := congrArg Prod.fst hEq; subst this
                exact lookupDist_setDist_isSome cur e.src u cand hu_cur) hres
            · exact ih _ (fun d c h => by
                injection h with hEq; have := congrArg Prod.fst hEq; subst this; exact hu_cur) hres

private theorem relaxN_preserves_dom (n : Nat) (edges : List DbmEdge)
    (ds ds' : List (Nat × Int)) (u : Nat)
    (hu : (lookupDist ds u).isSome = true) (hres : relaxN n edges ds = some ds') :
    (lookupDist ds' u).isSome = true := by
  induction n generalizing ds with
  | zero => simp only [relaxN] at hres; injection hres with hEq; subst hEq; exact hu
  | succ k ih =>
    simp only [relaxN] at hres
    cases hro : relaxOnceAll edges ds with
    | none => simp [hro] at hres
    | some p =>
      rcases p with ⟨ds1, ch⟩
      have hu1 := relaxFold_preserves_dom edges (some (ds, false)) ds1 ch u
        (fun d _ h => by injection h with hEq; have := congrArg Prod.fst hEq; subst this; exact hu) hro
      cases ch
      · simp only [hro] at hres; injection hres with hEq; subst hEq; exact hu1
      · simp only [hro] at hres; exact ih ds1 hu1 hres

private theorem relaxFold_true_stays_true (es : List DbmEdge) (cur : List (Nat × Int))
    (ds' : List (Nat × Int)) :
    es.foldl relaxEdgeStep (some (cur, true)) ≠ some (ds', false) := by
  induction es generalizing cur with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, relaxEdgeStep]
    cases hdst : lookupDist cur e.dst with
    | none => simp only [hdst]; exact ih cur
    | some dDst =>
      simp only [hdst]
      cases hadd : checkedAddBound dDst e.c with
      | none => simp only [hadd, relaxFold_none_eq_none]; simp
      | some cand =>
        simp only [hadd]
        cases hsrc : lookupDist cur e.src with
        | none => simp only [hsrc]; exact ih (setDist cur e.src cand)
        | some dSrc =>
          simp only [hsrc]
          split
          · exact ih (setDist cur e.src cand)
          · exact ih cur

/-- **Turn-4 F10 Unconditional Satisfiability of Super-Source Fixpoint**:
    If `relaxOnceAll edges ds = some (_, false)` and every endpoint of `edges` is in `ds`,
    then `ρ(u) := (lookupDist ds u).getD 0` satisfies EVERY edge `e ∈ edges`! -/
private theorem relaxFold_false_satisfies_edges (es : List DbmEdge) (ds ds' : List (Nat × Int))
    (hdom : ∀ e ∈ es, (lookupDist ds e.src).isSome = true ∧ (lookupDist ds e.dst).isSome = true)
    (hres : es.foldl relaxEdgeStep (some (ds, false)) = some (ds', false)) :
    ∀ e ∈ es, e.holds (fun u => (lookupDist ds u).getD 0) := by
  induction es with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    simp only [List.foldl_cons, relaxEdgeStep] at hres
    have hd_e := hdom e (List.mem_cons_self ..)
    cases hdst : lookupDist ds e.dst with
    | none => rw [hdst] at hd_e; cases hd_e.2
    | some dDst =>
      simp only [hdst] at hres
      cases hadd : checkedAddBound dDst e.c with
      | none =>
        simp only [hadd] at hres
        rw [relaxFold_none_eq_none] at hres; cases hres
      | some cand =>
        simp only [hadd] at hres
        cases hsrc : lookupDist ds e.src with
        | none =>
          simp only [hsrc] at hres
          exact False.elim (relaxFold_true_stays_true rest (setDist ds e.src cand) ds' hres)
        | some dSrc =>
          simp only [hsrc] at hres
          split at hres
          · exact False.elim (relaxFold_true_stays_true rest (setDist ds e.src cand) ds' hres)
          · rename_i hnotlt
            have hcand : cand = dDst + e.c := by
              unfold checkedAddBound at hadd
              dsimp only at hadd
              split at hadd
              · injection hadd with hEq; exact hEq.symm
              · cases hadd
            have hrest := ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx)) hres
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · simp only [DbmEdge.holds, hsrc, hdst, Option.getD_some]; omega
            · exact hrest x hmem

/-- **Turn-4 F10 Unconditional Satisfiability**: Whenever `dbmDecideQuery edges a b limit = .entailed`,
    `edges` IS genuinely satisfiable (`∃ ρ, ∀ e ∈ edges, e.holds ρ`) — eliminating vacuous entailment! -/
theorem dbm_decide_entailed_has_sat (edges : List DbmEdge) (a b : Nat) (limit : Int)
    (hent : dbmDecideQuery edges a b limit = .entailed) :
    ∃ ρ : Nat → Int, ∀ e ∈ edges, e.holds ρ := by
  unfold dbmDecideQuery at hent
  dsimp only at hent
  split at hent
  · cases hent
  · split at hent
    · cases hent
    · split at hent
      · cases hent
      · rename_i dsSuper hsup
        split at hent
        · cases hent
        · cases hent
        · rename_i dsFix hfix
          have hnodes := (dbmNodes_fold_mem edges (insertUnique [a] b)).2
          have hdom : ∀ e ∈ edges, (lookupDist dsSuper e.src).isSome = true ∧ (lookupDist dsSuper e.dst).isSome = true := by
            intro e he
            have ⟨hsrc_in, hdst_in⟩ := hnodes e he
            exact ⟨relaxN_preserves_dom _ edges _ dsSuper e.src (lookupDist_map_zero_isSome hsrc_in) hsup,
                   relaxN_preserves_dom _ edges _ dsSuper e.dst (lookupDist_map_zero_isSome hdst_in) hsup⟩
          exact ⟨fun u => (lookupDist dsSuper u).getD 0, relaxFold_false_satisfies_edges edges dsSuper dsFix hdom hfix⟩

theorem dbm_decide_entailed_sound (edges : List DbmEdge) (a b : Nat) (limit : Int)
    (hent : dbmDecideQuery edges a b limit = .entailed)
    (ρ : Nat → Int) (hsat : ∀ e ∈ edges, e.holds ρ) :
    ρ a - ρ b ≤ limit := by
  unfold dbmDecideQuery at hent
  dsimp only at hent
  split at hent
  · cases hent
  · split at hent
    · cases hent
    · split at hent
      · cases hent
      · split at hent
        · cases hent
        · cases hent
        · split at hent
          · rename_i hab
            have hEq := beq_iff_eq.mp hab; subst hEq
            split at hent
            · rename_i hle; omega
            · cases hent
          · split at hent
            · cases hent
            · rename_i dsQuery hq
              have hinit : QueryDistValid ρ b [(b, 0)] := by
                intro u d hlook
                simp only [lookupDist, List.find?_cons] at hlook
                by_cases hub : b = u
                · subst hub; simp at hlook; subst hlook; omega
                · have hne : (b == u) = false := beq_false_of_ne hub
                  simp [hne] at hlook
              have hvq := relaxN_preserves_queryValid _ edges hsat [(b, 0)] dsQuery hinit hq
              split at hent
              · rename_i best hbest
                split at hent
                · rename_i hle
                  have hb := hvq a best hbest
                  omega
                · cases hent
              · cases hent

def dbmStepFn (st : DbmState) : DbmOp → DbmState × DbmOutcome
  | .relaxStrict a k b c1 c2 =>
      if st.edges.contains ⟨a, k, c1⟩ && st.edges.contains ⟨k, b, c2⟩ then
        match checkedAddBound c1 c2 with
        | some s =>
            let improves := match bestEdge st.edges a b with | none => true | some old => s < old
            if improves then
              ({ st with edges := ⟨a, b, s⟩ :: st.edges, rounds := st.rounds + 1 }, .okRelaxed)
            else (st, .errNoImprovementOrOverflow)
        | none => (st, .errNoImprovementOrOverflow)
      else (st, .errNoImprovementOrOverflow)
  | .checkNegCycle a c =>
      if st.edges.contains ⟨a, a, c⟩ && c < 0 then
        ({ st with negCycle := true }, .okNegCycleFlagged)
      else (st, .errNoNegCycle)
  | .query a b limit =>
      -- F10: Execute the full all-node super-source `dbmDecideQuery` decision procedure directly!
      if st.negCycle then (st, .errNotEntailedOrInconsistent)
      else match dbmDecideQuery st.edges a b limit with
      | .entailed => (st, .okEntailed)
      | _ => (st, .errNotEntailedOrInconsistent)

def DbmStep (s1 s2 : DbmState) : Prop :=
  ∃ op, (dbmStepFn s1 op).1 = s2

def DbmSoundFor (ρ : Nat → Int) (st : DbmState) : Prop :=
  (∀ e ∈ st.edges, e.holds ρ) ∧ st.negCycle = false

theorem dbm_step_preserves_sound (ρ : Nat → Int) (s1 s2 : DbmState)
    (h1 : DbmSoundFor ρ s1) (hstep : DbmStep s1 s2) : DbmSoundFor ρ s2 := by
  rcases hstep with ⟨op, heq⟩
  cases op with
  | relaxStrict a k b c1 c2 =>
    simp only [dbmStepFn] at heq
    split at heq
    · rename_i hboth
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hboth
      cases hadd : checkedAddBound c1 c2 with
      | none => simp [hadd] at heq; subst heq; exact h1
      | some s =>
        simp only [hadd] at heq
        have hsum : s = c1 + c2 := by
          simp only [checkedAddBound] at hadd
          split at hadd
          · injection hadd with hEq; exact hEq.symm
          · cases hadd
        cases hbe : bestEdge s1.edges a b with
        | none =>
          simp only [hbe, ↓reduceIte] at heq
          subst heq
          refine ⟨?_, h1.2⟩
          intro e hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · have p1 := h1.1 _ hboth.1
            have p2 := h1.1 _ hboth.2
            simp only [DbmEdge.holds] at p1 p2 ⊢
            omega
          · exact h1.1 e hrest
        | some old =>
          simp only [hbe] at heq
          split at heq
          · dsimp only at heq; subst heq
            refine ⟨?_, h1.2⟩
            intro e hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · have p1 := h1.1 _ hboth.1
              have p2 := h1.1 _ hboth.2
              simp only [DbmEdge.holds] at p1 p2 ⊢
              omega
            · exact h1.1 e hrest
          · dsimp only at heq; subst heq; exact h1
    · subst heq; exact h1
  | checkNegCycle a c =>
    simp only [dbmStepFn] at heq
    split at heq
    · rename_i hcond
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hcond
      have p := h1.1 _ hcond.1
      simp only [DbmEdge.holds] at p
      omega
    · subst heq; exact h1
  | query a b limit =>
    simp only [dbmStepFn] at heq
    split at heq
    · subst heq; exact h1
    · cases hdec : dbmDecideQuery s1.edges a b limit <;> (simp [hdec] at heq; subst heq; exact h1)

theorem dbm_star_closure_sound (ρ : Nat → Int) {s0 s : DbmState}
    (h0 : DbmSoundFor ρ s0) (ht : Star DbmStep s0 s) : DbmSoundFor ρ s :=
  Star.preserve (dbm_step_preserves_sound ρ) h0 ht

theorem dbm_satisfiable_no_neg_cycle (ρ : Nat → Int) {s0 s : DbmState}
    (h0 : DbmSoundFor ρ s0) (ht : Star DbmStep s0 s) : s.negCycle ≠ true := by
  have hs := dbm_star_closure_sound ρ h0 ht; simp [hs.2]

theorem dbm_overflow_add_rejected (c1 c2 : Int)
    (hov : c1 + c2 > MAX_DBM_BOUND ∨ c1 + c2 < -MAX_DBM_BOUND) :
    checkedAddBound c1 c2 = none := by
  simp only [checkedAddBound]
  have hnot : ¬ (-MAX_DBM_BOUND ≤ c1 + c2 ∧ c1 + c2 ≤ MAX_DBM_BOUND) := by omega
  simp [hnot]

/-- **R3-7 Acceptance Criterion (D09)**: Flagging a negative cycle implies SEMANTIC UNSATISFIABILITY
    (`¬ ∃ ρ, ∀ e ∈ st.edges, e.holds ρ`)! -/
theorem dbm_neg_cycle_implies_unsat (st : DbmState) (a : Nat) (c : Int)
    (hflag : (dbmStepFn st (.checkNegCycle a c)).2 = .okNegCycleFlagged) :
    ¬ ∃ ρ : Nat → Int, ∀ e ∈ st.edges, e.holds ρ := by
  intro ⟨ρ, hsat⟩
  simp only [dbmStepFn] at hflag
  split at hflag
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    have hself := hsat ⟨a, a, c⟩ hc.1
    simp only [DbmEdge.holds] at hself
    omega
  · cases hflag

/-- **R3-7 Acceptance Criterion (D03)**: Actual member edges reaching checked arithmetic overflow
    are explicitly rejected with `.errNoImprovementOrOverflow`! -/
theorem dbm_member_edge_overflow_rejected :
    let st : DbmState := ⟨[⟨0, 1, MAX_DBM_BOUND⟩, ⟨1, 2, 1⟩], false, 0⟩
    (dbmStepFn st (.relaxStrict 0 1 2 MAX_DBM_BOUND 1)).2 = .errNoImprovementOrOverflow := by
  decide

/-- **F10 Universal Node-Domain Cap**: Any graph with `> 128` distinct nodes returns `.unknownOverflow`,
    matching `prover.rs` AND `kernel.rs` 1:1! -/
theorem dbm_exceeds_max_nodes_overflow (edges : List DbmEdge) (a b : Nat) (limit : Int)
    (hgt : (dbmNodes edges a b).length > MAX_DBM_NODES) :
    dbmDecideQuery edges a b limit = .unknownOverflow := by
  unfold dbmDecideQuery
  split
  · rfl
  · simp [hgt]

set_option maxRecDepth 8192 in
/-- **F10 Acceptance Criterion (Turn-4 & Turn-5 Unified Parity)**:
    `dbmDecideQuery` matches `prover.rs` AND `kernel.rs` 1:1 on:
    1. disconnected negative cycles (`.inconsistent`),
    2. transitive entailment (`.entailed`),
    3. distinct-node domain (`[] ⊢ 128-128 ≤ 0` entailed, 129 distinct nodes → `.unknownOverflow`),
    4. positive disconnected edge at `MAX_DBM_BOUND` (`.entailed`) vs negative intermediate overflow (`.unknownOverflow`),
    5. out-of-domain `MAX_DBM_BOUND + 1` (`.unknownOverflow`)! -/
theorem dbm_disconnected_neg_cycle_detected :
    dbmDecideQuery [⟨2, 3, -1⟩, ⟨3, 2, -1⟩] 0 1 0 = .inconsistent ∧
    dbmDecideQuery [⟨0, 1, 3⟩, ⟨1, 2, 4⟩] 0 2 7 = .entailed ∧
    dbmDecideQuery [⟨0, 1, MAX_DBM_BOUND⟩, ⟨1, 2, 1⟩] 0 2 0 = .unknownOverflow ∧
    dbmDecideQuery [] 0 0 (MAX_DBM_BOUND + 1) = .unknownOverflow ∧
    dbmDecideQuery [] 128 128 0 = .entailed ∧
    dbmDecideQuery [⟨1, 2, MAX_DBM_BOUND⟩, ⟨2, 3, 1⟩] 0 0 0 = .entailed ∧
    dbmDecideQuery [⟨1, 2, -MAX_DBM_BOUND⟩, ⟨2, 3, -1⟩] 0 0 0 = .unknownOverflow ∧
    dbmDecideQuery ((List.range 128).map (fun i => ⟨i, i + 1, 0⟩)) 0 128 0 = .unknownOverflow ∧
    (dbmStepFn ⟨[⟨0, 0, -1⟩], false, 0⟩ (.query 0 0 0)).2 = .errNotEntailedOrInconsistent ∧
    (dbmStepFn ⟨[⟨0, 1, 3⟩, ⟨1, 2, 4⟩], false, 0⟩ (.query 0 2 7)).2 = .okEntailed := by
  decide

/-- **F10 Machine Query Satisfiability + Soundness**: Whenever `dbmStepFn st (.query a b limit)` returns `.okEntailed`,
    (1) `st.edges` IS genuinely satisfiable (`∃ ρ, ∀ e ∈ st.edges, e.holds ρ`), AND
    (2) EVERY satisfying assignment `ρ` of `st.edges` satisfies `ρ a - ρ b ≤ limit`! -/
theorem dbm_step_query_entailed_sound (st : DbmState) (a b : Nat) (limit : Int)
    (hok : (dbmStepFn st (.query a b limit)).2 = .okEntailed) :
    (∃ ρ : Nat → Int, ∀ e ∈ st.edges, e.holds ρ) ∧
    (∀ ρ : Nat → Int, (∀ e ∈ st.edges, e.holds ρ) → ρ a - ρ b ≤ limit) := by
  simp only [dbmStepFn] at hok
  split at hok
  · cases hok
  · cases hdec : dbmDecideQuery st.edges a b limit with
    | entailed =>
      exact ⟨dbm_decide_entailed_has_sat st.edges a b limit hdec,
             fun ρ hsat => dbm_decide_entailed_sound st.edges a b limit hdec ρ hsat⟩
    | notEntailed | inconsistent | unknownOverflow => simp [hdec] at hok

-- ============================================================================
-- VER-001 Additions: P0-02 Returned-Arena Alias Invalidation, P0-03 inout Arena
-- Exclusivity Without Reset, and P1-06 Canonical DBM Precedence Witnesses
-- ============================================================================

/-- **P0-02**: Returned or `extern "C"` Arena alias inherits the union of input `@r` region IDs.
    Resetting any alias whose origin set contains `st.arenaId` advances `st.gen`, invalidating
    EVERY handle allocated from `st` prior to reset. -/
def arenaResetThroughAlias (st : ArenaState) (aliasOrigins : List Nat) : ArenaState × ArenaOutcome :=
  if aliasOrigins.contains st.arenaId then arenaStepFn st .reset else (st, .okReset)

theorem arena_returned_alias_reset_invalidates_origin
    (st st' : ArenaState) (aliasOrigins : List Nat) (h : ArenaHandle)
    (horig : aliasOrigins.contains st.arenaId = true)
    (_hmem : h ∈ st.handles)
    (_hgen : h.gen = st.gen)
    (hstep : arenaResetThroughAlias st aliasOrigins = (st', .okReset)) :
    (arenaStepFn st' (.access h)).2 = .errInvalidOrStaleHandle := by
  unfold arenaResetThroughAlias at hstep
  simp only [horig, ↓reduceIte, arenaStepFn] at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · injection hstep with hs _
      subst hs
      simp [arenaStepFn]
    · cases hstep

/-- **P0-03**: Formal `inout` exclusivity applies to `Arena` parameters even when the callee
    performs ZERO `reset()` operations: aliasing `f(a, a)` is rejected whenever either slot is `inout`. -/
def checkArenaInoutExcl (aId bId : Nat) (aInout bInout : Bool) : Bool :=
  (!(aInout || bInout)) || (aId != bId)

theorem arena_dup_inout_rejected_without_reset (aId : Nat) (aInout bInout : Bool)
    (hmut : aInout = true ∨ bInout = true) :
    checkArenaInoutExcl aId aId aInout bInout = false := by
  unfold checkArenaInoutExcl
  rcases hmut with rfl | rfl <;> simp

theorem arena_distinct_inout_accepted (aId bId : Nat) (hne : aId ≠ bId)
    (aInout bInout : Bool) :
    checkArenaInoutExcl aId bId aInout bInout = true := by
  unfold checkArenaInoutExcl
  have hb : (aId != bId) = true := bne_iff_ne.mpr hne
  simp [hb]

set_option maxRecDepth 8192 in
/-- **P1-06 Canonical DBM Negative-Cycle vs Overflow Precedence**:
    Matches `prover.rs::decide_dbm_edges` AND `raisin_tt::kernel.rs` bit-for-bit on the
    exact grill counterexample `[(0, 0, -1), (1, 0, 2 - 2^100)]` (order 1 → `.unknownOverflow`,
    permuted order 2 → `.inconsistent`), non-overflowing self-loops, and permuted transitive chains! -/
theorem dbm_p1_06_canonical_precedence_witness :
    dbmDecideQuery [⟨0, 0, -1⟩, ⟨1, 0, 2 - MAX_DBM_BOUND⟩] 0 1 0 = .unknownOverflow ∧
    dbmDecideQuery [⟨1, 0, 2 - MAX_DBM_BOUND⟩, ⟨0, 0, -1⟩] 0 1 0 = .inconsistent ∧
    dbmDecideQuery [⟨0, 0, -1⟩, ⟨1, 0, 0⟩] 0 1 0 = .inconsistent ∧
    dbmDecideQuery [⟨1, 0, 0⟩, ⟨0, 0, -1⟩] 0 1 0 = .inconsistent ∧
    dbmDecideQuery [⟨0, 1, 3⟩, ⟨1, 2, 4⟩] 0 2 7 = .entailed ∧
    dbmDecideQuery [⟨1, 2, 4⟩, ⟨0, 1, 3⟩] 0 2 7 = .entailed := by
  decide

#print axioms arena_returned_alias_reset_invalidates_origin
#print axioms arena_dup_inout_rejected_without_reset
#print axioms dbm_p1_06_canonical_precedence_witness

#print axioms cfg_interval_mul_4corner_sound
#print axioms cfg_redef_kills_nonzero
#print axioms cfg_redef_out_of_width_rejected
#print axioms cfg_star_preserves_wf
#print axioms arena_overlapping_initial_not_wf
#print axioms arena_foreign_handle_rejected
#print axioms arena_counterexamples_closed
#print axioms arena_star_preserves_wf
#print axioms arena_new_alloc_disjoint_from_live
#print axioms arena_star_zero_uaf_after_reset
#print axioms prov_star_inout_call_always_disjoint
#print axioms prov_duplicate_inout_impossible
#print axioms prov_extern_unchecked_impossible
#print axioms dbm_star_closure_sound
#print axioms dbm_satisfiable_no_neg_cycle
#print axioms dbm_neg_cycle_implies_unsat
#print axioms dbm_member_edge_overflow_rejected
#print axioms dbm_disconnected_neg_cycle_detected
#print axioms dbm_overflow_add_rejected

end RaisinFormal.StateMachines
