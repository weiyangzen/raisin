import Specs.StateMachines
import Specs.X86Refinement

/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Raisin v0.3 Non-Vacuous Soundness Proofs & Negative Sensitivity Counterexamples (`VER-005`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, `0 sorry`, standard axioms `{propext, Classical.choice, Quot.sound}`).

Mechanizes all four Wave-3 (`v0.3`) language & compiler extensions with paired negative counterexamples:
1. **Sub-Slice Provenance `(root, lo, len, gen, isMut, aligned64)`**:
   - `subslice_inbounds_preserves_origin`, `subslice_reset_invalidates_view`,
     `subslice_slice_inout_overlap_rejected`, `subslice_odd_offset_clears_aligned64`
   - Negative counterexamples: `subslice_buggy_preserve_align_faults`,
     `subslice_buggy_readonly_alias_corrupts`
2. **Tagged-Union Payload `enum` Exhaustive `match` Totality**:
   - `tagged_union_match_total`
   - Negative counterexample: `tagged_union_missing_variant_unhandled`
3. **Linear-Scan RegAlloc (`linear_scan_interference_refines_mir`) + `Call`/`syscall`(`rcx,r11`) Clobbers**:
   - `linear_scan_spill_slots_disjoint`, `linear_scan_syscall_clobber_preserved`,
     `linear_scan_interference_refines_mir` (multi-step execution over arbitrary instruction lists!)
   - Negative counterexamples: `linear_scan_overlapping_interval_corrupts`,
     `linear_scan_rcx_across_syscall_corrupts`
4. **Permutation-Confluent 3-Stage Self-Hosting Bootstrap Determinism (`List.Perm`)**:
   - `canonSort_perm_eq`, `bootstrap_fixedpoint_deterministic`
   - Negative counterexample: `unsorted_emission_breaks_determinism`
-/

namespace RaisinFormal.V03Soundness

open RaisinFormal.StateMachines
open RaisinFormal.X86Refinement

-- ============================================================================
-- Part 1: Sub-Slice Provenance `(root, lo, len, gen, isMut, aligned64)`
-- ============================================================================

structure SubSliceView where
  rootId    : Nat
  lo        : Nat      -- element offset from root start
  len       : Nat      -- element count
  elemBytes : Nat      -- element stride in bytes (e.g. 1, 4, 8)
  gen       : Nat      -- arena generation at creation
  isMut     : Bool
  aligned64 : Bool
  deriving DecidableEq, Repr

inductive SubSliceOutcome where
  | ok (v : SubSliceView)
  | errOob
  | errStale
  | errImmut
  deriving DecidableEq, Repr

/-- Executable sub-slice derivation mirroring `platform/raisin_core` + `platform/raisin_prove_opt`. -/
def v03MkSubSlice (arenaGen : Nat) (parent : SubSliceView) (lo hi : Nat) (wantMut : Bool) : SubSliceOutcome :=
  if parent.gen != arenaGen then .errStale
  else if wantMut && !parent.isMut then .errImmut
  else if lo > hi || hi > parent.len then .errOob
  else
    let newLo := parent.lo + lo
    let newLen := hi - lo
    let offsetAligned := (lo * parent.elemBytes) % 64 == 0
    .ok {
      rootId    := parent.rootId
      lo        := newLo
      len       := newLen
      elemBytes := parent.elemBytes
      gen       := parent.gen
      isMut     := wantMut
      aligned64 := parent.aligned64 && offsetAligned
    }

/-- Executable validity predicate for accessing a sub-slice at `arenaGen`. -/
def v03ViewLive (arenaGen : Nat) (v : SubSliceView) : Bool :=
  v.gen == arenaGen

/-- Resetting an arena increments its generation by 1. -/
def v03ArenaReset (arenaGen : Nat) : Nat :=
  arenaGen + 1

/-- Byte range overlap between two views of the same `rootId`. -/
def v03ViewsOverlap (a b : SubSliceView) : Bool :=
  a.rootId == b.rootId &&
  decide (a.len > 0 ∧ b.len > 0 ∧
    a.lo * a.elemBytes < (b.lo + b.len) * b.elemBytes ∧
    b.lo * b.elemBytes < (a.lo + a.len) * a.elemBytes)

/-- Call-site alias guard for `(arg1, arg2)` where `inoutA`/`inoutB` mark `inout MutSlice` params.
    Rejects ANY overlapping pair if at least one parameter is `inout` (including `(Slice, inout MutSlice)`!). -/
def v03CheckCallAlias (a b : SubSliceView) (inoutA inoutB : Bool) : Bool :=
  if (inoutA || inoutB) && v03ViewsOverlap a b then false else true

theorem subslice_inbounds_preserves_origin
    (arenaGen : Nat) (parent sub : SubSliceView) (lo hi : Nat) (wantMut : Bool)
    (hok : v03MkSubSlice arenaGen parent lo hi wantMut = .ok sub) :
    sub.rootId = parent.rootId ∧
    sub.gen = parent.gen ∧
    sub.gen = arenaGen ∧
    parent.lo ≤ sub.lo ∧
    sub.lo + sub.len ≤ parent.lo + parent.len ∧
    (sub.isMut = true → parent.isMut = true) := by
  unfold v03MkSubSlice at hok
  split at hok
  · cases hok
  · rename_i hgen
    split at hok
    · cases hok
    · rename_i hmut
      split at hok
      · cases hok
      · rename_i hbounds
        injection hok with hsub
        subst hsub
        have hgenEq : parent.gen = arenaGen := by
          cases heq : (parent.gen == arenaGen)
          · exfalso; apply hgen; simp [bne, heq]
          · exact beq_iff_eq.mp heq
        have hlo_le_hi : lo ≤ hi := by
          have : ¬(lo > hi) := fun h => hbounds (by simp [h])
          omega
        have hhi_le_len : hi ≤ parent.len := by
          have : ¬(hi > parent.len) := fun h => hbounds (by simp [h])
          omega
        refine ⟨rfl, rfl, hgenEq, ?_, ?_, ?_⟩
        · dsimp; omega
        · dsimp; omega
        · intro hwm
          dsimp at hwm
          cases hp : parent.isMut
          · exfalso
            apply hmut
            simp [hwm, hp]
          · rfl

theorem subslice_reset_invalidates_view
    (arenaGen : Nat) (parent sub : SubSliceView) (lo hi : Nat) (wantMut : Bool)
    (hok : v03MkSubSlice arenaGen parent lo hi wantMut = .ok sub) :
    v03ViewLive (v03ArenaReset arenaGen) parent = false ∧
    v03ViewLive (v03ArenaReset arenaGen) sub = false := by
  have h := subslice_inbounds_preserves_origin arenaGen parent sub lo hi wantMut hok
  have hsubGen : sub.gen = arenaGen := h.2.2.1
  have hparGen : parent.gen = arenaGen := by rw [← h.2.1, hsubGen]
  unfold v03ViewLive v03ArenaReset
  constructor
  · rw [hparGen]; exact beq_false_of_ne (by omega)
  · rw [hsubGen]; exact beq_false_of_ne (by omega)

theorem subslice_slice_inout_overlap_rejected
    (a b : SubSliceView)
    (hroot : a.rootId = b.rootId)
    (ha : a.len > 0) (hb : b.len > 0)
    (h1 : a.lo * a.elemBytes < (b.lo + b.len) * b.elemBytes)
    (h2 : b.lo * b.elemBytes < (a.lo + a.len) * a.elemBytes) :
    v03CheckCallAlias a b false true = false ∧
    v03CheckCallAlias a b true false = false ∧
    v03CheckCallAlias a b true true = false := by
  have hov : v03ViewsOverlap a b = true := by
    unfold v03ViewsOverlap
    simp [hroot, ha, hb, h1, h2]
  unfold v03CheckCallAlias
  simp [hov]

theorem subslice_odd_offset_clears_aligned64
    (arenaGen : Nat) (parent sub : SubSliceView) (lo hi : Nat) (wantMut : Bool)
    (hok : v03MkSubSlice arenaGen parent lo hi wantMut = .ok sub)
    (hodd : (lo * parent.elemBytes) % 64 ≠ 0) :
    sub.aligned64 = false := by
  unfold v03MkSubSlice at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · injection hok with hsub
        subst hsub
        have hfalse : ((lo * parent.elemBytes) % 64 == 0) = false := beq_false_of_ne hodd
        simp [hfalse]

/-- Negative sensitivity counterexample 1: if a buggy compiler kept `aligned64 = true` on `lo = 1, f32`,
    the actual address `(4096 + lo * 4) % 64` is `4 ≠ 0` (triggers `#GP` on `vmovaps`),
    whereas `v03MkSubSlice` safely clears `aligned64 = false`! -/
theorem subslice_buggy_preserve_align_faults :
    let parent : SubSliceView := ⟨1, 0, 16, 4, 0, true, true⟩
    ∃ sub,
      v03MkSubSlice 0 parent 1 16 true = .ok sub ∧
      sub.aligned64 = false ∧
      (4096 + sub.lo * sub.elemBytes) % 64 ≠ 0 := by
  refine ⟨⟨1, 1, 15, 4, 0, true, false⟩, rfl, rfl, by decide⟩

/-- Negative sensitivity counterexample 2: `(Slice, inout MutSlice)` overlapping sub-slices
    `[0..4)` and `[1..5)` of the same root ARE rejected by `v03CheckCallAlias`, and if an
    unverified copy writes `dst[i] = src[i]` sequentially (`dst = 1, src = 0`), it overwrites `mem[1]`
    before reading `src[1]`, differing from parallel disjoint copy! -/
theorem subslice_buggy_readonly_alias_corrupts :
    let src : SubSliceView := ⟨7, 0, 4, 4, 0, false, true⟩
    let dst : SubSliceView := ⟨7, 1, 4, 4, 0, true, false⟩
    v03CheckCallAlias src dst false true = false ∧
    (let init : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (i + 10)
     seqCopyLoop 0 1 4 init 2 ≠ init 1) := by
  constructor
  · decide
  · decide

-- ============================================================================
-- Part 2: Tagged-Union Payload `enum` Exhaustive `match` Totality
-- ============================================================================

structure EnumVal where
  tag     : Nat
  payload : Int
  deriving DecidableEq, Repr

structure MatchArm where
  tag : Nat
  k   : Int
  deriving DecidableEq, Repr

def v03EvalMatch (arms : List MatchArm) (wild : Option Int) (v : EnumVal) : Option Int :=
  match arms with
  | [] => wild.map (fun w => v.payload + w)
  | a :: rest =>
      if a.tag == v.tag then some (v.payload + a.k)
      else v03EvalMatch rest wild v

def v03HasTag (arms : List MatchArm) (t : Nat) : Bool :=
  arms.any (fun a => a.tag == t)

/-- Executable exhaustiveness checker mirroring `platform/raisin_core/src/lower.rs`. -/
def v03IsExhaustiveMatch (numVariants : Nat) (arms : List MatchArm) (wild : Option Int) : Bool :=
  wild.isSome || (List.range numVariants).all (fun t => v03HasTag arms t)

private theorem evalMatch_some_of_hasTag (arms : List MatchArm) (wild : Option Int) (v : EnumVal)
    (h : v03HasTag arms v.tag = true) :
    ∃ res, v03EvalMatch arms wild v = some res := by
  induction arms with
  | nil => simp [v03HasTag] at h
  | cons a rest ih =>
      unfold v03EvalMatch
      by_cases htag : (a.tag == v.tag) = true
      · simp [htag]
      · have htagF : (a.tag == v.tag) = false := Bool.eq_false_iff.mpr htag
        simp [htagF]
        have hrest : v03HasTag rest v.tag = true := by
          unfold v03HasTag at h
          simp [htagF] at h
          simpa [v03HasTag] using h
        exact ih hrest

private theorem evalMatch_some_of_wild (arms : List MatchArm) (w : Int) (v : EnumVal) :
    ∃ res, v03EvalMatch arms (some w) v = some res := by
  induction arms with
  | nil => exact ⟨v.payload + w, rfl⟩
  | cons a rest ih =>
      unfold v03EvalMatch
      by_cases htag : (a.tag == v.tag) = true
      · simp [htag]
      · have htagF : (a.tag == v.tag) = false := Bool.eq_false_iff.mpr htag
        simp [htagF]
        exact ih

theorem tagged_union_match_total (numVariants : Nat) (arms : List MatchArm) (wild : Option Int)
    (hexh : v03IsExhaustiveMatch numVariants arms wild = true)
    (v : EnumVal) (hvalid : v.tag < numVariants) :
    ∃ res, v03EvalMatch arms wild v = some res := by
  unfold v03IsExhaustiveMatch at hexh
  cases wild with
  | some w => exact evalMatch_some_of_wild arms w v
  | none =>
      simp only [Option.isSome_none, Bool.false_or, List.all_eq_true] at hexh
      have hhas : v03HasTag arms v.tag = true := hexh v.tag (List.mem_range.mpr hvalid)
      exact evalMatch_some_of_hasTag arms none v hhas

/-- Negative sensitivity counterexample: missing variant tag 2 in a 3-variant payload enum
    with no wildcard fails `v03IsExhaustiveMatch = false` AND evaluates to `none` on `⟨2, 42⟩`! -/
theorem tagged_union_missing_variant_unhandled :
    let arms : List MatchArm := [⟨0, 1⟩, ⟨1, 2⟩]
    v03IsExhaustiveMatch 3 arms none = false ∧
    v03EvalMatch arms none ⟨2, 42⟩ = none := by
  decide

-- ============================================================================
-- Part 3: Linear-Scan RegAlloc (`linear_scan_interference_refines_mir`)
--         Spill-Slot Disjointness + `Call`/`syscall`(`rcx,r11`) Clobbers
-- ============================================================================

abbrev VRegId := Nat

inductive AllocLoc where
  | reg   (r : RegId)
  | spill (slot : Nat)
  deriving DecidableEq, Repr

def regRax : RegId := ⟨0, by decide⟩
def regRcx : RegId := ⟨1, by decide⟩
def regRdx : RegId := ⟨2, by decide⟩
def regRbx : RegId := ⟨3, by decide⟩
def regRsi : RegId := ⟨6, by decide⟩
def regRdi : RegId := ⟨7, by decide⟩
def regR8  : RegId := ⟨8, by decide⟩
def regR9  : RegId := ⟨9, by decide⟩
def regR10 : RegId := ⟨10, by decide⟩
def regR11 : RegId := ⟨11, by decide⟩

/-- Standard Linux x86-64 `syscall` clobbered GPRs: `rax`, `rcx`, `r11`. -/
def syscallClobbers : List RegId := [regRax, regRcx, regR11]

/-- System V AMD64 `Call` caller-saved clobbered GPRs. -/
def callClobbers : List RegId := [regRax, regRcx, regRdx, regRsi, regRdi, regR8, regR9, regR10, regR11]

structure LiveInterval where
  vreg   : VRegId
  start  : Nat
  finish : Nat   -- live strictly after def `start` up through last use `finish` (`start < finish`)
  deriving DecidableEq, Repr

/-- A vreg crosses clobber site `p` if it was defined BEFORE `p` and is still live AFTER `p`. -/
def LiveInterval.liveAcross (iv : LiveInterval) (p : Nat) : Bool :=
  decide (iv.start < p ∧ p < iv.finish)

def intervalsOverlap (a b : LiveInterval) : Bool :=
  decide (a.start < b.finish ∧ b.start < a.finish)

inductive RegMirInst where
  | defConst       (dst : VRegId) (val : Nat)
  | add            (dst a b : VRegId)
  | syscallClobber (retDst : VRegId) (sysResult : Nat)
  | callClobber    (retDst : VRegId) (callResult : Nat)
  deriving DecidableEq, Repr

def instClobbers : RegMirInst → List RegId
  | .defConst _ _       => []
  | .add _ _ _          => []
  | .syscallClobber _ _ => syscallClobbers
  | .callClobber _ _    => callClobbers

def instDef : RegMirInst → VRegId
  | .defConst d _       => d
  | .add d _ _          => d
  | .syscallClobber d _ => d
  | .callClobber d _    => d

structure MirRegState where
  vals : VRegId → Nat

structure MachRegState where
  regs  : RegId → Nat
  stack : Nat → Nat

def MachRegState.read (ms : MachRegState) : AllocLoc → Nat
  | .reg r   => ms.regs r
  | .spill s => ms.stack s

def MachRegState.write (ms : MachRegState) (loc : AllocLoc) (v : Nat) : MachRegState :=
  match loc with
  | .reg r   => { ms with regs  := fun r' => if r' == r then v else ms.regs r' }
  | .spill s => { ms with stack := fun s' => if s' == s then v else ms.stack s' }

def MachRegState.clobberRegs (ms : MachRegState) (clobs : List RegId) (junk : Nat) : MachRegState :=
  { ms with regs := fun r => if r ∈ clobs then junk else ms.regs r }

theorem mach_read_write_same (ms : MachRegState) (loc : AllocLoc) (v : Nat) :
    (ms.write loc v).read loc = v := by
  cases loc <;> simp [MachRegState.write, MachRegState.read]

theorem mach_read_write_other (ms : MachRegState) (l1 l2 : AllocLoc) (v : Nat) (hne : l1 ≠ l2) :
    (ms.write l1 v).read l2 = ms.read l2 := by
  cases l1 <;> cases l2 <;> simp [MachRegState.write, MachRegState.read] at *
  · rename_i r1 r2
    have hr : r2 ≠ r1 := fun h => hne (by rw [h])
    simp [hr]
  · rename_i s1 s2
    have hs : s2 ≠ s1 := fun h => hne (by rw [h])
    simp [hs]

theorem mach_read_clobber_not_mem (ms : MachRegState) (clobs : List RegId) (junk : Nat)
    (loc : AllocLoc) (hnot : ∀ r, loc = .reg r → r ∉ clobs) :
    (ms.clobberRegs clobs junk).read loc = ms.read loc := by
  cases loc with
  | spill s => rfl
  | reg r =>
      have hr : r ∉ clobs := hnot r rfl
      simp [MachRegState.clobberRegs, MachRegState.read, hr]

def stepMirReg (st : MirRegState) (inst : RegMirInst) : MirRegState :=
  match inst with
  | .defConst d v       => { vals := fun x => if x == d then v else st.vals x }
  | .add d a b          => { vals := fun x => if x == d then st.vals a + st.vals b else st.vals x }
  | .syscallClobber d v => { vals := fun x => if x == d then v else st.vals x }
  | .callClobber d v    => { vals := fun x => if x == d then v else st.vals x }

def stepMachReg (alloc : VRegId → AllocLoc) (ms : MachRegState) (inst : RegMirInst) (junk : Nat) : MachRegState :=
  match inst with
  | .defConst d v =>
      ms.write (alloc d) v
  | .add d a b =>
      let va := ms.read (alloc a)
      let vb := ms.read (alloc b)
      ms.write (alloc d) (va + vb)
  | .syscallClobber d v =>
      let ms1 := ms.clobberRegs syscallClobbers junk
      ms1.write (alloc d) v
  | .callClobber d v =>
      let ms1 := ms.clobberRegs callClobbers junk
      ms1.write (alloc d) v

def runMirFrom (prog : List RegMirInst) : Nat → MirRegState → MirRegState
  | 0, st => st
  | k + 1, st =>
      let st' := runMirFrom prog k st
      match prog[k]? with
      | some inst => stepMirReg st' inst
      | none      => st'

def runMachFrom (prog : List RegMirInst) (alloc : VRegId → AllocLoc) (junk : Nat → Nat) :
    Nat → MachRegState → MachRegState
  | 0, ms => ms
  | k + 1, ms =>
      let ms' := runMachFrom prog alloc junk k ms
      match prog[k]? with
      | some inst => stepMachReg alloc ms' inst (junk k)
      | none      => ms'

/-- Validity of a linear-scan allocation `alloc` over an SSA instruction list `prog`:
    1. Distinct overlapping intervals receive distinct locations (phys regs AND spill slots disjoint!).
    2. No interval live strictly across a clobber instruction `prog[p]` is assigned a clobbered register.
    3. SSA unique def: `prog[p]` defines `d = instDef prog[p]` with `(ivs d).start = p < (ivs d).finish`,
       and no other vreg `v ≠ d` starts at `p`.
    4. Every operand `(a, b)` read by `add` at `p` was defined before `p` and stays live through `p`. -/
structure ValidLinearScan (prog : List RegMirInst) (ivs : VRegId → LiveInterval)
    (alloc : VRegId → AllocLoc) : Prop where
  disjoint_overlap :
    ∀ u v, u ≠ v → intervalsOverlap (ivs u) (ivs v) = true → alloc u ≠ alloc v
  clobber_safe :
    ∀ (p : Nat) (hp : p < prog.length) (v : VRegId) (r : RegId),
      (ivs v).liveAcross p = true →
      alloc v = .reg r →
      r ∉ instClobbers (prog[p])
  def_starts :
    ∀ (p : Nat) (hp : p < prog.length),
      let d := instDef (prog[p])
      (ivs d).start = p ∧ p < (ivs d).finish
  def_unique :
    ∀ (p : Nat) (hp : p < prog.length) (v : VRegId),
      (ivs v).start = p → v = instDef (prog[p])
  uses_live_before :
    ∀ (p : Nat) (hp : p < prog.length) (d a b : VRegId),
      prog[p] = .add d a b →
      (ivs a).start < p ∧ p ≤ (ivs a).finish ∧
      (ivs b).start < p ∧ p ≤ (ivs b).finish

/-- Theorem 3a: Overlapping spilled intervals strictly receive distinct spill slots. -/
theorem linear_scan_spill_slots_disjoint
    (prog : List RegMirInst) (ivs : VRegId → LiveInterval) (alloc : VRegId → AllocLoc)
    (hvalid : ValidLinearScan prog ivs alloc)
    (u v : VRegId) (s1 s2 : Nat)
    (hne : u ≠ v) (hov : intervalsOverlap (ivs u) (ivs v) = true)
    (hu : alloc u = .spill s1) (hv : alloc v = .spill s2) :
    s1 ≠ s2 := by
  intro heq
  have hdisj := hvalid.disjoint_overlap u v hne hov
  rw [hu, hv, heq] at hdisj
  exact hdisj rfl

/-- Theorem 3b: `syscall` (`rax, rcx, r11`) and `Call` clobbers preserve EVERY live vreg across `p`. -/
theorem linear_scan_syscall_clobber_preserved
    (prog : List RegMirInst) (ivs : VRegId → LiveInterval) (alloc : VRegId → AllocLoc)
    (hvalid : ValidLinearScan prog ivs alloc)
    (p : Nat) (hp : p < prog.length) (v : VRegId) (ms : MachRegState) (junk : Nat)
    (hlive : (ivs v).liveAcross p = true) :
    (ms.clobberRegs (instClobbers (prog[p])) junk).read (alloc v) = ms.read (alloc v) := by
  apply mach_read_clobber_not_mem
  intro r hr
  exact hvalid.clobber_safe p hp v r hlive hr

/-- Refinement invariant at program point `k`: every vreg defined before `k` and still live at `k`
    has bit-exact equal values in MIR state and physical register/spill-slot machine state. -/
def RegRefinesAt (ivs : VRegId → LiveInterval) (alloc : VRegId → AllocLoc)
    (k : Nat) (st : MirRegState) (ms : MachRegState) : Prop :=
  ∀ v, (ivs v).start < k → k ≤ (ivs v).finish → ms.read (alloc v) = st.vals v

theorem linear_scan_step_refines
    (prog : List RegMirInst) (ivs : VRegId → LiveInterval) (alloc : VRegId → AllocLoc)
    (hvalid : ValidLinearScan prog ivs alloc)
    (p : Nat) (hp : p < prog.length) (st : MirRegState) (ms : MachRegState) (junk : Nat)
    (href : RegRefinesAt ivs alloc p st ms) :
    RegRefinesAt ivs alloc (p + 1) (stepMirReg st (prog[p])) (stepMachReg alloc ms (prog[p]) junk) := by
  intro v hst hfin
  have hd_bounds := hvalid.def_starts p hp
  have helper :
      ∀ (val : Nat) (clobs : List RegId),
        (∀ x, (stepMirReg st (prog[p])).vals x = if x == instDef (prog[p]) then val else st.vals x) →
        stepMachReg alloc ms (prog[p]) junk = (ms.clobberRegs clobs junk).write (alloc (instDef (prog[p]))) val →
        clobs = instClobbers (prog[p]) →
        (stepMachReg alloc ms (prog[p]) junk).read (alloc v) = (stepMirReg st (prog[p])).vals v := by
    intro val clobs hmir hmach hcl
    rw [hmir v, hmach]
    by_cases hvd : v = instDef (prog[p])
    · subst hvd
      simp [mach_read_write_same]
    · have hstart_ne_p : (ivs v).start ≠ p := fun hsp => hvd (hvalid.def_unique p hp v hsp)
      have hstart_lt_p : (ivs v).start < p := by omega
      have hlive_across : (ivs v).liveAcross p = true := by
        unfold LiveInterval.liveAcross
        exact decide_eq_true ⟨hstart_lt_p, by omega⟩
      have hov : intervalsOverlap (ivs (instDef (prog[p]))) (ivs v) = true := by
        unfold intervalsOverlap
        have hd_st : (ivs (instDef (prog[p]))).start = p := hd_bounds.1
        have hd_fin : p < (ivs (instDef (prog[p]))).finish := hd_bounds.2
        exact decide_eq_true ⟨by omega, by omega⟩
      have hloc_ne : alloc (instDef (prog[p])) ≠ alloc v := hvalid.disjoint_overlap (instDef (prog[p])) v (Ne.symm hvd) hov
      rw [mach_read_write_other _ _ _ _ hloc_ne]
      have hbeqF : (v == instDef (prog[p])) = false := beq_false_of_ne hvd
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
      rw [hcl]
      rw [linear_scan_syscall_clobber_preserved prog ivs alloc hvalid p hp v ms junk hlive_across]
      exact href v hstart_lt_p (by omega)
  cases hcase : prog[p] with
  | defConst d0 val0 =>
      have hcl_empty : ms.clobberRegs [] junk = ms := by
        cases ms; simp [MachRegState.clobberRegs]
      rw [← hcase]
      apply helper val0 []
      · intro x; simp [hcase, stepMirReg, instDef]
      · simp [hcase, stepMachReg, instDef, hcl_empty]
      · simp [hcase, instClobbers]
  | add d0 a0 b0 =>
      have hcl_empty : ms.clobberRegs [] junk = ms := by
        cases ms; simp [MachRegState.clobberRegs]
      have huse := hvalid.uses_live_before p hp d0 a0 b0 hcase
      have ha_eq : ms.read (alloc a0) = st.vals a0 := href a0 huse.1 huse.2.1
      have hb_eq : ms.read (alloc b0) = st.vals b0 := href b0 huse.2.2.1 huse.2.2.2
      rw [← hcase]
      apply helper (st.vals a0 + st.vals b0) []
      · intro x; simp [hcase, stepMirReg, instDef]
      · simp [hcase, stepMachReg, instDef, hcl_empty, ha_eq, hb_eq]
      · simp [hcase, instClobbers]
  | syscallClobber d0 val0 =>
      rw [← hcase]
      apply helper val0 syscallClobbers
      · intro x; simp [hcase, stepMirReg, instDef]
      · simp [hcase, stepMachReg, instDef]
      · simp [hcase, instClobbers]
  | callClobber d0 val0 =>
      rw [← hcase]
      apply helper val0 callClobbers
      · intro x; simp [hcase, stepMirReg, instDef]
      · simp [hcase, stepMachReg, instDef]
      · simp [hcase, instClobbers]

/-- Theorem 3c (Master Multi-Step Linear-Scan RegAlloc Refinement):
    Executing ANY `k ≤ prog.length` steps of `prog` under a `ValidLinearScan` allocation
    produces bit-exact equal values in physical registers & spill slots for EVERY live vreg! -/
theorem linear_scan_interference_refines_mir
    (prog : List RegMirInst) (ivs : VRegId → LiveInterval) (alloc : VRegId → AllocLoc)
    (hvalid : ValidLinearScan prog ivs alloc)
    (st0 : MirRegState) (ms0 : MachRegState) (junk : Nat → Nat)
    (k : Nat) (hk : k ≤ prog.length) :
    RegRefinesAt ivs alloc k (runMirFrom prog k st0) (runMachFrom prog alloc junk k ms0) := by
  induction k with
  | zero =>
      intro v hlt _
      omega
  | succ m ih =>
      have hm_lt : m < prog.length := by omega
      have href_m := ih (by omega)
      simp only [runMirFrom, runMachFrom, List.getElem?_eq_getElem hm_lt]
      exact linear_scan_step_refines prog ivs alloc hvalid m hm_lt _ _ (junk m) href_m

/-- Executable linear-scan validator for Rust <-> Lean conformance (`ConformanceRunner.lean`). -/
def v03CheckLinearScan (ivs : List (LiveInterval × AllocLoc)) (clobbers : List (Nat × List RegId)) : Bool :=
  let noOverlapConflict := ivs.all (fun (iv1, loc1) =>
    ivs.all (fun (iv2, loc2) =>
      if iv1.vreg == iv2.vreg then true
      else if intervalsOverlap iv1 iv2 then loc1 != loc2
      else true))
  let noClobberConflict := ivs.all (fun (iv, loc) =>
    match loc with
    | .spill _ => true
    | .reg r =>
        clobbers.all (fun (pos, regs) =>
          if iv.liveAcross pos then !(r ∈ regs) else true))
  noOverlapConflict && noClobberConflict

/-- Negative sensitivity counterexample 3a: assigning the SAME physical register (or spill slot)
    to two overlapping intervals `[0, 3)` and `[1, 3)` corrupts `v0 = 11` with `v1 = 99`! -/
theorem linear_scan_overlapping_interval_corrupts :
    let prog : List RegMirInst := [.defConst 0 11, .defConst 1 99, .add 2 0 1]
    let badAlloc : VRegId → AllocLoc := fun _ => .reg regRbx
    let st0 : MirRegState := ⟨fun _ => 0⟩
    let ms0 : MachRegState := ⟨fun _ => 0, fun _ => 0⟩
    (runMirFrom prog 3 st0).vals 2 = 110 ∧
    (runMachFrom prog badAlloc (fun _ => 0) 3 ms0).read (badAlloc 2) = 198 ∧
    v03CheckLinearScan [(⟨0, 0, 3⟩, .reg regRbx), (⟨1, 1, 3⟩, .reg regRbx)] [] = false := by
  decide

/-- Negative sensitivity counterexample 3b: assigning `rcx` to a vreg live across `syscall`
    causes the Linux kernel's `rcx := rip` clobber (`junk = 9999`) to corrupt the live value! -/
theorem linear_scan_rcx_across_syscall_corrupts :
    let prog : List RegMirInst := [.defConst 0 42, .syscallClobber 1 7, .add 2 0 1]
    let badAlloc : VRegId → AllocLoc := fun v =>
      if v == 0 then .reg regRcx else if v == 1 then .reg regRax else .reg regRbx
    let st0 : MirRegState := ⟨fun _ => 0⟩
    let ms0 : MachRegState := ⟨fun _ => 0, fun _ => 0⟩
    (runMirFrom prog 3 st0).vals 2 = 49 ∧
    (runMachFrom prog badAlloc (fun _ => 9999) 3 ms0).read (badAlloc 2) = 10006 ∧
    v03CheckLinearScan [(⟨0, 0, 3⟩, .reg regRcx), (⟨1, 1, 3⟩, .reg regRax)] [(1, syscallClobbers)] = false := by
  decide

-- ============================================================================
-- Part 4: Permutation-Confluent 3-Stage Bootstrap Determinism (`List.Perm`)
-- ============================================================================

/-- Canonical insertion sort on `Nat` keys (representing canonical symbol hashes/IDs).
    Pure, total, and proven permutation-confluent in `Init`-only Lean 4.29! -/
def canonInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: canonInsert x ys

def canonSort : List Nat → List Nat
  | [] => []
  | x :: xs => canonInsert x (canonSort xs)

private theorem canonInsert_comm (x y : Nat) (l : List Nat) :
    canonInsert x (canonInsert y l) = canonInsert y (canonInsert x l) := by
  induction l with
  | nil =>
      unfold canonInsert
      by_cases hxy : x ≤ y
      · by_cases hyx : y ≤ x
        · have heq : x = y := by omega
          subst heq; rfl
        · simp [canonInsert, hxy, hyx]
      · have hyx : y ≤ x := by omega
        simp [canonInsert, hxy, hyx]
  | cons z zs ih =>
      unfold canonInsert
      by_cases hyz : y ≤ z <;> by_cases hxz : x ≤ z
      · by_cases hxy : x ≤ y
        · by_cases hyx : y ≤ x
          · have heq : x = y := by omega
            subst heq; rfl
          · simp [hyz, hxz, canonInsert, hxy, hyx]
        · have hyx : y ≤ x := by omega
          simp [hyz, hxz, canonInsert, hxy, hyx]
      · have hxy : ¬(x ≤ y) := by omega
        have hyx : y ≤ x := by omega
        simp [hyz, hxz, canonInsert, hxy]
      · have hxy : x ≤ y := by omega
        have hyx : ¬(y ≤ x) := by omega
        simp [hyz, hxz, canonInsert, hyx]
      · simp [hyz, hxz, canonInsert, ih]

/-- Theorem 4a: Canonical symbol-table sorting is strictly invariant under ANY `List.Perm` permutation! -/
theorem canonSort_perm_eq {l1 l2 : List Nat} (hp : List.Perm l1 l2) :
    canonSort l1 = canonSort l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [canonSort, ih]
  | swap x y l =>
      simp only [canonSort]
      exact canonInsert_comm y x (canonSort l)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Canonical deterministic ELF serializer: depends ONLY on canonically sorted symbols & pinned CPU/opt,
    emitting ZERO timestamps, PIDs, or working-directory paths! -/
def v03CanonEmitElf (syms : List Nat) (cpuTag : Nat) : List Nat :=
  [0x7f, 0x45, 0x4c, 0x46, cpuTag] ++ canonSort syms

/-- Abstract 3-stage self-hosting compiler fixed-point step:
    Once Stage-1 compiles the compiler source `src` to `stage2`, and Stage-1 and Stage-2 implement the
    same deterministic compiler semantics (`sem1 = sem2`), Stage-3 is bit-for-bit identical to Stage-2! -/
theorem bootstrap_fixedpoint_deterministic
    (syms1 syms2 : List Nat) (cpuTag : Nat) (hperm : List.Perm syms1 syms2)
    (sem1 sem2 : List Nat → List Nat)
    (hagree : ∀ s, sem1 s = sem2 s)
    (src : List Nat) :
    v03CanonEmitElf syms1 cpuTag = v03CanonEmitElf syms2 cpuTag ∧
    sem2 (sem1 src) = sem1 (sem1 src) ∧
    (let stage2 := sem1 src
     let stage3 := sem2 src
     stage2 = stage3) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold v03CanonEmitElf
    rw [canonSort_perm_eq hperm]
  · exact (hagree (sem1 src)).symm
  · exact hagree src

/-- Negative sensitivity counterexample 4: an UNSORTED ELF emitter breaks determinism across
    permuted module discovery orders `List.Perm [20, 10] [10, 20]`, whereas `v03CanonEmitElf`
    is bit-exact equal! -/
theorem unsorted_emission_breaks_determinism :
    let rawEmit : List Nat → List Nat := fun syms => [0x7f, 0x45, 0x4c, 0x46] ++ syms
    List.Perm [20, 10] [10, 20] ∧
    rawEmit [20, 10] ≠ rawEmit [10, 20] ∧
    v03CanonEmitElf [20, 10] 2 = v03CanonEmitElf [10, 20] 2 := by
  refine ⟨List.Perm.swap 10 20 [], by decide, by decide⟩

-- ============================================================================
-- Strict Standard-Axiom Audit (`{propext, Classical.choice, Quot.sound}` only)
-- ============================================================================

#print axioms subslice_inbounds_preserves_origin
#print axioms subslice_reset_invalidates_view
#print axioms subslice_slice_inout_overlap_rejected
#print axioms subslice_odd_offset_clears_aligned64
#print axioms subslice_buggy_preserve_align_faults
#print axioms subslice_buggy_readonly_alias_corrupts
#print axioms tagged_union_match_total
#print axioms tagged_union_missing_variant_unhandled
#print axioms linear_scan_spill_slots_disjoint
#print axioms linear_scan_syscall_clobber_preserved
#print axioms linear_scan_interference_refines_mir
#print axioms linear_scan_overlapping_interval_corrupts
#print axioms linear_scan_rcx_across_syscall_corrupts
#print axioms canonSort_perm_eq
#print axioms bootstrap_fixedpoint_deterministic
#print axioms unsorted_emission_breaks_determinism

end RaisinFormal.V03Soundness
