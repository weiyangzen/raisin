-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Frozen Read-Only Wave-26 Contract: Raisin v1.5-occam Prover, Non-SSA GVN, ARM64 Frame & Cone Cache Soundness
-- Owned strictly by top#M-030 (read-only for ver#VER-027 proofs; Init-only, 0 sorry, 0 axiom, 0 native_decide).

namespace RaisinFormal.V26Occam

/-! ### Contract 1: `#59` Wrap-Safe `SubRel` (`off + len <= baseLen`, `i < len`) + Runtime-Wrap Counterexample -/

/-- Mathematical `requires(off + len <= baseLen)` with `i < len` guarantees both `BitVec 64`
    addition non-wrap (`(off + i).toNat = off.toNat + i.toNat`) and strict bounds `< baseLen`. -/
def SubRelNoWrapProp : Prop :=
  ∀ (off len baseLen i : BitVec 64),
    off.toNat + len.toNat ≤ baseLen.toNat →
    i.toNat < len.toNat →
    (off + i).toNat = off.toNat + i.toNat ∧ (off + i).toNat < baseLen.toNat

/-- Negative counterexample (`P0-TRAP-01`): a runtime wrapped guard `(off + len) <= baseLen`
    with `baseLen <= 2^48` does NOT imply `(off + i) < baseLen` for `i < len`. -/
def SubRelWrappedGuardCounterexample : Prop :=
  ∃ (off len baseLen i : BitVec 64),
    baseLen.toNat ≤ 2 ^ 48 ∧
    (off + len).toNat ≤ baseLen.toNat ∧
    i.toNat < len.toNat ∧
    ¬ ((off + i).toNat < baseLen.toNat)

/-! ### Contract 2: `#58` 4-State IEEE-754 Abstract Model (`else`-Branch `NaN` & `-0.0` Distinction) -/

/-- Decidable `Init`-only IEEE-754 value model (no opaque C `Float`, no `native_decide`). -/
inductive FpVal where
  | nan
  | negInf
  | finite (neg : Bool) (mag : Nat) -- mag > 0
  | negZero
  | posZero
  | posInf
  deriving DecidableEq, Repr

/-- Exact IEEE-754 total-order key for non-NaN values (treating `-0.0 == +0.0` for `>=` / `>`). -/
def FpVal.isNaN : FpVal → Bool
  | .nan => true
  | _ => false

def FpVal.isNegZero : FpVal → Bool
  | .negZero => true
  | _ => false

/-- IEEE-754 `x >= 0.0`: false on `NaN`, true on `-0.0`, `+0.0`, positive finite, `+inf`. -/
def FpVal.ieeeGeZero : FpVal → Bool
  | .nan => false
  | .negInf => false
  | .finite true _ => false
  | .negZero => true
  | .posZero => true
  | .finite false _ => true
  | .posInf => true

/-- IEEE-754 `x > 0.0`: false on `NaN`, `-0.0`, `+0.0`, negative values; true on positive finite & `+inf`. -/
def FpVal.ieeeGtZero : FpVal → Bool
  | .nan => false
  | .negInf => false
  | .finite true _ => false
  | .negZero => false
  | .posZero => false
  | .finite false mag => mag > 0
  | .posInf => true

/-- `then`-branch of `x >= 0.0` excludes `NaN`, `else`-branch MUST retain `canBeNaN = true`,
    and `-0.0` satisfies `x >= 0.0` while failing `x > 0.0`. -/
def FpElseNanSoundProp : Prop :=
  (∀ x : FpVal, x.ieeeGeZero = true → x.isNaN = false) ∧
  (∃ x : FpVal, x.ieeeGeZero = false ∧ x.isNaN = true) ∧
  (FpVal.negZero.ieeeGeZero = true ∧ FpVal.negZero.ieeeGtZero = false)

/-! ### Contract 3: Non-SSA Dominator GVN Soundness + 1-Reassignment Param Counterexample -/

inductive Stmt where
  | assign (v : Nat) (val : Nat)
  | inoutMut (v : Nat) (val : Nat)
  | arrayStore (v : Nat) (val : Nat)
  deriving DecidableEq, Repr

def Stmt.writes (s : Stmt) (x : Nat) : Bool :=
  match s with
  | .assign v _ => v == x
  | .inoutMut v _ => v == x
  | .arrayStore v _ => v == x

def execStmt (env : Nat → Nat) (s : Stmt) : Nat → Nat :=
  match s with
  | .assign v val => fun k => if k == v then val else env k
  | .inoutMut v val => fun k => if k == v then val else env k
  | .arrayStore v val => fun k => if k == v then val else env k

def execTrace (env : Nat → Nat) : List Stmt → (Nat → Nat)
  | [] => env
  | s :: rest => execTrace (execStmt env s) rest

def countWrites (tr : List Stmt) (x : Nat) : Nat :=
  tr.foldl (fun acc s => if s.writes x then acc + 1 else acc) 0

/-- Total defs including initial parameter/dominator definition `1 + countWrites tr x`.
    If `totalDefs = 1` (zero intervening writes along `tr`), any pure binary expression `f (env x) (env y)`
    at dominator `d` equals `f (env' x) (env' y)` at dominated point `u`. -/
def NonSsaGvnSoundProp : Prop :=
  (∀ (env : Nat → Nat) (tr : List Stmt) (x y : Nat) (f : Nat → Nat → Nat),
    1 + countWrites tr x = 1 →
    1 + countWrites tr y = 1 →
    f (execTrace env tr x) (execTrace env tr y) = f (env x) (env y)) ∧
  -- Negative counterexample (`P0-TRAP-08`): a parameter reassigned once in `tr` (`countWrites = 1`, `totalDefs = 2`)
  -- changes value and makes naive `defs_in_insts == 1` GVN unsound.
  (∃ (env : Nat → Nat) (tr : List Stmt) (x : Nat),
    countWrites tr x = 1 ∧ execTrace env tr x ≠ env x)

/-! ### Contract 4: ARM64 `d8..d15` Frame Alignment & 4-Region Pairwise Disjointness (`P0-TRAP-05`) -/

def align16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

structure Arm64FrameLayout where
  gprSaveCount : Nat
  fpSaveCount : Nat
  localsBytes : Nat
  deriving DecidableEq, Repr

def Arm64FrameLayout.gprOff (_ : Arm64FrameLayout) : Nat := 16
def Arm64FrameLayout.gprEnd (l : Arm64FrameLayout) : Nat := 16 + 8 * l.gprSaveCount
def Arm64FrameLayout.fpOff (l : Arm64FrameLayout) : Nat := align16 l.gprEnd
def Arm64FrameLayout.fpEnd (l : Arm64FrameLayout) : Nat := l.fpOff + 8 * l.fpSaveCount
def Arm64FrameLayout.localsOff (l : Arm64FrameLayout) : Nat := align16 l.fpEnd
def Arm64FrameLayout.localsEnd (l : Arm64FrameLayout) : Nat := l.localsOff + l.localsBytes
def Arm64FrameLayout.frameSize (l : Arm64FrameLayout) : Nat := align16 l.localsEnd

/-- All 4 ARM64 frame regions `[0,16)`, `[gprOff,gprEnd)`, `[fpOff,fpEnd)`, `[localsOff,localsEnd)`
    are pairwise ordered/disjoint, fit inside `frameSize`, and `frameSize % 16 = 0`
    (explicitly outlawing `vreg_off = 16` colliding with `callee_save_off = 16` when `gprSaveCount > 0`). -/
def Arm64FpFrameAlignProp : Prop :=
  ∀ l : Arm64FrameLayout,
    l.fpSaveCount ≤ 8 →
    l.frameSize % 16 = 0 ∧
    16 ≤ l.gprOff ∧
    l.gprOff ≤ l.gprEnd ∧
    l.gprEnd ≤ l.fpOff ∧
    l.fpOff ≤ l.fpEnd ∧
    l.fpEnd ≤ l.localsOff ∧
    l.localsOff ≤ l.localsEnd ∧
    l.localsEnd ≤ l.frameSize ∧
    (l.gprSaveCount > 0 → l.localsOff > 16)

/-! ### Contract 5: Non-Tautological Pure `TestConeSpec` Projection Soundness + Counterexamples -/

structure MiniFn where
  bodyVal : Nat
  rodataIdx : Nat
  callee : Option Nat
  hasOsCall : Bool
  hasExtern : Bool
  deriving DecidableEq, Repr

structure MiniModule where
  funcs : Nat → Option MiniFn
  rodata : Nat → Nat
  hostWorld : Nat

/-- Step-indexed semantics of a function call cone inside `MiniModule`. -/
def evalCone : Nat → MiniModule → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, m, fid =>
    match m.funcs fid with
    | none => 0
    | some f =>
      let base := f.bodyVal + m.rodata f.rodataIdx
      let ioTerm := if f.hasOsCall || f.hasExtern then m.hostWorld else 0
      let sub := match f.callee with
        | none => 0
        | some cid => evalCone fuel m cid
      base + ioTerm + sub

/-- Call-closed predicate on a reachable set `reach : Nat → Bool`. -/
def CallClosed (m : MiniModule) (reach : Nat → Bool) : Prop :=
  ∀ fid f cid, reach fid = true → m.funcs fid = some f → f.callee = some cid → reach cid = true

/-- Pure cone predicate: zero `OsCall` and zero `is_extern` anywhere in `reach`. -/
def PureCone (m : MiniModule) (reach : Nat → Bool) : Prop :=
  ∀ fid f, reach fid = true → m.funcs fid = some f → f.hasOsCall = false ∧ f.hasExtern = false

/-- Canonical cone agreement: identical reachable `funcs` AND identical inlined `rodata` values
    (while allowing arbitrary differences in unreachable functions and `hostWorld`). -/
def ConeEq (m1 m2 : MiniModule) (reach : Nat → Bool) : Prop :=
  ∀ fid, reach fid = true →
    m1.funcs fid = m2.funcs fid ∧
    (∀ f, m1.funcs fid = some f → m1.rodata f.rodataIdx = m2.rodata f.rodataIdx)

/-- Soundness of pure canonical cone projection + negative counterexamples for missing `rodata` and `hasOsCall = true`. -/
def ConeCacheSoundProp : Prop :=
  (∀ (fuel : Nat) (m1 m2 : MiniModule) (reach : Nat → Bool) (root : Nat),
    reach root = true →
    CallClosed m1 reach →
    PureCone m1 reach →
    ConeEq m1 m2 reach →
    evalCone fuel m1 root = evalCone fuel m2 root) ∧
  -- Counterexample 1: omitting `rodata` from the cone digest is unsound.
  (∃ (m1 m2 : MiniModule) (root : Nat),
    m1.funcs root = m2.funcs root ∧
    (∀ f, m1.funcs root = some f → f.hasOsCall = false ∧ f.hasExtern = false ∧ f.callee = none) ∧
    evalCone 2 m1 root ≠ evalCone 2 m2 root) ∧
  -- Counterexample 2: caching an impure `hasOsCall = true` cone across `hostWorld` changes is unsound.
  (∃ (m1 m2 : MiniModule) (reach : Nat → Bool) (root : Nat),
    reach root = true ∧
    CallClosed m1 reach ∧
    ConeEq m1 m2 reach ∧
    evalCone 2 m1 root ≠ evalCone 2 m2 root)

end RaisinFormal.V26Occam
