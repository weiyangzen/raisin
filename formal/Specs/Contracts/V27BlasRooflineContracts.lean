-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Frozen Read-Only Wave-27 (`v1.6-blas-roofline`) Lean 4.29 Formal Contracts
-- Strictly outside `VER-028` `owned_paths` so proof workers cannot weaken specifications.

namespace Specs.Contracts.V27BlasRoofline

/-- 1. Non-FMA Auto-Vectorization Lane-Exactness Contract:
    Applying a lane-independent two-step binary kernel (`add (mul a b) c`) across
    `k` lanes produces the exact same sequence as scalar lane-by-lane execution
    (modeling IEEE-754 non-FMA `vmulpd` + `vaddpd` bit-exactness). -/
def laneAxpy {α : Type} (mul add : α → α → α) (a : α) (b c : List α) : List α :=
  (b.zip c).map (fun p => add p.2 (mul a p.1))

def LaneAxpyChunkProp : Prop :=
  ∀ {α : Type} (mul add : α → α → α) (a : α) (b1 b2 c1 c2 : List α),
    b1.length = c1.length →
    laneAxpy mul add a (b1 ++ b2) (c1 ++ c2) =
      laneAxpy mul add a b1 c1 ++ laneAxpy mul add a b2 c2

/-- 2. Preheader Range-Guard Soundness Contract for Vectorized Loops:
    When `base + trip <= len` without `Nat` overflow, every lane index `base + i`
    for `i < trip` is strictly in bounds `< len` (justifying hoisted bounds checks). -/
def PreheaderRangeGuardProp : Prop :=
  ∀ (base trip len i : Nat),
    base + trip ≤ len → i < trip → base + i < len

/-- 3. Scaled SIB + Displacement Modular Address Identity Contract (`BitVec 64`):
    Folding `((idx + off) * scale)` into `idx * scale + off * scale` is exact in
    `BitVec 64` (2's complement modular arithmetic) for any scale `{1, 2, 4, 8}`. -/
def SibDispRingIdentityProp : Prop :=
  ∀ (idx off scale : BitVec 64),
    (idx + off) * scale = idx * scale + off * scale

/-- 4. BMI1 `andn` Exact Bitvector Equivalence Contract (`BitVec 32` & `BitVec 64`):
    `andn(a, b) = (~~~a) &&& b` is bit-identical to `((a ^^^ mask_all_ones) &&& b)`
    used in SHA-256 `Ch(e, f, g)` lowering. -/
def Bmi1AndnEquivProp : Prop :=
  (∀ (a b : BitVec 32), (~~~a) &&& b = (a ^^^ (0xFFFFFFFF#32)) &&& b) ∧
  (∀ (a b : BitVec 64), (~~~a) &&& b = (a ^^^ (0xFFFFFFFFFFFFFFFF#64)) &&& b)

/-- 5. Commutative `dst == rhs` In-Place ALU Soundness Contract (`BitVec 64`):
    Swapping operands when `dst == rhs` on `add`, `mul`, `and`, `or`, `xor`
    preserves exact 64-bit results. -/
def CommutativeInPlaceAluProp : Prop :=
  ∀ (x y : BitVec 64),
    (x + y = y + x) ∧
    (x * y = y * x) ∧
    ((x &&& y) = (y &&& x)) ∧
    ((x ||| y) = (y ||| x)) ∧
    ((x ^^^ y) = (y ^^^ x))

/-- Combined Wave-27 Master Conjunction Contract. -/
def V27AllSoundProp : Prop :=
  LaneAxpyChunkProp ∧
  PreheaderRangeGuardProp ∧
  SibDispRingIdentityProp ∧
  Bmi1AndnEquivProp ∧
  CommutativeInPlaceAluProp

end Specs.Contracts.V27BlasRoofline
