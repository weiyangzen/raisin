-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Wave-27 (`VER-028`): Machine-Checked Lean 4.29 Soundness Proofs for `v1.6-blas-roofline` Contracts.
-- Proves ALL 5 frozen contracts in read-only `Specs.Contracts.V27BlasRooflineContracts`:
--   0 sorry, 0 custom axiom, 0 native_decide ({propext, Quot.sound} only).

import Specs.Contracts.V27BlasRooflineContracts

namespace Proofs.V27BlasRooflineSoundness

open Specs.Contracts.V27BlasRoofline

/-- Proof 1: Non-FMA Auto-Vectorization Lane-Exactness (`vmulpd`+`vaddpd` chunking matches scalar). -/
theorem lane_axpy_chunk_sound : LaneAxpyChunkProp := by
  intro α mul add a b1 b2 c1 c2 hlen
  unfold laneAxpy
  rw [List.zip_append hlen, List.map_append]

/-- Proof 2: Preheader Range-Guard Soundness for Vectorized Loops (`base + trip ≤ len` & `i < trip` => `base + i < len`). -/
theorem preheader_range_guard_sound : PreheaderRangeGuardProp := by
  intro base trip len i hsum hi
  omega

/-- Proof 3: Scaled SIB + Displacement Modular Address Identity (`BitVec 64`). -/
theorem sib_disp_ring_identity_sound : SibDispRingIdentityProp := by
  intro idx off scale
  exact BitVec.add_mul

/-- Proof 4: BMI1 `andn` Exact Bitvector Equivalence (`BitVec 32` & `BitVec 64`). -/
theorem bmi1_andn_equiv_sound : Bmi1AndnEquivProp := by
  constructor
  · intro a b
    have h1 : (0xFFFFFFFF#32) = BitVec.allOnes 32 := by decide
    rw [h1, BitVec.xor_allOnes]
  · intro a b
    have h2 : (0xFFFFFFFFFFFFFFFF#64) = BitVec.allOnes 64 := by decide
    rw [h2, BitVec.xor_allOnes]

/-- Proof 5: Commutative `dst == rhs` In-Place ALU Soundness (`BitVec 64`). -/
theorem commutative_inplace_alu_sound : CommutativeInPlaceAluProp := by
  intro x y
  refine ⟨BitVec.add_comm x y, BitVec.mul_comm x y, BitVec.and_comm x y, BitVec.or_comm x y, BitVec.xor_comm x y⟩

/-- Combined Wave-27 Master Soundness Theorem (`V27AllSoundProp`). -/
theorem v27_all_sound : V27AllSoundProp :=
  ⟨lane_axpy_chunk_sound,
   preheader_range_guard_sound,
   sib_disp_ring_identity_sound,
   bmi1_andn_equiv_sound,
   commutative_inplace_alu_sound⟩

#print axioms v27_all_sound

end Proofs.V27BlasRooflineSoundness
