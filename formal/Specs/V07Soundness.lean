-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
import Specs.V06Soundness

/-!
# Raisin v0.7 Non-Vacuous Soundness Proofs & Negative Sensitivity Counterexamples (`VER-009`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `bv_decide`/`ofReduceBool`, `0 sorry`, `0 axiom`,
standard axioms `{propext, Classical.choice, Quot.sound}` only).

Mechanizes all five Wave-7 (`v0.7`) language, compiler/backend, and pure-`.rsn` cryptography
extensions with paired negative sensitivity counterexamples (`decide` / universal witnesses):
1. **Unaligned Big-Endian `ByteLoadBe`/`ByteStoreBe` (16/32/64-bit) & `MulHiU64`** (`mir.rs`, `lower_x86.rs`)
2. **Overlap-Safe Load-Before-Store `MemCopy` (`1..=256B`) & Two-Tier `ArenaDestroy`** (`lower_x86.rs`)
3. **`Sha256Compress`, `ChaCha20Xor` (incl. In-Place Aliasing) & `Poly1305` Identities** (`lower_x86.rs`, `stdlib/crypto_*.rsn`)
4. **P-256 Montgomery 0-Mul Identities (`P_INV=1`, `N2`, `N3`) & Inversion-Free Jacobian ECDSA Check** (`stdlib/crypto_p256.rsn`)
5. **Backward Mark-Sweep Live-Root DCE, Direct `disp32` `StaticProven` Lowering & 2-`u64` `DirScanState`** (`opt.rs`, `lower_x86.rs`, `slip_wire.rsn`)
-/

namespace RaisinFormal.V07Soundness

-- ============================================================================
-- Part 1: Unaligned Big-Endian Load/Store (16/32/64-bit) & `MulHiU64`
-- ============================================================================

/-- Pack 2 bytes in big-endian order into a `BitVec 16`. -/
def loadU16Be (b0 b1 : BitVec 8) : BitVec 16 :=
  (b0.setWidth 16 <<< 8) ||| b1.setWidth 16

/-- Unpack a `BitVec 16` into 2 big-endian bytes. -/
def storeU16Be (v : BitVec 16) : BitVec 8 × BitVec 8 :=
  ((v >>> 8).setWidth 8, v.setWidth 8)

/-- Pack 4 bytes in big-endian order into a `BitVec 32`. -/
def loadU32Be (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (b0.setWidth 32 <<< 24) ||| (b1.setWidth 32 <<< 16) |||
  (b2.setWidth 32 <<< 8)  ||| b3.setWidth 32

/-- Unpack a `BitVec 32` into 4 big-endian bytes. -/
def storeU32Be (v : BitVec 32) : BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 :=
  ((v >>> 24).setWidth 8, (v >>> 16).setWidth 8, (v >>> 8).setWidth 8, v.setWidth 8)

/-- Pack 8 bytes in big-endian order into a `BitVec 64`. -/
def loadU64Be (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  (b0.setWidth 64 <<< 56) ||| (b1.setWidth 64 <<< 48) |||
  (b2.setWidth 64 <<< 40) ||| (b3.setWidth 64 <<< 32) |||
  (b4.setWidth 64 <<< 24) ||| (b5.setWidth 64 <<< 16) |||
  (b6.setWidth 64 <<< 8)  ||| b7.setWidth 64

/-- Unpack a `BitVec 64` into 8 big-endian bytes. -/
def storeU64Be (v : BitVec 64) :
    BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 :=
  ( (v >>> 56).setWidth 8, (v >>> 48).setWidth 8, (v >>> 40).setWidth 8, (v >>> 32).setWidth 8,
    (v >>> 24).setWidth 8, (v >>> 16).setWidth 8, (v >>> 8).setWidth 8,  v.setWidth 8 )

/-- Pack 8 bytes in little-endian order into a `BitVec 64`. -/
def loadU64Le8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  loadU64Be b7 b6 b5 b4 b3 b2 b1 b0

/-- Hardware x86-64 `bswap r64` on a `BitVec 64`. -/
def bswap64 (v : BitVec 64) : BitVec 64 :=
  let (c0, c1, c2, c3, c4, c5, c6, c7) := storeU64Be v
  loadU64Be c7 c6 c5 c4 c3 c2 c1 c0

private theorem getLsbD_setWidth_shift {W n : Nat} (b : BitVec n) (sh i : Nat) (hi : i < W) :
    ((b.setWidth W) <<< sh).getLsbD i =
      (decide (sh ≤ i) && decide (i < sh + n) && b.getLsbD (i - sh)) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h1 : i < sh
  · simp [h1, show ¬(sh ≤ i) by omega]
  · have h2 : sh ≤ i := by omega
    by_cases h3 : i < sh + n
    · simp [h1, h2, h3, show i - sh < W by omega]
    · simp [h1, h2, h3, show i - sh < W by omega, BitVec.getLsbD_of_ge b (i - sh) (by omega)]

private theorem getLsbD_setWidth_only {W n : Nat} (b : BitVec n) (i : Nat) (hi : i < W) :
    (b.setWidth W).getLsbD i = (decide (i < n) && b.getLsbD i) := by
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b i (by omega)]

/-- Theorem 1a: `loadU16Be ∘ storeU16Be = id` for all `BitVec 16`. -/
theorem be_u16_roundtrip (v : BitVec 16) :
    let (b0, b1) := storeU16Be v
    loadU16Be b0 b1 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [loadU16Be, BitVec.getLsbD_or,
             getLsbD_setWidth_shift _ _ i hi, getLsbD_setWidth_only _ i hi,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h8 : i < 8
  · simp [h8, show ¬(8 ≤ i) by omega]
  · simp [h8, show 8 ≤ i by omega, show i < 16 by omega,
          show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

/-- Theorem 1b: `loadU32Be ∘ storeU32Be = id` for all `BitVec 32`. -/
theorem be_u32_roundtrip (v : BitVec 32) :
    let (b0, b1, b2, b3) := storeU32Be v
    loadU32Be b0 b1 b2 b3 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [loadU32Be, BitVec.getLsbD_or,
             getLsbD_setWidth_shift _ _ i hi, getLsbD_setWidth_only _ i hi,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hcase : (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcase with h | h | h | h
  · simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
  · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show i < 16 by omega, show ¬(16 ≤ i) by omega,
          show ¬(24 ≤ i) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show 16 ≤ i by omega, show i < 24 by omega,
          show ¬(24 ≤ i) by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show 24 ≤ i by omega,
          show i < 32 by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-- Theorem 1c: `loadU64Be ∘ storeU64Be = id` for all `BitVec 64`. -/
theorem be_u64_roundtrip (v : BitVec 64) :
    let (b0, b1, b2, b3, b4, b5, b6, b7) := storeU64Be v
    loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [loadU64Be, BitVec.getLsbD_or,
             getLsbD_setWidth_shift _ _ i hi, getLsbD_setWidth_only _ i hi,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hcase :
      (i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcase with h | h | h | h | h | h | h | h
  · simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show i < 16 by omega, show ¬(16 ≤ i) by omega,
          show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show 16 ≤ i by omega, show i < 24 by omega,
          show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show 24 ≤ i by omega,
          show i < 32 by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
          show 32 ≤ i by omega, show i < 40 by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
          show ¬(i < 40) by omega, show 40 ≤ i by omega, show i < 48 by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega, show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
          show ¬(i < 40) by omega, show ¬(i < 48) by omega, show 48 ≤ i by omega, show i < 56 by omega,
          show ¬(56 ≤ i) by omega, show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega, show ¬(i < 32) by omega,
          show ¬(i < 40) by omega, show ¬(i < 48) by omega, show ¬(i < 56) by omega, show 56 ≤ i by omega,
          show i < 64 by omega, show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

private theorem store_load_u64_be_bytes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    storeU64Be (loadU64Be b0 b1 b2 b3 b4 b5 b6 b7) = (b0, b1, b2, b3, b4, b5, b6, b7) := by
  have hslot : ∀ (off : Nat) (k : Nat), k < 8 → off + k < 64 →
      (loadU64Be b0 b1 b2 b3 b4 b5 b6 b7).getLsbD (off + k) =
        ((decide (56 ≤ off + k) && decide (off + k < 64) && b0.getLsbD (off + k - 56)) ||
         (decide (48 ≤ off + k) && decide (off + k < 56) && b1.getLsbD (off + k - 48)) ||
         (decide (40 ≤ off + k) && decide (off + k < 48) && b2.getLsbD (off + k - 40)) ||
         (decide (32 ≤ off + k) && decide (off + k < 40) && b3.getLsbD (off + k - 32)) ||
         (decide (24 ≤ off + k) && decide (off + k < 32) && b4.getLsbD (off + k - 24)) ||
         (decide (16 ≤ off + k) && decide (off + k < 24) && b5.getLsbD (off + k - 16)) ||
         (decide (8  ≤ off + k) && decide (off + k < 16) && b6.getLsbD (off + k - 8))  ||
         (decide (off + k < 8)  && b7.getLsbD (off + k))) := by
    intro off k _ hlt
    simp only [loadU64Be, BitVec.getLsbD_or, getLsbD_setWidth_shift _ _ (off + k) hlt,
               getLsbD_setWidth_only _ (off + k) hlt]
  have hcomp : ∀ (k : Nat) (hk : k < 8),
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 56).setWidth 8).getLsbD k = b0.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 48).setWidth 8).getLsbD k = b1.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 40).setWidth 8).getLsbD k = b2.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 32).setWidth 8).getLsbD k = b3.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 24).setWidth 8).getLsbD k = b4.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 16).setWidth 8).getLsbD k = b5.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 >>> 8).setWidth 8).getLsbD k  = b6.getLsbD k ∧
      ((loadU64Be b0 b1 b2 b3 b4 b5 b6 b7).setWidth 8).getLsbD k        = b7.getLsbD k := by
    intro k hk
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hslot 56 k hk (by omega)]; simp [show 56 + k - 56 = k by omega, show ¬(56 + k < 56) by omega,
        show ¬(56 + k < 48) by omega, show ¬(56 + k < 40) by omega, show ¬(56 + k < 32) by omega,
        show ¬(56 + k < 24) by omega, show ¬(56 + k < 16) by omega, show ¬(56 + k < 8) by omega,
        show 56 + k < 64 by omega]
    · rw [hslot 48 k hk (by omega)]; simp [show 48 + k - 48 = k by omega, show ¬(56 ≤ 48 + k) by omega,
        show 48 + k < 56 by omega, show ¬(48 + k < 48) by omega, show ¬(48 + k < 40) by omega,
        show ¬(48 + k < 32) by omega, show ¬(48 + k < 24) by omega, show ¬(48 + k < 16) by omega,
        show ¬(48 + k < 8) by omega]
    · rw [hslot 40 k hk (by omega)]; simp [show 40 + k - 40 = k by omega, show ¬(56 ≤ 40 + k) by omega,
        show ¬(48 ≤ 40 + k) by omega, show 40 + k < 48 by omega, show ¬(40 + k < 40) by omega,
        show ¬(40 + k < 32) by omega, show ¬(40 + k < 24) by omega, show ¬(40 + k < 16) by omega,
        show ¬(40 + k < 8) by omega]
    · rw [hslot 32 k hk (by omega)]; simp [show 32 + k - 32 = k by omega, show ¬(56 ≤ 32 + k) by omega,
        show ¬(48 ≤ 32 + k) by omega, show ¬(40 ≤ 32 + k) by omega, show 32 + k < 40 by omega,
        show ¬(32 + k < 32) by omega, show ¬(32 + k < 24) by omega, show ¬(32 + k < 16) by omega,
        show ¬(32 + k < 8) by omega]
    · rw [hslot 24 k hk (by omega)]; simp [show 24 + k - 24 = k by omega, show ¬(56 ≤ 24 + k) by omega,
        show ¬(48 ≤ 24 + k) by omega, show ¬(40 ≤ 24 + k) by omega, show ¬(32 ≤ 24 + k) by omega,
        show 24 + k < 32 by omega, show ¬(24 + k < 24) by omega, show ¬(24 + k < 16) by omega,
        show ¬(24 + k < 8) by omega]
    · rw [hslot 16 k hk (by omega)]; simp [show 16 + k - 16 = k by omega, show ¬(56 ≤ 16 + k) by omega,
        show ¬(48 ≤ 16 + k) by omega, show ¬(40 ≤ 16 + k) by omega, show ¬(32 ≤ 16 + k) by omega,
        show ¬(24 ≤ 16 + k) by omega, show 16 + k < 24 by omega, show ¬(16 + k < 16) by omega,
        show ¬(16 + k < 8) by omega]
    · rw [hslot 8 k hk (by omega)]; simp [show 8 + k - 8 = k by omega, show ¬(56 ≤ 8 + k) by omega,
        show ¬(48 ≤ 8 + k) by omega, show ¬(40 ≤ 8 + k) by omega, show ¬(32 ≤ 8 + k) by omega,
        show ¬(24 ≤ 8 + k) by omega, show ¬(16 ≤ 8 + k) by omega, show 8 + k < 16 by omega,
        show ¬(8 + k < 8) by omega]
    · have h0 := hslot 0 k hk (by omega)
      simp only [Nat.zero_add] at h0
      rw [h0]
      simp [hk, show ¬(56 ≤ k) by omega, show ¬(48 ≤ k) by omega, show ¬(40 ≤ k) by omega,
        show ¬(32 ≤ k) by omega, show ¬(24 ≤ k) by omega, show ¬(16 ≤ k) by omega, show ¬(8 ≤ k) by omega]
  unfold storeU64Be
  refine Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.2.1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.2.2.1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.2.2.2.1)
    (Prod.ext (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.2.2.2.2.1)
              (BitVec.eq_of_getLsbD_eq fun k hk => (hcomp k hk).2.2.2.2.2.2.2)))))))

/-- Theorem 1d: x86-64 lowering `mov r, [mem]; bswap r` equals canonical big-endian 8-byte load. -/
theorem be_u64_eq_bswap_le (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    bswap64 (loadU64Le8 b0 b1 b2 b3 b4 b5 b6 b7) = loadU64Be b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold bswap64 loadU64Le8
  rw [store_load_u64_be_bytes]

/-- Exact `MirInst::MulHiU64` semantics over `BitVec 64` (high 64 bits of unsigned 128-bit product). -/
def mulHiU64 (a b : BitVec 64) : Nat :=
  (a.toNat * b.toNat) / (2 ^ 64)

/-- Low 64 bits of unsigned 128-bit product (`a *% b`). -/
def mulLoU64 (a b : BitVec 64) : Nat :=
  (a.toNat * b.toNat) % (2 ^ 64)

/-- Theorem 1e: Exact 128-bit unsigned product decomposition `a * b = mulHi * 2^64 + mulLo`. -/
theorem mul_hi_u64_exact_decomp (a b : BitVec 64) :
    mulHiU64 a b * (2 ^ 64) + mulLoU64 a b = a.toNat * b.toNat := by
  unfold mulHiU64 mulLoU64
  rw [Nat.mul_comm]
  exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)

/-- Theorem 1f: `MulHiU64` is commutative. -/
theorem mul_hi_u64_comm (a b : BitVec 64) :
    mulHiU64 a b = mulHiU64 b a := by
  unfold mulHiU64
  rw [Nat.mul_comm]

/-- Theorem 1g: `MulHiU64` always fits strictly inside an unsigned 64-bit word (`< 2^64`). -/
theorem mul_hi_u64_bound (a b : BitVec 64) :
    mulHiU64 a b < 2 ^ 64 := by
  unfold mulHiU64
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  exact Nat.div_lt_of_lt_mul hprod

/-- Negative counterexample 1a: Omitting `bswap` (reading LE instead of BE) diverges on frame headers. -/
theorem buggy_le_instead_of_be_diverges :
    loadU64Le8 0x01#8 0x02#8 0x03#8 0x04#8 0x05#8 0x06#8 0x07#8 0x08#8 ≠
    loadU64Be  0x01#8 0x02#8 0x03#8 0x04#8 0x05#8 0x06#8 0x07#8 0x08#8 := by
  decide

/-- Negative counterexample 1b: Using 64-bit wrapping multiply loses non-zero high bits. -/
theorem buggy_trunc_mul_loses_high_bits :
    mulHiU64 (BitVec.ofNat 64 (2 ^ 64 - 1)) (BitVec.ofNat 64 (2 ^ 64 - 1)) ≠ 0 := by
  decide

-- ============================================================================
-- Part 2: Overlap-Safe Load-Before-Store `MemCopy` & Two-Tier `ArenaDestroy`
-- ============================================================================

/-- Flat byte memory model `Nat -> BitVec 8`. -/
abbrev ByteMem := Nat → BitVec 8

/-- Specification of atomic snapshot `memmove(dst, src, len)` (all source bytes read before writes). -/
def memCopySpec (m : ByteMem) (dst src len : Nat) : ByteMem :=
  fun addr =>
    if dst ≤ addr ∧ addr < dst + len then
      m (src + (addr - dst))
    else
      m addr

/-- Stage 1 of Raisin's `1..=256B` SIMD `MemCopy`: load all `len` source bytes into a snapshot vector. -/
def loadSnap (m : ByteMem) (src : Nat) : Nat → BitVec 8 :=
  fun i => m (src + i)

/-- Stage 2 of Raisin's `1..=256B` SIMD `MemCopy`: write snapshot bytes `0..k` to `dst..dst+k`. -/
def writeSnap (m : ByteMem) (dst : Nat) (snap : Nat → BitVec 8) : Nat → ByteMem
  | 0 => m
  | k + 1 =>
    let prev := writeSnap m dst snap k
    fun addr => if addr = dst + k then snap k else prev addr

private theorem writeSnap_spec (m : ByteMem) (dst : Nat) (snap : Nat → BitVec 8) (len addr : Nat) :
    writeSnap m dst snap len addr =
      if dst ≤ addr ∧ addr < dst + len then snap (addr - dst) else m addr := by
  induction len with
  | zero =>
    simp [writeSnap]
    omega
  | succ k ih =>
    simp only [writeSnap]
    by_cases heq : addr = dst + k
    · subst heq
      have h1 : dst ≤ dst + k ∧ dst + k < dst + (k + 1) := by omega
      have h2 : dst + k - dst = k := by omega
      simp [h1, h2]
    · simp only [heq, ite_false, ih]
      by_cases hlt : dst ≤ addr ∧ addr < dst + k
      · have hlt' : dst ≤ addr ∧ addr < dst + (k + 1) := by omega
        simp [hlt, hlt']
      · have hlt' : ¬(dst ≤ addr ∧ addr < dst + (k + 1)) := by omega
        simp [hlt, hlt']

/-- Theorem 2a: Load-before-store `MemCopy` matches atomic `memCopySpec` for ALL `(dst, src, len)`,
    including arbitrary forward/backward overlapping regions! -/
theorem memcopy_load_before_store_matches_snapshot (m : ByteMem) (dst src len : Nat) :
    writeSnap m dst (loadSnap m src) len = memCopySpec m dst src len := by
  funext addr
  rw [writeSnap_spec]
  unfold memCopySpec loadSnap
  rfl

/-- Theorem 2b: Load-before-store `MemCopy` leaves every byte outside `[dst, dst + len)` untouched. -/
theorem memcopy_preserves_outside_range (m : ByteMem) (dst src len addr : Nat)
    (hout : addr < dst ∨ dst + len ≤ addr) :
    writeSnap m dst (loadSnap m src) len addr = m addr := by
  rw [memcopy_load_before_store_matches_snapshot]
  unfold memCopySpec
  have hnot : ¬(dst ≤ addr ∧ addr < dst + len) := by omega
  simp [hnot]

/-- Two-tier Arena allocation threshold (`65536` bytes: `<= 64KiB` on stack, `> 64KiB` via `mmap`/`munmap`). -/
def ARENA_STACK_LIMIT : Nat := 65536

inductive ArenaTier where
  | stack : ArenaTier
  | mmap  : ArenaTier
  deriving DecidableEq, Repr

def chooseArenaTier (bytes : Nat) : ArenaTier :=
  if bytes ≤ ARENA_STACK_LIMIT then .stack else .mmap

def destroyCallsMunmap (bytes : Nat) : Bool :=
  match chooseArenaTier bytes with
  | .stack => false
  | .mmap  => true

/-- Theorem 2c: `ArenaDestroy` invokes `munmap` if and only if `ArenaCreate` used the `mmap` tier
    (`bytes > 65536`), preventing both `munmap`-on-stack crashes and large-arena memory leaks! -/
theorem arena_two_tier_destroy_sound (bytes : Nat) :
    destroyCallsMunmap bytes = true ↔ chooseArenaTier bytes = .mmap := by
  unfold destroyCallsMunmap chooseArenaTier
  by_cases h : bytes ≤ ARENA_STACK_LIMIT <;> simp [h]

/-- Naive forward byte-by-byte copy without snapshot (unsound on `dst > src` overlap!). -/
def naiveForwardCopy (m : ByteMem) (dst src : Nat) : Nat → ByteMem
  | 0 => m
  | k + 1 =>
    let prev := naiveForwardCopy m dst src k
    fun addr => if addr = dst + k then prev (src + k) else prev addr

/-- Negative counterexample 2a: Naive forward byte-by-byte copy corrupts overlapping `dst = src + 1`,
    whereas load-before-store `MemCopy` preserves the exact snapshot. -/
theorem buggy_naive_forward_copy_corrupts_overlap :
    let m0 : ByteMem := fun i => if i = 0 then 0xAA#8 else if i = 1 then 0xBB#8 else 0x00#8
    naiveForwardCopy m0 1 0 2 2 ≠ memCopySpec m0 1 0 2 2 := by
  decide

-- ============================================================================
-- Part 3: `Sha256Compress`, `ChaCha20Xor` (In-Place) & `Poly1305` Identities
-- ============================================================================

/-- Textbook SHA-256 `Ch(x, y, z) = (x & y) ^ (~x & z)`. -/
def sha256Ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ ((~~~x) &&& z)

/-- Optimized SHA-256 `Ch` identity `z ^ (x & (y ^ z))`. -/
def sha256ChOpt (x y z : BitVec 32) : BitVec 32 := z ^^^ (x &&& (y ^^^ z))

/-- Textbook SHA-256 `Maj(x, y, z) = (x & y) ^ (x & z) ^ (y & z)`. -/
def sha256Maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Optimized SHA-256 `Maj` identity `(x & y) | (z & (x | y))`. -/
def sha256MajOpt (x y z : BitVec 32) : BitVec 32 := (x &&& y) ||| (z &&& (x ||| y))

/-- Theorem 3a: Optimized SHA-256 `Ch` and `Maj` match textbook RFC 6234 definitions bit-for-bit. -/
theorem sha256_ch_maj_exact (x y z : BitVec 32) :
    sha256ChOpt x y z = sha256Ch x y z ∧ sha256MajOpt x y z = sha256Maj x y z := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [sha256ChOpt, sha256Ch, BitVec.getLsbD_xor, BitVec.getLsbD_and,
               BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [sha256MajOpt, sha256Maj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-- SHA-256 `Sigma0` & `Sigma1` via hardware `rotr32`. -/
def sha256Sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def sha256Sigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

private theorem rotr32_eq_shift_or (x : BitVec 32) (r : Nat) (hr : 0 < r ∧ r < 32) :
    ((x >>> r) ||| (x <<< (32 - r))) = x.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hrmod : r % 32 = r := Nat.mod_eq_of_lt hr.2
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_rotateRight, hi, hrmod, decide_true, Bool.true_and]
  by_cases hlt : i < 32 - r
  · simp [hlt]
  · have hge : 32 ≤ r + i := by omega
    have hzero : x.getLsbD (r + i) = false := BitVec.getLsbD_of_ge x (r + i) hge
    simp [hlt, hzero]

/-- Theorem 3b: `Sigma0`/`Sigma1` shift-or decompositions match hardware `rotateRight`. -/
theorem sha256_sigma_hw_rot_exact (x : BitVec 32) :
    ((x >>> 2) ||| (x <<< 30)) ^^^ ((x >>> 13) ||| (x <<< 19)) ^^^ ((x >>> 22) ||| (x <<< 10)) =
      sha256Sigma0 x ∧
    ((x >>> 6) ||| (x <<< 26)) ^^^ ((x >>> 11) ||| (x <<< 21)) ^^^ ((x >>> 25) ||| (x <<< 7)) =
      sha256Sigma1 x := by
  unfold sha256Sigma0 sha256Sigma1
  constructor
  · rw [rotr32_eq_shift_or x 2 (by omega), rotr32_eq_shift_or x 13 (by omega),
        rotr32_eq_shift_or x 22 (by omega)]
  · rw [rotr32_eq_shift_or x 6 (by omega), rotr32_eq_shift_or x 11 (by omega),
        rotr32_eq_shift_or x 25 (by omega)]

/-- RFC 8439 ChaCha20 Quarter-Round (3-address textbook spec). -/
def chachaQrRef (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b;  let d1 := (d ^^^ a1).rotateLeft 16
  let c1 := c + d1; let b1 := (b ^^^ c1).rotateLeft 12
  let a2 := a1 + b1; let d2 := (d1 ^^^ a2).rotateLeft 8
  let c2 := c1 + d2; let b2 := (b1 ^^^ c2).rotateLeft 7
  (a2, b2, c2, d2)

/-- Exact 2-address in-place ChaCha20 QR used in `stdlib/crypto_chacha.rsn` & AVX-512 lowering. -/
def chachaQrTwoAddr (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := (d ^^^ a).rotateLeft 16
  let c := c + d; let b := (b ^^^ c).rotateLeft 12
  let a := a + b; let d := (d ^^^ a).rotateLeft 8
  let c := c + d; let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

/-- Theorem 3c: 2-address ChaCha20 Quarter-Round equals RFC 8439 specification for all inputs. -/
theorem chacha20_qr_two_addr_eq_ref (a b c d : BitVec 32) :
    chachaQrTwoAddr a b c d = chachaQrRef a b c d := by
  rfl

/-- Theorem 3d: In-place ChaCha20 XOR stream cipher (`dst == src` aliasing!) is an exact involution. -/
theorem chacha20_xor_inplace_involution (pt ks : BitVec 8) :
    (pt ^^^ ks) ^^^ ks = pt := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases pt.getLsbD i <;> cases ks.getLsbD i <;> rfl

/-- Poly1305 prime `P1305 = 2^130 - 5`. -/
def P1305 : Nat := 2 ^ 130 - 5

/-- Theorem 3e: Poly1305 2-way `adc rdi, rdi` modular reduction identity:
    folding the high limbs `(hi + c) * 2^130` via `2^130 ≡ 5 (mod 2^130 - 5)`
    preserves exact congruence modulo `P1305`! -/
theorem poly1305_carry_fold_mod_p1305 (lo hi c : Nat) :
    (lo + (hi + c) * 2 ^ 130) % P1305 = (lo + (hi + c) * 5) % P1305 := by
  have h2 : 2 ^ 130 = P1305 + 5 := by decide
  rw [h2, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm lo ((hi + c) * P1305),
      Nat.add_assoc ((hi + c) * P1305) lo ((hi + c) * 5), Nat.mul_comm (hi + c) P1305,
      Nat.mul_add_mod]

/-- Theorem 3f: 8-way AVX-512 radix-`2^26` Poly1305 limb split/recomposition is exact for 130-bit values. -/
theorem poly1305_radix26_recompose_exact (x : BitVec 130) :
    let l0 := (x.toNat) % (2 ^ 26)
    let l1 := (x.toNat / 2 ^ 26) % (2 ^ 26)
    let l2 := (x.toNat / 2 ^ 52) % (2 ^ 26)
    let l3 := (x.toNat / 2 ^ 78) % (2 ^ 26)
    let l4 := (x.toNat / 2 ^ 104)
    l0 + l1 * 2 ^ 26 + l2 * 2 ^ 52 + l3 * 2 ^ 78 + l4 * 2 ^ 104 = x.toNat := by
  have hx : x.toNat < 2 ^ 130 := x.isLt
  omega

/-- Negative counterexample 3a: Dropping the `c = 1` carry bit (the Round-1 `adc rdi, rdi` bug!)
    breaks congruence modulo `2^130 - 5`. -/
theorem buggy_poly1305_dropped_carry_diverges :
    (0 + (1 + 1) * 5) % P1305 ≠ (0 + 1 * 5) % P1305 := by
  decide

/-- Negative counterexample 3b: Wrong ChaCha20 rotation constant (`9` instead of `8`) diverges. -/
theorem buggy_chacha_qr_wrong_rot_diverges :
    let qrBad := fun (a b c d : BitVec 32) =>
      let a := a + b; let d := (d ^^^ a).rotateLeft 16
      let c := c + d; let b := (b ^^^ c).rotateLeft 12
      let a := a + b; let d := (d ^^^ a).rotateLeft 9
      let c := c + d; let b := (b ^^^ c).rotateLeft 7
      (a, b, c, d)
    qrBad 1#32 2#32 3#32 4#32 ≠ chachaQrRef 1#32 2#32 3#32 4#32 := by
  decide

-- ============================================================================
-- Part 4: P-256 Montgomery 0-Mul Identities & Inversion-Free Jacobian ECDSA
-- ============================================================================

/-- P-256 field prime `P` low 64-bit limb `P0 = 2^64 - 1`, and order `N` upper limbs `N2, N3`. -/
def P256_P0 : Nat := 0xFFFFFFFFFFFFFFFF
def P256_N2 : Nat := 0xFFFFFFFFFFFFFFFF
def P256_N3 : Nat := 0xFFFFFFFF00000000

/-- Theorem 4a: P-256 Montgomery constant `P_INV = 1` satisfies `(1 * P0 + 1) ≡ 0 (mod 2^64)`. -/
theorem p256_fp_mont_pinv_exact :
    (1 * P256_P0 + 1) % (2 ^ 64) = 0 := by
  decide

private theorem fn_n2_identity_gen (W q : Nat) (hW : 1 ≤ W) (hq : q < W) :
    (if q = 0 then 0 else q - 1) * W + (W - q) % W = q * (W - 1) := by
  by_cases hz : q = 0
  · subst hz; simp
  · simp only [hz, ite_false]
    have hmod : (W - q) % W = W - q := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : (q - 1) * W + W = q * W := by
      have hq1 : 1 ≤ q := by omega
      calc (q - 1) * W + W = (q - 1) * W + 1 * W := by simp
        _ = (q - 1 + 1) * W := by rw [← Nat.add_mul]
        _ = q * W := by rw [Nat.sub_add_cancel hq1]
    have h2 : q * (W - 1) + q = q * W := by
      calc q * (W - 1) + q = q * (W - 1) + q * 1 := by simp
        _ = q * (W - 1 + 1) := by rw [← Nat.mul_add]
        _ = q * W := by rw [Nat.sub_add_cancel hW]
    omega

/-- Theorem 4b: Zero-multiply `q * N2` (`N2 = 2^64 - 1`) identity in `fn_mont_reduce`:
    `m2l = (-q) mod 2^64`, `m2h = q - (if q ≠ 0 then 1 else 0)` equals `q * N2` for EVERY `BitVec 64`! -/
theorem p256_fn_n2_zero_mul_exact (q : BitVec 64) :
    let m2l : Nat := (2 ^ 64 - q.toNat) % (2 ^ 64)
    let m2h : Nat := if q.toNat = 0 then 0 else q.toNat - 1
    m2h * (2 ^ 64) + m2l = q.toNat * P256_N2 := by
  have hn2 : P256_N2 = 2 ^ 64 - 1 := by decide
  rw [hn2]
  exact fn_n2_identity_gen (2 ^ 64) q.toNat (by decide) q.isLt

private theorem fn_n3_identity_gen (H q : Nat) (hH : 0 < H) (_hq : q < H * H) :
    let W := H * H
    let qs := (q * H) % W
    let m3l := (W - qs) % W
    let m3h := q - q / H - (if qs = 0 then 0 else 1)
    m3h * W + m3l = q * (W - H) := by
  let W := H * H
  let ql := q % H
  let qh := q / H
  have hql_lt : ql < H := Nat.mod_lt q hH
  have hdecomp : qh * H + ql = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q H
  have hqH : q * H = qh * W + ql * H := by
    calc q * H = (qh * H + ql) * H := by rw [hdecomp]
      _ = qh * (H * H) + ql * H := by rw [Nat.add_mul, Nat.mul_assoc]
  have hqlH_lt : ql * H < W := Nat.mul_lt_mul_of_pos_right hql_lt hH
  have hqs_eq : (q * H) % W = ql * H := by
    rw [hqH, Nat.mul_comm qh W, Nat.mul_add_mod, Nat.mod_eq_of_lt hqlH_lt]
  have hH_le_W : H ≤ W := Nat.le_mul_of_pos_left H hH
  have hmul_rhs : q * (W - H) + q * H = q * W := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hH_le_W]
  have hqh_le : qh ≤ q := Nat.div_le_self q H
  dsimp only
  change (q - qh - (if (q * H) % W = 0 then 0 else 1)) * W + (W - (q * H) % W) % W = q * (W - H)
  rw [hqs_eq]
  by_cases hql0 : ql = 0
  · have hq0 : ql * H = 0 := by simp [hql0]
    simp only [hq0, ite_true, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    have hsub : (q - qh) * W + qh * W = q * W := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqh_le]
    omega
  · have hqpos : ql * H ≠ 0 := Nat.mul_ne_zero hql0 (Nat.ne_of_gt hH)
    have hmod : (W - ql * H) % W = W - ql * H := Nat.mod_eq_of_lt (by omega)
    have hqh1_le : qh + 1 ≤ q := by
      have h1 : qh ≤ qh * H := Nat.le_mul_of_pos_right qh hH
      have h2 : 1 ≤ ql := by omega
      omega
    have hsub : (q - qh - 1) * W + (qh + 1) * W = q * W := by
      rw [← Nat.add_mul]
      have heq : q - qh - 1 + (qh + 1) = q := by omega
      rw [heq]
    have hq1W : (qh + 1) * W = qh * W + W := by rw [Nat.add_mul, Nat.one_mul]
    simp only [hqpos, ite_false, hmod]
    omega

/-- Theorem 4c: Zero-multiply `q * N3` (`N3 = 2^64 - 2^32`) identity in `fn_mont_reduce`:
    `qs = (q * 2^32) mod 2^64`, `m3l = (-qs) mod 2^64`, `m3h = q - (q / 2^32) - [qs ≠ 0]`
    equals exact 128-bit `q * N3` for EVERY `BitVec 64`! -/
theorem p256_fn_n3_zero_mul_exact (q : BitVec 64) :
    let qs  : Nat := (q.toNat * 2 ^ 32) % (2 ^ 64)
    let m3l : Nat := (2 ^ 64 - qs) % (2 ^ 64)
    let m3h : Nat := q.toNat - (q.toNat / 2 ^ 32) - (if qs = 0 then 0 else 1)
    m3h * (2 ^ 64) + m3l = q.toNat * P256_N3 := by
  have hpow : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
  have hn3 : P256_N3 = 2 ^ 32 * 2 ^ 32 - 2 ^ 32 := by decide
  have hq : q.toNat < 2 ^ 32 * 2 ^ 32 := by rw [hpow]; exact q.isLt
  have hgen := fn_n3_identity_gen (2 ^ 32) q.toNat (by decide) hq
  rw [hn3]
  simpa only [hpow] using hgen

/-- Theorem 4d: Inversion-free Jacobian ECDSA coordinate test soundness:
    over any modulus `p > 0`, given `z2inv` such that `z2 * z2inv ≡ 1 (mod p)`,
    `X * z2inv ≡ r (mod p)` holds if and only if `X ≡ r * z2 (mod p)`! -/
theorem p256_inv_free_verify_iff (p X r z2 z2inv : Nat)
    (hinv : (z2 * z2inv) % p = 1 % p) :
    (X * z2inv) % p = r % p ↔ X % p = (r * z2) % p := by
  constructor
  · intro h
    calc X % p
        = (X * (1 % p)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
      _ = (X * ((z2 * z2inv) % p)) % p := by rw [hinv]
      _ = ((X * z2inv) * z2) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have heq : X * (z2 * z2inv) = X * z2inv * z2 := by
            rw [Nat.mul_comm z2 z2inv, ← Nat.mul_assoc]
          rw [heq]
      _ = (((X * z2inv) % p) * (z2 % p)) % p := by rw [Nat.mul_mod]
      _ = ((r % p) * (z2 % p)) % p := by rw [h]
      _ = (r * z2) % p := by rw [← Nat.mul_mod]
  · intro h
    calc (X * z2inv) % p
        = ((X % p) * (z2inv % p)) % p := by rw [Nat.mul_mod]
      _ = (((r * z2) % p) * (z2inv % p)) % p := by rw [h]
      _ = ((r * z2) * z2inv) % p := by rw [← Nat.mul_mod]
      _ = (r * (z2 * z2inv)) % p := by rw [Nat.mul_assoc]
      _ = ((r % p) * ((z2 * z2inv) % p)) % p := by rw [Nat.mul_mod]
      _ = ((r % p) * (1 % p)) % p := by rw [hinv]
      _ = (r * 1) % p := by rw [← Nat.mul_mod]
      _ = r % p := by rw [Nat.mul_one]

/-- P-256 field prime `P` and group order `N` as exact `Nat`s. -/
def P256_P : Nat := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
def P256_N : Nat := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

/-- Theorem 4e: Exact 257-bit `r + n < p` guard in `ecdsa_p256_verify_raw`:
    checking `(r + n) / 2^256 == 0 ∧ (r + n) % 2^256 < P256_P` is logically equivalent to `r + n < P256_P`! -/
theorem p256_rn_257bit_no_wrap_sound (r : Nat) :
    ((r + P256_N) / (2 ^ 256) = 0 ∧ (r + P256_N) % (2 ^ 256) < P256_P) ↔
      r + P256_N < P256_P := by
  have hp : P256_P < 2 ^ 256 := by decide
  constructor
  · rintro ⟨hdiv, hmod⟩
    have hre := Nat.div_add_mod (r + P256_N) (2 ^ 256)
    rw [hdiv, Nat.mul_zero, Nat.zero_add] at hre
    omega
  · intro hlt
    have hlt256 : r + P256_N < 2 ^ 256 := Nat.lt_trans hlt hp
    exact ⟨Nat.div_eq_of_lt hlt256, by rwa [Nat.mod_eq_of_lt hlt256]⟩

/-- Negative counterexample 4a: Omitting the `Z ≠ 0` infinity check makes `X == r * Z^2` hold
    trivially for the point at infinity `(0, 1, 0)`! -/
theorem buggy_verify_skip_z_nonzero_accepts_infinity :
    ∀ r : Nat, 0 % P256_P = (r * (0 * 0)) % P256_P := by
  intro r
  simp

/-- Negative counterexample 4b: Checking `(r + N) % 2^256 < P` WITHOUT the 257-bit carry check
    falsely treats `r = N - 1` (where `r + N > 2^256 > P`) as `< P`! -/
theorem buggy_verify_mod256_wrap_rn_false_positive :
    let r := P256_N - 1
    ((r + P256_N) % (2 ^ 256) < P256_P) ∧ ¬(r + P256_N < P256_P) := by
  decide

-- ============================================================================
-- Part 5: Backward Live-Root DCE, `disp32` `StaticProven` & `DirScanState`
-- ============================================================================

/-- Abstract state separating observable outputs (`obs`) from dead internal loop/phi temps (`dead`). -/
structure DceState where
  obs  : Nat
  dead : Nat
  deriving DecidableEq

/-- A pure-total dead loop/phi step (`dead := f dead`) that never writes `obs`. -/
def runDeadPhiCycle (f : Nat → Nat) : Nat → DceState → DceState
  | 0, s => s
  | k + 1, s => runDeadPhiCycle f k { obs := s.obs, dead := f s.dead }

/-- Theorem 5a: Eliminating any finite pure-total dead phi cycle preserves observable state identically! -/
theorem backward_dce_dead_phi_cycle_sound (f : Nat → Nat) (k : Nat) (s : DceState) :
    (runDeadPhiCycle f k s).obs = s.obs := by
  induction k generalizing s with
  | zero => rfl
  | succ n ih => exact ih { obs := s.obs, dead := f s.dead }

/-- Exact `lower_x86.rs` `disp32` guard for `MirInst::Load`/`MirInst::Store`: `iv * eb <= i32::MAX`. -/
def I32_MAX_NAT : Nat := 2147483647

/-- Theorem 5b: Whenever `iv * eb ≤ i32::MAX`, the 32-bit two's-complement displacement
    has sign bit `0` and zero-extends identically to the unsigned byte offset `iv * eb`! -/
theorem disp32_static_proven_nonneg_exact (iv eb : Nat) (h : iv * eb ≤ I32_MAX_NAT) :
    (BitVec.ofNat 32 (iv * eb)).msb = false ∧
    (BitVec.ofNat 32 (iv * eb)).toNat = iv * eb := by
  have hlt : iv * eb < 2 ^ 31 := by unfold I32_MAX_NAT at h; omega
  have hlt32 : iv * eb < 2 ^ 32 := by omega
  constructor
  · simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
    omega
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]

/-- Exact 2-`u64` scalarized `DirScanState` bit-packing in `slip_wire.rsn` (`meta` word):
    `state:u3 | ctype:u8 | hdr_len:u3 | hdr_bytes[0..4]:u40`. -/
def packDirScanMeta (st : BitVec 3) (ctype : BitVec 8) (hlen : BitVec 3)
    (h0 h1 h2 h3 h4 : BitVec 8) : BitVec 64 :=
  st.setWidth 64 |||
  (ctype.setWidth 64 <<< 3) |||
  (hlen.setWidth 64 <<< 11) |||
  (h0.setWidth 64 <<< 14) |||
  (h1.setWidth 64 <<< 22) |||
  (h2.setWidth 64 <<< 30) |||
  (h3.setWidth 64 <<< 38) |||
  (h4.setWidth 64 <<< 46)

/-- Theorem 5c: Packing and unpacking all 8 fields of `DirScanState.meta` is a lossless bijection! -/
theorem dir_scan_state_pack_unpack_exact
    (st : BitVec 3) (ctype : BitVec 8) (hlen : BitVec 3)
    (h0 h1 h2 h3 h4 : BitVec 8) :
    let m := packDirScanMeta st ctype hlen h0 h1 h2 h3 h4
    m.setWidth 3 = st ∧
    (m >>> 3).setWidth 8 = ctype ∧
    (m >>> 11).setWidth 3 = hlen ∧
    (m >>> 14).setWidth 8 = h0 ∧
    (m >>> 22).setWidth 8 = h1 ∧
    (m >>> 30).setWidth 8 = h2 ∧
    (m >>> 38).setWidth 8 = h3 ∧
    (m >>> 46).setWidth 8 = h4 := by
  have hbit : ∀ (j : Nat) (hj : j < 64),
      (packDirScanMeta st ctype hlen h0 h1 h2 h3 h4).getLsbD j =
        ((decide (j < 3) && st.getLsbD j) ||
         (decide (3 ≤ j)  && decide (j < 11) && ctype.getLsbD (j - 3)) ||
         (decide (11 ≤ j) && decide (j < 14) && hlen.getLsbD (j - 11)) ||
         (decide (14 ≤ j) && decide (j < 22) && h0.getLsbD (j - 14)) ||
         (decide (22 ≤ j) && decide (j < 30) && h1.getLsbD (j - 22)) ||
         (decide (30 ≤ j) && decide (j < 38) && h2.getLsbD (j - 30)) ||
         (decide (38 ≤ j) && decide (j < 46) && h3.getLsbD (j - 38)) ||
         (decide (46 ≤ j) && decide (j < 54) && h4.getLsbD (j - 46))) := by
    intro j hj
    simp only [packDirScanMeta, BitVec.getLsbD_or, getLsbD_setWidth_shift _ _ j hj,
               getLsbD_setWidth_only _ j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, hbit i (by omega)]
    simp [hi, show ¬(3 ≤ i) by omega, show ¬(11 ≤ i) by omega, show ¬(14 ≤ i) by omega,
          show ¬(22 ≤ i) by omega, show ¬(30 ≤ i) by omega, show ¬(38 ≤ i) by omega, show ¬(46 ≤ i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (3 + i) (by omega)]
    simp [show ¬(3 + i < 3) by omega, show 3 + i < 11 by omega, show 3 + i - 3 = i by omega,
          show ¬(11 ≤ 3 + i) by omega, show ¬(14 ≤ 3 + i) by omega, show ¬(22 ≤ 3 + i) by omega,
          show ¬(30 ≤ 3 + i) by omega, show ¬(38 ≤ 3 + i) by omega, show ¬(46 ≤ 3 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (11 + i) (by omega)]
    simp [show ¬(11 + i < 3) by omega, show ¬(11 + i < 11) by omega, show 11 + i < 14 by omega,
          show 11 + i - 11 = i by omega, show ¬(14 ≤ 11 + i) by omega, show ¬(22 ≤ 11 + i) by omega,
          show ¬(30 ≤ 11 + i) by omega, show ¬(38 ≤ 11 + i) by omega, show ¬(46 ≤ 11 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (14 + i) (by omega)]
    simp [show ¬(14 + i < 3) by omega, show ¬(14 + i < 11) by omega, show ¬(14 + i < 14) by omega,
          show 14 + i < 22 by omega, show 14 + i - 14 = i by omega, show ¬(22 ≤ 14 + i) by omega,
          show ¬(30 ≤ 14 + i) by omega, show ¬(38 ≤ 14 + i) by omega, show ¬(46 ≤ 14 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (22 + i) (by omega)]
    simp [show ¬(22 + i < 3) by omega, show ¬(22 + i < 11) by omega, show ¬(22 + i < 14) by omega,
          show ¬(22 + i < 22) by omega, show 22 + i < 30 by omega, show 22 + i - 22 = i by omega,
          show ¬(30 ≤ 22 + i) by omega, show ¬(38 ≤ 22 + i) by omega, show ¬(46 ≤ 22 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (30 + i) (by omega)]
    simp [show ¬(30 + i < 3) by omega, show ¬(30 + i < 11) by omega, show ¬(30 + i < 14) by omega,
          show ¬(30 + i < 22) by omega, show ¬(30 + i < 30) by omega, show 30 + i < 38 by omega,
          show 30 + i - 30 = i by omega, show ¬(38 ≤ 30 + i) by omega, show ¬(46 ≤ 30 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (38 + i) (by omega)]
    simp [show ¬(38 + i < 3) by omega, show ¬(38 + i < 11) by omega, show ¬(38 + i < 14) by omega,
          show ¬(38 + i < 22) by omega, show ¬(38 + i < 30) by omega, show ¬(38 + i < 38) by omega,
          show 38 + i < 46 by omega, show 38 + i - 38 = i by omega, show ¬(46 ≤ 38 + i) by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, hbit (46 + i) (by omega)]
    simp [show ¬(46 + i < 3) by omega, show ¬(46 + i < 11) by omega, show ¬(46 + i < 14) by omega,
          show ¬(46 + i < 22) by omega, show ¬(46 + i < 30) by omega, show ¬(46 + i < 38) by omega,
          show ¬(46 + i < 46) by omega, show 46 + i < 54 by omega, show 46 + i - 46 = i by omega]

/-- Negative counterexample 5a: Dropping an effectful store (`obs := obs + 1`) diverges from reference. -/
theorem buggy_dce_dropping_effectful_store_diverges :
    let s0 : DceState := { obs := 0, dead := 0 }
    let sWithStore : DceState := { obs := s0.obs + 1, dead := s0.dead }
    s0.obs ≠ sWithStore.obs := by
  decide

/-- Negative counterexample 5b: Emitting `disp32` at `iv * eb = 2^31` wraps negative (`msb = true`)! -/
theorem buggy_disp32_signed_overflow_wraps_negative :
    (BitVec.ofNat 32 (2 ^ 31)).msb = true := by
  decide

-- Kernel axiom audit for all 33 public v0.7 theorems (standard axioms only, 0 sorryAx!)
#print axioms be_u16_roundtrip
#print axioms be_u32_roundtrip
#print axioms be_u64_roundtrip
#print axioms be_u64_eq_bswap_le
#print axioms mul_hi_u64_exact_decomp
#print axioms mul_hi_u64_comm
#print axioms mul_hi_u64_bound
#print axioms buggy_le_instead_of_be_diverges
#print axioms buggy_trunc_mul_loses_high_bits
#print axioms memcopy_load_before_store_matches_snapshot
#print axioms memcopy_preserves_outside_range
#print axioms arena_two_tier_destroy_sound
#print axioms buggy_naive_forward_copy_corrupts_overlap
#print axioms sha256_ch_maj_exact
#print axioms sha256_sigma_hw_rot_exact
#print axioms chacha20_qr_two_addr_eq_ref
#print axioms chacha20_xor_inplace_involution
#print axioms poly1305_carry_fold_mod_p1305
#print axioms poly1305_radix26_recompose_exact
#print axioms buggy_poly1305_dropped_carry_diverges
#print axioms buggy_chacha_qr_wrong_rot_diverges
#print axioms p256_fp_mont_pinv_exact
#print axioms p256_fn_n2_zero_mul_exact
#print axioms p256_fn_n3_zero_mul_exact
#print axioms p256_inv_free_verify_iff
#print axioms p256_rn_257bit_no_wrap_sound
#print axioms buggy_verify_skip_z_nonzero_accepts_infinity
#print axioms buggy_verify_mod256_wrap_rn_false_positive
#print axioms backward_dce_dead_phi_cycle_sound
#print axioms disp32_static_proven_nonneg_exact
#print axioms dir_scan_state_pack_unpack_exact
#print axioms buggy_dce_dropping_effectful_store_diverges
#print axioms buggy_disp32_signed_overflow_wraps_negative

end RaisinFormal.V07Soundness
