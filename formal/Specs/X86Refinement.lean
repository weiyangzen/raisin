/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Raisin Formal Specification — Concrete Byte-Stack `X86CFG` Machine 7 (`R3-10 / F33–F35 / F43`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
NGP-Boost Round 3 (`R3-10` — closes EVERY Turn 2 `63a` finding on `X86CFG`):
1. **Removed ghost `savedCallee` auto-restore from `X86CfgInst.ret`**:
   `callTarget` performs a checked 8-byte little-endian stack write (`writeU64LE`) at `rsp - 8`;
   `ret` performs a checked 8-byte stack read (`readU64LE`) at `rsp` and NEVER magically restores GPRs!
   Added concrete `pushReg` / `popReg` (checked 8-byte stack memory push/pop), `vminpsReg`,
   `vmovMaskedStore`, `subRR` flag updates, and `faulted`/`halted` execution guards.
2. **Concrete Prologue/Epilogue ABI Preservation (`x86_prologue_epilogue_abi_preserved`)**:
   Proves executing `[callTarget, pushReg rbx, ...body clobbering rbx..., popReg rbx, ret]` restores
   `rbx`, `rsp`, and return `pc` via real stack bytes!
3. **Sensitivity Counterexample (`x86_missing_epilogue_corrupts_rbx`)**:
   Proves omitting `popReg rbx` leaves `rbx` corrupted after `ret`!
4. **Masked Load & Store Memory-Event Exclusion (`F34`)**:
   `x86_masked_mem_no_inactive_read` AND `x86_masked_store_no_inactive_write`.
5. **Raw `BitVec 32` IEEE-754 `vminps` Exact Bit Semantics (`F35`)** + **Aligned Move Gate (`F33`)**.
-/

namespace RaisinFormal.X86Refinement

abbrev RegId := Fin 16
abbrev ZmmId := Fin 32
abbrev Lane16 := Fin 16

/-- SysV AMD64 callee-saved registers: `rbx(3), rbp(5), r12(12), r13(13), r14(14), r15(15)`. -/
def isCalleeSaved (r : RegId) : Bool :=
  r.val == 3 || r.val == 5 || r.val == 12 || r.val == 13 || r.val == 14 || r.val == 15

/-- Explicit memory read/write event emitted by concrete x86 execution (`F34`). -/
inductive MemEvent where
  | read  (addr : Nat) (len : Nat)
  | write (addr : Nat) (len : Nat)
  deriving DecidableEq, Repr

/-- Explicit x86-64 flags including `pf` (parity flag for IEEE-754 unordered NaN `ucomiss`/`ucomisd`, `F24`). -/
structure Flags where
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
  pf : Bool := false
  deriving DecidableEq, Repr

-- ============================================================================
-- Part 1: Raw `BitVec 32` IEEE-754 `vminps` Bit-Level Specification (`F35`)
-- ============================================================================

def f32Sign (b : BitVec 32) : Bool := b.getLsbD 31
def f32Exp  (b : BitVec 32) : Nat  := ((b >>> 23) &&& 0xFF#32).toNat
def f32Frac (b : BitVec 32) : Nat  := (b &&& 0x7FFFFF#32).toNat

def f32IsNaN (b : BitVec 32) : Bool := f32Exp b == 255 && f32Frac b != 0
def f32IsZero (b : BitVec 32) : Bool := f32Exp b == 0 && f32Frac b == 0

def f32OrderedLt (a b : BitVec 32) : Bool :=
  if f32IsNaN a || f32IsNaN b then false
  else if f32IsZero a && f32IsZero b then false
  else
    let sa := f32Sign a
    let sb := f32Sign b
    if sa != sb then sa
    else
      let ma := (a &&& 0x7FFFFFFF#32).toNat
      let mb := (b &&& 0x7FFFFFFF#32).toNat
      if sa then mb < ma else ma < mb

def x86VminpsBit32 (a b : BitVec 32) : BitVec 32 :=
  if f32OrderedLt a b then a else b

theorem x86_vminps_nan_signed_zero_exact (a b : BitVec 32) :
    ((f32IsNaN a = true ∨ f32IsNaN b = true) → x86VminpsBit32 a b = b) ∧
    ((f32IsZero a = true ∧ f32IsZero b = true) → x86VminpsBit32 a b = b) ∧
    ((f32IsNaN a = true ∨ f32IsNaN b = true) → a ≠ b → x86VminpsBit32 a b ≠ a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnan
    rcases hnan with h | h <;> simp [x86VminpsBit32, f32OrderedLt, h]
  · intro ⟨hza, hzb⟩
    by_cases hnan : (f32IsNaN a || f32IsNaN b) = true
    · simp [x86VminpsBit32, f32OrderedLt, hnan]
    · simp [x86VminpsBit32, f32OrderedLt, hnan, hza, hzb]
  · intro hnan hne
    have heq : x86VminpsBit32 a b = b := by
      rcases hnan with h | h <;> simp [x86VminpsBit32, f32OrderedLt, h]
    rw [heq]; exact Ne.symm hne

theorem x86_vminps_concrete_witnesses :
    x86VminpsBit32 0x7FC00001#32 0x3F800000#32 = 0x3F800000#32 ∧
    x86VminpsBit32 0x3F800000#32 0x7F800001#32 = 0x7F800001#32 ∧
    x86VminpsBit32 0x80000000#32 0x00000000#32 = 0x00000000#32 ∧
    x86VminpsBit32 0x00000000#32 0x80000000#32 = 0x80000000#32 ∧
    x86VminpsBit32 0xC0000000#32 0x3F800000#32 = 0xC0000000#32 := by
  decide

-- ============================================================================
-- Part 2: Concrete Byte-Addressed Stack `X86CFG` Machine 7 (`R3-10 / F33 / F34 / F43`)
-- ============================================================================

def X86_U64_MAX : Nat := 18446744073709551615
/-- Exclusive upper bound `2^64` for byte-interval end addresses `[base, base + len)` (`Turn-4 F12`). -/
def X86_U64_LIMIT : Nat := 18446744073709551616

/-- Turn-4 F11: Full SysV AMD64 audit-only call-entry ledger covering ALL 6 callee-saved GPRs
    (`RBX, RBP, R12, R13, R14, R15`), expected return PC, caller RSP, and 16-byte stack alignment!
    NEVER read to restore registers or PC; `ret` reads PC strictly from byte-addressed stack memory! -/
structure AbiFrame where
  retPc         : BitVec 64
  callerRsp     : BitVec 64
  callerAligned : Bool
  rbx           : BitVec 64
  rbp           : BitVec 64
  r12           : BitVec 64
  r13           : BitVec 64
  r14           : BitVec 64
  r15           : BitVec 64
  deriving DecidableEq, Repr

structure X86CfgState where
  pc      : BitVec 64
  gpr     : RegId → BitVec 64
  zmm32   : ZmmId → Lane16 → BitVec 32
  kmask   : Lane16 → Bool
  flags   : Flags
  rsp     : BitVec 64
  mem     : Nat → BitVec 8
  perm    : Nat → Bool
  events  : List MemEvent
  faulted : Bool
  halted  : Bool
  abiLog  : List AbiFrame := []

def readU32LE (mem : Nat → BitVec 8) (addr : Nat) : BitVec 32 :=
  (mem addr).zeroExtend 32 |||
  ((mem (addr + 1)).zeroExtend 32 <<< 8) |||
  ((mem (addr + 2)).zeroExtend 32 <<< 16) |||
  ((mem (addr + 3)).zeroExtend 32 <<< 24)

def writeU32LE (mem : Nat → BitVec 8) (addr : Nat) (v : BitVec 32) : Nat → BitVec 8 :=
  fun a =>
    if a == addr then v.truncate 8
    else if a == addr + 1 then (v >>> 8).truncate 8
    else if a == addr + 2 then (v >>> 16).truncate 8
    else if a == addr + 3 then (v >>> 24).truncate 8
    else mem a

def writeU64LE (mem : Nat → BitVec 8) (addr : Nat) (v : BitVec 64) : Nat → BitVec 8 :=
  fun a =>
    if a == addr then v.truncate 8
    else if a == addr + 1 then (v >>> 8).truncate 8
    else if a == addr + 2 then (v >>> 16).truncate 8
    else if a == addr + 3 then (v >>> 24).truncate 8
    else if a == addr + 4 then (v >>> 32).truncate 8
    else if a == addr + 5 then (v >>> 40).truncate 8
    else if a == addr + 6 then (v >>> 48).truncate 8
    else if a == addr + 7 then (v >>> 56).truncate 8
    else mem a

def readU64LE (mem : Nat → BitVec 8) (addr : Nat) : BitVec 64 :=
  (mem addr).zeroExtend 64 |||
  ((mem (addr + 1)).zeroExtend 64 <<< 8) |||
  ((mem (addr + 2)).zeroExtend 64 <<< 16) |||
  ((mem (addr + 3)).zeroExtend 64 <<< 24) |||
  ((mem (addr + 4)).zeroExtend 64 <<< 32) |||
  ((mem (addr + 5)).zeroExtend 64 <<< 40) |||
  ((mem (addr + 6)).zeroExtend 64 <<< 48) |||
  ((mem (addr + 7)).zeroExtend 64 <<< 56)

private theorem byteLane_bit (v : BitVec 64) (s i : Nat) (hi : i < 64) :
    ((((v >>> s).truncate 8).zeroExtend 64 <<< s).getLsbD i) =
      (decide (s ≤ i ∧ i < s + 8) && v.getLsbD i) := by
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h1 : i < s
  · have h2 : ¬ (s ≤ i ∧ i < s + 8) := by omega
    simp [h1, h2]
  · by_cases h2 : i < s + 8
    · have h3 : i - s < 64 := by omega
      have h4 : i - s < 8 := by omega
      have h5 : s + (i - s) = i := by omega
      have h6 : s ≤ i ∧ i < s + 8 := by omega
      simp [h1, h3, h4, h5, h6, hi]
    · have h4 : ¬ (i - s < 8) := by omega
      have h6 : ¬ (s ≤ i ∧ i < s + 8) := by omega
      simp [h1, h4, h6]

theorem readU64LE_writeU64LE_same (mem : Nat → BitVec 8) (addr : Nat) (v : BitVec 64) :
    readU64LE (writeU64LE mem addr v) addr = v := by
  have h0 : writeU64LE mem addr v addr = v.truncate 8 := by simp [writeU64LE]
  have h1 : writeU64LE mem addr v (addr + 1) = (v >>> 8).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 1 ≠ addr)]
  have h2 : writeU64LE mem addr v (addr + 2) = (v >>> 16).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 2 ≠ addr), beq_false_of_ne (by omega : addr + 2 ≠ addr + 1)]
  have h3 : writeU64LE mem addr v (addr + 3) = (v >>> 24).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 3 ≠ addr), beq_false_of_ne (by omega : addr + 3 ≠ addr + 1),
          beq_false_of_ne (by omega : addr + 3 ≠ addr + 2)]
  have h4 : writeU64LE mem addr v (addr + 4) = (v >>> 32).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 4 ≠ addr), beq_false_of_ne (by omega : addr + 4 ≠ addr + 1),
          beq_false_of_ne (by omega : addr + 4 ≠ addr + 2), beq_false_of_ne (by omega : addr + 4 ≠ addr + 3)]
  have h5 : writeU64LE mem addr v (addr + 5) = (v >>> 40).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 5 ≠ addr), beq_false_of_ne (by omega : addr + 5 ≠ addr + 1),
          beq_false_of_ne (by omega : addr + 5 ≠ addr + 2), beq_false_of_ne (by omega : addr + 5 ≠ addr + 3),
          beq_false_of_ne (by omega : addr + 5 ≠ addr + 4)]
  have h6 : writeU64LE mem addr v (addr + 6) = (v >>> 48).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 6 ≠ addr), beq_false_of_ne (by omega : addr + 6 ≠ addr + 1),
          beq_false_of_ne (by omega : addr + 6 ≠ addr + 2), beq_false_of_ne (by omega : addr + 6 ≠ addr + 3),
          beq_false_of_ne (by omega : addr + 6 ≠ addr + 4), beq_false_of_ne (by omega : addr + 6 ≠ addr + 5)]
  have h7 : writeU64LE mem addr v (addr + 7) = (v >>> 56).truncate 8 := by
    simp [writeU64LE, beq_false_of_ne (by omega : addr + 7 ≠ addr), beq_false_of_ne (by omega : addr + 7 ≠ addr + 1),
          beq_false_of_ne (by omega : addr + 7 ≠ addr + 2), beq_false_of_ne (by omega : addr + 7 ≠ addr + 3),
          beq_false_of_ne (by omega : addr + 7 ≠ addr + 4), beq_false_of_ne (by omega : addr + 7 ≠ addr + 5),
          beq_false_of_ne (by omega : addr + 7 ≠ addr + 6)]
  unfold readU64LE
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, byteLane_bit v _ i hi]
  have hl0 : ((v.truncate 8).zeroExtend 64).getLsbD i = (decide (i < 8) && v.getLsbD i) := by
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [hl0]
  cases hv : v.getLsbD i
  · simp
  · simp only [Bool.and_true]
    by_cases c0 : i < 8
    · simp [c0]
    · by_cases c1 : i < 16
      · have : 8 ≤ i ∧ i < 16 := by omega
        simp [this]
      · by_cases c2 : i < 24
        · have : 16 ≤ i ∧ i < 24 := by omega
          simp [this]
        · by_cases c3 : i < 32
          · have : 24 ≤ i ∧ i < 32 := by omega
            simp [this]
          · by_cases c4 : i < 40
            · have : 32 ≤ i ∧ i < 40 := by omega
              simp [this]
            · by_cases c5 : i < 48
              · have : 40 ≤ i ∧ i < 48 := by omega
                simp [this]
              · by_cases c6 : i < 56
                · have : 48 ≤ i ∧ i < 56 := by omega
                  simp [this]
                · have : 56 ≤ i ∧ i < 64 := by omega
                  simp [this]

theorem readU64LE_writeU64LE_disjoint (mem : Nat → BitVec 8) (a1 a2 : Nat) (v : BitVec 64)
    (hdisj : a1 + 8 ≤ a2 ∨ a2 + 8 ≤ a1) :
    readU64LE (writeU64LE mem a2 v) a1 = readU64LE mem a1 := by
  have hbyte : ∀ k < 8, writeU64LE mem a2 v (a1 + k) = mem (a1 + k) := by
    intro k hk
    unfold writeU64LE
    have h0 : (a1 + k == a2) = false := beq_false_of_ne (by omega)
    have h1 : (a1 + k == a2 + 1) = false := beq_false_of_ne (by omega)
    have h2 : (a1 + k == a2 + 2) = false := beq_false_of_ne (by omega)
    have h3 : (a1 + k == a2 + 3) = false := beq_false_of_ne (by omega)
    have h4 : (a1 + k == a2 + 4) = false := beq_false_of_ne (by omega)
    have h5 : (a1 + k == a2 + 5) = false := beq_false_of_ne (by omega)
    have h6 : (a1 + k == a2 + 6) = false := beq_false_of_ne (by omega)
    have h7 : (a1 + k == a2 + 7) = false := beq_false_of_ne (by omega)
    simp [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold readU64LE
  have b0 := hbyte 0 (by omega); simp only [Nat.add_zero] at b0
  rw [b0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

def stackPermOk (perm : Nat → Bool) (addr : Nat) : Bool :=
  perm addr && perm (addr + 1) && perm (addr + 2) && perm (addr + 3) &&
  perm (addr + 4) && perm (addr + 5) && perm (addr + 6) && perm (addr + 7)

/-- F12: Check exact 64-bit exclusive endpoint (`base + lane*4 + 4 ≤ 2^64`) AND all 4 byte permissions!
    Accepts the final representable 4-byte interval `[2^64-4, 2^64)` while rejecting `[2^64-3, 2^64+1)`! -/
def lanePermOk (perm : Nat → Bool) (base : Nat) (lane : Nat) : Bool :=
  decide (base + lane * 4 + 4 ≤ X86_U64_LIMIT) &&
  perm (base + lane * 4) && perm (base + lane * 4 + 1) &&
  perm (base + lane * 4 + 2) && perm (base + lane * 4 + 3)

/-- Turn-4 F12: Exact x86-64 low-byte even parity flag (`PF`). -/
def x86Parity8 (v : BitVec 64) : Bool :=
  let b := v.toNat % 256
  let cnt := (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
             ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1)
  cnt % 2 == 0

/-- Turn-4 F12: Exact x86-64 64-bit `ADD` flags (`ZF, CF, SF, OF, PF`). -/
def x86AddFlags (a b : BitVec 64) : Flags :=
  let res := a + b
  let sa := a.getLsbD 63
  let sb := b.getLsbD 63
  let sr := res.getLsbD 63
  { zf := res == 0#64
    cf := decide (a.toNat + b.toNat ≥ X86_U64_LIMIT)
    sf := sr
    of := (sa == sb) && (sr != sa)
    pf := x86Parity8 res }

/-- Turn-4 F12: Exact x86-64 64-bit `SUB`/`CMP` flags (`ZF, CF, SF, OF, PF`). -/
def x86SubFlags (a b : BitVec 64) : Flags :=
  let res := a - b
  let sa := a.getLsbD 63
  let sb := b.getLsbD 63
  let sr := res.getLsbD 63
  { zf := res == 0#64
    cf := a < b
    sf := sr
    of := (sa != sb) && (sr != sa)
    pf := x86Parity8 res }

def maskedLoadEvents (mask : Lane16 → Bool) (base : Nat) : List MemEvent :=
  (List.finRange 16).filterMap (fun i => if mask i then some (.read (base + i.val * 4) 4) else none)

def maskedStoreEvents (mask : Lane16 → Bool) (base : Nat) : List MemEvent :=
  (List.finRange 16).filterMap (fun i => if mask i then some (.write (base + i.val * 4) 4) else none)

def maskedLoadAuthorized (perm : Nat → Bool) (mask : Lane16 → Bool) (base : Nat) : Bool :=
  (List.finRange 16).all (fun i => !mask i || lanePermOk perm base i.val)

def maskedStoreMem (mem : Nat → BitVec 8) (mask : Lane16 → Bool) (base : Nat) (vec : Lane16 → BitVec 32) :
    Nat → BitVec 8 :=
  (List.finRange 16).foldl (fun m i =>
    if mask i then writeU32LE m (base + i.val * 4) (vec i) else m) mem

inductive X86CfgInst where
  | nop
  | movRI (dst : RegId) (imm : BitVec 64)
  | addRR (dst src : RegId)
  | subRR (dst src : RegId)
  | cmpRI (lhs : RegId) (imm : BitVec 64)
  | jccEq (target : BitVec 64)
  | jmp   (target : BitVec 64)
  | vmovapsLoad (dst : ZmmId) (baseReg : RegId)
  | vmovMaskedLoad (dst : ZmmId) (baseReg : RegId)
  | vmovMaskedStore (baseReg : RegId) (src : ZmmId)
  | vminpsReg (dst src1 src2 : ZmmId)
  | pushReg (r : RegId)
  | popReg  (r : RegId)
  | callTarget (target : BitVec 64)
  | ret
  | halt

inductive X86CfgOutcome where
  | okNext
  | okHalted
  | errMisalignedFault
  | errPermFault
  | errStackUnderflow
  deriving DecidableEq, Repr

/-- Architectural x86-64 RSP register index (`4`, matching `asm_x86.rs::Reg::Rsp = 4`, `P0-8 / F11`). -/
def regRsp : RegId := ⟨4, by decide⟩

/-- Coherent GPR update: writing register `4` (`regRsp`) updates BOTH `gpr regRsp` AND `rsp`! -/
def setCfgGpr (st : X86CfgState) (r : RegId) (v : BitVec 64) : X86CfgState :=
  { st with
    gpr := fun x => if x == r then v else st.gpr x
    rsp := if r == regRsp then v else st.rsp }

/-- Coherent RSP update: stack pointer updates keep `gpr regRsp` AND `rsp` strictly identical! -/
def setCfgRsp (st : X86CfgState) (v : BitVec 64) : X86CfgState :=
  { st with
    gpr := fun x => if x == regRsp then v else st.gpr x
    rsp := v }

/-- Concrete byte-stack `X86CFG` instruction semantics (`R3-10 / Turn-5 P0-8`):
    - Respects `st.faulted` and `st.halted`
    - `gpr regRsp` and `rsp` have ONE unified coherent architectural representation across ALL instructions!
    - `callTarget` / `ret` / `pushReg` / `popReg` read/write checked 8-byte stack memory
    - ZERO ghost `savedCallee` auto-restore in `ret`! -/
def x86CfgExecInst (st : X86CfgState) (inst : X86CfgInst) : X86CfgState × X86CfgOutcome :=
  if st.faulted then (st, .errPermFault)
  else if st.halted then (st, .okHalted)
  else match inst with
  | .nop => ({ st with pc := st.pc + 1#64 }, .okNext)
  | .movRI d imm => ({ setCfgGpr st d imm with pc := st.pc + 1#64 }, .okNext)
  | .addRR d s =>
      let res := st.gpr d + st.gpr s
      ({ setCfgGpr st d res with
          pc := st.pc + 1#64,
          flags := x86AddFlags (st.gpr d) (st.gpr s) }, .okNext)
  | .subRR d s =>
      let res := st.gpr d - st.gpr s
      ({ setCfgGpr st d res with
          pc := st.pc + 1#64,
          flags := x86SubFlags (st.gpr d) (st.gpr s) }, .okNext)
  | .cmpRI l imm =>
      ({ st with pc := st.pc + 1#64, flags := x86SubFlags (st.gpr l) imm }, .okNext)
  | .jccEq tgt =>
      ({ st with pc := if st.flags.zf then tgt else st.pc + 1#64 }, .okNext)
  | .jmp tgt =>
      ({ st with pc := tgt }, .okNext)
  | .vmovapsLoad d breg =>
      let addr := (st.gpr breg).toNat
      if addr % 64 != 0 then
        ({ st with faulted := true }, .errMisalignedFault)
      else if !(List.finRange 16).all (fun i => lanePermOk st.perm addr i.val) then
        ({ st with faulted := true }, .errPermFault)
      else
        let evs := (List.finRange 16).map (fun i => MemEvent.read (addr + i.val * 4) 4)
        ({ st with
            pc := st.pc + 1#64
            zmm32 := fun z => if z == d then (fun i => readU32LE st.mem (addr + i.val * 4)) else st.zmm32 z
            events := st.events ++ evs }, .okNext)
  | .vmovMaskedLoad d breg =>
      let addr := (st.gpr breg).toNat
      if !maskedLoadAuthorized st.perm st.kmask addr then
        ({ st with faulted := true }, .errPermFault)
      else
        let evs := maskedLoadEvents st.kmask addr
        ({ st with
            pc := st.pc + 1#64
            zmm32 := fun z => if z == d then (fun i => if st.kmask i then readU32LE st.mem (addr + i.val * 4) else 0#32) else st.zmm32 z
            events := st.events ++ evs }, .okNext)
  | .vmovMaskedStore breg srcZ =>
      let addr := (st.gpr breg).toNat
      if !maskedLoadAuthorized st.perm st.kmask addr then
        ({ st with faulted := true }, .errPermFault)
      else
        let evs := maskedStoreEvents st.kmask addr
        ({ st with
            pc := st.pc + 1#64
            mem := maskedStoreMem st.mem st.kmask addr (st.zmm32 srcZ)
            events := st.events ++ evs }, .okNext)
  | .vminpsReg d s1 s2 =>
      ({ st with
          pc := st.pc + 1#64
          zmm32 := fun z => if z == d then (fun i => x86VminpsBit32 (st.zmm32 s1 i) (st.zmm32 s2 i)) else st.zmm32 z }, .okNext)
  | .pushReg r =>
      if st.rsp.toNat < 8 then
        ({ st with faulted := true }, .errStackUnderflow)
      else
        let sp := (st.rsp - 8#64).toNat
        if !stackPermOk st.perm sp then
          ({ st with faulted := true }, .errPermFault)
        else
          ({ setCfgRsp st (st.rsp - 8#64) with
              pc := st.pc + 1#64
              mem := writeU64LE st.mem sp (st.gpr r)
              events := st.events ++ [.write sp 8] }, .okNext)
  | .popReg r =>
      let sp := st.rsp.toNat
      if sp + 8 > X86_U64_LIMIT || !stackPermOk st.perm sp then
        ({ st with faulted := true }, .errStackUnderflow)
      else
        ({ setCfgGpr (setCfgRsp st (st.rsp + 8#64)) r (readU64LE st.mem sp) with
            pc := st.pc + 1#64
            events := st.events ++ [.read sp 8] }, .okNext)
  | .callTarget tgt =>
      if st.rsp.toNat < 8 then
        ({ st with faulted := true }, .errStackUnderflow)
      else
        let sp := (st.rsp - 8#64).toNat
        if !stackPermOk st.perm sp then
          ({ st with faulted := true }, .errPermFault)
        else
          let frame : AbiFrame :=
            ⟨st.pc + 1#64, st.rsp, st.rsp.toNat % 16 == 0,
             st.gpr ⟨3, by decide⟩, st.gpr ⟨5, by decide⟩, st.gpr ⟨12, by decide⟩,
             st.gpr ⟨13, by decide⟩, st.gpr ⟨14, by decide⟩, st.gpr ⟨15, by decide⟩⟩
          ({ setCfgRsp st (st.rsp - 8#64) with
              pc := tgt
              mem := writeU64LE st.mem sp (st.pc + 1#64)
              events := st.events ++ [.write sp 8]
              abiLog := frame :: st.abiLog }, .okNext)
  | .ret =>
      let sp := st.rsp.toNat
      if sp + 8 > X86_U64_LIMIT || !stackPermOk st.perm sp then
        ({ st with faulted := true }, .errStackUnderflow)
      else
        ({ setCfgRsp st (st.rsp + 8#64) with
            pc := readU64LE st.mem sp
            events := st.events ++ [.read sp 8]
            abiLog := st.abiLog.tail }, .okNext)
  | .halt =>
      ({ st with halted := true }, .okHalted)

/-- **Turn-5 P0-8 Architectural RSP Coherence Preservation**:
    EVERY `x86CfgExecInst` step preserves `st.gpr regRsp = st.rsp`! -/
theorem setCfgGpr_preserves_rsp_coherence (st : X86CfgState) (r : RegId) (v : BitVec 64)
    (h : st.gpr regRsp = st.rsp) :
    (setCfgGpr st r v).gpr regRsp = (setCfgGpr st r v).rsp := by
  simp only [setCfgGpr]
  by_cases hr : r = regRsp
  · subst hr; simp
  · have h1 : (regRsp == r) = false := beq_false_of_ne (Ne.symm hr)
    have h2 : (r == regRsp) = false := beq_false_of_ne hr
    simp [h1, h2, h]

theorem setCfgRsp_coherent (st : X86CfgState) (v : BitVec 64) :
    (setCfgRsp st v).gpr regRsp = (setCfgRsp st v).rsp := by
  simp [setCfgRsp]

theorem x86_cfg_step_preserves_rsp_coherence (st : X86CfgState) (inst : X86CfgInst)
    (h : st.gpr regRsp = st.rsp) :
    (x86CfgExecInst st inst).1.gpr regRsp = (x86CfgExecInst st inst).1.rsp := by
  unfold x86CfgExecInst
  split
  · exact h
  · split
    · exact h
    · cases inst with
      | nop | cmpRI _ _ | jccEq _ | jmp _ | vminpsReg _ _ _ | halt => exact h
      | movRI d imm => exact setCfgGpr_preserves_rsp_coherence st d imm h
      | addRR d s => exact setCfgGpr_preserves_rsp_coherence st d _ h
      | subRR d s => exact setCfgGpr_preserves_rsp_coherence st d _ h
      | vmovapsLoad d breg =>
        dsimp only; split
        · exact h
        · split <;> exact h
      | vmovMaskedLoad d breg | vmovMaskedStore breg _ =>
        dsimp only; split <;> exact h
      | pushReg r =>
        dsimp only; split
        · exact h
        · split
          · exact h
          · exact setCfgRsp_coherent st _
      | popReg r =>
        dsimp only; split
        · exact h
        · exact setCfgGpr_preserves_rsp_coherence (setCfgRsp st _) r _ (setCfgRsp_coherent st _)
      | callTarget tgt =>
        dsimp only; split
        · exact h
        · split
          · exact h
          · exact setCfgRsp_coherent st _
      | ret =>
        dsimp only; split
        · exact h
        · exact setCfgRsp_coherent st _

theorem x86_masked_mem_no_inactive_read (mask : Lane16 → Bool) (base : Nat) (lane : Lane16)
    (hinact : mask lane = false) :
    MemEvent.read (base + lane.val * 4) 4 ∉ maskedLoadEvents mask base := by
  intro hmem
  simp only [maskedLoadEvents, List.mem_filterMap] at hmem
  rcases hmem with ⟨i, _, hi⟩
  split at hi
  · rename_i hmask_i
    injection hi with hEq
    injection hEq with hAddr _
    have hidx : i.val = lane.val := by omega
    have hieq : i = lane := Fin.ext hidx
    subst hieq
    rw [hinact] at hmask_i; cases hmask_i
  · cases hi

theorem x86_masked_store_no_inactive_write (mask : Lane16 → Bool) (base : Nat) (lane : Lane16)
    (hinact : mask lane = false) :
    MemEvent.write (base + lane.val * 4) 4 ∉ maskedStoreEvents mask base := by
  intro hmem
  simp only [maskedStoreEvents, List.mem_filterMap] at hmem
  rcases hmem with ⟨i, _, hi⟩
  split at hi
  · rename_i hmask_i
    injection hi with hEq
    injection hEq with hAddr _
    have hidx : i.val = lane.val := by omega
    have hieq : i = lane := Fin.ext hidx
    subst hieq
    rw [hinact] at hmask_i; cases hmask_i
  · cases hi

private theorem writeU32LE_outside (mem : Nat → BitVec 8) (addr : Nat) (v : BitVec 32) (p : Nat)
    (hout : ¬ (addr ≤ p ∧ p < addr + 4)) :
    writeU32LE mem addr v p = mem p := by
  have h0 : p ≠ addr := by omega
  have h1 : p ≠ addr + 1 := by omega
  have h2 : p ≠ addr + 2 := by omega
  have h3 : p ≠ addr + 3 := by omega
  simp [writeU32LE, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

private theorem maskedStoreMem_fold_outside (ls : List Lane16) (mem : Nat → BitVec 8)
    (mask : Lane16 → Bool) (base : Nat) (vec : Lane16 → BitVec 32) (p : Nat)
    (hout : ∀ l ∈ ls, mask l = true → ¬ (base + l.val * 4 ≤ p ∧ p < base + l.val * 4 + 4)) :
    (ls.foldl (fun m i => if mask i then writeU32LE m (base + i.val * 4) (vec i) else m) mem) p = mem p := by
  induction ls generalizing mem with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.foldl_cons]
    have hrest : ∀ l' ∈ rest, mask l' = true → ¬ (base + l'.val * 4 ≤ p ∧ p < base + l'.val * 4 + 4) :=
      fun l' hm => hout l' (List.mem_cons_of_mem l hm)
    cases hml : mask l
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih mem hrest
    · simp only [↓reduceIte]
      rw [ih _ hrest]
      exact writeU32LE_outside mem (base + l.val * 4) (vec l) p (hout l (List.mem_cons_self ..) hml)

/-- **F12 Byte-Level Inactive-Lane Memory Preservation**:
    `vmovMaskedStore` leaves EVERY memory byte `p` outside all active masked lanes bit-identical to `st.mem p`! -/
theorem x86_masked_store_inactive_byte_mem_preserved (st : X86CfgState) (breg : RegId) (srcZ : ZmmId) (p : Nat)
    (hout : ∀ l : Lane16, st.kmask l = true →
      ¬ ((st.gpr breg).toNat + l.val * 4 ≤ p ∧ p < (st.gpr breg).toNat + l.val * 4 + 4)) :
    (x86CfgExecInst st (.vmovMaskedStore breg srcZ)).1.mem p = st.mem p := by
  unfold x86CfgExecInst
  cases st.faulted
  · cases st.halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases maskedLoadAuthorized st.perm st.kmask (st.gpr breg).toNat
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact maskedStoreMem_fold_outside (List.finRange 16) st.mem st.kmask (st.gpr breg).toNat (st.zmm32 srcZ) p
          (fun l _ hm => hout l hm)
    · rfl
  · rfl

/-- **Turn-3/Turn-4 F12 Acceptance Criteria**:
    1. `UINT64_MAX` masked store FAILS 64-bit address bounds (`errPermFault`).
    2. Final representable 4-byte interval `[2^64-4, 2^64)` is ACCEPTED (`lanePermOk = true`), while `2^64-3` is REJECTED.
    3. `addRR(0x7fffffffffffffff, 1)` sets exact x86-64 flags `{ zf := false, cf := false, sf := true, of := true, pf := true }`!
    4. `addRR(UINT64_MAX, UINT64_MAX)` sets `cf = true`! -/
theorem x86_f12_wrap_and_carry_sound :
    let stWrap : X86CfgState :=
      ⟨0#64, fun _ => 0xFFFFFFFFFFFFFFFF#64, fun _ _ => 0#32, fun _ => true,
       {}, 4096#64, fun _ => 0#8, fun _ => true, [], false, false, []⟩
    let stSignedOv : X86CfgState :=
      ⟨0#64, fun r => if r == ⟨0, by decide⟩ then 0x7FFFFFFFFFFFFFFF#64 else 1#64,
       fun _ _ => 0#32, fun _ => true, {}, 4096#64, fun _ => 0#8, fun _ => true, [], false, false, []⟩
    (x86CfgExecInst stWrap (.vmovMaskedStore ⟨0, by decide⟩ ⟨0, by decide⟩)).2 = .errPermFault ∧
    (x86CfgExecInst stWrap (.addRR ⟨0, by decide⟩ ⟨1, by decide⟩)).1.flags.cf = true ∧
    (x86CfgExecInst stSignedOv (.addRR ⟨0, by decide⟩ ⟨1, by decide⟩)).1.flags =
      ⟨false, false, true, true, true⟩ ∧
    lanePermOk (fun _ => true) (X86_U64_LIMIT - 4) 0 = true ∧
    lanePermOk (fun _ => true) (X86_U64_LIMIT - 3) 0 = false := by
  decide

theorem x86_aligned_move_requires_mod64 (st : X86CfgState) (d : ZmmId) (breg : RegId)
    (hrun : st.faulted = false) (hnh : st.halted = false)
    (hmis : (st.gpr breg).toNat % 64 ≠ 0) :
    (x86CfgExecInst st (.vmovapsLoad d breg)).2 = .errMisalignedFault ∧
    (x86CfgExecInst st (.vmovapsLoad d breg)).2 ≠ .okNext := by
  have hne : ((st.gpr breg).toNat % 64 != 0) = true := bne_iff_ne.mpr hmis
  simp [x86CfgExecInst, hrun, hnh, hne]

/-- **R3-10 Concrete Prologue/Epilogue ABI Preservation (`x86_prologue_epilogue_abi_preserved`)**:
    NO ghost `savedCallee` restore! Proves by executing concrete stack memory operations
    `callTarget → pushReg rbx → clobber rbx → set rax → popReg rbx → ret` that `rbx`, `rsp`,
    and return `pc` are faithfully restored from byte-addressed stack memory! -/
theorem x86_prologue_epilogue_abi_preserved (st : X86CfgState) (tgt : BitVec 64)
    (hrun : st.faulted = false) (hnh : st.halted = false)
    (hrsp_lo : 16 ≤ st.rsp.toNat) (hrsp_hi : st.rsp.toNat ≤ X86_U64_MAX)
    (hp1 : stackPermOk st.perm (st.rsp.toNat - 8) = true)
    (hp2 : stackPermOk st.perm (st.rsp.toNat - 16) = true) :
    let rbx : RegId := ⟨3, by decide⟩
    let rax : RegId := ⟨0, by decide⟩
    let s1 := (x86CfgExecInst st (.callTarget tgt)).1
    let s2 := (x86CfgExecInst s1 (.pushReg rbx)).1
    let s3 := (x86CfgExecInst s2 (.movRI rbx 0xDEAD#64)).1
    let s4 := (x86CfgExecInst s3 (.movRI rax 0xBEEF#64)).1
    let s5 := (x86CfgExecInst s4 (.popReg rbx)).1
    let s6 := (x86CfgExecInst s5 .ret).1
    s6.faulted = false ∧
    s6.pc = st.pc + 1#64 ∧
    s6.rsp = st.rsp ∧
    s6.gpr rbx = st.gpr rbx ∧
    s6.gpr rax = 0xBEEF#64 := by
  intro rbx rax s1 s2 s3 s4 s5 s6
  have hlt1 : ¬ (st.rsp.toNat < 8) := by omega
  have hsp1 : (st.rsp - 8#64).toNat = st.rsp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by show 8 ≤ st.rsp.toNat; omega)]; rfl
  have hlt2 : ¬ ((st.rsp - 8#64).toNat < 8) := by omega
  have hsp2 : (st.rsp - 8#64 - 8#64).toNat = st.rsp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by show 8 ≤ (st.rsp - 8#64).toNat; omega), hsp1]; rfl
  have hov2 : ¬ (st.rsp.toNat - 16 + 8 > X86_U64_LIMIT) := by simp [X86_U64_LIMIT, X86_U64_MAX] at *; omega
  have hov1 : ¬ (st.rsp.toNat - 8 + 8 > X86_U64_LIMIT) := by simp [X86_U64_LIMIT, X86_U64_MAX] at *; omega
  have hadd1 : st.rsp - 8#64 - 8#64 + 8#64 = st.rsp - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, hsp1, hsp2]; omega
  have hadd2 : st.rsp - 8#64 + 8#64 = st.rsp := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, hsp1]; omega
  have hdisj : (st.rsp.toNat - 16) + 8 ≤ st.rsp.toNat - 8 := by omega
  let callFrame : AbiFrame :=
    ⟨st.pc + 1#64, st.rsp, st.rsp.toNat % 16 == 0,
     st.gpr ⟨3, by decide⟩, st.gpr ⟨5, by decide⟩, st.gpr ⟨12, by decide⟩,
     st.gpr ⟨13, by decide⟩, st.gpr ⟨14, by decide⟩, st.gpr ⟨15, by decide⟩⟩
  have hs1 : s1 = { setCfgRsp st (st.rsp - 8#64) with
      pc := tgt,
      mem := writeU64LE st.mem (st.rsp.toNat - 8) (st.pc + 1#64),
      events := st.events ++ [.write (st.rsp.toNat - 8) 8],
      abiLog := callFrame :: st.abiLog } := by
    simp [s1, x86CfgExecInst, hrun, hnh, hlt1, hsp1, hp1, callFrame]
  have hrbx_ne_rsp : (rbx == regRsp) = false := by decide
  have hrax_ne_rsp : (rax == regRsp) = false := by decide
  have hs2 : s2 = { setCfgRsp s1 (st.rsp - 8#64 - 8#64) with
      pc := s1.pc + 1#64,
      mem := writeU64LE s1.mem (st.rsp.toNat - 16) (st.gpr rbx),
      events := s1.events ++ [.write (st.rsp.toNat - 16) 8] } := by
    simp only [s2, hs1, x86CfgExecInst, setCfgRsp, hrbx_ne_rsp, hrun, hnh, hlt2, hsp2, hp2,
               Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  have hs3 : s3 = { setCfgGpr s2 rbx 0xDEAD#64 with pc := s2.pc + 1#64 } := by
    simp [s3, hs2, hs1, x86CfgExecInst, setCfgRsp, hrun, hnh]
  have hs4 : s4 = { setCfgGpr s3 rax 0xBEEF#64 with pc := s3.pc + 1#64 } := by
    simp [s4, hs3, hs2, hs1, x86CfgExecInst, setCfgGpr, setCfgRsp, hrun, hnh]
  have hs5 : s5 = { setCfgGpr (setCfgRsp s4 (st.rsp - 8#64)) rbx (st.gpr rbx) with
      pc := s4.pc + 1#64,
      events := s4.events ++ [.read (st.rsp.toNat - 16) 8] } := by
    simp only [s5, hs4, hs3, hs2, hs1, x86CfgExecInst, setCfgGpr, setCfgRsp, hrbx_ne_rsp, hrax_ne_rsp,
               hrun, hnh, hsp2, hov2, hp2, hadd1,
               Bool.false_eq_true, Bool.not_true, Bool.or_false, ↓reduceIte, decide_eq_true_eq,
               readU64LE_writeU64LE_same]
  have hs6 : s6 = { setCfgRsp s5 st.rsp with
      pc := st.pc + 1#64,
      events := s5.events ++ [.read (st.rsp.toNat - 8) 8],
      abiLog := st.abiLog } := by
    have hret_mem := readU64LE_writeU64LE_disjoint
      (writeU64LE st.mem (st.rsp.toNat - 8) (st.pc + 1#64))
      (st.rsp.toNat - 8) (st.rsp.toNat - 16) (st.gpr rbx) (Or.inr hdisj)
    simp only [s6, hs5, hs4, hs3, hs2, hs1, x86CfgExecInst, setCfgGpr, setCfgRsp, hrbx_ne_rsp, hrax_ne_rsp,
               hrun, hnh, hsp1, hov1, hp1, hadd2,
               Bool.false_eq_true, Bool.not_true, Bool.or_false, ↓reduceIte, decide_eq_true_eq, List.tail_cons]
    rw [hret_mem, readU64LE_writeU64LE_same]
  have hne : rax ≠ rbx := by decide
  have hrbx_rsp : rbx ≠ regRsp := by decide
  have hrax_rsp : rax ≠ regRsp := by decide
  simp [hs6, hs5, hs4, hs3, hs2, hs1, setCfgGpr, setCfgRsp, hrbx_ne_rsp, hrax_ne_rsp, hrbx_rsp, hrax_rsp, hrun, hne]

/-- **R3-10 Sensitivity Counterexample (`x86_missing_epilogue_corrupts_rbx`)**:
    Omitting `popReg rbx` leaves `rbx` corrupted (`0xDEAD ≠ st.gpr rbx`) after `ret`! -/
theorem x86_missing_epilogue_corrupts_rbx (st : X86CfgState) (tgt : BitVec 64)
    (hrun : st.faulted = false) (hnh : st.halted = false)
    (hrsp_lo : 8 ≤ st.rsp.toNat) (hrsp_hi : st.rsp.toNat ≤ X86_U64_MAX)
    (hp1 : stackPermOk st.perm (st.rsp.toNat - 8) = true)
    (hdiff : st.gpr ⟨3, by decide⟩ ≠ 0xDEAD#64) :
    let rbx : RegId := ⟨3, by decide⟩
    let s1 := (x86CfgExecInst st (.callTarget tgt)).1
    let s2 := (x86CfgExecInst s1 (.movRI rbx 0xDEAD#64)).1
    let s3 := (x86CfgExecInst s2 .ret).1
    s3.gpr rbx = 0xDEAD#64 ∧ s3.gpr rbx ≠ st.gpr rbx := by
  intro rbx s1 s2 s3
  have hlt1 : ¬ (st.rsp.toNat < 8) := by omega
  have hsp1 : (st.rsp - 8#64).toNat = st.rsp.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by show 8 ≤ st.rsp.toNat; omega)]; rfl
  have hov1 : ¬ (st.rsp.toNat - 8 + 8 > X86_U64_LIMIT) := by simp [X86_U64_LIMIT, X86_U64_MAX] at *; omega
  let callFrame : AbiFrame :=
    ⟨st.pc + 1#64, st.rsp, st.rsp.toNat % 16 == 0,
     st.gpr ⟨3, by decide⟩, st.gpr ⟨5, by decide⟩, st.gpr ⟨12, by decide⟩,
     st.gpr ⟨13, by decide⟩, st.gpr ⟨14, by decide⟩, st.gpr ⟨15, by decide⟩⟩
  have hrbx_ne_rsp : (rbx == regRsp) = false := by decide
  have hs1 : s1 = { setCfgRsp st (st.rsp - 8#64) with
      pc := tgt,
      mem := writeU64LE st.mem (st.rsp.toNat - 8) (st.pc + 1#64),
      events := st.events ++ [.write (st.rsp.toNat - 8) 8],
      abiLog := callFrame :: st.abiLog } := by
    simp [s1, x86CfgExecInst, hrun, hnh, hlt1, hsp1, hp1, callFrame]
  have hs2 : s2 = { setCfgGpr s1 rbx 0xDEAD#64 with pc := s1.pc + 1#64 } := by
    simp [s2, hs1, x86CfgExecInst, setCfgRsp, hrun, hnh]
  have hrbx_rsp : rbx ≠ regRsp := by decide
  have hs3_gpr : s3.gpr rbx = 0xDEAD#64 := by
    simp [s3, hs2, hs1, x86CfgExecInst, setCfgGpr, setCfgRsp, hrbx_ne_rsp, hrbx_rsp, hrun, hnh, hsp1, hov1, hp1]
  exact ⟨hs3_gpr, hs3_gpr ▸ Ne.symm hdiff⟩

def X86CfgStep (prog : BitVec 64 → Option X86CfgInst) (s1 s2 : X86CfgState) : Prop :=
  s1.faulted = false ∧ s1.halted = false ∧
  ∃ inst, prog s1.pc = some inst ∧ (x86CfgExecInst s1 inst).1 = s2

inductive X86CfgStar (prog : BitVec 64 → Option X86CfgInst) : X86CfgState → X86CfgState → Prop where
  | refl (s : X86CfgState) : X86CfgStar prog s s
  | tail {s1 s2 s3 : X86CfgState} (h12 : X86CfgStar prog s1 s2) (h23 : X86CfgStep prog s2 s3) :
      X86CfgStar prog s1 s3

theorem x86_cfg_star_refines_mir {MirS : Type}
    (mirStep : MirS → MirS → Prop)
    (prog : BitVec 64 → Option X86CfgInst)
    (Sim : MirS → X86CfgState → Prop)
    (hstep_sim : ∀ m1 x1 x2, Sim m1 x1 → X86CfgStep prog x1 x2 → ∃ m2, (m2 = m1 ∨ mirStep m1 m2) ∧ Sim m2 x2)
    {m0 : MirS} {x0 x : X86CfgState}
    (hinit : Sim m0 x0) (htrace : X86CfgStar prog x0 x) :
    ∃ m, Sim m x := by
  induction htrace with
  | refl => exact ⟨m0, hinit⟩
  | tail _ hstep ih =>
    rcases ih with ⟨m1, hsim1⟩
    rcases hstep_sim m1 _ _ hsim1 hstep with ⟨m2, _, hsim2⟩
    exact ⟨m2, hsim2⟩

-- ============================================================================
-- Part 3: Straight-Line & Cycle 1–3 Instruction/Loop/CRC/LICM Refinement Theorems
-- ============================================================================

structure X86State where
  gpr   : RegId → BitVec 64
  zmm32 : ZmmId → Lane16 → BitVec 32
  kmask : Lane16 → Bool
  zf    : Bool := false
  cf    : Bool := false
  mem   : BitVec 64 → BitVec 64 := fun _ => 0#64

def setGpr (st : X86State) (r : RegId) (v : BitVec 64) : X86State :=
  { st with gpr := fun x => if x == r then v else st.gpr x }

def setZmm (st : X86State) (z : ZmmId) (f : Lane16 → BitVec 32) : X86State :=
  { st with zmm32 := fun x => if x == z then f else st.zmm32 x }

inductive X86Inst where
  | movRI (dst : RegId) (imm : BitVec 64)
  | movRR (dst src : RegId)
  | addRR (dst src : RegId)
  | subRR (dst src : RegId)
  | imulRR (dst src : RegId)
  | shlRI (dst : RegId) (imm : Nat)
  | xorRR (dst src : RegId)
  | cmpRI (lhs : RegId) (imm : BitVec 64)
  | cmoveRR (dst src : RegId)
  | vpaddd (dst src1 src2 : ZmmId)
  | vpmulld (dst src1 src2 : ZmmId)

def stepInst (st : X86State) : X86Inst → X86State
  | .movRI d imm => setGpr st d imm
  | .movRR d s => setGpr st d (st.gpr s)
  | .addRR d s => setGpr st d (st.gpr d + st.gpr s)
  | .subRR d s => setGpr st d (st.gpr d - st.gpr s)
  | .imulRR d s => setGpr st d (st.gpr d * st.gpr s)
  | .shlRI d k => setGpr st d (st.gpr d <<< (k % 64))
  | .xorRR d s => setGpr st d (st.gpr d ^^^ st.gpr s)
  | .cmpRI lhs imm => { st with zf := (st.gpr lhs == imm) }
  | .cmoveRR d s => if st.zf then setGpr st d (st.gpr s) else st
  | .vpaddd d a b => setZmm st d (fun i => st.zmm32 a i + st.zmm32 b i)
  | .vpmulld d a b => setZmm st d (fun i => st.zmm32 a i * st.zmm32 b i)

def execProg (st : X86State) : List X86Inst → X86State
  | [] => st
  | i :: is => execProg (stepInst st i) is

theorem x86_add_refines_mir (st : X86State) (d s : RegId) :
    (execProg st [.addRR d s]).gpr d = st.gpr d + st.gpr s := by simp [execProg, stepInst, setGpr]

theorem x86_xor_self_refines_zero (st : X86State) (d : RegId) :
    (execProg st [.xorRR d d]).gpr d = 0#64 := by simp [execProg, stepInst, setGpr, BitVec.xor_self]

theorem x86_shl_refines_mul_pow2 (st : X86State) (d : RegId) (k : Nat) (hk : k < 64) :
    (execProg st [.shlRI d k]).gpr d = st.gpr d * BitVec.ofNat 64 (2 ^ k) := by
  simp [execProg, stepInst, setGpr, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem x86_avx512_vpaddd_refines (st : X86State) (d a b : ZmmId) (lane : Lane16) :
    (execProg st [.vpaddd d a b]).zmm32 d lane = st.zmm32 a lane + st.zmm32 b lane := by
  simp [execProg, stepInst, setZmm]

theorem x86_cmov_refines_select (st : X86State) (op d s : RegId) (k : BitVec 64) :
    (execProg st [.cmpRI op k, .cmoveRR d s]).gpr d =
      if (st.gpr op == k) then st.gpr s else st.gpr d := by
  simp only [execProg, stepInst, setGpr]; cases (st.gpr op == k) <;> simp

theorem x86_gpr_regalloc_preserves_eval
    (alloc : Nat → RegId) (env : Nat → BitVec 64) (st : X86State) (d s : Nat)
    (hsim : ∀ v, st.gpr (alloc v) = env v)
    (hinj : ∀ v, v ≠ d → alloc v ≠ alloc d) :
    let st' := stepInst st (.addRR (alloc d) (alloc s))
    let env' := fun v => if v == d then env d + env s else env v
    ∀ v, st'.gpr (alloc v) = env' v := by
  intro st' env' v; simp only [st', env', stepInst, setGpr]
  by_cases hv : v = d
  · subst hv; simp [hsim]
  · have hneq : (alloc v == alloc d) = false := beq_false_of_ne (hinj v hv)
    have hvn : (v == d) = false := beq_false_of_ne hv
    simp [hneq, hvn, hsim]

def crcFold (step : BitVec 32 → BitVec 64 → BitVec 32) (init : BitVec 32) : List (BitVec 64) → BitVec 32
  | [] => init
  | w :: ws => crcFold step (step init w) ws

theorem crcFold_append (step : BitVec 32 → BitVec 64 → BitVec 32) (c : BitVec 32) (xs ys : List (BitVec 64)) :
    crcFold step c (xs ++ ys) = crcFold step (crcFold step c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons w ws ih => simp [crcFold, ih]

theorem crcFold_xor_linear (step : BitVec 32 → BitVec 64 → BitVec 32)
    (hlin : ∀ c1 c2 w1 w2, step (c1 ^^^ c2) (w1 ^^^ w2) = step c1 w1 ^^^ step c2 w2)
    (c1 c2 : BitVec 32) (xs : List (BitVec 64)) :
    crcFold step (c1 ^^^ c2) xs =
      crcFold step c1 (List.replicate xs.length 0#64) ^^^ crcFold step c2 xs := by
  induction xs generalizing c1 c2 with
  | nil => simp [crcFold]
  | cons w ws ih =>
    have hstep : step (c1 ^^^ c2) w = step c1 0#64 ^^^ step c2 w := by
      have := hlin c1 c2 0#64 w; simpa using this
    simp only [List.length_cons, List.replicate_succ, crcFold, hstep]
    exact ih (step c1 0#64) (step c2 w)

theorem replicate_add_eq {α : Type} (a : α) (m n : Nat) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem x86_crc32c_xor_linearity_fold (step : BitVec 32 → BitVec 64 → BitVec 32)
    (hlin : ∀ c1 c2 w1 w2, step (c1 ^^^ c2) (w1 ^^^ w2) = step c1 w1 ^^^ step c2 w2)
    (seed : BitVec 32) (m0 m1 m2 : List (BitVec 64)) :
    crcFold step seed (m0 ++ m1 ++ m2) =
      crcFold step (crcFold step seed m0) (List.replicate (m1.length + m2.length) 0#64) ^^^
      crcFold step (crcFold step 0#32 m1) (List.replicate m2.length 0#64) ^^^
      crcFold step 0#32 m2 := by
  rw [crcFold_append, crcFold_append]
  have h1 : crcFold step (crcFold step seed m0) m1 =
      crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64) ^^^ crcFold step 0#32 m1 := by
    simpa using crcFold_xor_linear step hlin (crcFold step seed m0) 0#32 m1
  rw [h1]
  have h2 : crcFold step
        (crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64) ^^^ crcFold step 0#32 m1) m2 =
      crcFold step (crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64) ^^^ crcFold step 0#32 m1)
        (List.replicate m2.length 0#64) ^^^ crcFold step 0#32 m2 := by
    simpa using crcFold_xor_linear step hlin
      (crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64) ^^^ crcFold step 0#32 m1) 0#32 m2
  rw [h2]
  have h3 : crcFold step
        (crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64) ^^^ crcFold step 0#32 m1)
        (List.replicate m2.length 0#64) =
      crcFold step (crcFold step (crcFold step seed m0) (List.replicate m1.length 0#64))
        (List.replicate m2.length 0#64) ^^^
      crcFold step (crcFold step 0#32 m1) (List.replicate m2.length 0#64) := by
    simpa [List.length_replicate] using crcFold_xor_linear step hlin _ _ (List.replicate m2.length 0#64)
  rw [h3, replicate_add_eq, crcFold_append]

def ObsEq (live : RegId → Bool) (s1 s2 : X86State) : Prop :=
  (∀ r, live r = true → s1.gpr r = s2.gpr r) ∧ s1.mem = s2.mem

def topLoop (cond : X86State → Bool) (step : X86State → X86State) : Nat → X86State → X86State
  | 0, st => st
  | fuel + 1, st => if cond st then topLoop cond step fuel (step st) else st

def doWhileLoop (cond : X86State → Bool) (step : X86State → X86State) : Nat → X86State → X86State
  | 0, st => st
  | fuel + 1, st => let st' := step st; if cond st' then doWhileLoop cond step fuel st' else st'

def invertedLoop (cond : X86State → Bool) (step : X86State → X86State) (fuel : Nat) (st : X86State) : X86State :=
  match fuel with | 0 => st | f + 1 => if cond st then doWhileLoop cond step (f + 1) st else st

theorem doWhile_eq_topLoop_when_cond (cond : X86State → Bool) (step : X86State → X86State) :
    ∀ (fuel : Nat) (st : X86State), cond st = true →
      doWhileLoop cond step (fuel + 1) st = topLoop cond step (fuel + 1) st := by
  intro fuel; induction fuel with
  | zero => intro st hc; simp [doWhileLoop, topLoop, hc]
  | succ f ih =>
    intro st hc
    change (if cond (step st) then doWhileLoop cond step (f + 1) (step st) else step st) =
      if cond st then topLoop cond step (f + 1) (step st) else st
    rw [hc]; simp only [ite_true]
    cases hc' : cond (step st)
    · simp [topLoop, hc']
    · simpa [hc'] using ih (step st) hc'

theorem x86_inverted_loop_equiv (cond : X86State → Bool) (step : X86State → X86State)
    (fuel : Nat) (st : X86State) :
    invertedLoop cond step fuel st = topLoop cond step fuel st := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [invertedLoop]
    cases hc : cond st
    · simp [topLoop, hc]
    · simp only [ite_true]; exact doWhile_eq_topLoop_when_cond cond step f st hc

-- ============================================================================
-- VER-001 Addition: P0-01 Overlap-Guarded Vectorization & Arbitrary-Length
-- EVEX `{k1}` Masked Tail Refinement (`lower_x86.rs` bit-for-bit alignment)
-- ============================================================================

/-- Half-open element-range overlap test matching `lower_x86.rs`'s 4-instruction unsigned guard. -/
def rangesOverlap (src dst n : Nat) : Bool :=
  decide (src < dst + n) && decide (dst < src + n)

/-- Exact sequential element-by-element scalar copy `for i in 0..k { mem[dst+i] = mem[src+i] }`. -/
def seqCopyLoop (src dst : Nat) : Nat → (Nat → BitVec 32) → (Nat → BitVec 32)
  | 0, mem => mem
  | k + 1, mem =>
      let prev := seqCopyLoop src dst k mem
      fun a => if a = dst + k then prev (src + k) else prev a

/-- Simultaneous-load vector copy (models 16-lane AVX-512, 8-lane AVX2, AND `{k1}` masked tail). -/
def vecCopyBlock (src dst n : Nat) (mem : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun a => if dst ≤ a ∧ a < dst + n then mem (src + (a - dst)) else mem a

/-- Overlap-guarded vectorization emitted by `lower_x86.rs` on `MayAlias` slice pairs. -/
def guardedVecCopy (src dst n : Nat) (mem : Nat → BitVec 32) : Nat → BitVec 32 :=
  if rangesOverlap src dst n then seqCopyLoop src dst n mem else vecCopyBlock src dst n mem

private theorem seqCopyLoop_preserves_outside (src dst k : Nat) (mem : Nat → BitVec 32)
    (a : Nat) (hout : a < dst ∨ dst + k ≤ a) :
    seqCopyLoop src dst k mem a = mem a := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [seqCopyLoop]
    have hne : a ≠ dst + m := by omega
    simp only [hne, ↓reduceIte]
    exact ih (by omega)

private theorem seqCopyLoop_eq_vecCopyBlock_disjoint (src dst n k : Nat) (hk : k ≤ n)
    (hdisj : dst + n ≤ src ∨ src + n ≤ dst) (mem : Nat → BitVec 32) :
    ∀ a, seqCopyLoop src dst k mem a = vecCopyBlock src dst k mem a := by
  induction k with
  | zero =>
    intro a; unfold seqCopyLoop vecCopyBlock
    have h : ¬ (dst ≤ a ∧ a < dst + 0) := by omega
    rw [if_neg h]
  | succ m ih =>
    intro a
    simp only [seqCopyLoop, vecCopyBlock]
    by_cases ha : a = dst + m
    · subst ha
      have hsrc_out : src + m < dst ∨ dst + m ≤ src + m := by omega
      have hread : seqCopyLoop src dst m mem (src + m) = mem (src + m) :=
        seqCopyLoop_preserves_outside src dst m mem (src + m) hsrc_out
      have hsub : dst + m - dst = m := by omega
      simp [hread, hsub]
    · simp only [ha, ↓reduceIte]
      rw [ih (by omega) a]
      simp only [vecCopyBlock]
      by_cases hin : dst ≤ a ∧ a < dst + m
      · have hin2 : dst ≤ a ∧ a < dst + (m + 1) := ⟨hin.1, by omega⟩
        simp [hin, hin2]
      · have hin2 : ¬ (dst ≤ a ∧ a < dst + (m + 1)) := by omega
        simp [hin, hin2]

/-- **P0-01 Soundness Theorem**: For EVERY initial memory `mem`, base addresses `src`/`dst`, and
    arbitrary length `n` (including EVEX `{k1}` tail lengths `1..15` and full vector loops),
    `guardedVecCopy` is pointwise IDENTICAL to sequential `seqCopyLoop`! -/
theorem x86_p0_01_overlap_guarded_vec_exact_refinement
    (src dst n : Nat) (mem : Nat → BitVec 32) :
    guardedVecCopy src dst n mem = seqCopyLoop src dst n mem := by
  unfold guardedVecCopy
  cases hov : rangesOverlap src dst n
  · funext a
    unfold rangesOverlap at hov
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hov
    have hdisj : dst + n ≤ src ∨ src + n ≤ dst := by omega
    exact (seqCopyLoop_eq_vecCopyBlock_disjoint src dst n n (Nat.le_refl n) hdisj mem a).symm
  · rfl

/-- **P0-01 Sensitivity Counterexample**: Without the overlap guard, vector/masked-tail copy
    SILENTLY MISCOMPILES overlapping `cp(v, 7, v+1, 7)` (EVEX `{k1}` tail) and `cp(v, 16, v+1, 16)`! -/
theorem x86_p0_01_unguarded_vec_miscompiles_overlap :
    let init : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (i + 10)
    vecCopyBlock 0 1 7 init 2 ≠ seqCopyLoop 0 1 7 init 2 ∧
    vecCopyBlock 0 1 16 init 2 ≠ seqCopyLoop 0 1 16 init 2 := by
  decide

#print axioms x86_p0_01_overlap_guarded_vec_exact_refinement
#print axioms x86_p0_01_unguarded_vec_miscompiles_overlap

#print axioms readU64LE_writeU64LE_same
#print axioms readU64LE_writeU64LE_disjoint
#print axioms x86_vminps_nan_signed_zero_exact
#print axioms x86_vminps_concrete_witnesses
#print axioms x86_masked_mem_no_inactive_read
#print axioms x86_masked_store_no_inactive_write
#print axioms x86_aligned_move_requires_mod64
#print axioms x86_prologue_epilogue_abi_preserved
#print axioms x86_missing_epilogue_corrupts_rbx
#print axioms x86_cfg_star_refines_mir
#print axioms x86_crc32c_xor_linearity_fold
#print axioms x86_inverted_loop_equiv

end RaisinFormal.X86Refinement
