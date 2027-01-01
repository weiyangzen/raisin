-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
import Specs.Contracts.V25UsageLedgerContracts

/-!
# Wave-25 (`VER-026`) Pi-v3 Usage-Only Ledger Soundness Proofs

Proves all frozen Wave-25 contracts in read-only `formal/Specs/Contracts/V25UsageLedgerContracts.lean`
with `0 sorry`, `0 axiom`, standard Lean axioms only (`{propext, Classical.choice, Quot.sound}`).
-/

namespace Proofs.V25UsageLedgerSoundness

open RaisinFormal.V25UsageLedger

/-- Output decomposition strictly conserves `outputNonReasoning + reasoning = outputTotal`. -/
theorem v25_output_conservation : OutputConservationProp := by
  intro r
  simp only [normalizeUsage, satSub]
  have hle : r.reasoningTokens ≤ Nat.max r.outputTokens r.reasoningTokens :=
    Nat.le_max_right r.outputTokens r.reasoningTokens
  omega

/-- Input decomposition is lossless with zero Anthropic `cacheWrite` double-counting. -/
theorem v25_input_conservation : InputConservationProp := by
  intro r hle
  simp only [normalizeUsage, satSub]
  omega

/-- Negative sensitivity counterexample: naive `input - cacheRead` (forgetting `cacheWrite`)
    double-counts `cacheWrite` by `4000` tokens on an Anthropic turn (`25000` total input). -/
theorem v25_naive_double_count_counterexample :
    let rawIn := 25000
    let cacheR := 15000
    let cacheW := 4000
    let naiveIn := rawIn - cacheR
    naiveIn + cacheR + cacheW ≠ rawIn := by
  decide

/-- Scanning any normalized non-zero Pi-v3 record recovers exact fields and increments turns by 1. -/
theorem v25_roundtrip_scan : RoundTripScanProp := by
  intro acc r
  dsimp only
  intro hpos
  simp only [normalizeUsage, totalTokens, scanAccum, satSub] at hpos ⊢
  have hle : r.reasoningTokens ≤ Nat.max r.outputTokens r.reasoningTokens :=
    Nat.le_max_right r.outputTokens r.reasoningTokens
  have hscore :
      (r.inputTokens - r.cacheReadTokens - r.cacheWriteTokens) + r.cacheWriteTokens +
          (Nat.max r.outputTokens r.reasoningTokens - r.reasoningTokens) + r.cacheReadTokens +
          r.reasoningTokens ≠ 0 := by
    omega
  rw [if_neg (by simpa [beq_iff_eq] using hscore)]

/-- Scanning a zero-token record is an exact no-op. -/
theorem v25_zero_skip : ZeroSkipProp := by
  intro acc r
  dsimp only
  intro hzero
  simp only [normalizeUsage, totalTokens, scanAccum, satSub] at hzero ⊢
  have hle : r.reasoningTokens ≤ Nat.max r.outputTokens r.reasoningTokens :=
    Nat.le_max_right r.outputTokens r.reasoningTokens
  have hscore :
      (r.inputTokens - r.cacheReadTokens - r.cacheWriteTokens) + r.cacheWriteTokens +
          (Nat.max r.outputTokens r.reasoningTokens - r.reasoningTokens) + r.cacheReadTokens +
          r.reasoningTokens = 0 := by
    omega
  simp [hscore]

/-- All 3 Wave-25 C-ABI exports fit strictly within `<= 6` SysV AMD64 / AAPCS64 GPRs. -/
theorem v25_gpr_budget : Wave25GprBudgetProp := by
  unfold Wave25GprBudgetProp gprBudgetOk
  omega

/-- Conformance spot-check on representative Anthropic & DeepSeek vectors via kernel `decide`. -/
theorem v25_conformance_spot_checks :
    normalizeUsage { inputTokens := 25000, outputTokens := 1200, cacheReadTokens := 15000, cacheWriteTokens := 4000, reasoningTokens := 500 } =
      { inputNonCached := 6000, outputTotal := 1200, cacheRead := 15000, cacheWrite := 4000, reasoning := 500, outputNonReasoning := 700 } ∧
    normalizeUsage { inputTokens := 32768, outputTokens := 8192, cacheReadTokens := 24576, cacheWriteTokens := 0, reasoningTokens := 7786 } =
      { inputNonCached := 8192, outputTotal := 8192, cacheRead := 24576, cacheWrite := 0, reasoning := 7786, outputNonReasoning := 406 } := by
  decide

/-- Combined Wave-25 soundness theorem certified by `verify_lean.py oracle`. -/
theorem v25_all_sound :
    OutputConservationProp ∧
    InputConservationProp ∧
    RoundTripScanProp ∧
    ZeroSkipProp ∧
    Wave25GprBudgetProp :=
  ⟨v25_output_conservation, v25_input_conservation, v25_roundtrip_scan, v25_zero_skip, v25_gpr_budget⟩

end Proofs.V25UsageLedgerSoundness
