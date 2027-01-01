-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
-- Frozen Read-Only Wave-25 Contract: Pi-v3 Usage-Only Ledger Conservation & ABI Bounds
-- Owned strictly by top#M-028 (read-only for ver#VER-026 proofs).

namespace RaisinFormal.V25UsageLedger

/-- Raw provider token counters matching `zenpi::backend::Usage`. -/
structure RawUsage where
  inputTokens : Nat
  outputTokens : Nat
  cacheReadTokens : Nat
  cacheWriteTokens : Nat
  reasoningTokens : Nat
  deriving DecidableEq, Repr

/-- Normalized Pi-v3 usage counters matching `@vibe-cafe/vibe-usage` `pi-session-jsonl.js`. -/
structure NormUsage where
  inputNonCached : Nat
  outputTotal : Nat
  cacheRead : Nat
  cacheWrite : Nat
  reasoning : Nat
  outputNonReasoning : Nat
  deriving DecidableEq, Repr

/-- Saturating subtraction without underflow. -/
def satSub (a b : Nat) : Nat := a - b

/-- Canonical Pi-v3 token normalization (no Anthropic `cacheWrite` double-count). -/
def normalizeUsage (r : RawUsage) : NormUsage :=
  let inputNonCached := satSub (satSub r.inputTokens r.cacheReadTokens) r.cacheWriteTokens
  let outputTotal := Nat.max r.outputTokens r.reasoningTokens
  let outputNonReasoning := satSub outputTotal r.reasoningTokens
  { inputNonCached := inputNonCached
    outputTotal := outputTotal
    cacheRead := r.cacheReadTokens
    cacheWrite := r.cacheWriteTokens
    reasoning := r.reasoningTokens
    outputNonReasoning := outputNonReasoning }

/-- Total billable/tracked token score for a normalized Pi-v3 record. -/
def totalTokens (n : NormUsage) : Nat :=
  n.inputNonCached + n.outputTotal + n.cacheRead + n.cacheWrite

/-- Pi-v3 scanner aggregation step (mirroring `pi-session-jsonl.js` & `raisin_usage_scan_jsonl`). -/
structure UsageTotals where
  turns : Nat
  inputNonCached : Nat
  cacheRead : Nat
  cacheWrite : Nat
  outputNonReasoning : Nat
  reasoning : Nat
  deriving DecidableEq, Repr

def emptyTotals : UsageTotals :=
  { turns := 0, inputNonCached := 0, cacheRead := 0, cacheWrite := 0, outputNonReasoning := 0, reasoning := 0 }

/-- Accumulate one assistant Pi-v3 usage object into running totals. -/
def scanAccum (acc : UsageTotals) (uInput uOutput uCacheRead uCacheWrite uReasoning : Nat) : UsageTotals :=
  let outNonReas := satSub uOutput uReasoning
  let score := uInput + uCacheWrite + outNonReas + uCacheRead + uReasoning
  if score == 0 then
    acc
  else
    { turns := acc.turns + 1
      inputNonCached := acc.inputNonCached + uInput
      cacheRead := acc.cacheRead + uCacheRead
      cacheWrite := acc.cacheWrite + uCacheWrite
      outputNonReasoning := acc.outputNonReasoning + outNonReas
      reasoning := acc.reasoning + uReasoning }

/-- C-ABI GPR budget predicate (`<= 6` GPRs for SysV AMD64 & AAPCS64). -/
def gprBudgetOk (gprs : Nat) : Prop := gprs ≤ 6

/-- Contract 1: output decomposition conserves `outputTotal = outputNonReasoning + reasoning`. -/
def OutputConservationProp : Prop :=
  ∀ r : RawUsage,
    let n := normalizeUsage r
    n.outputNonReasoning + n.reasoning = n.outputTotal

/-- Contract 2: when `cacheRead + cacheWrite <= inputTokens`, input decomposition is lossless (zero double-count). -/
def InputConservationProp : Prop :=
  ∀ r : RawUsage,
    r.cacheReadTokens + r.cacheWriteTokens ≤ r.inputTokens →
    let n := normalizeUsage r
    n.inputNonCached + n.cacheRead + n.cacheWrite = r.inputTokens

/-- Contract 3: scanning a normalized non-zero Pi-v3 record recovers exact fields and increments turns by 1. -/
def RoundTripScanProp : Prop :=
  ∀ (acc : UsageTotals) (r : RawUsage),
    let n := normalizeUsage r
    totalTokens n > 0 →
    scanAccum acc n.inputNonCached n.outputTotal n.cacheRead n.cacheWrite n.reasoning =
      { turns := acc.turns + 1
        inputNonCached := acc.inputNonCached + n.inputNonCached
        cacheRead := acc.cacheRead + n.cacheRead
        cacheWrite := acc.cacheWrite + n.cacheWrite
        outputNonReasoning := acc.outputNonReasoning + n.outputNonReasoning
        reasoning := acc.reasoning + n.reasoning }

/-- Contract 4: scanning a zero-token record is an exact no-op. -/
def ZeroSkipProp : Prop :=
  ∀ (acc : UsageTotals) (r : RawUsage),
    let n := normalizeUsage r
    totalTokens n = 0 →
    scanAccum acc n.inputNonCached n.outputTotal n.cacheRead n.cacheWrite n.reasoning = acc

/-- Contract 5: all 3 Wave-25 FFI exports fit strictly within `<= 6` GPRs (4, 4, 4). -/
def Wave25GprBudgetProp : Prop :=
  gprBudgetOk 4 ∧ gprBudgetOk 4 ∧ gprBudgetOk 4

end RaisinFormal.V25UsageLedger
