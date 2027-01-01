#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-026]: Lean 4.29 Wave-25 Pi-v3 Usage Ledger Soundness & Conservation Proofs
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LEAN_VERIFIER="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"

grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$ROOT/formal/Proofs/V25UsageLedgerSoundness.lean"
! grep -Eq '\b(sorry|admit|axiom)\b' "$ROOT/formal/Proofs/V25UsageLedgerSoundness.lean"

(cd "$ROOT/formal" && lake build V25UsageLedgerContracts V25UsageLedgerSoundness)
python3 "$LEAN_VERIFIER" oracle lean:Proofs.V25UsageLedgerSoundness.v25_all_sound \
  --project "$ROOT/formal" \
  --spec-dir "$ROOT/formal/Specs/Contracts"

echo "[VER-026] PASS: V25UsageLedgerSoundness certified by lake + external leanchecker + standard axioms only!"
