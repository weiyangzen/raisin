#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-028]: Wave-25 v1.4-usage Canon Freeze (Zero-Arena Pi-v3 Usage Ledger, Read-Only Lean Contract, TSV, b3elean)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
VALIDATOR="${B3_VALIDATOR:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py}"
GANTT="${B3_GANTT:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/render_stack_gantt.py}"
LEAN="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
export PATH="$HOME/.elan/bin:$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"

for f in \
  "$ROOT/docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md" \
  "$ROOT/formal/Specs/Contracts/V25UsageLedgerContracts.lean" \
  "$ROOT/verify/conformance/usage_ledger_pi_v3.tsv"; do
  test -s "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
[[ -z "$PY_FILES" ]] || { echo "FAIL: .py forbidden in raisin: $PY_FILES" >&2; exit 1; }

python3 "$VALIDATOR" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$VALIDATOR" boundaries "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$GANTT" "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --check
if [[ "${B3_FORMAL_VERIFIER:-on}" != "off" ]]; then
  python3 "$LEAN" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT"
fi
echo "[M-028] PASS: Wave-25 v1.4-usage canon, read-only Lean contract, TSV, Gantts & b3elean verified!"
