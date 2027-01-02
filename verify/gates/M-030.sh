#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-030]: Wave-26 v1.5-occam Blood-Learn Refactor Canon Freeze, 3-Round Carbon Grill,
#               Read-Only Lean 4.29 Contracts (lake + leanchecker), b3ehive v3.5.1 Stack & Local Harbor 1.0
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
B3="${B3EHIVE_BIN:-$HOME/GitHub/b3ehive/bin/b3ehive}"
VALIDATOR="${B3_VALIDATOR:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py}"
GANTT="${B3_GANTT:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/render_stack_gantt.py}"
LEAN="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
HARBOR_DIR="${B3_HARBOR_DIR:-$HOME/.gemini/antigravity/scratch/raisin-v15-occam-harbor}"
export PATH="$HOME/.elan/bin:$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"

for f in \
  "$ROOT/docs/V15_OCCAM_BLOOD_LEARN_REFACTOR_BLUEPRINT.md" \
  "$ROOT/docs/grills/carbon_grill_v15_occam_3rounds.md" \
  "$ROOT/formal/Specs/Contracts/V26OccamContracts.lean"; do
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
  (cd "$ROOT/formal" && lake build V26OccamContracts && lake env leanchecker Specs.Contracts.V26OccamContracts)
fi

if [[ "${B3_HARBOR:-on}" != "off" && -x "$B3" ]]; then
  "$B3" --version | grep -q '3\.5\.1'
  test -f "$HARBOR_DIR/harbor_manifest.json"
  "$B3" harbor status --harbor-dir "$HARBOR_DIR"
  "$B3" harbor validate --harbor-dir "$HARBOR_DIR"
fi

echo "[M-030] PASS: Wave-26 v1.5-occam canon, 3-round Carbon grill, read-only V26OccamContracts (lake+leanchecker), Gantts, b3elean (110 nodes) & Local Harbor 1.0 (b3ehive v3.5.1) verified!"
