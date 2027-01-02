#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
set -euo pipefail
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
B3="${B3:-$HOME/GitHub/b3ehive/bin/b3ehive}"
HARBOR="${HARBOR_V16:-/Users/wangweiyang/.gemini/antigravity/scratch/raisin-v16-blas-harbor}"

# 1. Verify zero .py files in raisin repo
PY_CNT="$(find "$ROOT" -name '*.py' -not -path '*/.git/*' -not -path '*/target/*' -not -path '*/.lake/*' | wc -l | tr -d ' ')"
test "$PY_CNT" -eq 0

# 2. Verify frozen read-only Lean 4.29 Wave-27 contracts build & pass external leanchecker
(cd "$ROOT/formal" && lake build V27BlasRooflineContracts && lake env leanchecker Specs.Contracts.V27BlasRooflineContracts)

# 3. Validate b3ehive v3.5.1 stack, boundaries, Gantts, and b3elean certification
python3 "$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT"
python3 "$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py" boundaries "$ROOT/blueprint_stack.json" --repo-root "$ROOT"
python3 "$HOME/.gemini/config/skills/execution-cron-builder/scripts/render_stack_gantt.py" "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --check
python3 "$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT"

# 4. Verify Local Harbor 1.0 exists & initialized cleanly
test -f "$HARBOR/harbor_manifest.json"
echo "[M-032] PASS: Wave-27 v1.6-blas-roofline contracts frozen, b3elean stack certified, and Local Harbor 1.0 ready!"
