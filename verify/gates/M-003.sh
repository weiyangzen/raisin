#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
bash "$ROOT/verify/gates/PLT-004.sh"
bash "$ROOT/verify/gates/X86-003.sh"
bash "$ROOT/verify/gates/VER-002.sh"
for f in \
  docs/grills/grill_cycle2_63a.md \
  verify/waves/cycle2_50165.json \
  verify/waves/cycle2_5055.json \
  verify/waves/cycle2_xray.md \
  verify/waves/cycle2_receipt.json
do
  test -s "$ROOT/$f" || { echo "FAIL M-003: missing $f"; exit 1; }
done
python3 "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py" \
  --inputs \
    "Raisin Cycle 1 (P0) 50.165=$ROOT/verify/waves/cycle1_50165.json" \
    "Raisin Cycle 2 (P1) 50.165=$ROOT/verify/waves/cycle2_50165.json" \
    "Raisin Cycle 1 (P0) 50.55=$ROOT/verify/waves/cycle1_5055.json" \
    "Raisin Cycle 2 (P1) 50.55=$ROOT/verify/waves/cycle2_5055.json" \
  --verify >/dev/null
echo "PASS M-003: Cycle 2 (Parent P1) gates, Lean 4.29, 20/20 mutations, dual-host silicon benchmarks, and verified Grand Table all green."
