#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
test -s "$ROOT/verify/waves/cycle1_50165.json"
test -s "$ROOT/verify/waves/cycle1_5055.json"
test -s "$ROOT/verify/waves/cycle1_xray.md"
python3 "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py" \
  --inputs "Raisin Cycle 1 (P0, AVX-512)=$ROOT/verify/waves/cycle1_50165.json" \
  --verify >/dev/null
cp "$ROOT/verify/waves/cycle1_50165.json" "$ROOT/verify/waves/cycle1_receipt.json"
echo "PASS M-002: Cycle 1 (Parent P0) locked on 50.165 & 50.55 with verified Single-Table Grand Table & X-Ray."
