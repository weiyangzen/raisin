#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"

bash "$ROOT/verify/gates/PLT-005.sh"
bash "$ROOT/verify/gates/X86-004.sh"
bash "$ROOT/verify/gates/VER-003.sh"

for f in \
  README.md \
  docs/grills/grill_cycle3_63a.md \
  verify/waves/cycle3_50165.json \
  verify/waves/cycle3_5055.json \
  verify/waves/cycle3_xray.md \
  verify/waves/cycle3_receipt.json \
  verify/waves/final_grand_table.md
do
  test -s "$ROOT/$f" || { echo "FAIL M-004: missing $f"; exit 1; }
done

python3 "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py" \
  --inputs \
    "Raisin Cycle 1 (P0, 50.165 AVX-512)=$ROOT/verify/waves/cycle1_50165.json" \
    "Raisin Cycle 2 (P1, 50.165 AVX-512)=$ROOT/verify/waves/cycle2_50165.json" \
    "Raisin Cycle 3 (P2, 50.165 AVX-512)=$ROOT/verify/waves/cycle3_50165.json" \
    "Raisin Cycle 1 (P0, 50.55 AVX2)=$ROOT/verify/waves/cycle1_5055.json" \
    "Raisin Cycle 2 (P1, 50.55 AVX2)=$ROOT/verify/waves/cycle2_5055.json" \
    "Raisin Cycle 3 (P2, 50.55 AVX2)=$ROOT/verify/waves/cycle3_5055.json" \
  --peers \
    "50.165 AVX-512=$ROOT/verify/waves/cycle3_50165.json" \
    "50.55 AVX2=$ROOT/verify/waves/cycle3_5055.json" \
  --verify >/dev/null

# Verify Ring-0 zero external crates.io dependencies across all Rust crates
if grep -rn 'source = "registry+' "$ROOT/platform" "$ROOT/targets"; then
  echo "FAIL M-004: external crates.io dependency detected in Cargo.lock!"
  exit 1
fi
if grep -rn --include='Cargo.toml' -E '^[a-zA-Z0-9_-]+\s*=\s*"[0-9]' "$ROOT/platform" "$ROOT/targets" | grep -vE ':(version|edition)\s*='; then
  echo "FAIL M-004: external crates.io dependency detected in Cargo.toml!"
  exit 1
fi

echo "PASS M-004: Cycle 3 (Parent P2, Final Release) Ring-0, Lean 4.29 (23 thms, 0 sorry), 25/25 mutation kill, dual-host silicon benchmarks, and verified Grand Table all green."
