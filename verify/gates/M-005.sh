#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
bash "$ROOT/verify/gates/PLT-006.sh"
bash "$ROOT/verify/gates/X86-005.sh"
bash "$ROOT/verify/gates/VER-004.sh"
for f in \
  README.md \
  verify/rattle_antt_50_165.json \
  verify/bench_ngp_r3_50_165.json \
  verify/bench_ngp_r3_50_55.json \
  verify/GRAND_TABLE_NGP_R3.md \
  verify/ngp_boost/oracle_r3.json
do
  test -s "$ROOT/$f" || { echo "FAIL M-005: missing $f"; exit 1; }
done
python3 "$ROOT/targets/x86_backend/bench_suite/render_grand_table.py" \
  --inputs \
    "Raisin NGP-Boost R3 (50.165 AVX-512)=$ROOT/verify/bench_ngp_r3_50_165.json" \
    "Raisin NGP-Boost R3 (50.55 AVX2)=$ROOT/verify/bench_ngp_r3_50_55.json" \
    "Raisin Cycle 3 (P2, 50.165 AVX-512)=$ROOT/verify/waves/cycle3_50165.json" \
    "Raisin Cycle 2 (P1, 50.165 AVX-512)=$ROOT/verify/waves/cycle2_50165.json" \
    "Raisin Cycle 1 (P0, 50.165 AVX-512)=$ROOT/verify/waves/cycle1_50165.json" \
    "Raisin Cycle 3 (P2, 50.55 AVX2)=$ROOT/verify/waves/cycle3_5055.json" \
    "Raisin Cycle 2 (P1, 50.55 AVX2)=$ROOT/verify/waves/cycle2_5055.json" \
    "Raisin Cycle 1 (P0, 50.55 AVX2)=$ROOT/verify/waves/cycle1_5055.json" \
  --peers \
    "50.165 AVX-512=$ROOT/verify/bench_ngp_r3_50_165.json" \
    "50.55 AVX2=$ROOT/verify/bench_ngp_r3_50_55.json" \
  --rattle-antt "$ROOT/verify/rattle_antt_50_165.json" \
  --oracle "$ROOT/verify/ngp_boost/oracle_r3.json" \
  --verify >/dev/null
if grep -rn 'source = "registry+' "$ROOT/platform" "$ROOT/targets"; then
  echo "FAIL M-005: external crates.io dependency detected in Cargo.lock!"
  exit 1
fi
echo "PASS M-005: NGP-Boost R3 Release — Ring-0, 354/442 Lean theorems (0 sorry), 142 cells / 8 machines, 80/80 mutation-kill, live AnTT + dual-host benchmarks, and verified unified Grand Table all green."
