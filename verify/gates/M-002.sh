#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
unset CARGO_TARGET_DIR || true

echo "[M-002] 1/3 Verifying dual-host Wave-1 differential receipts (50.165 AVX-512 & 50.55 AVX2)..."
R165="$ROOT/verify/waves/wave1_diff_50165.json"
R55="$ROOT/verify/waves/wave1_diff_5055.json"
RCONF="$ROOT/verify/waves/wave1_conformance.json"
for f in "$R165" "$R55" "$RCONF"; do
    if [ ! -s "$f" ]; then
        echo "FAIL: missing or empty Wave-1 receipt $f" >&2
        exit 1
    fi
    grep -q '"status": "PASS"' "$f"
done

# 50.165 must exercise scalar + avx2 + avx512 natively
grep -q '"avx512"' "$R165"
grep -q '"native_test_runs": [1-9]' "$R165"
grep -q '"native_trap_runs": [1-9]' "$R165"
grep -q '"overlap_cases_verified": 945' "$R165"
grep -q '"crc_lengths_verified": 279' "$R165"
grep -q '"guard_page_checks": 180' "$R165"
grep -q '"failures": \[\]' "$R165"

# 50.55 must exercise scalar + avx2 natively
grep -q '"avx2"' "$R55"
grep -q '"native_test_runs": [1-9]' "$R55"
grep -q '"native_trap_runs": [1-9]' "$R55"
grep -q '"overlap_cases_verified": 630' "$R55"
grep -q '"crc_lengths_verified": 186' "$R55"
grep -q '"failures": \[\]' "$R55"

echo "[M-002] 2/3 Verifying Rust <-> Lean 4.29 142-cell / DBM / BitVec / RaisinTT conformance receipt..."
grep -q '"total_conformance_cases": 102' "$RCONF"
grep -q '"manifest_total_cells": 142' "$RCONF"
grep -q '"mismatches": \[\]' "$RCONF"

echo "[M-002] 3/3 Re-verifying live Lean 4.29 conformance + coverage oracle..."
RV="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"
"$RV" conformance --formal-dir="$ROOT/formal" >/dev/null

echo "[M-002] PASS (Wave-1 Dual-Host Differential & Conformance Closure verified)"
