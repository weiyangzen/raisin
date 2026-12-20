#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
unset CARGO_TARGET_DIR || true
if [ "$(uname -s)" = "Darwin" ] && [ "$(uname -m)" = "arm64" ]; then
    export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

echo "[VER-003] 1/3 Building Ring-0 native binary raisin-verify..."
(cd "$ROOT/targets/formal_verify/raisin_verify" && cargo build --release)
RV="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-003] 2/3 Running executable Rust <-> Lean 4.29 shared-corpus conformance (DBM 3-way, BitVec32/64, RaisinTT, StateMachines, 142-cell partition)..."
TMP_JSON="$(mktemp)"
trap 'rm -f "$TMP_JSON"' EXIT
"$RV" conformance --formal-dir="$ROOT/formal" --json-out="$TMP_JSON"
grep -q '"status": "PASS"' "$TMP_JSON"
grep -q '"mismatches": \[\]' "$TMP_JSON"
grep -q '"manifest_total_cells": 142' "$TMP_JSON"

echo "[VER-003] 3/3 Running live Lean 4.29 multi-block .rsn witness verification (stdlib/math.rsn, tests/opt/passes.rsn, tests/tt/proofs_ok.rsn)..."
WIT_OUT="$("$RV" witness "$ROOT/stdlib/math.rsn" "$ROOT/tests/opt/passes.rsn" "$ROOT/tests/tt/proofs_ok.rsn")"
echo "$WIT_OUT"
grep -q '"status":"PASS"' <<< "$WIT_OUT"
grep -q '"multiblock_fn_witnesses":[1-9]' <<< "$WIT_OUT"
grep -q '"theorems_verified":[1-9]' <<< "$WIT_OUT"

echo "[VER-003] PASS"
