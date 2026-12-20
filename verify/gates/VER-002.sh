#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
unset CARGO_TARGET_DIR || true
if [ "$(uname -s)" = "Darwin" ] && [ "$(uname -m)" = "arm64" ]; then
    export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

echo "[VER-002] 1/4 Verifying legacy Python script verify/check_coverage.py is deleted..."
if [ -e "$ROOT/verify/check_coverage.py" ]; then
    echo "FAIL: legacy verify/check_coverage.py must be deleted!" >&2
    exit 1
fi

echo "[VER-002] 2/4 Building Ring-0 native binary raisin-verify..."
(cd "$ROOT/targets/formal_verify/raisin_verify" && cargo build --release)
RV="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

if grep -q 'registry+' "$ROOT/targets/formal_verify/raisin_verify/Cargo.lock" 2>/dev/null; then
    echo "FAIL: external crates found in raisin_verify/Cargo.lock" >&2
    exit 1
fi

echo "[VER-002] 3/4 Checking fail-closed CLI flags (exit code 2)..."
set +e
"$RV" coverage --bogus >/dev/null 2>&1
rc=$?
set -e
if [ "$rc" -ne 2 ]; then
    echo "FAIL: expected exit code 2 for unknown flag, got $rc" >&2
    exit 1
fi

echo "[VER-002] 4/4 Running native raisin-verify coverage --self-test (142-cell Lean 4.29 oracle + 4/4 corrupted-manifest negative self-tests)..."
TMP_JSON="$(mktemp)"
trap 'rm -f "$TMP_JSON"' EXIT
"$RV" coverage --self-test --formal-dir="$ROOT/formal" --json-out="$TMP_JSON"
grep -q '"status": "PASS"' "$TMP_JSON"
grep -q '"axioms_clean": true' "$TMP_JSON"
grep -q '"manifest_bijection_machines_verified": 8' "$TMP_JSON"
grep -q 'delete_row:REJECTED_BY_LEAN_KERNEL' "$TMP_JSON"
grep -q 'mutate_guard:REJECTED_BY_LEAN_KERNEL' "$TMP_JSON"
grep -q 'string_bool:REJECTED_BY_STRICT_BOOL' "$TMP_JSON"
grep -q 'spoof_master_theorem:REJECTED_BY_CANONICAL_LOCK' "$TMP_JSON"

echo "[VER-002] PASS"
