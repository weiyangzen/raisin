#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
unset CARGO_TARGET_DIR || true
if [ "$(uname -s)" = "Darwin" ] && [ "$(uname -m)" = "arm64" ]; then
    export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

echo "[X86-003] 1/3 Building Ring-0 release binary raisin..."
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo build --release)
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-003] 2/3 Checking fail-closed test CLI flags..."
set +e
"$RAISIN" test --bogus-flag >/dev/null 2>&1
rc=$?
set -e
if [ "$rc" -ne 2 ]; then
    echo "FAIL: raisin test --bogus-flag returned $rc (expected 2)" >&2
    exit 1
fi

echo "[X86-003] 3/3 Running Zero-Python native 5-way differential test engine over stdlib/ + tests/..."
TMP_JSON="$(mktemp)"
trap 'rm -f "$TMP_JSON"' EXIT
"$RAISIN" test "$ROOT/stdlib" "$ROOT/tests" --diff --rand-count=30 --json-out="$TMP_JSON"
grep -q '"status": "PASS"' "$TMP_JSON"
grep -q '"cache_tamper_checks": 4' "$TMP_JSON"
grep -q '"rand_programs_verified": 30' "$TMP_JSON"
if [ "$(uname -s)" = "Linux" ] && [ "$(uname -m)" = "x86_64" ]; then
    # On x86-64 Linux, assert genuine native execution of tests, traps, overlap, CRC, ABI, and guard pages!
    grep -q '"native_test_runs": [1-9]' "$TMP_JSON"
    grep -q '"native_trap_runs": [1-9]' "$TMP_JSON"
    grep -q '"overlap_cases_verified": [1-9]' "$TMP_JSON"
    grep -q '"crc_lengths_verified": [1-9]' "$TMP_JSON"
    grep -q '"abi_canary_checks": [1-9]' "$TMP_JSON"
    grep -q '"guard_page_checks": [1-9]' "$TMP_JSON"
fi

echo "[X86-003] PASS"
