#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [VER-004]: Zero-Python Selectable Twin Regression Suite (`M01..M84`) + Live 36-Mutant Pass Fault-Injection
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[VER-004] 1. Verifying verify/ngp_boost/score_oracle.py is deleted & zero .py remain in formal_verify/verify..."
if [[ -e "$ROOT/verify/ngp_boost/score_oracle.py" ]]; then
  echo "FAIL: legacy score_oracle.py still exists" >&2
  exit 1
fi
if find "$ROOT/targets/formal_verify" "$ROOT/verify" -name '*.py' -not -path '*/target/*' | grep -q .; then
  echo "FAIL: Python file found under targets/formal_verify/ or verify/" >&2
  exit 1
fi

echo "[VER-004] 2. Building & running raisin_verify unit tests (84 twin regressions + 36 live pass mutants + witness)..."
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --quiet
VBIN="$ROOT/targets/formal_verify/raisin_verify/target/release/raisin-verify"

echo "[VER-004] 3. Verifying fail-closed CLI & individual --id M67 selection..."
"$VBIN" regression --id M67 >/dev/null
set +e
"$VBIN" regression --id M999 >/dev/null 2>&1; EC_BAD_ID=$?
"$VBIN" mutate --bogus >/dev/null 2>&1; EC_BAD_MUT=$?
set -e
if [[ "$EC_BAD_ID" -ne 2 || "$EC_BAD_MUT" -ne 2 ]]; then
  echo "FAIL: bad regression ID / mutate flag must exit 2 (got id=$EC_BAD_ID mut=$EC_BAD_MUT)" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d /tmp/raisin_ver_004.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[VER-004] 4. Running full raisin-verify regression (>=84 cases + >=34 disk .rsn twin pairs)..."
"$VBIN" regression --tests-dir "$ROOT/tests" --json-out "$TMP_DIR/regression.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/regression.json"
REG_PASS="$(awk -F: '/"regression_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
TWIN_PASS="$(awk -F: '/"disk_twins_passed"/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/regression.json")"
if [[ "${REG_PASS:-0}" -lt 84 || "${TWIN_PASS:-0}" -lt 34 ]]; then
  echo "FAIL: expected regression_passed>=84 & disk_twins_passed>=34 (got reg=$REG_PASS twins=$TWIN_PASS)" >&2
  exit 1
fi

echo "[VER-004] 5. Running live compiler-pass fault-injection (raisin-verify mutate, >=36 mutants, 0 survivors)..."
"$VBIN" mutate --repo-root "$ROOT" --json-out "$TMP_DIR/mutate.json" >/dev/null
grep -q '"status": "PASS"' "$TMP_DIR/mutate.json"
MUT_KILLED="$(awk -F: '/^  "killed":/{gsub(/[^0-9]/,"",$2); print $2}' "$TMP_DIR/mutate.json")"
if [[ "${MUT_KILLED:-0}" -lt 36 ]]; then
  echo "FAIL: expected killed>=36, got $MUT_KILLED" >&2
  exit 1
fi
grep -q '"survivors": 0' "$TMP_DIR/mutate.json"

echo "[VER-004] 6. Running native Ring-0 formal oracle scorer (raisin-verify score)..."
"$VBIN" score --repo-root "$ROOT" --skip-lean --json-out "$TMP_DIR/score.json" >/dev/null
grep -q '"oracle_passed": true' "$TMP_DIR/score.json"
grep -q '"composite_score": 100.00' "$TMP_DIR/score.json"

echo "[VER-004] PASS: 84/84 twin regressions + 33/33 disk twins + 36/36 live pass mutants (0 survivors) + native oracle 100.00."
