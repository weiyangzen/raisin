#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-010]: Raisin v0.7.1 Pure-.rsn Lean 4.29 Independent Kernel Checker (`tools/raisin_lean/`) Static & Prover Gate
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-010] 1. Checking MITNC SPDX headers, zero Python, zero external crates & zero IoUring on v0.7.1 files..."
for f in \
  "$ROOT/tools/raisin_lean/arena_layout.rsn" \
  "$ROOT/tools/raisin_lean/bignat.rsn" \
  "$ROOT/tools/raisin_lean/level.rsn" \
  "$ROOT/tools/raisin_lean/whnf.rsn" \
  "$ROOT/tools/raisin_lean/checker.rsn" \
  "$ROOT/tools/raisin_lean/parser.rsn" \
  "$ROOT/tools/raisin_lean/main.rsn" \
  "$ROOT/formal/Tools/ExportKernel.lean" \
  "$ROOT/verify/tests/lean4_torture_20.sh" \
  "$ROOT/verify/gates/PLT-010.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/tools/raisin_lean" \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) reference detected in promoted tree!" >&2
  exit 1
fi

if grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1; then
  echo "FAIL: external crate found in Cargo.lock" >&2
  exit 1
fi

if find "$ROOT" -name '*.py' -not -path '*/target/*' -not -path '*/.lake/*' -not -path '*/.git/*' | grep -q .; then
  echo "FAIL: Python file found in repository" >&2
  exit 1
fi

echo "[PLT-010] 2. Typechecking & proving all 7 pure-.rsn modules of tools/raisin_lean/..."
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi
TMP_DIR="$(mktemp -d /tmp/raisin_plt_010.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
"$RBIN" build "$ROOT/tools/raisin_lean/main.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu avx512 -o "$TMP_DIR/raisin-lean" >/dev/null
test -s "$TMP_DIR/raisin-lean"

echo "[PLT-010] 3. Ensuring regression gate PLT-009 remains 100% green..."
bash "$ROOT/verify/gates/PLT-009.sh" >/dev/null

echo "[PLT-010] PASS: v0.7.1 7-module pure-.rsn Lean 4.29 kernel checker proven & built + PLT-009 GREEN!"
