#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-006]: Raisin v0.4 Module Hygiene, Generalized inout, Interactive TUI OsOps, impl/Generic Enum/loop/Or-Patterns & 14-Pattern Corpus
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-006] 1. Checking MITNC SPDX headers, zero Python & zero external crates..."
for f in \
  "$ROOT/platform/raisin_core/src/lexer.rs" \
  "$ROOT/platform/raisin_core/src/ast.rs" \
  "$ROOT/platform/raisin_core/src/parser.rs" \
  "$ROOT/platform/raisin_core/src/mono.rs" \
  "$ROOT/platform/raisin_core/src/module_loader.rs" \
  "$ROOT/platform/raisin_core/src/mir.rs" \
  "$ROOT/platform/raisin_core/src/ref_eval.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/platform/raisin_prove_opt/src/opt.rs" \
  "$ROOT/stdlib/os.rsn" \
  "$ROOT/stdlib/option.rsn" \
  "$ROOT/stdlib/result.rsn" \
  "$ROOT/stdlib/ringbuf.rsn" \
  "$ROOT/examples/06_design_patterns_and_tui.rsn" \
  "$ROOT/tests/v04/inout_general_ok.rsn" \
  "$ROOT/tests/v04/mod_a.rsn" \
  "$ROOT/tests/v04/mod_b_hygiene_ok.rsn" \
  "$ROOT/docs/V04_SPEC_AND_PATTERNS.md"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done
for lf in "$ROOT/platform/raisin_core/Cargo.lock" "$ROOT/platform/raisin_prove_opt/Cargo.lock"; do
  if [[ -f "$lf" ]] && grep -q 'registry+' "$lf"; then
    echo "FAIL: external crate found in $lf" >&2
    exit 1
  fi
done
if find "$ROOT/platform" "$ROOT/stdlib" "$ROOT/tests/v04" "$ROOT/examples" -name '*.py' -not -path '*/target/*' | grep -q .; then
  echo "FAIL: Python file found under platform/stdlib/tests/examples" >&2
  exit 1
fi

echo "[PLT-006] 2. Verifying >= 8 v0.4 1-mutation positive/negative twin pairs..."
TWIN_COUNT="$(ls -1 "$ROOT"/tests/v04/twins/*_err.rsn | wc -l | tr -d ' ')"
if [[ "$TWIN_COUNT" -lt 8 ]]; then
  echo "FAIL: expected >=8 v0.4 twin pairs, found $TWIN_COUNT" >&2
  exit 1
fi
for err_f in "$ROOT"/tests/v04/twins/*_err.rsn; do
  ok_f="${err_f%_err.rsn}_ok.rsn"
  test -f "$ok_f"
  grep -q '@expect_err(' "$err_f"
done

echo "[PLT-006] 3. Running raisin_core & raisin_prove_opt unit suites (incl. v0.4 Issues #1/#2/#4/#5 & prover/opt tests)..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet

echo "[PLT-006] 4. Ensuring regression gate PLT-005 remains green..."
bash "$ROOT/verify/gates/PLT-005.sh" >/dev/null

echo "[PLT-006] PASS: Hygiene (#4), resolve_stdlib_dir (#5), generalized inout (#2), TUI OsOps (#1), impl/Option/Result/RingBuf/14-pattern corpus & $TWIN_COUNT v0.4 twins verified!"
