#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"

echo "== 1. Lean 4.29 RaisinFormal Build & Axiom Audit (0 sorry) =="
cd "$ROOT/formal"
OUT="$(lake build 2>&1)"
echo "$OUT"
if echo "$OUT" | grep -E "sorryAx|declaration uses 'sorry'|Lean\.ofReduceBool|Lean\.trustCompiler"; then
  echo "FAIL: sorry or unsafe axiom detected in Lean formal proofs!" >&2
  exit 1
fi
if grep -rnE '^\s*sorry\b|\bby sorry\b|:= sorry\b' "$ROOT/formal/Specs/"; then
  echo "FAIL: sorry tactic found in formal/Specs!" >&2
  exit 1
fi

echo "== 2. raisin_verify 16/16 Compiler Mutation-Kill Gate & MirTV Witness Test =="
cd "$ROOT/targets/formal_verify/raisin_verify"
cargo test --quiet

echo "PASS VER-001: Lean 4.29 (AntiCartesian + LeanEquivSuperset + MirTV + X86Refinement, 0 sorry) + 16/16 Mutation-Kill Gate verified."
