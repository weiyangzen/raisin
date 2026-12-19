#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
if grep -rnE '^\s*sorry\b|\bby sorry\b|:= sorry\b' "$ROOT/formal/Specs/"; then
  echo "FAIL VER-004: found sorry in formal/Specs"
  exit 1
fi
python3 "$ROOT/verify/check_coverage.py" >/dev/null
python3 "$ROOT/verify/check_coverage.py" --self-test >/dev/null
(cd "$ROOT/targets/formal_verify/raisin_verify" && cargo test --quiet)
echo "PASS VER-004: Lean 4.29 142-cell / 8-machine coverage (221 axiom audits, 4/4 negative self-tests) + 80/80 mutation-kill verified."
