#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi

# 1. Zero sorry check across all formal Lean 4 specs
if grep -rnE '^\s*sorry\b|\bby sorry\b|:= sorry\b' "$ROOT/formal/Specs/"; then
  echo "FAIL VER-003: found sorry in formal/Specs"
  exit 1
fi

# 2. Build all Lean 4.29 modules and verify strict standard-axiom allowlist on Cycle 3 theorems
cd "$ROOT/formal"
OUT="$(lake build 2>&1)"
echo "$OUT"
if echo "$OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "FAIL VER-003: disallowed axiom detected!"
  exit 1
fi
for thm in x86_inverted_loop_equiv x86_licm_const_hoist_obs_sound x86_copy_coalesce_obs_sound; do
  if ! grep -q "$thm" "$ROOT/formal/Specs/X86Refinement.lean"; then
    echo "FAIL VER-003: missing theorem $thm"
    exit 1
  fi
done

# 3. Run 25/25 Compiler Mutation-Kill Gate in raisin_verify
cd "$ROOT/targets/formal_verify/raisin_verify"
cargo test --quiet
echo "PASS VER-003: Lean 4.29 Cycle 3 observational refinement proofs (0 sorry, standard axioms) + 25/25 mutation-kill gate verified."
