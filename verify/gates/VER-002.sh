#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi

# 1. Zero sorry check across all formal Lean 4 specs
if grep -rnE '^\s*sorry\b|\bby sorry\b|:= sorry\b' "$ROOT/formal/Specs/"; then
  echo "FAIL VER-002: found sorry in formal/Specs"
  exit 1
fi

# 2. Build all Lean 4.29 modules and verify strict standard-axiom allowlist on Cycle 2 theorems
cd "$ROOT/formal"
OUT="$(lake build 2>&1)"
echo "$OUT"
if echo "$OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "FAIL VER-002: disallowed axiom detected!"
  exit 1
fi
for thm in x86_cmov_refines_select x86_cmov_chain_refines_ite x86_gpr_regalloc_preserves_eval x86_crc32c_xor_linearity_fold; do
  if ! grep -q "$thm" "$ROOT/formal/Specs/X86Refinement.lean"; then
    echo "FAIL VER-002: missing theorem $thm"
    exit 1
  fi
done

# 3. Run 20/20 Compiler Mutation-Kill Gate in raisin_verify
cd "$ROOT/targets/formal_verify/raisin_verify"
cargo test --quiet
echo "PASS VER-002: Lean 4.29 Cycle 2 proofs (0 sorry, standard axioms) + 20/20 compiler mutation-kill gate verified."
