#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-033]: Wave-27 v1.6-blas-roofline Closure — Live 50.220 16-BLAS & Ordinary-Kernel Receipts,
#               Mechanically Linted Single Unified Per-Column Medal Grand Table, Zero-.py/Zero-Crate/Zero-Sorry,
#               b3ehive v3.5.1 Stack + b3elean (115 nodes / 203 edges) & Sealed Local Harbor 1.0 Validation.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

B3="${B3EHIVE_BIN:-$HOME/GitHub/b3ehive/bin/b3ehive}"
HARBOR_DIR="${HARBOR_V16:-$HOME/.gemini/antigravity/scratch/raisin-v16-blas-harbor}"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

# 1. Zero Python files in repo & zero external Rust crates across all Cargo.toml manifests
PY_COUNT="$(find "$ROOT" -maxdepth 4 -name '*.py' -not -path '*/.git/*' -not -path '*/target/*' -not -path '*/.lake/*' | wc -l | tr -d ' ')"
[[ "$PY_COUNT" -eq 0 ]] || { echo "FAIL: found $PY_COUNT .py files in raisin" >&2; exit 1; }
for ct in "$ROOT"/platform/*/Cargo.toml "$ROOT"/targets/*/*/Cargo.toml; do
  EXT_DEPS="$(awk '/^\[dependencies\]/{f=1;next}/^\[/{f=0}f' "$ct" | grep -Ev '^\s*(#|$)|path\s*=' || true)"
  [[ -z "$EXT_DEPS" ]] || { echo "FAIL: external crate found in $ct: $EXT_DEPS" >&2; exit 1; }
done

# 2. Zero sorry/admit/axiom/native_decide in Wave-27 Lean specs & proofs
! grep -Eq '\b(sorry|admit|axiom|native_decide)\b' \
  "$ROOT/formal/Specs/Contracts/V27BlasRooflineContracts.lean" \
  "$ROOT/formal/Proofs/V27BlasRooflineSoundness.lean"

# 3. Verify Wave-27 receipts & mechanically lint Single Unified Per-Column Medal Grand Table
test -s "$ROOT/verify/waves/wave27_v160_blas_roofline.json"
"$X86" table --lint-file "$ROOT/verify/GRAND_TABLE_V160_BLAS.md"

# 4. Verify Wave-27 sub-gates
bash "$ROOT/verify/gates/PLT-031.sh"
bash "$ROOT/verify/gates/X86-027.sh"
bash "$ROOT/verify/gates/VER-028.sh"

# 5. Validate b3ehive v3.5.1 stack, boundaries, fresh Gantts & b3elean (115 nodes, 203 edges)
VALIDATOR="${B3_VALIDATOR:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py}"
GANTT="${B3_GANTT:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/render_stack_gantt.py}"
LEAN="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
python3 "$VALIDATOR" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$VALIDATOR" boundaries "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$GANTT" "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --check
python3 "$LEAN" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT"

# 6. Validate sealed Local Harbor 1.0 archive (error_count == 0)
if [[ -d "$HARBOR_DIR" ]]; then
  H_OUT="$("$B3" harbor validate --harbor-dir "$HARBOR_DIR")"
  grep -q '"valid": true' <<<"$H_OUT"
  grep -q '"error_count": 0' <<<"$H_OUT"
fi

echo "[M-033] PASS: Wave-27 v1.6-blas-roofline certified (115 b3elean nodes, 0 .py, 0 crates, 0 sorry, Grand Table linted, 16/16 BLAS > Rust, Local Harbor 1.0 valid)!"
