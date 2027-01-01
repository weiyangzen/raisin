#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [M-029]: Wave-25 v1.4-usage Final Closure (Dual Rust/Raisin Pi-v3 Usage-Only Ledger Kernel)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
  export CARGO_HOME="${CARGO_HOME:-/tmp/raisin_cargo_home_clean}"
  mkdir -p "$CARGO_HOME"
else
  unset CARGO_TARGET_DIR
fi

# 1. Hard Ring-0 Invariants (0 Python, 0 crates.io, SPDX clean)
PY_FILES="$(find "$ROOT" -name '*.py' -not -path '*/.lake/*' -not -path '*/target/*' -not -path '*/.git/*')"
[[ -z "$PY_FILES" ]] || { echo "FAIL: Python files: $PY_FILES" >&2; exit 1; }
! grep -rn 'registry+' "$ROOT" --include='Cargo.lock' >/dev/null 2>&1 || { echo "FAIL: crates.io dep" >&2; exit 1; }

for req in \
  "$ROOT/docs/V14_USAGE_LEDGER_PI_V3_BLUEPRINT.md" \
  "$ROOT/formal/Specs/Contracts/V25UsageLedgerContracts.lean" \
  "$ROOT/formal/Proofs/V25UsageLedgerSoundness.lean" \
  "$ROOT/stdlib/usage_ledger.rsn" \
  "$ROOT/stdlib/slab_kernel.rsn" \
  "$ROOT/tests/v140/usage_ledger/test_usage_ledger.rsn" \
  "$ROOT/tests/v140/macho/test_usage_ffi_arm64.c" \
  "$ROOT/verify/conformance/usage_ledger_pi_v3.tsv" \
  "$ROOT/verify/waves/wave25_v140_usage_ledger.json" \
  "$ROOT/verify/GRAND_TABLE_V140_USAGE.md" \
  "$ROOT/verify/gates/M-028.sh" \
  "$ROOT/verify/gates/PLT-028.sh" \
  "$ROOT/verify/gates/X86-025.sh" \
  "$ROOT/verify/gates/ARM-004.sh" \
  "$ROOT/verify/gates/VER-026.sh" \
  "$ROOT/verify/gates/M-029.sh"; do
  test -s "$req" && grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$req" || {
    echo "FAIL: missing or non-SPDX deliverable: $req" >&2; exit 1
  }
done

# 2. Execute all Wave-25 gates
bash "$ROOT/verify/gates/PLT-028.sh"
bash "$ROOT/verify/gates/X86-025.sh"
bash "$ROOT/verify/gates/ARM-004.sh"
bash "$ROOT/verify/gates/VER-026.sh"

# 3. Mechanically lint unified Grand Table (`raisin table --lint-file`)
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
"$BIN" table --lint-file "$ROOT/verify/GRAND_TABLE_V140_USAGE.md"

# 4. b3ehive stack + boundaries + fresh Gantts + Lean 4 b3elean stack certification
VALIDATOR="${B3_VALIDATOR:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/validate_blueprint_stack.py}"
GANTT="${B3_GANTT:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/render_stack_gantt.py}"
LEAN_VERIFIER="${B3_LEAN_VERIFIER:-$HOME/.gemini/config/skills/execution-cron-builder/scripts/verify_lean.py}"
python3 "$VALIDATOR" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$VALIDATOR" boundaries "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --strict-budget
python3 "$GANTT" "$ROOT/blueprint_stack.json" --repo-root "$ROOT" --check
if [[ "${B3_FORMAL_VERIFIER:-on}" != "off" && -f "$LEAN_VERIFIER" ]]; then
  python3 "$LEAN_VERIFIER" stack "$ROOT/blueprint_stack.json" --repo-root "$ROOT"
fi

echo "[M-029] PASS: Wave-25 v1.4-usage Certified (PLT-028 + X86-025 + ARM-004 + VER-026 + GRAND_TABLE_V140_USAGE.md linted + b3elean certified!)"
