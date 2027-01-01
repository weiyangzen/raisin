#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-028]: Wave-25 Zero-Arena Pi-v3 Usage Ledger Stdlib & Slab Kernel RefEval Gate
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

for f in "$ROOT/stdlib/usage_ledger.rsn" "$ROOT/stdlib/slab_kernel.rsn" "$ROOT/tools/raisin_pi/main.rsn" "$ROOT/tests/v140/usage_ledger/test_usage_ledger.rsn"; do
  test -s "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

# Zero `arena` blocks in production functions of stdlib/usage_ledger.rsn (only allowed in @test)
PROD_ARENAS="$(awk '/^@test/{exit} /^[[:space:]]*\/\//{next} /arena[[:space:]]+[A-Za-z_][A-Za-z0-9_]*[[:space:]]*\(/{count++} END{print count+0}' "$ROOT/stdlib/usage_ledger.rsn")"
[[ "$PROD_ARENAS" == "0" ]] || { echo "FAIL: arena found in production usage_ledger.rsn ($PROD_ARENAS)" >&2; exit 1; }

"$X86" test "$ROOT/stdlib/usage_ledger.rsn" --stdlib "$ROOT/stdlib"
"$X86" test "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib"
"$X86" test "$ROOT/tests/v140/usage_ledger/test_usage_ledger.rsn" --stdlib "$ROOT/stdlib"
echo "[PLT-028] PASS: zero-arena Pi-v3 usage_ledger + slab_kernel RefEval green!"
