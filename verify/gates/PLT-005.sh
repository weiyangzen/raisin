#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
unset CARGO_TARGET_DIR

# 1. All 3 platform crates compile cleanly and pass all Wave-1/2 + v0.3 unit tests
(cd "$ROOT/platform/raisin_core" && cargo test)
(cd "$ROOT/platform/raisin_prove_opt" && cargo test)
(cd "$ROOT/platform/raisin_tt" && cargo test)

# 2. Required v0.3 stdlib, real-world apps, and >=18 v0.3 twin pairs exist
for f in stdlib/buf.rsn stdlib/str.rsn stdlib/hashmap.rsn stdlib/os.rsn stdlib/json.rsn \
         examples/04_cli_json_tool.rsn examples/05_generics_and_payload_enums.rsn docs/GUIDE.md; do
  if [[ ! -f "$ROOT/$f" ]]; then
    echo "FAIL PLT-005: missing required artifact '$f'"
    exit 1
  fi
done
V03_TWINS=$(ls -1 "$ROOT/tests/v03/twins/"*_err.rsn 2>/dev/null | wc -l | tr -d ' ')
if [[ "$V03_TWINS" -lt 18 ]]; then
  echo "FAIL PLT-005: expected >=18 v0.3 twin pairs, found $V03_TWINS"
  exit 1
fi

# 3. Full .rsn corpus check (stdlib + tests + examples across O0/O2/O3 + RaisinTT + RefEval)
(cd "$ROOT/tests/rsn_corpus_check" && cargo run --release --quiet -- "$ROOT")

# 4. Ring-0 & Zero-Python checks across platform/ + stdlib/ + tests/
if find "$ROOT/platform" "$ROOT/stdlib" "$ROOT/tests" "$ROOT/examples" -name '*.py' | grep -q .; then
  echo "FAIL PLT-005: Python file found in platform/stdlib/tests/examples"
  exit 1
fi
for lock in "$ROOT/platform/raisin_core/Cargo.lock" "$ROOT/platform/raisin_prove_opt/Cargo.lock" "$ROOT/platform/raisin_tt/Cargo.lock" "$ROOT/tests/rsn_corpus_check/Cargo.lock"; do
  if [[ -f "$lock" ]] && grep -q 'source = "registry+' "$lock"; then
    echo "FAIL PLT-005: external crate detected in $lock"
    exit 1
  fi
done

echo "PASS PLT-005: v0.3 frontend, dense prover/opt, multi-file RaisinTT, 5 general-purpose stdlib modules, 2 apps, $V03_TWINS v0.3 twin pairs, and GUIDE.md verified."
