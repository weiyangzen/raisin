#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -sm)" == "Darwin arm64" ]] && [[ -z "${RUSTUP_TOOLCHAIN:-}" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
fi
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT/platform/raisin_prove_opt"
cargo test --quiet
echo "PASS PLT-002: raisin_prove_opt (i128 DBM, @r Arena UAF, ExternMayAlias, SSA Opt, SHA-256 Cache) verified."
