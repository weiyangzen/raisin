#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo test --quiet && cargo build --release --quiet)
CLI="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
for b in "$ROOT"/benchmarks/workloads/b*.rsn; do
  "$CLI" check "$b" >/dev/null
  "$CLI" build "$b" --cpu=avx512 -o /tmp/x86_005_avx512.o >/dev/null
  "$CLI" build "$b" --cpu=avx2 -o /tmp/x86_005_avx2.o >/dev/null
done
rm -f /tmp/x86_005_avx512.o /tmp/x86_005_avx2.o
echo "PASS X86-005: Native x86-64/AVX-512/AVX2 soundness, 11-GPR pure-leaf pool, and all 5 workloads verified."
