#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-026]: Wave-26 v1.5-occam x86-64 check_alloc + verify_emitted_elf64,
#                 32-bit U32/U8 Bitwise Ops + Intra-Block ZBF, 8-Field TestConeSpec Warm Cache,
#                 Single-Binary 8*(N+1)-Byte Sentinel Batched @test Harness & Wave-25 Artifacts.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. Zero leaf->leaf imports check
! grep -Eq 'raisin_arm64|raisin_verify' "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"

# 2. Build & unit-test raisin_x86 (exercises check_alloc + verify_emitted_elf64 + ZBF + 32-bit bitwise ops)
cargo test --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

# 3. Verify TestConeSpec cold vs warm verdict caching (exact TestReport counters!) + --no-cache bypass
TMP_CACHE="$(mktemp -d /tmp/raisin_x86_026_cache.XXXXXX)"
trap 'rm -rf "$TMP_CACHE"' EXIT
export RAISIN_CACHE_DIR="$TMP_CACHE"

COLD_OUT="$("$X86" test "$ROOT/tests/v150/x86_occam/test_x86_zbf_batch_cone.rsn" --json)"
grep -q '"status": "PASS"' <<<"$COLD_OUT"
grep -q '"ref_test_runs": 12' <<<"$COLD_OUT"
grep -q '"cone_cache_hits": 0' <<<"$COLD_OUT"
grep -q '"cone_cache_misses": 4' <<<"$COLD_OUT"

WARM_OUT="$("$X86" test "$ROOT/tests/v150/x86_occam/test_x86_zbf_batch_cone.rsn" --json)"
grep -q '"status": "PASS"' <<<"$WARM_OUT"
grep -q '"ref_test_runs": 12' <<<"$WARM_OUT"
grep -q '"cone_cache_hits": 4' <<<"$WARM_OUT"
grep -q '"cone_cache_misses": 0' <<<"$WARM_OUT"

NOCACHE_OUT="$("$X86" test "$ROOT/tests/v150/x86_occam/test_x86_zbf_batch_cone.rsn" --no-cache --json)"
grep -q '"status": "PASS"' <<<"$NOCACHE_OUT"
grep -q '"cone_cache_hits": 0' <<<"$NOCACHE_OUT"
grep -q '"cone_cache_misses": 4' <<<"$NOCACHE_OUT"

# 4. On native Linux x86-64, verify single-binary batched execution & VirtualApple (avx2 -sha) profile!
if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  grep -Eq '"batched_native_binaries": [1-9]' <<<"$COLD_OUT"
  VA_OUT="$("$X86" test "$ROOT/tests/v150/x86_occam/test_x86_zbf_batch_cone.rsn" "$ROOT/tests/v150/prover_midend" --stdlib "$ROOT/stdlib" --cpu avx2 --cpu-features=-sha --no-cache --json)"
  grep -q '"status": "PASS"' <<<"$VA_OUT"
fi

# 5. Also verify tests/v150/prover_midend (1 pos + 2 neg @expect_err twins)
P_OUT="$("$X86" test "$ROOT/tests/v150/prover_midend" --stdlib "$ROOT/stdlib" --no-cache --json)"
grep -q '"status": "PASS"' <<<"$P_OUT"
grep -q '"positive_modules": 1' <<<"$P_OUT"
grep -q '"negative_modules": 2' <<<"$P_OUT"

# 6. Rebuild & non-regress ALL Wave-25 x86-64 artifacts
bash "$ROOT/verify/gates/X86-025.sh"

echo "[X86-026] PASS: x86-64 check_alloc + verify_emitted_elf64 + 32-bit bitwise/ZBF + 8-field TestConeSpec cache + batched harness + Wave-25 artifacts verified!"
