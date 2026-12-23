#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-008]: Raisin v0.6 Opt-1 MIR Small-Function Inlining, Register-Resident BLAKE3/SipHash & Opt-3 Fast Prover (Strictly Excluding Opt-2 io_uring)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-008] 1. Checking MITNC SPDX headers, Opt-2 (io_uring) 100% exclusion, zero Python & zero external crates..."
for f in \
  "$ROOT/platform/raisin_prove_opt/src/opt.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/platform/raisin_prove_opt/src/lib.rs" \
  "$ROOT/stdlib/net.rsn" \
  "$ROOT/verify/gates/PLT-008.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

if grep -rnE 'IoUring|iouring|io_uring' \
  "$ROOT/platform/raisin_core/src" \
  "$ROOT/platform/raisin_prove_opt/src" \
  "$ROOT/platform/raisin_tt/src" \
  "$ROOT/stdlib" \
  "$ROOT/targets/x86_backend/raisin_x86/src" >/dev/null 2>&1; then
  echo "FAIL: forbidden Opt-2 (io_uring) reference detected in promoted tree!" >&2
  exit 1
fi

for lf in \
  "$ROOT/platform/raisin_core/Cargo.lock" \
  "$ROOT/platform/raisin_prove_opt/Cargo.lock" \
  "$ROOT/platform/raisin_tt/Cargo.lock" \
  "$ROOT/tests/rsn_corpus_check/Cargo.lock"; do
  if [[ -f "$lf" ]] && grep -q 'registry+' "$lf"; then
    echo "FAIL: external crate found in $lf" >&2
    exit 1
  fi
done

if find "$ROOT" -name '*.py' -not -path '*/target/*' -not -path '*/.lake/*' -not -path '*/.git/*' | grep -q .; then
  echo "FAIL: Python file found in repository" >&2
  exit 1
fi
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh | grep -v ':[0-9]*:[[:space:]]*#' >/dev/null 2>&1; then
  echo "FAIL: found forbidden python invocation in verify/gates/*.sh" >&2
  exit 1
fi

echo "[PLT-008] 2. Verifying Opt-1 & Opt-3 unit suites (inlining, aliased inout, MayAlias reset, fast DBM parity)..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --quiet

echo "[PLT-008] 3. Running Ring-0 .rsn corpus verifier across Opt-1+Opt-3 default & OFAT toggles (RAISIN_NO_INLINE=1 / RAISIN_LEGACY_PROVER=1)..."
(cd "$ROOT/tests/rsn_corpus_check" && cargo run --release --quiet -- "$ROOT")
(cd "$ROOT/tests/rsn_corpus_check" && RAISIN_NO_INLINE=1 cargo run --release --quiet -- "$ROOT")
(cd "$ROOT/tests/rsn_corpus_check" && RAISIN_LEGACY_PROVER=1 cargo run --release --quiet -- "$ROOT")

echo "[PLT-008] 4. Ensuring regression gate PLT-007 remains 100% green..."
bash "$ROOT/verify/gates/PLT-007.sh" >/dev/null

echo "[PLT-008] PASS: Opt-1 MIR small-fn inlining + register-resident BLAKE3/SipHash + Opt-3 fast prover verified (Opt-2 excluded, OFAT parity & PLT-007 GREEN)!"
