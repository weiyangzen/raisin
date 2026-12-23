#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [PLT-007]: Raisin v0.5 Bare-Metal Networking, Zero-Parse LE Byte-Memory, Hardware Rotate & RFC Crypto Stdlib
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[PLT-007] 1. Checking MITNC SPDX headers, zero Python & zero external crates..."
for f in \
  "$ROOT/platform/raisin_core/src/mir.rs" \
  "$ROOT/platform/raisin_core/src/module_loader.rs" \
  "$ROOT/platform/raisin_core/src/ref_eval.rs" \
  "$ROOT/platform/raisin_core/src/lib.rs" \
  "$ROOT/platform/raisin_prove_opt/src/prover.rs" \
  "$ROOT/platform/raisin_prove_opt/src/opt.rs" \
  "$ROOT/platform/raisin_prove_opt/src/lib.rs" \
  "$ROOT/stdlib/os.rsn" \
  "$ROOT/stdlib/net.rsn" \
  "$ROOT/tests/v05/pos_byte_mem_rot.rsn" \
  "$ROOT/tests/v05/pos_net_crypto_vectors.rsn" \
  "$ROOT/tests/v05/pos_udp_mmsg_loopback.rsn" \
  "$ROOT/docs/grills/carbon_grill_v05_rpc.md" \
  "$ROOT/verify/gates/PLT-007.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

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

if find "$ROOT" -name '*.py' -not -path '*/target/*' -not -path '*/.git/*' | grep -q .; then
  echo "FAIL: Python file found in repository" >&2
  exit 1
fi
if grep -En '(^[[:space:]]*|[|;&(][[:space:]]*)python3?([[:space:]]|$)' "$ROOT"/verify/gates/*.sh | grep -v ':[0-9]*:[[:space:]]*#' >/dev/null 2>&1; then
  echo "FAIL: found forbidden python invocation in verify/gates/*.sh" >&2
  exit 1
fi

echo "[PLT-007] 2. Verifying >= 10 v0.5 1-mutation positive/negative twin pairs & SPDX headers..."
TWIN_COUNT="$(ls -1 "$ROOT"/tests/v05/twins/*_err.rsn | wc -l | tr -d ' ')"
if [[ "$TWIN_COUNT" -lt 10 ]]; then
  echo "FAIL: expected >=10 v0.5 twin pairs, found $TWIN_COUNT" >&2
  exit 1
fi
for err_f in "$ROOT"/tests/v05/twins/*_err.rsn; do
  ok_f="${err_f%_err.rsn}_ok.rsn"
  test -f "$ok_f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$err_f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$ok_f"
  grep -q '@expect_err(' "$err_f"
done

echo "[PLT-007] 3. Running raisin_core, raisin_prove_opt & raisin_tt unit suites..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --quiet
cargo test --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --quiet

echo "[PLT-007] 4. Running full Ring-0 .rsn corpus verifier (stdlib/net.rsn, stdlib/os.rsn, tests/v05/ across O0/O2/O3 + RaisinTT + RefEval)..."
(cd "$ROOT/tests/rsn_corpus_check" && cargo run --release --quiet -- "$ROOT")

echo "[PLT-007] 5. Ensuring regression gate PLT-006 remains green..."
bash "$ROOT/verify/gates/PLT-006.sh" >/dev/null

echo "[PLT-007] PASS: ByteLoadLe/ByteStoreLe, BitRot, 11 net/process OsOps, stdlib/net.rsn (CRC16/SipHash-2-4/BLAKE3-256), $TWIN_COUNT v0.5 twins & full corpus verified!"
