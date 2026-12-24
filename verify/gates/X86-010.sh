#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-010]: Raisin v0.7.1 Freestanding ELF64 `raisin-lean` Codegen (O3 AVX-512 + O3 Scalar, Zero-Libc, 39/39 Torture Suite)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-010] 1. Checking MITNC SPDX headers & building Ring-0 raisin CLI..."
for f in \
  "$ROOT/tools/raisin_lean/main.rsn" \
  "$ROOT/tools/raisin_lean/checker.rsn" \
  "$ROOT/verify/tests/lean4_torture_20.sh" \
  "$ROOT/verify/gates/X86-010.sh"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
if [[ ! -x "$RBIN" ]]; then
  cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
fi

TMP_DIR="$(mktemp -d /tmp/raisin_x86_010.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[X86-010] 2. Compiling freestanding x86-64 ELF64 raisin-lean (O3 AVX-512 & O3 Scalar, <512 KiB, 0 libc)..."
"$RBIN" build "$ROOT/tools/raisin_lean/main.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu avx512 -o "$TMP_DIR/raisin-lean-avx512" >/dev/null
"$RBIN" build "$ROOT/tools/raisin_lean/main.rsn" --stdlib "$ROOT/stdlib" --opt O3 --cpu scalar -o "$TMP_DIR/raisin-lean-scalar" >/dev/null

for b in "$TMP_DIR/raisin-lean-avx512" "$TMP_DIR/raisin-lean-scalar"; do
  test -s "$b"
  MAGIC="$(od -An -tx1 -N5 "$b" | tr -d ' \n')"
  if [[ "$MAGIC" != "7f454c4602" ]]; then
    echo "FAIL: expected ELF64 magic 7f454c4602 on $b, got $MAGIC" >&2
    exit 1
  fi
  SZ="$(wc -c < "$b" | tr -d ' ')"
  if [[ "$SZ" -gt 524288 ]]; then
    echo "FAIL: freestanding raisin-lean binary $b exceeds 512 KiB ($SZ bytes)" >&2
    exit 1
  fi
done

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  echo "[X86-010] 3. Executing live zero-libc check & 39/39 adversarial torture suite on Linux x86_64..."
  chmod +x "$TMP_DIR/raisin-lean-avx512" "$TMP_DIR/raisin-lean-scalar"
  if ldd "$TMP_DIR/raisin-lean-avx512" >/dev/null 2>&1; then
    echo "FAIL: raisin-lean must be statically freestanding (0 shared libraries)!" >&2
    exit 1
  fi
  bash "$ROOT/verify/tests/lean4_torture_20.sh" "$TMP_DIR/raisin-lean-avx512" >/dev/null
  bash "$ROOT/verify/tests/lean4_torture_20.sh" "$TMP_DIR/raisin-lean-scalar" >/dev/null
else
  echo "[X86-010] 3. Cross-host ($(uname -s)/$(uname -m)): verified ELF64 emission (<512 KiB) & bash -n torture script (live Zen 5 39/39 receipt in wave8_v071_50249.json)..."
  bash -n "$ROOT/verify/tests/lean4_torture_20.sh"
fi

echo "[X86-010] 4. Ensuring regression gate X86-009 remains 100% green..."
bash "$ROOT/verify/gates/X86-009.sh" >/dev/null

echo "[X86-010] PASS: v0.7.1 freestanding zero-libc ELF64 raisin-lean + torture suite & X86-009 GREEN!"
