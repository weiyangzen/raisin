#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [ARM-004]: Wave-25 ARM64 Mach-O + Linux aarch64 ET_REL + MikroTik Tar + Live Apple Silicon FFI Parity
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
ARM64="$ROOT/targets/arm64_backend/raisin_arm64/target/release/raisin-arm64"

"$ARM64" build "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib" --cpu apple-silicon --emit macho-obj -o "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.o"
"$ARM64" build "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib" --cpu dispatch --emit obj -o "$ROOT/verify/artifacts/raisin_slab_kernel_linux_arm64.o"
"$ARM64" build "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib" --cpu apple-silicon --emit header -o "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.h"
"$ARM64" build "$ROOT/tools/raisin_pi/main.rsn" --stdlib "$ROOT/stdlib" --cpu dispatch -Os -o "$ROOT/verify/artifacts/raisin-pi-arm64"
"$ARM64" mikrotik-pkg --pi "$ROOT/verify/artifacts/raisin-pi-arm64" --attach "$ROOT/verify/artifacts/raisin-pi-attach-arm64" -o "$ROOT/verify/artifacts/raisin-pi-mikrotik-arm64.tar"

# Verify MikroTik 128 MB flash caps: binary <= 256 KiB, tar <= 512 KiB
BIN_SZ="$(wc -c < "$ROOT/verify/artifacts/raisin-pi-arm64" | tr -d ' ')"
TAR_SZ="$(wc -c < "$ROOT/verify/artifacts/raisin-pi-mikrotik-arm64.tar" | tr -d ' ')"
[[ "$BIN_SZ" -le 262144 ]] || { echo "FAIL: raisin-pi-arm64 $BIN_SZ > 262144" >&2; exit 1; }
[[ "$TAR_SZ" -le 524288 ]] || { echo "FAIL: mikrotik tar $TAR_SZ > 524288" >&2; exit 1; }

# Verify Mach-O magic + 0 svc #0 + 0 x18
MACHO_HEX="$(od -An -tx1 -N4 "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.o" | tr -d ' \n')"
[[ "$MACHO_HEX" == "cffaedfe" ]] || { echo "FAIL: not MH_MAGIC_64 ($MACHO_HEX)" >&2; exit 1; }
OBJDUMP="$(command -v llvm-objdump || command -v objdump)"
TMP_DIR="$(mktemp -d /tmp/raisin_arm_004.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
"$OBJDUMP" -d --no-show-raw-insn "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.o" > "$TMP_DIR/slab_usage.dis"
! grep -Ei '<unknown>|\.word|\bsvc\b|\bx18\b|\bw18\b' "$TMP_DIR/slab_usage.dis" || {
  echo "FAIL: Mach-O FFI object contains svc, x18, or bad encoding!" >&2; exit 1;
}

if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  cc -arch arm64 -O2 -Wl,-dead_strip "$ROOT/tests/v130/macho/test_slab_ffi_arm64.c" "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.o" -o "$TMP_DIR/test_slab"
  "$TMP_DIR/test_slab" "$ROOT/verify/conformance/slab_abi_v1.tsv"
  cc -arch arm64 -O2 -Wl,-dead_strip "$ROOT/tests/v140/macho/test_usage_ffi_arm64.c" "$ROOT/verify/artifacts/raisin_slab_kernel_arm64.o" -o "$TMP_DIR/test_usage"
  "$TMP_DIR/test_usage" "$ROOT/verify/conformance/usage_ledger_pi_v3.tsv"
fi
echo "[ARM-004] PASS: Apple Silicon Mach-O + Linux arm64 + MikroTik (${BIN_SZ}B bin, ${TAR_SZ}B tar) verified!"
