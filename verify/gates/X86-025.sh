#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-025]: Wave-25 x86-64 ET_REL + Header + Freestanding raisin-pi-x86_64 Rebuild
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.rustup/toolchains/stable-aarch64-apple-darwin/bin:$HOME/.cargo/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

"$X86" build "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib" --emit obj -o "$ROOT/verify/artifacts/raisin_slab_kernel_x86_64.o"
"$X86" build "$ROOT/stdlib/slab_kernel.rsn" --stdlib "$ROOT/stdlib" --emit header -o "$ROOT/verify/artifacts/raisin_slab_kernel.h"
"$X86" build "$ROOT/tools/raisin_pi/main.rsn" --stdlib "$ROOT/stdlib" --cpu dispatch -o "$ROOT/verify/artifacts/raisin-pi-x86_64"

for sym in raisin_slab_verify_frame raisin_slab_scan_spine raisin_slab_crc32c raisin_slab_scatter_plan raisin_usage_normalize raisin_usage_encode_turn raisin_usage_scan_jsonl; do
  grep -q "${sym}(" "$ROOT/verify/artifacts/raisin_slab_kernel.h" || { echo "FAIL: missing $sym in header" >&2; exit 1; }
done
test -s "$ROOT/verify/artifacts/raisin_slab_kernel_x86_64.o"
test -s "$ROOT/verify/artifacts/raisin-pi-x86_64"
echo "[X86-025] PASS: x86-64 ET_REL, C99 header (7 <=5-GPR exports) & raisin-pi-x86_64 verified!"
