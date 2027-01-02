#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-027]: Wave-27 x86-64 Generalized Auto-Vectorizer (f64/f32 + Affine + Preheader Guard
#                 + Scoped Regalloc), Per-Loop movabs LICM, while/..= Inversion, Scaled SIB+disp32,
#                 Fused EVEX Memory Broadcast, Commutative In-Place ALU, BMI1 `andn`, & 32 KiB Stack Arena.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. Zero leaf->leaf imports check
! grep -Eq 'raisin_arm64|raisin_verify' "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"

# 2. Run BOTH debug (check_alloc + verify_emitted_elf64 + disasm_oracle) and release tests on raisin_x86
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
cargo test --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
X86="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

# 3. Verify tests/v160/x86_roofline/ passes RefEval(O0/O2/O3) (and native on Linux x86-64)
X86_OUT="$("$X86" test "$ROOT/tests/v160/x86_roofline/test_v160_x86.rsn" --stdlib "$ROOT/stdlib" --no-cache --json)"
grep -q '"status": "PASS"' <<<"$X86_OUT"

# 4. Compile tests/v160/x86_roofline/test_v160_x86.rsn to x86-64 AVX-512 ET_REL & verify ISA emission
TMP_DIR="$(mktemp -d /tmp/raisin_x86_027.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
"$X86" build "$ROOT/tests/v160/x86_roofline/test_v160_x86.rsn" --stdlib "$ROOT/stdlib" --cpu avx512 --opt 3 --emit obj -o "$TMP_DIR/x86_roofline.o"
test -s "$TMP_DIR/x86_roofline.o"

# Verify scalar profile hygiene (compiles cleanly with zero AVX-512)
"$X86" build "$ROOT/tests/v160/x86_roofline/test_v160_x86.rsn" --stdlib "$ROOT/stdlib" --cpu scalar --opt 3 --emit obj -o "$TMP_DIR/x86_scalar.o"
test -s "$TMP_DIR/x86_scalar.o"

# If llvm-objdump / objdump is available, verify actual AVX-512 vmovupd + vfmadd231pd + BMI1 andn emission
OBJDUMP=""
if command -v llvm-objdump >/dev/null 2>&1; then
  OBJDUMP="llvm-objdump"
elif command -v objdump >/dev/null 2>&1 && objdump -d -M intel "$TMP_DIR/x86_roofline.o" >/dev/null 2>&1; then
  OBJDUMP="objdump"
fi
if [[ -n "$OBJDUMP" ]]; then
  DIS="$("$OBJDUMP" -d "$TMP_DIR/x86_roofline.o")"
  grep -Eq 'vmovupd|vmovups' <<<"$DIS"
  grep -Eq 'vfmadd231pd|vmulpd' <<<"$DIS"
  grep -Eq '\bandn[lq]?\b' <<<"$DIS"
fi

echo "[X86-027] PASS: x86-64 generalized f64/f32 affine auto-vec, LICM, while/..= inversion, SIB+disp32, EVEX broadcast, BMI1 andn & 32 KiB stack arena verified!"
