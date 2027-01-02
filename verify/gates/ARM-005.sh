#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [ARM-005]: Wave-26 v1.5-occam ARM64 d8..d15 Scalar FP RA, neon_crypto v16..19 Fix,
#                 Value-inout Disjoint Slot Fix, 16B Chunk-Looped NEON 4s/2d, 16B Loop Align,
#                 Intra-Block ZBF, check_alloc + verify_emitted, Native `raisin-arm64 test --diff`
#                 & Wave-25 ARM64 Artifact Non-Regression.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

# 1. Zero leaf->leaf imports check (arm MUST NOT import x86 or ver)
! grep -Eq 'raisin_x86|raisin_verify' "$ROOT/targets/arm64_backend/raisin_arm64/Cargo.toml"

# 2. Zero callee-saved v8..v10 clobber in emit_helper_sha256
! grep -En 'asm\.(eor_16b|add_4s|ldr_q|sha256h|sha256h2)\((8|9|10),' "$ROOT/targets/arm64_backend/raisin_arm64/src/neon_crypto.rs"

# 3. Build & unit-test raisin-arm64 (includes check_alloc + verify_emitted_elf64 + verify_emitted_macho_arm64 + llvm-objdump)
cargo test --release --manifest-path "$ROOT/targets/arm64_backend/raisin_arm64/Cargo.toml"
cargo build --release --manifest-path "$ROOT/targets/arm64_backend/raisin_arm64/Cargo.toml"
ARM64="$ROOT/targets/arm64_backend/raisin_arm64/target/release/raisin-arm64"

# 4. Disassembly audit on ARM64 FP + NEON kernel verifying real `fmla`, `fadd`, `stp d8`, `0 svc`, `0 x18`
TMP_DIR="$(mktemp -d /tmp/raisin_arm_005.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
OBJDUMP="$(command -v llvm-objdump || command -v objdump)"
"$ARM64" build "$ROOT/stdlib/blas.rsn" --stdlib "$ROOT/stdlib" --cpu apple-silicon --emit macho-obj -o "$TMP_DIR/blas_arm64.o"
"$OBJDUMP" -d --no-show-raw-insn "$TMP_DIR/blas_arm64.o" > "$TMP_DIR/blas_arm64.dis"
grep -Eiq '\bfmla\b' "$TMP_DIR/blas_arm64.dis" || { echo "FAIL: missing NEON fmla in blas_arm64.o" >&2; exit 1; }
grep -Eiq '\bstp\s+d8' "$TMP_DIR/blas_arm64.dis" || { echo "FAIL: missing callee-saved d8..d15 FP RA in blas_arm64.o" >&2; exit 1; }
! grep -Ei '<unknown>|\.word|\bsvc\b|\bx18\b|\bw18\b' "$TMP_DIR/blas_arm64.dis" || {
  echo "FAIL: blas_arm64.o contains svc, x18, or bad encoding" >&2; exit 1;
}

# 5. Native Apple Silicon / Linux ARM64 differential execution (`raisin-arm64 test --diff`)
"$ARM64" test "$ROOT/tests/v150/arm64_occam/test_arm64_fp_neon_inout.rsn" --diff
"$ARM64" test "$ROOT/tests/v150/prover_midend/pos_v150_prover_midend.rsn" --stdlib "$ROOT/stdlib" --diff
"$ARM64" test "$ROOT/stdlib/simd.rsn" --stdlib "$ROOT/stdlib" --diff
"$ARM64" test "$ROOT/stdlib/random.rsn" --stdlib "$ROOT/stdlib" --diff
"$ARM64" test "$ROOT/stdlib/blas.rsn" --stdlib "$ROOT/stdlib" --diff

# 6. Rebuild & non-regress ALL Wave-25 ARM64 artifacts (Mach-O, Linux aarch64 ET_REL, MikroTik <=256KiB bin / <=512KiB tar)
bash "$ROOT/verify/gates/ARM-004.sh"

echo "[ARM-005] PASS: ARM64 d8..d15 FP RA + NEON 4s/2d + check_alloc/verify_emitted + native raisin-arm64 test --diff + Wave-25 artifacts verified!"
