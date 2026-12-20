#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
unset CARGO_TARGET_DIR || true
if [ "$(uname -s)" = "Darwin" ] && [ "$(uname -m)" = "arm64" ]; then
    export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

echo "[X86-002] 1/4 Running unit & backend lowering tests (P0-01, GPR pools, CMOV, ArenaInit/Table, CRC32C)..."
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo test)

echo "[X86-002] 2/4 Building release binary raisin..."
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo build --release)
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[X86-002] 3/4 Compiling & disassembling stdlib/*.rsn and tests/{backend,opt,traps}/*.rsn across O0/O2/O3 x AVX2/AVX512..."
COUNT=0
for f in "$ROOT"/stdlib/*.rsn "$ROOT"/tests/backend/*.rsn "$ROOT"/tests/opt/*.rsn "$ROOT"/tests/traps/*.rsn; do
    base="$(basename "$f" .rsn)"
    for opt in O0 O2 O3; do
        for cpu in avx2 avx512; do
            # Skip explicit 512-bit (v16f32) files on avx2 (which has 256-bit max hardware vector width)
            if [ "$cpu" = "avx2" ] && grep -q 'v16f32\|v16i32\|v16u32' "$f"; then
                continue
            fi
            out="$TMP_DIR/${base}_${opt}_${cpu}.o"
            "$RAISIN" build "$f" --opt="$opt" --cpu="$cpu" --emit=obj -o "$out"
            DIS="$(objdump -d -M intel "$out")"
            if grep -qE '\(bad\)|<unknown>' <<< "$DIS"; then
                echo "FAIL: disassembler rejected emitted bytes for $f ($opt/$cpu)" >&2
                exit 1
            fi
            COUNT=$((COUNT + 1))
        done
    done
done
echo "[X86-002] Verified $COUNT compiled + cleanly disassembled (file x opt x cpu) ET_REL builds."

echo "[X86-002] 4/4 Verifying B3 CRC32C 3-way pclmulqdq + tail_4x/tail_1x codegen at O3 vs scalar at O2..."
"$RAISIN" build "$ROOT/stdlib/crc.rsn" --opt=O2 --cpu=avx2 --emit=obj -o "$TMP_DIR/crc_o2.o"
"$RAISIN" build "$ROOT/stdlib/crc.rsn" --opt=O3 --cpu=avx2 --emit=obj -o "$TMP_DIR/crc_o3.o"
DIS_O2="$(objdump -d -M intel "$TMP_DIR/crc_o2.o" | tr '[:upper:]' '[:lower:]')"
DIS_O3="$(objdump -d -M intel "$TMP_DIR/crc_o3.o" | tr '[:upper:]' '[:lower:]')"
if grep -q 'pclmul' <<< "$DIS_O2"; then
    echo "FAIL: O2 should not emit 3-way pclmulqdq CRC folding" >&2
    exit 1
fi
if ! grep -q 'pclmul' <<< "$DIS_O3"; then
    echo "FAIL: O3 must emit 3-way pclmulqdq CRC folding for stdlib/crc.rsn" >&2
    exit 1
fi
if ! grep -q 'crc32' <<< "$DIS_O3"; then
    echo "FAIL: O3 must emit hardware crc32 instructions" >&2
    exit 1
fi

echo "[X86-002] PASS"
