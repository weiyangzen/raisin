#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-001: Backend-Neutral MachineIR & Direct Native AArch64 (EM_AARCH64=183)
# ARMv8.5-A/v9-A Encoder (NEON, PACIASP/AUTIASP, BTI c, SVC #0), 24-GPR/28-NEON RegAlloc & ELF64 Emission.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_001.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-001 Gate: Raisin Native AArch64 Backend (EM_AARCH64=183)"
echo "================================================================"

echo "[1/5] Zero-external-crate Ring-0 check..."
if grep -q 'registry+' "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.lock" 2>/dev/null; then
  echo "FAIL: external crate registry entry in raisin_aarch64/Cargo.lock" >&2
  exit 1
fi

echo "[2/5] Running cargo test --release on raisin_core, raisin_elf64, raisin_aarch64..."
cargo test --offline --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release
cargo test --offline --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml" --release
cargo test --offline --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml" --release

echo "[3/5] Building raisin-aarch64 CLI and emitting real AArch64 PIE / .so / .o binaries..."
cargo build --offline --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml" --release
BIN="$ROOT/targets/aarch64_backend/raisin_aarch64/target/release/raisin-aarch64"
test -x "$BIN"

"$BIN" isa-selftest -o "$TMP_DIR/isa_cov.pie"
"$BIN" build "$ROOT/examples/01_basics_types_and_match.rsn" -o "$TMP_DIR/ex01.pie" --emit=pie --opt=O2
"$BIN" build "$ROOT/examples/02_arena_soa_and_simd.rsn" -o "$TMP_DIR/ex02.so" --emit=so --soname=libex02_a64.so --opt=O2
"$BIN" build "$ROOT/examples/02_arena_soa_and_simd.rsn" -o "$TMP_DIR/ex02.o" --emit=obj --opt=O2

echo "[4/5] Verifying AArch64 disassembly with aarch64-linux-gnu-objdump -d (0 .inst/undefined)..."
for f in "$TMP_DIR/isa_cov.pie" "$TMP_DIR/ex01.pie" "$TMP_DIR/ex02.so" "$TMP_DIR/ex02.o"; do
  DIS="$(aarch64-linux-gnu-objdump -d "$f")"
  if grep -qE '\.inst|<undefined>|unallocated' <<< "$DIS"; then
    echo "FAIL: unknown AArch64 opcode in $f" >&2
    exit 1
  fi
done

ISA_DIS="$(aarch64-linux-gnu-objdump -d "$TMP_DIR/isa_cov.pie")"
for mnemonic in "bti" "paciasp" "autiasp" "svc" "tpidr_el0" "crc32cx" "fmla" "fadd" "fminnm" "fmaxv"; do
  if ! grep -q "$mnemonic" <<< "$ISA_DIS"; then
    echo "FAIL: expected AArch64 mnemonic '$mnemonic' missing from ISA coverage binary" >&2
    exit 1
  fi
done

echo "[5/5] Verifying readelf -hlSd + DWARF5 on real compiled .rsn AArch64 PIE..."
EX01_META="$(readelf -hlSdW "$TMP_DIR/ex01.pie")"
grep -q 'Machine:[[:space:]]*AArch64' <<< "$EX01_META"
grep -q 'Type:[[:space:]]*DYN' <<< "$EX01_META"
grep -q '0x4000' <<< "$EX01_META"
grep -q 'GNU_RELRO' <<< "$EX01_META"
grep -q '(RELR)' <<< "$EX01_META"
grep -q 'TLS' <<< "$EX01_META"
grep -q '\.debug_line' <<< "$EX01_META"
readelf --debug-dump=decodedline "$TMP_DIR/ex01.pie" | grep -q '01_basics_types_and_match.rsn'

echo "RSN-Z-001 GATE PASS: real AArch64 ARMv8.5-A/NEON/PAC/BTI 16 KiB PIE/.so/.o verified via objdump & readelf."
