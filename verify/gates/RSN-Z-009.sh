#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-009: Direct Native RISC-V 64 (RV64GC + RVV 1.0, EM_RISCV=243)
# Backend, LP64D psABI Register Allocator & 16 KiB PIE/.so/ET_REL Relocation Emitter.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_009.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-009 Gate: Raisin Native RV64GC + RVV 1.0 (EM_RISCV=243)"
echo "================================================================"

echo "[1/5] Zero-external-crate & zero-sibling-leaf check..."
if grep -q 'registry+' "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.lock" 2>/dev/null; then
  echo "FAIL: external crate registry entry in raisin_rv64/Cargo.lock" >&2
  exit 1
fi
if grep -q 'aarch64_backend\|x86_backend' "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.toml"; then
  echo "FAIL: forbidden sibling leaf dependency in raisin_rv64/Cargo.toml" >&2
  exit 1
fi

echo "[2/5] Running cargo test --release on raisin_core, raisin_elf64, raisin_rv64..."
cargo test --offline --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release
cargo test --offline --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml" --release
cargo test --offline --manifest-path "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.toml" --release

echo "[3/5] Building raisin-rv64 CLI and emitting real RV64GC+RVV PIE / .so / .o..."
cargo build --offline --manifest-path "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.toml" --release
BIN="$ROOT/targets/rv64_backend/raisin_rv64/target/release/raisin-rv64"
test -x "$BIN"

"$BIN" isa-selftest -o "$TMP_DIR/isa_rv64.pie"
"$BIN" build "$ROOT/examples/01_basics_types_and_match.rsn" -o "$TMP_DIR/ex01_rv64.pie" --emit=pie --opt=O2
"$BIN" build "$ROOT/examples/02_arena_soa_and_simd.rsn" -o "$TMP_DIR/ex02_rv64.so" --emit=so --soname=libex02_rv64.so --opt=O2
"$BIN" build "$ROOT/examples/02_arena_soa_and_simd.rsn" -o "$TMP_DIR/ex02_rv64.o" --emit=obj --opt=O2

echo "[4/5] Verifying RV64GC + RVV 1.0 disassembly with riscv64-linux-gnu-objdump -d..."
for f in "$TMP_DIR/isa_rv64.pie" "$TMP_DIR/ex01_rv64.pie" "$TMP_DIR/ex02_rv64.so" "$TMP_DIR/ex02_rv64.o"; do
  DIS="$(riscv64-linux-gnu-objdump -d "$f")"
  if grep -qE '\.insn|\.2byte|\.4byte|unimp|<unknown>' <<< "$DIS"; then
    echo "FAIL: unknown RV64 opcode in $f" >&2
    exit 1
  fi
done

ISA_DIS="$(riscv64-linux-gnu-objdump -d "$TMP_DIR/isa_rv64.pie")"
for mnemonic in "vsetvli" "vle32.v" "vse32.v" "vfmacc.vv" "vfadd.vv" "vfredusum.vs" "amoadd.d.aqrl" "ecall" "ret"; do
  if ! grep -q "$mnemonic" <<< "$ISA_DIS"; then
    echo "FAIL: expected RV64GC/RVV mnemonic '$mnemonic' missing from ISA coverage binary" >&2
    exit 1
  fi
done

echo "[5/5] Verifying readelf -hlSd + DWARF5 on real compiled .rsn RV64 PIE..."
META="$(readelf -hlSdW "$TMP_DIR/ex01_rv64.pie")"
grep -q 'Machine:[[:space:]]*RISC-V' <<< "$META"
grep -q 'Type:[[:space:]]*DYN' <<< "$META"
grep -q '0x4000' <<< "$META"
grep -q 'GNU_RELRO' <<< "$META"
grep -q '(RELR)' <<< "$META"
grep -q 'TLS' <<< "$META"
grep -q '\.debug_line' <<< "$META"
readelf --debug-dump=decodedline "$TMP_DIR/ex01_rv64.pie" | grep -q '01_basics_types_and_match.rsn'

echo "RSN-Z-009 GATE PASS: real RV64GC + RVV 1.0 16 KiB PIE/.so/.o verified via riscv64-linux-gnu-objdump & readelf."
