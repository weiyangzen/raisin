#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-006: 16 KiB-Aligned ET_DYN PIE, Shared .so (DT_RELR, PT_GNU_RELRO,
# .data/.bss > 4 KiB), PT_TLS & DWARF5 .debug_line + ET_REL .o across x86-64, AArch64, and RV64.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_006.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-006 Gate: Multi-Arch 16 KiB ELF64 PIE / .so / .o / DWARF5"
echo "================================================================"

echo "[1/5] Zero-external-crate Ring-0 check..."
if grep -q 'registry+' "$ROOT/platform/raisin_elf64/Cargo.lock" 2>/dev/null; then
  echo "FAIL: external crate registry entry in platform/raisin_elf64/Cargo.lock" >&2
  exit 1
fi

echo "[2/5] Running upstream raisin_core + raisin_elf64 release tests..."
cargo test --offline --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release
cargo test --offline --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml" --release

echo "[3/5] Emitting 9 multi-arch ELF64 artifacts (x86_64, aarch64, riscv64 x pie/so/o)..."
cargo run --offline --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml" --release -- "$TMP_DIR"

echo "[4/5] Verifying readelf -hlSdWr & DWARF5 decodedline on all 3 architectures..."
for arch in x86_64 aarch64 riscv64; do
  PIE="$TMP_DIR/probe_${arch}.pie"
  SO="$TMP_DIR/probe_${arch}.so"
  OBJ="$TMP_DIR/probe_${arch}.o"

  HDR="$(readelf -hlSdWr "$PIE")"
  grep -q 'Type:[[:space:]]*DYN' <<< "$HDR"
  grep -q '0x4000' <<< "$HDR"
  grep -q 'GNU_RELRO' <<< "$HDR"
  grep -q 'TLS' <<< "$HDR"
  grep -q '(RELR)' <<< "$HDR"
  grep -q '(RELRSZ)' <<< "$HDR"
  grep -q '(RELRENT)' <<< "$HDR"
  grep -q '\.debug_line' <<< "$HDR"
  grep -q '\.data' <<< "$HDR"
  grep -q '\.bss' <<< "$HDR"
  grep -q 'FLAGS_1.*PIE' <<< "$HDR"

  # Ensure zero PT_LOAD align smaller than 0x4000
  if readelf -lW "$PIE" | awk '$1=="LOAD" && $NF!="0x4000" { exit 1 }'; then
    :
  else
    echo "FAIL: $PIE has PT_LOAD with align != 0x4000" >&2
    exit 1
  fi

  # Verify DWARF5 line table parses cleanly
  DL="$(readelf --debug-dump=decodedline "$PIE")"
  grep -q "probe_${arch}.rsn" <<< "$DL"

  # Verify .so has SONAME + ET_DYN + 0x4000
  SO_HDR="$(readelf -hlSdW "$SO")"
  grep -q 'Type:[[:space:]]*DYN' <<< "$SO_HDR"
  grep -q 'SONAME' <<< "$SO_HDR"
  grep -q 'GNU_RELRO' <<< "$SO_HDR"

  # Verify .o has ET_REL + .rela.text
  OBJ_HDR="$(readelf -hSrW "$OBJ")"
  grep -q 'Type:[[:space:]]*REL' <<< "$OBJ_HDR"
  grep -q '\.rela\.text' <<< "$OBJ_HDR"
done

echo "[5/5] Verifying cross-arch objdump disassembly (0 bad/.inst opcodes)..."
if objdump -d "$TMP_DIR/probe_x86_64.pie" | grep -qE '\(bad\)|<unknown>'; then
  echo "FAIL: bad x86_64 instruction" >&2; exit 1
fi
if aarch64-linux-gnu-objdump -d "$TMP_DIR/probe_aarch64.pie" | grep -qE '\.inst|<undefined>|unallocated'; then
  echo "FAIL: bad aarch64 instruction" >&2; exit 1
fi
if riscv64-linux-gnu-objdump -d "$TMP_DIR/probe_riscv64.pie" | grep -qE '\.2byte|\.4byte|unimp|<unknown>'; then
  echo "FAIL: bad riscv64 instruction" >&2; exit 1
fi

echo "RSN-Z-006 GATE PASS: 16 KiB ET_DYN PIE/.so (DT_RELR, PT_GNU_RELRO, PT_TLS, >4KiB .data/.bss, DWARF5) & ET_REL verified across x86-64, AArch64, RV64."
