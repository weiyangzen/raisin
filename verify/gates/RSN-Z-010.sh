#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-010: Multi-Arch 3-Stage Bit-Exact Self-Hosting Bootstrap
# (sha256(stage2) == sha256(stage3), dynamic 64 MiB slab arena removing 128 KiB scratch cap,
# deterministic AArch64 + RISC-V 64 + x86-64 16 KiB ET_DYN PIE emission).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_zroid_gate}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_010.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-010 Gate: Multi-Arch 3-Stage Bit-Exact Self-Host Bootstrap"
echo "================================================================"

echo "[1/7] Verifying 8 modular self-hosted .rsn files & SPDX headers..."
for f in lexer.rsn parser.rsn prover.rsn codegen_x86.rsn codegen_arm64.rsn codegen_rv64.rsn elf64_pie.rsn main.rsn; do
  P="$ROOT/bootstrap/raisin_self_zroid/$f"
  test -f "$P"
  head -n 1 "$P" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0'
done

echo "[2/7] Running upstream raisin_core + raisin_elf64 regression tests & building Stage-0 raisin..."
cargo test --offline --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --release --quiet
cargo test --offline --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml" --release --quiet
cargo build --offline --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
STAGE0="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
MAIN="$ROOT/bootstrap/raisin_self_zroid/main.rsn"

echo "[3/7] Running authentic 3-stage bootstrap (Stage-0 -> Stage-1 -> Stage-2 == Stage-3)..."
"$STAGE0" build "$MAIN" -o "$TMP_DIR/raisin-stage1" --emit elf --opt O3 --cpu avx2 >/dev/null
chmod +x "$TMP_DIR/raisin-stage1"
"$TMP_DIR/raisin-stage1" build "$MAIN" -o "$TMP_DIR/raisin-stage2"
chmod +x "$TMP_DIR/raisin-stage2"
"$TMP_DIR/raisin-stage2" build "$MAIN" -o "$TMP_DIR/raisin-stage3"
chmod +x "$TMP_DIR/raisin-stage3"

cmp "$TMP_DIR/raisin-stage2" "$TMP_DIR/raisin-stage3"
SHA2="$(sha256sum "$TMP_DIR/raisin-stage2" | awk '{print $1}')"
SHA3="$(sha256sum "$TMP_DIR/raisin-stage3" | awk '{print $1}')"
test "$SHA2" = "$SHA3"
echo "  Fixed-point verified: sha256(stage2) == sha256(stage3) == $SHA2"

echo "[4/7] Verifying dynamic slab arena on >160 KiB single-file source (breaking old 128 KiB cap)..."
{
  echo "module big_file;"
  for k in $(seq 1 2600); do
    echo "// padding line $k to exceed legacy 128 KiB (131072 byte) read_buf ceiling in raisin_self"
  done
  echo "fn main() -> u64 effect(pure) { return 77u64; }"
} > "$TMP_DIR/big_160k.rsn"
BIG_SZ="$(wc -c < "$TMP_DIR/big_160k.rsn")"
test "$BIG_SZ" -gt 160000
"$TMP_DIR/raisin-stage2" build "$TMP_DIR/big_160k.rsn" -o "$TMP_DIR/big_s2"
chmod +x "$TMP_DIR/big_s2"
set +e; "$TMP_DIR/big_s2"; BIG_EC=$?; set -e
test "$BIG_EC" -eq 77
echo "  Large file ($BIG_SZ bytes > 160 KiB) compiled & executed cleanly (exit=$BIG_EC)"

echo "[5/7] Verifying Stage-2 == Stage-3 deterministic multi-arch 16 KiB PIEs (AArch64, RV64, x86-64)..."
cat > "$TMP_DIR/multi_prog.rsn" << 'RSNEOF'
module multi_prog;
fn fib(n: u64) -> u64 effect(pure) {
    if n <= 1u64 { return n; }
    return fib(n -% 1u64) +% fib(n -% 2u64);
}
fn main() -> u64 effect(pure) {
    let mut s: u64 = 0u64;
    for i in 0u64..8u64 { s = s +% fib(i); }
    return s;
}
RSNEOF

for tgt in aarch64 riscv64 x86_64; do
  "$TMP_DIR/raisin-stage2" build "$TMP_DIR/multi_prog.rsn" -o "$TMP_DIR/m_${tgt}_s2.pie" --target="$tgt" --pie
  "$TMP_DIR/raisin-stage3" build "$TMP_DIR/multi_prog.rsn" -o "$TMP_DIR/m_${tgt}_s3.pie" --target="$tgt" --pie
  cmp "$TMP_DIR/m_${tgt}_s2.pie" "$TMP_DIR/m_${tgt}_s3.pie"
  META="$(readelf -hlSdW "$TMP_DIR/m_${tgt}_s2.pie")"
  grep -q 'Type:[[:space:]]*DYN' <<< "$META"
  grep -q '0x4000' <<< "$META"
  grep -q 'GNU_RELRO' <<< "$META"
  grep -q '(RELR)' <<< "$META"
  grep -q 'FLAGS_1.*PIE' <<< "$META"
done

echo "[6/7] Verifying real objdump disassembly of self-hosted AArch64, RV64 & x86-64 PIEs..."
A64_DIS="$(aarch64-linux-gnu-objdump -d "$TMP_DIR/m_aarch64_s2.pie")"
if grep -qE '\.inst|<undefined>|unallocated' <<< "$A64_DIS"; then
  echo "FAIL: invalid AArch64 opcode in self-hosted PIE" >&2; exit 1
fi
for m in "bti" "paciasp" "autiasp" "svc" "ret"; do grep -q "$m" <<< "$A64_DIS"; done

RV_DIS="$(riscv64-linux-gnu-objdump -d "$TMP_DIR/m_riscv64_s2.pie")"
if grep -qE '\.insn|\.2byte|\.4byte|unimp|<unknown>' <<< "$RV_DIS"; then
  echo "FAIL: invalid RV64 opcode in self-hosted PIE" >&2; exit 1
fi
for m in "addi" "sd" "ld" "ecall" "ret"; do grep -q "$m" <<< "$RV_DIS"; done

X86_DIS="$(objdump -d "$TMP_DIR/m_x86_64_s2.pie")"
if grep -qE '\(bad\)|<unknown>' <<< "$X86_DIS"; then
  echo "FAIL: invalid x86-64 opcode in self-hosted PIE" >&2; exit 1
fi

echo "[7/7] Verifying unseen external program Stage-2 == Stage-0 live execution parity..."
"$STAGE0" build "$TMP_DIR/multi_prog.rsn" -o "$TMP_DIR/mp_s0" --emit elf --opt O3 --cpu avx2 >/dev/null
"$TMP_DIR/raisin-stage2" build "$TMP_DIR/multi_prog.rsn" -o "$TMP_DIR/mp_s2"
chmod +x "$TMP_DIR/mp_s0" "$TMP_DIR/mp_s2"
set +e
"$TMP_DIR/mp_s0"; EC0=$?
"$TMP_DIR/mp_s2"; EC2=$?
set -e
test "$EC0" -eq "$EC2"
test "$EC2" -eq 33

echo "RSN-Z-010 GATE PASS: 3-stage bit-exact fixed-point ($SHA2), >160 KiB slab, and multi-arch AArch64/RV64/x86-64 16 KiB PIEs verified!"
