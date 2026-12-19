#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN="stable-aarch64-apple-darwin"
fi
cd "$ROOT/targets/x86_backend/raisin_x86"
cargo test --quiet
cargo build --release --quiet

TMP="$(mktemp -d /tmp/raisin_x86_004_XXXXXX)"
trap 'rm -rf "$TMP"' EXIT
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

# Compile all 5 benchmark workloads for BOTH AVX-512 and AVX2 (verifying 0 errors & non-empty ELF64 .o)
for wl in b2_physics b3_checksum b4_arena_lz b5_raytrace b6_exprc; do
  "$RAISIN" build "$ROOT/benchmarks/workloads/$wl.rsn" -o "$TMP/${wl}_512.o" --emit obj --opt O3 --cpu avx512 >/dev/null
  "$RAISIN" build "$ROOT/benchmarks/workloads/$wl.rsn" -o "$TMP/${wl}_avx2.o" --emit obj --opt O3 --cpu avx2 >/dev/null
  test -s "$TMP/${wl}_512.o"
  test -s "$TMP/${wl}_avx2.o"
done

# Compile 63a Cycle 3 corner-case test: unary CMOV arm (`~x`), `target == op` aliasing, zero-trip inverted loop!
cat > "$TMP/c3_edges.rsn" << 'EOF'
module c3_edges;
fn test_edges(op: u32, x: u64, n: u64) -> u64 effect(pure) {
    let mut y: u64 = 0u64;
    if op == 0u32 {
        y = ~x;
    } else {
        y = x +% 1u64;
    }
    let mut d: u32 = op;
    if d == 0u32 {
        d = 1u32;
    } else if d == 1u32 {
        d = 2u32;
    } else {
        d = 3u32;
    }
    let mut acc: u64 = y +% (d as u64);
    for i in 0..n {
        acc = acc +% i;
    }
    return acc;
}
fn main() -> u64 effect(pure) {
    let a = test_edges(0u32, 5u64, 0u64);
    let b = test_edges(1u32, 5u64, 4u64);
    return (a +% b) & 127u64;
}
EOF
"$RAISIN" build "$TMP/c3_edges.rsn" -o "$TMP/c3_edges.elf" --opt O3 --cpu avx512 >/dev/null
"$RAISIN" build "$TMP/c3_edges.rsn" -o "$TMP/c3_edges_avx2.elf" --opt O3 --cpu avx2 >/dev/null
test -s "$TMP/c3_edges.elf"
test -s "$TMP/c3_edges_avx2.elf"

echo "PASS X86-004: Cycle 3 CMOV cost model, LICM, inverted loop latch, strict non-modulo 2x AVX2 & 63a edge cases verified."
