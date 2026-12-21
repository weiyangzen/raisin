#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-015:
#   - Live `raisin` wiring of `raisin_mod_cache` (`driver_wire.rs`, `RSNCV34` mmap slab cache, `.rmeta`)
#   - Repeatable `-I <dir>` multi-root resolution (`import foo::bar;` and `use foo;`)
#   - Module-qualified symbol mangling (`_ZN...E`) so identically named helpers across modules never collide
#   - Zero-orphan compiler wiring audit across RSN-Z-004/006/007/008
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_ring1_home}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_015.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-015 Gate: Multi-Root -I, Mangling & raisin_mod_cache Wire"
echo "================================================================"

echo "[1/6] Ring-0 zero-external-crate & zero-orphan compiler wiring audit..."
for lockf in \
  "$ROOT/platform/raisin_mod_cache/Cargo.lock" \
  "$ROOT/targets/x86_backend/raisin_x86/Cargo.lock"; do
  if [ -f "$lockf" ] && grep -q 'registry+' "$lockf"; then
    echo "FAIL: external crate registry entry in $lockf" >&2
    exit 1
  fi
done

grep -q 'raisin_mod_cache' "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
grep -q 'raisin_mod_cache::driver_wire' "$ROOT/targets/x86_backend/raisin_x86/src/main.rs"
grep -q 'load_program_from_file_with_includes' "$ROOT/platform/raisin_core/src/module_loader.rs"
grep -q 'load_program_with_mod_cache' "$ROOT/platform/raisin_mod_cache/src/driver_wire.rs"
grep -q 'DriverSlabStore' "$ROOT/targets/x86_backend/raisin_x86/src/main.rs"

echo "[2/6] Running release cargo tests across raisin_core, raisin_mod_cache, raisin_x86..."
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_core/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_mod_cache/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"

echo "[3/6] Building release raisin compiler binary..."
cargo build --offline --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[4/6] Compiling multi-root -I program with duplicate helper names across 4 modules..."
mkdir -p "$TMP_DIR/std_root/alpha" "$TMP_DIR/extra_root/beta" "$TMP_DIR/app" "$TMP_DIR/cache"

cat << 'RSN' > "$TMP_DIR/std_root/alpha/mod_a.rsn"
module alpha::mod_a;
fn helper(x: u64) -> u64 effect(pure) {
    return x +% 10u64;
}
fn calc(x: u64) -> u64 effect(pure) {
    return helper(x) *% 2u64;
}
RSN

cat << 'RSN' > "$TMP_DIR/extra_root/beta/mod_b.rsn"
module beta::mod_b;
fn helper(x: u64) -> u64 effect(pure) {
    return x +% 100u64;
}
fn calc(x: u64) -> u64 effect(pure) {
    return helper(x) *% 3u64;
}
RSN

cat << 'RSN' > "$TMP_DIR/extra_root/gamma.rsn"
module gamma;
fn helper(x: u64) -> u64 effect(pure) {
    return x +% 7u64;
}
RSN

cat << 'RSN' > "$TMP_DIR/app/main.rsn"
module multi_app;
import alpha::mod_a;
import beta::mod_b;
use gamma;

fn helper(x: u64) -> u64 effect(pure) {
    return x +% 1u64;
}

fn main() -> u64 effect(io) {
    let a: u64 = alpha::mod_a::calc(5u64);
    let b: u64 = beta::mod_b::calc(5u64);
    let g: u64 = gamma::helper(5u64);
    let l: u64 = helper(5u64);
    let total: u64 = a +% b +% g +% l;
    if total == 363u64 {
        let _w: i64 = os::stdout_write("RSN_Z_015_MULTI_MOD_363_OK\n");
        return 0u64;
    }
    if total == 463u64 {
        let _w: i64 = os::stdout_write("RSN_Z_015_CACHE_INVALIDATED_463_OK\n");
        return 0u64;
    }
    return 1u64;
}
RSN

# Verify raisin check -I ... works cleanly
"$RAISIN" check -I "$TMP_DIR/std_root" -I "$TMP_DIR/extra_root" "$TMP_DIR/app/main.rsn"

# Verify missing -I fails closed
if "$RAISIN" check -I "$TMP_DIR/does_not_exist" "$TMP_DIR/app/main.rsn" 2>/dev/null; then
  echo "FAIL: missing -I directory should have failed closed" >&2
  exit 1
fi

# Emit ET_REL .o to verify distinct module-qualified mangled symbols in ELF symtab!
"$RAISIN" build -I "$TMP_DIR/std_root" -I "$TMP_DIR/extra_root" "$TMP_DIR/app/main.rsn" \
  --emit obj -o "$TMP_DIR/multi.o" --lang-note RAISIN_V04
SYMS="$(readelf -sW "$TMP_DIR/multi.o")"
grep -q '_ZN5alpha5mod_a6helperE' <<< "$SYMS"
grep -q '_ZN4beta5mod_b6helperE' <<< "$SYMS"
grep -q '_ZN5gamma6helperE' <<< "$SYMS"
grep -q ' helper$' <<< "$SYMS"

echo "[5/6] Building executable with RSNCV34 mmap slab cache + executing live..."
XRAY1="$("$RAISIN" build -I "$TMP_DIR/std_root" -I "$TMP_DIR/extra_root" "$TMP_DIR/app/main.rsn" \
  -o "$TMP_DIR/multi_bin" --lang-note RAISIN_V04 --cache-dir "$TMP_DIR/cache" --xray)"
echo "  build#1 xray: $XRAY1"
grep -q '"cache_hit":false' <<< "$XRAY1"
grep -q '"modules_loaded":4' <<< "$XRAY1"

OUT1="$("$TMP_DIR/multi_bin")"
[ "$OUT1" = "RSN_Z_015_MULTI_MOD_363_OK" ]
readelf -n "$TMP_DIR/multi_bin" | grep -q 'ZROID\.LANG'

# Verify RSNCV34 slab file exists with RSNCV34 header magic!
SLAB="$TMP_DIR/cache/raisin_driver_rsncv34.slab"
[ -f "$SLAB" ]
head -c 7 "$SLAB" | grep -q 'RSNCV34'

echo "[6/6] Verifying RSNCV34 cache hit AND transitive -I dependency invalidation..."
XRAY2="$("$RAISIN" build -I "$TMP_DIR/std_root" -I "$TMP_DIR/extra_root" "$TMP_DIR/app/main.rsn" \
  -o "$TMP_DIR/multi_bin_cached" --lang-note RAISIN_V04 --cache-dir "$TMP_DIR/cache" --xray)"
echo "  build#2 xray: $XRAY2"
grep -q '"cache_hit":true' <<< "$XRAY2"
grep -q '"cache_backend":"rsncv34_slab"' <<< "$XRAY2"
[ "$("$TMP_DIR/multi_bin_cached")" = "RSN_Z_015_MULTI_MOD_363_OK" ]

# Mutate imported dependency alpha/mod_a.rsn (+50 -> calc adds +100 -> 463) -> MUST invalidate cache!
cat << 'RSN' > "$TMP_DIR/std_root/alpha/mod_a.rsn"
module alpha::mod_a;
fn helper(x: u64) -> u64 effect(pure) {
    return x +% 60u64;
}
fn calc(x: u64) -> u64 effect(pure) {
    return helper(x) *% 2u64;
}
RSN

XRAY3="$("$RAISIN" build -I "$TMP_DIR/std_root" -I "$TMP_DIR/extra_root" "$TMP_DIR/app/main.rsn" \
  -o "$TMP_DIR/multi_bin_v2" --lang-note RAISIN_V04 --cache-dir "$TMP_DIR/cache" --xray)"
echo "  build#3 xray: $XRAY3"
grep -q '"cache_hit":false' <<< "$XRAY3"
[ "$("$TMP_DIR/multi_bin_v2")" = "RSN_Z_015_CACHE_INVALIDATED_463_OK" ]

echo "RSN-Z-015 GATE PASS: Multi-root -I, use/import, module-qualified _ZN...E mangling, RSNCV34 mmap slab cache hit/invalidation, and live ELF execution verified."
