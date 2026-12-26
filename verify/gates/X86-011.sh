#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Executable Verification Gate: x86#X86-011 (v0.9 Backend ISA Decoupling, AVX2 ChaCha20,
# Symbols/Header, Cache Fingerprint, E_NO_MAIN, Diagnostic Rendering, Issue #19 Multi-Use Fix)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"

echo "=== [X86-011] Step 1: Cargo unit + disasm_oracle tests (raisin_x86) ==="
cargo test --manifest-path targets/x86_backend/raisin_x86/Cargo.toml

echo "=== [X86-011] Step 2: Release build of raisin compiler ==="
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [X86-011] Step 3: #10 E_NO_MAIN fail-closed on main-less ET_EXEC and run --ref ==="
if "$BIN" build stdlib/net.rsn -o "$TMP/no_main_exec" 2>"$TMP/no_main.err"; then
    echo "FAIL: main-less ET_EXEC build unexpectedly succeeded!"
    exit 1
fi
grep -q "E_NO_MAIN" "$TMP/no_main.err" || { echo "FAIL: expected E_NO_MAIN:"; cat "$TMP/no_main.err"; exit 1; }
if "$BIN" run --ref stdlib/net.rsn 2>"$TMP/no_main_run.err"; then
    echo "FAIL: main-less raisin run --ref unexpectedly succeeded!"
    exit 1
fi
grep -q "E_NO_MAIN" "$TMP/no_main_run.err" || { echo "FAIL: expected E_NO_MAIN on run --ref:"; cat "$TMP/no_main_run.err"; exit 1; }

echo "=== [X86-011] Step 4: #9 C99 header emission (--emit header & --emit-header) + --symbols ==="
cat >"$TMP/export_demo.rsn" <<'EOF'
module export_demo;
@export("vec_sum")
fn vec_sum(xs: Slice<u64>, acc: inout u64) -> u64 effect(pure) {
    for i in 0..xs.len {
        acc = acc +% xs[i];
    }
    return acc;
}
fn main() -> i32 effect(pure) { return 0i32; }
EOF
"$BIN" build "$TMP/export_demo.rsn" --emit header -o "$TMP/export_demo.h"
grep -q "uint64_t vec_sum(const uint64_t\* xs_ptr, uint64_t xs_len, uint64_t\* acc);" "$TMP/export_demo.h"
if command -v cc >/dev/null 2>&1; then
    printf '#include "export_demo.h"\nint main(void) { return 0; }\n' | cc -I"$TMP" -std=c99 -Wall -Wextra -Werror -fsyntax-only -x c -
fi
"$BIN" build "$TMP/export_demo.rsn" --symbols -o "$TMP/export_demo_sym"
"$BIN" build "$TMP/export_demo.rsn" --emit obj --emit-header "$TMP/export_demo2.h" -o "$TMP/export_demo.o"
cmp -s "$TMP/export_demo.h" "$TMP/export_demo2.h"
if command -v objdump >/dev/null 2>&1; then
    objdump -t "$TMP/export_demo_sym" | grep -q "_start"
    objdump -t "$TMP/export_demo_sym" | grep -q "vec_sum"
fi

echo "=== [X86-011] Step 5: #7 Decoupled ISA flags & AVX2 ChaCha20 / Pure-Scalar check ==="
"$BIN" build stdlib/webrtc_stun.rsn --emit obj --cpu avx512 --cpu-features -sha,-vpclmul -o "$TMP/skx.o"
"$BIN" build stdlib/webrtc_stun.rsn --emit obj --cpu avx2 --cpu-features +sha -o "$TMP/epyc.o"
"$BIN" build stdlib/webrtc_stun.rsn --emit obj --cpu scalar -o "$TMP/scalar.o"
if command -v objdump >/dev/null 2>&1; then
    objdump -d -M intel "$TMP/skx.o" >"$TMP/skx.asm"
    objdump -d -M intel "$TMP/epyc.o" >"$TMP/epyc.asm"
    objdump -d -M intel "$TMP/scalar.o" >"$TMP/scalar.asm"
    ! grep -qi "sha256rnds2" "$TMP/skx.asm"
    ! grep -qi "vpclmulqdq" "$TMP/skx.asm"
    grep -qi "sha256rnds2" "$TMP/epyc.asm"
    grep -qi "vpshufb.*ymm" "$TMP/epyc.asm"
    ! grep -qi "zmm" "$TMP/epyc.asm"
    ! grep -qi "crc32" "$TMP/scalar.asm"
    ! grep -qi "ymm\|zmm" "$TMP/scalar.asm"
fi

echo "=== [X86-011] Step 6: #13 Cache key isolation across features & --symbols ==="
"$BIN" build "$TMP/export_demo.rsn" --cache-dir "$TMP/cache" --cpu avx2 -o "$TMP/c1" --xray | grep -q '"cache_hit":false'
"$BIN" build "$TMP/export_demo.rsn" --cache-dir "$TMP/cache" --cpu avx2 -o "$TMP/c2" --xray | grep -q '"cache_hit":true'
"$BIN" build "$TMP/export_demo.rsn" --cache-dir "$TMP/cache" --cpu avx2 --symbols -o "$TMP/c3" --xray | grep -q '"cache_hit":false'
"$BIN" build "$TMP/export_demo.rsn" --cache-dir "$TMP/cache" --cpu avx2 --cpu-features +sha -o "$TMP/c4" --xray | grep -q '"cache_hit":false'

echo "=== [X86-011] Step 7: Full corpus raisin test --diff (stdlib + tests incl. tests/v09) ==="
"$BIN" test stdlib tests --diff --recursion-limit 8192

echo "=== [X86-011] PASSED ==="
