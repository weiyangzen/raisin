#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Executable Verification Gate: x86#X86-012 (v0.10 Backend Sealing A1-A12, Linear-Time finalize_relaxed P-01,
# Direct Param Prologue P-02, Natural-Loop LICM P-04, cmp_rm64 + vzeroupper P-05, u64 Hardware Primitives P-06)
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi
cd "$ROOT"

echo "=== [X86-012] Step 1: Cargo unit + disasm_oracle tests (raisin_x86) ==="
cargo test --manifest-path targets/x86_backend/raisin_x86/Cargo.toml --quiet

echo "=== [X86-012] Step 2: Release build of raisin compiler ==="
cargo build --release --manifest-path targets/x86_backend/raisin_x86/Cargo.toml --quiet
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "=== [X86-012] Step 3: A11 E_BAD_MAIN_SIG + A12 STB_LOCAL private funcs + C99 keyword escaping ==="
cat >"$TMP/bad_main.rsn" <<'EOF'
module bad_main;
fn main(x: i32) -> i32 effect(pure) { return x; }
EOF
if "$BIN" build "$TMP/bad_main.rsn" -o "$TMP/bad_main" 2>"$TMP/bad_main.err"; then
    echo "FAIL: invalid main(x: i32) unexpectedly succeeded!"
    exit 1
fi
grep -q "E_BAD_MAIN_SIG" "$TMP/bad_main.err"

cat >"$TMP/a12_demo.rsn" <<'EOF'
module a12_demo;
fn private_helper(x: i32) -> i32 effect(pure) { return x +% 1i32; }
@export("pub_api")
fn pub_api(register: inout i32, int: i32) -> i32 effect(pure) {
    register = private_helper(register +% int);
    return register;
}
fn main() -> void effect(pure) { let _x: i32 = private_helper(1i32); }
EOF
"$BIN" build "$TMP/a12_demo.rsn" --emit obj --emit-header "$TMP/a12_demo.h" -o "$TMP/a12_demo.o"
grep -q "int32_t pub_api(int32_t\* register_arg, int32_t int_arg);" "$TMP/a12_demo.h"
if command -v cc >/dev/null 2>&1; then
    printf '#include "a12_demo.h"\nint main(void) { return 0; }\n' | cc -I"$TMP" -std=c99 -Wall -Wextra -Werror -fsyntax-only -x c -
fi
if command -v objdump >/dev/null 2>&1; then
    objdump -t "$TMP/a12_demo.o" > "$TMP/a12_syms.txt"
    grep -E ' l .*private_helper' "$TMP/a12_syms.txt" >/dev/null
    grep -E ' g .*pub_api' "$TMP/a12_syms.txt" >/dev/null
fi

echo "=== [X86-012] Step 4: P-01 linear-time compile of tools/raisin_lean/main.rsn + P-05 cmp_rm64 + P-06 ISA lowering ==="
"$BIN" build tools/raisin_lean/main.rsn --cpu avx2 -o "$TMP/raisin_lean_bin" --xray > "$TMP/lean_xray.json"
"$BIN" build benchmarks/workloads/b9_hashmap.rsn --emit obj --cpu avx2 -o "$TMP/b9.o"
"$BIN" build tests/v010/pos_v010_minimalist_cuts.rsn --emit obj --cpu avx512 -o "$TMP/v010_512.o"
"$BIN" build tests/v010/pos_v010_minimalist_cuts.rsn --emit obj --cpu avx2 -o "$TMP/v010_avx2.o"
"$BIN" build tests/v010/pos_v010_minimalist_cuts.rsn --emit obj --cpu scalar -o "$TMP/v010_scalar.o"
if command -v objdump >/dev/null 2>&1; then
    objdump -d -M intel "$TMP/b9.o" > "$TMP/b9.asm"
    grep -qi 'cmp.*qword ptr \[rbp -' "$TMP/b9.asm"
    objdump -d -M intel "$TMP/v010_512.o" > "$TMP/v010_512.asm"
    grep -qi 'vpcmpeqb' "$TMP/v010_512.asm"
    grep -qi 'kmovq' "$TMP/v010_512.asm"
    grep -qi 'tzcnt' "$TMP/v010_512.asm"
    grep -qi 'prefetcht0' "$TMP/v010_512.asm"
    objdump -d -M intel "$TMP/v010_avx2.o" > "$TMP/v010_avx2.asm"
    grep -qi 'vpmovmskb' "$TMP/v010_avx2.asm"
    ! grep -qi 'zmm' "$TMP/v010_avx2.asm"
    objdump -d -M intel "$TMP/v010_scalar.o" > "$TMP/v010_scalar.asm"
    grep -qi 'bsf' "$TMP/v010_scalar.asm"
    ! grep -qi 'tzcnt\|ymm\|zmm' "$TMP/v010_scalar.asm"
fi

echo "=== [X86-012] Step 5: Full corpus raisin test --diff (stdlib + tests incl. tests/v010) ==="
"$BIN" test stdlib tests --diff --recursion-limit 8192

echo "=== [X86-012] PASSED ==="
