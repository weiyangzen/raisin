#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-014:
#   - Live `raisin` wiring of `raisin_elf64` (`.note.zroid.lang` PT_NOTE + SHT_NOTE via `--lang-note`,
#     uncapped dynamic `.bss` > 4 KiB, 16 KiB PT_LOAD align)
#   - Live `raisin` wiring of `raisin_regalloc_simd` (eliminating `regalloc.rs:255` specialized-loop
#     bailout and compiling/executing >= 48 simultaneously live SSA values via stack spill slots)
#   - Live `raisin` wiring of `raisin_core::atomics_rt` into `atomics_lower.rs`
#     (real `LOCK XADD` F0 48 0F C1, `LOCK CMPXCHG` F0 48 0F B1, `MFENCE` 0F AE F0 verified by objdump & live exec)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_ring1_home}"
mkdir -p "$CARGO_HOME"

TMP_DIR="$(mktemp -d /tmp/rsn_z_014.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "================================================================"
echo " RSN-Z-014 Gate: ELF64 PT_NOTE + RegAlloc Spill + x86-64 Atomics"
echo "================================================================"

echo "[1/7] Ring-0 zero-external-crate & zero-orphan static wiring audit..."
for lockf in \
  "$ROOT/platform/raisin_elf64/Cargo.lock" \
  "$ROOT/platform/raisin_regalloc_simd/Cargo.lock" \
  "$ROOT/targets/x86_backend/raisin_x86/Cargo.lock"; do
  if [ -f "$lockf" ] && grep -q 'registry+' "$lockf"; then
    echo "FAIL: external crate registry entry in $lockf" >&2
    exit 1
  fi
done

grep -q 'raisin_elf64' "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
grep -q 'raisin_regalloc_simd' "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
grep -q 'raisin_elf64::' "$ROOT/targets/x86_backend/raisin_x86/src/elf64.rs"
grep -q 'raisin_regalloc_simd::' "$ROOT/targets/x86_backend/raisin_x86/src/regalloc.rs"
grep -q 'raisin_core::atomics_rt::' "$ROOT/targets/x86_backend/raisin_x86/src/atomics_lower.rs"
grep -q 'pub mod atomics_lower;' "$ROOT/targets/x86_backend/raisin_x86/src/main.rs"

if grep -q 'const BSS_SIZE: u64 = 0x1000' "$ROOT/targets/x86_backend/raisin_x86/src/elf64.rs"; then
  echo "FAIL: legacy fixed 4 KiB BSS_SIZE cap still present in elf64.rs" >&2
  exit 1
fi
if grep -q 'if opt == OptLevel::O0 || pins.has_specialized_loop' "$ROOT/targets/x86_backend/raisin_x86/src/regalloc.rs"; then
  echo "FAIL: legacy regalloc.rs:255 pins.has_specialized_loop bailout still present" >&2
  exit 1
fi

echo "[2/7] Running release cargo tests across raisin_core, raisin_elf64, raisin_regalloc_simd, raisin_x86..."
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_core/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_elf64/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/platform/raisin_regalloc_simd/Cargo.toml"
cargo test --offline --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"

echo "[3/7] Building release raisin compiler binary..."
cargo build --offline --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml"
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[4/7] Compiling & executing ELFs with default RAISIN_V04 & --lang-note VURO_V16_BRIDGE + 64 KiB .bss..."
cat << 'RSN' > "$TMP_DIR/hello_note.rsn"
module hello_note;
fn main() -> u64 effect(io) {
    let _w: i64 = os::stdout_write("RSN_Z_014_ELF_EXEC_OK\n");
    return 0u64;
}
RSN

"$RAISIN" build "$TMP_DIR/hello_note.rsn" -o "$TMP_DIR/bin_default" --bss-size 65536
"$RAISIN" build "$TMP_DIR/hello_note.rsn" -o "$TMP_DIR/bin_vuro" --lang-note VURO_V16_BRIDGE

OUT_DEF="$("$TMP_DIR/bin_default")"
[ "$OUT_DEF" = "RSN_Z_014_ELF_EXEC_OK" ]
OUT_VUR="$("$TMP_DIR/bin_vuro")"
[ "$OUT_VUR" = "RSN_Z_014_ELF_EXEC_OK" ]

echo "[5/7] Verifying readelf -n, readelf -S, and readelf -l (.note.zroid.lang, PT_NOTE, >4 KiB .bss)..."
RN_DEF="$(readelf -n "$TMP_DIR/bin_default")"
RS_DEF="$(readelf -SW "$TMP_DIR/bin_default")"
RL_DEF="$(readelf -lW "$TMP_DIR/bin_default")"
grep -q '\.note\.zroid\.lang' <<< "$RN_DEF"
grep -q 'ZROID\.LANG' <<< "$RN_DEF"
grep -qi '0x5a524f49' <<< "$RN_DEF"
# "RAISIN_V04\0" = 52 41 49 53 49 4e 5f 56 30 34 00
grep -qi '52 41 49 53 49 4e 5f 56 30 34 00' <<< "$RN_DEF"
grep -q '\.note\.zroid\.lang' <<< "$RS_DEF"
grep -q 'NOTE' <<< "$RL_DEF"
# Verify 64 KiB (0x10000) .bss (no 4 KiB cap!)
grep -q '\.bss.*010000' <<< "$RS_DEF"

RN_VUR="$(readelf -n "$TMP_DIR/bin_vuro")"
RS_VUR="$(readelf -SW "$TMP_DIR/bin_vuro")"
grep -q 'ZROID\.LANG' <<< "$RN_VUR"
grep -qi '0x5a524f49' <<< "$RN_VUR"
# "VURO_V16_BRIDGE\0" = 56 55 52 4f 5f 56 31 36 5f 42 52 49 44 47 45 00
grep -qi '56 55 52 4f 5f 56 31 36 5f 42 52 49 44 47 45 00' <<< "$RN_VUR"
grep -q '\.note\.zroid\.lang' <<< "$RS_VUR"
# Even without --bss-size, default .bss >= 16 KiB (0x4000 > 4 KiB)
grep -q '\.bss.*004000' <<< "$RS_VUR"

echo "[6/7] Compiling & executing 52-simultaneously-live-SSA-value .rsn function (>= 48 live values, O3)..."
python3 - "$TMP_DIR/live52.rsn" << 'PY'
import sys
with open(sys.argv[1], "w") as f:
    f.write("module live52;\n")
    f.write("fn compute52(x: u64) -> u64 effect(pure) {\n")
    for i in range(1, 53):
        f.write(f"    let v{i}: u64 = (x +% {i}u64) ^ ({i * 3}u64);\n")
    f.write("    let mut acc: u64 = 0u64;\n")
    for i in range(1, 53):
        f.write(f"    acc = acc +% v{i};\n")
    f.write("    return acc;\n}\n")
    expected = sum((17 + i) ^ (i * 3) for i in range(1, 53))
    f.write(f"""fn main() -> u64 effect(io) {{
    let got: u64 = compute52(17u64);
    if got == {expected}u64 {{
        let _w: i64 = os::stdout_write("LIVE52_SPILL_OK\\n");
        return 0u64;
    }}
    return 1u64;
}}
""")
PY

"$RAISIN" build "$TMP_DIR/live52.rsn" --opt O3 -o "$TMP_DIR/live52_bin" --lang-note RAISIN_V04
OUT_52="$("$TMP_DIR/live52_bin")"
[ "$OUT_52" = "LIVE52_SPILL_OK" ]
readelf -n "$TMP_DIR/live52_bin" | grep -q 'ZROID\.LANG'

echo "[7/7] Verifying atomics_lower x86-64 encodings (LOCK XADD / LOCK CMPXCHG / MFENCE) via objdump & live exec..."
"$RAISIN" atomics-emit -o "$TMP_DIR/atomics.o" --emit obj --lang-note RAISIN_V04
"$RAISIN" atomics-emit -o "$TMP_DIR/atomics_exec" --lang-note RAISIN_V04

OBJ_DIS="$(objdump -d -M intel "$TMP_DIR/atomics.o")"
if grep -q '(bad)' <<< "$OBJ_DIS"; then
  echo "FAIL: bad opcode in atomics.o disassembly" >&2
  exit 1
fi
grep -qi 'f0 48 0f c1' <<< "$OBJ_DIS"
grep -qi 'lock xadd' <<< "$OBJ_DIS"
grep -qi 'f0 48 0f b1' <<< "$OBJ_DIS"
grep -qi 'lock cmpxchg' <<< "$OBJ_DIS"
grep -qi '0f ae f0' <<< "$OBJ_DIS"
grep -qi 'mfence' <<< "$OBJ_DIS"

readelf -n "$TMP_DIR/atomics_exec" | grep -q 'ZROID\.LANG'
"$TMP_DIR/atomics_exec"

echo "RSN-Z-014 GATE PASS: PT_NOTE/.note.zroid.lang (RAISIN_V04 & VURO_V16_BRIDGE), uncapped .bss, 52-live-value regalloc spill, and LOCK XADD/CMPXCHG/MFENCE verified live."
