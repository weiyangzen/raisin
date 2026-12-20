#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-005]: SOTA x86-64 / AVX2 / AVX-512 Backend (Linear-Scan RegAlloc, 3-Seg ELF64, Freestanding Linux Syscalls, DAG FMA, 4-Way/AVX-512 CRC32C)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-005] 1. Verifying owned backend modules & MITNC SPDX headers..."
for f in \
  "$ROOT/targets/x86_backend/raisin_x86/src/regalloc.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/asm_x86.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/elf64.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/lower_x86.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/crc_fold.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/main.rs" \
  "$ROOT/targets/x86_backend/raisin_x86/src/test_runner.rs"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done

echo "[X86-005] 2. Checking zero-external-crate Cargo.lock & zero-Python invariant..."
if grep -q 'registry+' "$ROOT/targets/x86_backend/raisin_x86/Cargo.lock"; then
  echo "FAIL: external crate found in raisin_x86/Cargo.lock" >&2
  exit 1
fi
if find "$ROOT/targets/x86_backend" -name '*.py' -not -path '*/target/*' | grep -q .; then
  echo "FAIL: Python file found under targets/x86_backend/" >&2
  exit 1
fi

echo "[X86-005] 3. Running raisin_x86 unit & disasm oracle tests (regalloc, crc_fold, FMA, (NoAlias,MayAlias), 0 loop spills)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-005] 4. Running full 5-way differential test suite across stdlib + tests + examples..."
"$BIN" test "$ROOT/stdlib" "$ROOT/tests" "$ROOT/examples" --diff >/dev/null

TMP_DIR="$(mktemp -d /tmp/raisin_x86_005.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[X86-005] 5. Verifying 0 loop-body stack spills on B6 ExprC & DAG vfmadd/vfmsub on B5 RayTrace..."
"$BIN" build "$ROOT/benchmarks/workloads/b6_exprc.rsn" -o "$TMP_DIR/b6.o" --emit obj --opt O3 --cpu avx512 >/dev/null
objdump -d -M intel "$TMP_DIR/b6.o" > "$TMP_DIR/b6.asm"
SPILLS="$(awk '
  function hex2dec(h,    i, c, v, n) {
    v = 0; h = tolower(h); sub(/^0x/, "", h); n = length(h);
    for (i = 1; i <= n; i++) {
      c = index("0123456789abcdef", substr(h, i, 1)) - 1;
      if (c < 0) return -1;
      v = v * 16 + c;
    }
    return v;
  }
  /^[[:space:]]*[0-9a-fA-F]+:/ {
    line = $0;
    sub(/^[[:space:]]*/, "", line);
    split(line, a, ":");
    addr = hex2dec(a[1]);
    lines[++cnt_all] = line;
    addrs[cnt_all] = addr;
    if (match(line, /\tj[a-z]+[[:space:]]+(0x)?[0-9a-fA-F]+/)) {
      s = substr(line, RSTART, RLENGTH);
      sub(/^\tj[a-z]+[[:space:]]+/, "", s);
      tgt = hex2dec(s);
      if (tgt >= 0 && tgt < addr) {
        if (lo == 0 || tgt < lo) lo = tgt;
        if (addr > hi) hi = addr;
      }
    }
  }
  END {
    if (lo == 0 || hi <= lo) { print -1; exit; }
    sp = 0;
    for (i = 1; i <= cnt_all; i++) {
      if (addrs[i] >= lo && addrs[i] <= hi && lines[i] ~ /\[rbp ?-/) sp++;
    }
    print sp;
  }
' "$TMP_DIR/b6.asm")"
if [[ "$SPILLS" -ne 0 ]]; then
  echo "FAIL: B6 ExprC has $SPILLS loop-body stack spills (expected 0)" >&2
  exit 1
fi
"$BIN" build "$ROOT/benchmarks/workloads/b5_raytrace.rsn" -o "$TMP_DIR/b5.o" --emit obj --opt O3 --cpu avx512 >/dev/null
objdump -d -M intel "$TMP_DIR/b5.o" > "$TMP_DIR/b5.asm"
grep -qi 'vfmadd' "$TMP_DIR/b5.asm"
grep -qi 'vfmsub' "$TMP_DIR/b5.asm"

echo "[X86-005] 6. Verifying 3-segment ET_EXEC (.text/.rodata/.bss) & freestanding Linux CLI apps..."
"$BIN" build "$ROOT/examples/04_cli_json_tool.rsn" -o "$TMP_DIR/json_cli" --emit elf --opt O3 --cpu avx2 >/dev/null
"$BIN" build "$ROOT/examples/05_generics_and_payload_enums.rsn" -o "$TMP_DIR/gen_enum" --emit elf --opt O3 --cpu avx2 >/dev/null
"$BIN" build "$ROOT/examples/04_cli_json_tool.rsn" -o "$TMP_DIR/json_cli.o" --emit obj --opt O3 --cpu avx2 >/dev/null

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  # Verify ELF64 3 PT_LOAD segments and ET_REL R_X86_64_PC32 .rodata relocation
  LOAD_CNT="$(readelf -l "$TMP_DIR/json_cli" | grep -c 'LOAD' || true)"
  if [[ "$LOAD_CNT" -lt 3 ]]; then
    echo "FAIL: expected >=3 PT_LOAD segments in ET_EXEC, got $LOAD_CNT" >&2
    exit 1
  fi
  readelf -r "$TMP_DIR/json_cli.o" > "$TMP_DIR/relocs.txt"
  grep -q 'R_X86_64_PC32' "$TMP_DIR/relocs.txt"

  # End-to-end freestanding argv + openat + read + write + close + exit_group(231) CLI test
  cat > "$TMP_DIR/cat_cli.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module cat_cli;
import stdlib::os;
import stdlib::json;
@verify(checked)
fn main() -> u64 effect(io) {
    if os::arg_count() < 2u64 { return 2u64; }
    arena a(16384u64) {
        let mut pbuf: MutSlice<u8> = a.alloc_slice::<u8>(256u64);
        let plen: i64 = os::arg_copy(1u64, pbuf);
        if plen <= 0i64 { return 3u64; }
        let path: Slice<u8> = pbuf[0..(plen as u64)];
        let mut fbuf: MutSlice<u8> = a.alloc_slice::<u8>(4096u64);
        let n: i64 = os::read_file(path, fbuf);
        if n <= 0i64 { return 4u64; }
        let data: Slice<u8> = fbuf[0..(n as u64)];
        let st: JsonStats = json::json_scan(data);
        if !st.valid || st.objects != 1u64 { return 5u64; }
        let _w: i64 = os::stdout_write("OK:");
        let _w2: i64 = os::stdout_write(data);
    }
    return 0u64;
}
EOF
  (cd "$ROOT" && "$BIN" build "$TMP_DIR/cat_cli.rsn" -o "$TMP_DIR/cat_cli" --emit elf --opt O3 --cpu avx2 >/dev/null)
  printf '{"raisin":"freestanding-linux-ok"}\n' > "$TMP_DIR/sample.json"
  CAT_OUT="$("$TMP_DIR/cat_cli" "$TMP_DIR/sample.json")"
  if [[ "$CAT_OUT" != 'OK:{"raisin":"freestanding-linux-ok"}' ]]; then
    echo "FAIL: freestanding cat_cli output mismatch: $CAT_OUT" >&2
    exit 1
  fi
  echo "  Linux x86-64 freestanding ET_EXEC CLI verified: $CAT_OUT"
fi

echo "[X86-005] 7. Ensuring regression gates X86-001..X86-004 remain green..."
bash "$ROOT/verify/gates/X86-001.sh" >/dev/null
bash "$ROOT/verify/gates/X86-002.sh" >/dev/null
bash "$ROOT/verify/gates/X86-003.sh" >/dev/null
bash "$ROOT/verify/gates/X86-004.sh" >/dev/null

echo "[X86-005] PASS: SOTA x86-64 / AVX2 / AVX-512 backend gate verified."
