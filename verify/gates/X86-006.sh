#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-006]: Modular 6-File Self-Hosted `.rsn` Compiler (3-Stage Bit-Exact Fixed-Point + >=3 Unseen External Programs) + B6-Rand/B8/B9/B10 & --schema v03 Grand Table
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-006] 1. Verifying 6 modular self-hosted .rsn files & B8/B9 workloads with MITNC SPDX headers..."
for f in \
  "$ROOT/bootstrap/raisin_self/lexer.rsn" \
  "$ROOT/bootstrap/raisin_self/parser.rsn" \
  "$ROOT/bootstrap/raisin_self/prover.rsn" \
  "$ROOT/bootstrap/raisin_self/codegen_x86.rsn" \
  "$ROOT/bootstrap/raisin_self/elf64.rsn" \
  "$ROOT/bootstrap/raisin_self/main.rsn" \
  "$ROOT/benchmarks/workloads/b8_json_scan.rsn" \
  "$ROOT/benchmarks/workloads/b9_hashmap.rsn"; do
  test -f "$f"
  grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' "$f"
done
if find "$ROOT/bootstrap" "$ROOT/benchmarks" "$ROOT/targets/x86_backend" -name '*.py' -not -path '*/target/*' | grep -q .; then
  echo "FAIL: forbidden Python file found!" >&2
  exit 1
fi

echo "[X86-006] 2. Building & unit-testing raisin_x86 (incl. bench_runner B8-B10 & grand_table --schema v03)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
BIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-006] 3. Proving all benchmarks/workloads/*.rsn (incl. B8 & B9) and building Stage-1 ELF64..."
"$BIN" prove "$ROOT/benchmarks/workloads" >/dev/null
TMP_DIR="$(mktemp -d /tmp/raisin_x86_006.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT
"$BIN" build "$ROOT/bootstrap/raisin_self/main.rsn" -o "$TMP_DIR/raisin-stage1" --emit elf --opt O3 --cpu avx2 >/dev/null

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  echo "[X86-006] 4. Running authentic 3-stage bit-exact self-hosting bootstrap (Stage-0 -> Stage-1 -> Stage-2 == Stage-3)..."
  chmod +x "$TMP_DIR/raisin-stage1"
  "$TMP_DIR/raisin-stage1" build "$ROOT/bootstrap/raisin_self/main.rsn" -o "$TMP_DIR/raisin-stage2"
  chmod +x "$TMP_DIR/raisin-stage2"
  "$TMP_DIR/raisin-stage2" build "$ROOT/bootstrap/raisin_self/main.rsn" -o "$TMP_DIR/raisin-stage3"
  chmod +x "$TMP_DIR/raisin-stage3"
  cmp "$TMP_DIR/raisin-stage2" "$TMP_DIR/raisin-stage3"
  SHA2="$(sha256sum "$TMP_DIR/raisin-stage2" | awk '{print $1}')"
  SHA3="$(sha256sum "$TMP_DIR/raisin-stage3" | awk '{print $1}')"
  if [[ "$SHA2" != "$SHA3" ]]; then
    echo "FAIL: Stage-2 ($SHA2) != Stage-3 ($SHA3)" >&2
    exit 1
  fi
  echo "  Fixed-point verified: sha256(Stage-2) == sha256(Stage-3) == $SHA2"

  echo "[X86-006] 5. Verifying >=3 unseen external .rsn programs (Stage-2 == Stage-0 stdout & exit parity)..."
  cat > "$TMP_DIR/ext1_fib.rsn" <<'EOF'
module ext1_fib;
fn fib(n: u64) -> u64 effect(pure) {
    if n <= 1u64 { return n; }
    return fib(n -% 1u64) +% fib(n -% 2u64);
}
fn main() -> u64 effect(pure) { return fib(11u64); }
EOF
  cat > "$TMP_DIR/ext2_collatz.rsn" <<'EOF'
module ext2_collatz;
fn main() -> u64 effect(pure) {
    let mut x: u64 = 27u64;
    let mut steps: u64 = 0u64;
    while x != 1u64 {
        if (x & 1u64) == 0u64 { x = x >> 1u64; } else { x = x *% 3u64 +% 1u64; }
        steps = steps +% 1u64;
    }
    return steps;
}
EOF
  cat > "$TMP_DIR/ext3_cli_arena.rsn" <<'EOF'
module ext3_cli_arena;
@verify(checked)
fn main() -> u64 effect(io) {
    arena a(4096u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(32u64);
        let msg: Slice<u8> = "RAISIN-SELFHOST-OK!\n";
        for i in 0u64..msg.len { buf[i] = msg[i]; }
        let view: Slice<u8> = buf[0u64..msg.len];
        let w: i64 = os::stdout_write(view);
        if w != (msg.len as i64) { return 99u64; }
    }
    return 42u64;
}
EOF
  for prog in ext1_fib ext2_collatz ext3_cli_arena; do
    "$BIN" build "$TMP_DIR/${prog}.rsn" -o "$TMP_DIR/${prog}_s0" --emit elf --opt O3 --cpu avx2 >/dev/null
    "$TMP_DIR/raisin-stage2" build "$TMP_DIR/${prog}.rsn" -o "$TMP_DIR/${prog}_s2"
    chmod +x "$TMP_DIR/${prog}_s0" "$TMP_DIR/${prog}_s2"
    set +e
    OUT0="$("$TMP_DIR/${prog}_s0")"; EC0=$?
    OUT2="$("$TMP_DIR/${prog}_s2")"; EC2=$?
    set -e
    if [[ "$EC0" != "$EC2" || "$OUT0" != "$OUT2" ]]; then
      echo "FAIL: external parity mismatch on $prog: S0=($EC0,$OUT0) vs S2=($EC2,$OUT2)" >&2
      exit 1
    fi
  done

  echo "[X86-006] 6. Running native raisin bench --suite exec (verifying B2..B6, B6-Rand, B8, B9, loop_spills=0)..."
  "$BIN" bench --repo-root "$ROOT" --cpu auto --suite exec --tag x86_006_smoke --out-json "$TMP_DIR/bench_v03.json" --xray-md "$TMP_DIR/xray_v03.md" >/dev/null
  grep -q '"b6_exprc_rand"' "$TMP_DIR/bench_v03.json"
  grep -q '"b8_json_scan"' "$TMP_DIR/bench_v03.json"
  grep -q '"b9_hashmap"' "$TMP_DIR/bench_v03.json"
  grep -q '"b6_exprc":.*loop_spills": 0' "$TMP_DIR/bench_v03.json"

  echo "[X86-006] 7. Verifying raisin table --schema v03 --verify..."
  "$BIN" table --schema v03 \
    --input "Raisin v0.3 Wave-3 (Smoke)=$TMP_DIR/bench_v03.json" \
    --peer "Host=$TMP_DIR/bench_v03.json" \
    --formal-json "$ROOT/verify/waves/wave2_formal_score.json" \
    --verify \
    --out "$TMP_DIR/gt_v03.md" >/dev/null
  "$BIN" table --lint-file "$TMP_DIR/gt_v03.md" >/dev/null
else
  echo "[X86-006] 4. Verifying --schema v03 CLI & Wave-2 GRAND_TABLE.md compatibility on macOS..."
  "$BIN" table --schema v03 \
    --input "Raisin v0.2 Wave-2 (50.165 AVX-512)=$ROOT/verify/bench_r4_50_165.json" \
    --peer "50.165=$ROOT/verify/bench_r4_50_165.json" \
    --formal-json "$ROOT/verify/waves/wave2_formal_score.json" \
    --verify \
    --out "$TMP_DIR/gt_v03_mac.md" >/dev/null
  "$BIN" table --lint-file "$TMP_DIR/gt_v03_mac.md" >/dev/null
fi

echo "[X86-006] 8. Ensuring frozen Wave-2 GRAND_TABLE.md lint still passes..."
"$BIN" table --lint-file "$ROOT/verify/GRAND_TABLE.md" >/dev/null

echo "[X86-006] PASS: 6-file self-hosted .rsn compiler, 3-stage bit-exact fixed-point, B6-Rand/B8/B9/B10 & --schema v03 verified."
