#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
unset CARGO_TARGET_DIR || true
if [ "$(uname -s)" = "Darwin" ] && [ "$(uname -m)" = "arm64" ]; then
    export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-stable-aarch64-apple-darwin}"
fi

echo "[X86-001] 1/4 Running unit tests + decoded disassembler oracle (objdump -d -M intel)..."
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo test)

echo "[X86-001] 2/4 Building Ring-0 release binary raisin..."
(cd "$ROOT/targets/x86_backend/raisin_x86" && cargo build --release)
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-001] 3/4 Verifying fail-closed CLI flag parser (P1-01, exit code 2)..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

cat > "$TMP_DIR/smoke.rsn" <<'EOF'
module smoke_x86_001;
struct Particle { x: f32, vx: f32 }
fn step_vec(n: u64, dt: f32, p: inout Table<Particle>) -> void
    effect(pure)
    requires(p.len >= n)
{
    for i in 0..n {
        p[i].x = p[i].x + p[i].vx * dt;
    }
}
fn main() -> u64 effect(pure) {
    return 42u64;
}
EOF

expect_exit2() {
    set +e
    "$@" >/dev/null 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 2 ]; then
        echo "FAIL: expected exit code 2 for \`$*\`, got $rc" >&2
        exit 1
    fi
}

expect_exit2 "$RAISIN" build "$TMP_DIR/smoke.rsn" --bogus
expect_exit2 "$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu=avx999
expect_exit2 "$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu
expect_exit2 "$RAISIN" build "$TMP_DIR/smoke.rsn" --opt=O9
expect_exit2 "$RAISIN" build "$TMP_DIR/smoke.rsn" --emit=wasm
expect_exit2 "$RAISIN" check "$TMP_DIR/smoke.rsn" --unknown-flag
expect_exit2 "$RAISIN" prove --threads=0
expect_exit2 "$RAISIN" prove --bogus

echo "[X86-001] 4/4 Verifying ET_REL AVX2 vs AVX-512 vs Scalar distinction, ET_EXEC, check, and prove..."
"$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu=scalar --opt=O3 --emit=obj -o "$TMP_DIR/s.o"
"$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu=avx2 --opt=O3 --emit=obj -o "$TMP_DIR/a2.o"
"$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu avx512 --opt O3 --emit obj -o "$TMP_DIR/a512.o"
"$RAISIN" build "$TMP_DIR/smoke.rsn" --cpu=avx2 --opt=O3 --emit=bin -o "$TMP_DIR/a2.bin"

if cmp -s "$TMP_DIR/s.o" "$TMP_DIR/a2.o"; then
    echo "FAIL: scalar and avx2 ET_REL objects are identical!" >&2
    exit 1
fi
if cmp -s "$TMP_DIR/a2.o" "$TMP_DIR/a512.o"; then
    echo "FAIL: avx2 and avx512 ET_REL objects are identical!" >&2
    exit 1
fi

for obj in "$TMP_DIR/s.o" "$TMP_DIR/a2.o" "$TMP_DIR/a512.o"; do
    DIS="$(objdump -d -M intel "$obj")"
    if grep -qE '\(bad\)|<unknown>' <<< "$DIS"; then
        echo "FAIL: disassembler error in $obj" >&2
        exit 1
    fi
done

"$RAISIN" check "$ROOT/stdlib/math.rsn" --json >/dev/null
"$RAISIN" prove "$ROOT/tests/tt/proofs_ok.rsn" --threads=4 >/dev/null
"$RAISIN" xray "$TMP_DIR/smoke.rsn" --cpu=avx512 --opt=O3 | grep -q '"vectorized_loops":1'

# Verify zero external crates in Cargo.lock
if grep -q 'registry+' "$ROOT/targets/x86_backend/raisin_x86/Cargo.lock" 2>/dev/null; then
    echo "FAIL: external crates found in raisin_x86/Cargo.lock" >&2
    exit 1
fi

echo "[X86-001] PASS (all encoder oracle, relocation, ET_EXEC/ET_REL, and fail-closed CLI gates verified)"
