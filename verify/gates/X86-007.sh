#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-007]: Raisin v0.4 Backend, CLI (--stdlib), Nonzero @test Failure, Native inout Scalar/Enum & Freestanding TUI Syscalls
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-007] 1. Running raisin_x86 unit tests (incl. v0.4 disasm oracle, inout scalar ABI, TUI syscalls & --stdlib CLI)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

TMP_DIR="$(mktemp -d /tmp/raisin_x86_007.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[X86-007] 2. Verifying Issue #3: nonzero integer @test MUST fail raisin test with nonzero exit code..."
cat > "$TMP_DIR/failing_test.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module issue3_fail_probe;
@test
fn test_must_fail() -> u64 effect(pure) {
    return 7u64;
}
EOF
if "$RBIN" test "$TMP_DIR/failing_test.rsn" > "$TMP_DIR/issue3.out" 2>&1; then
  echo "FAIL: Issue #3 regression — raisin test returned 0 on @test returning 7u64!" >&2
  cat "$TMP_DIR/issue3.out" >&2
  exit 1
fi
grep -q "non-zero status 7" "$TMP_DIR/issue3.out"

echo "[X86-007] 3. Verifying Issue #5: out-of-repo CWD-independent stdlib:: discovery + --stdlib flag..."
mkdir -p "$TMP_DIR/ext_proj"
cat > "$TMP_DIR/ext_proj/main.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module ext_proj;
import stdlib::os;
import stdlib::option;
@test
fn test_ext() -> u64 effect(io) {
    let o: Option<u64> = Option::<u64>::Some(42u64);
    if o.unwrap_or(0u64) != 42u64 { return 1u64; }
    let t: u64 = os::os_monotonic_ms();
    if t < 0u64 { return 2u64; }
    return 0u64;
}
fn main() -> i32 effect(io) {
    return test_ext() as i32;
}
EOF
(cd /tmp && "$RBIN" check "$TMP_DIR/ext_proj/main.rsn" >/dev/null)
(cd /tmp && "$RBIN" build "$TMP_DIR/ext_proj/main.rsn" -o "$TMP_DIR/ext_proj/app" >/dev/null)
(cd /tmp && "$RBIN" test "$TMP_DIR/ext_proj/main.rsn" >/dev/null)
(cd /tmp && "$RBIN" check --stdlib "$ROOT/stdlib" "$TMP_DIR/ext_proj/main.rsn" >/dev/null)

echo "[X86-007] 4. Running full raisin test across stdlib/, tests/, examples/ (incl. tests/v04/ & examples/06_design_patterns_and_tui.rsn)..."
"$RBIN" test "$ROOT/stdlib" "$ROOT/tests" "$ROOT/examples" >/dev/null

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  echo "[X86-007] 5. Native Linux x86-64 silicon probes for Issue #1 (clock/sleep/ppoll+read/ioctl) & Issue #2 (inout)..."
  "$TMP_DIR/ext_proj/app"

  cat > "$TMP_DIR/tui_probe.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module tui_silicon_probe;
fn main() -> i32 effect(io) {
    let t0: u64 = os::monotonic_ms();
    let s_rc: i64 = os::sleep_ms(12u64);
    if s_rc != 0i64 { return 1i32; }
    let t1: u64 = os::monotonic_ms();
    if t1 < t0 +% 8u64 { return 2i32; }
    arena a(4096u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        // Piped input should be read immediately with positive byte count
        let n: i64 = os::stdin_read_timeout(50u64, buf);
        if n != 3i64 { return 3i32; }
        if buf[0] != b'a' || buf[1] != b'b' || buf[2] != b'c' { return 4i32; }
        // Non-TTY stdin_raw(true) returns -ENOTTY (-25), stdin_raw(false) returns 0
        let raw_on: i64 = os::stdin_raw(true);
        if raw_on >= 0i64 { return 5i32; }
        let raw_off: i64 = os::stdin_raw(false);
        if raw_off != 0i64 { return 6i32; }
    }
    return 0i32;
}
EOF
  "$RBIN" build "$TMP_DIR/tui_probe.rsn" -o "$TMP_DIR/tui_probe" --opt=O3 --cpu=avx2
  printf 'abc' | "$TMP_DIR/tui_probe"

  # Also test genuine timeout returning 0 on idle non-EOF pipe (sleep 0.15s before closing writer)
  cat > "$TMP_DIR/tmo_probe.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module tmo_silicon_probe;
fn main() -> i32 effect(io) {
    arena a(4096u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(8u64);
        let t0: u64 = os::monotonic_ms();
        let n: i64 = os::stdin_read_timeout(20u64, buf);
        let t1: u64 = os::monotonic_ms();
        if n != 0i64 { return 1i32; }
        if t1 < t0 +% 12u64 { return 2i32; }
    }
    return 0i32;
}
EOF
  "$RBIN" build "$TMP_DIR/tmo_probe.rsn" -o "$TMP_DIR/tmo_probe" --opt=O3 --cpu=avx2
  (sleep 0.12) | "$TMP_DIR/tmo_probe"

  # Run examples/06_design_patterns_and_tui.rsn natively as standalone ET_EXEC!
  "$RBIN" build "$ROOT/examples/06_design_patterns_and_tui.rsn" -o "$TMP_DIR/patterns_app" --opt=O3 --cpu=avx2
  "$TMP_DIR/patterns_app"
fi

echo "[X86-007] PASS: Issue #1/#2/#3/#5 backend, CLI, nonzero @test failure, out-of-repo stdlib:: & full test suite verified!"
