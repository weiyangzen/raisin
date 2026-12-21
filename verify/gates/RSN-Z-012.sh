#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-012: Linux Ring-0 Generic Syscall & Raw-Memory Intrinsics
# (os::syscall0..6, os::slice_ptr/mut_slice_ptr/slice_len, os::mmap_fd/munmap_raw/munmap_slice,
#  os::mem_load/store_u{8,16,32,64}, os::sleep_ms, os::clock_ns, os::atomic_*_i64 across x86-64/AArch64/RV64).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_ring1_home}"
mkdir -p "$CARGO_HOME"

echo "[1/5] Auditing RSN-Z-012 LOC budget (<3600), SPDX headers, and Ring-0 zero-crate invariant..."
OWNED_FILES=(
  "$ROOT/platform/raisin_core/src/os_sys/mod.rs"
  "$ROOT/targets/x86_backend/raisin_x86/src/sys_lower.rs"
  "$ROOT/targets/aarch64_backend/raisin_aarch64/src/sys_lower.rs"
  "$ROOT/targets/rv64_backend/raisin_rv64/src/sys_lower.rs"
  "$ROOT/verify/gates/RSN-Z-012.sh"
)
LOC=$(wc -l "${OWNED_FILES[@]}" | tail -n 1 | awk '{print $1}')
echo "  RSN-Z-012 owned LOC = $LOC (budget < 3600)"
test "$LOC" -lt 3600
for f in "${OWNED_FILES[@]}"; do
  head -n 3 "$f" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0' || { echo "FAIL: missing SPDX in $f"; exit 1; }
done
for lock in "$ROOT/platform/raisin_core/Cargo.lock" "$ROOT/targets/x86_backend/raisin_x86/Cargo.lock"; do
  if [ -f "$lock" ] && grep -q 'source = "registry+' "$lock"; then
    echo "FAIL: external crate detected in $lock"
    exit 1
  fi
done

echo "[2/5] Building release raisin compiler (x86-64 backend)..."
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --offline --quiet
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
test -x "$RAISIN"

echo "[3/5] Compiling & executing LIVE standalone x86-64 Linux ELF64 syscall/raw-mem/atomic/clock reproducer..."
TMPDIR="$(mktemp -d /tmp/rsn_z_012.XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

cat > "$TMPDIR/live_sys.rsn" << 'RSNEOF'
module live_sys;

fn test_atomics_mem(addr: i64) -> i64 effect(mem) {
    os::atomic_store_i64(addr, 100i64);
    let v0: i64 = os::atomic_load_i64(addr);
    if v0 != 100i64 { return 101i64; }
    let prev: i64 = os::atomic_add_i64(addr, 23i64);
    if prev != 100i64 { return 102i64; }
    let v1: i64 = os::atomic_load_i64(addr);
    if v1 != 123i64 { return 103i64; }
    // Failing CAS must leave 123 untouched and return observed 123
    let c_fail: i64 = os::atomic_cas_i64(addr, 999i64, 500i64);
    if c_fail != 123i64 { return 104i64; }
    if os::atomic_load_i64(addr) != 123i64 { return 105i64; }
    // Succeeding CAS must swap 123 -> 500 and return 123
    let c_ok: i64 = os::atomic_cas_i64(addr, 123i64, 500i64);
    if c_ok != 123i64 { return 106i64; }
    os::atomic_fence();
    if os::atomic_load_i64(addr) != 500i64 { return 107i64; }
    return 0i64;
}

fn check_str_param(s: Str) -> i64 effect(mem) {
    let p: i64 = os::slice_ptr(s);
    let n: i64 = os::slice_len(s);
    if p <= 0i64 { return 110i64; }
    if n != 26i64 { return 111i64; }
    let b0: i64 = os::mem_load_u8(p);
    if b0 != 82i64 { return 112i64; } // 'R'
    return 0i64;
}

fn main() -> i64 effect(io) {
    // 1. syscall0: SYS_getpid (39)
    let pid: i64 = os::syscall0(39i64);
    if pid <= 0i64 { return 1i64; }

    // 2. syscall1: SYS_brk (12, 0)
    let brk0: i64 = os::syscall1(12i64, 0i64);
    if brk0 <= 65536i64 { return 2i64; }

    // 3. Str + slice_ptr/slice_len + syscall3: SYS_write (1, 1, ptr, len)
    let msg: Str = "RSN_Z_012_LIVE_SYSCALL_OK\n";
    let str_rc: i64 = check_str_param(msg);
    if str_rc != 0i64 { return str_rc; }
    let nw: i64 = os::syscall3(1i64, 1i64, os::slice_ptr(msg), os::slice_len(msg));
    if nw != 26i64 { return 3i64; }

    // 4. syscall6 (SYS_mmap=9) + syscall5 (SYS_mremap=25) + syscall2 (SYS_munmap=11)
    let p6: i64 = os::syscall6(9i64, 0i64, 4096i64, 3i64, 34i64, -1i64, 0i64);
    if p6 <= 0i64 { return 4i64; }
    let p5: i64 = os::syscall5(25i64, p6, 4096i64, 8192i64, 1i64, 0i64);
    if p5 <= 0i64 { return 5i64; }
    let u2: i64 = os::syscall2(11i64, p5, 8192i64);
    if u2 != 0i64 { return 6i64; }

    // 5. mmap_fd + syscall4 (SYS_newfstatat=262, AT_FDCWD=-100, "/dev/null\0", buf, 0)
    let page: i64 = os::mmap_fd(0i64, 4096i64, 3i64, 34i64, -1i64, 0i64);
    if page <= 0i64 { return 7i64; }
    let devnull: Slice<u8> = b"/dev/null\0";
    let st_rc: i64 = os::syscall4(262i64, -100i64, os::slice_ptr(devnull), page +% 256i64, 0i64);
    if st_rc != 0i64 { return 8i64; }

    // 6. Typed volatile & UNALIGNED raw memory loads/stores (u8, u16, u32, u64)
    os::mem_store_u8(page +% 1i64, 171i64);                 // 0xAB at +1
    os::mem_store_u16(page +% 3i64, 48879i64);              // 0xBEEF at +3 (unaligned)
    os::mem_store_u32(page +% 5i64, 3405691582i64);         // 0xCAFEBABE at +5 (unaligned)
    os::mem_store_u64(page +% 9i64, 81985529216486895i64);  // 0x0123456789ABCDEF at +9 (unaligned)

    if os::mem_load_u8(page +% 1i64) != 171i64 { return 10i64; }
    if os::mem_load_u16(page +% 3i64) != 48879i64 { return 11i64; }
    if os::mem_load_u32(page +% 5i64) != 3405691582i64 { return 12i64; }
    if os::mem_load_u64(page +% 9i64) != 81985529216486895i64 { return 13i64; }

    // 7. Polymorphic mut_slice_ptr / slice_len on MutSlice<u8> and MutSlice<u32>
    arena a(4096u64) {
        let mut b8: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        let mut b32: MutSlice<u32> = a.alloc_slice::<u32>(4u64);
        b8[3] = 77u8;
        b32[2] = 0x11223344u32;
        if os::slice_len(b8) != 16i64 { return 14i64; }
        if os::slice_len(b32) != 4i64 { return 15i64; }
        if os::mem_load_u8(os::mut_slice_ptr(b8) +% 3i64) != 77i64 { return 16i64; }
        if os::mem_load_u32(os::mut_slice_ptr(b32) +% 8i64) != 287454020i64 { return 17i64; }
    }

    // 8. Hardware atomics in effect(mem)
    let arm_rc: i64 = test_atomics_mem(page +% 64i64);
    if arm_rc != 0i64 { return arm_rc; }

    // 9. clock_ns + sleep_ms (positive + negative guard)
    if os::sleep_ms(-5i64) != 0i64 { return 20i64; }
    let t0: i64 = os::clock_ns();
    let sl: i64 = os::sleep_ms(5i64);
    let t1: i64 = os::clock_ns();
    if sl != 0i64 { return 21i64; }
    if t0 <= 0i64 || t1 <= t0 { return 22i64; }
    if (t1 -% t0) < 4000000i64 { return 23i64; }

    // 10. munmap_raw
    let u_rc: i64 = os::munmap_raw(page, 4096i64);
    if u_rc != 0i64 { return 24i64; }
    return 0i64;
}
RSNEOF

"$RAISIN" build "$TMPDIR/live_sys.rsn" -o "$TMPDIR/live_sys.elf" --opt O2
chmod +x "$TMPDIR/live_sys.elf"
OUT="$("$TMPDIR/live_sys.elf")"
echo "  ELF stdout: $OUT"
test "$OUT" = "RSN_Z_012_LIVE_SYSCALL_OK"

echo "[4/5] Disassembly audit (objdump -d) verifying syscall, lock xadd, lock cmpxchg, mfence..."
"$RAISIN" build "$TMPDIR/live_sys.rsn" -o "$TMPDIR/live_sys.o" --emit obj --opt O2
objdump -d "$TMPDIR/live_sys.o" > "$TMPDIR/live_sys.disasm"
grep -q 'syscall' "$TMPDIR/live_sys.disasm" || { echo "FAIL: missing syscall"; exit 1; }
grep -Eq 'lock[[:space:]]+xadd' "$TMPDIR/live_sys.disasm" || { echo "FAIL: missing lock xadd"; exit 1; }
grep -Eq 'lock[[:space:]]+cmpxchg' "$TMPDIR/live_sys.disasm" || { echo "FAIL: missing lock cmpxchg"; exit 1; }
grep -q 'mfence' "$TMPDIR/live_sys.disasm" || { echo "FAIL: missing mfence"; exit 1; }
echo "  Verified native x86-64 instructions: syscall, lock xadd, lock cmpxchg, mfence."

echo "[5/5] Running multi-ISA (x86-64 / AArch64 / RV64) & core regression suites..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.toml" --offline --quiet

echo "PASS RSN-Z-012: Live Linux syscall0..6, slice_ptr/len, mmap_fd/munmap_raw, volatile unaligned mem_load/store, clock_ns/sleep_ms, and 3-ISA encoders verified (LOC=$LOC < 3600, 0 regressions)."
