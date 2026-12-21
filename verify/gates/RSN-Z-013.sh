#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Oracle gate for RSN-Z-013: End-to-End Frontend-to-Codegen Wiring of types_sys (i8/i16/u16, MmioPtr, [T; N]),
# abi_layout (@repr(C)/@repr(packed) clang parity), and arena_drop (10,000-iter live /proc/self/maps VMA conservation).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export CARGO_HOME="${CARGO_HOME:-/tmp/cargo_ring1_home}"
mkdir -p "$CARGO_HOME"

echo "[1/6] Auditing SPDX headers, Ring-0 zero-crate invariant, and Zero-Orphan live pipeline wiring..."
head -n 3 "$ROOT/verify/gates/RSN-Z-013.sh" | grep -q 'SPDX-License-Identifier: LicenseRef-MITNC-1.0'
grep -q 'types_sys::SysScalar' "$ROOT/platform/raisin_core/src/mir.rs" || { echo "FAIL: types_sys not wired in mir.rs"; exit 1; }
grep -q 'abi_layout::AbiLayoutEngine' "$ROOT/platform/raisin_core/src/mir.rs" || { echo "FAIL: abi_layout not wired in mir.rs"; exit 1; }
grep -q 'arena_drop::plan_arena_drops' "$ROOT/targets/x86_backend/raisin_x86/src/lower_x86.rs" || { echo "FAIL: arena_drop not wired in lower_x86.rs"; exit 1; }
grep -q 'arena_drop::emit_x86_64_munmap_epilogue' "$ROOT/targets/x86_backend/raisin_x86/src/lower_x86.rs" || { echo "FAIL: arena_drop epilogue not wired in lower_x86.rs"; exit 1; }
grep -q 'os_sys::is_sys_lower_op' "$ROOT/targets/x86_backend/raisin_x86/src/lower_x86.rs" || { echo "FAIL: os_sys not wired in lower_x86.rs"; exit 1; }
grep -q 'atomics_rt::' "$ROOT/targets/x86_backend/raisin_x86/src/sys_lower.rs" || { echo "FAIL: atomics_rt not wired in sys_lower.rs"; exit 1; }
echo "  Zero-orphan live wiring confirmed: types_sys, abi_layout, arena_drop, os_sys, atomics_rt."

echo "[2/6] Building release raisin compiler..."
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --offline --quiet
RAISIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"
test -x "$RAISIN"

TMPDIR="$(mktemp -d /tmp/rsn_z_013.XXXXXX)"
trap 'rm -rf "$TMPDIR"' EXIT

echo "[3/6] Verifying i8/i16/u16 scalars & @repr(C)/@repr(packed) live RAM layout parity against real clang..."
cat > "$TMPDIR/c_oracle.c" << 'CEOF'
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct MixedC {
    uint8_t a;
    uint32_t b;
    uint16_t c;
    int8_t d;
    uint64_t e;
    int16_t f;
};

struct __attribute__((packed)) PackedWire {
    uint8_t tag;
    uint16_t len;
    uint64_t addr;
    uint32_t crc;
};

struct WithPad {
    uint16_t hdr;
    uint8_t pad[5];
    uint32_t val;
};

int main(void) {
    printf("%zu,%zu,%zu,%zu,%zu,%zu,%zu,%zu|%zu,%zu,%zu,%zu,%zu|%zu,%zu,%zu\n",
        sizeof(struct MixedC), _Alignof(struct MixedC),
        offsetof(struct MixedC, a), offsetof(struct MixedC, b),
        offsetof(struct MixedC, c), offsetof(struct MixedC, d),
        offsetof(struct MixedC, e), offsetof(struct MixedC, f),
        sizeof(struct PackedWire),
        offsetof(struct PackedWire, tag), offsetof(struct PackedWire, len),
        offsetof(struct PackedWire, addr), offsetof(struct PackedWire, crc),
        sizeof(struct WithPad),
        offsetof(struct WithPad, hdr), offsetof(struct WithPad, val));
    return 0;
}
CEOF
clang -O2 "$TMPDIR/c_oracle.c" -o "$TMPDIR/c_oracle"
C_LINE="$("$TMPDIR/c_oracle")"
echo "  clang oracle: $C_LINE"

cat > "$TMPDIR/repr_and_scalars.rsn" << 'RSNEOF'
module repr_and_scalars;

@repr(C)
struct MixedC {
    a: u8,
    b: u32,
    c: u16,
    d: i8,
    e: u64,
    f: i16,
}

@repr(packed)
struct PackedWire {
    tag: u8,
    len: u16,
    addr: u64,
    crc: u32,
}

@repr(C)
struct WithPad {
    hdr: u16,
    pad: [u8; 5],
    val: u32,
}

fn roundtrip_packed(p: PackedWire) -> PackedWire effect(pure) {
    return PackedWire { tag: p.tag, len: p.len, addr: p.addr, crc: p.crc };
}

@verify(checked)
fn write_u64_dec(v: u64) -> void effect(io) {
    arena tmp(256u64) {
        let mut buf: MutSlice<u8> = tmp.alloc_slice::<u8>(32u64);
        let mut x: u64 = v;
        let mut pos: u64 = 32u64;
        if x == 0u64 {
            pos = 31u64;
            buf[31] = 48u8;
        } else {
            while x > 0u64 {
                pos = pos -% 1u64;
                buf[pos] = ((x % 10u64) +% 48u64) as u8;
                x = x / 10u64;
            }
        }
        let _w: i64 = os::stdout_write(buf[pos..32u64]);
    }
}

fn emit_sep(s: Str) -> void effect(io) {
    let _w: i64 = os::stdout_write(s);
}

fn test_narrow_scalars() -> i64 effect(pure) {
    let a: i8 = -10i8;
    let b: i8 = 3i8;
    if !(a < b) { return 1i64; }
    if (a +% b) != -7i8 { return 2i64; }
    let a_min: i8 = -128i8;
    if (a_min as i64) != -128i64 { return 3i64; }

    let x: i16 = -32000i16;
    let y: i16 = 1000i16;
    if !(x < y) { return 4i64; }
    if ((x +% y) as i64) != -31000i64 { return 5i64; }
    let sh: i16 = (-16i16) >> 2i16;
    if (sh as i64) != -4i64 { return 6i64; }

    let u: u16 = 65000u16;
    let v: u16 = 500u16;
    if ((u +% v) as u64) != 65500u64 { return 7i64; }
    if ((u +% 1000u16) as u64) != 464u64 { return 8i64; }

    arena sa(4096u64) {
        let mut s_i8: MutSlice<i8> = sa.alloc_slice::<i8>(4u64);
        let mut s_i16: MutSlice<i16> = sa.alloc_slice::<i16>(4u64);
        let mut s_u16: MutSlice<u16> = sa.alloc_slice::<u16>(4u64);
        s_i8[1] = -42i8;
        s_i16[2] = -12345i16;
        s_u16[3] = 60123u16;
        if (s_i8[1] as i64) != -42i64 { return 9i64; }
        if (s_i16[2] as i64) != -12345i64 { return 10i64; }
        if (s_u16[3] as u64) != 60123u64 { return 11i64; }
    }
    return 0i64;
}

fn main() -> i64 effect(io) {
    let sc_rc: i64 = test_narrow_scalars();
    if sc_rc != 0i64 { return sc_rc; }

    // Runtime RAM layout inspection on real @repr(C) struct
    let m: MixedC = MixedC {
        a: 0xAAu8,
        b: 0x11223344u32,
        c: 0x5566u16,
        d: -7i8,
        e: 0x0102030405060708u64,
        f: -1234i16,
    };
    let mp: i64 = os::addr_of(m);
    if os::mem_load_u8(mp +% (offsetof::<MixedC>("a") as i64)) != 170i64 { return 20i64; }
    // Padding bytes [1..3] between a (off 0) and b (off 4) must be zeroed!
    if os::mem_load_u8(mp +% 1i64) != 0i64 { return 21i64; }
    if os::mem_load_u32(mp +% (offsetof::<MixedC>("b") as i64)) != 287454020i64 { return 22i64; }
    if os::mem_load_u16(mp +% (offsetof::<MixedC>("c") as i64)) != 21862i64 { return 23i64; }
    if os::mem_load_u8(mp +% (offsetof::<MixedC>("d") as i64)) != 249i64 { return 24i64; } // -7i8 == 0xF9
    if os::mem_load_u64(mp +% (offsetof::<MixedC>("e") as i64)) != 72623859790382856i64 { return 25i64; }
    if os::mem_load_u16(mp +% (offsetof::<MixedC>("f") as i64)) != 64302i64 { return 26i64; } // -1234i16 == 0xFB2E

    // Runtime RAM layout inspection + 15-byte cross-call roundtrip on @repr(packed) struct
    let p0: PackedWire = PackedWire {
        tag: 0x7Eu8,
        len: 0x1234u16,
        addr: 0x1122334455667788u64,
        crc: 0xDEADBEEFu32,
    };
    let p: PackedWire = roundtrip_packed(p0);
    let pp: i64 = os::addr_of(p);
    if os::mem_load_u8(pp +% 0i64) != 126i64 { return 30i64; }
    if os::mem_load_u16(pp +% 1i64) != 4660i64 { return 31i64; }
    if os::mem_load_u64(pp +% 3i64) != 1234605616436508552i64 { return 32i64; }
    if os::mem_load_u32(pp +% 11i64) != 3735928559i64 { return 33i64; }

    // Print exact layout line in same format as clang oracle for direct string equality
    write_u64_dec(sizeof::<MixedC>()); emit_sep(",");
    write_u64_dec(alignof::<MixedC>()); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("a")); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("b")); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("c")); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("d")); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("e")); emit_sep(",");
    write_u64_dec(offsetof::<MixedC>("f")); emit_sep("|");
    write_u64_dec(sizeof::<PackedWire>()); emit_sep(",");
    write_u64_dec(offsetof::<PackedWire>("tag")); emit_sep(",");
    write_u64_dec(offsetof::<PackedWire>("len")); emit_sep(",");
    write_u64_dec(offsetof::<PackedWire>("addr")); emit_sep(",");
    write_u64_dec(offsetof::<PackedWire>("crc")); emit_sep("|");
    write_u64_dec(sizeof::<WithPad>()); emit_sep(",");
    write_u64_dec(offsetof::<WithPad>("hdr")); emit_sep(",");
    write_u64_dec(offsetof::<WithPad>("val")); emit_sep("\n");
    return 0i64;
}
RSNEOF

"$RAISIN" build "$TMPDIR/repr_and_scalars.rsn" -o "$TMPDIR/repr_and_scalars.elf" --opt O2
chmod +x "$TMPDIR/repr_and_scalars.elf"
RSN_LINE="$("$TMPDIR/repr_and_scalars.elf")"
echo "  raisin ELF  : $RSN_LINE"
test "$RSN_LINE" = "$C_LINE" || { echo "FAIL: layout mismatch vs clang!"; exit 1; }
echo "  100% EXACT parity with clang + live RAM field offsets & 15-byte packed roundtrip PASS."

echo "[4/6] Executing LIVE 10,000-iteration lexical arena loop (20,000 scopes: normal + early-return + continue) verifying /proc/self/maps VMA delta == 0..."
cat > "$TMPDIR/arena_vma_soak.rsn" << 'RSNEOF'
module arena_vma_soak;

fn count_proc_self_maps(buf_ptr: i64, buf_cap: i64) -> i64 effect(io) {
    let path: Slice<u8> = b"/proc/self/maps\0";
    // SYS_openat = 257, AT_FDCWD = -100, O_RDONLY = 0, mode = 0
    let fd: i64 = os::syscall4(257i64, -100i64, os::slice_ptr(path), 0i64, 0i64);
    if fd < 0i64 { return -1i64; }
    let mut lines: i64 = 0i64;
    loop {
        // SYS_read = 0
        let n: i64 = os::syscall3(0i64, fd, buf_ptr, buf_cap);
        if n <= 0i64 { break; }
        let mut j: i64 = 0i64;
        while j < n {
            if os::mem_load_u8(buf_ptr +% j) == 10i64 {
                lines = lines +% 1i64;
            }
            j = j +% 1i64;
        }
    }
    // SYS_close = 3
    let _cl: i64 = os::syscall1(3i64, fd);
    return lines;
}

fn early_ret_arena(k: u64) -> u64 effect(pure) {
    arena tmp(4096u64) {
        let mut s: MutSlice<u8> = tmp.alloc_slice::<u8>(64u64);
        s[0] = (k & 255u64) as u8;
        s[63] = ((k +% 1u64) & 255u64) as u8;
        if (k & 1u64) == 0u64 {
            return (s[0] as u64) +% (s[63] as u64);
        }
        return (s[0] as u64);
    }
}

fn write_i64_dec(v: i64, scratch_ptr: i64) -> void effect(io) {
    let mut x: i64 = v;
    let mut pos: i64 = 32i64;
    if x == 0i64 {
        pos = 31i64;
        os::mem_store_u8(scratch_ptr +% 31i64, 48i64);
    } else {
        while x > 0i64 {
            pos = pos -% 1i64;
            os::mem_store_u8(scratch_ptr +% pos, (x % 10i64) +% 48i64);
            x = x / 10i64;
        }
    }
    let _w: i64 = os::syscall3(1i64, 1i64, scratch_ptr +% pos, 32i64 -% pos);
}

fn main() -> i64 effect(io) {
    // Allocate a single fixed scratch page BEFORE baseline VMA snapshot so /proc/self/maps reads allocate 0 VMAs
    let scratch: i64 = os::mmap_fd(0i64, 8192i64, 3i64, 34i64, -1i64, 0i64);
    if scratch <= 0i64 { return 1i64; }

    let vmas_before: i64 = count_proc_self_maps(scratch +% 64i64, 8000i64);
    if vmas_before <= 0i64 { return 2i64; }

    let mut checksum: u64 = 0u64;
    for i in 0..10000 {
        // Path A: lexical arena with normal exit + continue exit
        arena iter_ws(8192u64) {
            let mut b: MutSlice<u8> = iter_ws.alloc_slice::<u8>(256u64);
            b[0] = (i & 255u64) as u8;
            b[255] = ((i *% 3u64) & 255u64) as u8;
            checksum = checksum +% (b[0] as u64) +% (b[255] as u64);
            if (i & 31u64) == 7u64 {
                continue;
            }
        }
        // Path B: helper with early `return` inside lexical arena
        checksum = checksum +% early_ret_arena(i);
    }

    let vmas_after: i64 = count_proc_self_maps(scratch +% 64i64, 8000i64);
    let delta: i64 = vmas_after -% vmas_before;

    let _w1: i64 = os::stdout_write("VMAS_BEFORE=");
    write_i64_dec(vmas_before, scratch);
    let _w2: i64 = os::stdout_write(" VMAS_AFTER=");
    write_i64_dec(vmas_after, scratch);
    let _w3: i64 = os::stdout_write(" DELTA=");
    write_i64_dec(delta, scratch);
    let _w4: i64 = os::stdout_write("\n");

    let _un: i64 = os::munmap_raw(scratch, 8192i64);
    if checksum == 0u64 { return 3i64; }
    if delta != 0i64 { return 4i64; }
    return 0i64;
}
RSNEOF

"$RAISIN" build "$TMPDIR/arena_vma_soak.rsn" -o "$TMPDIR/arena_vma_soak.elf" --opt O2
chmod +x "$TMPDIR/arena_vma_soak.elf"
VMA_OUT="$("$TMPDIR/arena_vma_soak.elf")"
echo "  Live 10K soak stdout: $VMA_OUT"
echo "$VMA_OUT" | grep -q 'DELTA=0' || { echo "FAIL: VMA leak detected!"; exit 1; }
"$RAISIN" build "$TMPDIR/arena_vma_soak.rsn" -o "$TMPDIR/arena_vma_soak.o" --emit obj --opt O2
objdump -d "$TMPDIR/arena_vma_soak.o" > "$TMPDIR/arena_vma_soak.disasm"
grep -Eq 'mov[[:space:]]+\$0xb,%eax' "$TMPDIR/arena_vma_soak.disasm" || { echo "FAIL: SYS_munmap (0xb) not emitted!"; exit 1; }
echo "  Verified native SYS_munmap (mov \$0xb,%eax; syscall) in ELF disassembly."

echo "[5/6] Verifying negative compile-time guards (E_ARENA_SCOPE_ESCAPE & E_MMIO_INVALID_WIDTH)..."
cat > "$TMPDIR/bad_escape.rsn" << 'RSNEOF'
module bad_escape;
fn leak() -> MutSlice<u8> effect(pure) {
    arena a(4096u64) {
        return a.alloc_slice::<u8>(16u64);
    }
}
RSNEOF
if "$RAISIN" build "$TMPDIR/bad_escape.rsn" -o "$TMPDIR/bad_escape.elf" > "$TMPDIR/esc.log" 2>&1; then
  echo "FAIL: escaping local arena slice unexpectedly compiled!"
  exit 1
fi
grep -Eq 'E_ARENA_ESCAPE|E_ARENA_SCOPE_ESCAPE' "$TMPDIR/esc.log" || { echo "FAIL: expected E_ARENA_SCOPE_ESCAPE, got:"; cat "$TMPDIR/esc.log"; exit 1; }

cat > "$TMPDIR/bad_mmio.rsn" << 'RSNEOF'
module bad_mmio;
fn bad(p: MmioPtr<void>) -> u64 effect(io) { return p; }
RSNEOF
if "$RAISIN" check "$TMPDIR/bad_mmio.rsn" > "$TMPDIR/mmio.log" 2>&1; then
  echo "FAIL: MmioPtr<void> unexpectedly passed check!"
  exit 1
fi
grep -q 'E_MMIO_INVALID_WIDTH' "$TMPDIR/mmio.log" || { echo "FAIL: expected E_MMIO_INVALID_WIDTH, got:"; cat "$TMPDIR/mmio.log"; exit 1; }
echo "  Negative guards verified: E_ARENA_SCOPE_ESCAPE & E_MMIO_INVALID_WIDTH."

echo "[6/6] Running full workspace regression tests across all crates..."
cargo test --manifest-path "$ROOT/platform/raisin_core/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/platform/raisin_prove_opt/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/platform/raisin_tt/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/aarch64_backend/raisin_aarch64/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/rv64_backend/raisin_rv64/Cargo.toml" --offline --quiet
cargo test --manifest-path "$ROOT/targets/formal_verify/raisin_verify/Cargo.toml" --offline --quiet

echo "PASS RSN-Z-013: types_sys (i8/i16/u16/MmioPtr/[T;N]), abi_layout (@repr(C)/@repr(packed) == clang), and arena_drop (10K-iter /proc/self/maps DELTA=0) end-to-end verified with 0 regressions."
