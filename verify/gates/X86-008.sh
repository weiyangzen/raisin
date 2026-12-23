#!/usr/bin/env bash
# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# Gate [X86-008]: Raisin v0.5 x86-64 Backend — ByteLoadLe/ByteStoreLe (16/32/64-bit SIB + Wrap-Safe Check),
# Hardware BitRot (ROL/ROR imm8 & CL), Byte-Swap Helpers, and 11 Freestanding Linux x86-64 Network/Process Syscalls
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$PATH"
if [[ "$(uname -s)" == "Darwin" && "$(uname -m)" == "arm64" ]]; then
  export RUSTUP_TOOLCHAIN=stable-aarch64-apple-darwin
else
  unset CARGO_TARGET_DIR
fi

echo "[X86-008] 1. Running raisin_x86 unit tests (incl. exact 0x66-before-REX, 0F B7 SIB, ROL/ROR, bswap32, mul_r & v0.5 ELF/disasm oracle)..."
cargo test --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
cargo build --release --manifest-path "$ROOT/targets/x86_backend/raisin_x86/Cargo.toml" --quiet
RBIN="$ROOT/targets/x86_backend/raisin_x86/target/release/raisin"

echo "[X86-008] 2. Running raisin test across stdlib/os.rsn, stdlib/net.rsn, and tests/v05/..."
"$RBIN" test "$ROOT/stdlib/os.rsn" "$ROOT/stdlib/net.rsn" "$ROOT/tests/v05" >/dev/null

TMP_DIR="$(mktemp -d /tmp/raisin_x86_008.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "[X86-008] 3. Compiling freestanding v0.5 ET_EXEC & ET_REL probes (O0 & O3) and auditing disassembly..."
cat > "$TMP_DIR/probe_crypto_mem_rot.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module x86_008_probe_crypto_mem_rot;
import stdlib::net;

fn rot_runtime_roundtrip(x: u32, k: u32) -> u32 effect(pure) {
    let r1: u32 = bit::rotl32(x, k);
    return bit::rotr32(r1, k);
}

fn rot64_runtime_roundtrip(x: u64, k: u64) -> u64 effect(pure) {
    let r1: u64 = bit::rotl64(x, k);
    return bit::rotr64(r1, k);
}

fn main() -> i32 effect(pure) {
    arena a(65536u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(32u64);
        mem::store_u16_le(buf, 1u64, 0xABCDu32);
        if buf[1u64] != 0xCDu8 || buf[2u64] != 0xABu8 { return 1i32; }
        if mem::load_u16_le(buf, 1u64) != 0xABCDu32 { return 2i32; }

        mem::store_u32_le(buf, 3u64, 0x11223344u32);
        if buf[3u64] != 0x44u8 || buf[6u64] != 0x11u8 { return 3i32; }
        if mem::load_u32_le(buf, 3u64) != 0x11223344u32 { return 4i32; }

        mem::store_u64_le(buf, 7u64, 0x0102030405060708u64);
        if buf[7u64] != 0x08u8 || buf[14u64] != 0x01u8 { return 5i32; }
        if mem::load_u64_le(buf, 7u64) != 0x0102030405060708u64 { return 6i32; }

        mem::store_u16_le(buf, 16u64, 0xFFFF1234u32);
        if mem::load_u16_le(buf, 16u64) != 0x1234u32 { return 7i32; }

        for k in 0..70u64 {
            if rot_runtime_roundtrip(0xDEADBEEFu32, k as u32) != 0xDEADBEEFu32 { return 8i32; }
            if rot64_runtime_roundtrip(0x0123456789ABCDEFu64, k) != 0x0123456789ABCDEFu64 { return 9i32; }
        }
        let mut k36: u32 = 36u32;
        let mut k68: u64 = 68u64;
        if bit::rotl32(0x12345678u32, k36) != 0x23456781u32 { return 10i32; }
        if bit::rotl64(0x0123456789ABCDEFu64, k68) != 0x123456789ABCDEF0u64 { return 11i32; }

        let mut tbl: MutSlice<u32> = a.alloc_slice::<u32>(256u64);
        net::crc16_init_table(tbl);
        if net::crc16_ccitt_false(tbl, "123456789", 9u64) != 0x29B1u32 { return 12i32; }

        let k0: u64 = 0x0706050403020100u64;
        let k1: u64 = 0x0F0E0D0C0B0A0908u64;
        let mut smsg: MutSlice<u8> = a.alloc_slice::<u8>(96u64);
        for i in 0..96u64 { smsg[i] = (i & 0xFFu64) as u8; }
        if net::siphash24(k0, k1, smsg, 0u64) != 0x726FDB47DD0E0E31u64 { return 13i32; }
        if net::siphash24(k0, k1, smsg, 96u64) != 0x3B77B10D7CF82D19u64 { return 14i32; }

        let mut out: MutSlice<u8> = a.alloc_slice::<u8>(32u64);
        let mut b3: MutSlice<u8> = a.alloc_slice::<u8>(16384u64);
        for i in 0..16384u64 { b3[i] = (i % 251u64) as u8; }
        net::blake3_hash(b3, 16384u64, out);
        if mem::load_u32_le(out, 0u64) != 0x64D675F8u32 || mem::load_u32_le(out, 28u64) != 0xE4DD1D04u32 {
            return 15i32;
        }
        let sk: net::SipHashKey128 = net::hsrp_derive_siphash_key(1u32, "harness-fabric-master-v1", 24u64);
        if sk.k0 != 0x83341EE7BA6F5D7Fu64 || sk.k1 != 0x870E91D10B15B559u64 { return 16i32; }
        let tag: u64 = net::normalize_nonzero_mac(net::siphash24(sk.k0, sk.k1, "HSRP-CAP-V1-canonical-transcript", 32u64));
        if tag != 0x73BA90F6907FCFEFu64 { return 17i32; }
    }
    return 0i32;
}
EOF

cat > "$TMP_DIR/probe_wrap_trap.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module x86_008_probe_wrap_trap;
@verify(checked)
fn main() -> i32 effect(pure) {
    arena a(256u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        mem::store_u64_le(buf, 0xFFFFFFFFFFFFFFFCu64, 0u64);
    }
    return 0i32;
}
EOF

cat > "$TMP_DIR/probe_syscalls.rsn" <<'EOF'
// SPDX-License-Identifier: LicenseRef-MITNC-1.0
module x86_008_probe_syscalls;
import stdlib::os;
import stdlib::net;

@verify(checked)
fn trigger_sigill() -> void effect(pure) {
    arena a(256u64) {
        let buf: MutSlice<u8> = a.alloc_slice::<u8>(8u64);
        let _x: u32 = mem::load_u32_le(buf, 5u64);
    }
}

fn main() -> i32 effect(io) {
    let t0: u64 = os::monotonic_ns();
    let t1: u64 = os::monotonic_ns();
    if t0 == 0u64 || t1 < t0 { return 1i32; }

    let lo: u32 = net::ipv4_pack(127u32, 0u32, 0u32, 1u32);
    if os::udp_bind(lo, 70000u32, 0u32, false) != -22i64 { return 2i32; }

    let sfd: i64 = os::udp_bind(lo, 0u32, 131072u32, false);
    if sfd < 0i64 { return 3i32; }
    let sport: i64 = os::udp_local_port(sfd);
    if sport <= 0i64 || sport > 65535i64 { return 4i32; }
    if os::udp_bind(lo, sport as u32, 65536u32, false) != -98i64 { return 5i32; }

    let cfd: i64 = os::udp_bind(lo, 0u32, 131072u32, false);
    if cfd < 0i64 { return 6i32; }
    let cport: i64 = os::udp_local_port(cfd);
    if cport <= 0i64 || cport > 65535i64 { return 7i32; }

    let w1: i64 = os::udp_bind(lo, 0u32, 65536u32, true);
    if w1 < 0i64 { return 8i32; }
    let rport: i64 = os::udp_local_port(w1);
    if rport <= 0i64 || rport > 65535i64 { return 9i32; }
    let w2: i64 = os::udp_bind(lo, rport as u32, 65536u32, true);
    if w2 < 0i64 { return 10i32; }
    if os::udp_bind(lo, rport as u32, 65536u32, false) != -98i64 { return 11i32; }

    let srv_peer: u64 = net::peer_pack(lo, sport as u32);
    let grp_peer: u64 = net::peer_pack(lo, rport as u32);

    arena ws(65536u64) {
        let mut pbuf: MutSlice<u8> = ws.alloc_slice::<u8>(64u64);
        let mut ppeer: MutSlice<u64> = ws.alloc_slice::<u64>(1u64);
        let mut empty_peer: MutSlice<u64> = ws.alloc_slice::<u64>(0u64);
        if os::udp_sendto(cfd, "hi", 3u64, srv_peer) != -22i64 { return 12i32; }
        if os::udp_recvfrom(sfd, pbuf, empty_peer) != -22i64 { return 13i32; }
        if os::udp_recvfrom(sfd, pbuf, ppeer) != -11i64 { return 14i32; }
        if os::udp_poll(sfd, 0u64) != 0i64 { return 15i32; }
        if os::udp_sendto(cfd, "hello!", 6u64, srv_peer) != 6i64 { return 16i32; }
        if os::udp_poll(sfd, 50000u64) != 1i64 { return 17i32; }
        if os::udp_recvfrom(sfd, pbuf, ppeer) != 6i64 { return 18i32; }
        if pbuf[0u64] != b'h' || pbuf[5u64] != b'!' { return 19i32; }
        if net::peer_ip(ppeer[0u64]) != lo || net::peer_port(ppeer[0u64]) != (cport as u32) { return 20i32; }

        let mut tx_arena: MutSlice<u8> = ws.alloc_slice::<u8>(8192u64);
        let mut rx_arena: MutSlice<u8> = ws.alloc_slice::<u8>(8192u64);
        let mut tx_lens: MutSlice<u64> = ws.alloc_slice::<u64>(64u64);
        let mut tx_peers: MutSlice<u64> = ws.alloc_slice::<u64>(64u64);
        let mut rx_lens: MutSlice<u64> = ws.alloc_slice::<u64>(64u64);
        let mut rx_peers: MutSlice<u64> = ws.alloc_slice::<u64>(64u64);

        for i in 0..64u64 {
            let base: u64 = i *% 128u64;
            mem::store_u64_le(tx_arena, base, 0xCAFE0000u64 +% i);
            mem::store_u32_le(tx_arena, base +% 8u64, (i as u32) +% 100u32);
            tx_lens[i] = 12u64;
            tx_peers[i] = srv_peer;
        }
        if os::udp_recvmmsg(sfd, rx_arena, 128u64, rx_lens, rx_peers, 64u64) != -11i64 { return 21i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 128u64, tx_lens, tx_peers, 0u64) != 0i64 { return 22i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 128u64, rx_lens, rx_peers, 0u64) != 0i64 { return 23i32; }

        if os::udp_sendmmsg(cfd, tx_arena, 128u64, tx_lens, tx_peers, 64u64) != 64i64 { return 24i32; }
        if os::udp_poll(sfd, 50000u64) != 1i64 { return 25i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 128u64, rx_lens, rx_peers, 64u64) != 64i64 { return 26i32; }
        for i in 0..64u64 {
            let base: u64 = i *% 128u64;
            if rx_lens[i] != 12u64 { return 27i32; }
            if net::peer_ip(rx_peers[i]) != lo || net::peer_port(rx_peers[i]) != (cport as u32) { return 28i32; }
            if mem::load_u64_le(rx_arena, base) != (0xCAFE0000u64 +% i) { return 29i32; }
            if mem::load_u32_le(rx_arena, base +% 8u64) != ((i as u32) +% 100u32) { return 30i32; }
        }

        let mut small_lens: MutSlice<u64> = ws.alloc_slice::<u64>(4u64);
        let mut small_peers: MutSlice<u64> = ws.alloc_slice::<u64>(4u64);
        if os::udp_sendmmsg(cfd, tx_arena, 16u64, tx_lens, tx_peers, 65u64) != -22i64 { return 31i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 16u64, rx_lens, rx_peers, 65u64) != -22i64 { return 32i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 16u64, small_lens, tx_peers, 5u64) != -22i64 { return 33i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 16u64, tx_lens, small_peers, 5u64) != -22i64 { return 34i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 0u64, tx_lens, tx_peers, 1u64) != -22i64 { return 35i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 0u64, rx_lens, rx_peers, 1u64) != -22i64 { return 36i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 256u64, tx_lens, tx_peers, 64u64) != -22i64 { return 37i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 256u64, rx_lens, rx_peers, 64u64) != -22i64 { return 38i32; }
        if os::udp_sendmmsg(cfd, tx_arena, 0x4000000000000000u64, tx_lens, tx_peers, 4u64) != -22i64 { return 39i32; }
        if os::udp_recvmmsg(sfd, rx_arena, 0x4000000000000000u64, rx_lens, rx_peers, 4u64) != -22i64 { return 40i32; }
        tx_lens[3u64] = 129u64;
        if os::udp_sendmmsg(cfd, tx_arena, 128u64, tx_lens, tx_peers, 8u64) != -22i64 { return 41i32; }

        if os::udp_sendto(cfd, "grp!", 4u64, grp_peer) != 4i64 { return 42i32; }
        let r1: i64 = os::udp_recvfrom(w1, pbuf, ppeer);
        let r2: i64 = os::udp_recvfrom(w2, pbuf, ppeer);
        if r1 != 4i64 && r2 != 4i64 { return 43i32; }
    }

    if os::fd_close(sfd) != 0i64 || os::fd_close(cfd) != 0i64 { return 44i32; }
    if os::fd_close(w1) != 0i64 || os::fd_close(w2) != 0i64 { return 45i32; }
    if os::fd_close(sfd) != -9i64 { return 46i32; }
    if os::udp_local_port(sfd) != -9i64 { return 47i32; }
    if os::udp_poll(sfd, 0u64) != -9i64 { return 48i32; }

    let pid1: i64 = os::fork();
    if pid1 < 0i64 { return 49i32; }
    if pid1 == 0i64 { os::exit(42i32); }
    if os::waitpid(pid1) != 42i64 { return 50i32; }
    if os::waitpid(pid1) != -10i64 { return 51i32; }

    let pid2: i64 = os::fork();
    if pid2 < 0i64 { return 52i32; }
    if pid2 == 0i64 {
        trigger_sigill();
        os::exit(0i32);
    }
    if os::waitpid(pid2) != -4i64 { return 53i32; }
    return 0i32;
}
EOF

"$RBIN" build "$TMP_DIR/probe_crypto_mem_rot.rsn" -o "$TMP_DIR/probe_crypto_o3" --opt=O3 --cpu=avx2 >/dev/null
"$RBIN" build "$TMP_DIR/probe_crypto_mem_rot.rsn" -o "$TMP_DIR/probe_crypto_o0" --opt=O0 --cpu=scalar >/dev/null
"$RBIN" build "$TMP_DIR/probe_crypto_mem_rot.rsn" -o "$TMP_DIR/probe_crypto_o3.o" --emit=obj --opt=O3 --cpu=avx2 >/dev/null
"$RBIN" build "$TMP_DIR/probe_wrap_trap.rsn" -o "$TMP_DIR/probe_wrap_trap" --opt=O3 --cpu=avx2 >/dev/null
"$RBIN" build "$TMP_DIR/probe_syscalls.rsn" -o "$TMP_DIR/probe_syscalls_o3" --opt=O3 --cpu=avx2 >/dev/null
"$RBIN" build "$TMP_DIR/probe_syscalls.rsn" -o "$TMP_DIR/probe_syscalls_o0" --opt=O0 --cpu=scalar >/dev/null
"$RBIN" build "$TMP_DIR/probe_syscalls.rsn" -o "$TMP_DIR/probe_syscalls_o3.o" --emit=obj --opt=O3 --cpu=avx2 >/dev/null

# Verify ELF64 headers and zero bad decode artifacts via system objdump
for bin in "$TMP_DIR/probe_crypto_o3" "$TMP_DIR/probe_syscalls_o3" "$TMP_DIR/probe_wrap_trap"; do
  magic="$(od -An -tx1 -N4 "$bin" | tr -d ' \n')"
  if [[ "$magic" != "7f454c46" ]]; then
    echo "FAIL: invalid ELF magic '$magic' in $bin" >&2
    exit 1
  fi
done

OBJDUMP="$(command -v objdump || command -v llvm-objdump)"
for obj in "$TMP_DIR/probe_crypto_o3.o" "$TMP_DIR/probe_syscalls_o3.o"; do
  "$OBJDUMP" -d -M intel "$obj" > "$obj.dis"
  if grep -E -i '\(bad\)|<unknown>' "$obj.dis" >/dev/null; then
    echo "FAIL: disassembler found bad/unknown instruction in $obj" >&2
    exit 1
  fi
done
grep -q -E '\b(rol|ror)\b' "$TMP_DIR/probe_crypto_o3.o.dis"
grep -q 'bswap' "$TMP_DIR/probe_syscalls_o3.o.dis"
grep -q 'syscall' "$TMP_DIR/probe_syscalls_o3.o.dis"

if [[ "$(uname -s)" == "Linux" && "$(uname -m)" == "x86_64" ]]; then
  echo "[X86-008] 4. Running native Linux x86-64 silicon probes (crypto, unaligned byte mem, BitRot, wrap-trap, sendmmsg/recvmmsg, SO_REUSEPORT, fork/wait4)..."
  "$TMP_DIR/probe_crypto_o3"
  "$TMP_DIR/probe_crypto_o0"
  "$TMP_DIR/probe_syscalls_o3"
  "$TMP_DIR/probe_syscalls_o0"
  set +e
  "$TMP_DIR/probe_wrap_trap"
  trap_rc=$?
  set -e
  if [[ "$trap_rc" -ne 132 ]]; then
    echo "FAIL: expected SIGILL (132) from wrap-overflow ByteStoreLe trap, got $trap_rc" >&2
    exit 1
  fi
fi

echo "[X86-008] PASS: v0.5 x86-64 ByteLoadLe/ByteStoreLe, BitRot, byte-swap & 11 freestanding syscalls verified!"
