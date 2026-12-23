<!-- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -->
# Carbon Grill Record (2 Rounds): Raisin `v0.5` Native Bare-Metal Networking, Zero-Parse LE Memory & Hardware Rotate Upgrade

- **Date**: 2026-12-23
- **Reviewer**: Independent `Gemini Carbon (High)` Principal Compiler & Systems Architect
- **Verdict**: **UNCONDITIONAL GO** (after 2 iterative rounds)
- **Target Feature Patch**: `L15..L17` (`PLT-007`, `X86-008`, `VER-007`, `M-006`) in `raisin` (`blueprint_stack.json`)

## Key P0/P1 Findings Adopted from Carbon Grill

1. **No `io_uring` in `v0.5` — Ship `sendmmsg`/`recvmmsg` (64-pkt batch) + `SO_REUSEPORT` + `fork`**:
   - On 2.5 GbE (312.5 MB/s, max 1.796 Mpps @ 112 B UDP payload), 8 `SO_REUSEPORT` workers batching 64 packets execute `< 3,500` syscalls/s/core (`< 0.15%` CPU), avoiding the MIR/Lean 4 shared-memory atomic complexity cliff while matching or beating `io_uring SEND_ZC` on sub-MTU UDP RPCs.
2. **No `PrimType::U16` in Raisin**:
   - `mem::load_u16_le(buf, off) -> u32` (DBM-seeded `[0, 65535]`) and `mem::store_u16_le(buf, off, val: u32)`.
3. **Dedicated Unscaled `ByteLoadLe` / `ByteStoreLe` MIR Instructions**:
   - Separate from scaled `MirInst::Load`/`Store`; must be registered in `prover.rs` `needs_full_prover`, `prove_fn`, `transfer_block_readonly`, `opt.rs` non-DCE/use-def visitors, and wrap-safe `RuntimeChecked` lowering (`cmp off, len; ja trap; sub; cmp width; jb trap`).
4. **Exact x86-64 Encodings & Linux Syscall ABIs**:
   - `load_u16_le` uses `MOVZX r32, word ptr [base + off*1]` (`0F B7`).
   - `store_u16_le` MUST emit operand-size prefix `0x66` **before** optional `REX` (`66 [REX] 89`).
   - `os::waitpid(pid)` MUST invoke **`SYS_wait4 = 61`** (not nonexistent 32-bit `SYS_waitpid`) with `EINTR` retry.
   - `SYS_sendmmsg (307)` / `SYS_recvmmsg (299)` use 64-byte `mmsghdr` (`msghdr` 56 B with 8-byte `msg_iovlen` @24 + `msg_len: u32` @56 + 4 B pad), `MSG_DONTWAIT = 0x40`, `timeout = NULL`, and fail-closed `-EINVAL (-22)` checks for `count > 64`, overflow-safe `stride * count > arena_buf.len`, and `lens[i] <= stride`.
   - `SO_REUSEPORT` workers MUST call `os::fork()` **before** `os::udp_bind(..., reuseport=true)` so each child receives its own kernel socket RX queue.
5. **Hardware `ROL`/`ROR` Intrinsics (`bit::rotl32/rotr32/rotl64/rotr64`)**:
   - Single-instruction `C1 /0` & `C1 /1` (immediate) and `D3 /0` & `D3 /1` (`CL`) eliminates 5,000–30,000 software shift/branch instructions per Full-Auth HSRP packet (BLAKE3 + SipHash-2-4), with trivial `BitVec.rotateLeft`/`rotateRight` Lean 4.29 soundness proofs.
6. **Real RFC Crypto & Checksum in `stdlib/net.rsn`**:
   - 256-entry `@verify(strict)` CRC-16/CCITT-FALSE LUT, standard 64-vector Aumasson-Bernstein SipHash-2-4 + `normalize_nonzero_mac`, and standard RFC BLAKE3-256 (replacing toy `siphash_mix` for real wire parity with `harness-fabric`).
7. **Zero Non-Regression on `M-005.sh`**:
   - Keep `0` `.py` files, `0` external crates, `0` `sorry`/`axiom`, `LicenseRef-MITNC-1.0` headers, and zero `leaf -> leaf` edges (`VER-007` depends only on `VER-006` and `plt#PLT-007`).
