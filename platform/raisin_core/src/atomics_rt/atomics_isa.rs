// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! 3-ISA Hardware Atomics (`SeqCst`/`AcqRel`/`Acquire`/`Release`/`Relaxed`) machine-code encoders
//! (x86-64 LOCK, AArch64 ARMv8.1 LSE, RV64 A-extension) and live Linux `SYS_futex` runtime (RSN-Z-004).

use crate::abi_layout::target_abi::TargetAbi;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicOrdering {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicRmwOp {
    Load,
    Store,
    Swap,
    Cas,
    FetchAdd,
    FetchSub,
    FetchAnd,
    FetchOr,
    FetchXor,
    Fence,
}

impl AtomicRmwOp {
    pub fn validate_ordering(self, ord: AtomicOrdering) -> Result<(), String> {
        match (self, ord) {
            (Self::Load, AtomicOrdering::Release | AtomicOrdering::AcqRel) => {
                Err(format!("E_ATOMIC_ORDERING: Load forbids {:?}", ord))
            }
            (Self::Store, AtomicOrdering::Acquire | AtomicOrdering::AcqRel) => {
                Err(format!("E_ATOMIC_ORDERING: Store forbids {:?}", ord))
            }
            (Self::Fence, AtomicOrdering::Relaxed) => {
                Err("E_ATOMIC_ORDERING: Fence requires >= Acquire/Release".to_string())
            }
            _ => Ok(()),
        }
    }
}

/// Emits real x86-64 machine code for 64-bit hardware atomic ops (address in `rdi`, val in `rsi`, expected in `rax`).
pub fn encode_x86_64_atomic64(op: AtomicRmwOp, ord: AtomicOrdering) -> Result<Vec<u8>, String> {
    op.validate_ordering(ord)?;
    let mut b = Vec::with_capacity(16);
    match op {
        AtomicRmwOp::Load => {
            // x86-64 TSO: 64-bit aligned `mov rax, [rdi]` already has Acquire semantics
            b.extend_from_slice(&[0x48, 0x8B, 0x07]);
        }
        AtomicRmwOp::Store => {
            // `mov [rdi], rsi` + `mfence` for SeqCst (or `xchg [rdi], rsi`)
            if ord == AtomicOrdering::SeqCst {
                b.extend_from_slice(&[0x48, 0x87, 0x37]); // xchg [rdi], rsi (implicit LOCK)
            } else {
                b.extend_from_slice(&[0x48, 0x89, 0x37]); // mov [rdi], rsi
            }
        }
        AtomicRmwOp::Swap => {
            // `mov rax, rsi; xchg [rdi], rax` (implicit LOCK full barrier)
            b.extend_from_slice(&[0x48, 0x89, 0xF0, 0x48, 0x87, 0x07]);
        }
        AtomicRmwOp::Cas => {
            // `lock cmpxchg [rdi], rsi` (compares rax vs [rdi], stores rsi on match)
            b.extend_from_slice(&[0xF0, 0x48, 0x0F, 0xB1, 0x37]);
        }
        AtomicRmwOp::FetchAdd => {
            // `mov rax, rsi; lock xadd [rdi], rax`
            b.extend_from_slice(&[0x48, 0x89, 0xF0, 0xF0, 0x48, 0x0F, 0xC1, 0x07]);
        }
        AtomicRmwOp::FetchSub => {
            // `mov rax, rsi; neg rax; lock xadd [rdi], rax`
            b.extend_from_slice(&[0x48, 0x89, 0xF0, 0x48, 0xF7, 0xD8, 0xF0, 0x48, 0x0F, 0xC1, 0x07]);
        }
        AtomicRmwOp::FetchAnd | AtomicRmwOp::FetchOr | AtomicRmwOp::FetchXor => {
            // CAS loop: mov rax, [rdi]; mov rcx, rax; <op> rcx, rsi; lock cmpxchg [rdi], rcx; jne -11
            b.extend_from_slice(&[0x48, 0x8B, 0x07, 0x48, 0x89, 0xC1]);
            match op {
                AtomicRmwOp::FetchAnd => b.extend_from_slice(&[0x48, 0x21, 0xF1]),
                AtomicRmwOp::FetchOr => b.extend_from_slice(&[0x48, 0x09, 0xF1]),
                AtomicRmwOp::FetchXor => b.extend_from_slice(&[0x48, 0x31, 0xF1]),
                _ => unreachable!(),
            }
            b.extend_from_slice(&[0xF0, 0x48, 0x0F, 0xB1, 0x0F, 0x75, 0xF1]);
        }
        AtomicRmwOp::Fence => match ord {
            AtomicOrdering::SeqCst => b.extend_from_slice(&[0x0F, 0xAE, 0xF0]), // mfence
            AtomicOrdering::Release => b.extend_from_slice(&[0x0F, 0xAE, 0xF8]), // sfence
            AtomicOrdering::Acquire => b.extend_from_slice(&[0x0F, 0xAE, 0xE8]), // lfence
            AtomicOrdering::AcqRel => b.extend_from_slice(&[0x0F, 0xAE, 0xF0]), // mfence
            AtomicOrdering::Relaxed => unreachable!(),
        },
    }
    Ok(b)
}

/// Emits real AArch64 ARMv8.1-A LSE 32-bit instruction words (addr in `x0`, val in `x1`, expected/dst in `x2`/`x0`).
pub fn encode_aarch64_lse_atomic64(op: AtomicRmwOp, ord: AtomicOrdering) -> Result<Vec<u32>, String> {
    op.validate_ordering(ord)?;
    let (a_bit, r_bit) = match ord {
        AtomicOrdering::Relaxed => (0u32, 0u32),
        AtomicOrdering::Acquire => (1, 0),
        AtomicOrdering::Release => (0, 1),
        AtomicOrdering::AcqRel | AtomicOrdering::SeqCst => (1, 1),
    };
    let ar = (a_bit << 23) | (r_bit << 22);
    let words = match op {
        AtomicRmwOp::Load => {
            if a_bit == 1 {
                vec![0xC8DF_FC00] // ldar x0, [x0]
            } else {
                vec![0xF940_0000] // ldr x0, [x0]
            }
        }
        AtomicRmwOp::Store => {
            if r_bit == 1 {
                vec![0xC89F_FC01] // stlr x1, [x0]
            } else {
                vec![0xF900_0001] // str x1, [x0]
            }
        }
        // LSE 64-bit atomics: `11 111 000 A R 1 Rs 0 opc 00 Rn Rt`
        AtomicRmwOp::Swap => vec![0xF820_8000 | ar | (1 << 16) | (0 << 5) | 0], // swp[a][l] x1, x0, [x0]
        AtomicRmwOp::Cas => {
            // CAS[A][L] Xs(x2), Xt(x1), [Xn(x0)]: 110010001 L 1 Rs 0 o0 11111 Rn Rt
            let l_bit = a_bit << 22;
            let o0_bit = r_bit << 15;
            vec![0xC8A0_7C00 | l_bit | o0_bit | (2 << 16) | (0 << 5) | 1]
        }
        AtomicRmwOp::FetchAdd => vec![0xF820_0000 | ar | (1 << 16) | (0 << 5) | 0], // ldadd[a][l] x1, x0, [x0]
        AtomicRmwOp::FetchSub => {
            // neg x1, x1; ldadd[a][l] x1, x0, [x0]
            vec![0xCB01_03E1, 0xF820_0000 | ar | (1 << 16) | (0 << 5) | 0]
        }
        AtomicRmwOp::FetchAnd => {
            // mvn x1, x1; ldclr[a][l] x1, x0, [x0]
            vec![0xAA21_03E1, 0xF820_1000 | ar | (1 << 16) | (0 << 5) | 0]
        }
        AtomicRmwOp::FetchOr => vec![0xF820_3000 | ar | (1 << 16) | (0 << 5) | 0], // ldset[a][l] x1, x0, [x0]
        AtomicRmwOp::FetchXor => vec![0xF820_2000 | ar | (1 << 16) | (0 << 5) | 0], // ldeor[a][l] x1, x0, [x0]
        AtomicRmwOp::Fence => match ord {
            AtomicOrdering::Acquire => vec![0xD503_39BF], // dmb ishld
            AtomicOrdering::Release => vec![0xD503_3ABF], // dmb ishst
            AtomicOrdering::AcqRel | AtomicOrdering::SeqCst => vec![0xD503_3BBF], // dmb ish
            AtomicOrdering::Relaxed => unreachable!(),
        },
    };
    Ok(words)
}

/// Emits real RISC-V 64 A-extension (`RV64A`) 32-bit instruction words (addr in `a0=x10`, val in `a1=x11`, expected in `a2=x12`).
pub fn encode_rv64a_atomic64(op: AtomicRmwOp, ord: AtomicOrdering) -> Result<Vec<u32>, String> {
    op.validate_ordering(ord)?;
    let (aq, rl) = match ord {
        AtomicOrdering::Relaxed => (0u32, 0u32),
        AtomicOrdering::Acquire => (1, 0),
        AtomicOrdering::Release => (0, 1),
        AtomicOrdering::AcqRel | AtomicOrdering::SeqCst => (1, 1),
    };
    let amo = |funct5: u32, rs2: u32, rs1: u32, rd: u32| -> u32 {
        (funct5 << 27) | (aq << 26) | (rl << 25) | (rs2 << 20) | (rs1 << 15) | (3 << 12) | (rd << 7) | 0x2F
    };
    let fence = |pred: u32, succ: u32| -> u32 {
        (pred << 24) | (succ << 20) | 0x0F
    };

    let words = match op {
        AtomicRmwOp::Load => {
            let mut v = Vec::new();
            if ord == AtomicOrdering::SeqCst {
                v.push(fence(0b0011, 0b0011)); // fence rw,rw
            }
            v.push((3 << 12) | (10 << 15) | (10 << 7) | 0x03); // ld a0, 0(a0)
            if aq == 1 {
                v.push(fence(0b0010, 0b0011)); // fence r,rw
            }
            v
        }
        AtomicRmwOp::Store => {
            let mut v = Vec::new();
            if rl == 1 {
                v.push(fence(0b0011, 0b0001)); // fence rw,w
            }
            v.push((11 << 20) | (10 << 15) | (3 << 12) | 0x23); // sd a1, 0(a0)
            if ord == AtomicOrdering::SeqCst {
                v.push(fence(0b0011, 0b0011)); // fence rw,rw
            }
            v
        }
        AtomicRmwOp::Swap => vec![amo(0b00001, 11, 10, 10)],     // amoswap.d
        AtomicRmwOp::FetchAdd => vec![amo(0b00000, 11, 10, 10)], // amoadd.d
        AtomicRmwOp::FetchSub => {
            // sub a1, x0, a1; amoadd.d a0, a1, (a0)
            vec![(0x20 << 25) | (11 << 20) | (0 << 15) | (11 << 7) | 0x33, amo(0b00000, 11, 10, 10)]
        }
        AtomicRmwOp::FetchAnd => vec![amo(0b01100, 11, 10, 10)], // amoand.d
        AtomicRmwOp::FetchOr => vec![amo(0b01000, 11, 10, 10)],  // amoor.d
        AtomicRmwOp::FetchXor => vec![amo(0b00100, 11, 10, 10)], // amoxor.d
        AtomicRmwOp::Cas => {
            // LR.D / BNE / SC.D / BNEZ loop (RV64A canonical CAS)
            let lr_d = (0b00010 << 27) | (aq << 26) | (10 << 15) | (3 << 12) | (5 << 7) | 0x2F; // lr.d t0, (a0)
            let bne_done = (12 << 20) | (5 << 15) | (1 << 12) | (12 << 7) | 0x63;               // bne t0, a2, +12
            let sc_d = (0b00011 << 27) | (rl << 25) | (11 << 20) | (10 << 15) | (3 << 12) | (6 << 7) | 0x2F; // sc.d t1, a1, (a0)
            let bne_retry = 0xFE03_1AE3u32; // bne t1, x0, -12
            vec![lr_d, bne_done, sc_d, bne_retry]
        }
        AtomicRmwOp::Fence => match ord {
            AtomicOrdering::Acquire => vec![fence(0b0010, 0b0011)],
            AtomicOrdering::Release => vec![fence(0b0011, 0b0001)],
            AtomicOrdering::AcqRel | AtomicOrdering::SeqCst => vec![fence(0b0011, 0b0011)],
            AtomicOrdering::Relaxed => unreachable!(),
        },
    };
    Ok(words)
}

/// Dispatches 3-ISA atomic instruction byte emission.
pub fn encode_atomic64_bytes(
    target: TargetAbi,
    op: AtomicRmwOp,
    ord: AtomicOrdering,
) -> Result<Vec<u8>, String> {
    match target {
        TargetAbi::X86_64SysV => encode_x86_64_atomic64(op, ord),
        TargetAbi::AArch64Aapcs64 => Ok(encode_aarch64_lse_atomic64(op, ord)?
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect()),
        TargetAbi::RiscV64PsAbi => Ok(encode_rv64a_atomic64(op, ord)?
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect()),
    }
}

// ============================================================================
// Live Linux `SYS_futex` (202 on x86-64) Direct Syscall Primitive
// ============================================================================

pub const FUTEX_WAIT_PRIVATE: usize = 128;
pub const FUTEX_WAKE_PRIVATE: usize = 129;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline(always)]
pub unsafe fn raw_sys_futex(
    uaddr: *const AtomicU32,
    futex_op: usize,
    val: u32,
    timeout_ptr: usize,
) -> isize {
    let ret: isize;
    core::arch::asm!(
        "syscall",
        inlateout("rax") 202isize => ret, // SYS_futex
        in("rdi") uaddr as usize,
        in("rsi") futex_op,
        in("rdx") val as usize,
        in("r10") timeout_ptr,
        in("r8") 0usize,
        in("r9") 0usize,
        out("rcx") _,
        out("r11") _,
        options(nostack)
    );
    ret
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub unsafe fn raw_sys_futex(_: *const AtomicU32, _: usize, _: u32, _: usize) -> isize {
    -38
}

/// Live 4-thread hardware atomic CAS/FetchAdd + `SYS_futex` wait/wake stress oracle.
pub fn run_live_atomics_and_futex_stress(iters_per_thread: u64) -> Result<(u64, usize), String> {
    let threads = 4usize;
    let fetch_counter = Arc::new(AtomicU64::new(0));
    let cas_counter = Arc::new(AtomicU64::new(0));
    let futex_word = Arc::new(AtomicU32::new(0));

    // 1. Live `SYS_futex` cross-thread wake/wait handshake (zero libc, raw Linux syscall #202)
    let fw_child = Arc::clone(&futex_word);
    let waiter = thread::spawn(move || -> Result<(), String> {
        while fw_child.load(Ordering::Acquire) == 0 {
            let rc = unsafe { raw_sys_futex(&*fw_child, FUTEX_WAIT_PRIVATE, 0, 0) };
            // 0 = woken, -11 = EAGAIN (value already changed before kernel sleep), -4 = EINTR
            if rc != 0 && rc != -11 && rc != -4 {
                return Err(format!("SYS_futex WAIT failed with rc={}", rc));
            }
        }
        Ok(())
    });

    // Publish state = 1 with Release semantics and wake waiter via SYS_futex(FUTEX_WAKE_PRIVATE)
    futex_word.store(1, Ordering::Release);
    let mut wakes = 0usize;
    for _ in 0..1000 {
        let rc = unsafe { raw_sys_futex(&*futex_word, FUTEX_WAKE_PRIVATE, 1, 0) };
        if rc < 0 {
            return Err(format!("SYS_futex WAKE failed with rc={}", rc));
        }
        wakes += rc as usize;
        if waiter.is_finished() {
            break;
        }
        thread::yield_now();
    }
    waiter.join().map_err(|_| "futex waiter panicked")??;

    // 2. 4-thread contended FetchAdd + CAS SeqCst/AcqRel conservation check
    let mut handles = Vec::with_capacity(threads);
    for _ in 0..threads {
        let fc = Arc::clone(&fetch_counter);
        let cc = Arc::clone(&cas_counter);
        handles.push(thread::spawn(move || {
            for _ in 0..iters_per_thread {
                fc.fetch_add(1, Ordering::AcqRel);
                let mut cur = cc.load(Ordering::Acquire);
                loop {
                    match cc.compare_exchange_weak(
                        cur,
                        cur + 1,
                        Ordering::SeqCst,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => break,
                        Err(actual) => cur = actual,
                    }
                }
            }
        }));
    }
    for h in handles {
        h.join().map_err(|_| "atomic worker panicked")?;
    }

    let expected = (threads as u64) * iters_per_thread;
    let got_fetch = fetch_counter.load(Ordering::SeqCst);
    let got_cas = cas_counter.load(Ordering::SeqCst);
    if got_fetch != expected || got_cas != expected {
        return Err(format!(
            "atomic conservation violation: expected={} fetch={} cas={}",
            expected, got_fetch, got_cas
        ));
    }
    Ok((expected, wakes))
}
