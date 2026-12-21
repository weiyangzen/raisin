// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-012 / RSN-Z-013: Native RISC-V 64 (`RV64GC` + `RV64A`) Linux Kernel-Mode Syscall,
//! Slice Pointer, Raw Volatile Memory, Monotonic Clock, Hardware Atomic, and Lexical Arena-Drop Lowering.

use raisin_core::abi_layout::TargetAbi;
use raisin_core::arena_drop::emit_rv64_munmap_epilogue;
use raisin_core::atomics_rt::{encode_rv64a_atomic64, AtomicOrdering, AtomicRmwOp};
use raisin_core::os_sys::{generic_syscall_arity, syscall_abi_for};
use raisin_core::{OsOp, VReg};

use crate::asm_rv64::{Rv64Asm, A0, A1, A2, A3, A4, A5, A7, SP, T0, T1, T2, ZERO};
use crate::regalloc_rv64::{Rv64RegAlloc, RvLoc};

fn load_vreg_rv(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, vr: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&vr).copied() {
        Some(RvLoc::Gpr(r)) => r,
        Some(RvLoc::Spill(byte_off)) => {
            let off = (spill_base + byte_off as u32) as i32;
            if (-2048..=2047).contains(&off) {
                asm.ld(scratch, SP, off);
            } else {
                asm.li64(T2, off as u64);
                asm.add(T2, SP, T2);
                asm.ld(scratch, T2, 0);
            }
            scratch
        }
        _ => {
            asm.addi(scratch, ZERO, 0);
            scratch
        }
    }
}

fn store_vreg_rv(asm: &mut Rv64Asm, ra: &Rv64RegAlloc, spill_base: u32, vr: VReg, src: u8) {
    match ra.locs.get(&vr).copied() {
        Some(RvLoc::Gpr(r)) => asm.mv(r, src),
        Some(RvLoc::Spill(byte_off)) => {
            let off = (spill_base + byte_off as u32) as i32;
            if (-2048..=2047).contains(&off) {
                asm.sd(src, SP, off);
            } else {
                asm.li64(T2, off as u64);
                asm.add(T2, SP, T2);
                asm.sd(src, T2, 0);
            }
        }
        _ => {}
    }
}

/// Stage up to 7 VReg arguments via 64B stack scratch so target register moves never clobber each other.
fn stage_rv_args(
    asm: &mut Rv64Asm,
    ra: &Rv64RegAlloc,
    spill_base: u32,
    args: &[VReg],
    targets: &[u8],
) -> Result<(), String> {
    if args.len() > targets.len() || args.len() > 8 {
        return Err(format!("rv64 sys_lower: invalid staged arg count {}", args.len()));
    }
    if args.is_empty() {
        return Ok(());
    }
    asm.addi(SP, SP, -64);
    for (i, &vr) in args.iter().enumerate() {
        let r = load_vreg_rv(asm, ra, spill_base + 64, vr, T0);
        asm.sd(r, SP, (i as i32) * 8);
    }
    for (i, &treg) in targets.iter().take(args.len()).enumerate() {
        asm.ld(treg, SP, (i as i32) * 8);
    }
    asm.addi(SP, SP, 64);
    Ok(())
}

/// Encode RV64I `lhu rd, 0(rs1)` (funct3=5, opcode=0x03).
#[inline]
pub fn emit_lhu0(asm: &mut Rv64Asm, rd: u8, rs1: u8) {
    asm.emit(((rs1 as u32 & 31) << 15) | (5 << 12) | ((rd as u32 & 31) << 7) | 0x03);
}

/// Encode RV64I `sh rs2, 0(rs1)` (funct3=1, opcode=0x23).
#[inline]
pub fn emit_sh0(asm: &mut Rv64Asm, rs2: u8, rs1: u8) {
    asm.emit(((rs2 as u32 & 31) << 20) | ((rs1 as u32 & 31) << 15) | (1 << 12) | 0x23);
}

/// Lowers RSN-Z-012 / RSN-Z-013 `OsOp` intrinsics into native RV64GC + RV64A machine code.
pub fn emit_rv64_sys_os_call(
    asm: &mut Rv64Asm,
    ra: &Rv64RegAlloc,
    spill_base: u32,
    op: OsOp,
    args: &[VReg],
    dst: Option<VReg>,
) -> Result<(), String> {
    let abi = syscall_abi_for(TargetAbi::RiscV64PsAbi);
    const SYSCALL_REGS: [u8; 7] = [A7, A0, A1, A2, A3, A4, A5];

    if let Some(nargs) = generic_syscall_arity(op) {
        let expected = 1 + nargs;
        if args.len() != expected {
            return Err(format!("rv64 sys_lower: {:?} expects {} args, got {}", op, expected, args.len()));
        }
        stage_rv_args(asm, ra, spill_base, args, &SYSCALL_REGS[..expected])?;
        asm.ecall();
        if let Some(dv) = dst {
            store_vreg_rv(asm, ra, spill_base, dv, A0);
        }
        return Ok(());
    }

    match op {
        OsOp::SlicePtr | OsOp::MutSlicePtr | OsOp::AddrOf | OsOp::SliceLen => {
            let r = load_vreg_rv(asm, ra, spill_base, args[0], A0);
            if r != A0 {
                asm.mv(A0, r);
            }
            if let Some(dv) = dst {
                store_vreg_rv(asm, ra, spill_base, dv, A0);
            }
        }
        OsOp::MmapFd => {
            stage_rv_args(asm, ra, spill_base, args, &[A0, A1, A2, A3, A4, A5])?;
            asm.li64(A7, abi.sys_mmap);
            asm.ecall();
            if let Some(dv) = dst {
                store_vreg_rv(asm, ra, spill_base, dv, A0);
            }
        }
        OsOp::MunmapRaw | OsOp::MunmapSlice => {
            if args.len() >= 2 {
                stage_rv_args(asm, ra, spill_base, &args[..2], &[A0, A1])?;
            } else {
                let r = load_vreg_rv(asm, ra, spill_base, args[0], A0);
                if r != A0 { asm.mv(A0, r); }
                asm.li64(A1, 4096);
            }
            asm.li64(A7, abi.sys_munmap);
            asm.ecall();
            if let Some(dv) = dst {
                store_vreg_rv(asm, ra, spill_base, dv, A0);
            }
        }
        OsOp::MemLoadU8 | OsOp::MemLoadU16 | OsOp::MemLoadU32 | OsOp::MemLoadU64 => {
            let r = load_vreg_rv(asm, ra, spill_base, args[0], A0);
            if r != A0 { asm.mv(A0, r); }
            match op {
                OsOp::MemLoadU8 => asm.lbu(A0, A0, 0),
                OsOp::MemLoadU16 => emit_lhu0(asm, A0, A0),
                OsOp::MemLoadU32 => asm.lwu(A0, A0, 0),
                OsOp::MemLoadU64 => asm.ld(A0, A0, 0),
                _ => unreachable!(),
            }
            if let Some(dv) = dst {
                store_vreg_rv(asm, ra, spill_base, dv, A0);
            }
        }
        OsOp::MemStoreU8 | OsOp::MemStoreU16 | OsOp::MemStoreU32 | OsOp::MemStoreU64 => {
            stage_rv_args(asm, ra, spill_base, args, &[A0, A1])?;
            match op {
                OsOp::MemStoreU8 => asm.sb(A1, A0, 0),
                OsOp::MemStoreU16 => emit_sh0(asm, A1, A0),
                OsOp::MemStoreU32 => asm.sw(A1, A0, 0),
                OsOp::MemStoreU64 => asm.sd(A1, A0, 0),
                _ => unreachable!(),
            }
        }
        OsOp::ClockNs => {
            asm.addi(SP, SP, -16);
            asm.addi(A0, ZERO, 1); // CLOCK_MONOTONIC
            asm.addi(A1, SP, 0);
            asm.li64(A7, abi.sys_clock_gettime);
            asm.ecall();
            asm.ld(A0, SP, 0);
            asm.ld(T1, SP, 8);
            asm.li64(T2, 1_000_000_000);
            asm.mul(A0, A0, T2);
            asm.add(A0, A0, T1);
            asm.addi(SP, SP, 16);
            if let Some(dv) = dst {
                store_vreg_rv(asm, ra, spill_base, dv, A0);
            }
        }
        OsOp::AtomicLoadI64 => {
            stage_rv_args(asm, ra, spill_base, args, &[A0])?;
            for w in encode_rv64a_atomic64(AtomicRmwOp::Load, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            if let Some(dv) = dst { store_vreg_rv(asm, ra, spill_base, dv, A0); }
        }
        OsOp::AtomicStoreI64 => {
            stage_rv_args(asm, ra, spill_base, args, &[A0, A1])?;
            for w in encode_rv64a_atomic64(AtomicRmwOp::Store, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
        }
        OsOp::AtomicAddI64 => {
            stage_rv_args(asm, ra, spill_base, args, &[A0, A1])?;
            for w in encode_rv64a_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            if let Some(dv) = dst { store_vreg_rv(asm, ra, spill_base, dv, A0); }
        }
        OsOp::AtomicCasI64 => {
            // encode_rv64a_atomic64(Cas): addr in a0, desired in a1, expected in a2 -> prev in t0
            stage_rv_args(asm, ra, spill_base, args, &[A0, A2, A1])?;
            for w in encode_rv64a_atomic64(AtomicRmwOp::Cas, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            asm.mv(A0, T0);
            if let Some(dv) = dst { store_vreg_rv(asm, ra, spill_base, dv, A0); }
        }
        OsOp::AtomicFence => {
            for w in encode_rv64a_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
        }
        OsOp::ArenaDrop => {
            for w in emit_rv64_munmap_epilogue(-32)? {
                asm.emit(w);
            }
        }
        other => return Err(format!("rv64 sys_lower: unhandled OsOp {:?}", other)),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_rsn_source_rv64;
    use raisin_prove_opt::OptLevel;

    #[test]
    fn rsn_z_012_rv64_syscall_mem_atomic_and_arena_drop_encoding() {
        let src = r#"
module rv64_sys;
fn probe(addr: i64) -> i64 effect(io) {
    let pid: i64 = os::syscall0(172i64);
    let _p: i64 = os::mmap_fd(0i64, 4096i64, 3i64, 34i64, -1i64, 0i64);
    os::mem_store_u16(addr, 4660i64);
    let v: i64 = os::mem_load_u16(addr);
    let prev: i64 = os::atomic_add_i64(addr, 1i64);
    let _cas: i64 = os::atomic_cas_i64(addr, 1i64, 2i64);
    os::atomic_fence();
    let ns: i64 = os::clock_ns();
    let _u: i64 = os::munmap_raw(_p, 4096i64);
    return pid +% v +% prev +% ns;
}
"#;
        let compiled = compile_rsn_source_rv64(src, "rv64_sys.rsn", OptLevel::O2)
            .expect("compile RV64 sys intrinsics");
        let words: Vec<u32> = compiled.code
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        // Verify ECALL (0x0000_0073), LHU a0,0(a0), SH a1,0(a0), FENCE rw,rw (0x0330_000F)
        assert!(words.contains(&0x0000_0073), "missing ECALL");
        assert!(words.contains(&(((A0 as u32) << 15) | (5 << 12) | ((A0 as u32) << 7) | 0x03)), "missing LHU");
        assert!(words.contains(&(((A1 as u32) << 20) | ((A0 as u32) << 15) | (1 << 12) | 0x23)), "missing SH");
        assert!(words.contains(&0x0330_000F), "missing FENCE rw,rw");
    }
}
