// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-012 / RSN-Z-013: Native AArch64 (ARMv8.1-A LSE) Linux Kernel-Mode Syscall,
//! Slice Pointer, Raw Volatile Memory, Monotonic Clock, Hardware Atomic, and Lexical Arena-Drop Lowering.

use raisin_core::abi_layout::TargetAbi;
use raisin_core::arena_drop::emit_aarch64_munmap_epilogue;
use raisin_core::atomics_rt::{encode_aarch64_lse_atomic64, AtomicOrdering, AtomicRmwOp};
use raisin_core::os_sys::{generic_syscall_arity, syscall_abi_for};
use raisin_core::{OsOp, VReg};

use crate::asm_a64::{A64Asm, SP, X0, X1, X16, X2, X3, X8};
use crate::regalloc_a64::{A64Loc, A64RegAlloc};

fn load_vreg_a64(asm: &mut A64Asm, ra: &A64RegAlloc, save_bytes: u32, vr: VReg, scratch: u8) -> u8 {
    match ra.locs.get(&vr).copied() {
        Some(A64Loc::Gpr(r)) => r,
        Some(A64Loc::Spill(byte_off)) => {
            let off = save_bytes + byte_off as u32;
            if off <= 32760 && off % 8 == 0 {
                asm.ldr_x_uoff(scratch, SP, off);
            } else {
                asm.mov_imm64(X16, off as u64);
                asm.add_x(X16, SP, X16);
                asm.ldr_x_uoff(scratch, X16, 0);
            }
            scratch
        }
        _ => {
            asm.movz_x(scratch, 0, 0);
            scratch
        }
    }
}

fn store_vreg_a64(asm: &mut A64Asm, ra: &A64RegAlloc, save_bytes: u32, vr: VReg, src: u8) {
    match ra.locs.get(&vr).copied() {
        Some(A64Loc::Gpr(r)) => asm.mov_rr(r, src),
        Some(A64Loc::Spill(byte_off)) => {
            let off = save_bytes + byte_off as u32;
            if off <= 32760 && off % 8 == 0 {
                asm.str_x_uoff(src, SP, off);
            } else {
                asm.mov_imm64(X16, off as u64);
                asm.add_x(X16, SP, X16);
                asm.str_x_uoff(src, X16, 0);
            }
        }
        _ => {}
    }
}

/// Stage up to 7 VReg arguments via 64B stack scratch so target register moves cannot clobber each other.
fn stage_a64_args(
    asm: &mut A64Asm,
    ra: &A64RegAlloc,
    save_bytes: u32,
    args: &[VReg],
    targets: &[u8],
) -> Result<(), String> {
    if args.len() > targets.len() || args.len() > 8 {
        return Err(format!("a64 sys_lower: invalid staged arg count {}", args.len()));
    }
    if args.is_empty() {
        return Ok(());
    }
    // Load each arg BEFORE adjusting SP so spill offsets relative to SP remain valid!
    asm.sub_imm_x(SP, SP, 64);
    for (i, &vr) in args.iter().enumerate() {
        let r = load_vreg_a64(asm, ra, save_bytes + 64, vr, X16);
        asm.str_x_uoff(r, SP, (i as u32) * 8);
    }
    for (i, &treg) in targets.iter().take(args.len()).enumerate() {
        asm.ldr_x_uoff(treg, SP, (i as u32) * 8);
    }
    asm.add_imm_x(SP, SP, 64);
    Ok(())
}

/// Emit 16-bit unsigned load `ldrh wt, [xn, #0]` (`0x7940_0000`).
#[inline]
pub fn emit_ldrh_u0(asm: &mut A64Asm, rt: u8, rn: u8) {
    asm.emit(0x7940_0000 | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
}

/// Emit 16-bit store `strh wt, [xn, #0]` (`0x7900_0000`).
#[inline]
pub fn emit_strh_u0(asm: &mut A64Asm, rt: u8, rn: u8) {
    asm.emit(0x7900_0000 | ((rn as u32 & 31) << 5) | (rt as u32 & 31));
}

/// Lowers RSN-Z-012 / RSN-Z-013 `OsOp` intrinsics into native AArch64 (`SVC #0` / ARMv8.1 LSE) machine code.
pub fn emit_a64_sys_os_call(
    asm: &mut A64Asm,
    ra: &A64RegAlloc,
    save_bytes: u32,
    op: OsOp,
    args: &[VReg],
    dst: Option<VReg>,
) -> Result<(), String> {
    let abi = syscall_abi_for(TargetAbi::AArch64Aapcs64);
    const SYSCALL_REGS: [u8; 7] = [X8, X0, X1, X2, X3, 4, 5];

    if let Some(nargs) = generic_syscall_arity(op) {
        let expected = 1 + nargs;
        if args.len() != expected {
            return Err(format!("a64 sys_lower: {:?} expects {} args, got {}", op, expected, args.len()));
        }
        stage_a64_args(asm, ra, save_bytes, args, &SYSCALL_REGS[..expected])?;
        asm.svc(0);
        if let Some(dv) = dst {
            store_vreg_a64(asm, ra, save_bytes, dv, X0);
        }
        return Ok(());
    }

    match op {
        OsOp::SlicePtr | OsOp::MutSlicePtr | OsOp::AddrOf | OsOp::SliceLen => {
            let r = load_vreg_a64(asm, ra, save_bytes, args[0], X0);
            if r != X0 {
                asm.mov_rr(X0, r);
            }
            if let Some(dv) = dst {
                store_vreg_a64(asm, ra, save_bytes, dv, X0);
            }
        }
        OsOp::MmapFd => {
            stage_a64_args(asm, ra, save_bytes, args, &[X0, X1, X2, X3, 4, 5])?;
            asm.mov_imm64(X8, abi.sys_mmap);
            asm.svc(0);
            if let Some(dv) = dst {
                store_vreg_a64(asm, ra, save_bytes, dv, X0);
            }
        }
        OsOp::MunmapRaw | OsOp::MunmapSlice => {
            if args.len() >= 2 {
                stage_a64_args(asm, ra, save_bytes, &args[..2], &[X0, X1])?;
            } else {
                let r = load_vreg_a64(asm, ra, save_bytes, args[0], X0);
                if r != X0 { asm.mov_rr(X0, r); }
                asm.mov_imm64(X1, 4096);
            }
            asm.mov_imm64(X8, abi.sys_munmap);
            asm.svc(0);
            if let Some(dv) = dst {
                store_vreg_a64(asm, ra, save_bytes, dv, X0);
            }
        }
        OsOp::MemLoadU8 | OsOp::MemLoadU16 | OsOp::MemLoadU32 | OsOp::MemLoadU64 => {
            let r = load_vreg_a64(asm, ra, save_bytes, args[0], X0);
            if r != X0 { asm.mov_rr(X0, r); }
            match op {
                OsOp::MemLoadU8 => asm.ldrb_uoff(X0, X0, 0),
                OsOp::MemLoadU16 => emit_ldrh_u0(asm, X0, X0),
                OsOp::MemLoadU32 => asm.ldr_w_uoff(X0, X0, 0),
                OsOp::MemLoadU64 => asm.ldr_x_uoff(X0, X0, 0),
                _ => unreachable!(),
            }
            if let Some(dv) = dst {
                store_vreg_a64(asm, ra, save_bytes, dv, X0);
            }
        }
        OsOp::MemStoreU8 | OsOp::MemStoreU16 | OsOp::MemStoreU32 | OsOp::MemStoreU64 => {
            stage_a64_args(asm, ra, save_bytes, args, &[X0, X1])?;
            match op {
                OsOp::MemStoreU8 => asm.strb_uoff(X1, X0, 0),
                OsOp::MemStoreU16 => emit_strh_u0(asm, X1, X0),
                OsOp::MemStoreU32 => asm.str_w_uoff(X1, X0, 0),
                OsOp::MemStoreU64 => asm.str_x_uoff(X1, X0, 0),
                _ => unreachable!(),
            }
        }
        OsOp::ClockNs => {
            asm.sub_imm_x(SP, SP, 16);
            asm.movz_x(X0, 1, 0); // CLOCK_MONOTONIC
            asm.add_imm_x(X1, SP, 0);
            asm.mov_imm64(X8, abi.sys_clock_gettime);
            asm.svc(0);
            asm.ldr_x_uoff(X0, SP, 0);
            asm.ldr_x_uoff(X2, SP, 8);
            asm.mov_imm64(X3, 1_000_000_000);
            asm.mul_x(X0, X0, X3);
            asm.add_x(X0, X0, X2);
            asm.add_imm_x(SP, SP, 16);
            if let Some(dv) = dst {
                store_vreg_a64(asm, ra, save_bytes, dv, X0);
            }
        }
        OsOp::AtomicLoadI64 => {
            stage_a64_args(asm, ra, save_bytes, args, &[X0])?;
            for w in encode_aarch64_lse_atomic64(AtomicRmwOp::Load, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            if let Some(dv) = dst { store_vreg_a64(asm, ra, save_bytes, dv, X0); }
        }
        OsOp::AtomicStoreI64 => {
            stage_a64_args(asm, ra, save_bytes, args, &[X0, X1])?;
            for w in encode_aarch64_lse_atomic64(AtomicRmwOp::Store, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
        }
        OsOp::AtomicAddI64 => {
            stage_a64_args(asm, ra, save_bytes, args, &[X0, X1])?;
            for w in encode_aarch64_lse_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            if let Some(dv) = dst { store_vreg_a64(asm, ra, save_bytes, dv, X0); }
        }
        OsOp::AtomicCasI64 => {
            // encode_aarch64_lse_atomic64(Cas): addr in x0, desired in x1, expected in x2 -> prev in x2
            stage_a64_args(asm, ra, save_bytes, args, &[X0, X2, X1])?;
            for w in encode_aarch64_lse_atomic64(AtomicRmwOp::Cas, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
            asm.mov_rr(X0, X2);
            if let Some(dv) = dst { store_vreg_a64(asm, ra, save_bytes, dv, X0); }
        }
        OsOp::AtomicFence => {
            for w in encode_aarch64_lse_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst)? {
                asm.emit(w);
            }
        }
        OsOp::ArenaDrop => {
            for w in emit_aarch64_munmap_epilogue(-32)? {
                asm.emit(w);
            }
        }
        other => return Err(format!("a64 sys_lower: unhandled OsOp {:?}", other)),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::compile_rsn_source_aarch64;
    use raisin_prove_opt::OptLevel;

    #[test]
    fn rsn_z_012_a64_syscall_mem_atomic_and_arena_drop_encoding() {
        let src = r#"
module a64_sys;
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
        let compiled = compile_rsn_source_aarch64(src, "a64_sys.rsn", OptLevel::O2)
            .expect("compile AArch64 sys intrinsics");
        let words: Vec<u32> = compiled.code
            .chunks_exact(4)
            .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
            .collect();
        // Verify SVC #0 (0xD400_0001), LDRH (0x7940_0000), STRH (0x7900_0001), DMB ISH (0xD503_3BBF)
        assert!(words.contains(&0xD400_0001), "missing SVC #0");
        assert!(words.contains(&0x7940_0000), "missing LDRH");
        assert!(words.contains(&0x7900_0001), "missing STRH");
        assert!(words.contains(&0xD503_3BBF), "missing DMB ISH");
    }
}
