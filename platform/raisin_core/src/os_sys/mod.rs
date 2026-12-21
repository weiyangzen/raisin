// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-012: Linux Ring-0 Generic Syscall, Slice Pointer, Raw Memory, Timing,
//! and Hardware Atomic Intrinsic Specifications across x86-64, AArch64, and RV64.

use crate::abi_layout::target_abi::TargetAbi;
use crate::ast::EffectKind;
use crate::mir::OsOp;

/// Linux kernel syscall ABI register layout for a target architecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SyscallAbiSpec {
    pub target: TargetAbi,
    pub nr_reg: &'static str,
    pub arg_regs: [&'static str; 6],
    pub ret_reg: &'static str,
    pub trap_mnemonic: &'static str,
    pub sys_read: u64,
    pub sys_write: u64,
    pub sys_close: u64,
    pub sys_mmap: u64,
    pub sys_munmap: u64,
    pub sys_nanosleep: u64,
    pub sys_getpid: u64,
    pub sys_clock_gettime: u64,
    pub sys_exit_group: u64,
}

pub const X86_64_SYSCALL_ABI: SyscallAbiSpec = SyscallAbiSpec {
    target: TargetAbi::X86_64SysV,
    nr_reg: "rax",
    arg_regs: ["rdi", "rsi", "rdx", "r10", "r8", "r9"],
    ret_reg: "rax",
    trap_mnemonic: "syscall",
    sys_read: 0,
    sys_write: 1,
    sys_close: 3,
    sys_mmap: 9,
    sys_munmap: 11,
    sys_nanosleep: 35,
    sys_getpid: 39,
    sys_clock_gettime: 228,
    sys_exit_group: 231,
};

pub const AARCH64_SYSCALL_ABI: SyscallAbiSpec = SyscallAbiSpec {
    target: TargetAbi::AArch64Aapcs64,
    nr_reg: "x8",
    arg_regs: ["x0", "x1", "x2", "x3", "x4", "x5"],
    ret_reg: "x0",
    trap_mnemonic: "svc #0",
    sys_read: 63,
    sys_write: 64,
    sys_close: 57,
    sys_mmap: 222,
    sys_munmap: 215,
    sys_nanosleep: 101,
    sys_getpid: 172,
    sys_clock_gettime: 113,
    sys_exit_group: 94,
};

pub const RV64_SYSCALL_ABI: SyscallAbiSpec = SyscallAbiSpec {
    target: TargetAbi::RiscV64PsAbi,
    nr_reg: "a7",
    arg_regs: ["a0", "a1", "a2", "a3", "a4", "a5"],
    ret_reg: "a0",
    trap_mnemonic: "ecall",
    sys_read: 63,
    sys_write: 64,
    sys_close: 57,
    sys_mmap: 222,
    sys_munmap: 215,
    sys_nanosleep: 101,
    sys_getpid: 172,
    sys_clock_gettime: 113,
    sys_exit_group: 94,
};

/// Returns the canonical Linux syscall ABI specification for `target`.
#[inline]
pub const fn syscall_abi_for(target: TargetAbi) -> &'static SyscallAbiSpec {
    match target {
        TargetAbi::X86_64SysV => &X86_64_SYSCALL_ABI,
        TargetAbi::AArch64Aapcs64 => &AARCH64_SYSCALL_ABI,
        TargetAbi::RiscV64PsAbi => &RV64_SYSCALL_ABI,
    }
}

/// Raw memory width for volatile/unaligned `os::mem_load_*` and `os::mem_store_*` intrinsics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RawMemWidth {
    U8,
    U16,
    U32,
    U64,
}

impl RawMemWidth {
    #[inline]
    pub const fn bytes(self) -> u32 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// Minimum Raisin effect level required to invoke an `OsOp` intrinsic.
/// - `Pure`: `SliceLen`, lexical `ArenaDrop` (allowed inside `effect(pure)` functions).
/// - `Mem`: raw pointer extraction, volatile memory load/store, hardware atomics
///   (allowed inside `effect(mem)` / `@realtime` functions and `effect(io)`).
/// - `Io`: direct kernel syscalls (`syscall0..6`, `mmap_fd`, `munmap_raw`, timing, stdio, files).
#[inline]
pub const fn op_required_effect(op: OsOp) -> EffectKind {
    match op {
        OsOp::SliceLen | OsOp::ArenaDrop => EffectKind::Pure,
        OsOp::SlicePtr
        | OsOp::MutSlicePtr
        | OsOp::AddrOf
        | OsOp::MemLoadU8
        | OsOp::MemLoadU16
        | OsOp::MemLoadU32
        | OsOp::MemLoadU64
        | OsOp::MemStoreU8
        | OsOp::MemStoreU16
        | OsOp::MemStoreU32
        | OsOp::MemStoreU64
        | OsOp::AtomicLoadI64
        | OsOp::AtomicStoreI64
        | OsOp::AtomicAddI64
        | OsOp::AtomicCasI64
        | OsOp::AtomicFence => EffectKind::Mem,
        OsOp::ArgCount
        | OsOp::ArgLen
        | OsOp::ArgCopy
        | OsOp::ReadFile
        | OsOp::WriteFile
        | OsOp::StdoutWrite
        | OsOp::StderrWrite
        | OsOp::Exit
        | OsOp::MonotonicMs
        | OsOp::SleepMs
        | OsOp::ClockNs
        | OsOp::StdinReadTimeout
        | OsOp::StdinRaw
        | OsOp::Syscall0
        | OsOp::Syscall1
        | OsOp::Syscall2
        | OsOp::Syscall3
        | OsOp::Syscall4
        | OsOp::Syscall5
        | OsOp::Syscall6
        | OsOp::MmapFd
        | OsOp::MunmapRaw
        | OsOp::MunmapSlice => EffectKind::Io,
    }
}

/// Returns the number of user arguments `(excluding nr)` for `OsOp::Syscall0..6`.
#[inline]
pub const fn generic_syscall_arity(op: OsOp) -> Option<usize> {
    match op {
        OsOp::Syscall0 => Some(0),
        OsOp::Syscall1 => Some(1),
        OsOp::Syscall2 => Some(2),
        OsOp::Syscall3 => Some(3),
        OsOp::Syscall4 => Some(4),
        OsOp::Syscall5 => Some(5),
        OsOp::Syscall6 => Some(6),
        _ => None,
    }
}

/// Maps `os::syscall0..6` callee names to `(OsOp, arg_count_excluding_nr)`.
pub fn match_generic_syscall_callee(callee: &str) -> Option<(OsOp, usize)> {
    match callee {
        "os::syscall0" => Some((OsOp::Syscall0, 0)),
        "os::syscall1" => Some((OsOp::Syscall1, 1)),
        "os::syscall2" => Some((OsOp::Syscall2, 2)),
        "os::syscall3" => Some((OsOp::Syscall3, 3)),
        "os::syscall4" => Some((OsOp::Syscall4, 4)),
        "os::syscall5" => Some((OsOp::Syscall5, 5)),
        "os::syscall6" => Some((OsOp::Syscall6, 6)),
        _ => None,
    }
}

/// Maps `os::mem_load_u{8,16,32,64}` callee names to `(OsOp, RawMemWidth)`.
pub fn match_mem_load_callee(callee: &str) -> Option<(OsOp, RawMemWidth)> {
    match callee {
        "os::mem_load_u8" => Some((OsOp::MemLoadU8, RawMemWidth::U8)),
        "os::mem_load_u16" => Some((OsOp::MemLoadU16, RawMemWidth::U16)),
        "os::mem_load_u32" => Some((OsOp::MemLoadU32, RawMemWidth::U32)),
        "os::mem_load_u64" => Some((OsOp::MemLoadU64, RawMemWidth::U64)),
        _ => None,
    }
}

/// Maps `os::mem_store_u{8,16,32,64}` callee names to `(OsOp, RawMemWidth)`.
pub fn match_mem_store_callee(callee: &str) -> Option<(OsOp, RawMemWidth)> {
    match callee {
        "os::mem_store_u8" => Some((OsOp::MemStoreU8, RawMemWidth::U8)),
        "os::mem_store_u16" => Some((OsOp::MemStoreU16, RawMemWidth::U16)),
        "os::mem_store_u32" => Some((OsOp::MemStoreU32, RawMemWidth::U32)),
        "os::mem_store_u64" => Some((OsOp::MemStoreU64, RawMemWidth::U64)),
        _ => None,
    }
}

/// True iff `op` is lowered by the Ring-0 `sys_lower` backend module rather than legacy stdio/file ops.
#[inline]
pub const fn is_sys_lower_op(op: OsOp) -> bool {
    matches!(
        op,
        OsOp::Syscall0
            | OsOp::Syscall1
            | OsOp::Syscall2
            | OsOp::Syscall3
            | OsOp::Syscall4
            | OsOp::Syscall5
            | OsOp::Syscall6
            | OsOp::SlicePtr
            | OsOp::MutSlicePtr
            | OsOp::SliceLen
            | OsOp::AddrOf
            | OsOp::MmapFd
            | OsOp::MunmapRaw
            | OsOp::MunmapSlice
            | OsOp::MemLoadU8
            | OsOp::MemLoadU16
            | OsOp::MemLoadU32
            | OsOp::MemLoadU64
            | OsOp::MemStoreU8
            | OsOp::MemStoreU16
            | OsOp::MemStoreU32
            | OsOp::MemStoreU64
            | OsOp::ClockNs
            | OsOp::AtomicLoadI64
            | OsOp::AtomicStoreI64
            | OsOp::AtomicAddI64
            | OsOp::AtomicCasI64
            | OsOp::AtomicFence
            | OsOp::ArenaDrop
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rsn_z_012_syscall_abi_tables_and_effects() {
        let x86 = syscall_abi_for(TargetAbi::X86_64SysV);
        assert_eq!(x86.nr_reg, "rax");
        assert_eq!(x86.arg_regs, ["rdi", "rsi", "rdx", "r10", "r8", "r9"]);
        assert_eq!(x86.sys_mmap, 9);
        assert_eq!(x86.sys_munmap, 11);
        assert_eq!(x86.sys_nanosleep, 35);
        assert_eq!(x86.sys_getpid, 39);
        assert_eq!(x86.sys_clock_gettime, 228);

        let a64 = syscall_abi_for(TargetAbi::AArch64Aapcs64);
        assert_eq!(a64.nr_reg, "x8");
        assert_eq!(a64.arg_regs, ["x0", "x1", "x2", "x3", "x4", "x5"]);
        assert_eq!(a64.sys_mmap, 222);
        assert_eq!(a64.sys_munmap, 215);

        let rv64 = syscall_abi_for(TargetAbi::RiscV64PsAbi);
        assert_eq!(rv64.nr_reg, "a7");
        assert_eq!(rv64.arg_regs, ["a0", "a1", "a2", "a3", "a4", "a5"]);
        assert_eq!(rv64.sys_mmap, 222);
        assert_eq!(rv64.sys_munmap, 215);

        assert_eq!(op_required_effect(OsOp::Syscall0), EffectKind::Io);
        assert_eq!(op_required_effect(OsOp::MmapFd), EffectKind::Io);
        assert_eq!(op_required_effect(OsOp::MemLoadU32), EffectKind::Mem);
        assert_eq!(op_required_effect(OsOp::AtomicCasI64), EffectKind::Mem);
        assert_eq!(op_required_effect(OsOp::SlicePtr), EffectKind::Mem);
        assert_eq!(op_required_effect(OsOp::SliceLen), EffectKind::Pure);
        assert_eq!(op_required_effect(OsOp::ArenaDrop), EffectKind::Pure);
    }
}
