// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Target ABI definitions for x86-64 SysV, AArch64 AAPCS64, and RISC-V 64 psABI (RSN-Z-003).

use crate::types_sys::scalar::SysScalar;

/// Supported 64-bit Linux ABI targets for exact kernel-UAPI & C-FFI struct layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TargetAbi {
    X86_64SysV,
    AArch64Aapcs64,
    RiscV64PsAbi,
}

impl TargetAbi {
    pub const ALL: [Self; 3] = [Self::X86_64SysV, Self::AArch64Aapcs64, Self::RiscV64PsAbi];

    pub const fn name(self) -> &'static str {
        match self {
            Self::X86_64SysV => "x86_64-linux-sysv",
            Self::AArch64Aapcs64 => "aarch64-linux-aapcs64",
            Self::RiscV64PsAbi => "riscv64-linux-psabi",
        }
    }

    pub const fn gcc_command(self) -> &'static str {
        match self {
            Self::X86_64SysV => "gcc",
            Self::AArch64Aapcs64 => "aarch64-linux-gnu-gcc",
            Self::RiscV64PsAbi => "riscv64-linux-gnu-gcc",
        }
    }

    pub const fn pointer_size(self) -> u64 {
        8
    }

    pub const fn pointer_align(self) -> u64 {
        8
    }

    /// True if Linux kernel `EPOLL_PACKED` packs `struct epoll_event` to 1-byte alignment.
    pub const fn epoll_is_packed(self) -> bool {
        matches!(self, Self::X86_64SysV)
    }

    pub const fn scalar_size(self, s: SysScalar) -> u64 {
        s.byte_size()
    }

    pub const fn scalar_align(self, s: SysScalar) -> u64 {
        s.natural_align()
    }

    /// Number of integer argument registers (`rdi..r9` = 6, `x0..x7` = 8, `a0..a7` = 8).
    pub const fn int_arg_regs(self) -> u32 {
        match self {
            Self::X86_64SysV => 6,
            Self::AArch64Aapcs64 | Self::RiscV64PsAbi => 8,
        }
    }

    /// Maximum aggregate byte size passed directly in GPRs before indirect/stack spill.
    pub const fn direct_agg_max_bytes(self) -> u64 {
        16
    }

    /// Linux kernel `SYS_munmap` syscall number on this target ABI.
    pub const fn sys_munmap_nr(self) -> u64 {
        match self {
            Self::X86_64SysV => 11,
            Self::AArch64Aapcs64 | Self::RiscV64PsAbi => 215,
        }
    }

    /// Linux kernel `SYS_mmap` syscall number on this target ABI.
    pub const fn sys_mmap_nr(self) -> u64 {
        match self {
            Self::X86_64SysV => 9,
            Self::AArch64Aapcs64 | Self::RiscV64PsAbi => 222,
        }
    }
}

/// High-level ABI parameter/return passing classification across the 3 ISAs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbiPassClass {
    /// Passed directly in 1 or 2 general-purpose registers (<= 16 bytes).
    DirectGpr { regs: u8 },
    /// Passed in 1 or 2 floating-point/SIMD registers (or HFA on AAPCS64).
    DirectFp { regs: u8 },
    /// Passed indirectly via stack or hidden `sret`/`x8` pointer (> 16 bytes or over-aligned).
    IndirectMemory { size: u64, align: u64 },
}

pub fn classify_aggregate_pass(target: TargetAbi, size: u64, align: u64, all_f32: bool, field_count: usize) -> AbiPassClass {
    if target == TargetAbi::AArch64Aapcs64 && all_f32 && (1..=4).contains(&field_count) && size == (field_count as u64) * 4 {
        return AbiPassClass::DirectFp { regs: field_count as u8 };
    }
    if size <= target.direct_agg_max_bytes() && align <= 16 {
        let regs = if size <= 8 { 1 } else { 2 };
        AbiPassClass::DirectGpr { regs }
    } else {
        AbiPassClass::IndirectMemory { size, align }
    }
}
