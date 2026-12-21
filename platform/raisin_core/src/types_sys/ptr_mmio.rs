// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raw pointers (`RawPtr<T>`, `RawPtrMut<T>`) and hardware volatile MMIO pointers (`MmioPtr<T>`)
//! enforcing strict alignment, non-elision, non-reordering, and effect discipline (RSN-Z-002).

use crate::ast::EffectKind;
use crate::diag::{Diagnostic, Span};
use crate::types_sys::compound::SysType;
use crate::types_sys::scalar::SysScalar;
use std::collections::BTreeMap;

/// Mutability qualifier for raw pointer types.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PtrMut {
    Const,
    Mut,
}

/// Hardware bus transaction width for `MmioPtr<T>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MmioWidth {
    B8 = 1,
    B16 = 2,
    B32 = 4,
    B64 = 8,
}

impl MmioWidth {
    pub const fn bytes(self) -> u64 {
        self as u64
    }

    pub fn from_scalar(s: SysScalar) -> Option<Self> {
        match s {
            SysScalar::I8 | SysScalar::U8 | SysScalar::Bool => Some(Self::B8),
            SysScalar::I16 | SysScalar::U16 => Some(Self::B16),
            SysScalar::I32 | SysScalar::U32 | SysScalar::F32 => Some(Self::B32),
            SysScalar::I64 | SysScalar::U64 | SysScalar::ISize | SysScalar::USize | SysScalar::F64 => {
                Some(Self::B64)
            }
            SysScalar::Void | SysScalar::I128 | SysScalar::U128 => None,
        }
    }
}

/// Untracked raw pointer (`RawPtr<T>` / `RawPtrMut<T>`) for kernel UAPI buffers & DMA descriptors.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RawPtrType {
    pub pointee: Box<SysType>,
    pub mutability: PtrMut,
    pub addr_space: u16,
}

impl RawPtrType {
    pub fn new(pointee: SysType, mutability: PtrMut) -> Self {
        Self {
            pointee: Box::new(pointee),
            mutability,
            addr_space: 0,
        }
    }

    pub const fn byte_size() -> u64 {
        8
    }

    pub const fn natural_align() -> u64 {
        8
    }
}

/// Volatile hardware MMIO pointer (`MmioPtr<T>`):
/// - Strictly volatile (forbids CSE, DSE, LICM, and load/store coalescing).
/// - Naturally aligned to hardware bus width (`addr % width == 0`).
/// - Requires `effect(io)` or `effect(mem)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MmioPtrType {
    pub pointee: SysScalar,
    pub width: MmioWidth,
    pub align_bytes: u32,
}

impl MmioPtrType {
    pub fn try_new(pointee: &SysType, span: Span) -> Result<Self, Diagnostic> {
        let SysType::Scalar(sc) = pointee else {
            return Err(Diagnostic::err(
                "E_MMIO_INVALID_POINTEE",
                format!(
                    "MmioPtr<T> requires a 1/2/4/8-byte scalar register type, got {:?}",
                    pointee
                ),
                span,
            ));
        };
        let Some(width) = MmioWidth::from_scalar(*sc) else {
            return Err(Diagnostic::err(
                "E_MMIO_INVALID_WIDTH",
                format!(
                    "MmioPtr<{}> is illegal: hardware MMIO bus width must be 8, 16, 32, or 64 bits",
                    sc.canonical_name()
                ),
                span,
            ));
        };
        Ok(Self {
            pointee: *sc,
            width,
            align_bytes: width.bytes() as u32,
        })
    }

    pub const fn is_volatile(&self) -> bool {
        true
    }

    pub const fn forbids_cse(&self) -> bool {
        true
    }

    pub const fn forbids_dse(&self) -> bool {
        true
    }

    pub const fn forbids_licm(&self) -> bool {
        true
    }
}

/// Static effect discipline check for raw/MMIO operations.
pub fn check_mmio_effect(effect: EffectKind, span: Span) -> Result<(), Diagnostic> {
    match effect {
        EffectKind::Io | EffectKind::Mem => Ok(()),
        EffectKind::Pure => Err(Diagnostic::err(
            "E_MMIO_IN_PURE",
            "volatile MmioPtr<T> access is forbidden inside effect(pure) function (requires effect(io) or effect(mem))",
            span,
        )),
    }
}

/// Static mutability check for writes through `RawPtr<T>`.
pub fn check_raw_ptr_write(ptr: &RawPtrType, span: Span) -> Result<(), Diagnostic> {
    if ptr.mutability != PtrMut::Mut {
        return Err(Diagnostic::err(
            "E_RAWPTR_IMMUT_WRITE",
            "cannot write through immutable RawPtr<T> (requires RawPtrMut<T>)",
            span,
        ));
    }
    Ok(())
}

/// Barrier mode emitted alongside hardware MMIO operations across x86-64/AArch64/RV64.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MmioBarrier {
    None,
    /// AArch64 `dsb ld` / RV64 `fence i,r` / x86 compiler barrier
    ReadBarrier,
    /// AArch64 `dsb st` / RV64 `fence w,o` / x86 `sfence`
    WriteBarrier,
    /// AArch64 `dsb sy` / RV64 `fence iorw,iorw` / x86 `mfence`
    FullDeviceSync,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MmioAccessKind {
    Read,
    Write,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MmioTraceEntry {
    pub seq: u64,
    pub addr: u64,
    pub width: MmioWidth,
    pub kind: MmioAccessKind,
    pub value: u64,
    pub barrier: MmioBarrier,
}

/// Deterministic hardware MMIO register-bank model for RefEval & volatile non-elision verification.
#[derive(Debug, Default, Clone)]
pub struct MmioBusModel {
    regs: BTreeMap<u64, u64>,
    read_side_effect_inc: BTreeMap<u64, u64>,
    trace: Vec<MmioTraceEntry>,
    next_seq: u64,
}

impl MmioBusModel {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn map_register(&mut self, addr: u64, initial_val: u64) {
        self.regs.insert(addr, initial_val);
    }

    /// Configures a hardware status/FIFO register whose value increments by `delta` on every read
    /// (models hardware FIFO/counter registers where CSE would return a wrong answer!).
    pub fn set_read_increment(&mut self, addr: u64, delta: u64) {
        self.read_side_effect_inc.insert(addr, delta);
    }

    pub fn volatile_read(
        &mut self,
        addr: u64,
        width: MmioWidth,
        barrier: MmioBarrier,
    ) -> Result<u64, String> {
        let align = width.bytes();
        if addr == 0 {
            return Err("E_MMIO_NULL_DEREF: null MMIO register address".to_string());
        }
        if addr % align != 0 {
            return Err(format!(
                "E_MMIO_UNALIGNED: MMIO read at 0x{:x} not aligned to {} bytes",
                addr, align
            ));
        }
        let mask = width_mask(width);
        let cur = self.regs.get(&addr).copied().unwrap_or(0) & mask;
        if let Some(&delta) = self.read_side_effect_inc.get(&addr) {
            self.regs.insert(addr, cur.wrapping_add(delta) & mask);
        }
        let seq = self.next_seq;
        self.next_seq += 1;
        self.trace.push(MmioTraceEntry {
            seq,
            addr,
            width,
            kind: MmioAccessKind::Read,
            value: cur,
            barrier,
        });
        Ok(cur)
    }

    pub fn volatile_write(
        &mut self,
        addr: u64,
        width: MmioWidth,
        val: u64,
        barrier: MmioBarrier,
    ) -> Result<(), String> {
        let align = width.bytes();
        if addr == 0 {
            return Err("E_MMIO_NULL_DEREF: null MMIO register address".to_string());
        }
        if addr % align != 0 {
            return Err(format!(
                "E_MMIO_UNALIGNED: MMIO write at 0x{:x} not aligned to {} bytes",
                addr, align
            ));
        }
        let masked = val & width_mask(width);
        self.regs.insert(addr, masked);
        let seq = self.next_seq;
        self.next_seq += 1;
        self.trace.push(MmioTraceEntry {
            seq,
            addr,
            width,
            kind: MmioAccessKind::Write,
            value: masked,
            barrier,
        });
        Ok(())
    }

    pub fn trace(&self) -> &[MmioTraceEntry] {
        &self.trace
    }
}

fn width_mask(w: MmioWidth) -> u64 {
    match w {
        MmioWidth::B8 => 0xFF,
        MmioWidth::B16 => 0xFFFF,
        MmioWidth::B32 => 0xFFFF_FFFF,
        MmioWidth::B64 => u64::MAX,
    }
}
