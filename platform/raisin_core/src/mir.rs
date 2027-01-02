// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Typed Auto-SoA FlatSSA-MIR, Provenance/Region tracking, and AST -> MIR Lowering.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use crate::ast::*;
use crate::diag::{Diagnostic, Span};

/// Ring-0 FNV-1a 64-bit hasher for internal compiler tables (zero external crates, ~5x faster than SipHash).
#[derive(Default)]
struct FnvHasher(u64);
impl Hasher for FnvHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = if self.0 == 0 { 0xcbf29ce484222325u64 } else { self.0 };
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3u64);
        }
        self.0 = h;
    }
    #[inline]
    fn finish(&self) -> u64 { self.0 }
}
type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FnvHasher>>;

pub type VReg = u32;
pub type BlockId = u32;
pub type RegionId = u32;

/// Canonical 48-bit x86-64 virtual address length cap (adopted from Cycle 1 63a Grill #3).
pub const MAX_CANONICAL_LEN: u64 = 1u64 << 48;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PrimType {
    U8, I32, U32, I64, U64, F32, F64, Bool, Void,
}

impl PrimType {
    pub fn from_name(s: &str) -> Option<Self> {
        match s {
            "u8" => Some(Self::U8),
            "i32" => Some(Self::I32),
            "u32" => Some(Self::U32),
            "i64" => Some(Self::I64),
            "u64" | "usize" => Some(Self::U64),
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            "bool" => Some(Self::Bool),
            "void" => Some(Self::Void),
            _ => None,
        }
    }
    pub fn byte_size(self) -> u32 {
        match self {
            Self::U8 | Self::Bool => 1,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
            Self::Void => 0,
        }
    }
    pub fn is_int(self) -> bool { matches!(self, Self::U8 | Self::I32 | Self::U32 | Self::I64 | Self::U64) }
    pub fn is_signed(self) -> bool { matches!(self, Self::I32 | Self::I64) }
    pub fn is_float(self) -> bool { matches!(self, Self::F32 | Self::F64) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SimdType {
    pub elem: PrimType,
    pub lanes: u8,
}

impl SimdType {
    pub fn from_alias(name: &str) -> Option<Self> {
        match name {
            "v16f32" => Some(Self { elem: PrimType::F32, lanes: 16 }),
            "v8f64" => Some(Self { elem: PrimType::F64, lanes: 8 }),
            "v16i32" => Some(Self { elem: PrimType::I32, lanes: 16 }),
            "v16u32" => Some(Self { elem: PrimType::U32, lanes: 16 }),
            "v8i64" => Some(Self { elem: PrimType::I64, lanes: 8 }),
            "v8u64" => Some(Self { elem: PrimType::U64, lanes: 8 }),
            "v64u8" => Some(Self { elem: PrimType::U8, lanes: 64 }),
            "v8f32" => Some(Self { elem: PrimType::F32, lanes: 8 }),
            "v4f64" => Some(Self { elem: PrimType::F64, lanes: 4 }),
            "v8i32" => Some(Self { elem: PrimType::I32, lanes: 8 }),
            "v8u32" => Some(Self { elem: PrimType::U32, lanes: 8 }),
            "v4u64" => Some(Self { elem: PrimType::U64, lanes: 4 }),
            "v32u8" => Some(Self { elem: PrimType::U8, lanes: 32 }),
            _ => None,
        }
    }
    pub fn total_bytes(self) -> u32 { self.elem.byte_size() * self.lanes as u32 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Provenance {
    Owned(RegionId),
    ExternMayAlias,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum MirType {
    Prim(PrimType),
    Simd(SimdType),
    Struct(String),
    Enum(String),
    /// Wave-22 (#8): Value-typed packed inline fixed-size array (`1 <= len <= 4096`).
    Array { elem: PrimType, len: u32 },
    Slice { elem: PrimType, region: Option<String>, prov: Provenance },
    MutSlice { elem: PrimType, region: Option<String>, prov: Provenance },
    Table { struct_name: String, region: Option<String>, prov: Provenance },
    Arena(Option<String>),
    /// Wave-22: Lexical read-only mmap extent pool (`inout ExtentPool` only, never stored in structs or returned).
    ExtentPool(Option<String>),
}

impl MirType {
    pub fn is_slice_like(&self) -> bool {
        matches!(self, Self::Slice { .. } | Self::MutSlice { .. })
    }
    pub fn elem_prim(&self) -> Option<PrimType> {
        match self {
            Self::Slice { elem, .. } | Self::MutSlice { elem, .. } | Self::Array { elem, .. } => Some(*elem),
            _ => None,
        }
    }
    pub fn region_name(&self) -> Option<&str> {
        match self {
            Self::Slice { region, .. } | Self::MutSlice { region, .. } | Self::Table { region, .. } => region.as_deref(),
            Self::Arena(r) | Self::ExtentPool(r) => r.as_deref(),
            _ => None,
        }
    }
    pub fn provenance(&self) -> Option<Provenance> {
        match self {
            Self::Slice { prov, .. } | Self::MutSlice { prov, .. } | Self::Table { prov, .. } => Some(*prov),
            _ => None,
        }
    }
    pub fn is_region_mgr(&self) -> bool {
        matches!(self, Self::Arena(_) | Self::ExtentPool(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SoaColumn {
    pub path: String,
    pub elem: PrimType,
    pub col_index: u32,
    /// Wave-22 (#8): `Some(len)` for strided `[T; len]` columns (`row * len + idx`); `None` for scalar columns.
    pub array_len: Option<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SoaLayout {
    pub struct_name: String,
    pub columns: Vec<SoaColumn>,
}

impl SoaLayout {
    pub fn find_col(&self, path: &str) -> Option<&SoaColumn> {
        self.columns.iter().find(|c| c.path == path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirStructLayout {
    pub struct_name: String,
    pub fields: Vec<(String, MirType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVariantLayout {
    pub name: String,
    pub payload_tys: Vec<MirType>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirEnumLayout {
    pub enum_name: String,
    pub variants: Vec<MirVariantLayout>,
    pub max_payload_slots: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OsOp {
    ArgCount,
    ArgLen,
    ArgCopy,
    ReadFile,
    WriteFile,
    StdoutWrite,
    StderrWrite,
    Exit,
    MonotonicMs,
    SleepMs,
    StdinReadTimeout,
    StdinRaw,
    MonotonicNs,
    UdpBind,
    UdpLocalPort,
    UdpSendTo,
    UdpRecvFrom,
    UdpSendMmsg,
    UdpRecvMmsg,
    UdpPoll,
    FdClose,
    Fork,
    WaitPid,
    // v0.7: Bare-metal TCP / Epoll / Pipe / Splice / CSPRNG / Realtime primitives
    RealtimeSec,
    GetRandom,
    TcpListen,
    TcpAccept,
    TcpConnect,
    TcpBindDevice,
    TcpLocalPort,
    TcpGetError,
    TcpRead,
    TcpWrite,
    TcpWritev2,
    TcpShutdownWr,
    TcpInfo,
    EpollCreate,
    EpollCtl,
    EpollWait,
    Pipe2,
    Splice,
    Kill,
    // v0.8: CPU affinity pinning (SYS_sched_setaffinity) for zero-jitter multi-core CPU pooling
    PinCpu,
    // v0.13 (#8): Freestanding Linux threads (SYS_clone/SYS_exit) & futex wait/wake (SYS_futex)
    FutexWait,
    FutexWake,
    ThreadClone,
    ThreadExit,
    // Wave-22 (#25 + VM + UDS): Complete Linux daemon, GSO/GRO, AF_UNIX SCM_RIGHTS & VM syscalls
    RtSigprocmask,
    Signalfd,
    Eventfd,
    TimerfdCreate,
    TimerfdSettime,
    Setsockopt,
    Getsockopt,
    UdpSetGso,
    UdpSetGro,
    UnixListen,
    UnixAccept,
    UnixConnect,
    SendmsgScmRights,
    RecvmsgScmRights,
    MmapRoFd,
    Munmap,
    Mprotect,
    Madvise,
    MsealPermanent,
    MemfdCreate,
    Ftruncate,
    Fallocate,
    FdRead,
    FdWrite,
    Pwrite,
    OpenFd,
    FdAddSeals,
}

/// v0.13 (#8): Primitive hardware atomic operations on proven-bounds `Slice`/`MutSlice` elements.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AtomicOp {
    LoadU32,
    StoreU32,
    FetchAddU32,
    CasU32,
    LoadU64,
    StoreU64,
    FetchAddU64,
    CasU64,
    Fence,
}

/// True iff an `inout` parameter of this type requires value-level pass-by-pointer & write-back
/// (`Prim` scalars, unit/payload `Enum`, `Struct`, and inline `Array`), as opposed to buffer/arena handles.
#[inline]
pub fn is_value_inout_ty(ty: &MirType) -> bool {
    matches!(ty, MirType::Prim(_) | MirType::Struct(_) | MirType::Enum(_) | MirType::Array { .. })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BoundsProof {
    Unproven,
    StaticProven,
    RuntimeChecked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AlignProof {
    Unaligned,
    Aligned64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AliasClass {
    NoAlias(u32),
    MayAlias,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimdOp {
    Add, Sub, Mul, Div,
    Fma,
    FastMin, FastMax, // x86 vminps/vmaxps bit-exact (a < b ? a : b)
    IeeeMin, IeeeMax, // NaN-propagating IEEE-754
    BitAnd, BitOr, BitXor,
    CmpLt, CmpLe, CmpEq, CmpGt, CmpGe, CmpNe,
    Sqrt, HSum, HMax,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ContractExpr {
    Bool(bool),
    Int(i128),
    /// Wave-26 (#58): IEEE-754 finite/special float constant (`F32` stored as `f32::to_bits() as u64`, `F64` as `f64::to_bits()`).
    Float { ty: PrimType, bits: u64 },
    Var(String),
    Len(String),
    /// v0.9 (#21): Struct parameter field reference (`self.w`).
    Field(String, String),
    /// v0.9 (#21): Slice-typed struct parameter field length (`self.cells.len`).
    FieldLen(String, String),
    Bin(BinOp, Box<ContractExpr>, Box<ContractExpr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirParam {
    pub name: String,
    pub vreg: VReg,
    pub len_vreg: Option<VReg>, // For Slice/MutSlice/Table
    pub ty: MirType,
    pub is_inout: bool,
    pub alias_class: AliasClass,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirInst {
    ConstInt { dst: VReg, ty: PrimType, val: u64 },
    ConstFloat { dst: VReg, ty: PrimType, bits: u64 },
    ConstBool { dst: VReg, val: bool },
    Copy { dst: VReg, src: VReg, ty: MirType },
    Unary { dst: VReg, op: UnaryOp, src: VReg, ty: PrimType, span: Span },
    Binary { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg, ty: PrimType, no_overflow_proven: bool, span: Span },
    Cast { dst: VReg, src: VReg, from: PrimType, to: PrimType, span: Span },
    SliceLen { dst: VReg, slice: VReg },
    Load {
        dst: VReg,
        base: VReg,
        index: VReg,
        elem: PrimType,
        col: Option<u32>,
        bounds: BoundsProof,
        align: AlignProof,
        alias: AliasClass,
        span: Span,
    },
    Store {
        base: VReg,
        index: VReg,
        val: VReg,
        elem: PrimType,
        col: Option<u32>,
        bounds: BoundsProof,
        align: AlignProof,
        alias: AliasClass,
        span: Span,
    },
    SimdBroadcast { dst: VReg, scalar: VReg, ty: SimdType },
    SimdLoad {
        dst: VReg,
        base: VReg,
        index: VReg,
        col: Option<u32>,
        ty: SimdType,
        bounds: BoundsProof,
        align: AlignProof,
        alias: AliasClass,
        span: Span,
    },
    SimdStore {
        base: VReg,
        index: VReg,
        val: VReg,
        col: Option<u32>,
        ty: SimdType,
        bounds: BoundsProof,
        align: AlignProof,
        alias: AliasClass,
        span: Span,
    },
    SimdBin { dst: VReg, op: SimdOp, lhs: VReg, rhs: VReg, ty: SimdType },
    SimdFma { dst: VReg, a: VReg, b: VReg, c: VReg, ty: SimdType },
    SimdUnary { dst: VReg, op: SimdOp, src: VReg, ty: SimdType },
    SimdReduce { dst: VReg, op: SimdOp, src: VReg, ty: SimdType },
    SimdSelect { dst: VReg, mask: VReg, a: VReg, b: VReg, ty: SimdType },
    Crc32c { dst: VReg, acc: VReg, val: VReg, is_u64: bool },
    ArenaInit { dst: VReg, cap_bytes: VReg, region_name: String },
    ArenaAllocSlice { dst: VReg, arena: VReg, elem: PrimType, len: VReg, region_name: String },
    ArenaAllocTable { dst: VReg, arena: VReg, struct_name: String, len: VReg, col_count: u32, region_name: String },
    ArenaReset { arena: VReg, region_name: String, span: Span },
    /// v0.7: Lexical arena scope exit (`SYS_munmap` for mmap arenas; 0-cycle no-op for stack arenas <= 2048B).
    ArenaDestroy { arena: VReg, region_name: String, span: Span },
    /// Wave-22: Permanently freeze a page-aligned mmap arena (`SYS_mprotect(PROT_READ)`, ZERO `SYS_mseal`).
    ArenaFreeze { arena: VReg, region_name: String, span: Span },
    /// Wave-22: Initialize lexical read-only mmap extent pool descriptor (`1 <= max_slots <= 64`).
    ExtentPoolInit { dst: VReg, max_slots: VReg, region_name: String },
    /// Wave-22: Destroy lexical extent pool (`SYS_munmap` + close any retained FDs).
    ExtentPoolDestroy { pool: VReg, region_name: String, span: Span },
    /// Wave-22: Map FD read-only (`PROT_READ | MAP_SHARED`) into slot with Mode-1 seal or Mode-2 WORM/flock contract.
    ExtentMapRo {
        dst: VReg,
        pool: VReg,
        slot: VReg,
        fd: VReg,
        len: VReg,
        sealed_only: bool,
        worm_non_shrinking: bool,
        span: Span,
    },
    /// Wave-22: Unmap slot from extent pool (blocked inside `with_extent` lease with `E_LEASE_RESET`).
    ExtentUnmap { dst: VReg, pool: VReg, slot: VReg, region_name: String, span: Span },
    /// Wave-22: Derive immutable `Slice<u8>` view from a mapped extent slot (strictly inside `LeaseEnter`/`LeaseExit`).
    ExtentSlice {
        dst: VReg,
        len_dst: VReg,
        pool: VReg,
        slot: VReg,
        off: VReg,
        len: VReg,
        region_name: String,
        span: Span,
    },
    /// Wave-22 (#8): Initialize packed inline array `[T; N]` (`repeat=true` broadcasts `elems[0]` across `len`).
    ArrayInit { dst: VReg, elem: PrimType, len: u32, elems: Vec<VReg>, repeat: bool },
    /// Wave-22 (#8): Runtime-indexed load from inline array `[T; N]` with DBM `BoundsProof` (`0 <= index < len`).
    ArrayLoad { dst: VReg, base: VReg, index: VReg, elem: PrimType, len: u32, bounds: BoundsProof, span: Span },
    /// Wave-22 (#8): Runtime-indexed store into inline array `[T; N]` with DBM `BoundsProof` (`0 <= index < len`).
    ArrayStore { base: VReg, index: VReg, val: VReg, elem: PrimType, len: u32, bounds: BoundsProof, span: Span },
    /// Wave-22 (#8): Strided `row * arr_len + index` load from `Table<T>` inline array column.
    TableArrayLoad {
        dst: VReg,
        base: VReg,
        row: VReg,
        index: VReg,
        elem: PrimType,
        col: u32,
        arr_len: u32,
        bounds: BoundsProof,
        alias: AliasClass,
        span: Span,
    },
    /// Wave-22 (#8): Strided `row * arr_len + index` store into `Table<T>` inline array column.
    TableArrayStore {
        base: VReg,
        row: VReg,
        index: VReg,
        val: VReg,
        elem: PrimType,
        col: u32,
        arr_len: u32,
        bounds: BoundsProof,
        alias: AliasClass,
        span: Span,
    },
    DisjointCheck { a: VReg, b: VReg, span: Span },
    LeaseEnter { targets: Vec<VReg>, span: Span },
    LeaseExit { targets: Vec<VReg>, span: Span },
    Call { dst: Option<VReg>, callee: String, args: Vec<VReg>, ret_ty: MirType, is_extern: bool, span: Span },
    /// Structured counted-loop marker preserved for DBM prover, loop fusion, and auto-vectorization.
    LoopHint { header: BlockId, iv: VReg, start: VReg, end: VReg, step: i64, inclusive: bool },
    /// v0.3: Read-only `.rodata` byte slice (`Slice<u8>`) with exact static length.
    RodataSlice { dst: VReg, len_dst: VReg, rodata_id: u32, len: u64 },
    /// v0.3: Sub-slice view `base[lo..hi]` preserving root provenance, region origins & exact view length `hi - lo`.
    SubSlice {
        dst: VReg,
        len_dst: VReg,
        base: VReg,
        lo: VReg,
        hi: VReg,
        elem: PrimType,
        is_mut: bool,
        bounds: BoundsProof,
        align: AlignProof,
        alias: AliasClass,
        span: Span,
    },
    /// v0.3: Freestanding Linux OS I/O syscall (`effect(io)`).
    OsCall { dst: Option<VReg>, op: OsOp, args: Vec<VReg>, span: Span },
    /// v0.3: Pack flat fields into internal SROA struct or tagged-union payload enum aggregate.
    AggregateMake { dst: VReg, fields: Vec<VReg>, ty: MirType },
    /// v0.3: Extract field/tag/payload slot from internal SROA struct or tagged-union payload enum aggregate.
    AggregateGet { dst: VReg, agg: VReg, field_idx: u32, ty: MirType },
    /// v0.3: Write mutated `inout Struct` aggregate back to caller slot on function exit.
    InoutWriteBack { param: VReg, val: VReg, ty: MirType },
    /// v0.5: Unscaled little-endian multi-byte load (`width ∈ {2, 4, 8}`, `dst` is U32 for 2/4, U64 for 8).
    ByteLoadLe {
        dst: VReg,
        base: VReg,
        byte_off: VReg,
        width: u8,
        bounds: BoundsProof,
        span: Span,
    },
    /// v0.5: Unscaled little-endian multi-byte store (`width ∈ {2, 4, 8}`, `val` is U32 for 2/4, U64 for 8).
    ByteStoreLe {
        base: VReg,
        byte_off: VReg,
        val: VReg,
        width: u8,
        bounds: BoundsProof,
        span: Span,
    },
    /// v0.5: Hardware bit-rotate (`ROL`/`ROR`, `effect(pure)`).
    BitRot {
        dst: VReg,
        val: VReg,
        count: VReg,
        is_left: bool,
        is_u64: bool,
    },
    /// v0.7: Unscaled big-endian multi-byte load (`width ∈ {2, 4, 8}`, `dst` is U32 for 2/4, U64 for 8).
    ByteLoadBe {
        dst: VReg,
        base: VReg,
        byte_off: VReg,
        width: u8,
        bounds: BoundsProof,
        span: Span,
    },
    /// v0.7: Unscaled big-endian multi-byte store (`width ∈ {2, 4, 8}`, `val` is U32 for 2/4, U64 for 8).
    ByteStoreBe {
        base: VReg,
        byte_off: VReg,
        val: VReg,
        width: u8,
        bounds: BoundsProof,
        span: Span,
    },
    /// v0.7: Hardware 64x64 -> upper 64-bit unsigned multiply (`MUL r64 -> RDX`, `effect(pure)`).
    MulHiU64 {
        dst: VReg,
        lhs: VReg,
        rhs: VReg,
    },
    /// v0.10 (P-06): Hardware 64-bit count-trailing-zeros (`tzcnt`/`bsf`, returns 64 on 0, `effect(pure)`).
    BitCtz64 {
        dst: VReg,
        src: VReg,
    },
    /// v0.11.1: Zero-cost IEEE-754 bit-reinterpret (`movd`/`movq` XMM <-> GPR, `effect(pure)`).
    BitCast {
        dst: VReg,
        src: VReg,
        from: PrimType,
        to: PrimType,
    },
    /// v0.10 (P-06): Portable 64-byte byte-equality bitmask (`vpbroadcastb+vpcmpeqb+kmovq`/`vpmovmskb`, returns `u64` mask, `effect(pure)`).
    SimdEqMaskU8 {
        dst: VReg,
        base: VReg,
        byte_off: VReg,
        needle: VReg,
        bounds: BoundsProof,
        span: Span,
    },
    /// v0.10 (P-06): Hardware non-faulting read prefetch hint (`prefetcht0 [base + byte_off]`, `effect(pure)`).
    Prefetch {
        base: VReg,
        byte_off: VReg,
    },
    /// v0.7: Overlap-safe runtime-bounds-checked byte copy (`memmove`, `effect(pure)`, returns `len as i64` or `-22`).
    MemCopy {
        dst: VReg,
        dst_buf: VReg,
        dst_off: VReg,
        src_buf: VReg,
        src_off: VReg,
        len: VReg,
        span: Span,
    },
    /// v0.7: Hardware-accelerated FIPS 180-4 SHA-256 multi-block compression (`effect(pure)`, returns `blocks as i64` or `-22`).
    Sha256Compress {
        dst: VReg,
        st: VReg,
        data: VReg,
        off: VReg,
        blocks: VReg,
        span: Span,
    },
    /// v0.7: Hardware-accelerated RFC 8439 ChaCha20 XOR stream cipher (`effect(pure)`, in-place safe, returns `len as i64` or `-22`).
    ChaCha20Xor {
        dst: VReg,
        key: VReg,
        nonce: VReg,
        counter: VReg,
        inp: VReg,
        in_off: VReg,
        out: VReg,
        out_off: VReg,
        len: VReg,
        span: Span,
    },
    /// v0.7: Hardware MUL+ADC RFC 8439 Poly1305 multi-block MAC update (`effect(pure)`, returns `blocks as i64` or `-22`).
    Poly1305Blocks {
        dst: VReg,
        st: VReg,
        data: VReg,
        off: VReg,
        blocks: VReg,
        hibit: VReg,
        span: Span,
    },
    /// v0.8: Hardware vectorized slice CRC-32C (`is_ieee=false`, Castagnoli `0x82F63B78`) or
    /// IEEE 802.3 CRC-32 (`is_ieee=true`, `0xEDB88320`) over `data[off..off+len]` (`effect(pure)`, traps on OOB).
    Crc32Slice {
        dst: VReg,
        seed: VReg,
        data: VReg,
        off: VReg,
        len: VReg,
        is_ieee: bool,
        span: Span,
    },
    /// v0.8: Fused single-pass RFC 8439 AEAD_CHACHA20_POLY1305 (`is_open=false`: seal returns `len as i64` or `-22`;
    /// `is_open=true`: open returns `1` valid / `0` invalid / `-22` bounds error; in-place safe & constant-time!).
    AeadChaCha20Poly1305 {
        dst: VReg,
        key: VReg,
        key_off: VReg,
        nonce: VReg,
        nonce_off: VReg,
        aad: VReg,
        aad_off: VReg,
        aad_len: VReg,
        inp: VReg,
        in_off: VReg,
        len: VReg,
        out: VReg,
        out_off: VReg,
        tag: VReg,
        tag_off: VReg,
        is_open: bool,
        span: Span,
    },
    /// v0.11 (#7 / BLAS): Pure hardware CPU capability bitmask query (`effect(pure)`).
    /// Bits: 0=AVX2+FMA, 1=AVX-512, 2=SHA-NI, 3=PCLMUL, 4=VPCLMUL, 5=CRC32/SSE4.2, 6=F16C, 7=AVX512_VNNI, 8=AVX512_BF16, 9=AES-NI, 10=VAES.
    CpuCaps { dst: VReg },
    /// Wave-23 (#7): Hardware AES-128 standard encryption round (`AESENC` or scalar fallback, `effect(pure)`, returns 16 or -22).
    AesEnc {
        dst: VReg,
        state: VReg,
        state_off: VReg,
        rkey: VReg,
        rkey_off: VReg,
        span: Span,
    },
    /// Wave-23 (#7): Hardware AES-128 final encryption round (`AESENCLAST` or scalar fallback, `effect(pure)`, returns 16 or -22).
    AesEncLast {
        dst: VReg,
        state: VReg,
        state_off: VReg,
        rkey: VReg,
        rkey_off: VReg,
        span: Span,
    },
    /// Wave-23 (#7): Hardware AES-128 round-key step (`AESKEYGENASSIST` or scalar fallback, `effect(pure)`, returns 16 or -22).
    AesKeyGen {
        dst: VReg,
        prev_key: VReg,
        prev_off: VReg,
        out_key: VReg,
        out_off: VReg,
        rcon: VReg,
        span: Span,
    },
    /// Wave-23 (#7): Hardware 4-block (64B) parallel AES-128 round (`VAESENC`/`VAESENCLAST` ZMM or 4x AES-NI / scalar fallback, `effect(pure)`, returns 64 or -22).
    VaesEnc4 {
        dst: VReg,
        blocks: VReg,
        blocks_off: VReg,
        rkey: VReg,
        rkey_off: VReg,
        is_last: bool,
        span: Span,
    },
    /// Wave-23 (#7): Hardware NIST SP 800-38D GF(2^128) GHASH multiply (`PCLMULQDQ`/`VPCLMULQDQ` or scalar fallback, `effect(pure)`, returns 16 or -22).
    GhashMul {
        dst: VReg,
        acc: VReg,
        acc_off: VReg,
        h: VReg,
        h_off: VReg,
        span: Span,
    },
    /// v0.13 (#8): Hardware atomic memory operation (`mov`, `lock xadd`, `lock cmpxchg`, `mfence`) on a slice element.
    Atomic {
        dst: Option<VReg>,
        op: AtomicOp,
        buf: Option<VReg>,
        idx: Option<VReg>,
        val: Option<VReg>,
        desired: Option<VReg>,
        bounds: BoundsProof,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum MirTerm {
    Goto(BlockId),
    Branch { cond: VReg, then_bb: BlockId, else_bb: BlockId },
    Return(Option<VReg>),
    Trap(&'static str),
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirBlock {
    pub id: BlockId,
    pub insts: Vec<MirInst>,
    pub term: MirTerm,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirBvExpr {
    Var(usize),
    Const(u64),
    Add(Box<MirBvExpr>, Box<MirBvExpr>),
    Sub(Box<MirBvExpr>, Box<MirBvExpr>),
    Mul(Box<MirBvExpr>, Box<MirBvExpr>),
    And(Box<MirBvExpr>, Box<MirBvExpr>),
    Or(Box<MirBvExpr>, Box<MirBvExpr>),
    Xor(Box<MirBvExpr>, Box<MirBvExpr>),
    Shl(Box<MirBvExpr>, Box<MirBvExpr>),
    Shr(Box<MirBvExpr>, Box<MirBvExpr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirTheoremKind {
    NatEq { lhs_expr: String, rhs_expr: String },
    BvIdentity { width: u8, vars: Vec<String>, lhs: MirBvExpr, rhs: MirBvExpr },
    DbmEntail { hyps: Vec<(u32, u32, i128)>, goal_a: u32, goal_b: u32, goal_c: i128 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirTheorem {
    pub name: String,
    pub kind: MirTheoremKind,
    pub expect_err: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirFn {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret_ty: MirType,
    pub effect: EffectKind,
    pub verify_mode: VerifyMode,
    pub fast_math: bool,
    pub export_sym: Option<String>,
    pub unroll_hint: Option<u32>,
    pub simd_width_hint: Option<u32>,
    pub must_use: bool,
    pub is_test: bool,
    pub expect_trap: bool,
    pub expect_err: Option<(String, Option<u32>, Option<u32>)>,
    pub requires: Vec<ContractExpr>,
    pub ensures: Vec<ContractExpr>,
    pub vreg_types: Vec<MirType>,
    pub vreg_names: HashMap<VReg, String>,
    pub blocks: Vec<MirBlock>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirExternFn {
    pub abi: String,
    pub name: String,
    pub param_tys: Vec<MirType>,
    pub param_inouts: Vec<bool>,
    pub ret_ty: MirType,
    pub effect: EffectKind,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirModule {
    pub name: String,
    pub structs: BTreeMap<String, SoaLayout>,
    pub struct_layouts: BTreeMap<String, MirStructLayout>,
    pub enums: BTreeMap<String, MirEnumLayout>,
    pub rodata: Vec<Vec<u8>>,
    pub externs: BTreeMap<String, MirExternFn>,
    pub funcs: Vec<MirFn>,
    pub theorems: Vec<MirTheorem>,
    pub expect_err: Option<(String, Option<u32>, Option<u32>)>,
}

#[derive(Debug, Clone, PartialEq)]
enum ConstVal {
    Int(PrimType, u64),
    Float(PrimType, u64),
    Bool(bool),
    Slice { elem: PrimType, rodata_id: u32, len: u64 },
}

struct FnSig {
    params: Vec<(MirType, bool)>,
    ret_ty: MirType,
    must_use: bool,
}

/// Lower an `AstArena` into typechecked, Auto-SoA-flattened `MirModule`.
pub fn lower_module(ast: &AstArena) -> Result<MirModule, Vec<Diagnostic>> {
    let mono_cow = crate::mono::monomorphize_ast(ast)?;
    let ast = mono_cow.as_ref();
    let mut errs = Vec::new();
    let mut rodata: Vec<Vec<u8>> = Vec::new();
    let mut rodata_dedup: FastMap<Vec<u8>, u32> = HashMap::with_hasher(BuildHasherDefault::default());

    // Reject duplicate struct, enum, extern, const, and function declarations BEFORE building lookup maps.
    let mut struct_defs: HashMap<&str, &StructDef> = HashMap::with_capacity(ast.structs.len());
    for s in &ast.structs {
        if struct_defs.insert(s.name.as_str(), s).is_some() {
            errs.push(Diagnostic::err("E_DUP_STRUCT", format!("duplicate struct declaration '{}'", s.name), s.span));
        }
    }
    let mut enum_defs: HashSet<&str> = HashSet::with_capacity(ast.enums.len());
    let mut enum_tags: HashMap<String, Vec<String>> = HashMap::with_capacity(ast.enums.len());
    for e in &ast.enums {
        if !enum_defs.insert(e.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_ENUM", format!("duplicate enum declaration '{}'", e.name), e.span));
            continue;
        }
        if struct_defs.contains_key(e.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_TYPE", format!("enum '{}' collides with struct of the same name", e.name), e.span));
            continue;
        }
        let mut vnames = Vec::with_capacity(e.variants.len());
        let mut seen_v = HashSet::new();
        for v in &e.variants {
            if !seen_v.insert(v.name.as_str()) {
                errs.push(Diagnostic::err("E_DUP_ENUM_VARIANT", format!("duplicate variant '{}' in enum '{}'", v.name, e.name), v.span));
            }
            vnames.push(v.name.clone());
        }
        enum_tags.insert(e.name.clone(), vnames);
    }

    // 1a. Compute general SROA struct layouts (rejecting recursion) & Table-eligible Auto-SoA layouts.
    let mut structs = BTreeMap::new();
    let mut struct_layouts = BTreeMap::new();
    let mut seen_struct_flat: HashSet<&str> = HashSet::new();
    let struct_names_set: HashSet<&str> = struct_defs.keys().copied().collect();
    // First validate recursion & build MirStructLayout for every struct
    for s in &ast.structs {
        if !seen_struct_flat.insert(s.name.as_str()) {
            continue;
        }
        let mut visiting = HashSet::new();
        visiting.insert(s.name.as_str());
        if check_struct_acyclic(&s.name, &struct_defs, &mut visiting, s.span, &mut errs) {
            let mut fields_out = Vec::with_capacity(s.fields.len());
            let mut seen_fields: HashSet<&str> = HashSet::new();
            let mut ok = true;
            for f in &s.fields {
                if !seen_fields.insert(f.name.as_str()) {
                    errs.push(Diagnostic::err("E_DUP_STRUCT_FIELD", format!("duplicate field '{}' in struct '{}'", f.name, s.name), f.span));
                    ok = false;
                    break;
                }
                let fty = resolve_type_names(&f.ty, &struct_names_set, &enum_defs, Provenance::Owned(0), &mut errs);
                if fty.is_region_mgr() {
                    errs.push(Diagnostic::err(
                        "E_EXTENT_POOL_PLACEMENT",
                        format!("struct '{}' field '{}' cannot store lexical region manager {:?}", s.name, f.name, fty),
                        f.span,
                    ));
                }
                fields_out.push((f.name.clone(), fty));
            }
            if ok {
                struct_layouts.insert(s.name.clone(), MirStructLayout { struct_name: s.name.clone(), fields: fields_out });
            }
            // Also compute Auto-SoA layout if every leaf field is Table-compatible (Prim or unit Enum or nested Table-flat Struct).
            let mut cols = Vec::new();
            let mut v2 = HashSet::new();
            v2.insert(s.name.as_str());
            if try_flatten_soa_struct(&s.name, "", &struct_defs, &enum_defs, ast, &mut v2, &mut cols) {
                structs.insert(s.name.clone(), SoaLayout { struct_name: s.name.clone(), columns: cols });
            }
        }
    }

    // 1b. Build enum layouts (unit tags vs tagged-union payload enums).
    let mut enums = BTreeMap::new();
    for e in &ast.enums {
        if enums.contains_key(&e.name) { continue; }
        let mut variants = Vec::with_capacity(e.variants.len());
        let mut max_payload_slots = 0usize;
        for v in &e.variants {
            let mut ptys = Vec::with_capacity(v.payload.len());
            for pte in &v.payload {
                let pty = resolve_type_names(pte, &struct_names_set, &enum_defs, Provenance::Owned(0), &mut errs);
                if pty == MirType::Prim(PrimType::Void) {
                    errs.push(Diagnostic::err("E_ENUM_PAYLOAD_TYPE", format!("payload variant '{}::{}' cannot have void payload", e.name, v.name), pte.span));
                }
                if pty.is_region_mgr() {
                    errs.push(Diagnostic::err("E_EXTENT_POOL_PLACEMENT", format!("enum variant '{}::{}' cannot store lexical region manager {:?}", e.name, v.name, pty), pte.span));
                }
                ptys.push(pty);
            }
            max_payload_slots = max_payload_slots.max(ptys.len());
            variants.push(MirVariantLayout { name: v.name.clone(), payload_tys: ptys });
        }
        enums.insert(e.name.clone(), MirEnumLayout { enum_name: e.name.clone(), variants, max_payload_slots });
    }

    // 1c. Evaluate module-level `const` declarations with strict type & range checking (#18).
    let mut const_vals: FastMap<&str, ConstVal> = HashMap::with_hasher(BuildHasherDefault::default());
    for c in &ast.consts {
        if const_vals.contains_key(c.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_CONST", format!("duplicate const declaration '{}'", c.name), c.span));
            continue;
        }
        let cty = resolve_type_full(&c.ty, &structs, &struct_layouts, &enum_defs, Provenance::Owned(0), &mut errs);
        if let Some(cv) = eval_const_expr(ast, c.value, &cty, &const_vals, &mut rodata, &mut rodata_dedup, &mut errs) {
            if !const_val_matches_type(&cv, &cty) {
                errs.push(Diagnostic::err(
                    "E_TYPE_MISMATCH",
                    format!("const '{}' type mismatch: declared {:?}, got {:?}", c.name, cty, const_val_type(&cv)),
                    c.span,
                ));
                continue;
            }
            const_vals.insert(c.name.as_str(), cv);
        }
    }

    // 2. Collect extern & internal function signatures into dense FnId Vec tables!
    let mut externs = BTreeMap::new();
    for ex in &ast.externs {
        if externs.contains_key(&ex.name) {
            errs.push(Diagnostic::err("E_DUP_EXTERN", format!("duplicate extern declaration '{}'", ex.name), ex.span));
            continue;
        }
        if !ex.type_params.is_empty() {
            errs.push(Diagnostic::err("E_EXTERN_ABI_UNSUPPORTED", format!("extern function '{}' cannot be generic", ex.name), ex.span));
        }
        let mut ptys = Vec::with_capacity(ex.params.len());
        let mut pinouts = Vec::with_capacity(ex.params.len());
        for p in &ex.params {
            let pt = resolve_type_full(&p.ty, &structs, &struct_layouts, &enum_defs, Provenance::ExternMayAlias, &mut errs);
            check_extern_abi_type(&ex.name, Some(&p.name), &pt, &enums, p.span, &mut errs);
            if p.is_inout && is_value_inout_ty(&pt) {
                errs.push(Diagnostic::err(
                    "E_EXTERN_ABI_UNSUPPORTED",
                    format!("extern function '{}' parameter '{}' cannot use inout on value type {:?}", ex.name, p.name, pt),
                    p.span,
                ));
            }
            ptys.push(pt);
            pinouts.push(p.is_inout);
        }
        let rty = resolve_type_full(&ex.ret, &structs, &struct_layouts, &enum_defs, Provenance::ExternMayAlias, &mut errs);
        check_extern_abi_type(&ex.name, None, &rty, &enums, ex.span, &mut errs);
        externs.insert(ex.name.clone(), MirExternFn {
            abi: ex.abi.clone(),
            name: ex.name.clone(),
            param_tys: ptys,
            param_inouts: pinouts,
            ret_ty: rty,
            effect: ex.effect,
        });
    }

    // Dense FnId Vec table (single FastMap<&str, usize> + Vec<FnSig>, zero String clones on hot path!)
    let mut fn_id_map: FastMap<&str, usize> =
        HashMap::with_capacity_and_hasher(ast.funcs.len(), BuildHasherDefault::default());
    let mut fn_sigs: Vec<FnSig> = Vec::with_capacity(ast.funcs.len());
    for f in &ast.funcs {
        if fn_id_map.contains_key(f.name.as_str()) || externs.contains_key(&f.name) {
            errs.push(Diagnostic::err("E_DUP_FN", format!("duplicate function declaration '{}'", f.name), f.span));
            continue;
        }
        let mut ptys = Vec::with_capacity(f.params.len());
        for (idx, p) in f.params.iter().enumerate() {
            let t = resolve_type_full(&p.ty, &structs, &struct_layouts, &enum_defs, Provenance::Owned(idx as u32 + 1), &mut errs);
            ptys.push((t, p.is_inout));
        }
        let rty = resolve_type_full(&f.ret, &structs, &struct_layouts, &enum_defs, Provenance::Owned(0), &mut errs);
        if matches!(rty, MirType::ExtentPool(_)) {
            errs.push(Diagnostic::err(
                "E_EXTENT_POOL_PLACEMENT",
                format!("function '{}' cannot return lexical ExtentPool", f.name),
                f.span,
            ));
        }
        let must_use = f.attrs.iter().any(|a| matches!(a, Attr::MustUse(_)));
        let fid = fn_sigs.len();
        fn_id_map.insert(f.name.as_str(), fid);
        fn_sigs.push(FnSig { params: ptys, ret_ty: rty, must_use });
    }

    // 3. Lower each function to FlatSSA-MIR.
    let mut funcs = Vec::with_capacity(ast.funcs.len());
    for f in &ast.funcs {
        let mut low = FnLower::new(
            ast,
            &struct_defs,
            &structs,
            &struct_layouts,
            &enum_defs,
            &enum_tags,
            &enums,
            &const_vals,
            &externs,
            &fn_id_map,
            &fn_sigs,
            &mut rodata,
            &mut rodata_dedup,
            &mut errs,
        );
        let mf = low.lower_fn(f);
        funcs.push(mf);
    }

    // 4. Lower native `.rsn` `theorem` declarations into `MirTheorem` obligations.
    let mut theorems = Vec::with_capacity(ast.theorems.len());
    let mut seen_thms: HashSet<&str> = HashSet::new();
    for th in &ast.theorems {
        if !seen_thms.insert(th.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_THEOREM", format!("duplicate theorem declaration '{}'", th.name), th.span));
            continue;
        }
        if let Some(mt) = lower_theorem(ast, th, &mut errs) {
            theorems.push(mt);
        }
    }

    let mut expect_err = None;
    for a in &ast.module_attrs {
        if let Attr::ExpectErr { code, line, col, .. } = a {
            expect_err = Some((code.clone(), *line, *col));
        }
    }

    if errs.is_empty() {
        Ok(MirModule { name: ast.module_name.clone(), structs, struct_layouts, enums, rodata, externs, funcs, theorems, expect_err })
    } else {
        Err(errs)
    }
}

fn check_extern_abi_type(
    fn_name: &str,
    param_name: Option<&str>,
    ty: &MirType,
    enums: &BTreeMap<String, MirEnumLayout>,
    span: Span,
    errs: &mut Vec<Diagnostic>,
) {
    match ty {
        MirType::Simd(_) => {
            let msg = match param_name {
                Some(p) => format!("extern function '{}' parameter '{}' has unsupported SIMD ABI type {:?}", fn_name, p, ty),
                None => format!("extern function '{}' return type {:?} is unsupported across scalar SysV ABI", fn_name, ty),
            };
            errs.push(Diagnostic::err("E_EXTERN_SIMD_ABI", msg, span));
        }
        MirType::Struct(sn) => {
            errs.push(Diagnostic::err(
                "E_EXTERN_ABI_UNSUPPORTED",
                format!("extern function '{}' cannot cross C ABI with raw struct '{}'", fn_name, sn),
                span,
            ));
        }
        MirType::Table { struct_name, .. } => {
            errs.push(Diagnostic::err(
                "E_EXTERN_ABI_UNSUPPORTED",
                format!("extern function '{}' cannot cross C ABI with Auto-SoA Table<{}>", fn_name, struct_name),
                span,
            ));
        }
        MirType::Array { .. } => {
            errs.push(Diagnostic::err(
                "E_EXTERN_ABI_UNSUPPORTED",
                format!("extern function '{}' cannot cross C ABI with inline array {:?}", fn_name, ty),
                span,
            ));
        }
        MirType::ExtentPool(_) => {
            errs.push(Diagnostic::err(
                "E_EXTERN_ABI_UNSUPPORTED",
                format!("extern function '{}' cannot cross C ABI with ExtentPool", fn_name),
                span,
            ));
        }
        MirType::Enum(en) if enums.get(en).is_some_and(|l| l.max_payload_slots > 0) => {
            errs.push(Diagnostic::err(
                "E_EXTERN_ABI_UNSUPPORTED",
                format!("extern function '{}' cannot cross C ABI with payload enum '{}'", fn_name, en),
                span,
            ));
        }
        _ => {}
    }
}

fn check_struct_acyclic<'a>(
    name: &'a str,
    defs: &HashMap<&'a str, &'a StructDef>,
    visiting: &mut HashSet<&'a str>,
    span: Span,
    errs: &mut Vec<Diagnostic>,
) -> bool {
    let Some(sd) = defs.get(name) else { return false; };
    for f in &sd.fields {
        if defs.contains_key(f.ty.name.as_str()) {
            if !visiting.insert(f.ty.name.as_str()) {
                errs.push(Diagnostic::err(
                    "E_LAW1_RECURSIVE_STRUCT",
                    format!("recursive struct '{}' violates Anti-Cartesian Law 1 for Auto-SoA Table<T>", f.ty.name),
                    span,
                ).with_hint("Use flat non-recursive structs inside Table<T> or index handles via u32."));
                return false;
            }
            let ok = check_struct_acyclic(f.ty.name.as_str(), defs, visiting, span, errs);
            visiting.remove(f.ty.name.as_str());
            if !ok { return false; }
        }
    }
    true
}

fn try_flatten_soa_struct<'a>(
    name: &'a str,
    prefix: &str,
    defs: &HashMap<&'a str, &'a StructDef>,
    enums: &HashSet<&'a str>,
    ast: &'a AstArena,
    visiting: &mut HashSet<&'a str>,
    out: &mut Vec<SoaColumn>,
) -> bool {
    let Some(sd) = defs.get(name) else { return false; };
    let mut seen_fields: HashSet<&str> = HashSet::new();
    for f in &sd.fields {
        if !seen_fields.insert(f.name.as_str()) {
            return false;
        }
        let path = if prefix.is_empty() { f.name.clone() } else { format!("{}.{}", prefix, f.name) };
        if let Some(p) = PrimType::from_name(&f.ty.name) {
            if p == PrimType::Void { return false; }
            let col_index = out.len() as u32;
            out.push(SoaColumn { path, elem: p, col_index, array_len: None });
        } else if f.ty.name == "__array" && f.ty.args.len() == 2 {
            let Some(p) = PrimType::from_name(&f.ty.args[0].name).filter(|p| *p != PrimType::Void) else { return false; };
            let Some(len) = parse_array_len_lit(&f.ty.args[1].name).filter(|&l| (1..=4096).contains(&l)) else { return false; };
            let col_index = out.len() as u32;
            out.push(SoaColumn { path, elem: p, col_index, array_len: Some(len) });
        } else if defs.contains_key(f.ty.name.as_str()) {
            if !visiting.insert(f.ty.name.as_str()) { return false; }
            let ok = try_flatten_soa_struct(f.ty.name.as_str(), &path, defs, enums, ast, visiting, out);
            visiting.remove(f.ty.name.as_str());
            if !ok { return false; }
        } else if enums.contains(f.ty.name.as_str()) {
            let is_unit_enum = ast.enums.iter().find(|e| e.name == f.ty.name)
                .is_some_and(|e| e.variants.iter().all(|v| v.payload.is_empty()));
            if !is_unit_enum { return false; }
            let col_index = out.len() as u32;
            out.push(SoaColumn { path, elem: PrimType::U32, col_index, array_len: None });
        } else {
            return false;
        }
    }
    true
}

fn const_val_type(cv: &ConstVal) -> MirType {
    match cv {
        ConstVal::Int(p, _) | ConstVal::Float(p, _) => MirType::Prim(*p),
        ConstVal::Bool(_) => MirType::Prim(PrimType::Bool),
        ConstVal::Slice { elem, .. } => MirType::Slice { elem: *elem, region: None, prov: Provenance::Owned(0) },
    }
}

fn const_val_matches_type(cv: &ConstVal, expected: &MirType) -> bool {
    match (cv, expected) {
        (ConstVal::Int(p, _), MirType::Prim(ep)) => p == ep && ep.is_int(),
        (ConstVal::Float(p, _), MirType::Prim(ep)) => p == ep && ep.is_float(),
        (ConstVal::Bool(_), MirType::Prim(PrimType::Bool)) => true,
        (ConstVal::Slice { elem, .. }, MirType::Slice { elem: ep, .. }) => elem == ep,
        _ => false,
    }
}

fn prim_int_max_u64(p: PrimType) -> u64 {
    match p {
        PrimType::U8 => u8::MAX as u64,
        PrimType::U32 => u32::MAX as u64,
        PrimType::I32 => i32::MAX as u64,
        PrimType::I64 => i64::MAX as u64,
        _ => u64::MAX,
    }
}

fn prim_int_bounds_i128(p: PrimType) -> (i128, i128) {
    match p {
        PrimType::U8 => (0, u8::MAX as i128),
        PrimType::U32 => (0, u32::MAX as i128),
        PrimType::I32 => (i32::MIN as i128, i32::MAX as i128),
        PrimType::I64 => (i64::MIN as i128, i64::MAX as i128),
        PrimType::U64 => (0, u64::MAX as i128),
        _ => (0, 0),
    }
}

fn const_int_to_i128(p: PrimType, bits: u64) -> i128 {
    match p {
        PrimType::U8 => (bits as u8) as i128,
        PrimType::U32 => (bits as u32) as i128,
        PrimType::I32 => (bits as i32) as i128,
        PrimType::I64 => (bits as i64) as i128,
        PrimType::U64 => bits as i128,
        _ => bits as i128,
    }
}

fn wrap_const_int(p: PrimType, val: i128) -> u64 {
    match p {
        PrimType::U8 => (val as u8) as u64,
        PrimType::U32 => (val as u32) as u64,
        PrimType::I32 => (val as i32 as u32) as u64,
        PrimType::I64 => (val as i64) as u64,
        PrimType::U64 => val as u64,
        _ => val as u64,
    }
}

fn is_unsuffixed_const_int(ast: &AstArena, eid: ExprId) -> bool {
    match &ast.expr(eid).kind {
        ExprKind::IntLit { suffix: None, .. } => true,
        ExprKind::Unary { op: UnaryOp::Neg, expr } => {
            matches!(ast.expr(*expr).kind, ExprKind::IntLit { suffix: None, .. })
        }
        _ => false,
    }
}

fn eval_const_expr(
    ast: &AstArena,
    eid: ExprId,
    expected_ty: &MirType,
    consts: &FastMap<&str, ConstVal>,
    rodata: &mut Vec<Vec<u8>>,
    rodata_dedup: &mut FastMap<Vec<u8>, u32>,
    errs: &mut Vec<Diagnostic>,
) -> Option<ConstVal> {
    let node = ast.expr(eid);
    match &node.kind {
        ExprKind::IntLit { value, suffix } => {
            let p = if let Some(suf) = suffix.as_deref() {
                match PrimType::from_name(suf) {
                    Some(sp) if sp.is_int() => sp,
                    _ => {
                        errs.push(Diagnostic::err("E_LIT_SUFFIX", format!("invalid integer literal suffix '{}' in const", suf), node.span));
                        return None;
                    }
                }
            } else {
                match expected_ty {
                    MirType::Prim(hp) if hp.is_int() => *hp,
                    _ => PrimType::U64,
                }
            };
            if *value > prim_int_max_u64(p) {
                errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("integer literal {} overflows {:?} in const", value, p), node.span));
                return None;
            }
            Some(ConstVal::Int(p, *value))
        }
        ExprKind::FloatLit { value, is_f32 } => {
            let p = if *is_f32 || matches!(expected_ty, MirType::Prim(PrimType::F32)) { PrimType::F32 } else { PrimType::F64 };
            let bits = if p == PrimType::F32 { (*value as f32).to_bits() as u64 } else { value.to_bits() };
            Some(ConstVal::Float(p, bits))
        }
        ExprKind::BoolLit(b) => Some(ConstVal::Bool(*b)),
        ExprKind::ByteStrLit(bytes) => {
            let id = intern_rodata(bytes, rodata, rodata_dedup);
            Some(ConstVal::Slice { elem: PrimType::U8, rodata_id: id, len: bytes.len() as u64 })
        }
        ExprKind::ArrayLit(elems) => {
            let elem_prim = match expected_ty {
                MirType::Slice { elem, .. } => *elem,
                MirType::MutSlice { .. } => {
                    errs.push(Diagnostic::err("E_TYPE_MISMATCH", "const slice literal is read-only (.rodata) and requires Slice<T>, not MutSlice<T>", node.span));
                    return None;
                }
                _ => {
                    errs.push(Diagnostic::err("E_TYPE_MISMATCH", "const array literal requires an explicit Slice<T> type annotation", node.span));
                    return None;
                }
            };
            let elem_ty = MirType::Prim(elem_prim);
            let elem_sz = elem_prim.byte_size().max(1) as usize;
            let mut bytes = Vec::with_capacity(elems.len().saturating_mul(elem_sz));
            for &el_id in elems {
                let cv = eval_const_expr(ast, el_id, &elem_ty, consts, rodata, rodata_dedup, errs)?;
                if !const_val_matches_type(&cv, &elem_ty) {
                    errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("const slice element type mismatch: expected {:?}, got {:?}", elem_ty, const_val_type(&cv)),
                        ast.expr(el_id).span,
                    ));
                    return None;
                }
                match (elem_prim, cv) {
                    (PrimType::U8, ConstVal::Int(_, v)) => bytes.push(v as u8),
                    (PrimType::Bool, ConstVal::Bool(b)) => bytes.push(if b { 1 } else { 0 }),
                    (PrimType::I32 | PrimType::U32, ConstVal::Int(_, v)) => bytes.extend_from_slice(&(v as u32).to_le_bytes()),
                    (PrimType::I64 | PrimType::U64, ConstVal::Int(_, v)) => bytes.extend_from_slice(&v.to_le_bytes()),
                    (PrimType::F32, ConstVal::Float(_, bits)) => bytes.extend_from_slice(&(bits as u32).to_le_bytes()),
                    (PrimType::F64, ConstVal::Float(_, bits)) => bytes.extend_from_slice(&bits.to_le_bytes()),
                    _ => {
                        errs.push(Diagnostic::err("E_CONST_EVAL", format!("unsupported const slice element type {:?}", elem_prim), ast.expr(el_id).span));
                        return None;
                    }
                }
            }
            let id = intern_rodata(&bytes, rodata, rodata_dedup);
            Some(ConstVal::Slice { elem: elem_prim, rodata_id: id, len: elems.len() as u64 })
        }
        ExprKind::Ident(name) => {
            if let Some(cv) = consts.get(name.as_str()) {
                Some(cv.clone())
            } else {
                errs.push(Diagnostic::err("E_CONST_EVAL", format!("undefined constant '{}' in const expression", name), node.span));
                None
            }
        }
        ExprKind::Unary { op, expr } => {
            // Special-case signed MIN negated literals like `-2147483648i32` / `-9223372036854775808i64` (#18).
            if *op == UnaryOp::Neg {
                if let ExprKind::IntLit { value, suffix } = &ast.expr(*expr).kind {
                    let p = if let Some(suf) = suffix.as_deref() {
                        match PrimType::from_name(suf) {
                            Some(sp) if sp.is_int() => sp,
                            _ => {
                                errs.push(Diagnostic::err("E_LIT_SUFFIX", format!("invalid integer literal suffix '{}' in const", suf), node.span));
                                return None;
                            }
                        }
                    } else {
                        match expected_ty {
                            MirType::Prim(hp) if hp.is_int() => *hp,
                            _ => PrimType::I64,
                        }
                    };
                    if !p.is_signed() {
                        errs.push(Diagnostic::err("E_UNARY_INVALID_TYPE", format!("cannot negate unsigned {:?} literal in const", p), node.span));
                        return None;
                    }
                    let max_neg = match p {
                        PrimType::I32 => (i32::MAX as u64) + 1,
                        PrimType::I64 => (i64::MAX as u64) + 1,
                        _ => 0,
                    };
                    if *value > max_neg {
                        errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("negated integer literal -{} overflows {:?} in const", value, p), node.span));
                        return None;
                    }
                    let neg_bits = if p == PrimType::I32 {
                        ((*value as u32).wrapping_neg()) as u64
                    } else {
                        value.wrapping_neg()
                    };
                    return Some(ConstVal::Int(p, neg_bits));
                }
            }
            let v = eval_const_expr(ast, *expr, expected_ty, consts, rodata, rodata_dedup, errs)?;
            match (*op, v) {
                (UnaryOp::Neg, ConstVal::Int(p, x)) if p.is_signed() => {
                    let v128 = -const_int_to_i128(p, x);
                    let (lo, hi) = prim_int_bounds_i128(p);
                    if v128 < lo || v128 > hi {
                        errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("negation overflows {:?} in const", p), node.span));
                        return None;
                    }
                    Some(ConstVal::Int(p, wrap_const_int(p, v128)))
                }
                (UnaryOp::BitNot, ConstVal::Int(p, x)) => Some(ConstVal::Int(p, wrap_const_int(p, !const_int_to_i128(p, x)))),
                (UnaryOp::Not, ConstVal::Bool(b)) => Some(ConstVal::Bool(!b)),
                (UnaryOp::Neg, ConstVal::Float(PrimType::F32, bits)) => Some(ConstVal::Float(PrimType::F32, (-f32::from_bits(bits as u32)).to_bits() as u64)),
                (UnaryOp::Neg, ConstVal::Float(PrimType::F64, bits)) => Some(ConstVal::Float(PrimType::F64, (-f64::from_bits(bits)).to_bits())),
                _ => {
                    errs.push(Diagnostic::err("E_CONST_EVAL", "unsupported unary op in const expression", node.span));
                    None
                }
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (lv, rv) = if is_unsuffixed_const_int(ast, *lhs) && !is_unsuffixed_const_int(ast, *rhs) {
                let rv = eval_const_expr(ast, *rhs, expected_ty, consts, rodata, rodata_dedup, errs)?;
                let r_ty = const_val_type(&rv);
                let lv = eval_const_expr(ast, *lhs, &r_ty, consts, rodata, rodata_dedup, errs)?;
                (lv, rv)
            } else {
                let lv = eval_const_expr(ast, *lhs, expected_ty, consts, rodata, rodata_dedup, errs)?;
                let l_ty = const_val_type(&lv);
                let rv = eval_const_expr(ast, *rhs, &l_ty, consts, rodata, rodata_dedup, errs)?;
                (lv, rv)
            };
            match (lv, rv) {
                (ConstVal::Int(p1, a), ConstVal::Int(p2, b)) => {
                    if p1 != p2 {
                        errs.push(Diagnostic::err(
                            "E_TYPE_MISMATCH",
                            format!("const binary op {:?} requires matching integer types, got {:?} and {:?}", op, p1, p2),
                            node.span,
                        ));
                        return None;
                    }
                    let ai = const_int_to_i128(p1, a);
                    let bi = const_int_to_i128(p1, b);
                    let (lo, hi) = prim_int_bounds_i128(p1);
                    let check_range = |v: i128, errs: &mut Vec<Diagnostic>| -> Option<ConstVal> {
                        if v < lo || v > hi {
                            errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("const expression result {} overflows {:?}", v, p1), node.span));
                            None
                        } else {
                            Some(ConstVal::Int(p1, wrap_const_int(p1, v)))
                        }
                    };
                    match op {
                        BinOp::Add => check_range(ai.saturating_add(bi), errs),
                        BinOp::Sub => check_range(ai.saturating_sub(bi), errs),
                        BinOp::Mul => {
                            let Some(prod) = ai.checked_mul(bi) else {
                                errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("const multiplication overflows {:?}", p1), node.span));
                                return None;
                            };
                            check_range(prod, errs)
                        }
                        BinOp::AddWrap => Some(ConstVal::Int(p1, wrap_const_int(p1, ai.wrapping_add(bi)))),
                        BinOp::SubWrap => Some(ConstVal::Int(p1, wrap_const_int(p1, ai.wrapping_sub(bi)))),
                        BinOp::MulWrap => Some(ConstVal::Int(p1, wrap_const_int(p1, ai.wrapping_mul(bi)))),
                        BinOp::Div if bi != 0 => {
                            if p1.is_signed() && ai == lo && bi == -1 {
                                errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("const division overflows {:?}", p1), node.span));
                                return None;
                            }
                            Some(ConstVal::Int(p1, wrap_const_int(p1, ai / bi)))
                        }
                        BinOp::Rem if bi != 0 => {
                            if p1.is_signed() && ai == lo && bi == -1 {
                                errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("const remainder overflows {:?}", p1), node.span));
                                return None;
                            } else {
                                Some(ConstVal::Int(p1, wrap_const_int(p1, ai % bi)))
                            }
                        }
                        BinOp::BitAnd => Some(ConstVal::Int(p1, wrap_const_int(p1, ai & bi))),
                        BinOp::BitOr => Some(ConstVal::Int(p1, wrap_const_int(p1, ai | bi))),
                        BinOp::BitXor => Some(ConstVal::Int(p1, wrap_const_int(p1, ai ^ bi))),
                        BinOp::Shl => {
                            let sh = (b & if matches!(p1, PrimType::I32 | PrimType::U32) { 31 } else if p1 == PrimType::U8 { 7 } else { 63 }) as u32;
                            Some(ConstVal::Int(p1, wrap_const_int(p1, (a.wrapping_shl(sh)) as i128)))
                        }
                        BinOp::Shr => {
                            let sh = (b & if matches!(p1, PrimType::I32 | PrimType::U32) { 31 } else if p1 == PrimType::U8 { 7 } else { 63 }) as u32;
                            let res = if p1.is_signed() {
                                if p1 == PrimType::I32 { ((a as i32) >> sh) as u32 as u64 } else { ((a as i64) >> sh) as u64 }
                            } else {
                                a.wrapping_shr(sh)
                            };
                            Some(ConstVal::Int(p1, wrap_const_int(p1, const_int_to_i128(p1, res))))
                        }
                        BinOp::Eq => Some(ConstVal::Bool(ai == bi)),
                        BinOp::Ne => Some(ConstVal::Bool(ai != bi)),
                        BinOp::Lt => Some(ConstVal::Bool(ai < bi)),
                        BinOp::Le => Some(ConstVal::Bool(ai <= bi)),
                        BinOp::Gt => Some(ConstVal::Bool(ai > bi)),
                        BinOp::Ge => Some(ConstVal::Bool(ai >= bi)),
                        _ => {
                            errs.push(Diagnostic::err("E_CONST_EVAL", "unsupported binary op in const expression", node.span));
                            None
                        }
                    }
                }
                (ConstVal::Float(p1, a_bits), ConstVal::Float(p2, b_bits)) if p1 == p2 => {
                    let res_bits = if p1 == PrimType::F32 {
                        let a = f32::from_bits(a_bits as u32);
                        let b = f32::from_bits(b_bits as u32);
                        let r = match op {
                            BinOp::Add => a + b,
                            BinOp::Sub => a - b,
                            BinOp::Mul => a * b,
                            BinOp::Div if b != 0.0f32 => a / b,
                            _ => {
                                errs.push(Diagnostic::err("E_CONST_EVAL", "unsupported float binary op in const expression", node.span));
                                return None;
                            }
                        };
                        r.to_bits() as u64
                    } else {
                        let a = f64::from_bits(a_bits);
                        let b = f64::from_bits(b_bits);
                        let r = match op {
                            BinOp::Add => a + b,
                            BinOp::Sub => a - b,
                            BinOp::Mul => a * b,
                            BinOp::Div if b != 0.0 => a / b,
                            _ => {
                                errs.push(Diagnostic::err("E_CONST_EVAL", "unsupported float binary op in const expression", node.span));
                                return None;
                            }
                        };
                        r.to_bits()
                    };
                    Some(ConstVal::Float(p1, res_bits))
                }
                (ConstVal::Bool(a), ConstVal::Bool(b)) => match op {
                    BinOp::And => Some(ConstVal::Bool(a && b)),
                    BinOp::Or => Some(ConstVal::Bool(a || b)),
                    BinOp::Eq => Some(ConstVal::Bool(a == b)),
                    BinOp::Ne => Some(ConstVal::Bool(a != b)),
                    _ => {
                        errs.push(Diagnostic::err("E_CONST_EVAL", "unsupported boolean op in const expression", node.span));
                        None
                    }
                },
                (lv_other, rv_other) => {
                    errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("invalid operands {:?} and {:?} for binary op {:?} in const expression", const_val_type(&lv_other), const_val_type(&rv_other), op),
                        node.span,
                    ));
                    None
                }
            }
        }
        _ => {
            errs.push(Diagnostic::err("E_CONST_EVAL", "expression is not a compile-time constant", node.span));
            None
        }
    }
}

fn intern_rodata(
    bytes: &[u8],
    rodata: &mut Vec<Vec<u8>>,
    dedup: &mut FastMap<Vec<u8>, u32>,
) -> u32 {
    if let Some(&id) = dedup.get(bytes) {
        return id;
    }
    let id = rodata.len() as u32;
    rodata.push(bytes.to_vec());
    dedup.insert(bytes.to_vec(), id);
    id
}

fn lower_theorem(ast: &AstArena, th: &TheoremDef, errs: &mut Vec<Diagnostic>) -> Option<MirTheorem> {
    let mut expect_err = None;
    for a in &th.attrs {
        if let Attr::ExpectErr { code, .. } = a {
            expect_err = Some(code.clone());
        }
    }
    let kind = match (&th.goal, &th.tactic) {
        (TheoremGoal::Dbm { hyps, goal_a, goal_b, goal_c }, TheoremTactic::DbmDecide) => {
            MirTheoremKind::DbmEntail {
                hyps: hyps.clone(),
                goal_a: *goal_a,
                goal_b: *goal_b,
                goal_c: *goal_c,
            }
        }
        (TheoremGoal::Eq { lhs, rhs }, TheoremTactic::Refl) => {
            let ls = format_nat_expr(ast, *lhs, errs)?;
            let rs = format_nat_expr(ast, *rhs, errs)?;
            MirTheoremKind::NatEq { lhs_expr: ls, rhs_expr: rs }
        }
        (TheoremGoal::Eq { lhs, rhs }, TheoremTactic::BvNorm) => {
            let mut vars = Vec::new();
            let mut width: Option<u8> = None;
            for p in &th.params {
                let pw = match p.ty.name.as_str() {
                    "u32" | "i32" | "BitVec32" => 32u8,
                    "u64" | "i64" | "BitVec64" => 64u8,
                    other => {
                        errs.push(Diagnostic::err("E_THEOREM_BV_TYPE", format!("bv_norm theorem parameter '{}' must be u32/i32/u64/i64, got '{}'", p.name, other), p.span));
                        return None;
                    }
                };
                if let Some(w) = width {
                    if w != pw {
                        errs.push(Diagnostic::err("E_THEOREM_BV_WIDTH", format!("mixed BitVec widths {} and {} in theorem '{}'", w, pw, th.name), p.span));
                        return None;
                    }
                } else {
                    width = Some(pw);
                }
                vars.push(p.name.clone());
            }
            let w = width.unwrap_or(64);
            let l = lower_bv_expr(ast, *lhs, &vars, w, errs)?;
            let r = lower_bv_expr(ast, *rhs, &vars, w, errs)?;
            MirTheoremKind::BvIdentity { width: w, vars, lhs: l, rhs: r }
        }
        _ => {
            errs.push(Diagnostic::err("E_THEOREM_GOAL_TACTIC", format!("tactic {:?} does not match goal in theorem '{}'", th.tactic, th.name), th.span));
            return None;
        }
    };
    Some(MirTheorem { name: th.name.clone(), kind, expect_err, span: th.span })
}

fn format_nat_expr(ast: &AstArena, eid: ExprId, errs: &mut Vec<Diagnostic>) -> Option<String> {
    let n = ast.expr(eid);
    match &n.kind {
        ExprKind::IntLit { value, .. } => Some(value.to_string()),
        ExprKind::Binary { op: BinOp::Add | BinOp::AddWrap, lhs, rhs } => {
            Some(format!("({} + {})", format_nat_expr(ast, *lhs, errs)?, format_nat_expr(ast, *rhs, errs)?))
        }
        ExprKind::Binary { op: BinOp::Mul | BinOp::MulWrap, lhs, rhs } => {
            Some(format!("({} * {})", format_nat_expr(ast, *lhs, errs)?, format_nat_expr(ast, *rhs, errs)?))
        }
        _ => {
            errs.push(Diagnostic::err("E_THEOREM_NAT_EXPR", "refl theorem supports Nat literals with + and *", n.span));
            None
        }
    }
}

fn lower_bv_expr(ast: &AstArena, eid: ExprId, vars: &[String], width: u8, errs: &mut Vec<Diagnostic>) -> Option<MirBvExpr> {
    let n = ast.expr(eid);
    match &n.kind {
        ExprKind::Ident(s) => {
            if let Some(pos) = vars.iter().position(|v| v == s) {
                Some(MirBvExpr::Var(pos))
            } else {
                errs.push(Diagnostic::err("E_UNDEF_VAR", format!("undefined theorem variable '{}'", s), n.span));
                None
            }
        }
        ExprKind::IntLit { value, suffix } => {
            if let Some(suf) = suffix {
                let sw = match suf.as_str() { "u32" | "i32" => 32, "u64" | "i64" => 64, _ => 0 };
                if sw != width {
                    errs.push(Diagnostic::err("E_THEOREM_BV_WIDTH", format!("literal suffix '{}' mismatches theorem width {}", suf, width), n.span));
                    return None;
                }
            }
            let mask = if width == 32 { 0xFFFF_FFFF } else { u64::MAX };
            Some(MirBvExpr::Const(*value & mask))
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let l = Box::new(lower_bv_expr(ast, *lhs, vars, width, errs)?);
            let r = Box::new(lower_bv_expr(ast, *rhs, vars, width, errs)?);
            Some(match op {
                BinOp::Add | BinOp::AddWrap => MirBvExpr::Add(l, r),
                BinOp::Sub | BinOp::SubWrap => MirBvExpr::Sub(l, r),
                BinOp::Mul | BinOp::MulWrap => MirBvExpr::Mul(l, r),
                BinOp::BitAnd => MirBvExpr::And(l, r),
                BinOp::BitOr => MirBvExpr::Or(l, r),
                BinOp::BitXor => MirBvExpr::Xor(l, r),
                BinOp::Shl => MirBvExpr::Shl(l, r),
                BinOp::Shr => MirBvExpr::Shr(l, r),
                other => {
                    errs.push(Diagnostic::err("E_THEOREM_BV_OP", format!("unsupported bv_norm operator {:?}", other), n.span));
                    return None;
                }
            })
        }
        _ => {
            errs.push(Diagnostic::err("E_THEOREM_BV_EXPR", "unsupported expression in bv_norm theorem", n.span));
            None
        }
    }
}

fn parse_array_len_lit(s: &str) -> Option<u32> {
    let clean = s.replace('_', "");
    let stripped = clean
        .strip_suffix("u64")
        .or_else(|| clean.strip_suffix("u32"))
        .or_else(|| clean.strip_suffix("i64"))
        .or_else(|| clean.strip_suffix("i32"))
        .unwrap_or(&clean);
    let v = if let Some(hex) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()?
    } else if let Some(bin) = stripped.strip_prefix("0b").or_else(|| stripped.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok()?
    } else {
        stripped.parse::<u64>().ok()?
    };
    u32::try_from(v).ok()
}

fn resolve_type_names(
    te: &TypeExpr,
    struct_names: &HashSet<&str>,
    enums: &HashSet<&str>,
    prov: Provenance,
    errs: &mut Vec<Diagnostic>,
) -> MirType {
    if let Some(p) = PrimType::from_name(&te.name) {
        return MirType::Prim(p);
    }
    if let Some(sv) = SimdType::from_alias(&te.name) {
        return MirType::Simd(sv);
    }
    match te.name.as_str() {
        "simd" => {
            if te.args.len() == 2 {
                if let (Some(elem), Ok(lanes)) = (PrimType::from_name(&te.args[0].name), te.args[1].name.parse::<u8>()) {
                    return MirType::Simd(SimdType { elem, lanes });
                }
            }
            errs.push(Diagnostic::err("E_TYPE_SIMD", "invalid simd<T, N> type", te.span));
            MirType::Prim(PrimType::Void)
        }
        "Slice" => {
            let elem = match te.args.first().and_then(|a| PrimType::from_name(&a.name)) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_TYPE_SLICE_ELEM",
                        format!("invalid or unknown Slice element type in '{:?}'", te.args.first().map(|a| &a.name)),
                        te.span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            MirType::Slice { elem, region: te.region.clone(), prov }
        }
        "MutSlice" => {
            let elem = match te.args.first().and_then(|a| PrimType::from_name(&a.name)) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_TYPE_SLICE_ELEM",
                        format!("invalid or unknown MutSlice element type in '{:?}'", te.args.first().map(|a| &a.name)),
                        te.span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            MirType::MutSlice { elem, region: te.region.clone(), prov }
        }
        "Table" => {
            let sn = te.args.first().map(|a| a.name.clone()).unwrap_or_default();
            MirType::Table { struct_name: sn, region: te.region.clone(), prov }
        }
        "Arena" => MirType::Arena(te.region.clone()),
        "ExtentPool" => MirType::ExtentPool(te.region.clone()),
        "__array" => {
            if te.args.len() != 2 {
                errs.push(Diagnostic::err("E_ARRAY_LEN_INVALID", "malformed inline array type `[T; N]`", te.span));
                return MirType::Prim(PrimType::Void);
            }
            let elem = match PrimType::from_name(&te.args[0].name) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_ARRAY_ELEM_TYPE",
                        format!("inline array element type '{}' must be a non-void primitive", te.args[0].name),
                        te.args[0].span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            let len = match parse_array_len_lit(&te.args[1].name) {
                Some(l) if (1..=4096).contains(&l) => l,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_ARRAY_LEN_INVALID",
                        format!("inline array length '{}' must be an integer in 1..=4096", te.args[1].name),
                        te.args[1].span,
                    ));
                    1
                }
            };
            MirType::Array { elem, len }
        }
        other => {
            if struct_names.contains(other) {
                MirType::Struct(other.to_string())
            } else if enums.contains(other) {
                MirType::Enum(other.to_string())
            } else {
                errs.push(Diagnostic::err("E_TYPE_UNKNOWN", format!("unknown type '{}'", other), te.span));
                MirType::Prim(PrimType::I64)
            }
        }
    }
}

fn resolve_type_full(
    te: &TypeExpr,
    structs: &BTreeMap<String, SoaLayout>,
    struct_layouts: &BTreeMap<String, MirStructLayout>,
    enums: &HashSet<&str>,
    prov: Provenance,
    errs: &mut Vec<Diagnostic>,
) -> MirType {
    if let Some(p) = PrimType::from_name(&te.name) {
        return MirType::Prim(p);
    }
    if let Some(sv) = SimdType::from_alias(&te.name) {
        return MirType::Simd(sv);
    }
    match te.name.as_str() {
        "simd" => {
            if te.args.len() == 2 {
                if let (Some(elem), Ok(lanes)) = (PrimType::from_name(&te.args[0].name), te.args[1].name.parse::<u8>()) {
                    return MirType::Simd(SimdType { elem, lanes });
                }
            }
            errs.push(Diagnostic::err("E_TYPE_SIMD", "invalid simd<T, N> type", te.span));
            MirType::Prim(PrimType::Void)
        }
        "Slice" => {
            let elem = match te.args.first().and_then(|a| PrimType::from_name(&a.name)) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_TYPE_SLICE_ELEM",
                        format!("invalid or unknown Slice element type in '{:?}'", te.args.first().map(|a| &a.name)),
                        te.span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            MirType::Slice { elem, region: te.region.clone(), prov }
        }
        "MutSlice" => {
            let elem = match te.args.first().and_then(|a| PrimType::from_name(&a.name)) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_TYPE_SLICE_ELEM",
                        format!("invalid or unknown MutSlice element type in '{:?}'", te.args.first().map(|a| &a.name)),
                        te.span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            MirType::MutSlice { elem, region: te.region.clone(), prov }
        }
        "Table" => {
            let sn = te.args.first().map(|a| a.name.clone()).unwrap_or_default();
            if !structs.contains_key(&sn) {
                errs.push(Diagnostic::err("E_LAW1_TABLE_ELEM", format!("Table<{}> requires a flat non-recursive struct", sn), te.span));
            }
            MirType::Table { struct_name: sn, region: te.region.clone(), prov }
        }
        "Arena" => MirType::Arena(te.region.clone()),
        "ExtentPool" => MirType::ExtentPool(te.region.clone()),
        "__array" => {
            if te.args.len() != 2 {
                errs.push(Diagnostic::err("E_ARRAY_LEN_INVALID", "malformed inline array type `[T; N]`", te.span));
                return MirType::Prim(PrimType::Void);
            }
            let elem = match PrimType::from_name(&te.args[0].name) {
                Some(p) if p != PrimType::Void => p,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_ARRAY_ELEM_TYPE",
                        format!("inline array element type '{}' must be a non-void primitive", te.args[0].name),
                        te.args[0].span,
                    ));
                    return MirType::Prim(PrimType::Void);
                }
            };
            let len = match parse_array_len_lit(&te.args[1].name) {
                Some(l) if (1..=4096).contains(&l) => l,
                _ => {
                    errs.push(Diagnostic::err(
                        "E_ARRAY_LEN_INVALID",
                        format!("inline array length '{}' must be an integer in 1..=4096", te.args[1].name),
                        te.args[1].span,
                    ));
                    1
                }
            };
            MirType::Array { elem, len }
        }
        other => {
            if struct_layouts.contains_key(other) || structs.contains_key(other) {
                MirType::Struct(other.to_string())
            } else if enums.contains(other) {
                MirType::Enum(other.to_string())
            } else {
                errs.push(Diagnostic::err("E_TYPE_UNKNOWN", format!("unknown type '{}'", other), te.span));
                MirType::Prim(PrimType::I64)
            }
        }
    }
}

struct FnLower<'a> {
    ast: &'a AstArena,
    struct_defs: &'a HashMap<&'a str, &'a StructDef>,
    structs: &'a BTreeMap<String, SoaLayout>,
    struct_layouts: &'a BTreeMap<String, MirStructLayout>,
    enums: &'a HashSet<&'a str>,
    enum_tags: &'a HashMap<String, Vec<String>>,
    enum_layouts: &'a BTreeMap<String, MirEnumLayout>,
    const_vals: &'a FastMap<&'a str, ConstVal>,
    externs: &'a BTreeMap<String, MirExternFn>,
    fn_id_map: &'a FastMap<&'a str, usize>,
    fn_sigs: &'a [FnSig],
    rodata: &'a mut Vec<Vec<u8>>,
    rodata_dedup: &'a mut FastMap<Vec<u8>, u32>,
    errs: &'a mut Vec<Diagnostic>,
    vreg_types: Vec<MirType>,
    vreg_names: HashMap<VReg, String>,
    /// SROA local struct field map: struct-typed `VReg` -> `(field_name -> field_vreg)`
    struct_fields: HashMap<VReg, HashMap<String, VReg>>,
    /// `inout` value parameters (`Struct`, `Prim` scalars, unit/payload `Enum`) to write back before every `Return`
    inout_value_params: Vec<(VReg, MirType)>,
    /// Flat push/pop local variable scope stack: `(name, vreg, is_mut)`
    vars: Vec<(&'a str, VReg, bool)>,
    /// Active lexical `lease(...)` scopes to unwind in reverse order before every `return`/`break`/`continue`
    lexical_leases: Vec<(Vec<VReg>, Span)>,
    /// Active lexical `arena ... { ... }` scopes to destroy (`SYS_munmap` / stack release) on scope exit & unwind
    lexical_arenas: Vec<(VReg, String, Span)>,
    /// Wave-22: Active lexical `extent_pool ... { ... }` scopes to destroy (`SYS_munmap` + close FDs) on exit & unwind
    lexical_extent_pools: Vec<(VReg, String, Span)>,
    /// Active loop targets `(continue_bb, break_bb, lease_depth, arena_depth, pool_depth)`
    loop_stack: Vec<(BlockId, BlockId, usize, usize, usize)>,
    blocks: Vec<MirBlock>,
    cur_bb: BlockId,
    next_alias: u32,
    cur_ret_ty: MirType,
    /// v0.9 (#8): Tracks whether the immediately lowered expression was a non-void `@must_use` call.
    last_expr_must_use: Option<(String, Span)>,
}

impl<'a> FnLower<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        ast: &'a AstArena,
        struct_defs: &'a HashMap<&'a str, &'a StructDef>,
        structs: &'a BTreeMap<String, SoaLayout>,
        struct_layouts: &'a BTreeMap<String, MirStructLayout>,
        enums: &'a HashSet<&'a str>,
        enum_tags: &'a HashMap<String, Vec<String>>,
        enum_layouts: &'a BTreeMap<String, MirEnumLayout>,
        const_vals: &'a FastMap<&'a str, ConstVal>,
        externs: &'a BTreeMap<String, MirExternFn>,
        fn_id_map: &'a FastMap<&'a str, usize>,
        fn_sigs: &'a [FnSig],
        rodata: &'a mut Vec<Vec<u8>>,
        rodata_dedup: &'a mut FastMap<Vec<u8>, u32>,
        errs: &'a mut Vec<Diagnostic>,
    ) -> Self {
        let mut blocks = Vec::with_capacity(4);
        blocks.push(MirBlock { id: 0, insts: Vec::with_capacity(32), term: MirTerm::Goto(u32::MAX) });
        Self {
            ast, struct_defs, structs, struct_layouts, enums, enum_tags, enum_layouts, const_vals,
            externs, fn_id_map, fn_sigs, rodata, rodata_dedup, errs,
            vreg_types: Vec::with_capacity(32),
            vreg_names: HashMap::new(),
            struct_fields: HashMap::new(),
            inout_value_params: Vec::new(),
            vars: Vec::with_capacity(16),
            lexical_leases: Vec::new(),
            lexical_arenas: Vec::new(),
            lexical_extent_pools: Vec::new(),
            loop_stack: Vec::new(),
            blocks,
            cur_bb: 0,
            next_alias: 1,
            cur_ret_ty: MirType::Prim(PrimType::Void),
            last_expr_must_use: None,
        }
    }

    #[inline]
    fn lookup_var(&self, name: &str) -> Option<(VReg, bool)> {
        for &(k, vr, is_mut) in self.vars.iter().rev() {
            if k == name {
                return Some((vr, is_mut));
            }
        }
        None
    }

    fn alloc_vreg(&mut self, ty: MirType, name: Option<&str>) -> VReg {
        let r = self.vreg_types.len() as VReg;
        self.vreg_types.push(ty);
        if let Some(n) = name {
            self.vreg_names.insert(r, n.to_string());
        }
        r
    }

    fn new_block(&mut self) -> BlockId {
        let id = self.blocks.len() as BlockId;
        self.blocks.push(MirBlock { id, insts: Vec::with_capacity(8), term: MirTerm::Goto(u32::MAX) });
        id
    }

    fn is_unterminated(&self, bb: BlockId) -> bool {
        matches!(self.blocks[bb as usize].term, MirTerm::Goto(u32::MAX))
    }

    fn emit(&mut self, inst: MirInst) {
        if !self.is_unterminated(self.cur_bb) {
            let dead = self.new_block();
            self.cur_bb = dead;
        }
        self.blocks[self.cur_bb as usize].insts.push(inst);
    }

    fn terminate(&mut self, term: MirTerm) {
        if self.is_unterminated(self.cur_bb) {
            self.blocks[self.cur_bb as usize].term = term;
        }
    }

    fn lower_fn(&mut self, f: &'a FnDef) -> MirFn {
        let mut verify_mode = VerifyMode::Strict;
        let mut fast_math = false;
        let mut export_sym = None;
        let mut unroll_hint = None;
        let mut simd_width_hint = None;
        let mut must_use = false;
        let mut is_test = false;
        let mut expect_trap = false;
        let mut expect_err = None;
        for a in &f.attrs {
            match a {
                Attr::Verify(m, _) => verify_mode = *m,
                Attr::FastMath(_) => fast_math = true,
                Attr::Export(s, _) => export_sym = Some(s.clone()),
                Attr::Unroll(u, _) => unroll_hint = Some(*u),
                Attr::SimdWidth(w, _) => simd_width_hint = Some(*w),
                Attr::Inline(_) => {}
                Attr::MustUse(_) => must_use = true,
                Attr::Test(_) => is_test = true,
                Attr::ExpectTrap(_) => expect_trap = true,
                Attr::ExpectErr { code, line, col, .. } => expect_err = Some((code.clone(), *line, *col)),
            }
        }

        let mut params = Vec::with_capacity(f.params.len());
        let mut struct_params_to_unpack: Vec<(VReg, String, bool)> = Vec::new();
        for p in &f.params {
            let alias_id = self.next_alias;
            self.next_alias += 1;
            let param_prov = if p.is_inout { Provenance::Owned(alias_id) } else { Provenance::ExternMayAlias };
            let ty = resolve_type_full(&p.ty, self.structs, self.struct_layouts, self.enums, param_prov, self.errs);
            let ty = match ty {
                MirType::Arena(None) => MirType::Arena(Some(p.name.clone())),
                MirType::ExtentPool(None) => MirType::ExtentPool(Some(p.name.clone())),
                other => other,
            };
            if matches!(ty, MirType::ExtentPool(_)) && !p.is_inout {
                self.errs.push(Diagnostic::err(
                    "E_EXTENT_POOL_PLACEMENT",
                    format!("parameter '{}' of type ExtentPool must be passed as `inout ExtentPool`", p.name),
                    p.span,
                ));
            }
            let vreg = self.alloc_vreg(ty.clone(), Some(&p.name));
            let len_vreg = if matches!(ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                let lv = self.alloc_vreg(MirType::Prim(PrimType::U64), Some(&format!("{}.len", p.name)));
                Some(lv)
            } else { None };
            if let MirType::Struct(ref sn) = ty {
                struct_params_to_unpack.push((vreg, sn.clone(), p.is_inout));
            } else if p.is_inout && is_value_inout_ty(&ty) {
                self.inout_value_params.push((vreg, ty.clone()));
            }
            // v0.9 (#16 Carbon P0-TRAP #3): keep by-value `mut` parameter `p.vreg` as an immutable entry
            // snapshot by copying into a mutable local vreg so `ensures(...)` always references pre-call values!
            let var_vreg = if p.is_mut && !p.is_inout && !matches!(ty, MirType::Struct(_)) {
                let lv = self.alloc_vreg(ty.clone(), Some(&p.name));
                self.emit(MirInst::Copy { dst: lv, src: vreg, ty: ty.clone() });
                lv
            } else {
                vreg
            };
            self.vars.push((p.name.as_str(), var_vreg, p.is_mut || p.is_inout));
            let alias_class = if p.is_inout { AliasClass::NoAlias(alias_id) } else { AliasClass::MayAlias };
            params.push(MirParam {
                name: p.name.clone(),
                vreg,
                len_vreg,
                ty,
                is_inout: p.is_inout,
                alias_class,
            });
        }
        // Unpack internal Struct parameters into zero-overhead local SROA field vregs
        for (pvr, sn, is_inout) in struct_params_to_unpack {
            self.unpack_agg_into_sroa(pvr, pvr, &sn);
            if is_inout {
                self.inout_value_params.push((pvr, MirType::Struct(sn)));
            }
        }

        let ret_ty = resolve_type_full(&f.ret, self.structs, self.struct_layouts, self.enums, Provenance::Owned(0), self.errs);
        self.cur_ret_ty = ret_ty.clone();
        let requires: Vec<ContractExpr> = f.requires.iter().map(|&e| self.lower_contract(e)).collect();
        // v0.11 (#23): Allow post-state-only `ensures(...)` referencing `inout` parameters & struct fields
        // (verified strictly against final post-state VRegs at return in `prover.rs`!).
        let ensures: Vec<ContractExpr> = f.ensures.iter().map(|&e| self.lower_contract(e)).collect();

        for &s in &f.body {
            self.lower_stmt(s);
        }
        // Emit implicit inout value write-backs on void fallthrough before closing open blocks
        if self.is_unterminated(self.cur_bb) && ret_ty == MirType::Prim(PrimType::Void) && !self.inout_value_params.is_empty() {
            self.emit_inout_writebacks();
        }
        // F04: Compute reachable blocks from entry 0 and reject reachable non-void fallthrough!
        let nbb = self.blocks.len();
        let mut reach = vec![false; nbb];
        let mut q = std::collections::VecDeque::new();
        if nbb > 0 {
            reach[0] = true;
            q.push_back(0usize);
        }
        while let Some(bi) = q.pop_front() {
            match self.blocks[bi].term {
                MirTerm::Goto(t) if (t as usize) < nbb => {
                    if !reach[t as usize] { reach[t as usize] = true; q.push_back(t as usize); }
                }
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nbb && !reach[then_bb as usize] { reach[then_bb as usize] = true; q.push_back(then_bb as usize); }
                    if (else_bb as usize) < nbb && !reach[else_bb as usize] { reach[else_bb as usize] = true; q.push_back(else_bb as usize); }
                }
                _ => {}
            }
        }
        let mut missing_ret_reported = false;
        for (bi, b) in self.blocks.iter_mut().enumerate() {
            if matches!(b.term, MirTerm::Goto(u32::MAX)) {
                if reach[bi] && ret_ty != MirType::Prim(PrimType::Void) {
                    if !missing_ret_reported {
                        self.errs.push(Diagnostic::err(
                            "E_MISSING_RETURN",
                            format!("non-void function '{}' can fall through without returning {:?}", f.name, ret_ty),
                            f.span,
                        ));
                        missing_ret_reported = true;
                    }
                    b.term = MirTerm::Trap("missing return in non-void function");
                } else {
                    b.term = MirTerm::Return(None);
                }
            }
        }

        MirFn {
            name: f.name.clone(),
            params,
            ret_ty,
            effect: f.effect,
            verify_mode,
            fast_math,
            export_sym,
            unroll_hint,
            simd_width_hint,
            must_use,
            is_test,
            expect_trap,
            expect_err,
            requires,
            ensures,
            vreg_types: std::mem::take(&mut self.vreg_types),
            vreg_names: std::mem::take(&mut self.vreg_names),
            blocks: std::mem::take(&mut self.blocks),
            span: f.span,
        }
    }

    fn validate_contract_int_lit(&mut self, value: u64, suffix: Option<&str>, negated: bool, sp: Span) -> i128 {
        if let Some(suf) = suffix {
            let Some(p) = PrimType::from_name(suf) else {
                self.errs.push(Diagnostic::err("E_CONTRACT_INVALID", format!("invalid integer literal suffix '{}' in contract", suf), sp));
                return 0;
            };
            if !p.is_int() {
                self.errs.push(Diagnostic::err("E_CONTRACT_INVALID", format!("non-integer literal suffix '{}' in contract", suf), sp));
                return 0;
            }
            let fits = if negated {
                match p {
                    PrimType::I32 => value <= (i32::MAX as u64) + 1,
                    PrimType::I64 => value <= (i64::MAX as u64) + 1,
                    _ => false,
                }
            } else {
                match p {
                    PrimType::U8 => value <= u8::MAX as u64,
                    PrimType::I32 => value <= i32::MAX as u64,
                    PrimType::U32 => value <= u32::MAX as u64,
                    PrimType::I64 => value <= i64::MAX as u64,
                    PrimType::U64 => true,
                    _ => false,
                }
            };
            if !fits {
                self.errs.push(Diagnostic::err("E_CONTRACT_INVALID", format!("integer literal {}{}{} out of range for contract", if negated { "-" } else { "" }, value, suf), sp));
                return 0;
            }
        } else if negated && value > (i64::MAX as u64) + 1 {
            self.errs.push(Diagnostic::err("E_CONTRACT_INVALID", format!("negated integer literal -{} overflows i64 in contract", value), sp));
            return 0;
        }
        if negated { -(value as i128) } else { value as i128 }
    }

    fn infer_contract_const_ty(&self, eid: ExprId) -> Option<PrimType> {
        match &self.ast.expr(eid).kind {
            ExprKind::IntLit { suffix: Some(suf), .. } => PrimType::from_name(suf).filter(|p| p.is_int()),
            ExprKind::Ident(s) => match self.const_vals.get(s.as_str()) {
                Some(ConstVal::Int(p, _)) => Some(*p),
                _ => None,
            },
            ExprKind::Unary { op: UnaryOp::Neg, expr } => self.infer_contract_const_ty(*expr),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.infer_contract_const_ty(*lhs).or_else(|| self.infer_contract_const_ty(*rhs))
            }
            _ => None,
        }
    }

    fn lower_contract(&mut self, eid: ExprId) -> ContractExpr {
        let sp = self.ast.expr(eid).span;
        match &self.ast.expr(eid).kind {
            ExprKind::BoolLit(b) => ContractExpr::Bool(*b),
            ExprKind::IntLit { value, suffix } => {
                let v = self.validate_contract_int_lit(*value, suffix.as_deref(), false, sp);
                ContractExpr::Int(v)
            }
            ExprKind::FloatLit { value, is_f32 } => {
                if *is_f32 {
                    ContractExpr::Float { ty: PrimType::F32, bits: (*value as f32).to_bits() as u64 }
                } else {
                    ContractExpr::Float { ty: PrimType::F64, bits: value.to_bits() }
                }
            }
            ExprKind::Ident(s) => {
                if let Some(cv) = self.const_vals.get(s.as_str()) {
                    match cv {
                        ConstVal::Int(p, v) => ContractExpr::Int(const_int_to_i128(*p, *v)),
                        ConstVal::Float(p, bits) => ContractExpr::Float { ty: *p, bits: *bits },
                        ConstVal::Bool(b) => ContractExpr::Bool(*b),
                        _ => ContractExpr::Var(s.clone()),
                    }
                } else {
                    ContractExpr::Var(s.clone())
                }
            }
            ExprKind::Field { base, field } if field == "len" => {
                match &self.ast.expr(*base).kind {
                    ExprKind::Ident(s) => ContractExpr::Len(s.clone()),
                    // v0.9 (#21): Support `self.cells.len` (slice-typed struct parameter field length).
                    ExprKind::Field { base: inner, field: inner_field } => {
                        if let ExprKind::Ident(s) = &self.ast.expr(*inner).kind {
                            ContractExpr::FieldLen(s.clone(), inner_field.clone())
                        } else {
                            self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "unsupported nested field expression in contract", sp));
                            ContractExpr::Bool(false)
                        }
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "unsupported field expression in contract", sp));
                        ContractExpr::Bool(false)
                    }
                }
            }
            // v0.9 (#21): Support `self.w`, `self.h`, etc. (struct parameter field reference).
            ExprKind::Field { base, field } => {
                if let ExprKind::Ident(s) = &self.ast.expr(*base).kind {
                    ContractExpr::Field(s.clone(), field.clone())
                } else {
                    self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "unsupported field expression in contract", sp));
                    ContractExpr::Bool(false)
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.lower_contract(*lhs);
                let r = self.lower_contract(*rhs);
                // v0.11 (#43): Deterministically fold constant-only arithmetic in contracts
                // WITH strict integer type range validation (`E_LIT_OVERFLOW`) so `H * 4u64`
                // cannot silently become uncallable `2^64` and `H *% 4u64` cannot wrap to vacuous `0`!
                if let (ContractExpr::Int(a), ContractExpr::Int(b)) = (&l, &r) {
                    let is_arith = matches!(
                        op,
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                            | BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap
                            | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                    );
                    if is_arith {
                        let cty = self.infer_contract_const_ty(eid);
                        let (lo_b, hi_b) = match cty {
                            Some(p) => prim_int_bounds_i128(p),
                            None => (i64::MIN as i128, u64::MAX as i128),
                        };
                        let math_val = match op {
                            BinOp::Add | BinOp::AddWrap => a.checked_add(*b),
                            BinOp::Sub | BinOp::SubWrap => a.checked_sub(*b),
                            BinOp::Mul | BinOp::MulWrap => a.checked_mul(*b),
                            BinOp::Div if *b != 0 => a.checked_div(*b),
                            BinOp::Rem if *b != 0 => a.checked_rem(*b),
                            BinOp::BitAnd => Some(*a & *b),
                            BinOp::BitOr => Some(*a | *b),
                            BinOp::BitXor => Some(*a ^ *b),
                            BinOp::Shl if *b >= 0 && *b < 64 => {
                                let sh = *b as u32;
                                let shifted = a.wrapping_shl(sh);
                                if (shifted >> sh) == *a { Some(shifted) } else { None }
                            }
                            BinOp::Shr if *b >= 0 && *b < 64 => Some(*a >> (*b as u32)),
                            _ => None,
                        };
                        match math_val {
                            Some(v) if v >= lo_b && v <= hi_b => return ContractExpr::Int(v),
                            Some(v) => {
                                let ty_name = cty.map_or_else(|| "u64/i64".to_string(), |p| format!("{:?}", p));
                                self.errs.push(Diagnostic::err(
                                    "E_LIT_OVERFLOW",
                                    format!("contract constant expression result {} overflows {}", v, ty_name),
                                    sp,
                                ));
                                return ContractExpr::Bool(false);
                            }
                            None => {
                                self.errs.push(Diagnostic::err(
                                    "E_LIT_OVERFLOW",
                                    format!("contract constant arithmetic {:?} overflows or divides by zero", op),
                                    sp,
                                ));
                                return ContractExpr::Bool(false);
                            }
                        }
                    }
                    if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                        let bval = match op {
                            BinOp::Eq => a == b,
                            BinOp::Ne => a != b,
                            BinOp::Lt => a < b,
                            BinOp::Le => a <= b,
                            BinOp::Gt => a > b,
                            BinOp::Ge => a >= b,
                            _ => false,
                        };
                        return ContractExpr::Bool(bval);
                    }
                }
                // Carbon P0-TRAP #4: Symbolic (non-constant) wrapping arithmetic (`*%`, `+%`, `-%`)
                // MUST NEVER witness mathematical inequalities in contracts (e.g., `2^32 *% 2^32 == 0`).
                if matches!(op, BinOp::MulWrap | BinOp::AddWrap | BinOp::SubWrap) {
                    self.errs.push(Diagnostic::err(
                        "E_CONTRACT_UNSUPPORTED",
                        format!("symbolic wrapping operator {:?} is not allowed in contracts; use non-wrapping arithmetic (`*`, `+`, `-`) so wraparound cannot bypass bounds", op),
                        sp,
                    ));
                    return ContractExpr::Bool(false);
                }
                ContractExpr::Bin(*op, Box::new(l), Box::new(r))
            }
            ExprKind::Unary { op: UnaryOp::Neg, expr } => {
                if let ExprKind::IntLit { value, suffix } = &self.ast.expr(*expr).kind {
                    let v = self.validate_contract_int_lit(*value, suffix.as_deref(), true, sp);
                    ContractExpr::Int(v)
                } else if let ExprKind::FloatLit { value, is_f32 } = &self.ast.expr(*expr).kind {
                    if *is_f32 {
                        ContractExpr::Float { ty: PrimType::F32, bits: (-(*value as f32)).to_bits() as u64 }
                    } else {
                        ContractExpr::Float { ty: PrimType::F64, bits: (-*value).to_bits() }
                    }
                } else {
                    let inner = self.lower_contract(*expr);
                    match inner {
                        ContractExpr::Int(v) => ContractExpr::Int(-v),
                        ContractExpr::Float { ty: PrimType::F32, bits } => {
                            ContractExpr::Float { ty: PrimType::F32, bits: (-f32::from_bits(bits as u32)).to_bits() as u64 }
                        }
                        ContractExpr::Float { ty: PrimType::F64, bits } => {
                            ContractExpr::Float { ty: PrimType::F64, bits: (-f64::from_bits(bits)).to_bits() }
                        }
                        _ => {
                            self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "only negated constant integers or floats are supported in contracts", sp));
                            ContractExpr::Bool(false)
                        }
                    }
                }
            }
            _ => {
                self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "unsupported expression in requires/ensures contract", sp));
                ContractExpr::Bool(false)
            }
        }
    }

    fn types_compatible(actual: &MirType, expected: &MirType) -> bool {
        match (actual, expected) {
            (MirType::Prim(a), MirType::Prim(b)) => a == b,
            (MirType::Simd(a), MirType::Simd(b)) => a == b,
            (MirType::Slice { elem: a, .. }, MirType::Slice { elem: b, .. }) => a == b,
            (MirType::MutSlice { elem: a, .. }, MirType::Slice { elem: b, .. }) => a == b,
            (MirType::MutSlice { elem: a, .. }, MirType::MutSlice { elem: b, .. }) => a == b,
            (MirType::Table { struct_name: a, .. }, MirType::Table { struct_name: b, .. }) => a == b,
            (MirType::Arena(_), MirType::Arena(_)) => true,
            (MirType::ExtentPool(_), MirType::ExtentPool(_)) => true,
            (MirType::Array { elem: e1, len: l1 }, MirType::Array { elem: e2, len: l2 }) => e1 == e2 && l1 == l2,
            (MirType::Struct(a), MirType::Struct(b)) => a == b,
            (MirType::Enum(a), MirType::Enum(b)) => a == b,
            _ => false,
        }
    }

    fn lower_stmt(&mut self, sid: StmtId) {
        // F04: Never append or overwrite terminators in an already-terminated block;
        // lower unreachable trailing statements into a fresh disconnected block!
        if !self.is_unterminated(self.cur_bb) {
            let dead = self.new_block();
            self.cur_bb = dead;
        }
        let st = self.ast.stmt(sid);
        match &st.kind {
            StmtKind::Let { name, is_mut, ty, value } => {
                let expected = ty.as_ref().map(|t| resolve_type_full(t, self.structs, self.struct_layouts, self.enums, Provenance::Owned(0), self.errs));
                let val_r = self.lower_expr(*value, expected.as_ref());
                let actual_ty = self.vreg_types[val_r as usize].clone();
                if let Some(exp) = &expected {
                    if !Self::types_compatible(&actual_ty, exp) {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("let '{}' type mismatch: expected {:?}, got {:?}", name, exp, actual_ty), st.span));
                    }
                }
                let vty = match (expected, actual_ty) {
                    (Some(MirType::Arena(None)), MirType::Arena(actual_reg)) => MirType::Arena(actual_reg),
                    (Some(MirType::ExtentPool(None)), MirType::ExtentPool(actual_reg)) => MirType::ExtentPool(actual_reg),
                    (Some(exp), _) => exp,
                    (None, act) => act,
                };
                let dst = self.alloc_vreg(vty.clone(), Some(name.as_str()));
                if self.struct_fields.contains_key(&val_r) {
                    self.clone_sroa_struct(val_r, dst);
                } else if let MirType::Struct(ref sn) = vty {
                    self.unpack_agg_into_sroa(val_r, dst, sn);
                } else {
                    self.emit(MirInst::Copy { dst, src: val_r, ty: vty });
                }
                self.vars.push((name.as_str(), dst, *is_mut));
            }
            StmtKind::Assign { target, op, value } => {
                self.lower_assign(*target, *op, *value, st.span);
            }
            StmtKind::If { cond, then_body, else_body } => {
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let merge_bb = self.new_block();
                // v0.9 (#14): Direct CFG short-circuit condition lowering preserves lhs & rhs
                // path refinements into `then_bb` and `else_bb` without an intervening `merge_bb`!
                self.lower_cond(*cond, then_bb, else_bb, "E_COND_NOT_BOOL", st.span);

                self.cur_bb = then_bb;
                let saved_then = self.vars.len();
                for &s in then_body { self.lower_stmt(s); }
                self.vars.truncate(saved_then);
                if self.is_unterminated(self.cur_bb) {
                    self.terminate(MirTerm::Goto(merge_bb));
                }

                self.cur_bb = else_bb;
                let saved_else = self.vars.len();
                for &s in else_body { self.lower_stmt(s); }
                self.vars.truncate(saved_else);
                if self.is_unterminated(self.cur_bb) {
                    self.terminate(MirTerm::Goto(merge_bb));
                }

                self.cur_bb = merge_bb;
            }
            StmtKind::ForRange { var, start, end, inclusive, step, body, .. } => {
                // F01: Validate start, end, and step strictly as U64 via ordinary expression lowering,
                // AND materialize an immutable U64 snapshot `step_r` before zero-check & latch!
                // v0.10 (M4): Snapshot both `start` and `end` into immutable U64 VRegs so mutating
                // bound variables inside the loop body cannot alter trip count or prover `start_iv`!
                let s_raw = self.lower_expr(*start, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[s_raw as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_LOOP_TYPE_MISMATCH", format!("for-range start must have type u64, got {:?}", self.vreg_types[s_raw as usize]), st.span));
                }
                let s_r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::Copy { dst: s_r, src: s_raw, ty: MirType::Prim(PrimType::U64) });
                let e_raw = self.lower_expr(*end, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[e_raw as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_LOOP_TYPE_MISMATCH", format!("for-range end must have type u64, got {:?}", self.vreg_types[e_raw as usize]), st.span));
                }
                let e_r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::Copy { dst: e_r, src: e_raw, ty: MirType::Prim(PrimType::U64) });
                let (step_lit, step_r) = match step {
                    None => {
                        let r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::ConstInt { dst: r, ty: PrimType::U64, val: 1 });
                        (Some(1i64), r)
                    }
                    Some(se) => {
                        let raw_step = self.lower_expr(*se, Some(&MirType::Prim(PrimType::U64)));
                        if self.vreg_types[raw_step as usize] != MirType::Prim(PrimType::U64) {
                            self.errs.push(Diagnostic::err("E_LOOP_TYPE_MISMATCH", format!("for-range step must have type u64, got {:?}", self.vreg_types[raw_step as usize]), st.span));
                        }
                        let snap = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::Copy { dst: snap, src: raw_step, ty: MirType::Prim(PrimType::U64) });
                        let lit = match &self.ast.expr(*se).kind {
                            ExprKind::IntLit { value, suffix } if suffix.as_deref().is_none_or(|s| s == "u64") => {
                                if *value == 0 {
                                    self.errs.push(Diagnostic::err("E_LOOP_STEP_ZERO", "for-range step cannot be zero", st.span));
                                    None
                                } else if *value <= i64::MAX as u64 {
                                    Some(*value as i64)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        };
                        (lit, snap)
                    }
                };

                let iv = self.alloc_vreg(MirType::Prim(PrimType::U64), Some(var.as_str()));
                self.emit(MirInst::Copy { dst: iv, src: s_r, ty: MirType::Prim(PrimType::U64) });
                let saved_scope = self.vars.len();
                self.vars.push((var.as_str(), iv, false));

                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                let has_cont = body_has_continue(self.ast, body);
                let latch_bb = if has_cont { Some(self.new_block()) } else { None };

                if let Some(sv) = step_lit {
                    self.emit(MirInst::LoopHint { header: header_bb, iv, start: s_r, end: e_r, step: sv, inclusive: *inclusive });
                    self.terminate(MirTerm::Goto(header_bb));
                } else {
                    let zero_r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: zero_r, ty: PrimType::U64, val: 0 });
                    let is_zero = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                    self.emit(MirInst::Binary { dst: is_zero, op: BinOp::Eq, lhs: step_r, rhs: zero_r, ty: PrimType::U64, no_overflow_proven: true, span: st.span });
                    let trap_bb = self.new_block();
                    self.terminate(MirTerm::Branch { cond: is_zero, then_bb: trap_bb, else_bb: header_bb });
                    self.cur_bb = trap_bb;
                    self.terminate(MirTerm::Trap("for-range step is zero"));
                }

                self.cur_bb = header_bb;
                let cmp_op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let cond = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                self.emit(MirInst::Binary { dst: cond, op: cmp_op, lhs: iv, rhs: e_r, ty: PrimType::U64, no_overflow_proven: true, span: st.span });
                self.terminate(MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb });

                self.cur_bb = body_bb;
                let cont_target = latch_bb.unwrap_or(header_bb);
                self.loop_stack.push((cont_target, exit_bb, self.lexical_leases.len(), self.lexical_arenas.len(), self.lexical_extent_pools.len()));
                for &s in body { self.lower_stmt(s); }
                self.loop_stack.pop();

                if let Some(lbb) = latch_bb {
                    if self.is_unterminated(self.cur_bb) {
                        self.terminate(MirTerm::Goto(lbb));
                    }
                    self.cur_bb = lbb;
                }
                if self.is_unterminated(self.cur_bb) {
                    let next_iv = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::Binary { dst: next_iv, op: BinOp::AddWrap, lhs: iv, rhs: step_r, ty: PrimType::U64, no_overflow_proven: true, span: st.span });
                    if *inclusive || step_lit != Some(1) {
                        let wrapped = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                        self.emit(MirInst::Binary { dst: wrapped, op: BinOp::Lt, lhs: next_iv, rhs: iv, ty: PrimType::U64, no_overflow_proven: true, span: st.span });
                        self.emit(MirInst::Copy { dst: iv, src: next_iv, ty: MirType::Prim(PrimType::U64) });
                        self.terminate(MirTerm::Branch { cond: wrapped, then_bb: exit_bb, else_bb: header_bb });
                    } else {
                        self.emit(MirInst::Copy { dst: iv, src: next_iv, ty: MirType::Prim(PrimType::U64) });
                        self.terminate(MirTerm::Goto(header_bb));
                    }
                }

                self.cur_bb = exit_bb;
                self.vars.truncate(saved_scope);
            }
            StmtKind::While { cond, body, .. } => {
                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();
                self.terminate(MirTerm::Goto(header_bb));

                self.cur_bb = header_bb;
                // v0.9 (#14): Direct CFG short-circuit condition lowering for `while a && b`.
                self.lower_cond(*cond, body_bb, exit_bb, "E_COND_NOT_BOOL", st.span);

                self.cur_bb = body_bb;
                let saved_scope = self.vars.len();
                self.loop_stack.push((header_bb, exit_bb, self.lexical_leases.len(), self.lexical_arenas.len(), self.lexical_extent_pools.len()));
                for &s in body { self.lower_stmt(s); }
                self.loop_stack.pop();
                self.vars.truncate(saved_scope);
                if self.is_unterminated(self.cur_bb) {
                    self.terminate(MirTerm::Goto(header_bb));
                }
                self.cur_bb = exit_bb;
            }
            StmtKind::Break => {
                if let Some(&(_, break_bb, lease_depth, arena_depth, pool_depth)) = self.loop_stack.last() {
                    let unwind: Vec<(Vec<VReg>, Span)> = self.lexical_leases[lease_depth..].iter().rev().cloned().collect();
                    for (tv, lsp) in unwind {
                        self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                    }
                    let aunwind: Vec<(VReg, String, Span)> = self.lexical_arenas[arena_depth..].iter().rev().cloned().collect();
                    for (ar, rname, asp) in aunwind {
                        self.emit(MirInst::ArenaDestroy { arena: ar, region_name: rname, span: asp });
                    }
                    let punwind: Vec<(VReg, String, Span)> = self.lexical_extent_pools[pool_depth..].iter().rev().cloned().collect();
                    for (pr, rname, psp) in punwind {
                        self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: rname, span: psp });
                    }
                    self.terminate(MirTerm::Goto(break_bb));
                } else {
                    self.errs.push(Diagnostic::err("E_BREAK_OUTSIDE_LOOP", "`break` used outside of a loop", st.span));
                }
            }
            StmtKind::Continue => {
                if let Some(&(cont_bb, _, lease_depth, arena_depth, pool_depth)) = self.loop_stack.last() {
                    let unwind: Vec<(Vec<VReg>, Span)> = self.lexical_leases[lease_depth..].iter().rev().cloned().collect();
                    for (tv, lsp) in unwind {
                        self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                    }
                    let aunwind: Vec<(VReg, String, Span)> = self.lexical_arenas[arena_depth..].iter().rev().cloned().collect();
                    for (ar, rname, asp) in aunwind {
                        self.emit(MirInst::ArenaDestroy { arena: ar, region_name: rname, span: asp });
                    }
                    let punwind: Vec<(VReg, String, Span)> = self.lexical_extent_pools[pool_depth..].iter().rev().cloned().collect();
                    for (pr, rname, psp) in punwind {
                        self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: rname, span: psp });
                    }
                    self.terminate(MirTerm::Goto(cont_bb));
                } else {
                    self.errs.push(Diagnostic::err("E_CONTINUE_OUTSIDE_LOOP", "`continue` used outside of a loop", st.span));
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let sv = self.lower_expr(*scrutinee, None);
                let sty = self.vreg_types[sv as usize].clone();
                let (cmp_ty, enum_name_opt) = match &sty {
                    MirType::Enum(en) => (PrimType::U32, Some(en.clone())),
                    MirType::Prim(p) if p.is_int() => (*p, None),
                    other => {
                        self.errs.push(Diagnostic::err("E_MATCH_SCRUTINEE", format!("match scrutinee must be an enum or integer, got {:?}", other), st.span));
                        return;
                    }
                };
                let is_payload_enum = enum_name_opt.as_ref()
                    .and_then(|en| self.enum_layouts.get(en))
                    .is_some_and(|l| l.max_payload_slots > 0);
                let tag_vreg = if is_payload_enum {
                    let tv = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                    self.emit(MirInst::AggregateGet { dst: tv, agg: sv, field_idx: 0, ty: MirType::Prim(PrimType::U32) });
                    tv
                } else {
                    sv
                };
                let merge_bb = self.new_block();
                let mut seen_tags: HashSet<i64> = HashSet::new();
                let mut has_wildcard = false;
                for (ai, arm) in arms.iter().enumerate() {
                    if has_wildcard {
                        self.errs.push(Diagnostic::err("E_MATCH_UNREACHABLE", "unreachable match arm after wildcard '_'", arm.span));
                    }
                    match &arm.pat {
                        MatchPat::Wildcard => {
                            has_wildcard = true;
                            let saved = self.vars.len();
                            for &s in &arm.body { self.lower_stmt(s); }
                            self.vars.truncate(saved);
                            if self.is_unterminated(self.cur_bb) {
                                self.terminate(MirTerm::Goto(merge_bb));
                            }
                        }
                        MatchPat::Variant { enum_name, variant, bindings } => {
                            let Some(ref expected_enum) = enum_name_opt else {
                                self.errs.push(Diagnostic::err("E_MATCH_PATTERN", "enum variant pattern used on non-enum match scrutinee", arm.span));
                                continue;
                            };
                            if let Some(en) = enum_name {
                                if !enum_pat_matches_expected(en, expected_enum) {
                                    self.errs.push(Diagnostic::err("E_MATCH_PATTERN", format!("match arm enum '{}' does not match scrutinee enum '{}'", en, expected_enum), arm.span));
                                    continue;
                                }
                            }
                            let Some(tag_idx) = self.enum_tags.get(expected_enum).and_then(|vs| vs.iter().position(|v| v == variant)) else {
                                self.errs.push(Diagnostic::err("E_ENUM_UNKNOWN_VARIANT", format!("unknown variant '{}::{}'", expected_enum, variant), arm.span));
                                continue;
                            };
                            let payload_tys: Vec<MirType> = self.enum_layouts.get(expected_enum)
                                .and_then(|el| el.variants.get(tag_idx))
                                .map(|vl| vl.payload_tys.clone())
                                .unwrap_or_default();
                            if bindings.len() != payload_tys.len() {
                                self.errs.push(Diagnostic::err(
                                    "E_MATCH_PATTERN_ARITY",
                                    format!("variant '{}::{}' expects {} payload binding(s), got {}", expected_enum, variant, payload_tys.len(), bindings.len()),
                                    arm.span,
                                ));
                            }
                            let tag_val = tag_idx as i64;
                            if !seen_tags.insert(tag_val) {
                                self.errs.push(Diagnostic::err("E_MATCH_DUP_ARM", format!("duplicate match arm for '{}::{}'", expected_enum, variant), arm.span));
                            }
                            let c_reg = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                            self.emit(MirInst::ConstInt { dst: c_reg, ty: PrimType::U32, val: tag_idx as u64 });
                            let eq_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                            self.emit(MirInst::Binary { dst: eq_r, op: BinOp::Eq, lhs: tag_vreg, rhs: c_reg, ty: PrimType::U32, no_overflow_proven: true, span: arm.span });
                            let arm_bb = self.new_block();
                            let next_bb = if ai + 1 < arms.len() { self.new_block() } else { merge_bb };
                            self.terminate(MirTerm::Branch { cond: eq_r, then_bb: arm_bb, else_bb: next_bb });
                            self.cur_bb = arm_bb;
                            let saved = self.vars.len();
                            // Bind destructured payload fields in arm scope!
                            for (bi, (bname, pty)) in bindings.iter().zip(payload_tys.iter()).enumerate() {
                                if bname == "_" { continue; }
                                let bv = self.alloc_vreg(pty.clone(), Some(bname.as_str()));
                                self.emit(MirInst::AggregateGet { dst: bv, agg: sv, field_idx: (bi + 1) as u32, ty: pty.clone() });
                                if let MirType::Struct(ref sn) = pty {
                                    self.unpack_agg_into_sroa(bv, bv, sn);
                                }
                                self.vars.push((bname.as_str(), bv, false));
                            }
                            for &s in &arm.body { self.lower_stmt(s); }
                            self.vars.truncate(saved);
                            if self.is_unterminated(self.cur_bb) {
                                self.terminate(MirTerm::Goto(merge_bb));
                            }
                            self.cur_bb = next_bb;
                        }
                        MatchPat::Or(alts) => {
                            let mut combined_cond: Option<VReg> = None;
                            let mut saw_wild = false;
                            for alt in alts {
                                match alt {
                                    MatchPat::Wildcard => {
                                        saw_wild = true;
                                        has_wildcard = true;
                                    }
                                    MatchPat::Int { value, neg, suffix, overflow } => {
                                        if enum_name_opt.is_some() {
                                            self.errs.push(Diagnostic::err("E_MATCH_PATTERN", "integer pattern used on enum scrutinee", arm.span));
                                            continue;
                                        }
                                        let Some(mask_v) = self.validate_match_int_pat(*value, *neg, suffix.as_deref(), *overflow, cmp_ty, arm.span) else {
                                            continue;
                                        };
                                        if !seen_tags.insert(mask_v as i64) {
                                            self.errs.push(Diagnostic::err("E_MATCH_DUP_ARM", format!("duplicate integer match arm {}", if *neg { format!("-{}", value) } else { value.to_string() }), arm.span));
                                        }
                                        let c_reg = self.alloc_vreg(MirType::Prim(cmp_ty), None);
                                        self.emit(MirInst::ConstInt { dst: c_reg, ty: cmp_ty, val: mask_v });
                                        let eq_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                                        self.emit(MirInst::Binary { dst: eq_r, op: BinOp::Eq, lhs: sv, rhs: c_reg, ty: cmp_ty, no_overflow_proven: true, span: arm.span });
                                        combined_cond = Some(match combined_cond {
                                            None => eq_r,
                                            Some(prev) => {
                                                let or_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                                                self.emit(MirInst::Binary { dst: or_r, op: BinOp::Or, lhs: prev, rhs: eq_r, ty: PrimType::Bool, no_overflow_proven: true, span: arm.span });
                                                or_r
                                            }
                                        });
                                    }
                                    MatchPat::Variant { enum_name, variant, bindings } => {
                                        let Some(ref expected_enum) = enum_name_opt else {
                                            self.errs.push(Diagnostic::err("E_MATCH_PATTERN", "enum variant pattern used on non-enum match scrutinee", arm.span));
                                            continue;
                                        };
                                        if let Some(en) = enum_name {
                                            if !enum_pat_matches_expected(en, expected_enum) {
                                                self.errs.push(Diagnostic::err("E_MATCH_PATTERN", format!("match arm enum '{}' does not match scrutinee enum '{}'", en, expected_enum), arm.span));
                                                continue;
                                            }
                                        }
                                        let Some(tag_idx) = self.enum_tags.get(expected_enum).and_then(|vs| vs.iter().position(|v| v == variant)) else {
                                            self.errs.push(Diagnostic::err("E_ENUM_UNKNOWN_VARIANT", format!("unknown variant '{}::{}'", expected_enum, variant), arm.span));
                                            continue;
                                        };
                                        let payload_arity = self.enum_layouts.get(expected_enum)
                                            .and_then(|el| el.variants.get(tag_idx))
                                            .map(|vl| vl.payload_tys.len())
                                            .unwrap_or(0);
                                        if bindings.iter().any(|b| b != "_") || (!bindings.is_empty() && bindings.len() != payload_arity) {
                                            self.errs.push(Diagnostic::err("E_MATCH_PATTERN", "or-pattern alternatives cannot bind payload variables (use '_' wildcards)", arm.span));
                                        }
                                        if payload_arity > 0 && bindings.is_empty() {
                                            self.errs.push(Diagnostic::err("E_MATCH_PATTERN_ARITY", format!("variant '{}::{}' expects {} wildcard(s) in or-pattern", expected_enum, variant, payload_arity), arm.span));
                                        }
                                        if !seen_tags.insert(tag_idx as i64) {
                                            self.errs.push(Diagnostic::err("E_MATCH_DUP_ARM", format!("duplicate match arm for '{}::{}'", expected_enum, variant), arm.span));
                                        }
                                        let c_reg = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                                        self.emit(MirInst::ConstInt { dst: c_reg, ty: PrimType::U32, val: tag_idx as u64 });
                                        let eq_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                                        self.emit(MirInst::Binary { dst: eq_r, op: BinOp::Eq, lhs: tag_vreg, rhs: c_reg, ty: PrimType::U32, no_overflow_proven: true, span: arm.span });
                                        combined_cond = Some(match combined_cond {
                                            None => eq_r,
                                            Some(prev) => {
                                                let or_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                                                self.emit(MirInst::Binary { dst: or_r, op: BinOp::Or, lhs: prev, rhs: eq_r, ty: PrimType::Bool, no_overflow_proven: true, span: arm.span });
                                                or_r
                                            }
                                        });
                                    }
                                    MatchPat::Or(_) => {}
                                }
                            }
                            if saw_wild {
                                let saved = self.vars.len();
                                for &s in &arm.body { self.lower_stmt(s); }
                                self.vars.truncate(saved);
                                if self.is_unterminated(self.cur_bb) {
                                    self.terminate(MirTerm::Goto(merge_bb));
                                }
                            } else if let Some(cond_r) = combined_cond {
                                let arm_bb = self.new_block();
                                let next_bb = if ai + 1 < arms.len() { self.new_block() } else { merge_bb };
                                self.terminate(MirTerm::Branch { cond: cond_r, then_bb: arm_bb, else_bb: next_bb });
                                self.cur_bb = arm_bb;
                                let saved = self.vars.len();
                                for &s in &arm.body { self.lower_stmt(s); }
                                self.vars.truncate(saved);
                                if self.is_unterminated(self.cur_bb) {
                                    self.terminate(MirTerm::Goto(merge_bb));
                                }
                                self.cur_bb = next_bb;
                            }
                        }
                        MatchPat::Int { value, neg, suffix, overflow } => {
                            if enum_name_opt.is_some() {
                                self.errs.push(Diagnostic::err("E_MATCH_PATTERN", "integer pattern used on enum scrutinee", arm.span));
                                continue;
                            }
                            let mask_v = match self.validate_match_int_pat(*value, *neg, suffix.as_deref(), *overflow, cmp_ty, arm.span) {
                                Some(v) => {
                                    if !seen_tags.insert(v as i64) {
                                        self.errs.push(Diagnostic::err("E_MATCH_DUP_ARM", format!("duplicate integer match arm {}", if *neg { format!("-{}", value) } else { value.to_string() }), arm.span));
                                    }
                                    v
                                }
                                None => 0u64,
                            };
                            let c_reg = self.alloc_vreg(MirType::Prim(cmp_ty), None);
                            self.emit(MirInst::ConstInt { dst: c_reg, ty: cmp_ty, val: mask_v });
                            let eq_r = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                            self.emit(MirInst::Binary { dst: eq_r, op: BinOp::Eq, lhs: sv, rhs: c_reg, ty: cmp_ty, no_overflow_proven: true, span: arm.span });
                            let arm_bb = self.new_block();
                            let next_bb = if ai + 1 < arms.len() { self.new_block() } else { merge_bb };
                            self.terminate(MirTerm::Branch { cond: eq_r, then_bb: arm_bb, else_bb: next_bb });
                            self.cur_bb = arm_bb;
                            let saved = self.vars.len();
                            for &s in &arm.body { self.lower_stmt(s); }
                            self.vars.truncate(saved);
                            if self.is_unterminated(self.cur_bb) {
                                self.terminate(MirTerm::Goto(merge_bb));
                            }
                            self.cur_bb = next_bb;
                        }
                    }
                }
                if !has_wildcard {
                    if let Some(ref en) = enum_name_opt {
                        let total = self.enum_tags.get(en).map(|v| v.len()).unwrap_or(0);
                        if seen_tags.len() < total {
                            self.errs.push(Diagnostic::err("E_MATCH_NON_EXHAUSTIVE", format!("non-exhaustive match on enum '{}' ({}/{} variants covered)", en, seen_tags.len(), total), st.span));
                        }
                    }
                }
                if self.cur_bb != merge_bb && self.is_unterminated(self.cur_bb) {
                    self.terminate(MirTerm::Goto(merge_bb));
                }
                self.cur_bb = merge_bb;
            }
            StmtKind::Lease { targets, body } => {
                let mut tv = Vec::with_capacity(targets.len());
                for t in targets {
                    if let Some((r, _)) = self.lookup_var(t) { tv.push(r); }
                    else { self.errs.push(Diagnostic::err("E_LEASE_UNKNOWN", format!("unknown lease target '{}'", t), st.span)); }
                }
                self.emit(MirInst::LeaseEnter { targets: tv.clone(), span: st.span });
                self.lexical_leases.push((tv.clone(), st.span));
                let saved_scope = self.vars.len();
                for &s in body { self.lower_stmt(s); }
                self.vars.truncate(saved_scope);
                self.lexical_leases.pop();
                // P0-6 / F04: Only emit normal fallthrough LeaseExit if block is still reachable/unterminated!
                if self.is_unterminated(self.cur_bb) {
                    self.emit(MirInst::LeaseExit { targets: tv, span: st.span });
                }
            }
            StmtKind::ArenaScope { name, cap_bytes, body } => {
                let cap_r = self.lower_expr(*cap_bytes, Some(&MirType::Prim(PrimType::U64)));
                let ar = self.alloc_vreg(MirType::Arena(Some(name.clone())), Some(name.as_str()));
                self.emit(MirInst::ArenaInit { dst: ar, cap_bytes: cap_r, region_name: name.clone() });
                self.lexical_arenas.push((ar, name.clone(), st.span));
                let saved_scope = self.vars.len();
                self.vars.push((name.as_str(), ar, true));
                for &s in body { self.lower_stmt(s); }
                self.lexical_arenas.pop();
                if self.is_unterminated(self.cur_bb) {
                    self.emit(MirInst::ArenaDestroy { arena: ar, region_name: name.clone(), span: st.span });
                }
                self.vars.truncate(saved_scope);
            }
            StmtKind::ExtentPoolScope { name, max_slots, body } => {
                let slots_r = self.lower_expr(*max_slots, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[slots_r as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "extent_pool slot count must have type u64", st.span));
                }
                let pr = self.alloc_vreg(MirType::ExtentPool(Some(name.clone())), Some(name.as_str()));
                self.emit(MirInst::ExtentPoolInit { dst: pr, max_slots: slots_r, region_name: name.clone() });
                self.lexical_extent_pools.push((pr, name.clone(), st.span));
                let saved_scope = self.vars.len();
                self.vars.push((name.as_str(), pr, true));
                for &s in body { self.lower_stmt(s); }
                self.lexical_extent_pools.pop();
                if self.is_unterminated(self.cur_bb) {
                    self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: name.clone(), span: st.span });
                }
                self.vars.truncate(saved_scope);
            }
            StmtKind::WithExtent { pool, slot, off, len, bind, body } => {
                let Some((pool_vr, _)) = self.lookup_var(pool) else {
                    self.errs.push(Diagnostic::err("E_LEASE_UNKNOWN", format!("unknown extent pool '{}'", pool), st.span));
                    return;
                };
                let reg_name = match &self.vreg_types[pool_vr as usize] {
                    MirType::ExtentPool(r) => r.clone().unwrap_or_else(|| pool.clone()),
                    other => {
                        self.errs.push(Diagnostic::err(
                            "E_EXTENT_POOL_PLACEMENT",
                            format!("with_extent target '{}' must be ExtentPool, got {:?}", pool, other),
                            st.span,
                        ));
                        return;
                    }
                };
                let slot_r = self.lower_expr(*slot, Some(&MirType::Prim(PrimType::U64)));
                let off_r = self.lower_expr(*off, Some(&MirType::Prim(PrimType::U64)));
                let len_r = self.lower_expr(*len, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[slot_r as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[off_r as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len_r as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "with_extent(pool, slot, off, len) requires u64 indices", st.span));
                }
                let aid = self.next_alias;
                self.next_alias += 1;
                let slice_vr = self.alloc_vreg(
                    MirType::Slice { elem: PrimType::U8, region: Some(reg_name.clone()), prov: Provenance::Owned(aid) },
                    Some(bind.as_str()),
                );
                let len_dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                let tv = vec![pool_vr];
                self.emit(MirInst::LeaseEnter { targets: tv.clone(), span: st.span });
                self.emit(MirInst::ExtentSlice {
                    dst: slice_vr,
                    len_dst,
                    pool: pool_vr,
                    slot: slot_r,
                    off: off_r,
                    len: len_r,
                    region_name: reg_name,
                    span: st.span,
                });
                self.lexical_leases.push((tv.clone(), st.span));
                let saved_scope = self.vars.len();
                self.vars.push((bind.as_str(), slice_vr, false));
                for &s in body { self.lower_stmt(s); }
                self.vars.truncate(saved_scope);
                self.lexical_leases.pop();
                if self.is_unterminated(self.cur_bb) {
                    self.emit(MirInst::LeaseExit { targets: tv, span: st.span });
                }
            }
            StmtKind::Return { value } => {
                let ret_hint = self.cur_ret_ty.clone();
                let unwind_frames: Vec<(Vec<VReg>, Span)> = self.lexical_leases.iter().rev().cloned().collect();
                let unwind_arenas: Vec<(VReg, String, Span)> = self.lexical_arenas.iter().rev().cloned().collect();
                let unwind_pools: Vec<(VReg, String, Span)> = self.lexical_extent_pools.iter().rev().cloned().collect();
                match (value, &ret_hint) {
                    (None, MirType::Prim(PrimType::Void)) => {
                        self.emit_inout_writebacks();
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                        }
                        for (ar, rname, asp) in unwind_arenas {
                            self.emit(MirInst::ArenaDestroy { arena: ar, region_name: rname, span: asp });
                        }
                        for (pr, rname, psp) in unwind_pools {
                            self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: rname, span: psp });
                        }
                        self.terminate(MirTerm::Return(None));
                    }
                    (None, expected) => {
                        self.errs.push(Diagnostic::err(
                            "E_RET_TYPE_MISMATCH",
                            format!("missing return value for function returning {:?}", expected),
                            st.span,
                        ));
                        self.terminate(MirTerm::Trap("missing return value"));
                    }
                    (Some(e), MirType::Prim(PrimType::Void)) => {
                        let _ = self.lower_expr(*e, None);
                        self.errs.push(Diagnostic::err(
                            "E_RET_TYPE_MISMATCH",
                            "cannot return a value from void function",
                            st.span,
                        ));
                        self.emit_inout_writebacks();
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                        }
                        for (ar, rname, asp) in unwind_arenas {
                            self.emit(MirInst::ArenaDestroy { arena: ar, region_name: rname, span: asp });
                        }
                        for (pr, rname, psp) in unwind_pools {
                            self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: rname, span: psp });
                        }
                        self.terminate(MirTerm::Return(None));
                    }
                    (Some(e), expected) => {
                        let raw_rv = self.lower_expr(*e, Some(expected));
                        let actual = self.vreg_types[raw_rv as usize].clone();
                        if !Self::types_compatible(&actual, expected) {
                            self.errs.push(Diagnostic::err(
                                "E_RET_TYPE_MISMATCH",
                                format!("return expression type {:?} does not match declared return type {:?}", actual, expected),
                                st.span,
                            ));
                        }
                        let rv = if let MirType::Struct(ref sn) = expected {
                            if self.struct_fields.contains_key(&raw_rv) {
                                self.pack_sroa_to_agg(raw_rv, sn)
                            } else {
                                raw_rv
                            }
                        } else {
                            raw_rv
                        };
                        self.emit_inout_writebacks();
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                        }
                        for (ar, rname, asp) in unwind_arenas {
                            self.emit(MirInst::ArenaDestroy { arena: ar, region_name: rname, span: asp });
                        }
                        for (pr, rname, psp) in unwind_pools {
                            self.emit(MirInst::ExtentPoolDestroy { pool: pr, region_name: rname, span: psp });
                        }
                        self.terminate(MirTerm::Return(Some(rv)));
                    }
                }
            }
            StmtKind::ExprStmt { expr } => {
                self.last_expr_must_use = None;
                let _ = self.lower_expr(*expr, None);
                if let Some((cname, csp)) = self.last_expr_must_use.take() {
                    self.errs.push(Diagnostic::err(
                        "E_UNUSED_MUST_USE",
                        format!("unused return value of @must_use function '{}'", cname),
                        csp,
                    ));
                }
            }
        }
    }

    fn lower_assign(&mut self, target: ExprId, op: AssignOp, value: ExprId, span: Span) {
        let tnode = self.ast.expr(target);
        match &tnode.kind {
            ExprKind::Ident(name) => {
                let Some((dst, is_mut)) = self.lookup_var(name) else {
                    self.errs.push(Diagnostic::err("E_UNDEF_VAR", format!("undefined variable '{}'", name), span));
                    return;
                };
                if !is_mut {
                    self.errs.push(Diagnostic::err("E_IMMUT_ASSIGN", format!("cannot assign to immutable variable '{}'", name), span));
                }
                let dty = self.vreg_types[dst as usize].clone();
                let vr = self.lower_expr(value, Some(&dty));
                let vty = self.vreg_types[vr as usize].clone();
                if !Self::types_compatible(&vty, &dty) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("assignment to '{}' type mismatch: expected {:?}, got {:?}", name, dty, vty), span));
                }
                if let MirType::Struct(ref sn) = dty {
                    if op == AssignOp::Assign {
                        if self.struct_fields.contains_key(&vr) {
                            self.copy_sroa_into_existing(vr, dst);
                        } else {
                            self.copy_agg_into_existing_sroa(vr, dst, sn);
                        }
                        return;
                    }
                }
                let final_r = self.apply_assign_op(dst, vr, op, &dty, span);
                self.emit(MirInst::Copy { dst, src: final_r, ty: dty });
            }
            ExprKind::Index { base, index } => {
                // Wave-22 (#8): Strided `Table<T>` inline array column store: `tbl[row].arr[idx] = val`
                if let Some((tbl_e, row_e, col_path)) = self.extract_table_field_chain(*base) {
                    let br = self.lower_expr(tbl_e, None);
                    let rr = self.lower_expr(row_e, Some(&MirType::Prim(PrimType::U64)));
                    let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                    if self.vreg_types[rr as usize] != MirType::Prim(PrimType::U64)
                        || self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64)
                    {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "table row and array indices must have type u64", span));
                    }
                    if let MirType::Table { struct_name, prov, .. } = self.vreg_types[br as usize].clone() {
                        if let Some(col) = self.structs.get(&struct_name).and_then(|l| l.find_col(&col_path)).cloned() {
                            if let Some(arr_len) = col.array_len {
                                let alias = prov_to_alias(prov);
                                let vr = self.lower_expr(value, Some(&MirType::Prim(col.elem)));
                                if self.vreg_types[vr as usize] != MirType::Prim(col.elem) {
                                    self.errs.push(Diagnostic::err(
                                        "E_TYPE_MISMATCH",
                                        format!("table array column '{}' store type mismatch: expected {:?}, got {:?}", col_path, MirType::Prim(col.elem), self.vreg_types[vr as usize]),
                                        span,
                                    ));
                                }
                                let val_to_store = if op == AssignOp::Assign {
                                    vr
                                } else {
                                    let old = self.alloc_vreg(MirType::Prim(col.elem), None);
                                    self.emit(MirInst::TableArrayLoad {
                                        dst: old, base: br, row: rr, index: ir, elem: col.elem,
                                        col: col.col_index, arr_len, bounds: BoundsProof::Unproven, alias, span,
                                    });
                                    self.apply_assign_op(old, vr, op, &MirType::Prim(col.elem), span)
                                };
                                self.emit(MirInst::TableArrayStore {
                                    base: br, row: rr, index: ir, val: val_to_store, elem: col.elem,
                                    col: col.col_index, arr_len, bounds: BoundsProof::Unproven, alias, span,
                                });
                                return;
                            }
                        }
                    }
                }
                // Wave-22 (#8): Value-typed inline array `[T; N]` store (local var or struct field)
                let arr_lval = match &self.ast.expr(*base).kind {
                    ExprKind::Ident(vname) => self.lookup_var(vname),
                    ExprKind::Field { .. } => self.resolve_local_struct_field(*base),
                    _ => None,
                };
                if let Some((arr_vr, arr_is_mut)) = arr_lval {
                    if let MirType::Array { elem, len } = self.vreg_types[arr_vr as usize].clone() {
                        if !arr_is_mut {
                            self.errs.push(Diagnostic::err("E_IMMUT_ASSIGN", "cannot mutate element of immutable inline array", span));
                        }
                        let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                        if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                            self.errs.push(Diagnostic::err(
                                "E_TYPE_MISMATCH",
                                format!("array index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                                span,
                            ));
                        }
                        let vr = self.lower_expr(value, Some(&MirType::Prim(elem)));
                        if self.vreg_types[vr as usize] != MirType::Prim(elem) {
                            self.errs.push(Diagnostic::err(
                                "E_TYPE_MISMATCH",
                                format!("array store value type mismatch: expected {:?}, got {:?}", MirType::Prim(elem), self.vreg_types[vr as usize]),
                                span,
                            ));
                        }
                        let val_to_store = if op == AssignOp::Assign {
                            vr
                        } else {
                            let old = self.alloc_vreg(MirType::Prim(elem), None);
                            self.emit(MirInst::ArrayLoad { dst: old, base: arr_vr, index: ir, elem, len, bounds: BoundsProof::Unproven, span });
                            self.apply_assign_op(old, vr, op, &MirType::Prim(elem), span)
                        };
                        self.emit(MirInst::ArrayStore { base: arr_vr, index: ir, val: val_to_store, elem, len, bounds: BoundsProof::Unproven, span });
                        return;
                    }
                }
                let br = self.lower_expr(*base, None);
                let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("slice index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                        span,
                    ));
                }
                let bty = self.vreg_types[br as usize].clone();
                let (elem, alias) = match bty {
                    MirType::MutSlice { elem, prov, .. } => (elem, prov_to_alias(prov)),
                    MirType::Slice { elem, .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "cannot write through immutable Slice<T>; use MutSlice<T>", span));
                        (elem, AliasClass::MayAlias)
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_INDEX_TYPE", "index assignment requires MutSlice<T> or mutable [T; N]", span));
                        return;
                    }
                };
                let vr = self.lower_expr(value, Some(&MirType::Prim(elem)));
                if self.vreg_types[vr as usize] != MirType::Prim(elem) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("slice store value type mismatch: expected {:?}, got {:?}", MirType::Prim(elem), self.vreg_types[vr as usize]),
                        span,
                    ));
                }
                let val_to_store = if op == AssignOp::Assign {
                    vr
                } else {
                    let old = self.alloc_vreg(MirType::Prim(elem), None);
                    self.emit(MirInst::Load { dst: old, base: br, index: ir, elem, col: None, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span });
                    self.apply_assign_op(old, vr, op, &MirType::Prim(elem), span)
                };
                self.emit(MirInst::Store { base: br, index: ir, val: val_to_store, elem, col: None, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span });
            }
            ExprKind::Field { .. } => {
                // Auto-SoA Table column store: `tbl[i].pos.x = val`
                if let Some((base_e, idx_e, col_path)) = self.extract_table_field_chain(target) {
                    let br = self.lower_expr(base_e, None);
                    let ir = self.lower_expr(idx_e, Some(&MirType::Prim(PrimType::U64)));
                    if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                        self.errs.push(Diagnostic::err(
                            "E_TYPE_MISMATCH",
                            format!("table index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                            span,
                        ));
                    }
                    let bty = self.vreg_types[br as usize].clone();
                    if let MirType::Table { struct_name, prov, .. } = bty {
                        if let Some(col) = self.structs.get(&struct_name).and_then(|l| l.find_col(&col_path)).cloned() {
                            if col.array_len.is_some() {
                                self.errs.push(Diagnostic::err("E_TABLE_ARRAY_INDEX", format!("table array column '{}' requires element index `tbl[row].{}[idx]`", col_path, col_path), span));
                                return;
                            }
                            let alias = prov_to_alias(prov);
                            let vr = self.lower_expr(value, Some(&MirType::Prim(col.elem)));
                            if self.vreg_types[vr as usize] != MirType::Prim(col.elem) {
                                self.errs.push(Diagnostic::err(
                                    "E_TYPE_MISMATCH",
                                    format!("table column '{}' store type mismatch: expected {:?}, got {:?}", col_path, MirType::Prim(col.elem), self.vreg_types[vr as usize]),
                                    span,
                                ));
                            }
                            let val_to_store = if op == AssignOp::Assign {
                                vr
                            } else {
                                let old = self.alloc_vreg(MirType::Prim(col.elem), None);
                                self.emit(MirInst::Load { dst: old, base: br, index: ir, elem: col.elem, col: Some(col.col_index), bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span });
                                self.apply_assign_op(old, vr, op, &MirType::Prim(col.elem), span)
                            };
                            self.emit(MirInst::Store { base: br, index: ir, val: val_to_store, elem: col.elem, col: Some(col.col_index), bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span });
                            return;
                        }
                    }
                }
                // Local SROA struct field assignment: `p.x = val` or `p.pos.x = val`
                if let Some((fvr, is_mut)) = self.resolve_local_struct_field(target) {
                    if !is_mut {
                        self.errs.push(Diagnostic::err("E_IMMUT_ASSIGN", "cannot mutate field of immutable struct binding", span));
                    }
                    let dty = self.vreg_types[fvr as usize].clone();
                    let vr = self.lower_expr(value, Some(&dty));
                    let vty = self.vreg_types[vr as usize].clone();
                    if !Self::types_compatible(&vty, &dty) {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("struct field assignment type mismatch: expected {:?}, got {:?}", dty, vty), span));
                    }
                    // v0.10 (M1): Mirror Ident struct assignment so nested struct field updates propagate to SROA leaves!
                    if let MirType::Struct(ref sn) = dty {
                        if op == AssignOp::Assign {
                            if self.struct_fields.contains_key(&vr) {
                                self.copy_sroa_into_existing(vr, fvr);
                            } else {
                                self.copy_agg_into_existing_sroa(vr, fvr, sn);
                            }
                            return;
                        }
                    }
                    let final_r = self.apply_assign_op(fvr, vr, op, &dty, span);
                    self.emit(MirInst::Copy { dst: fvr, src: final_r, ty: dty });
                    return;
                }
                self.errs.push(Diagnostic::err("E_ASSIGN_TARGET", "unsupported field assignment target", span));
            }
            _ => {
                self.errs.push(Diagnostic::err("E_ASSIGN_TARGET", "invalid assignment target", span));
            }
        }
    }

    fn validate_match_int_pat(
        &mut self,
        value: u64,
        neg: bool,
        suffix: Option<&str>,
        overflow: bool,
        cmp_ty: PrimType,
        sp: Span,
    ) -> Option<u64> {
        if overflow {
            self.errs.push(Diagnostic::err("E_LIT_OVERFLOW", "integer literal in match pattern overflows 64 bits", sp));
            return None;
        }
        if let Some(suf) = suffix {
            let suf_ty = match suf {
                "u8" => Some(PrimType::U8),
                "i32" => Some(PrimType::I32),
                "u32" => Some(PrimType::U32),
                "i64" => Some(PrimType::I64),
                "u64" => Some(PrimType::U64),
                _ => None,
            };
            if suf_ty != Some(cmp_ty) {
                self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("match pattern suffix '{}' does not match scrutinee type {:?}", suf, cmp_ty), sp));
                return None;
            }
        }
        let signed_val: i128 = if neg { -(value as i128) } else { value as i128 };
        let (lo, hi) = match cmp_ty {
            PrimType::U8 => (0i128, u8::MAX as i128),
            PrimType::I32 => (i32::MIN as i128, i32::MAX as i128),
            PrimType::U32 => (0i128, u32::MAX as i128),
            PrimType::I64 => (i64::MIN as i128, i64::MAX as i128),
            PrimType::U64 => (0i128, u64::MAX as i128),
            _ => {
                self.errs.push(Diagnostic::err("E_MATCH_PATTERN", format!("integer pattern cannot match {:?}", cmp_ty), sp));
                return None;
            }
        };
        if signed_val < lo || signed_val > hi {
            self.errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("match pattern {} out of range for {:?}", signed_val, cmp_ty), sp));
            return None;
        }
        let bits = match cmp_ty {
            PrimType::U8 => (signed_val as u64) & 0xFF,
            PrimType::I32 => (signed_val as i32 as u32) as u64,
            PrimType::U32 => (signed_val as u64) & 0xFFFF_FFFF,
            PrimType::I64 => (signed_val as i64) as u64,
            PrimType::U64 => signed_val as u64,
            _ => 0,
        };
        Some(bits)
    }

    fn apply_assign_op(&mut self, lhs: VReg, rhs: VReg, op: AssignOp, ty: &MirType, sp: Span) -> VReg {
        if op == AssignOp::Assign { return rhs; }
        let bop = match op {
            AssignOp::AddEq => BinOp::AddWrap,
            AssignOp::SubEq => BinOp::SubWrap,
            AssignOp::MulEq => BinOp::MulWrap,
            AssignOp::BitAndEq => BinOp::BitAnd,
            AssignOp::BitOrEq => BinOp::BitOr,
            AssignOp::BitXorEq => BinOp::BitXor,
            AssignOp::Assign => unreachable!(),
        };
        match ty {
            MirType::Prim(p) => {
                // v0.10 (M8): Enforce primitive operator legality identically to ExprKind::Binary!
                let valid = match bop {
                    BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap => p.is_int() || p.is_float(),
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => p.is_int() || *p == PrimType::Bool,
                    _ => false,
                };
                if !valid {
                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("compound assignment {:?} is not defined for {:?}", op, p), sp));
                    return rhs;
                }
                let dst = self.alloc_vreg(MirType::Prim(*p), None);
                self.emit(MirInst::Binary { dst, op: bop, lhs, rhs, ty: *p, no_overflow_proven: false, span: sp });
                dst
            }
            MirType::Simd(st) => {
                let sop = match bop {
                    BinOp::AddWrap => SimdOp::Add,
                    BinOp::SubWrap => SimdOp::Sub,
                    BinOp::MulWrap => SimdOp::Mul,
                    BinOp::BitAnd => SimdOp::BitAnd,
                    BinOp::BitOr => SimdOp::BitOr,
                    _ => SimdOp::BitXor,
                };
                let dst = self.alloc_vreg(MirType::Simd(*st), None);
                self.emit(MirInst::SimdBin { dst, op: sop, lhs, rhs, ty: *st });
                dst
            }
            other => {
                self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("compound assignment {:?} is not defined for non-primitive type {:?}", op, other), sp));
                rhs
            }
        }
    }

    /// Recursively clone an SROA local struct binding so nested field mutations never alias source bindings.
    fn clone_sroa_struct(&mut self, src: VReg, dst: VReg) {
        if let Some(fmap) = self.struct_fields.get(&src).cloned() {
            let mut new_map = HashMap::with_capacity(fmap.len());
            for (fname, fvr) in fmap {
                let fty = self.vreg_types[fvr as usize].clone();
                let nf = self.alloc_vreg(fty.clone(), None);
                if self.struct_fields.contains_key(&fvr) {
                    self.clone_sroa_struct(fvr, nf);
                } else {
                    self.emit(MirInst::Copy { dst: nf, src: fvr, ty: fty });
                }
                new_map.insert(fname, nf);
            }
            self.struct_fields.insert(dst, new_map);
        }
    }

    fn copy_sroa_into_existing(&mut self, src: VReg, dst: VReg) {
        if let (Some(smap), Some(dmap)) = (self.struct_fields.get(&src).cloned(), self.struct_fields.get(&dst).cloned()) {
            for (fname, svr) in smap {
                if let Some(&dvr) = dmap.get(&fname) {
                    if self.struct_fields.contains_key(&svr) && self.struct_fields.contains_key(&dvr) {
                        self.copy_sroa_into_existing(svr, dvr);
                    } else {
                        let ty = self.vreg_types[dvr as usize].clone();
                        self.emit(MirInst::Copy { dst: dvr, src: svr, ty });
                    }
                }
            }
        }
    }

    fn pack_sroa_to_agg(&mut self, vr: VReg, struct_name: &str) -> VReg {
        let Some(layout) = self.struct_layouts.get(struct_name) else { return vr; };
        let field_defs = layout.fields.clone();
        let fmap = self.struct_fields.get(&vr).cloned().unwrap_or_default();
        let mut packed_fields = Vec::with_capacity(field_defs.len());
        for (fname, fty) in field_defs {
            let fvr = match fmap.get(&fname).copied() {
                Some(r) => {
                    if let MirType::Struct(ref inner) = fty {
                        if self.struct_fields.contains_key(&r) {
                            self.pack_sroa_to_agg(r, inner)
                        } else { r }
                    } else { r }
                }
                None => {
                    let z = self.alloc_vreg(fty.clone(), None);
                    if let MirType::Prim(p) = fty {
                        self.emit(MirInst::ConstInt { dst: z, ty: p, val: 0 });
                    }
                    z
                }
            };
            packed_fields.push(fvr);
        }
        let dst = self.alloc_vreg(MirType::Struct(struct_name.to_string()), None);
        self.emit(MirInst::AggregateMake { dst, fields: packed_fields, ty: MirType::Struct(struct_name.to_string()) });
        dst
    }

    fn unpack_agg_into_sroa(&mut self, agg_vr: VReg, dst_vr: VReg, struct_name: &str) {
        let Some(layout) = self.struct_layouts.get(struct_name) else { return; };
        let field_defs = layout.fields.clone();
        let mut fmap = HashMap::with_capacity(field_defs.len());
        for (idx, (fname, fty)) in field_defs.into_iter().enumerate() {
            let fvr = self.alloc_vreg(fty.clone(), None);
            self.emit(MirInst::AggregateGet { dst: fvr, agg: agg_vr, field_idx: idx as u32, ty: fty.clone() });
            if let MirType::Struct(ref inner) = fty {
                self.unpack_agg_into_sroa(fvr, fvr, inner);
            }
            fmap.insert(fname, fvr);
        }
        self.struct_fields.insert(dst_vr, fmap);
    }

    fn copy_agg_into_existing_sroa(&mut self, agg_vr: VReg, dst_vr: VReg, struct_name: &str) {
        let Some(layout) = self.struct_layouts.get(struct_name) else { return; };
        let field_defs = layout.fields.clone();
        let dmap = self.struct_fields.get(&dst_vr).cloned().unwrap_or_default();
        for (idx, (fname, fty)) in field_defs.into_iter().enumerate() {
            if let Some(&dvr) = dmap.get(&fname) {
                if let MirType::Struct(ref inner) = fty {
                    let inner_name = inner.clone();
                    let tmp = self.alloc_vreg(fty.clone(), None);
                    self.emit(MirInst::AggregateGet { dst: tmp, agg: agg_vr, field_idx: idx as u32, ty: fty });
                    self.copy_agg_into_existing_sroa(tmp, dvr, &inner_name);
                } else {
                    self.emit(MirInst::AggregateGet { dst: dvr, agg: agg_vr, field_idx: idx as u32, ty: fty });
                }
            }
        }
    }

    fn emit_inout_writebacks(&mut self) {
        let params = self.inout_value_params.clone();
        for (pvr, ty) in params {
            match ty {
                MirType::Struct(sn) => {
                    let packed = self.pack_sroa_to_agg(pvr, &sn);
                    self.emit(MirInst::InoutWriteBack { param: pvr, val: packed, ty: MirType::Struct(sn) });
                }
                other => {
                    self.emit(MirInst::InoutWriteBack { param: pvr, val: pvr, ty: other });
                }
            }
        }
    }

    fn collect_sroa_leaf_vregs(&self, vr: VReg, out: &mut Vec<VReg>) {
        out.push(vr);
        if let Some(fmap) = self.struct_fields.get(&vr) {
            for &fvr in fmap.values() {
                self.collect_sroa_leaf_vregs(fvr, out);
            }
        }
    }

    fn resolve_local_struct_field(&self, eid: ExprId) -> Option<(VReg, bool)> {
        let mut chain = Vec::new();
        let mut cur = eid;
        loop {
            match &self.ast.expr(cur).kind {
                ExprKind::Field { base, field } => {
                    chain.push(field.as_str());
                    cur = *base;
                }
                ExprKind::Ident(root) => {
                    let (mut vr, is_mut) = self.lookup_var(root)?;
                    chain.reverse();
                    for seg in chain {
                        vr = *self.struct_fields.get(&vr)?.get(seg)?;
                    }
                    return Some((vr, is_mut));
                }
                _ => return None,
            }
        }
    }

    fn extract_table_field_chain(&self, eid: ExprId) -> Option<(ExprId, ExprId, String)> {
        let mut segs = Vec::new();
        let mut cur = eid;
        loop {
            match &self.ast.expr(cur).kind {
                ExprKind::Field { base, field } => {
                    segs.push(field.as_str());
                    cur = *base;
                }
                ExprKind::Index { base, index } => {
                    if segs.is_empty() { return None; }
                    segs.reverse();
                    return Some((*base, *index, segs.join(".")));
                }
                _ => return None,
            }
        }
    }

    /// v0.9 (#14): Control-flow short-circuit condition lowering directly to `(true_bb, false_bb)`.
    /// Preserves lhs & rhs branch refinements for `prover.rs` without an intervening `merge_bb`,
    /// while anchoring `E_LOGIC_NON_BOOL` at the exact binary operator span `sp`.
    fn lower_cond(
        &mut self,
        eid: ExprId,
        true_bb: BlockId,
        false_bb: BlockId,
        err_code: &'static str,
        err_span: Span,
    ) {
        let node = self.ast.expr(eid);
        let sp = node.span;
        match &node.kind {
            ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
                let mid_bb = self.new_block();
                self.lower_cond(*lhs, mid_bb, false_bb, "E_LOGIC_NON_BOOL", sp);
                self.cur_bb = mid_bb;
                self.lower_cond(*rhs, true_bb, false_bb, "E_LOGIC_NON_BOOL", sp);
                return;
            }
            ExprKind::Binary { op: BinOp::Or, lhs, rhs } => {
                let mid_bb = self.new_block();
                self.lower_cond(*lhs, true_bb, mid_bb, "E_LOGIC_NON_BOOL", sp);
                self.cur_bb = mid_bb;
                self.lower_cond(*rhs, true_bb, false_bb, "E_LOGIC_NON_BOOL", sp);
                return;
            }
            ExprKind::Unary { op: UnaryOp::Not, expr }
                if matches!(
                    self.ast.expr(*expr).kind,
                    ExprKind::Binary {
                        op: BinOp::And
                            | BinOp::Or
                            | BinOp::Eq
                            | BinOp::Ne
                            | BinOp::Lt
                            | BinOp::Le
                            | BinOp::Gt
                            | BinOp::Ge,
                        ..
                    } | ExprKind::Unary { op: UnaryOp::Not, .. }
                ) =>
            {
                self.lower_cond(*expr, false_bb, true_bb, "E_UNARY_INVALID_TYPE", sp);
                return;
            }
            _ => {}
        }
        let c = self.lower_expr(eid, Some(&MirType::Prim(PrimType::Bool)));
        if self.vreg_types[c as usize] != MirType::Prim(PrimType::Bool) {
            let dup = self
                .errs
                .last()
                .is_some_and(|d| d.code == err_code && d.span == err_span);
            if !dup {
                let msg = if err_code == "E_LOGIC_NON_BOOL" {
                    format!("logical op requires bool operands, got {:?}", self.vreg_types[c as usize])
                } else {
                    format!("condition must have type bool, got {:?}", self.vreg_types[c as usize])
                };
                self.errs.push(Diagnostic::err(err_code, msg, err_span));
            }
        }
        self.terminate(MirTerm::Branch { cond: c, then_bb: true_bb, else_bb: false_bb });
    }

    fn lower_expr(&mut self, eid: ExprId, hint: Option<&MirType>) -> VReg {
        self.last_expr_must_use = None;
        let node = self.ast.expr(eid);
        let sp = node.span;
        match &node.kind {
            ExprKind::IntLit { value, suffix } => {
                let p = suffix.as_deref().and_then(PrimType::from_name).unwrap_or_else(|| {
                    match hint {
                        Some(MirType::Prim(hp)) if hp.is_int() => *hp,
                        _ => PrimType::U64,
                    }
                });
                let max_val: u64 = match p {
                    PrimType::U8 => u8::MAX as u64,
                    PrimType::U32 => u32::MAX as u64,
                    PrimType::I32 => i32::MAX as u64,
                    PrimType::I64 => i64::MAX as u64,
                    _ => u64::MAX,
                };
                // F03: Validate integer literal range for resolved width REGARDLESS of suffix!
                if *value > max_val {
                    self.errs.push(Diagnostic::err("E_LIT_OVERFLOW", format!("integer literal {} overflows {:?}", value, p), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(p), None);
                self.emit(MirInst::ConstInt { dst, ty: p, val: *value });
                dst
            }
            ExprKind::FloatLit { value, is_f32 } => {
                let p = if *is_f32 {
                    PrimType::F32
                } else if matches!(hint, Some(MirType::Prim(PrimType::F32))) {
                    PrimType::F32
                } else {
                    PrimType::F64
                };
                let bits = if p == PrimType::F32 { (*value as f32).to_bits() as u64 } else { value.to_bits() };
                let dst = self.alloc_vreg(MirType::Prim(p), None);
                self.emit(MirInst::ConstFloat { dst, ty: p, bits });
                dst
            }
            ExprKind::BoolLit(b) => {
                let dst = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                self.emit(MirInst::ConstBool { dst, val: *b });
                dst
            }
            ExprKind::ByteStrLit(bytes) => {
                let rodata_id = intern_rodata(bytes, self.rodata, self.rodata_dedup);
                let len = bytes.len() as u64;
                let dst = self.alloc_vreg(MirType::Slice { elem: PrimType::U8, region: None, prov: Provenance::Owned(0x8000_0000 | rodata_id) }, None);
                let len_dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::RodataSlice { dst, len_dst, rodata_id, len });
                dst
            }
            ExprKind::ArrayLit(elems) => {
                // Wave-22 (#8): Value-typed inline array literal `[e0, e1, ...]` when hint is `[T; N]`
                if let Some(MirType::Array { elem, len }) = hint.cloned() {
                    if elems.len() != len as usize {
                        self.errs.push(Diagnostic::err(
                            "E_ARRAY_LEN_MISMATCH",
                            format!("array literal length {} does not match declared [_; {}]", elems.len(), len),
                            sp,
                        ));
                    }
                    let elem_ty = MirType::Prim(elem);
                    let mut elem_vrs = Vec::with_capacity(len as usize);
                    for &el_id in elems.iter().take(len as usize) {
                        let ev = self.lower_expr(el_id, Some(&elem_ty));
                        if self.vreg_types[ev as usize] != elem_ty {
                            self.errs.push(Diagnostic::err(
                                "E_TYPE_MISMATCH",
                                format!("array element type mismatch: expected {:?}, got {:?}", elem_ty, self.vreg_types[ev as usize]),
                                self.ast.expr(el_id).span,
                            ));
                        }
                        elem_vrs.push(ev);
                    }
                    while elem_vrs.len() < len as usize {
                        let z = self.alloc_vreg(elem_ty.clone(), None);
                        self.emit(MirInst::ConstInt { dst: z, ty: elem, val: 0 });
                        elem_vrs.push(z);
                    }
                    let dst = self.alloc_vreg(MirType::Array { elem, len }, None);
                    self.emit(MirInst::ArrayInit { dst, elem, len, elems: elem_vrs, repeat: false });
                    return dst;
                }
                let expected_slice = match hint {
                    Some(t @ MirType::Slice { .. }) => t.clone(),
                    Some(MirType::MutSlice { .. }) => {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "array literal produces read-only Slice<T>, not MutSlice<T>", sp));
                        return self.alloc_vreg(MirType::Slice { elem: PrimType::U8, region: None, prov: Provenance::Owned(0) }, None);
                    }
                    _ => {
                        let inferred = elems.first().and_then(|&first| match &self.ast.expr(first).kind {
                            ExprKind::FloatLit { is_f32: true, .. } => Some(PrimType::F32),
                            ExprKind::FloatLit { is_f32: false, .. } => Some(PrimType::F64),
                            ExprKind::BoolLit(_) => Some(PrimType::Bool),
                            ExprKind::IntLit { suffix: Some(s), .. } => PrimType::from_name(s),
                            ExprKind::IntLit { suffix: None, .. } => Some(PrimType::U64),
                            _ => None,
                        }).unwrap_or(PrimType::U64);
                        MirType::Slice { elem: inferred, region: None, prov: Provenance::Owned(0) }
                    }
                };
                if let Some(ConstVal::Slice { elem, rodata_id, len }) = eval_const_expr(
                    self.ast, eid, &expected_slice, self.const_vals, self.rodata, self.rodata_dedup, self.errs,
                ) {
                    let dst = self.alloc_vreg(MirType::Slice { elem, region: None, prov: Provenance::Owned(0x8000_0000 | rodata_id) }, None);
                    let len_dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::RodataSlice { dst, len_dst, rodata_id, len });
                    dst
                } else {
                    self.alloc_vreg(expected_slice, None)
                }
            }
            ExprKind::ArrayRepeat { value, count } => {
                let count_val = match eval_const_expr(
                    self.ast, *count, &MirType::Prim(PrimType::U64), self.const_vals, self.rodata, self.rodata_dedup, self.errs,
                ) {
                    Some(ConstVal::Int(_, v)) if (1..=4096).contains(&v) => v as u32,
                    _ => {
                        self.errs.push(Diagnostic::err("E_ARRAY_LEN_INVALID", "inline array repeat length must be a constant integer in 1..=4096", sp));
                        1
                    }
                };
                let (elem_hint, expected_len) = match hint {
                    Some(MirType::Array { elem, len }) => (Some(MirType::Prim(*elem)), Some(*len)),
                    _ => (None, None),
                };
                if let Some(elen) = expected_len {
                    if elen != count_val {
                        self.errs.push(Diagnostic::err(
                            "E_ARRAY_LEN_MISMATCH",
                            format!("array repeat length {} does not match expected [_; {}]", count_val, elen),
                            sp,
                        ));
                    }
                }
                let val_r = self.lower_expr(*value, elem_hint.as_ref());
                let elem = match self.vreg_types[val_r as usize] {
                    MirType::Prim(p) if p != PrimType::Void => p,
                    ref other => {
                        self.errs.push(Diagnostic::err("E_ARRAY_ELEM_TYPE", format!("inline array repeat requires primitive element, got {:?}", other), sp));
                        PrimType::U64
                    }
                };
                let dst = self.alloc_vreg(MirType::Array { elem, len: count_val }, None);
                self.emit(MirInst::ArrayInit { dst, elem, len: count_val, elems: vec![val_r], repeat: true });
                dst
            }
            ExprKind::Ident(name) => {
                if let Some((r, _)) = self.lookup_var(name) {
                    r
                } else if let Some(cv) = self.const_vals.get(name.as_str()).cloned() {
                    match cv {
                        ConstVal::Int(p, v) => {
                            let dst = self.alloc_vreg(MirType::Prim(p), None);
                            self.emit(MirInst::ConstInt { dst, ty: p, val: v });
                            dst
                        }
                        ConstVal::Float(p, bits) => {
                            let dst = self.alloc_vreg(MirType::Prim(p), None);
                            self.emit(MirInst::ConstFloat { dst, ty: p, bits });
                            dst
                        }
                        ConstVal::Bool(b) => {
                            let dst = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                            self.emit(MirInst::ConstBool { dst, val: b });
                            dst
                        }
                        ConstVal::Slice { elem, rodata_id, len } => {
                            let dst = self.alloc_vreg(MirType::Slice { elem, region: None, prov: Provenance::Owned(0x8000_0000 | rodata_id) }, None);
                            let len_dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                            self.emit(MirInst::RodataSlice { dst, len_dst, rodata_id, len });
                            dst
                        }
                    }
                } else if let Some((en, var)) = name.split_once("::") {
                    if let Some(variants) = self.enum_tags.get(en) {
                        if let Some(tag) = variants.iter().position(|v| v == var) {
                            let layout = self.enum_layouts.get(en);
                            let expected_arity = layout.and_then(|l| l.variants.get(tag)).map(|v| v.payload_tys.len()).unwrap_or(0);
                            if expected_arity > 0 {
                                self.errs.push(Diagnostic::err("E_ENUM_PAYLOAD_ARITY", format!("payload variant '{}' requires {} argument(s)", name, expected_arity), sp));
                            }
                            if layout.is_some_and(|l| l.max_payload_slots > 0) {
                                let tag_r = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                                self.emit(MirInst::ConstInt { dst: tag_r, ty: PrimType::U32, val: tag as u64 });
                                let dst = self.alloc_vreg(MirType::Enum(en.to_string()), None);
                                self.emit(MirInst::AggregateMake { dst, fields: vec![tag_r], ty: MirType::Enum(en.to_string()) });
                                return dst;
                            } else {
                                let dst = self.alloc_vreg(MirType::Enum(en.to_string()), None);
                                self.emit(MirInst::ConstInt { dst, ty: PrimType::U32, val: tag as u64 });
                                return dst;
                            }
                        } else {
                            self.errs.push(Diagnostic::err("E_ENUM_UNKNOWN_VARIANT", format!("unknown enum variant '{}'", name), sp));
                        }
                    } else {
                        self.errs.push(Diagnostic::err("E_UNDEF_VAR", format!("undefined identifier '{}'", name), sp));
                    }
                    let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                    z
                } else {
                    self.errs.push(Diagnostic::err("E_UNDEF_VAR", format!("undefined identifier '{}'", name), sp));
                    let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                    z
                }
            }
            ExprKind::GenericIdent { name, .. } => {
                self.errs.push(Diagnostic::err("E_UNDEF_VAR", format!("unresolved generic path '{}'", name), sp));
                let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                z
            }
            ExprKind::Unary { op, expr } => {
                // Handle signed MIN literals like `-2147483648i32` / `-9223372036854775808i64` cleanly without false overflow
                if *op == UnaryOp::Neg {
                    if let ExprKind::IntLit { value, suffix } = &self.ast.expr(*expr).kind {
                        let p = suffix.as_deref().and_then(PrimType::from_name).unwrap_or_else(|| {
                            match hint {
                                Some(MirType::Prim(hp)) if hp.is_int() => *hp,
                                _ => PrimType::I64,
                            }
                        });
                        if p == PrimType::I32 && *value == 2147483648u64 {
                            let dst = self.alloc_vreg(MirType::Prim(PrimType::I32), None);
                            self.emit(MirInst::ConstInt { dst, ty: PrimType::I32, val: (i32::MIN as u32) as u64 });
                            return dst;
                        }
                        if p == PrimType::I64 && *value == 9223372036854775808u64 {
                            let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                            self.emit(MirInst::ConstInt { dst, ty: PrimType::I64, val: i64::MIN as u64 });
                            return dst;
                        }
                    }
                }
                let sr = self.lower_expr(*expr, hint);
                // P0-04: Reject non-primitive unary operands (NEVER fabricate PrimType::I64!) and enforce operator legality!
                let p = match &self.vreg_types[sr as usize] {
                    MirType::Prim(p) if *p != PrimType::Void => *p,
                    other => {
                        self.errs.push(Diagnostic::err(
                            "E_UNARY_NON_PRIMITIVE",
                            format!("unary op {:?} requires primitive operand, got {:?}", op, other),
                            sp,
                        ));
                        let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                        return z;
                    }
                };
                let valid = match op {
                    UnaryOp::Neg => p.is_signed() || p.is_float(),
                    UnaryOp::Not => p == PrimType::Bool,
                    UnaryOp::BitNot => p.is_int(),
                    UnaryOp::Sqrt => p.is_float(),
                };
                if !valid {
                    self.errs.push(Diagnostic::err(
                        "E_UNARY_INVALID_TYPE",
                        format!("unary op {:?} is not defined for primitive type {:?}", op, p),
                        sp,
                    ));
                }
                let dst = self.alloc_vreg(MirType::Prim(p), None);
                self.emit(MirInst::Unary { dst, op: *op, src: sr, ty: p, span: sp });
                dst
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let op = *op;
                // v0.9 (#14): Value-context short-circuit lowering via 3-block CFG diamond!
                if matches!(op, BinOp::And | BinOp::Or) {
                    let true_bb = self.new_block();
                    let false_bb = self.new_block();
                    let merge_bb = self.new_block();
                    let res = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                    self.lower_cond(eid, true_bb, false_bb, "E_LOGIC_NON_BOOL", sp);
                    self.cur_bb = true_bb;
                    self.emit(MirInst::ConstBool { dst: res, val: true });
                    self.terminate(MirTerm::Goto(merge_bb));
                    self.cur_bb = false_bb;
                    self.emit(MirInst::ConstBool { dst: res, val: false });
                    self.terminate(MirTerm::Goto(merge_bb));
                    self.cur_bb = merge_bb;
                    self.last_expr_must_use = None;
                    return res;
                }
                let is_cmp = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                // v0.9 (#8): Bidirectional local unsuffixed integer literal inference (e.g. `0 == n_u32`, `1 +% x_u32`).
                let (lr, lty, rr, rty) = if is_unsuffixed_const_int(self.ast, *lhs) && !is_unsuffixed_const_int(self.ast, *rhs) {
                    let r_hint = if is_cmp { None } else { hint };
                    let rr = self.lower_expr(*rhs, r_hint);
                    let rty = self.vreg_types[rr as usize].clone();
                    let lr = self.lower_expr(*lhs, Some(&rty));
                    let lty = self.vreg_types[lr as usize].clone();
                    (lr, lty, rr, rty)
                } else {
                    let l_hint = if is_cmp { None } else { hint };
                    let lr = self.lower_expr(*lhs, l_hint);
                    let lty = self.vreg_types[lr as usize].clone();
                    let rr = self.lower_expr(*rhs, Some(&lty));
                    let rty = self.vreg_types[rr as usize].clone();
                    (lr, lty, rr, rty)
                };
                self.last_expr_must_use = None;
                // F03: Enforce binary operand type equality (rejects mixed-width `10u8 / 256u64`!)
                if lty != rty {
                    self.errs.push(Diagnostic::err(
                        "E_BINOP_TYPE_MISMATCH",
                        format!("binary op {:?} requires matching operand types, got {:?} and {:?}", op, lty, rty),
                        sp,
                    ));
                }
                match lty {
                    MirType::Simd(st) => {
                        let sop = match op {
                            BinOp::Add | BinOp::AddWrap => SimdOp::Add,
                            BinOp::Sub | BinOp::SubWrap => SimdOp::Sub,
                            BinOp::Mul | BinOp::MulWrap => SimdOp::Mul,
                            BinOp::Div => SimdOp::Div,
                            BinOp::BitAnd => SimdOp::BitAnd,
                            BinOp::BitOr => SimdOp::BitOr,
                            BinOp::BitXor => SimdOp::BitXor,
                            BinOp::Lt => SimdOp::CmpLt,
                            BinOp::Le => SimdOp::CmpLe,
                            BinOp::Eq => SimdOp::CmpEq,
                            BinOp::Gt => SimdOp::CmpGt,
                            BinOp::Ge => SimdOp::CmpGe,
                            BinOp::Ne => SimdOp::CmpNe,
                            other => {
                                self.errs.push(Diagnostic::err("E_SIMD_UNSUPPORTED_OP", format!("unsupported SIMD binary op {:?}", other), sp));
                                SimdOp::Add
                            }
                        };
                        let dst_ty = if matches!(sop, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq | SimdOp::CmpGt | SimdOp::CmpGe | SimdOp::CmpNe) {
                            MirType::Prim(PrimType::U64)
                        } else {
                            MirType::Simd(st)
                        };
                        let dst = self.alloc_vreg(dst_ty, None);
                        self.emit(MirInst::SimdBin { dst, op: sop, lhs: lr, rhs: rr, ty: st });
                        dst
                    }
                    MirType::Enum(ref ename) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                        // v0.11 (#28): Unit enums compare tag directly; payload enums allow `==`/`!=`
                        // iff at least one operand is a unit variant (comparing only the tag via AggregateGet(0)
                        // so both RefEval and native x86 agree bit-for-bit!).
                        let has_payload = self.enum_layouts.get(ename).map_or(false, |el| el.max_payload_slots > 0);
                        let dst = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                        if has_payload {
                            let lhs_unit = self.is_unit_enum_variant_expr(*lhs, ename);
                            let rhs_unit = self.is_unit_enum_variant_expr(*rhs, ename);
                            if !lhs_unit && !rhs_unit {
                                self.errs.push(Diagnostic::err(
                                    "E_BINOP_INVALID_TYPE",
                                    format!("equality {:?} is not supported on payload enum '{}' unless one side is a unit variant; use `match` instead", op, ename),
                                    sp,
                                ));
                                self.emit(MirInst::ConstBool { dst, val: false });
                            } else {
                                let ltag = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                                let rtag = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                                self.emit(MirInst::AggregateGet { dst: ltag, agg: lr, field_idx: 0, ty: MirType::Prim(PrimType::U32) });
                                self.emit(MirInst::AggregateGet { dst: rtag, agg: rr, field_idx: 0, ty: MirType::Prim(PrimType::U32) });
                                self.emit(MirInst::Binary { dst, op, lhs: ltag, rhs: rtag, ty: PrimType::U32, no_overflow_proven: true, span: sp });
                            }
                        } else {
                            self.emit(MirInst::Binary { dst, op, lhs: lr, rhs: rr, ty: PrimType::U32, no_overflow_proven: true, span: sp });
                        }
                        dst
                    }
                    MirType::Prim(p) => {
                        // P0-04: Exhaustive primitive binary operator legality check!
                        match op {
                            BinOp::And | BinOp::Or => {
                                if p != PrimType::Bool {
                                    self.errs.push(Diagnostic::err(
                                        "E_LOGIC_NON_BOOL",
                                        format!("logical op {:?} requires bool operands, got {:?}", op, p),
                                        sp,
                                    ));
                                }
                            }
                            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap => {
                                if !(p.is_int() || p.is_float()) {
                                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("arithmetic op {:?} is not defined for {:?}", op, p), sp));
                                }
                            }
                            BinOp::Rem | BinOp::Shl | BinOp::Shr => {
                                if !p.is_int() {
                                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("integer op {:?} is not defined for {:?}", op, p), sp));
                                }
                            }
                            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                                if !(p.is_int() || p == PrimType::Bool) {
                                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("bitwise op {:?} is not defined for {:?}", op, p), sp));
                                }
                            }
                            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                                if !(p.is_int() || p.is_float()) {
                                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", format!("ordering op {:?} is not defined for {:?}", op, p), sp));
                                }
                            }
                            BinOp::Eq | BinOp::Ne => {
                                if p == PrimType::Void {
                                    self.errs.push(Diagnostic::err("E_BINOP_INVALID_TYPE", "equality is not defined for void", sp));
                                }
                            }
                        }
                        let dst_p = if is_cmp || matches!(op, BinOp::And | BinOp::Or) { PrimType::Bool } else { p };
                        let dst = self.alloc_vreg(MirType::Prim(dst_p), None);
                        let wrap = matches!(op, BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap);
                        self.emit(MirInst::Binary { dst, op, lhs: lr, rhs: rr, ty: p, no_overflow_proven: wrap, span: sp });
                        dst
                    }
                    other => {
                        self.errs.push(Diagnostic::err(
                            "E_BINOP_INVALID_TYPE",
                            format!("binary op {:?} is not defined for non-primitive type {:?}", op, other),
                            sp,
                        ));
                        let dst = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                        self.emit(MirInst::ConstBool { dst, val: false });
                        dst
                    }
                }
            }
            ExprKind::Cast { expr, ty } => {
                let target_ty = resolve_type_full(ty, self.structs, self.struct_layouts, self.enums, Provenance::Owned(0), self.errs);
                let sr = self.lower_expr(*expr, None);
                let src_ty = self.vreg_types[sr as usize].clone();
                let from = match src_ty {
                    MirType::Prim(p) if p != PrimType::Void => p,
                    _ => {
                        self.errs.push(Diagnostic::err(
                            "E_CAST_NON_PRIMITIVE",
                            format!("cannot cast from non-primitive type {:?}", src_ty),
                            sp,
                        ));
                        PrimType::U64
                    }
                };
                let to = match target_ty {
                    MirType::Prim(p) if p != PrimType::Void => p,
                    _ => {
                        self.errs.push(Diagnostic::err(
                            "E_CAST_NON_PRIMITIVE",
                            format!("cannot cast to non-primitive type {:?}", target_ty),
                            sp,
                        ));
                        PrimType::U64
                    }
                };
                if (from.is_float() && to == PrimType::Bool) || (from == PrimType::Bool && to.is_float()) {
                    self.errs.push(Diagnostic::err(
                        "E_CAST_INVALID",
                        format!("cannot cast directly between {:?} and {:?}; compare explicitly instead", from, to),
                        sp,
                    ));
                }
                let dst = self.alloc_vreg(MirType::Prim(to), None);
                self.emit(MirInst::Cast { dst, src: sr, from, to, span: sp });
                dst
            }
            ExprKind::Field { base, field } => {
                if field == "len" {
                    let br = self.lower_expr(*base, None);
                    if let Some(&fvr) = self.struct_fields.get(&br).and_then(|m| m.get("len")) {
                        return fvr;
                    }
                    let bty = self.vreg_types[br as usize].clone();
                    if let MirType::Array { len, .. } = bty {
                        let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::ConstInt { dst, ty: PrimType::U64, val: len as u64 });
                        return dst;
                    }
                    if !matches!(bty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                        self.errs.push(Diagnostic::err(
                            "E_LEN_NON_BUFFER",
                            format!("'.len' requires Slice<T>, MutSlice<T>, Table<T>, or [T; N], got {:?}", bty),
                            sp,
                        ));
                        let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                        return z;
                    }
                    let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::SliceLen { dst, slice: br });
                    return dst;
                }
                if let Some((base_e, idx_e, col_path)) = self.extract_table_field_chain(eid) {
                    let br = self.lower_expr(base_e, None);
                    let ir = self.lower_expr(idx_e, Some(&MirType::Prim(PrimType::U64)));
                    if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                        self.errs.push(Diagnostic::err(
                            "E_TYPE_MISMATCH",
                            format!("table index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                            sp,
                        ));
                    }
                    let bty = self.vreg_types[br as usize].clone();
                    if let MirType::Table { struct_name, prov, .. } = bty {
                        if let Some(col) = self.structs.get(&struct_name).and_then(|l| l.find_col(&col_path)).cloned() {
                            if col.array_len.is_some() {
                                self.errs.push(Diagnostic::err("E_TABLE_ARRAY_INDEX", format!("table array column '{}' requires element index `tbl[row].{}[idx]`", col_path, col_path), sp));
                                let z = self.alloc_vreg(MirType::Prim(col.elem), None);
                                self.emit(MirInst::ConstInt { dst: z, ty: col.elem, val: 0 });
                                return z;
                            }
                            let dst = self.alloc_vreg(MirType::Prim(col.elem), None);
                            self.emit(MirInst::Load {
                                dst, base: br, index: ir, elem: col.elem, col: Some(col.col_index),
                                bounds: BoundsProof::Unproven, align: AlignProof::Unaligned,
                                alias: prov_to_alias(prov), span: sp,
                            });
                            return dst;
                        }
                    }
                }
                // Local SROA struct field read: `p.x` or `p.pos.x`
                let br = self.lower_expr(*base, None);
                if let Some(&fvr) = self.struct_fields.get(&br).and_then(|m| m.get(field.as_str())) {
                    return fvr;
                }
                self.errs.push(Diagnostic::err("E_FIELD_ACCESS", format!("unknown field '.{}'", field), sp));
                let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                z
            }
            ExprKind::Index { base, index } => {
                // Wave-22 (#8): Strided `Table<T>` inline array column read: `tbl[row].arr[idx]`
                if let Some((tbl_e, row_e, col_path)) = self.extract_table_field_chain(*base) {
                    let br = self.lower_expr(tbl_e, None);
                    let rr = self.lower_expr(row_e, Some(&MirType::Prim(PrimType::U64)));
                    let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                    if self.vreg_types[rr as usize] != MirType::Prim(PrimType::U64)
                        || self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64)
                    {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "table row and array indices must have type u64", sp));
                    }
                    if let MirType::Table { struct_name, prov, .. } = self.vreg_types[br as usize].clone() {
                        if let Some(col) = self.structs.get(&struct_name).and_then(|l| l.find_col(&col_path)).cloned() {
                            if let Some(arr_len) = col.array_len {
                                let dst = self.alloc_vreg(MirType::Prim(col.elem), None);
                                self.emit(MirInst::TableArrayLoad {
                                    dst, base: br, row: rr, index: ir, elem: col.elem,
                                    col: col.col_index, arr_len, bounds: BoundsProof::Unproven,
                                    alias: prov_to_alias(prov), span: sp,
                                });
                                return dst;
                            }
                        }
                    }
                }
                let br = self.lower_expr(*base, None);
                let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("slice/array index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                        sp,
                    ));
                }
                let bty = self.vreg_types[br as usize].clone();
                if let MirType::Array { elem, len } = bty {
                    let dst = self.alloc_vreg(MirType::Prim(elem), None);
                    self.emit(MirInst::ArrayLoad { dst, base: br, index: ir, elem, len, bounds: BoundsProof::Unproven, span: sp });
                    return dst;
                }
                let (elem, alias) = match bty {
                    MirType::Slice { elem, prov, .. } | MirType::MutSlice { elem, prov, .. } => (elem, prov_to_alias(prov)),
                    _ => {
                        self.errs.push(Diagnostic::err("E_INDEX_BASE", "indexing requires Slice<T>, MutSlice<T>, or [T; N]", sp));
                        (PrimType::U64, AliasClass::MayAlias)
                    }
                };
                let dst = self.alloc_vreg(MirType::Prim(elem), None);
                self.emit(MirInst::Load {
                    dst, base: br, index: ir, elem, col: None,
                    bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp,
                });
                dst
            }
            ExprKind::MethodCall { receiver, method, type_args, args } => {
                let rr = self.lower_expr(*receiver, None);
                let rty = self.vreg_types[rr as usize].clone();
                match (rty, method.as_str()) {
                    (MirType::Arena(rname), "alloc_slice") => {
                        if type_args.len() != 1 {
                            self.errs.push(Diagnostic::err("E_GENERIC_ARITY", format!("alloc_slice expects 1 type argument, got {}", type_args.len()), sp));
                        }
                        let elem = match type_args.first().and_then(|a| PrimType::from_name(&a.name)) {
                            Some(p) if p != PrimType::Void => p,
                            _ => {
                                self.errs.push(Diagnostic::err("E_TYPE_SLICE_ELEM", "alloc_slice requires a valid non-void primitive type argument", sp));
                                PrimType::U8
                            }
                        };
                        if args.len() != 1 {
                            self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("alloc_slice expects 1 length argument, got {}", args.len()), sp));
                        }
                        let len_r = args.first().map(|&a| {
                            let r = self.lower_expr(a, Some(&MirType::Prim(PrimType::U64)));
                            if !matches!(self.vreg_types[r as usize], MirType::Prim(PrimType::U64 | PrimType::U32 | PrimType::I64 | PrimType::I32)) {
                                self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "alloc_slice length must be an integer", sp));
                            }
                            r
                        }).unwrap_or_else(|| {
                            let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                            self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                            z
                        });
                        let aid = self.next_alias; self.next_alias += 1;
                        let reg = rname.unwrap_or_else(|| "arena".into());
                        let dst = self.alloc_vreg(MirType::MutSlice { elem, region: Some(reg.clone()), prov: Provenance::Owned(aid) }, None);
                        self.emit(MirInst::ArenaAllocSlice { dst, arena: rr, elem, len: len_r, region_name: reg });
                        dst
                    }
                    (MirType::Arena(rname), "alloc_table") => {
                        if type_args.len() != 1 {
                            self.errs.push(Diagnostic::err("E_GENERIC_ARITY", format!("alloc_table expects 1 type argument, got {}", type_args.len()), sp));
                        }
                        let sn = type_args.first().map(|a| a.name.clone()).unwrap_or_default();
                        let col_count = match self.structs.get(&sn) {
                            Some(l) => l.columns.len() as u32,
                            None => {
                                self.errs.push(Diagnostic::err("E_LAW1_TABLE_ELEM", format!("alloc_table<{}> requires a flat struct", sn), sp));
                                1
                            }
                        };
                        if args.len() != 1 {
                            self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("alloc_table expects 1 length argument, got {}", args.len()), sp));
                        }
                        let len_r = args.first().map(|&a| {
                            let r = self.lower_expr(a, Some(&MirType::Prim(PrimType::U64)));
                            if !matches!(self.vreg_types[r as usize], MirType::Prim(PrimType::U64 | PrimType::U32 | PrimType::I64 | PrimType::I32)) {
                                self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "alloc_table length must be an integer", sp));
                            }
                            r
                        }).unwrap_or_else(|| {
                            let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                            self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                            z
                        });
                        let aid = self.next_alias; self.next_alias += 1;
                        let reg = rname.unwrap_or_else(|| "arena".into());
                        let dst = self.alloc_vreg(MirType::Table { struct_name: sn.clone(), region: Some(reg.clone()), prov: Provenance::Owned(aid) }, None);
                        self.emit(MirInst::ArenaAllocTable { dst, arena: rr, struct_name: sn, len: len_r, col_count, region_name: reg });
                        dst
                    }
                    (MirType::Arena(rname), "reset") => {
                        self.emit(MirInst::ArenaReset { arena: rr, region_name: rname.unwrap_or_else(|| "arena".into()), span: sp });
                        self.alloc_vreg(MirType::Prim(PrimType::Void), None)
                    }
                    (MirType::Arena(rname), "freeze") => {
                        if !args.is_empty() {
                            self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("arena.freeze() expects 0 arguments, got {}", args.len()), sp));
                        }
                        self.emit(MirInst::ArenaFreeze { arena: rr, region_name: rname.unwrap_or_else(|| "arena".into()), span: sp });
                        self.alloc_vreg(MirType::Prim(PrimType::Void), None)
                    }
                    (MirType::ExtentPool(_), "map_ro_sealed" | "map_ro_worm" | "map_ro_flock") => {
                        let (sealed_only, worm_non_shrinking) = match method.as_str() {
                            "map_ro_sealed" => (true, true),
                            "map_ro_worm" => (false, true),
                            _ => (false, false),
                        };
                        if args.len() != 3 {
                            self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("ExtentPool.{} expects 3 arguments (slot: u64, fd: i64, len: u64), got {}", method, args.len()), sp));
                            return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                        }
                        let slot = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                        let fd = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::I64)));
                        let len = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                        if self.vreg_types[slot as usize] != MirType::Prim(PrimType::U64)
                            || self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                            || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                        {
                            self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("ExtentPool.{} expects (u64, i64, u64)", method), sp));
                        }
                        let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                        self.emit(MirInst::ExtentMapRo { dst, pool: rr, slot, fd, len, sealed_only, worm_non_shrinking, span: sp });
                        dst
                    }
                    (MirType::ExtentPool(rname), "unmap") => {
                        if args.len() != 1 {
                            self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("ExtentPool.unmap expects 1 argument (slot: u64), got {}", args.len()), sp));
                            return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                        }
                        let slot = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                        if self.vreg_types[slot as usize] != MirType::Prim(PrimType::U64) {
                            self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "ExtentPool.unmap expects (u64)", sp));
                        }
                        let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                        self.emit(MirInst::ExtentUnmap { dst, pool: rr, slot, region_name: rname.unwrap_or_else(|| "extent_pool".into()), span: sp });
                        dst
                    }
                    (MirType::Struct(tn), m) | (MirType::Enum(tn), m) => {
                        let mfn = format!("{}__{}", tn, m);
                        if self.fn_id_map.contains_key(mfn.as_str()) {
                            self.lower_user_call(&mfn, Some((*receiver, rr)), args, sp)
                        } else {
                            self.errs.push(Diagnostic::err("E_METHOD_UNKNOWN", format!("unknown method '{}' on type '{}'", m, tn), sp));
                            self.alloc_vreg(MirType::Prim(PrimType::Void), None)
                        }
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_METHOD_UNKNOWN", format!("unknown method '{}'", method), sp));
                        self.alloc_vreg(MirType::Prim(PrimType::Void), None)
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => {
                self.lower_call(callee, args, hint, sp)
            }
            ExprKind::SubSlice { base, lo, hi } => {
                // v0.10 (M3): Evaluate `base` strictly ONCE; open-ended `hi: None` emits `MirInst::SliceLen(br)`.
                let br = self.lower_expr(*base, None);
                let lor = self.lower_expr(*lo, Some(&MirType::Prim(PrimType::U64)));
                let bty = self.vreg_types[br as usize].clone();
                if self.vreg_types[lor as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("sub-slice start must have type u64, got {:?}", self.vreg_types[lor as usize]), sp));
                }
                // F-01: SubSlice inherits EXACT root provenance, region, and mutability (NEVER mints fresh Owned ID!)
                let (elem, is_mut, dst_ty, alias) = match bty {
                    MirType::Slice { elem, region, prov } => (elem, false, MirType::Slice { elem, region, prov }, prov_to_alias(prov)),
                    MirType::MutSlice { elem, region, prov } => (elem, true, MirType::MutSlice { elem, region, prov }, prov_to_alias(prov)),
                    other => {
                        self.errs.push(Diagnostic::err("E_SUBSLICE_BASE", format!("sub-slicing requires Slice<T> or MutSlice<T>, got {:?}", other), sp));
                        let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                        return z;
                    }
                };
                let hir = match hi {
                    Some(he) => {
                        let r = self.lower_expr(*he, Some(&MirType::Prim(PrimType::U64)));
                        if self.vreg_types[r as usize] != MirType::Prim(PrimType::U64) {
                            self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("sub-slice end must have type u64, got {:?}", self.vreg_types[r as usize]), sp));
                        }
                        r
                    }
                    None => {
                        let r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                        self.emit(MirInst::SliceLen { dst: r, slice: br });
                        r
                    }
                };
                let dst = self.alloc_vreg(dst_ty, None);
                let len_dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::SubSlice {
                    dst, len_dst, base: br, lo: lor, hi: hir, elem, is_mut,
                    bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp,
                });
                dst
            }
            ExprKind::StructLit { name, fields, .. } => {
                // P0-04: Validate and lower flat struct literals via zero-overhead SROA (NEVER silently emit ConstInt(0)!)
                let Some(sd) = self.struct_defs.get(name.as_str()).copied() else {
                    self.errs.push(Diagnostic::err("E_UNKNOWN_STRUCT", format!("unknown struct '{}' in struct literal", name), sp));
                    let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                    return z;
                };
                let mut expected_fields: HashMap<&str, MirType> = HashMap::new();
                for fd in &sd.fields {
                    let fty = resolve_type_full(&fd.ty, self.structs, self.struct_layouts, self.enums, Provenance::Owned(0), self.errs);
                    expected_fields.insert(fd.name.as_str(), fty);
                }
                let mut lowered_map: HashMap<String, VReg> = HashMap::new();
                for (fname, fexpr) in fields {
                    if lowered_map.contains_key(fname.as_str()) {
                        self.errs.push(Diagnostic::err("E_STRUCT_LIT_DUP_FIELD", format!("duplicate field '{}' in struct literal '{}'", fname, name), sp));
                        continue;
                    }
                    let Some(exp_ty) = expected_fields.get(fname.as_str()) else {
                        self.errs.push(Diagnostic::err("E_STRUCT_LIT_UNKNOWN_FIELD", format!("unknown field '{}' on struct '{}'", fname, name), sp));
                        let _ = self.lower_expr(*fexpr, None);
                        continue;
                    };
                    let fvr = self.lower_expr(*fexpr, Some(exp_ty));
                    let act_ty = self.vreg_types[fvr as usize].clone();
                    if !Self::types_compatible(&act_ty, exp_ty) {
                        self.errs.push(Diagnostic::err(
                            "E_STRUCT_LIT_FIELD_TYPE",
                            format!("field '{}.{}' type mismatch: expected {:?}, got {:?}", name, fname, exp_ty, act_ty),
                            sp,
                        ));
                    }
                    lowered_map.insert(fname.clone(), fvr);
                }
                for fd in &sd.fields {
                    if !lowered_map.contains_key(fd.name.as_str()) {
                        self.errs.push(Diagnostic::err(
                            "E_STRUCT_LIT_MISSING_FIELD",
                            format!("missing field '{}' in struct literal '{}'", fd.name, name),
                            sp,
                        ));
                    }
                }
                let dst = self.alloc_vreg(MirType::Struct(name.clone()), None);
                self.struct_fields.insert(dst, lowered_map);
                dst
            }
        }
    }

    fn lower_call(&mut self, callee: &str, args: &[ExprId], hint: Option<&MirType>, sp: Span) -> VReg {
        // Built-in SIMD & hardware intrinsics
        match callee {
            "disjoint_check" if args.len() == 2 => {
                let a = self.lower_expr(args[0], None);
                let b = self.lower_expr(args[1], None);
                self.emit(MirInst::DisjointCheck { a, b, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "crc32c_u8" | "crc32c_u64" if args.len() == 2 => {
                let is_u64 = callee == "crc32c_u64";
                let acc = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let vty = if is_u64 { PrimType::U64 } else { PrimType::U8 };
                let val = self.lower_expr(args[1], Some(&MirType::Prim(vty)));
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                self.emit(MirInst::Crc32c { dst, acc, val, is_u64 });
                return dst;
            }
            "simd::broadcast" if args.len() == 1 => {
                let st = match hint { Some(MirType::Simd(s)) => *s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let sc = self.lower_expr(args[0], Some(&MirType::Prim(st.elem)));
                if self.vreg_types[sc as usize] != MirType::Prim(st.elem) {
                    self.errs.push(Diagnostic::err(
                        "E_SIMD_TYPE_MISMATCH",
                        format!("simd::broadcast requires scalar of type {:?}, got {:?}", MirType::Prim(st.elem), self.vreg_types[sc as usize]),
                        sp,
                    ));
                }
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdBroadcast { dst, scalar: sc, ty: st });
                return dst;
            }
            "simd::load" if args.len() == 2 => {
                let br = self.lower_expr(args[0], None);
                let ir = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("simd::load index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                        sp,
                    ));
                }
                let Some(slice_elem) = self.vreg_types[br as usize].elem_prim() else {
                    self.errs.push(Diagnostic::err("E_SIMD_ELEM_MISMATCH", "simd::load requires Slice<T> or MutSlice<T> base", sp));
                    return self.alloc_vreg(MirType::Simd(SimdType { elem: PrimType::F32, lanes: 16 }), None);
                };
                let st = match hint {
                    Some(MirType::Simd(s)) => {
                        if s.elem != slice_elem {
                            self.errs.push(Diagnostic::err(
                                "E_SIMD_ELEM_MISMATCH",
                                format!("simd::load element mismatch: slice holds {:?} but vector expects {:?}", slice_elem, s.elem),
                                sp,
                            ));
                        }
                        *s
                    }
                    _ => SimdType { elem: slice_elem, lanes: (64 / slice_elem.byte_size().max(1)) as u8 },
                };
                let alias = self.vreg_types[br as usize].provenance().map(prov_to_alias).unwrap_or(AliasClass::MayAlias);
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdLoad { dst, base: br, index: ir, col: None, ty: st, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp });
                return dst;
            }
            "simd::store" if args.len() == 3 => {
                let br = self.lower_expr(args[0], None);
                let ir = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("simd::store index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                        sp,
                    ));
                }
                let vr = self.lower_expr(args[2], None);
                let st = match self.vreg_types[vr as usize] {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_ELEM_MISMATCH", "simd::store value must be a SIMD vector", sp));
                        SimdType { elem: PrimType::F32, lanes: 16 }
                    }
                };
                match &self.vreg_types[br as usize] {
                    MirType::MutSlice { elem, .. } => {
                        if *elem != st.elem {
                            self.errs.push(Diagnostic::err("E_SIMD_ELEM_MISMATCH", format!("simd::store element mismatch: slice {:?} vs vector {:?}", elem, st.elem), sp));
                        }
                    }
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "cannot simd::store through immutable Slice<T>", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_ELEM_MISMATCH", "simd::store requires MutSlice<T> base", sp));
                    }
                }
                let alias = self.vreg_types[br as usize].provenance().map(prov_to_alias).unwrap_or(AliasClass::MayAlias);
                self.emit(MirInst::SimdStore { base: br, index: ir, val: vr, col: None, ty: st, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "simd::fma" if args.len() == 3 => {
                let a = self.lower_expr(args[0], hint);
                let aty = self.vreg_types[a as usize].clone();
                let b = self.lower_expr(args[1], Some(&aty));
                let c = self.lower_expr(args[2], Some(&aty));
                let bty = self.vreg_types[b as usize].clone();
                let cty = self.vreg_types[c as usize].clone();
                let st = match aty {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::fma requires SIMD operands, got {:?}", aty), sp));
                        return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                    }
                };
                if bty != MirType::Simd(st) || cty != MirType::Simd(st) {
                    self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::fma operand types must all match {:?}, got {:?} and {:?}", st, bty, cty), sp));
                    return self.alloc_vreg(MirType::Simd(st), None);
                }
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdFma { dst, a, b, c, ty: st });
                return dst;
            }
            "simd::fast_min" | "simd::fast_max" | "simd::ieee_min" | "simd::ieee_max" if args.len() == 2 => {
                let op = match callee {
                    "simd::fast_min" => SimdOp::FastMin,
                    "simd::fast_max" => SimdOp::FastMax,
                    "simd::ieee_min" => SimdOp::IeeeMin,
                    _ => SimdOp::IeeeMax,
                };
                let a = self.lower_expr(args[0], hint);
                let aty = self.vreg_types[a as usize].clone();
                let b = self.lower_expr(args[1], Some(&aty));
                let bty = self.vreg_types[b as usize].clone();
                let st = match aty {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("{} requires SIMD operands, got {:?}", callee, aty), sp));
                        return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                    }
                };
                if bty != MirType::Simd(st) {
                    self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("{} rhs type mismatch: expected {:?}, got {:?}", callee, st, bty), sp));
                    return self.alloc_vreg(MirType::Simd(st), None);
                }
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdBin { dst, op, lhs: a, rhs: b, ty: st });
                return dst;
            }
            "simd::sqrt" if args.len() == 1 => {
                let a = self.lower_expr(args[0], hint);
                let aty = self.vreg_types[a as usize].clone();
                let st = match aty {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::sqrt requires SIMD operand, got {:?}", aty), sp));
                        return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                    }
                };
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdUnary { dst, op: SimdOp::Sqrt, src: a, ty: st });
                return dst;
            }
            "intrinsic::sqrt_f32" | "intrinsic::sqrt_f64" if args.len() == 1 => {
                let pt = if callee == "intrinsic::sqrt_f32" { PrimType::F32 } else { PrimType::F64 };
                let a = self.lower_expr(args[0], Some(&MirType::Prim(pt)));
                if self.vreg_types[a as usize] != MirType::Prim(pt) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires {:?}", callee, pt), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(pt), None);
                self.emit(MirInst::Unary { dst, op: UnaryOp::Sqrt, src: a, ty: pt, span: sp });
                return dst;
            }
            "cpu::runtime_caps" if args.is_empty() => {
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::CpuCaps { dst });
                return dst;
            }
            "simd::hsum" | "simd::hmax" if args.len() == 1 => {
                let op = if callee == "simd::hsum" { SimdOp::HSum } else { SimdOp::HMax };
                let a = self.lower_expr(args[0], None);
                let aty = self.vreg_types[a as usize].clone();
                let st = match aty {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("{} requires SIMD operand, got {:?}", callee, aty), sp));
                        return self.alloc_vreg(MirType::Prim(PrimType::F32), None);
                    }
                };
                let dst = self.alloc_vreg(MirType::Prim(st.elem), None);
                self.emit(MirInst::SimdReduce { dst, op, src: a, ty: st });
                return dst;
            }
            "simd::select" if args.len() == 3 => {
                let m = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let mty = self.vreg_types[m as usize].clone();
                let a = self.lower_expr(args[1], hint);
                let aty = self.vreg_types[a as usize].clone();
                let b = self.lower_expr(args[2], Some(&aty));
                let bty = self.vreg_types[b as usize].clone();
                if !matches!(mty, MirType::Prim(PrimType::U64 | PrimType::U32)) {
                    self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::select mask must be u64/u32, got {:?}", mty), sp));
                }
                let st = match aty {
                    MirType::Simd(s) => s,
                    _ => {
                        self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::select requires SIMD operands, got {:?}", aty), sp));
                        return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                    }
                };
                if bty != MirType::Simd(st) {
                    self.errs.push(Diagnostic::err("E_SIMD_TYPE_MISMATCH", format!("simd::select rhs type mismatch: expected {:?}, got {:?}", st, bty), sp));
                    return self.alloc_vreg(MirType::Simd(st), None);
                }
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdSelect { dst, mask: m, a, b, ty: st });
                return dst;
            }
            "os::arg_count" if args.is_empty() => {
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::ArgCount, args: vec![], span: sp });
                return dst;
            }
            "os::arg_len" if args.len() == 1 => {
                let idx = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::ArgLen, args: vec![idx], span: sp });
                return dst;
            }
            "os::arg_copy" if args.len() == 2 => {
                let idx = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let dst_buf = self.lower_expr(args[1], None);
                if !matches!(self.vreg_types[dst_buf as usize], MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::arg_copy arg 1 requires MutSlice<u8>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::ArgCopy, args: vec![idx, dst_buf], span: sp });
                return dst;
            }
            "os::read_file" if args.len() == 2 => {
                let path = self.lower_expr(args[0], None);
                let dst_buf = self.lower_expr(args[1], None);
                if !matches!(self.vreg_types[path as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::read_file arg 0 requires Slice<u8>", sp));
                }
                if !matches!(self.vreg_types[dst_buf as usize], MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::read_file arg 1 requires MutSlice<u8>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::ReadFile, args: vec![path, dst_buf], span: sp });
                return dst;
            }
            "os::write_file" if args.len() == 2 => {
                let path = self.lower_expr(args[0], None);
                let data = self.lower_expr(args[1], None);
                if !matches!(self.vreg_types[path as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::write_file arg 0 requires Slice<u8>", sp));
                }
                if !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::write_file arg 1 requires Slice<u8>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::WriteFile, args: vec![path, data], span: sp });
                return dst;
            }
            "os::stdout_write" | "os::stderr_write" if args.len() == 1 => {
                let op = if callee == "os::stdout_write" { OsOp::StdoutWrite } else { OsOp::StderrWrite };
                let data = self.lower_expr(args[0], None);
                if !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires Slice<u8>", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op, args: vec![data], span: sp });
                return dst;
            }
            "os::exit" if args.len() == 1 => {
                let code = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I32)));
                self.emit(MirInst::OsCall { dst: None, op: OsOp::Exit, args: vec![code], span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "os::monotonic_ms" if args.is_empty() => {
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::MonotonicMs, args: vec![], span: sp });
                return dst;
            }
            "os::sleep_ms" if args.len() == 1 => {
                let ms = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ms as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::sleep_ms arg 0 requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::SleepMs, args: vec![ms], span: sp });
                return dst;
            }
            "os::stdin_read_timeout" if args.len() == 2 => {
                let timeout_ms = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let dst_buf = self.lower_expr(args[1], None);
                if self.vreg_types[timeout_ms as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::stdin_read_timeout arg 0 requires u64", sp));
                }
                if !matches!(self.vreg_types[dst_buf as usize], MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::stdin_read_timeout arg 1 requires MutSlice<u8>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::StdinReadTimeout, args: vec![timeout_ms, dst_buf], span: sp });
                return dst;
            }
            "os::stdin_raw" if args.len() == 1 => {
                let on = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::Bool)));
                if self.vreg_types[on as usize] != MirType::Prim(PrimType::Bool) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::stdin_raw arg 0 requires bool", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::StdinRaw, args: vec![on], span: sp });
                return dst;
            }
            "mem::load_u16_le" | "mem::load_u32_le" | "mem::load_u64_le" => {
                let (width, dst_prim): (u8, PrimType) = match callee {
                    "mem::load_u16_le" => (2, PrimType::U32),
                    "mem::load_u32_le" => (4, PrimType::U32),
                    _ => (8, PrimType::U64),
                };
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 2 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(dst_prim), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if !matches!(
                    self.vreg_types[br as usize],
                    MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }
                ) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 1 offset requires u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(dst_prim), None);
                self.emit(MirInst::ByteLoadLe { dst, base: br, byte_off: off, width, bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            "mem::store_u16_le" | "mem::store_u32_le" | "mem::store_u64_le" => {
                let (width, val_prim): (u8, PrimType) = match callee {
                    "mem::store_u16_le" => (2, PrimType::U32),
                    "mem::store_u32_le" => (4, PrimType::U32),
                    _ => (8, PrimType::U64),
                };
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 3 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let vr = self.lower_expr(args[2], Some(&MirType::Prim(val_prim)));
                match &self.vreg_types[br as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("cannot {} through immutable Slice<u8>; use MutSlice<u8>", callee), sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires MutSlice<u8>", callee), sp));
                    }
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 1 offset requires u64", callee), sp));
                }
                if self.vreg_types[vr as usize] != MirType::Prim(val_prim) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 2 value requires {:?}", callee, val_prim), sp));
                }
                self.emit(MirInst::ByteStoreLe { base: br, byte_off: off, val: vr, width, bounds: BoundsProof::Unproven, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "bit::rotl32" | "bit::rotr32" | "bit::rotl64" | "bit::rotr64" => {
                let is_left = matches!(callee, "bit::rotl32" | "bit::rotl64");
                let is_u64 = matches!(callee, "bit::rotl64" | "bit::rotr64");
                let pty = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 2 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(pty), None);
                }
                let xr = self.lower_expr(args[0], Some(&MirType::Prim(pty)));
                let kr = self.lower_expr(args[1], Some(&MirType::Prim(pty)));
                if self.vreg_types[xr as usize] != MirType::Prim(pty) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires {:?}", callee, pty), sp));
                }
                if self.vreg_types[kr as usize] != MirType::Prim(pty) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 1 requires {:?}", callee, pty), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(pty), None);
                self.emit(MirInst::BitRot { dst, val: xr, count: kr, is_left, is_u64 });
                return dst;
            }
            "os::monotonic_ns" => {
                if !args.is_empty() {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::monotonic_ns expects 0 arguments, got {}", args.len()), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::MonotonicNs, args: vec![], span: sp });
                return dst;
            }
            "os::udp_bind" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_bind expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let ip = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let port = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let sockbuf = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                let reuse = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::Bool)));
                if self.vreg_types[ip as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_bind arg 0 (ipv4_host) requires u32", sp));
                }
                if self.vreg_types[port as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_bind arg 1 (port) requires u32", sp));
                }
                if self.vreg_types[sockbuf as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_bind arg 2 (sockbuf_bytes) requires u32", sp));
                }
                if self.vreg_types[reuse as usize] != MirType::Prim(PrimType::Bool) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_bind arg 3 (reuseport) requires bool", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpBind, args: vec![ip, port, sockbuf, reuse], span: sp });
                return dst;
            }
            "os::udp_local_port" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_local_port expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_local_port arg 0 (fd) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpLocalPort, args: vec![fd], span: sp });
                return dst;
            }
            "os::udp_sendto" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_sendto expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let len = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let peer = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendto arg 0 (fd) requires i64", sp));
                }
                if !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendto arg 1 (buf) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendto arg 2 (len) requires u64", sp));
                }
                if self.vreg_types[peer as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendto arg 3 (peer_ip_port) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpSendTo, args: vec![fd, buf, len, peer], span: sp });
                return dst;
            }
            "os::udp_recvfrom" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_recvfrom expects 3 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let out_peer = self.lower_expr(args[2], None);
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvfrom arg 0 (fd) requires i64", sp));
                }
                match &self.vreg_types[buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::udp_recvfrom arg 1 (buf) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvfrom arg 1 (buf) requires MutSlice<u8>", sp));
                    }
                }
                match &self.vreg_types[out_peer as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::udp_recvfrom arg 2 (out_peer) requires MutSlice<u64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvfrom arg 2 (out_peer) requires MutSlice<u64>", sp));
                    }
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpRecvFrom, args: vec![fd, buf, out_peer], span: sp });
                return dst;
            }
            "os::udp_sendmmsg" => {
                if args.len() != 6 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_sendmmsg expects 6 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let arena_buf = self.lower_expr(args[1], None);
                let stride = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let lens = self.lower_expr(args[3], None);
                let peers = self.lower_expr(args[4], None);
                let count = self.lower_expr(args[5], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 0 (fd) requires i64", sp));
                }
                if !matches!(self.vreg_types[arena_buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 1 (arena_buf) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[stride as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 2 (stride) requires u64", sp));
                }
                if !matches!(self.vreg_types[lens as usize], MirType::Slice { elem: PrimType::U64, .. } | MirType::MutSlice { elem: PrimType::U64, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 3 (lens) requires Slice<u64> or MutSlice<u64>", sp));
                }
                if !matches!(self.vreg_types[peers as usize], MirType::Slice { elem: PrimType::U64, .. } | MirType::MutSlice { elem: PrimType::U64, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 4 (peers) requires Slice<u64> or MutSlice<u64>", sp));
                }
                if self.vreg_types[count as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_sendmmsg arg 5 (count) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpSendMmsg, args: vec![fd, arena_buf, stride, lens, peers, count], span: sp });
                return dst;
            }
            "os::udp_recvmmsg" => {
                if args.len() != 6 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_recvmmsg expects 6 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let arena_buf = self.lower_expr(args[1], None);
                let stride = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let out_lens = self.lower_expr(args[3], None);
                let out_peers = self.lower_expr(args[4], None);
                let max_count = self.lower_expr(args[5], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 0 (fd) requires i64", sp));
                }
                match &self.vreg_types[arena_buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::udp_recvmmsg arg 1 (arena_buf) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 1 (arena_buf) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[stride as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 2 (stride) requires u64", sp));
                }
                match &self.vreg_types[out_lens as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::udp_recvmmsg arg 3 (out_lens) requires MutSlice<u64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 3 (out_lens) requires MutSlice<u64>", sp));
                    }
                }
                match &self.vreg_types[out_peers as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::udp_recvmmsg arg 4 (out_peers) requires MutSlice<u64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 4 (out_peers) requires MutSlice<u64>", sp));
                    }
                }
                if self.vreg_types[max_count as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_recvmmsg arg 5 (max_count) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpRecvMmsg, args: vec![fd, arena_buf, stride, out_lens, out_peers, max_count], span: sp });
                return dst;
            }
            "os::udp_poll" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_poll expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let timeout_us = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_poll arg 0 (fd) requires i64", sp));
                }
                if self.vreg_types[timeout_us as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_poll arg 1 (timeout_us) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpPoll, args: vec![fd, timeout_us], span: sp });
                return dst;
            }
            "os::fd_close" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fd_close expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fd_close arg 0 (fd) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FdClose, args: vec![fd], span: sp });
                return dst;
            }
            "os::fork" => {
                if !args.is_empty() {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fork expects 0 arguments, got {}", args.len()), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Fork, args: vec![], span: sp });
                return dst;
            }
            "os::waitpid" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::waitpid expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let pid = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[pid as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::waitpid arg 0 (pid) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::WaitPid, args: vec![pid], span: sp });
                return dst;
            }
            "mem::load_u16_be" | "mem::load_u32_be" | "mem::load_u64_be" => {
                let (width, dst_prim): (u8, PrimType) = match callee {
                    "mem::load_u16_be" => (2, PrimType::U32),
                    "mem::load_u32_be" => (4, PrimType::U32),
                    _ => (8, PrimType::U64),
                };
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 2 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(dst_prim), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if !matches!(
                    self.vreg_types[br as usize],
                    MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }
                ) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 1 offset requires u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(dst_prim), None);
                self.emit(MirInst::ByteLoadBe { dst, base: br, byte_off: off, width, bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            "mem::store_u16_be" | "mem::store_u32_be" | "mem::store_u64_be" => {
                let (width, val_prim): (u8, PrimType) = match callee {
                    "mem::store_u16_be" => (2, PrimType::U32),
                    "mem::store_u32_be" => (4, PrimType::U32),
                    _ => (8, PrimType::U64),
                };
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 3 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let vr = self.lower_expr(args[2], Some(&MirType::Prim(val_prim)));
                match &self.vreg_types[br as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("cannot {} through immutable Slice<u8>; use MutSlice<u8>", callee), sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires MutSlice<u8>", callee), sp));
                    }
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 1 offset requires u64", callee), sp));
                }
                if self.vreg_types[vr as usize] != MirType::Prim(val_prim) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 2 value requires {:?}", callee, val_prim), sp));
                }
                self.emit(MirInst::ByteStoreBe { base: br, byte_off: off, val: vr, width, bounds: BoundsProof::Unproven, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "bit::mulhi_u64" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("bit::mulhi_u64 expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                }
                let a = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let b = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[a as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "bit::mulhi_u64 arg 0 requires u64", sp));
                }
                if self.vreg_types[b as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "bit::mulhi_u64 arg 1 requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::MulHiU64 { dst, lhs: a, rhs: b });
                return dst;
            }
            "bit::ctz64" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("bit::ctz64 expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                }
                let x = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[x as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "bit::ctz64 arg 0 requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::BitCtz64 { dst, src: x });
                return dst;
            }
            "bit::f32_to_bits" | "bit::bits_to_f32" | "bit::f64_to_bits" | "bit::bits_to_f64" => {
                let (from, to) = match callee {
                    "bit::f32_to_bits" => (PrimType::F32, PrimType::U32),
                    "bit::bits_to_f32" => (PrimType::U32, PrimType::F32),
                    "bit::f64_to_bits" => (PrimType::F64, PrimType::U64),
                    _ => (PrimType::U64, PrimType::F64),
                };
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 1 argument, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(to), None);
                }
                let x = self.lower_expr(args[0], Some(&MirType::Prim(from)));
                if self.vreg_types[x as usize] != MirType::Prim(from) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires {:?}", callee, from), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(to), None);
                self.emit(MirInst::BitCast { dst, src: x, from, to });
                return dst;
            }
            "simd::eq_mask_u8" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("simd::eq_mask_u8 expects 3 arguments (slice, byte_off, needle), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let needle = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U8)));
                if !matches!(self.vreg_types[br as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "simd::eq_mask_u8 arg 0 requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "simd::eq_mask_u8 arg 1 requires u64", sp));
                }
                if self.vreg_types[needle as usize] != MirType::Prim(PrimType::U8) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "simd::eq_mask_u8 arg 2 requires u8", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::SimdEqMaskU8 { dst, base: br, byte_off: off, needle, bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            "mem::prefetch_r0" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("mem::prefetch_r0 expects 2 arguments (slice, byte_off), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                }
                let br = self.lower_expr(args[0], None);
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if !matches!(self.vreg_types[br as usize], MirType::Slice { .. } | MirType::MutSlice { .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "mem::prefetch_r0 arg 0 requires Slice<T> or MutSlice<T>", sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "mem::prefetch_r0 arg 1 requires u64", sp));
                }
                self.emit(MirInst::Prefetch { base: br, byte_off: off });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "mem::copy" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("mem::copy expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let dst_buf = self.lower_expr(args[0], None);
                let dst_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let src_buf = self.lower_expr(args[2], None);
                let src_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[dst_buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "mem::copy arg 0 (dst) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "mem::copy arg 0 (dst) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[dst_off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "mem::copy arg 1 (dst_off) requires u64", sp));
                }
                if !matches!(self.vreg_types[src_buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "mem::copy arg 2 (src) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[src_off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "mem::copy arg 3 (src_off) requires u64", sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "mem::copy arg 4 (len) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, span: sp });
                return dst;
            }
            "crypto::sha256_compress" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("crypto::sha256_compress expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let st = self.lower_expr(args[0], None);
                let data = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let blocks = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[st as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "crypto::sha256_compress arg 0 (st) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::sha256_compress arg 0 (st) requires MutSlice<u8>", sp));
                    }
                }
                if !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::sha256_compress arg 1 (data) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::sha256_compress arg 2 (off) requires u64", sp));
                }
                if self.vreg_types[blocks as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::sha256_compress arg 3 (blocks) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::Sha256Compress { dst, st, data, off, blocks, span: sp });
                return dst;
            }
            "crypto::chacha20_xor" => {
                if args.len() != 8 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("crypto::chacha20_xor expects 8 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let key = self.lower_expr(args[0], None);
                let nonce = self.lower_expr(args[1], None);
                let counter = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                let inp = self.lower_expr(args[3], None);
                let in_off = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U64)));
                let out = self.lower_expr(args[5], None);
                let out_off = self.lower_expr(args[6], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[7], Some(&MirType::Prim(PrimType::U64)));
                if !matches!(self.vreg_types[key as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::chacha20_xor arg 0 (key) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if !matches!(self.vreg_types[nonce as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::chacha20_xor arg 1 (nonce) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[counter as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::chacha20_xor arg 2 (counter) requires u32", sp));
                }
                if !matches!(self.vreg_types[inp as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::chacha20_xor arg 3 (inp) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[in_off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::chacha20_xor arg 4 (in_off) requires u64", sp));
                }
                match &self.vreg_types[out as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "crypto::chacha20_xor arg 5 (out) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::chacha20_xor arg 5 (out) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[out_off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::chacha20_xor arg 6 (out_off) requires u64", sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::chacha20_xor arg 7 (len) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, span: sp });
                return dst;
            }
            "crypto::poly1305_blocks" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("crypto::poly1305_blocks expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let st = self.lower_expr(args[0], None);
                let data = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let blocks = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let hibit = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[st as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "crypto::poly1305_blocks arg 0 (st) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::poly1305_blocks arg 0 (st) requires MutSlice<u8>", sp));
                    }
                }
                if !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::poly1305_blocks arg 1 (data) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::poly1305_blocks arg 2 (off) requires u64", sp));
                }
                if self.vreg_types[blocks as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::poly1305_blocks arg 3 (blocks) requires u64", sp));
                }
                if self.vreg_types[hibit as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::poly1305_blocks arg 4 (hibit) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, span: sp });
                return dst;
            }
            "os::realtime_sec" => {
                if !args.is_empty() {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::realtime_sec expects 0 arguments, got {}", args.len()), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::RealtimeSec, args: vec![], span: sp });
                return dst;
            }
            "os::getrandom" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::getrandom expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let buf = self.lower_expr(args[0], None);
                let len = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::getrandom arg 0 (dst) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::getrandom arg 0 (dst) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::getrandom arg 1 (len) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::GetRandom, args: vec![buf, len], span: sp });
                return dst;
            }
            "os::tcp_listen" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_listen expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let ip = self.lower_expr(args[0], None);
                let port = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let backlog = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                let reuse = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::Bool)));
                if !matches!(self.vreg_types[ip as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_listen arg 0 (ip) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[port as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_listen arg 1 (port) requires u32", sp));
                }
                if self.vreg_types[backlog as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_listen arg 2 (backlog) requires u32", sp));
                }
                if self.vreg_types[reuse as usize] != MirType::Prim(PrimType::Bool) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_listen arg 3 (reuseport) requires bool", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpListen, args: vec![ip, port, backlog, reuse], span: sp });
                return dst;
            }
            "os::tcp_accept" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_accept expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let lfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let peer = self.lower_expr(args[1], None);
                if self.vreg_types[lfd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_accept arg 0 (listen_fd) requires i64", sp));
                }
                match &self.vreg_types[peer as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::tcp_accept arg 1 (out_peer) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_accept arg 1 (out_peer) requires MutSlice<u8>", sp));
                    }
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpAccept, args: vec![lfd, peer], span: sp });
                return dst;
            }
            "os::tcp_connect" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_connect expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let ip = self.lower_expr(args[0], None);
                let port = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let bind_ip = self.lower_expr(args[2], None);
                let bind_port = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U32)));
                let flags = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U32)));
                if !matches!(self.vreg_types[ip as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_connect arg 0 (ip) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[port as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_connect arg 1 (port) requires u32", sp));
                }
                if !matches!(self.vreg_types[bind_ip as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_connect arg 2 (bind_ip) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[bind_port as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_connect arg 3 (bind_port) requires u32", sp));
                }
                if self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_connect arg 4 (flags) requires u32", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpConnect, args: vec![ip, port, bind_ip, bind_port, flags], span: sp });
                return dst;
            }
            "os::tcp_bind_device" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_bind_device expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let iface = self.lower_expr(args[1], None);
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_bind_device arg 0 (fd) requires i64", sp));
                }
                if !matches!(self.vreg_types[iface as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_bind_device arg 1 (iface) requires Slice<u8> or MutSlice<u8>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpBindDevice, args: vec![fd, iface], span: sp });
                return dst;
            }
            "os::tcp_local_port" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_local_port expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_local_port arg 0 (fd) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpLocalPort, args: vec![fd], span: sp });
                return dst;
            }
            "os::tcp_get_error" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_get_error expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_get_error arg 0 (fd) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpGetError, args: vec![fd], span: sp });
                return dst;
            }
            "os::tcp_read" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_read expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_read arg 0 (fd) requires i64", sp));
                }
                match &self.vreg_types[buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::tcp_read arg 1 (dst) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_read arg 1 (dst) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_read arg 2 (off) requires u64", sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_read arg 3 (len) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpRead, args: vec![fd, buf, off, len], span: sp });
                return dst;
            }
            "os::tcp_write" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_write expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_write arg 0 (fd) requires i64", sp));
                }
                if !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_write arg 1 (src) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_write arg 2 (off) requires u64", sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_write arg 3 (len) requires u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpWrite, args: vec![fd, buf, off, len], span: sp });
                return dst;
            }
            "os::tcp_writev2" => {
                if args.len() != 7 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_writev2 expects 7 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let b1 = self.lower_expr(args[1], None);
                let o1 = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let l1 = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let b2 = self.lower_expr(args[4], None);
                let o2 = self.lower_expr(args[5], Some(&MirType::Prim(PrimType::U64)));
                let l2 = self.lower_expr(args[6], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_writev2 arg 0 (fd) requires i64", sp));
                }
                if !matches!(self.vreg_types[b1 as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_writev2 arg 1 (b1) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[o1 as usize] != MirType::Prim(PrimType::U64) || self.vreg_types[l1 as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_writev2 args 2..3 (o1, l1) require u64", sp));
                }
                if !matches!(self.vreg_types[b2 as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_writev2 arg 4 (b2) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[o2 as usize] != MirType::Prim(PrimType::U64) || self.vreg_types[l2 as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_writev2 args 5..6 (o2, l2) require u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpWritev2, args: vec![fd, b1, o1, l1, b2, o2, l2], span: sp });
                return dst;
            }
            "os::tcp_shutdown_wr" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_shutdown_wr expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_shutdown_wr arg 0 (fd) requires i64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpShutdownWr, args: vec![fd], span: sp });
                return dst;
            }
            "os::tcp_info" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::tcp_info expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let out_u64 = self.lower_expr(args[1], None);
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_info arg 0 (fd) requires i64", sp));
                }
                match &self.vreg_types[out_u64 as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::tcp_info arg 1 (out_u64) requires MutSlice<u64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::tcp_info arg 1 (out_u64) requires MutSlice<u64>", sp));
                    }
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TcpInfo, args: vec![fd, out_u64], span: sp });
                return dst;
            }
            "os::epoll_create" => {
                if !args.is_empty() {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::epoll_create expects 0 arguments, got {}", args.len()), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::EpollCreate, args: vec![], span: sp });
                return dst;
            }
            "os::epoll_ctl" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::epoll_ctl expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let epfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let op = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let fd = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::I64)));
                let events = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U32)));
                let data = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[epfd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[op as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[events as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[data as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::epoll_ctl expects (i64, u32, i64, u32, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::EpollCtl, args: vec![epfd, op, fd, events, data], span: sp });
                return dst;
            }
            "os::epoll_wait" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::epoll_wait expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let epfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let out_ev = self.lower_expr(args[1], None);
                let out_data = self.lower_expr(args[2], None);
                let max_ev = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let timeout_ms = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[epfd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::epoll_wait arg 0 (epfd) requires i64", sp));
                }
                match &self.vreg_types[out_ev as usize] {
                    MirType::MutSlice { elem: PrimType::U32, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::epoll_wait arg 1 (out_events) requires MutSlice<u32>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::epoll_wait arg 1 (out_events) requires MutSlice<u32>", sp));
                    }
                }
                match &self.vreg_types[out_data as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::epoll_wait arg 2 (out_data) requires MutSlice<u64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::epoll_wait arg 2 (out_data) requires MutSlice<u64>", sp));
                    }
                }
                if self.vreg_types[max_ev as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[timeout_ms as usize] != MirType::Prim(PrimType::I64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::epoll_wait args 3..4 (max_events, timeout_ms) require (u64, i64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::EpollWait, args: vec![epfd, out_ev, out_data, max_ev, timeout_ms], span: sp });
                return dst;
            }
            "os::pipe2" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::pipe2 expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let out_fds = self.lower_expr(args[0], None);
                match &self.vreg_types[out_fds as usize] {
                    MirType::MutSlice { elem: PrimType::I64, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::pipe2 arg 0 (out_fds) requires MutSlice<i64>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::pipe2 arg 0 (out_fds) requires MutSlice<i64>", sp));
                    }
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Pipe2, args: vec![out_fds], span: sp });
                return dst;
            }
            "os::splice" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::splice expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd_in = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let fd_out = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::I64)));
                let len = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let flags = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[fd_in as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[fd_out as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::splice expects (i64, i64, u64, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Splice, args: vec![fd_in, fd_out, len, flags], span: sp });
                return dst;
            }
            "crc::crc32c_slice" | "crc::crc32_ieee" => {
                let is_ieee = callee == "crc::crc32_ieee";
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 4 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                }
                let seed = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let data = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[seed as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 0 (seed) requires u32", callee), sp));
                }
                if !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 1 (data) requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                if self.vreg_types[off as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 2 (off) requires u64", callee), sp));
                }
                if self.vreg_types[len as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} arg 3 (len) requires u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                self.emit(MirInst::Crc32Slice { dst, seed, data, off, len, is_ieee, span: sp });
                return dst;
            }
            "crypto::aead_chacha20_poly1305_seal" | "crypto::aead_chacha20_poly1305_open" => {
                let is_open = callee == "crypto::aead_chacha20_poly1305_open";
                if args.len() != 14 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 14 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let key = self.lower_expr(args[0], None);
                let key_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let nonce = self.lower_expr(args[2], None);
                let nonce_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let aad = self.lower_expr(args[4], None);
                let aad_off = self.lower_expr(args[5], Some(&MirType::Prim(PrimType::U64)));
                let aad_len = self.lower_expr(args[6], Some(&MirType::Prim(PrimType::U64)));
                let inp = self.lower_expr(args[7], None);
                let in_off = self.lower_expr(args[8], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[9], Some(&MirType::Prim(PrimType::U64)));
                // Parameter order matches stdlib::crypto_chacha:
                // seal: (..., pt, pt_off, pt_len, ct_out, ct_off, tag_out, tag_off)
                // open: (..., ct, ct_off, ct_len, tag, tag_off, pt_out, pt_off)
                let (out, out_off, tag, tag_off) = if !is_open {
                    let ct_out = self.lower_expr(args[10], None);
                    let ct_off = self.lower_expr(args[11], Some(&MirType::Prim(PrimType::U64)));
                    let tag_out = self.lower_expr(args[12], None);
                    let tag_off = self.lower_expr(args[13], Some(&MirType::Prim(PrimType::U64)));
                    (ct_out, ct_off, tag_out, tag_off)
                } else {
                    let tag_in = self.lower_expr(args[10], None);
                    let tag_off = self.lower_expr(args[11], Some(&MirType::Prim(PrimType::U64)));
                    let pt_out = self.lower_expr(args[12], None);
                    let pt_off = self.lower_expr(args[13], Some(&MirType::Prim(PrimType::U64)));
                    (pt_out, pt_off, tag_in, tag_off)
                };
                for (lbl, vr) in [("key", key), ("nonce", nonce), ("aad", aad), ("inp", inp)] {
                    if !matches!(self.vreg_types[vr as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} {} requires Slice<u8> or MutSlice<u8>", callee, lbl), sp));
                    }
                }
                match &self.vreg_types[out as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} out requires MutSlice<u8>, got immutable Slice", callee), sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} out requires MutSlice<u8>", callee), sp));
                    }
                }
                if !is_open {
                    match &self.vreg_types[tag as usize] {
                        MirType::MutSlice { elem: PrimType::U8, .. } => {}
                        MirType::Slice { .. } => {
                            self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} tag_out requires MutSlice<u8>, got immutable Slice", callee), sp));
                        }
                        _ => {
                            self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} tag_out requires MutSlice<u8>", callee), sp));
                        }
                    }
                } else if !matches!(self.vreg_types[tag as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} tag requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                for (lbl, vr) in [
                    ("key_off", key_off), ("nonce_off", nonce_off), ("aad_off", aad_off),
                    ("aad_len", aad_len), ("in_off", in_off), ("len", len), ("out_off", out_off), ("tag_off", tag_off),
                ] {
                    if self.vreg_types[vr as usize] != MirType::Prim(PrimType::U64) {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} {} requires u64", callee, lbl), sp));
                    }
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::AeadChaCha20Poly1305 {
                    dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
                    inp, in_off, len, out, out_off, tag, tag_off, is_open, span: sp,
                });
                return dst;
            }
            "crypto::aes_enc" | "crypto::aes_enc_last" => {
                let is_last = callee == "crypto::aes_enc_last";
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 4 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let state = self.lower_expr(args[0], None);
                let state_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let rkey = self.lower_expr(args[2], None);
                let rkey_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[state as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} arg 0 (state) requires MutSlice<u8>, got immutable Slice", callee), sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 (state) requires MutSlice<u8>", callee), sp));
                    }
                }
                if !matches!(self.vreg_types[rkey as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 2 (rkey) requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                if self.vreg_types[state_off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[rkey_off as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} offsets require u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                if is_last {
                    self.emit(MirInst::AesEncLast { dst, state, state_off, rkey, rkey_off, span: sp });
                } else {
                    self.emit(MirInst::AesEnc { dst, state, state_off, rkey, rkey_off, span: sp });
                }
                return dst;
            }
            "crypto::aes_keygen" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("crypto::aes_keygen expects 5 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let prev_key = self.lower_expr(args[0], None);
                let prev_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let out_key = self.lower_expr(args[2], None);
                let out_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let rcon = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U8)));
                if !matches!(self.vreg_types[prev_key as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::aes_keygen arg 0 (prev_key) requires Slice<u8> or MutSlice<u8>", sp));
                }
                match &self.vreg_types[out_key as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "crypto::aes_keygen arg 2 (out_key) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::aes_keygen arg 2 (out_key) requires MutSlice<u8>", sp));
                    }
                }
                if self.vreg_types[prev_off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[out_off as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::aes_keygen offsets require u64", sp));
                }
                if self.vreg_types[rcon as usize] != MirType::Prim(PrimType::U8) {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::aes_keygen arg 4 (rcon) requires u8", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::AesKeyGen { dst, prev_key, prev_off, out_key, out_off, rcon, span: sp });
                return dst;
            }
            "crypto::vaes_enc4" | "crypto::vaes_enc4_last" => {
                let is_last = callee == "crypto::vaes_enc4_last";
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 4 arguments, got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let blocks = self.lower_expr(args[0], None);
                let blocks_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let rkey = self.lower_expr(args[2], None);
                let rkey_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[blocks as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} arg 0 (blocks) requires MutSlice<u8>, got immutable Slice", callee), sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 (blocks) requires MutSlice<u8>", callee), sp));
                    }
                }
                if !matches!(self.vreg_types[rkey as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 2 (rkey) requires Slice<u8> or MutSlice<u8>", callee), sp));
                }
                if self.vreg_types[blocks_off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[rkey_off as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("{} offsets require u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::VaesEnc4 { dst, blocks, blocks_off, rkey, rkey_off, is_last, span: sp });
                return dst;
            }
            "crypto::ghash_mul" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("crypto::ghash_mul expects 4 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let acc = self.lower_expr(args[0], None);
                let acc_off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let h = self.lower_expr(args[2], None);
                let h_off = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                match &self.vreg_types[acc as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "crypto::ghash_mul arg 0 (acc) requires MutSlice<u8>, got immutable Slice", sp));
                    }
                    _ => {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::ghash_mul arg 0 (acc) requires MutSlice<u8>", sp));
                    }
                }
                if !matches!(self.vreg_types[h as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "crypto::ghash_mul arg 2 (h) requires Slice<u8> or MutSlice<u8>", sp));
                }
                if self.vreg_types[acc_off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[h_off as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", "crypto::ghash_mul offsets require u64", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::GhashMul { dst, acc, acc_off, h, h_off, span: sp });
                return dst;
            }
            "os::kill" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::kill expects 2 arguments, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let pid = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let sig = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[pid as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[sig as usize] != MirType::Prim(PrimType::I64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::kill expects (i64, i64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Kill, args: vec![pid, sig], span: sp });
                return dst;
            }
            "os::pin_cpu" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::pin_cpu expects 1 argument, got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let cpu_id = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[cpu_id as usize] != MirType::Prim(PrimType::U32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::pin_cpu arg 0 (cpu_id) requires u32", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::PinCpu, args: vec![cpu_id], span: sp });
                return dst;
            }
            "os::futex_wait" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::futex_wait expects 4 arguments (buf, idx, expected, timeout_ms), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let expected = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                let timeout_ms = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U32, .. } | MirType::MutSlice { elem: PrimType::U32, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::futex_wait arg 0 requires Slice<u32> or MutSlice<u32>", sp));
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[expected as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[timeout_ms as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::futex_wait expects (Slice<u32>, u64, u32, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FutexWait, args: vec![buf, idx, expected, timeout_ms], span: sp });
                return dst;
            }
            "os::futex_wake" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::futex_wake expects 3 arguments (buf, idx, max_wake), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let max_wake = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                if !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U32, .. } | MirType::MutSlice { elem: PrimType::U32, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::futex_wake arg 0 requires Slice<u32> or MutSlice<u32>", sp));
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[max_wake as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::futex_wake expects (Slice<u32>, u64, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FutexWake, args: vec![buf, idx, max_wake], span: sp });
                return dst;
            }
            "os::thread_spawn_raw" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::thread_spawn_raw expects 2 arguments (stack: MutSlice<u8>, tid_slot: MutSlice<u32>), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let stack = self.lower_expr(args[0], None);
                let tid_slot = self.lower_expr(args[1], None);
                if !matches!(self.vreg_types[stack as usize], MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::thread_spawn_raw arg 0 (stack) requires MutSlice<u8>", sp));
                }
                if !matches!(self.vreg_types[tid_slot as usize], MirType::MutSlice { elem: PrimType::U32, .. }) {
                    self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::thread_spawn_raw arg 1 (tid_slot) requires MutSlice<u32>", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::ThreadClone, args: vec![stack, tid_slot], span: sp });
                return dst;
            }
            "os::thread_exit" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::thread_exit expects 1 argument (code: i32), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                }
                let code = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I32)));
                if self.vreg_types[code as usize] != MirType::Prim(PrimType::I32) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::thread_exit expects i32", sp));
                }
                self.emit(MirInst::OsCall { dst: None, op: OsOp::ThreadExit, args: vec![code], span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            // Wave-22 (#25 + VM + UDS) complete Linux daemon/GSO/GRO/UDS/VM syscalls
            "os::rt_sigprocmask" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::rt_sigprocmask expects 3 args (how, sig_mask, out_old_mask), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let how = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let mask = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let out_old = self.lower_expr(args[2], None);
                if self.vreg_types[how as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[mask as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::rt_sigprocmask expects (u32, u64, MutSlice<u64>)", sp));
                }
                match &self.vreg_types[out_old as usize] {
                    MirType::MutSlice { elem: PrimType::U64, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::rt_sigprocmask arg 2 requires MutSlice<u64>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::rt_sigprocmask arg 2 requires MutSlice<u64>", sp)),
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::RtSigprocmask, args: vec![how, mask, out_old], span: sp });
                return dst;
            }
            "os::signalfd" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::signalfd expects 3 args (fd, sig_mask, flags), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let mask = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let flags = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[mask as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::signalfd expects (i64, u64, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Signalfd, args: vec![fd, mask, flags], span: sp });
                return dst;
            }
            "os::eventfd" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::eventfd expects 2 args (initval, flags), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let initval = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let flags = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[initval as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::eventfd expects (u32, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Eventfd, args: vec![initval, flags], span: sp });
                return dst;
            }
            "os::timerfd_create" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::timerfd_create expects 2 args (clockid, flags), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let clockid = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U32)));
                let flags = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[clockid as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::timerfd_create expects (u32, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TimerfdCreate, args: vec![clockid, flags], span: sp });
                return dst;
            }
            "os::timerfd_settime" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::timerfd_settime expects 4 args (fd, flags, initial_ns, interval_ns), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let flags = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let init_ns = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let intv_ns = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[init_ns as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[intv_ns as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::timerfd_settime expects (i64, u32, u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::TimerfdSettime, args: vec![fd, flags, init_ns, intv_ns], span: sp });
                return dst;
            }
            "os::setsockopt" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::setsockopt expects 5 args (fd, level, optname, optval, optlen), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let level = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::I32)));
                let optname = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::I32)));
                let optval = self.lower_expr(args[3], None);
                let optlen = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[level as usize] != MirType::Prim(PrimType::I32)
                    || self.vreg_types[optname as usize] != MirType::Prim(PrimType::I32)
                    || !matches!(self.vreg_types[optval as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[optlen as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::setsockopt expects (i64, i32, i32, Slice<u8>, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Setsockopt, args: vec![fd, level, optname, optval, optlen], span: sp });
                return dst;
            }
            "os::getsockopt" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::getsockopt expects 5 args (fd, level, optname, out_val, out_len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let level = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::I32)));
                let optname = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::I32)));
                let out_val = self.lower_expr(args[3], None);
                let out_len = self.lower_expr(args[4], None);
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[level as usize] != MirType::Prim(PrimType::I32)
                    || self.vreg_types[optname as usize] != MirType::Prim(PrimType::I32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::getsockopt args 0..2 expect (i64, i32, i32)", sp));
                }
                match &self.vreg_types[out_val as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::getsockopt arg 3 requires MutSlice<u8>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::getsockopt arg 3 requires MutSlice<u8>", sp)),
                }
                match &self.vreg_types[out_len as usize] {
                    MirType::MutSlice { elem: PrimType::U32, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::getsockopt arg 4 requires MutSlice<u32>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::getsockopt arg 4 requires MutSlice<u32>", sp)),
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Getsockopt, args: vec![fd, level, optname, out_val, out_len], span: sp });
                return dst;
            }
            "os::udp_set_gso" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_set_gso expects 2 args (fd, gso_size), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let sz = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[sz as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_set_gso expects (i64, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpSetGso, args: vec![fd, sz], span: sp });
                return dst;
            }
            "os::udp_set_gro" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::udp_set_gro expects 2 args (fd, enable), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let en = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::Bool)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[en as usize] != MirType::Prim(PrimType::Bool)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::udp_set_gro expects (i64, bool)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UdpSetGro, args: vec![fd, en], span: sp });
                return dst;
            }
            "os::unix_listen" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::unix_listen expects 2 args (path, backlog), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let path = self.lower_expr(args[0], None);
                let backlog = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if !matches!(self.vreg_types[path as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[backlog as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::unix_listen expects (Slice<u8>, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UnixListen, args: vec![path, backlog], span: sp });
                return dst;
            }
            "os::unix_accept" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::unix_accept expects 1 arg (listen_fd), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let lfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[lfd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::unix_accept expects (i64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UnixAccept, args: vec![lfd], span: sp });
                return dst;
            }
            "os::unix_connect" => {
                if args.len() != 1 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::unix_connect expects 1 arg (path), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let path = self.lower_expr(args[0], None);
                if !matches!(self.vreg_types[path as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. }) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::unix_connect expects (Slice<u8>)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::UnixConnect, args: vec![path], span: sp });
                return dst;
            }
            "os::sendmsg_scm_rights" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::sendmsg_scm_rights expects 4 args (sock_fd, data, len, pass_fd), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let sfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let data = self.lower_expr(args[1], None);
                let len = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let pfd = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::I64)));
                if self.vreg_types[sfd as usize] != MirType::Prim(PrimType::I64)
                    || !matches!(self.vreg_types[data as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[pfd as usize] != MirType::Prim(PrimType::I64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::sendmsg_scm_rights expects (i64, Slice<u8>, u64, i64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::SendmsgScmRights, args: vec![sfd, data, len, pfd], span: sp });
                return dst;
            }
            "os::recvmsg_scm_rights" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::recvmsg_scm_rights expects 3 args (sock_fd, out_data, out_fd), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let sfd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let out_data = self.lower_expr(args[1], None);
                let out_fd = self.lower_expr(args[2], None);
                if self.vreg_types[sfd as usize] != MirType::Prim(PrimType::I64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::recvmsg_scm_rights arg 0 expects i64", sp));
                }
                match &self.vreg_types[out_data as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::recvmsg_scm_rights arg 1 requires MutSlice<u8>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::recvmsg_scm_rights arg 1 requires MutSlice<u8>", sp)),
                }
                match &self.vreg_types[out_fd as usize] {
                    MirType::MutSlice { elem: PrimType::I64, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::recvmsg_scm_rights arg 2 requires MutSlice<i64>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::recvmsg_scm_rights arg 2 requires MutSlice<i64>", sp)),
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::RecvmsgScmRights, args: vec![sfd, out_data, out_fd], span: sp });
                return dst;
            }
            "os::mmap_ro_fd" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::mmap_ro_fd expects 3 args (fd, off, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let off = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::mmap_ro_fd expects (i64, u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::MmapRoFd, args: vec![fd, off, len], span: sp });
                return dst;
            }
            "os::munmap" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::munmap expects 2 args (addr, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let addr = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[addr as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::munmap expects (u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Munmap, args: vec![addr, len], span: sp });
                return dst;
            }
            "os::mprotect" | "os::madvise" | "os::mseal_permanent" => {
                let op = match callee {
                    "os::mprotect" => OsOp::Mprotect,
                    "os::madvise" => OsOp::Madvise,
                    _ => OsOp::MsealPermanent,
                };
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 3 args (addr, len, flag), got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let addr = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let flag = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[addr as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[flag as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} expects (u64, u64, u32)", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op, args: vec![addr, len, flag], span: sp });
                return dst;
            }
            "os::memfd_create" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::memfd_create expects 2 args (name, flags), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let name = self.lower_expr(args[0], None);
                let flags = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if !matches!(self.vreg_types[name as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::memfd_create expects (Slice<u8>, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::MemfdCreate, args: vec![name, flags], span: sp });
                return dst;
            }
            "os::ftruncate" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::ftruncate expects 2 args (fd, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let len = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::ftruncate expects (i64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Ftruncate, args: vec![fd, len], span: sp });
                return dst;
            }
            "os::fallocate" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fallocate expects 4 args (fd, mode, off, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let mode = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[mode as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fallocate expects (i64, u32, u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Fallocate, args: vec![fd, mode, off, len], span: sp });
                return dst;
            }
            "os::fd_read" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fd_read expects 4 args (fd, dst, off, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fd_read expects (i64, MutSlice<u8>, u64, u64)", sp));
                }
                match &self.vreg_types[buf as usize] {
                    MirType::MutSlice { elem: PrimType::U8, .. } => {}
                    MirType::Slice { .. } => self.errs.push(Diagnostic::err("E_IMMUT_SLICE", "os::fd_read arg 1 requires MutSlice<u8>", sp)),
                    _ => self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fd_read arg 1 requires MutSlice<u8>", sp)),
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FdRead, args: vec![fd, buf, off, len], span: sp });
                return dst;
            }
            "os::fd_write" => {
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fd_write expects 4 args (fd, src, off, len), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fd_write expects (i64, Slice<u8>, u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FdWrite, args: vec![fd, buf, off, len], span: sp });
                return dst;
            }
            "os::pwrite" => {
                if args.len() != 5 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::pwrite expects 5 args (fd, src, off, len, file_off), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let buf = self.lower_expr(args[1], None);
                let off = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U64)));
                let len = self.lower_expr(args[3], Some(&MirType::Prim(PrimType::U64)));
                let foff = self.lower_expr(args[4], Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || !matches!(self.vreg_types[buf as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[off as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[len as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[foff as usize] != MirType::Prim(PrimType::U64)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::pwrite expects (i64, Slice<u8>, u64, u64, u64)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::Pwrite, args: vec![fd, buf, off, len, foff], span: sp });
                return dst;
            }
            "os::open_fd" => {
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::open_fd expects 3 args (path, flags, mode), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let path = self.lower_expr(args[0], None);
                let flags = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                let mode = self.lower_expr(args[2], Some(&MirType::Prim(PrimType::U32)));
                if !matches!(self.vreg_types[path as usize], MirType::Slice { elem: PrimType::U8, .. } | MirType::MutSlice { elem: PrimType::U8, .. })
                    || self.vreg_types[flags as usize] != MirType::Prim(PrimType::U32)
                    || self.vreg_types[mode as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::open_fd expects (Slice<u8>, u32, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::OpenFd, args: vec![path, flags, mode], span: sp });
                return dst;
            }
            "os::fd_add_seals" => {
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("os::fd_add_seals expects 2 args (fd, seals), got {}", args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                }
                let fd = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::I64)));
                let seals = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U32)));
                if self.vreg_types[fd as usize] != MirType::Prim(PrimType::I64)
                    || self.vreg_types[seals as usize] != MirType::Prim(PrimType::U32)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", "os::fd_add_seals expects (i64, u32)", sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(PrimType::I64), None);
                self.emit(MirInst::OsCall { dst: Some(dst), op: OsOp::FdAddSeals, args: vec![fd, seals], span: sp });
                return dst;
            }
            "atomic::fence" => {
                if !args.is_empty() {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("atomic::fence expects 0 arguments, got {}", args.len()), sp));
                }
                self.emit(MirInst::Atomic { dst: None, op: AtomicOp::Fence, buf: None, idx: None, val: None, desired: None, bounds: BoundsProof::StaticProven, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "atomic::load_u32" | "atomic::load_u64" => {
                let is_u64 = callee == "atomic::load_u64";
                let pt = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                if args.len() != 2 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 2 arguments (buf, idx), got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(pt), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let ok_buf = matches!(self.vreg_types[buf as usize], MirType::Slice { elem, .. } | MirType::MutSlice { elem, .. } if elem == pt);
                if !ok_buf {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires Slice<{:?}> or MutSlice<{:?}>", callee, pt, pt), sp));
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 1 (idx) requires u64", callee), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(pt), None);
                let op = if is_u64 { AtomicOp::LoadU64 } else { AtomicOp::LoadU32 };
                self.emit(MirInst::Atomic { dst: Some(dst), op, buf: Some(buf), idx: Some(idx), val: None, desired: None, bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            "atomic::store_u32" | "atomic::store_u64" => {
                let is_u64 = callee == "atomic::store_u64";
                let pt = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 3 arguments (buf, idx, val), got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let val = self.lower_expr(args[2], Some(&MirType::Prim(pt)));
                if !matches!(self.vreg_types[buf as usize], MirType::MutSlice { elem, .. } if elem == pt) {
                    if matches!(self.vreg_types[buf as usize], MirType::Slice { elem, .. } if elem == pt) {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} requires MutSlice<{:?}>, got immutable Slice", callee, pt), sp));
                    } else {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires MutSlice<{:?}>", callee, pt), sp));
                    }
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64) || self.vreg_types[val as usize] != MirType::Prim(pt) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} expects (MutSlice<{:?}>, u64, {:?})", callee, pt, pt), sp));
                }
                let op = if is_u64 { AtomicOp::StoreU64 } else { AtomicOp::StoreU32 };
                self.emit(MirInst::Atomic { dst: None, op, buf: Some(buf), idx: Some(idx), val: Some(val), desired: None, bounds: BoundsProof::Unproven, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "atomic::fetch_add_u32" | "atomic::fetch_add_u64" => {
                let is_u64 = callee == "atomic::fetch_add_u64";
                let pt = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                if args.len() != 3 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 3 arguments (buf, idx, delta), got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(pt), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let val = self.lower_expr(args[2], Some(&MirType::Prim(pt)));
                if !matches!(self.vreg_types[buf as usize], MirType::MutSlice { elem, .. } if elem == pt) {
                    if matches!(self.vreg_types[buf as usize], MirType::Slice { elem, .. } if elem == pt) {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} requires MutSlice<{:?}>, got immutable Slice", callee, pt), sp));
                    } else {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires MutSlice<{:?}>", callee, pt), sp));
                    }
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64) || self.vreg_types[val as usize] != MirType::Prim(pt) {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} expects (MutSlice<{:?}>, u64, {:?})", callee, pt, pt), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(pt), None);
                let op = if is_u64 { AtomicOp::FetchAddU64 } else { AtomicOp::FetchAddU32 };
                self.emit(MirInst::Atomic { dst: Some(dst), op, buf: Some(buf), idx: Some(idx), val: Some(val), desired: None, bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            "atomic::cas_u32" | "atomic::cas_u64" => {
                let is_u64 = callee == "atomic::cas_u64";
                let pt = if is_u64 { PrimType::U64 } else { PrimType::U32 };
                if args.len() != 4 {
                    self.errs.push(Diagnostic::err("E_CALL_ARITY", format!("{} expects 4 arguments (buf, idx, expected, desired), got {}", callee, args.len()), sp));
                    return self.alloc_vreg(MirType::Prim(pt), None);
                }
                let buf = self.lower_expr(args[0], None);
                let idx = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let expected = self.lower_expr(args[2], Some(&MirType::Prim(pt)));
                let desired = self.lower_expr(args[3], Some(&MirType::Prim(pt)));
                if !matches!(self.vreg_types[buf as usize], MirType::MutSlice { elem, .. } if elem == pt) {
                    if matches!(self.vreg_types[buf as usize], MirType::Slice { elem, .. } if elem == pt) {
                        self.errs.push(Diagnostic::err("E_IMMUT_SLICE", format!("{} requires MutSlice<{:?}>, got immutable Slice", callee, pt), sp));
                    } else {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} arg 0 requires MutSlice<{:?}>", callee, pt), sp));
                    }
                }
                if self.vreg_types[idx as usize] != MirType::Prim(PrimType::U64)
                    || self.vreg_types[expected as usize] != MirType::Prim(pt)
                    || self.vreg_types[desired as usize] != MirType::Prim(pt)
                {
                    self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("{} expects (MutSlice<{:?}>, u64, {:?}, {:?})", callee, pt, pt, pt), sp));
                }
                let dst = self.alloc_vreg(MirType::Prim(pt), None);
                let op = if is_u64 { AtomicOp::CasU64 } else { AtomicOp::CasU32 };
                self.emit(MirInst::Atomic { dst: Some(dst), op, buf: Some(buf), idx: Some(idx), val: Some(expected), desired: Some(desired), bounds: BoundsProof::Unproven, span: sp });
                return dst;
            }
            _ => {}
        }

        // Payload enum variant constructor: `Enum::Variant(p0, p1, ...)`
        if let Some((en, var)) = callee.split_once("::") {
            if let Some(elayout) = self.enum_layouts.get(en) {
                if let Some((tag_idx, vlay)) = elayout.variants.iter().enumerate().find(|(_, v)| v.name == var) {
                    let ptys = vlay.payload_tys.clone();
                    if args.len() != ptys.len() {
                        self.errs.push(Diagnostic::err(
                            "E_ENUM_PAYLOAD_ARITY",
                            format!("variant '{}::{}' expects {} payload argument(s), got {}", en, var, ptys.len(), args.len()),
                            sp,
                        ));
                    }
                    let tag_r = self.alloc_vreg(MirType::Prim(PrimType::U32), None);
                    self.emit(MirInst::ConstInt { dst: tag_r, ty: PrimType::U32, val: tag_idx as u64 });
                    let mut fields = Vec::with_capacity(1 + ptys.len());
                    fields.push(tag_r);
                    for (i, &ae) in args.iter().enumerate() {
                        let exp_opt = ptys.get(i);
                        let raw_arg = self.lower_expr(ae, exp_opt);
                        let arg_vr = if let Some(exp_ty) = exp_opt {
                            let act_ty = self.vreg_types[raw_arg as usize].clone();
                            if !Self::types_compatible(&act_ty, exp_ty) {
                                self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("variant '{}::{}' arg {} type mismatch: expected {:?}, got {:?}", en, var, i, exp_ty, act_ty), sp));
                            }
                            if let MirType::Struct(ref sn) = exp_ty {
                                if self.struct_fields.contains_key(&raw_arg) {
                                    self.pack_sroa_to_agg(raw_arg, sn)
                                } else { raw_arg }
                            } else { raw_arg }
                        } else { raw_arg };
                        fields.push(arg_vr);
                    }
                    let dst = self.alloc_vreg(MirType::Enum(en.to_string()), None);
                    self.emit(MirInst::AggregateMake { dst, fields, ty: MirType::Enum(en.to_string()) });
                    return dst;
                }
            }
            // Associated function call `Type::method(...)` from `impl Type { fn method(...) }`
            let assoc = format!("{}__{}", en, var);
            if self.fn_id_map.contains_key(assoc.as_str()) {
                return self.lower_user_call(&assoc, None, args, sp);
            }
        }

        self.lower_user_call(callee, None, args, sp)
    }

    fn lower_user_call(&mut self, callee: &str, pre_first: Option<(ExprId, VReg)>, args: &[ExprId], sp: Span) -> VReg {
        let total_args = args.len() + usize::from(pre_first.is_some());
        let mut arg_regs = Vec::with_capacity(total_args);
        let mut inout_struct_writebacks: Vec<(VReg, VReg, String)> = Vec::new();
        let mut seen_inout_vregs: HashSet<VReg> = HashSet::new();

        let (ret_ty, is_extern) = if let Some(&fid) = self.fn_id_map.get(callee) {
            let ps = self.fn_sigs[fid].params.clone();
            let r = self.fn_sigs[fid].ret_ty.clone();
            if total_args != ps.len() {
                self.errs.push(Diagnostic::err(
                    "E_CALL_ARITY",
                    format!("function '{}' expects {} argument(s), got {}", callee, ps.len(), total_args),
                    sp,
                ));
            }
            for i in 0..total_args {
                let exp_opt = ps.get(i).map(|(t, _)| t);
                let (ae, raw_arg) = match (i, pre_first) {
                    (0, Some((reid, rvr))) => (reid, rvr),
                    (_, Some(_)) => {
                        let e = args[i - 1];
                        (e, self.lower_expr(e, exp_opt))
                    }
                    (_, None) => {
                        let e = args[i];
                        (e, self.lower_expr(e, exp_opt))
                    }
                };
                let mut passed_arg = raw_arg;
                if let Some((exp_ty, is_io)) = ps.get(i) {
                    let act_ty = self.vreg_types[raw_arg as usize].clone();
                    if !Self::types_compatible(&act_ty, exp_ty) {
                        let code = if matches!((&act_ty, exp_ty), (MirType::Slice { .. }, MirType::MutSlice { .. })) {
                            "E_IMMUT_SLICE"
                        } else {
                            "E_CALL_ARG_TYPE"
                        };
                        self.errs.push(Diagnostic::err(code, format!("call '{}' arg {} type mismatch: expected {:?}, got {:?}", callee, i, exp_ty, act_ty), sp));
                    }
                    // v0.4 (Issue #2): Generalized lvalue, mutability & aliasing validation for ALL
                    // value-inout arguments (scalars, unit/payload enums, structs, and mutable struct fields!).
                    if *is_io && is_value_inout_ty(exp_ty) {
                        let lval = match &self.ast.expr(ae).kind {
                            ExprKind::Ident(vname) => self.lookup_var(vname),
                            ExprKind::Field { .. } => self.resolve_local_struct_field(ae),
                            _ => None,
                        };
                        match lval {
                            Some((lvr, is_mut)) => {
                                if !is_mut {
                                    self.errs.push(Diagnostic::err(
                                        "E_IMMUT_ASSIGN",
                                        format!("cannot pass immutable binding to inout parameter #{} of '{}'", i, callee),
                                        self.ast.expr(ae).span,
                                    ));
                                }
                                let mut leaves = Vec::new();
                                self.collect_sroa_leaf_vregs(lvr, &mut leaves);
                                let mut dup = false;
                                for lv in leaves {
                                    if !seen_inout_vregs.insert(lv) {
                                        dup = true;
                                    }
                                }
                                if dup {
                                    self.errs.push(Diagnostic::err(
                                        "E_ALIAS_DUPLICATE_INOUT",
                                        format!("duplicate aliasing lvalue passed to multiple inout parameters of '{}'", callee),
                                        self.ast.expr(ae).span,
                                    ));
                                }
                            }
                            None => {
                                self.errs.push(Diagnostic::err(
                                    "E_INOUT_NOT_LVALUE",
                                    format!("inout parameter #{} of '{}' requires a mutable variable or struct field lvalue", i, callee),
                                    self.ast.expr(ae).span,
                                ));
                            }
                        }
                    }
                    if let MirType::Struct(ref sn) = exp_ty {
                        if self.struct_fields.contains_key(&raw_arg) {
                            passed_arg = self.pack_sroa_to_agg(raw_arg, sn);
                            if *is_io {
                                inout_struct_writebacks.push((passed_arg, raw_arg, sn.clone()));
                            }
                        }
                    }
                }
                arg_regs.push(passed_arg);
            }
            (r, false)
        } else if let Some(ex) = self.externs.get(callee).cloned() {
            if total_args != ex.param_tys.len() {
                self.errs.push(Diagnostic::err(
                    "E_CALL_ARITY",
                    format!("extern '{}' expects {} argument(s), got {}", callee, ex.param_tys.len(), total_args),
                    sp,
                ));
            }
            for (i, &ae) in args.iter().enumerate() {
                let exp_opt = ex.param_tys.get(i);
                let r_arg = self.lower_expr(ae, exp_opt);
                if let Some(exp_ty) = exp_opt {
                    let act_ty = &self.vreg_types[r_arg as usize];
                    if !Self::types_compatible(act_ty, exp_ty) {
                        self.errs.push(Diagnostic::err("E_CALL_ARG_TYPE", format!("extern '{}' arg {} type mismatch: expected {:?}, got {:?}", callee, i, exp_ty, act_ty), sp));
                    }
                }
                arg_regs.push(r_arg);
            }
            (ex.ret_ty, true)
        } else {
            self.errs.push(Diagnostic::err("E_CALL_UNKNOWN", format!("unknown function '{}'", callee), sp));
            for &ae in args {
                arg_regs.push(self.lower_expr(ae, None));
            }
            (MirType::Prim(PrimType::U64), false)
        };
        let call_must_use = self.fn_id_map.get(callee).is_some_and(|&fid| self.fn_sigs[fid].must_use);
        let is_non_void = ret_ty != MirType::Prim(PrimType::Void);
        let dst = if !is_non_void {
            None
        } else {
            Some(self.alloc_vreg(ret_ty.clone(), None))
        };
        self.emit(MirInst::Call { dst, callee: callee.to_string(), args: arg_regs, ret_ty, is_extern, span: sp });
        for (agg_vr, orig_struct_vr, sn) in inout_struct_writebacks {
            self.copy_agg_into_existing_sroa(agg_vr, orig_struct_vr, &sn);
        }
        if call_must_use && is_non_void {
            self.last_expr_must_use = Some((callee.to_string(), sp));
        } else {
            self.last_expr_must_use = None;
        }
        dst.unwrap_or_else(|| self.alloc_vreg(MirType::Prim(PrimType::Void), None))
    }

    fn is_unit_enum_variant_expr(&self, eid: ExprId, expected_enum: &str) -> bool {
        if let ExprKind::Ident(name) = &self.ast.expr(eid).kind {
            if let Some((en, var)) = name.split_once("::") {
                if enum_pat_matches_expected(en, expected_enum) {
                    if let Some(el) = self.enum_layouts.get(expected_enum) {
                        return el.variants.iter().any(|v| v.name == var && v.payload_tys.is_empty());
                    }
                }
            }
        }
        false
    }
}

fn enum_pat_matches_expected(pat_enum: &str, expected_enum: &str) -> bool {
    if pat_enum == expected_enum {
        return true;
    }
    expected_enum.starts_with(pat_enum) && expected_enum[pat_enum.len()..].starts_with("__")
}

fn body_has_continue(ast: &AstArena, stmts: &[StmtId]) -> bool {
    for &sid in stmts {
        match &ast.stmt(sid).kind {
            StmtKind::Continue => return true,
            StmtKind::If { then_body, else_body, .. } => {
                if body_has_continue(ast, then_body) || body_has_continue(ast, else_body) { return true; }
            }
            StmtKind::Match { arms, .. } => {
                if arms.iter().any(|a| body_has_continue(ast, &a.body)) { return true; }
            }
            StmtKind::Lease { body, .. } | StmtKind::ArenaScope { body, .. } | StmtKind::ExtentPoolScope { body, .. } | StmtKind::WithExtent { body, .. } => {
                if body_has_continue(ast, body) { return true; }
            }
            // Inner loops capture their own `continue`, not ours!
            StmtKind::ForRange { .. } | StmtKind::While { .. } => {}
            _ => {}
        }
    }
    false
}

fn prov_to_alias(p: Provenance) -> AliasClass {
    match p {
        Provenance::Owned(id) => AliasClass::NoAlias(id),
        Provenance::ExternMayAlias => AliasClass::MayAlias,
    }
}

/// Wave-26 (`PLT-029`): Exhaustive visitor for all VRegs read (used) by a `MirInst`.
pub fn for_each_mir_use(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { .. }
        | MirInst::ConstFloat { .. }
        | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. }
        | MirInst::CpuCaps { .. } => {}
        MirInst::Copy { src, .. }
        | MirInst::Unary { src, .. }
        | MirInst::Cast { src, .. }
        | MirInst::SimdUnary { src, .. }
        | MirInst::SimdReduce { src, .. }
        | MirInst::BitCtz64 { src, .. }
        | MirInst::BitCast { src, .. } => f(*src),
        MirInst::SliceLen { slice, .. } => f(*slice),
        MirInst::Binary { lhs, rhs, .. }
        | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::MulHiU64 { lhs, rhs, .. } => { f(*lhs); f(*rhs); }
        MirInst::Load { base, index, .. }
        | MirInst::SimdLoad { base, index, .. }
        | MirInst::ArrayLoad { base, index, .. } => { f(*base); f(*index); }
        MirInst::Store { base, index, val, .. }
        | MirInst::SimdStore { base, index, val, .. }
        | MirInst::ArrayStore { base, index, val, .. } => { f(*base); f(*index); f(*val); }
        MirInst::TableArrayLoad { base, row, index, .. } => { f(*base); f(*row); f(*index); }
        MirInst::TableArrayStore { base, row, index, val, .. } => { f(*base); f(*row); f(*index); f(*val); }
        MirInst::SimdBroadcast { scalar, .. } => f(*scalar),
        MirInst::SimdFma { a, b, c, .. } => { f(*a); f(*b); f(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { f(*mask); f(*a); f(*b); }
        MirInst::Crc32c { acc, val, .. } => { f(*acc); f(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => f(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. }
        | MirInst::ArenaAllocTable { arena, len, .. } => { f(*arena); f(*len); }
        MirInst::ArenaReset { arena, .. }
        | MirInst::ArenaDestroy { arena, .. }
        | MirInst::ArenaFreeze { arena, .. } => f(*arena),
        MirInst::ExtentPoolInit { max_slots, .. } => f(*max_slots),
        MirInst::ExtentPoolDestroy { pool, .. } => f(*pool),
        MirInst::ExtentMapRo { pool, slot, fd, len, .. } => { f(*pool); f(*slot); f(*fd); f(*len); }
        MirInst::ExtentUnmap { pool, slot, .. } => { f(*pool); f(*slot); }
        MirInst::ExtentSlice { pool, slot, off, len, .. } => { f(*pool); f(*slot); f(*off); f(*len); }
        MirInst::ArrayInit { elems, .. } => { for &e in elems { f(e); } }
        MirInst::DisjointCheck { a, b, .. } => { f(*a); f(*b); }
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => {
            for &t in targets { f(t); }
        }
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => {
            for &a in args { f(a); }
        }
        MirInst::LoopHint { iv, start, end, .. } => { f(*iv); f(*start); f(*end); }
        MirInst::SubSlice { base, lo, hi, .. } => { f(*base); f(*lo); f(*hi); }
        MirInst::AggregateMake { fields, .. } => { for &fld in fields { f(fld); } }
        MirInst::AggregateGet { agg, .. } => f(*agg),
        MirInst::InoutWriteBack { param, val, .. } => { f(*param); f(*val); }
        MirInst::ByteLoadLe { base, byte_off, .. }
        | MirInst::ByteLoadBe { base, byte_off, .. }
        | MirInst::Prefetch { base, byte_off } => { f(*base); f(*byte_off); }
        MirInst::ByteStoreLe { base, byte_off, val, .. }
        | MirInst::ByteStoreBe { base, byte_off, val, .. } => { f(*base); f(*byte_off); f(*val); }
        MirInst::BitRot { val, count, .. } => { f(*val); f(*count); }
        MirInst::SimdEqMaskU8 { base, byte_off, needle, .. } => { f(*base); f(*byte_off); f(*needle); }
        MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
            f(*dst_buf); f(*dst_off); f(*src_buf); f(*src_off); f(*len);
        }
        MirInst::Sha256Compress { st, data, off, blocks, .. } => {
            f(*st); f(*data); f(*off); f(*blocks);
        }
        MirInst::ChaCha20Xor { key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            f(*key); f(*nonce); f(*counter); f(*inp); f(*in_off); f(*out); f(*out_off); f(*len);
        }
        MirInst::Poly1305Blocks { st, data, off, blocks, hibit, .. } => {
            f(*st); f(*data); f(*off); f(*blocks); f(*hibit);
        }
        MirInst::Crc32Slice { seed, data, off, len, .. } => {
            f(*seed); f(*data); f(*off); f(*len);
        }
        MirInst::AeadChaCha20Poly1305 {
            key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, ..
        } => {
            f(*key); f(*key_off); f(*nonce); f(*nonce_off);
            f(*aad); f(*aad_off); f(*aad_len);
            f(*inp); f(*in_off); f(*len); f(*out); f(*out_off); f(*tag); f(*tag_off);
        }
        MirInst::AesEnc { state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { state, state_off, rkey, rkey_off, .. } => {
            f(*state); f(*state_off); f(*rkey); f(*rkey_off);
        }
        MirInst::AesKeyGen { prev_key, prev_off, out_key, out_off, rcon, .. } => {
            f(*prev_key); f(*prev_off); f(*out_key); f(*out_off); f(*rcon);
        }
        MirInst::VaesEnc4 { blocks, blocks_off, rkey, rkey_off, .. } => {
            f(*blocks); f(*blocks_off); f(*rkey); f(*rkey_off);
        }
        MirInst::GhashMul { acc, acc_off, h, h_off, .. } => {
            f(*acc); f(*acc_off); f(*h); f(*h_off);
        }
        MirInst::Atomic { buf, idx, val, desired, .. } => {
            if let Some(v) = buf { f(*v); }
            if let Some(v) = idx { f(*v); }
            if let Some(v) = val { f(*v); }
            if let Some(v) = desired { f(*v); }
        }
    }
}

/// Wave-26 (`PLT-029`): Exhaustive visitor for all VRegs written (defined), including secondary `len_dst`s.
pub fn for_each_mir_def(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::Copy { dst, .. }
        | MirInst::Unary { dst, .. }
        | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. }
        | MirInst::SliceLen { dst, .. }
        | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. }
        | MirInst::SimdLoad { dst, .. }
        | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. }
        | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. }
        | MirInst::ArenaInit { dst, .. }
        | MirInst::ArenaAllocSlice { dst, .. }
        | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::ExtentPoolInit { dst, .. }
        | MirInst::ExtentMapRo { dst, .. }
        | MirInst::ExtentUnmap { dst, .. }
        | MirInst::ArrayInit { dst, .. }
        | MirInst::ArrayLoad { dst, .. }
        | MirInst::TableArrayLoad { dst, .. }
        | MirInst::AggregateMake { dst, .. }
        | MirInst::AggregateGet { dst, .. }
        | MirInst::ByteLoadLe { dst, .. }
        | MirInst::ByteLoadBe { dst, .. }
        | MirInst::BitRot { dst, .. }
        | MirInst::MulHiU64 { dst, .. }
        | MirInst::BitCtz64 { dst, .. }
        | MirInst::BitCast { dst, .. }
        | MirInst::SimdEqMaskU8 { dst, .. }
        | MirInst::MemCopy { dst, .. }
        | MirInst::Sha256Compress { dst, .. }
        | MirInst::ChaCha20Xor { dst, .. }
        | MirInst::Poly1305Blocks { dst, .. }
        | MirInst::Crc32Slice { dst, .. }
        | MirInst::AeadChaCha20Poly1305 { dst, .. }
        | MirInst::CpuCaps { dst }
        | MirInst::AesEnc { dst, .. }
        | MirInst::AesEncLast { dst, .. }
        | MirInst::AesKeyGen { dst, .. }
        | MirInst::VaesEnc4 { dst, .. }
        | MirInst::GhashMul { dst, .. } => f(*dst),
        MirInst::RodataSlice { dst, len_dst, .. }
        | MirInst::SubSlice { dst, len_dst, .. }
        | MirInst::ExtentSlice { dst, len_dst, .. } => { f(*dst); f(*len_dst); }
        MirInst::Call { dst, .. }
        | MirInst::OsCall { dst, .. }
        | MirInst::Atomic { dst, .. } => {
            if let Some(d) = dst { f(*d); }
        }
        MirInst::Store { .. }
        | MirInst::SimdStore { .. }
        | MirInst::ArenaReset { .. }
        | MirInst::ArenaDestroy { .. }
        | MirInst::ArenaFreeze { .. }
        | MirInst::ExtentPoolDestroy { .. }
        | MirInst::ArrayStore { .. }
        | MirInst::TableArrayStore { .. }
        | MirInst::DisjointCheck { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. }
        | MirInst::InoutWriteBack { .. }
        | MirInst::ByteStoreLe { .. }
        | MirInst::ByteStoreBe { .. }
        | MirInst::Prefetch { .. } => {}
    }
}

/// Wave-26 (`PLT-029`, Carbon `P0-TRAP-06` + `P1-FIX-05`):
/// Non-SSA structural MIR verifier using O(I) flat `Vec<u64>` bitset forward must-init dataflow.
/// Verifies:
/// 1. All VReg uses, defs, secondary `len_dst`, and terminator operands are `< vreg_types.len()`.
/// 2. All CFG edge targets (`Goto`/`Branch`) and `LoopHint.header` refer to existing `BlockId`s.
/// 3. Forward must-init dataflow (`init_in[b] = ⋂_{p ∈ reachable_preds(b)} init_out[p]`): every VReg
///    read in a reachable block is initialized on all paths from entry (without false SSA single-def checks!).
/// 4. `Return(Some(v))` / `Return(None)` matches `f.ret_ty`; `Branch.cond` is `PrimType::Bool`.
/// 5. Balanced LIFO `LeaseEnter` / `LeaseExit` depths across reachable blocks and returns.
pub fn verify_mir(module: &MirModule) -> Result<(), String> {
    for f in &module.funcs {
        if f.blocks.is_empty() {
            continue;
        }
        let n_vregs = f.vreg_types.len();
        let n_blocks = f.blocks.len();
        let mut id_to_idx: FastMap<BlockId, usize> = HashMap::with_capacity_and_hasher(n_blocks, BuildHasherDefault::default());
        for (bi, blk) in f.blocks.iter().enumerate() {
            if id_to_idx.insert(blk.id, bi).is_some() {
                return Err(format!("verify_mir[{}]: duplicate BlockId {}", f.name, blk.id));
            }
        }
        // Check all parameter VRegs in bounds
        for p in &f.params {
            if (p.vreg as usize) >= n_vregs {
                return Err(format!("verify_mir[{}]: param '{}' vreg {} >= {}", f.name, p.name, p.vreg, n_vregs));
            }
            if let Some(lv) = p.len_vreg {
                if (lv as usize) >= n_vregs {
                    return Err(format!("verify_mir[{}]: param '{}' len_vreg {} >= {}", f.name, p.name, lv, n_vregs));
                }
            }
        }

        // BFS reachability from bb0 + predecessor lists + CFG target validation
        let mut reachable = vec![false; n_blocks];
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n_blocks];
        let mut queue = std::collections::VecDeque::new();
        reachable[0] = true;
        queue.push_back(0usize);
        while let Some(bi) = queue.pop_front() {
            let blk = &f.blocks[bi];
            for inst in &blk.insts {
                if let MirInst::LoopHint { header, .. } = inst {
                    if !id_to_idx.contains_key(header) {
                        return Err(format!("verify_mir[{}]: LoopHint header bb{} does not exist", f.name, header));
                    }
                }
                if let MirInst::RodataSlice { rodata_id, .. } = inst {
                    if (*rodata_id as usize) >= module.rodata.len() {
                        return Err(format!("verify_mir[{}]: rodata_id {} >= {}", f.name, rodata_id, module.rodata.len()));
                    }
                }
                let mut oob: Option<VReg> = None;
                for_each_mir_use(inst, |v| { if (v as usize) >= n_vregs { oob = Some(v); } });
                for_each_mir_def(inst, |v| { if (v as usize) >= n_vregs { oob = Some(v); } });
                if let Some(v) = oob {
                    return Err(format!("verify_mir[{}]: bb{} vreg {} >= {}", f.name, blk.id, v, n_vregs));
                }
            }
            let mut add_edge = |tid: BlockId| -> Result<(), String> {
                let &ti = id_to_idx.get(&tid).ok_or_else(|| {
                    format!("verify_mir[{}]: bb{} references missing target bb{}", f.name, blk.id, tid)
                })?;
                preds[ti].push(bi);
                if !reachable[ti] {
                    reachable[ti] = true;
                    queue.push_back(ti);
                }
                Ok(())
            };
            match blk.term {
                MirTerm::Goto(t) => add_edge(t)?,
                MirTerm::Branch { cond, then_bb, else_bb } => {
                    if (cond as usize) >= n_vregs {
                        return Err(format!("verify_mir[{}]: bb{} branch cond vreg {} >= {}", f.name, blk.id, cond, n_vregs));
                    }
                    if f.vreg_types[cond as usize] != MirType::Prim(PrimType::Bool) {
                        return Err(format!("verify_mir[{}]: bb{} branch cond vreg {} has non-Bool type {:?}", f.name, blk.id, cond, f.vreg_types[cond as usize]));
                    }
                    add_edge(then_bb)?;
                    add_edge(else_bb)?;
                }
                MirTerm::Return(Some(rv)) => {
                    if (rv as usize) >= n_vregs {
                        return Err(format!("verify_mir[{}]: bb{} return vreg {} >= {}", f.name, blk.id, rv, n_vregs));
                    }
                    if f.ret_ty == MirType::Prim(PrimType::Void) {
                        return Err(format!("verify_mir[{}]: bb{} void function returns vreg {}", f.name, blk.id, rv));
                    }
                }
                MirTerm::Return(None) => {
                    if f.ret_ty != MirType::Prim(PrimType::Void) {
                        return Err(format!("verify_mir[{}]: bb{} non-void function ({:?}) has empty Return", f.name, blk.id, f.ret_ty));
                    }
                }
                MirTerm::Trap(_) => {}
            }
        }

        // Flat Vec<u64> bitset forward must-init dataflow across reachable blocks
        let words = (n_vregs + 63) / 64;
        let all_ones = vec![!0u64; words];
        let mut entry_init = vec![0u64; words];
        for p in &f.params {
            let vi = p.vreg as usize;
            entry_init[vi >> 6] |= 1u64 << (vi & 63);
            if let Some(lv) = p.len_vreg {
                let li = lv as usize;
                entry_init[li >> 6] |= 1u64 << (li & 63);
            }
        }
        // Per-block gen bitset (all defs within block)
        let mut blk_gen: Vec<Vec<u64>> = vec![vec![0u64; words]; n_blocks];
        for (bi, blk) in f.blocks.iter().enumerate() {
            if !reachable[bi] { continue; }
            for inst in &blk.insts {
                for_each_mir_def(inst, |d| {
                    let di = d as usize;
                    blk_gen[bi][di >> 6] |= 1u64 << (di & 63);
                });
            }
        }
        let mut init_in: Vec<Vec<u64>> = vec![all_ones.clone(); n_blocks];
        let mut init_out: Vec<Vec<u64>> = vec![all_ones.clone(); n_blocks];
        init_in[0] = entry_init.clone();
        for w in 0..words {
            init_out[0][w] = init_in[0][w] | blk_gen[0][w];
        }
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < n_blocks.saturating_mul(8).max(16) {
            changed = false;
            iters += 1;
            for bi in 0..n_blocks {
                if !reachable[bi] { continue; }
                let mut cur_in = if bi == 0 {
                    entry_init.clone()
                } else {
                    let mut acc = all_ones.clone();
                    let mut had_pred = false;
                    for &pi in &preds[bi] {
                        if !reachable[pi] { continue; }
                        had_pred = true;
                        for w in 0..words {
                            acc[w] &= init_out[pi][w];
                        }
                    }
                    if !had_pred { vec![0u64; words] } else { acc }
                };
                if cur_in != init_in[bi] {
                    init_in[bi] = cur_in.clone();
                    changed = true;
                }
                for w in 0..words {
                    cur_in[w] |= blk_gen[bi][w];
                }
                if cur_in != init_out[bi] {
                    init_out[bi] = cur_in;
                    changed = true;
                }
            }
        }
        // Verify every use in every reachable block is initialized + balanced LIFO lease depth
        let mut lease_in: Vec<Option<usize>> = vec![None; n_blocks];
        lease_in[0] = Some(0);
        let mut lq = std::collections::VecDeque::new();
        lq.push_back(0usize);
        while let Some(bi) = lq.pop_front() {
            let mut cur = init_in[bi].clone();
            let mut ldepth = lease_in[bi].unwrap_or(0);
            let blk = &f.blocks[bi];
            for (ii, inst) in blk.insts.iter().enumerate() {
                // LoopHint may mention loop-header iv before/at init; skip iv check on LoopHint marker
                if !matches!(inst, MirInst::LoopHint { .. }) {
                    let mut uninit: Option<VReg> = None;
                    for_each_mir_use(inst, |u| {
                        let ui = u as usize;
                        if (cur[ui >> 6] & (1u64 << (ui & 63))) == 0 {
                            uninit = Some(u);
                        }
                    });
                    if let Some(u) = uninit {
                        return Err(format!(
                            "verify_mir[{}]: bb{} inst #{} reads uninitialized vreg {}",
                            f.name, blk.id, ii, u
                        ));
                    }
                }
                match inst {
                    MirInst::LeaseEnter { targets, .. } => ldepth = ldepth.saturating_add(targets.len()),
                    MirInst::LeaseExit { targets, .. } => {
                        if ldepth < targets.len() {
                            return Err(format!("verify_mir[{}]: bb{} LeaseExit underflow", f.name, blk.id));
                        }
                        ldepth -= targets.len();
                    }
                    _ => {}
                }
                for_each_mir_def(inst, |d| {
                    let di = d as usize;
                    cur[di >> 6] |= 1u64 << (di & 63);
                });
            }
            match blk.term {
                MirTerm::Branch { cond, then_bb, else_bb } => {
                    let ci = cond as usize;
                    if (cur[ci >> 6] & (1u64 << (ci & 63))) == 0 {
                        return Err(format!("verify_mir[{}]: bb{} branch reads uninitialized cond vreg {}", f.name, blk.id, cond));
                    }
                    for tid in [then_bb, else_bb] {
                        let ti = id_to_idx[&tid];
                        match lease_in[ti] {
                            None => { lease_in[ti] = Some(ldepth); lq.push_back(ti); }
                            Some(prev) if prev != ldepth => {
                                return Err(format!("verify_mir[{}]: bb{} lease depth mismatch ({} vs {})", f.name, tid, prev, ldepth));
                            }
                            _ => {}
                        }
                    }
                }
                MirTerm::Goto(t) => {
                    let ti = id_to_idx[&t];
                    match lease_in[ti] {
                        None => { lease_in[ti] = Some(ldepth); lq.push_back(ti); }
                        Some(prev) if prev != ldepth => {
                            return Err(format!("verify_mir[{}]: bb{} lease depth mismatch ({} vs {})", f.name, t, prev, ldepth));
                        }
                        _ => {}
                    }
                }
                MirTerm::Return(Some(rv)) => {
                    let ri = rv as usize;
                    if (cur[ri >> 6] & (1u64 << (ri & 63))) == 0 {
                        return Err(format!("verify_mir[{}]: bb{} return reads uninitialized vreg {}", f.name, blk.id, rv));
                    }
                    if ldepth != 0 {
                        return Err(format!("verify_mir[{}]: bb{} return with active lease depth {}", f.name, blk.id, ldepth));
                    }
                }
                MirTerm::Return(None) => {
                    if ldepth != 0 {
                        return Err(format!("verify_mir[{}]: bb{} void return with active lease depth {}", f.name, blk.id, ldepth));
                    }
                }
                MirTerm::Trap(_) => {}
            }
        }
    }
    Ok(())
}
