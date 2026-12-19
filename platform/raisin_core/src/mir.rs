// SPDX-License-Identifier: Apache-2.0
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
    Slice { elem: PrimType, region: Option<String>, prov: Provenance },
    MutSlice { elem: PrimType, region: Option<String>, prov: Provenance },
    Table { struct_name: String, region: Option<String>, prov: Provenance },
    Arena(Option<String>),
}

impl MirType {
    pub fn is_slice_like(&self) -> bool {
        matches!(self, Self::Slice { .. } | Self::MutSlice { .. })
    }
    pub fn elem_prim(&self) -> Option<PrimType> {
        match self {
            Self::Slice { elem, .. } | Self::MutSlice { elem, .. } => Some(*elem),
            _ => None,
        }
    }
    pub fn region_name(&self) -> Option<&str> {
        match self {
            Self::Slice { region, .. } | Self::MutSlice { region, .. } | Self::Table { region, .. } => region.as_deref(),
            Self::Arena(r) => r.as_deref(),
            _ => None,
        }
    }
    pub fn provenance(&self) -> Option<Provenance> {
        match self {
            Self::Slice { prov, .. } | Self::MutSlice { prov, .. } | Self::Table { prov, .. } => Some(*prov),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SoaColumn {
    pub path: String,
    pub elem: PrimType,
    pub col_index: u32,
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
    CmpLt, CmpLe, CmpEq,
    Sqrt, HSum, HMax,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ContractExpr {
    Bool(bool),
    Int(i128),
    Var(String),
    Len(String),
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
    Unary { dst: VReg, op: UnaryOp, src: VReg, ty: PrimType },
    Binary { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg, ty: PrimType, no_overflow_proven: bool },
    Cast { dst: VReg, src: VReg, from: PrimType, to: PrimType },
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
    DisjointCheck { a: VReg, b: VReg, span: Span },
    LeaseEnter { targets: Vec<VReg>, span: Span },
    LeaseExit { targets: Vec<VReg>, span: Span },
    Call { dst: Option<VReg>, callee: String, args: Vec<VReg>, ret_ty: MirType, is_extern: bool, span: Span },
    /// Structured counted-loop marker preserved for DBM prover, loop fusion, and auto-vectorization.
    LoopHint { header: BlockId, iv: VReg, start: VReg, end: VReg, step: i64, inclusive: bool },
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
    pub externs: BTreeMap<String, MirExternFn>,
    pub funcs: Vec<MirFn>,
}

/// Lower an `AstArena` into typechecked, Auto-SoA-flattened `MirModule`.
pub fn lower_module(ast: &AstArena) -> Result<MirModule, Vec<Diagnostic>> {
    let mut errs = Vec::new();
    // P0-5 / F03: Reject duplicate struct, enum, extern, and function declarations BEFORE building lookup maps!
    let mut struct_defs: HashMap<&str, &StructDef> = HashMap::new();
    for s in &ast.structs {
        if struct_defs.insert(s.name.as_str(), s).is_some() {
            errs.push(Diagnostic::err("E_DUP_STRUCT", format!("duplicate struct declaration '{}'", s.name), s.span));
        }
    }
    let mut enum_defs: HashSet<&str> = HashSet::new();
    for e in &ast.enums {
        if !enum_defs.insert(e.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_ENUM", format!("duplicate enum declaration '{}'", e.name), e.span));
        }
        if struct_defs.contains_key(e.name.as_str()) {
            errs.push(Diagnostic::err("E_DUP_TYPE", format!("enum '{}' collides with struct of the same name", e.name), e.span));
        }
    }

    // 1. Compute Auto-SoA layouts and enforce Anti-Cartesian Law 1 (no recursive structs in Table<T>).
    let mut structs = BTreeMap::new();
    let mut seen_struct_flat: HashSet<&str> = HashSet::new();
    for s in &ast.structs {
        if !seen_struct_flat.insert(s.name.as_str()) {
            continue;
        }
        let mut cols = Vec::new();
        let mut visiting = HashSet::new();
        visiting.insert(s.name.as_str());
        if flatten_struct(&s.name, "", &struct_defs, &enum_defs, &mut visiting, &mut cols, s.span, &mut errs) {
            structs.insert(s.name.clone(), SoaLayout { struct_name: s.name.clone(), columns: cols });
        }
    }

    // 2. Collect function & extern signatures.
    let mut externs = BTreeMap::new();
    for ex in &ast.externs {
        if externs.contains_key(&ex.name) {
            errs.push(Diagnostic::err("E_DUP_EXTERN", format!("duplicate extern declaration '{}'", ex.name), ex.span));
            continue;
        }
        let mut ptys = Vec::new();
        let mut pinouts = Vec::new();
        for p in &ex.params {
            let pt = resolve_type(&p.ty, &structs, &enum_defs, Provenance::ExternMayAlias, &mut errs);
            if matches!(pt, MirType::Simd(_)) {
                errs.push(Diagnostic::err(
                    "E_EXTERN_SIMD_ABI",
                    format!("extern function '{}' parameter '{}' has unsupported SIMD ABI type {:?}", ex.name, p.name, pt),
                    p.span,
                ));
            }
            ptys.push(pt);
            pinouts.push(p.is_inout);
        }
        // 63a Grill #1 + F03 + Turn-4 F06: extern returns carry ExternMayAlias and cannot cross scalar SysV ABI with SIMD!
        let rty = resolve_type(&ex.ret, &structs, &enum_defs, Provenance::ExternMayAlias, &mut errs);
        if matches!(rty, MirType::Simd(_)) {
            errs.push(Diagnostic::err(
                "E_EXTERN_SIMD_ABI",
                format!("extern function '{}' return type {:?} is unsupported across scalar SysV ABI", ex.name, rty),
                ex.span,
            ));
        }
        externs.insert(ex.name.clone(), MirExternFn {
            abi: ex.abi.clone(),
            name: ex.name.clone(),
            param_tys: ptys,
            param_inouts: pinouts,
            ret_ty: rty,
            effect: ex.effect,
        });
    }

    let mut fn_sigs: FastMap<&str, (Vec<(MirType, bool)>, MirType, EffectKind)> =
        HashMap::with_capacity_and_hasher(ast.funcs.len(), BuildHasherDefault::default());
    for f in &ast.funcs {
        if fn_sigs.contains_key(f.name.as_str()) || externs.contains_key(&f.name) {
            errs.push(Diagnostic::err("E_DUP_FN", format!("duplicate function declaration '{}'", f.name), f.span));
            continue;
        }
        let mut ptys = Vec::with_capacity(f.params.len());
        for (idx, p) in f.params.iter().enumerate() {
            let t = resolve_type(&p.ty, &structs, &enum_defs, Provenance::Owned(idx as u32 + 1), &mut errs);
            ptys.push((t, p.is_inout));
        }
        let rty = resolve_type(&f.ret, &structs, &enum_defs, Provenance::Owned(0), &mut errs);
        fn_sigs.insert(f.name.as_str(), (ptys, rty, f.effect));
    }

    // 3. Lower each function to FlatSSA-MIR.
    let mut funcs = Vec::with_capacity(ast.funcs.len());
    for f in &ast.funcs {
        let mut low = FnLower::new(ast, &structs, &enum_defs, &externs, &fn_sigs, &mut errs);
        let mf = low.lower_fn(f);
        funcs.push(mf);
    }

    if errs.is_empty() {
        Ok(MirModule { name: ast.module_name.clone(), structs, externs, funcs })
    } else {
        Err(errs)
    }
}

fn flatten_struct<'a>(
    name: &'a str,
    prefix: &str,
    defs: &HashMap<&'a str, &'a StructDef>,
    enums: &HashSet<&'a str>,
    visiting: &mut HashSet<&'a str>,
    out: &mut Vec<SoaColumn>,
    span: Span,
    errs: &mut Vec<Diagnostic>,
) -> bool {
    let Some(sd) = defs.get(name) else { return false; };
    let mut seen_fields: HashSet<&str> = HashSet::new();
    for f in &sd.fields {
        if !seen_fields.insert(f.name.as_str()) {
            errs.push(Diagnostic::err(
                "E_DUP_STRUCT_FIELD",
                format!("duplicate field '{}' in struct '{}'", f.name, name),
                f.span,
            ));
            return false;
        }
        let path = if prefix.is_empty() { f.name.clone() } else { format!("{}.{}", prefix, f.name) };
        if let Some(p) = PrimType::from_name(&f.ty.name) {
            let col_index = out.len() as u32;
            out.push(SoaColumn { path, elem: p, col_index });
        } else if defs.contains_key(f.ty.name.as_str()) {
            if !visiting.insert(f.ty.name.as_str()) {
                errs.push(Diagnostic::err(
                    "E_LAW1_RECURSIVE_STRUCT",
                    format!("recursive struct '{}' violates Anti-Cartesian Law 1 for Auto-SoA Table<T>", f.ty.name),
                    span,
                ).with_hint("Use flat non-recursive structs inside Table<T> or index handles via u32."));
                return false;
            }
            let ok = flatten_struct(f.ty.name.as_str(), &path, defs, enums, visiting, out, span, errs);
            visiting.remove(f.ty.name.as_str());
            if !ok { return false; }
        } else if enums.contains(f.ty.name.as_str()) {
            let col_index = out.len() as u32;
            out.push(SoaColumn { path, elem: PrimType::U32, col_index });
        } else {
            errs.push(Diagnostic::err(
                "E_TYPE_FIELD",
                format!("unsupported field type '{}' in struct '{}'", f.ty.name, name),
                f.span,
            ));
            return false;
        }
    }
    true
}

fn resolve_type(
    te: &TypeExpr,
    structs: &BTreeMap<String, SoaLayout>,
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
            // F07: Reject missing or unknown Slice<T> element types instead of silently defaulting to u8!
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
            // F07: Reject missing or unknown MutSlice<T> element types instead of silently defaulting to u8!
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
        other => {
            if structs.contains_key(other) {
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
    structs: &'a BTreeMap<String, SoaLayout>,
    enums: &'a HashSet<&'a str>,
    externs: &'a BTreeMap<String, MirExternFn>,
    fn_sigs: &'a FastMap<&'a str, (Vec<(MirType, bool)>, MirType, EffectKind)>,
    errs: &'a mut Vec<Diagnostic>,
    vreg_types: Vec<MirType>,
    vreg_names: HashMap<VReg, String>,
    /// Flat push/pop local variable scope stack: `(name, vreg, is_mut)` (63a Cycle 3 #1: zero HashMap, exact block shadowing!)
    vars: Vec<(&'a str, VReg, bool)>,
    /// P0-6 / F04: Active lexical `lease(...)` scopes to unwind in reverse order before every `return`!
    lexical_leases: Vec<(Vec<VReg>, Span)>,
    blocks: Vec<MirBlock>,
    cur_bb: BlockId,
    next_alias: u32,
    cur_ret_ty: MirType,
}

impl<'a> FnLower<'a> {
    fn new(
        ast: &'a AstArena,
        structs: &'a BTreeMap<String, SoaLayout>,
        enums: &'a HashSet<&'a str>,
        externs: &'a BTreeMap<String, MirExternFn>,
        fn_sigs: &'a FastMap<&'a str, (Vec<(MirType, bool)>, MirType, EffectKind)>,
        errs: &'a mut Vec<Diagnostic>,
    ) -> Self {
        let mut blocks = Vec::with_capacity(4);
        blocks.push(MirBlock { id: 0, insts: Vec::with_capacity(32), term: MirTerm::Goto(u32::MAX) });
        Self {
            ast, structs, enums, externs, fn_sigs, errs,
            vreg_types: Vec::with_capacity(32),
            vreg_names: HashMap::with_capacity(8),
            vars: Vec::with_capacity(16),
            lexical_leases: Vec::new(),
            blocks,
            cur_bb: 0,
            next_alias: 1,
            cur_ret_ty: MirType::Prim(PrimType::Void),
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
        for a in &f.attrs {
            match a {
                Attr::Verify(m, _) => verify_mode = *m,
                Attr::FastMath(_) => fast_math = true,
                Attr::Export(s, _) => export_sym = Some(s.clone()),
                Attr::Unroll(u, _) => unroll_hint = Some(*u),
                Attr::SimdWidth(w, _) => simd_width_hint = Some(*w),
                Attr::Inline(_) => {}
            }
        }

        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let alias_id = self.next_alias;
            self.next_alias += 1;
            let ty = resolve_type(&p.ty, self.structs, self.enums, Provenance::Owned(alias_id), self.errs);
            let ty = if let MirType::Arena(None) = ty { MirType::Arena(Some(p.name.clone())) } else { ty };
            let vreg = self.alloc_vreg(ty.clone(), Some(&p.name));
            let len_vreg = if matches!(ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                let lv = self.alloc_vreg(MirType::Prim(PrimType::U64), Some(&format!("{}.len", p.name)));
                Some(lv)
            } else { None };
            self.vars.push((p.name.as_str(), vreg, p.is_mut || p.is_inout));
            params.push(MirParam {
                name: p.name.clone(),
                vreg,
                len_vreg,
                ty,
                is_inout: p.is_inout,
                alias_class: AliasClass::NoAlias(alias_id),
            });
        }

        let ret_ty = resolve_type(&f.ret, self.structs, self.enums, Provenance::Owned(0), self.errs);
        self.cur_ret_ty = ret_ty.clone();
        let requires: Vec<ContractExpr> = f.requires.iter().map(|&e| self.lower_contract(e)).collect();
        let ensures: Vec<ContractExpr> = f.ensures.iter().map(|&e| self.lower_contract(e)).collect();

        for &s in &f.body {
            self.lower_stmt(s);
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

    fn lower_contract(&mut self, eid: ExprId) -> ContractExpr {
        let sp = self.ast.expr(eid).span;
        match &self.ast.expr(eid).kind {
            ExprKind::BoolLit(b) => ContractExpr::Bool(*b),
            ExprKind::IntLit { value, suffix } => {
                let v = self.validate_contract_int_lit(*value, suffix.as_deref(), false, sp);
                ContractExpr::Int(v)
            }
            ExprKind::Ident(s) => ContractExpr::Var(s.clone()),
            ExprKind::Field { base, field } if field == "len" => {
                if let ExprKind::Ident(s) = &self.ast.expr(*base).kind {
                    ContractExpr::Len(s.clone())
                } else {
                    self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "unsupported field expression in contract", sp));
                    ContractExpr::Bool(false)
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = self.lower_contract(*lhs);
                let r = self.lower_contract(*rhs);
                ContractExpr::Bin(*op, Box::new(l), Box::new(r))
            }
            ExprKind::Unary { op: UnaryOp::Neg, expr } => {
                if let ExprKind::IntLit { value, suffix } = &self.ast.expr(*expr).kind {
                    let v = self.validate_contract_int_lit(*value, suffix.as_deref(), true, sp);
                    ContractExpr::Int(v)
                } else {
                    self.errs.push(Diagnostic::err("E_CONTRACT_UNSUPPORTED", "only negated integer literals are supported in contracts", sp));
                    ContractExpr::Bool(false)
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
                let expected = ty.as_ref().map(|t| resolve_type(t, self.structs, self.enums, Provenance::Owned(0), self.errs));
                let val_r = self.lower_expr(*value, expected.as_ref());
                let actual_ty = self.vreg_types[val_r as usize].clone();
                if let Some(exp) = &expected {
                    if !Self::types_compatible(&actual_ty, exp) {
                        self.errs.push(Diagnostic::err("E_TYPE_MISMATCH", format!("let '{}' type mismatch: expected {:?}, got {:?}", name, exp, actual_ty), st.span));
                    }
                }
                // F02: Preserve inferred arena region identity through explicit `: Arena` annotations!
                let vty = match (expected, actual_ty) {
                    (Some(MirType::Arena(None)), MirType::Arena(actual_reg)) => MirType::Arena(actual_reg),
                    (Some(exp), _) => exp,
                    (None, act) => act,
                };
                let dst = self.alloc_vreg(vty.clone(), Some(name.as_str()));
                self.emit(MirInst::Copy { dst, src: val_r, ty: vty });
                self.vars.push((name.as_str(), dst, *is_mut));
            }
            StmtKind::Assign { target, op, value } => {
                self.lower_assign(*target, *op, *value, st.span);
            }
            StmtKind::If { cond, then_body, else_body } => {
                let c = self.lower_expr(*cond, Some(&MirType::Prim(PrimType::Bool)));
                if self.vreg_types[c as usize] != MirType::Prim(PrimType::Bool) {
                    self.errs.push(Diagnostic::err(
                        "E_COND_NOT_BOOL",
                        format!("if condition must have type bool, got {:?}", self.vreg_types[c as usize]),
                        st.span,
                    ));
                }
                let then_bb = self.new_block();
                let else_bb = self.new_block();
                let merge_bb = self.new_block();
                self.terminate(MirTerm::Branch { cond: c, then_bb, else_bb });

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
                let s_r = self.lower_expr(*start, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[s_r as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_LOOP_TYPE_MISMATCH", format!("for-range start must have type u64, got {:?}", self.vreg_types[s_r as usize]), st.span));
                }
                let e_r = self.lower_expr(*end, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[e_r as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err("E_LOOP_TYPE_MISMATCH", format!("for-range end must have type u64, got {:?}", self.vreg_types[e_r as usize]), st.span));
                }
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

                if let Some(sv) = step_lit {
                    self.emit(MirInst::LoopHint { header: header_bb, iv, start: s_r, end: e_r, step: sv, inclusive: *inclusive });
                    self.terminate(MirTerm::Goto(header_bb));
                } else {
                    // F01: Dynamic guard against nonliteral zero step so it traps cleanly instead of infinite loop!
                    let zero_r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: zero_r, ty: PrimType::U64, val: 0 });
                    let is_zero = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                    self.emit(MirInst::Binary { dst: is_zero, op: BinOp::Eq, lhs: step_r, rhs: zero_r, ty: PrimType::U64, no_overflow_proven: true });
                    let trap_bb = self.new_block();
                    self.terminate(MirTerm::Branch { cond: is_zero, then_bb: trap_bb, else_bb: header_bb });
                    self.cur_bb = trap_bb;
                    self.terminate(MirTerm::Trap("for-range step is zero"));
                }

                self.cur_bb = header_bb;
                let cmp_op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let cond = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                self.emit(MirInst::Binary { dst: cond, op: cmp_op, lhs: iv, rhs: e_r, ty: PrimType::U64, no_overflow_proven: true });
                self.terminate(MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb });

                self.cur_bb = body_bb;
                for &s in body { self.lower_stmt(s); }
                if self.is_unterminated(self.cur_bb) {
                    let next_iv = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::Binary { dst: next_iv, op: BinOp::AddWrap, lhs: iv, rhs: step_r, ty: PrimType::U64, no_overflow_proven: true });
                    if *inclusive || step_lit != Some(1) {
                        // F01: Exit cleanly on unsigned latch wrap (`next_iv < iv`) so loop NEVER wraps back to 0!
                        let wrapped = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                        self.emit(MirInst::Binary { dst: wrapped, op: BinOp::Lt, lhs: next_iv, rhs: iv, ty: PrimType::U64, no_overflow_proven: true });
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
                let c = self.lower_expr(*cond, Some(&MirType::Prim(PrimType::Bool)));
                if self.vreg_types[c as usize] != MirType::Prim(PrimType::Bool) {
                    self.errs.push(Diagnostic::err(
                        "E_COND_NOT_BOOL",
                        format!("while condition must have type bool, got {:?}", self.vreg_types[c as usize]),
                        st.span,
                    ));
                }
                self.terminate(MirTerm::Branch { cond: c, then_bb: body_bb, else_bb: exit_bb });

                self.cur_bb = body_bb;
                let saved_scope = self.vars.len();
                for &s in body { self.lower_stmt(s); }
                self.vars.truncate(saved_scope);
                if self.is_unterminated(self.cur_bb) {
                    self.terminate(MirTerm::Goto(header_bb));
                }
                self.cur_bb = exit_bb;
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
                let saved_scope = self.vars.len();
                self.vars.push((name.as_str(), ar, true));
                for &s in body { self.lower_stmt(s); }
                if self.is_unterminated(self.cur_bb) {
                    self.emit(MirInst::ArenaReset { arena: ar, region_name: name.clone(), span: st.span });
                }
                self.vars.truncate(saved_scope);
            }
            StmtKind::Return { value } => {
                // F04 + P0-6: Validate every return statement against `self.cur_ret_ty`, evaluate return value
                // while leases are still live, then unwind all active lexical leases in LIFO order before returning!
                let ret_hint = self.cur_ret_ty.clone();
                let unwind_frames: Vec<(Vec<VReg>, Span)> = self.lexical_leases.iter().rev().cloned().collect();
                match (value, &ret_hint) {
                    (None, MirType::Prim(PrimType::Void)) => {
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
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
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                        }
                        self.terminate(MirTerm::Return(None));
                    }
                    (Some(e), expected) => {
                        let rv = self.lower_expr(*e, Some(expected));
                        let actual = self.vreg_types[rv as usize].clone();
                        let compatible = match (&actual, expected) {
                            (MirType::Prim(a), MirType::Prim(b)) => a == b,
                            (MirType::Simd(a), MirType::Simd(b)) => a == b,
                            (MirType::Slice { elem: a, .. }, MirType::Slice { elem: b, .. }) => a == b,
                            (MirType::MutSlice { elem: a, .. }, MirType::MutSlice { elem: b, .. }) => a == b,
                            (MirType::Table { struct_name: a, .. }, MirType::Table { struct_name: b, .. }) => a == b,
                            (MirType::Struct(a), MirType::Struct(b)) => a == b,
                            (MirType::Enum(a), MirType::Enum(b)) => a == b,
                            (MirType::Arena(_), MirType::Arena(_)) => true,
                            _ => false,
                        };
                        if !compatible {
                            self.errs.push(Diagnostic::err(
                                "E_RET_TYPE_MISMATCH",
                                format!("return expression type {:?} does not match declared return type {:?}", actual, expected),
                                st.span,
                            ));
                        }
                        for (tv, lsp) in unwind_frames {
                            self.emit(MirInst::LeaseExit { targets: tv, span: lsp });
                        }
                        self.terminate(MirTerm::Return(Some(rv)));
                    }
                }
            }
            StmtKind::ExprStmt { expr } => {
                let _ = self.lower_expr(*expr, None);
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
                let final_r = self.apply_assign_op(dst, vr, op, &dty);
                self.emit(MirInst::Copy { dst, src: final_r, ty: dty });
            }
            ExprKind::Index { base, index } => {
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
                        self.errs.push(Diagnostic::err("E_INDEX_TYPE", "index assignment requires MutSlice<T>", span));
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
                    self.apply_assign_op(old, vr, op, &MirType::Prim(elem))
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
                                self.apply_assign_op(old, vr, op, &MirType::Prim(col.elem))
                            };
                            self.emit(MirInst::Store { base: br, index: ir, val: val_to_store, elem: col.elem, col: Some(col.col_index), bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span });
                            return;
                        }
                    }
                }
                self.errs.push(Diagnostic::err("E_ASSIGN_TARGET", "unsupported field assignment target", span));
            }
            _ => {
                self.errs.push(Diagnostic::err("E_ASSIGN_TARGET", "invalid assignment target", span));
            }
        }
    }

    fn apply_assign_op(&mut self, lhs: VReg, rhs: VReg, op: AssignOp, ty: &MirType) -> VReg {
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
                let dst = self.alloc_vreg(MirType::Prim(*p), None);
                self.emit(MirInst::Binary { dst, op: bop, lhs, rhs, ty: *p, no_overflow_proven: false });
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
            _ => rhs,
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

    fn lower_expr(&mut self, eid: ExprId, hint: Option<&MirType>) -> VReg {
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
            ExprKind::Ident(name) => {
                if let Some((r, _)) = self.lookup_var(name) {
                    r
                } else {
                    self.errs.push(Diagnostic::err("E_UNDEF_VAR", format!("undefined identifier '{}'", name), sp));
                    let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                    z
                }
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
                let p = match self.vreg_types[sr as usize] {
                    MirType::Prim(p) => p,
                    _ => PrimType::I64,
                };
                let dst = self.alloc_vreg(MirType::Prim(p), None);
                self.emit(MirInst::Unary { dst, op: *op, src: sr, ty: p });
                dst
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let op = *op;
                let is_cmp = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                let l_hint = if is_cmp { None } else { hint };
                let lr = self.lower_expr(*lhs, l_hint);
                let lty = self.vreg_types[lr as usize].clone();
                let rr = self.lower_expr(*rhs, Some(&lty));
                let rty = self.vreg_types[rr as usize].clone();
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
                            other => {
                                self.errs.push(Diagnostic::err("E_SIMD_UNSUPPORTED_OP", format!("unsupported SIMD binary op {:?}", other), sp));
                                SimdOp::Add
                            }
                        };
                        let dst_ty = if matches!(sop, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq) {
                            MirType::Prim(PrimType::U64)
                        } else {
                            MirType::Simd(st)
                        };
                        let dst = self.alloc_vreg(dst_ty, None);
                        self.emit(MirInst::SimdBin { dst, op: sop, lhs: lr, rhs: rr, ty: st });
                        dst
                    }
                    MirType::Prim(p) => {
                        let dst_p = if is_cmp || matches!(op, BinOp::And | BinOp::Or) { PrimType::Bool } else { p };
                        let dst = self.alloc_vreg(MirType::Prim(dst_p), None);
                        let wrap = matches!(op, BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap);
                        self.emit(MirInst::Binary { dst, op, lhs: lr, rhs: rr, ty: p, no_overflow_proven: wrap });
                        dst
                    }
                    _ => lr,
                }
            }
            ExprKind::Cast { expr, ty } => {
                let target_ty = resolve_type(ty, self.structs, self.enums, Provenance::Owned(0), self.errs);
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
                let dst = self.alloc_vreg(MirType::Prim(to), None);
                self.emit(MirInst::Cast { dst, src: sr, from, to });
                dst
            }
            ExprKind::Field { base, field } => {
                if field == "len" {
                    let br = self.lower_expr(*base, None);
                    let bty = self.vreg_types[br as usize].clone();
                    if !matches!(bty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                        self.errs.push(Diagnostic::err(
                            "E_LEN_NON_BUFFER",
                            format!("'.len' requires Slice<T>, MutSlice<T>, or Table<T>, got {:?}", bty),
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
                self.errs.push(Diagnostic::err("E_FIELD_ACCESS", format!("unknown field '.{}'", field), sp));
                let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                z
            }
            ExprKind::Index { base, index } => {
                let br = self.lower_expr(*base, None);
                let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
                if self.vreg_types[ir as usize] != MirType::Prim(PrimType::U64) {
                    self.errs.push(Diagnostic::err(
                        "E_TYPE_MISMATCH",
                        format!("slice index must have type u64, got {:?}", self.vreg_types[ir as usize]),
                        sp,
                    ));
                }
                let bty = self.vreg_types[br as usize].clone();
                let (elem, alias) = match bty {
                    MirType::Slice { elem, prov, .. } | MirType::MutSlice { elem, prov, .. } => (elem, prov_to_alias(prov)),
                    _ => {
                        self.errs.push(Diagnostic::err("E_INDEX_BASE", "indexing requires Slice<T> or MutSlice<T>", sp));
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
                    _ => {
                        self.errs.push(Diagnostic::err("E_METHOD_UNKNOWN", format!("unknown method '{}'", method), sp));
                        self.alloc_vreg(MirType::Prim(PrimType::Void), None)
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => {
                self.lower_call(callee, args, hint, sp)
            }
            ExprKind::StructLit { .. } => {
                let z = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::ConstInt { dst: z, ty: PrimType::U64, val: 0 });
                z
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
            _ => {}
        }

        // User function or extern call (F08: strict arity + argument type & mutability validation!)
        let mut arg_regs = Vec::with_capacity(args.len());
        let (ret_ty, is_extern) = if let Some((ps, r, _)) = self.fn_sigs.get(callee).cloned() {
            if args.len() != ps.len() {
                self.errs.push(Diagnostic::err(
                    "E_CALL_ARITY",
                    format!("function '{}' expects {} argument(s), got {}", callee, ps.len(), args.len()),
                    sp,
                ));
            }
            for (i, &ae) in args.iter().enumerate() {
                let exp_opt = ps.get(i).map(|(t, _)| t);
                let r_arg = self.lower_expr(ae, exp_opt);
                if let Some((exp_ty, _)) = ps.get(i) {
                    let act_ty = &self.vreg_types[r_arg as usize];
                    if !Self::types_compatible(act_ty, exp_ty) {
                        let code = if matches!((act_ty, exp_ty), (MirType::Slice { .. }, MirType::MutSlice { .. })) {
                            "E_IMMUT_SLICE"
                        } else {
                            "E_CALL_ARG_TYPE"
                        };
                        self.errs.push(Diagnostic::err(code, format!("call '{}' arg {} type mismatch: expected {:?}, got {:?}", callee, i, exp_ty, act_ty), sp));
                    }
                }
                arg_regs.push(r_arg);
            }
            (r, false)
        } else if let Some(ex) = self.externs.get(callee).cloned() {
            if args.len() != ex.param_tys.len() {
                self.errs.push(Diagnostic::err(
                    "E_CALL_ARITY",
                    format!("extern '{}' expects {} argument(s), got {}", callee, ex.param_tys.len(), args.len()),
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
        let dst = if ret_ty == MirType::Prim(PrimType::Void) {
            None
        } else {
            Some(self.alloc_vreg(ret_ty.clone(), None))
        };
        self.emit(MirInst::Call { dst, callee: callee.to_string(), args: arg_regs, ret_ty, is_extern, span: sp });
        dst.unwrap_or_else(|| self.alloc_vreg(MirType::Prim(PrimType::Void), None))
    }
}

fn prov_to_alias(p: Provenance) -> AliasClass {
    match p {
        Provenance::Owned(id) => AliasClass::NoAlias(id),
        Provenance::ExternMayAlias => AliasClass::MayAlias,
    }
}
