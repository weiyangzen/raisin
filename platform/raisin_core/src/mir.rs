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
    let struct_defs: HashMap<&str, &StructDef> = ast.structs.iter().map(|s| (s.name.as_str(), s)).collect();
    let enum_defs: HashSet<&str> = ast.enums.iter().map(|e| e.name.as_str()).collect();

    // 1. Compute Auto-SoA layouts and enforce Anti-Cartesian Law 1 (no recursive structs in Table<T>).
    let mut structs = BTreeMap::new();
    for s in &ast.structs {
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
        let mut ptys = Vec::new();
        for p in &ex.params {
            ptys.push(resolve_type(&p.ty, &structs, &enum_defs, Provenance::ExternMayAlias, &mut errs));
        }
        // 63a Grill #1: extern returns MUST carry ExternMayAlias provenance!
        let rty = resolve_type(&ex.ret, &structs, &enum_defs, Provenance::ExternMayAlias, &mut errs);
        externs.insert(ex.name.clone(), MirExternFn {
            abi: ex.abi.clone(),
            name: ex.name.clone(),
            param_tys: ptys,
            ret_ty: rty,
            effect: ex.effect,
        });
    }

    let mut fn_sigs: FastMap<&str, (Vec<(MirType, bool)>, MirType, EffectKind)> =
        HashMap::with_capacity_and_hasher(ast.funcs.len(), BuildHasherDefault::default());
    for f in &ast.funcs {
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
    for f in &sd.fields {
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
            let elem = te.args.first().and_then(|a| PrimType::from_name(&a.name)).unwrap_or(PrimType::U8);
            MirType::Slice { elem, region: te.region.clone(), prov }
        }
        "MutSlice" => {
            let elem = te.args.first().and_then(|a| PrimType::from_name(&a.name)).unwrap_or(PrimType::U8);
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
    blocks: Vec<MirBlock>,
    cur_bb: BlockId,
    next_alias: u32,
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
            blocks,
            cur_bb: 0,
            next_alias: 1,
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
        self.blocks[self.cur_bb as usize].insts.push(inst);
    }

    fn terminate(&mut self, term: MirTerm) {
        self.blocks[self.cur_bb as usize].term = term;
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
        let requires: Vec<ContractExpr> = f.requires.iter().map(|&e| self.lower_contract(e)).collect();
        let ensures: Vec<ContractExpr> = f.ensures.iter().map(|&e| self.lower_contract(e)).collect();

        for &s in &f.body {
            self.lower_stmt(s);
        }
        for b in &mut self.blocks {
            if matches!(b.term, MirTerm::Goto(u32::MAX)) {
                b.term = MirTerm::Return(None);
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

    fn lower_contract(&self, eid: ExprId) -> ContractExpr {
        match &self.ast.expr(eid).kind {
            ExprKind::BoolLit(b) => ContractExpr::Bool(*b),
            ExprKind::IntLit { value, .. } => ContractExpr::Int(*value as i128),
            ExprKind::Ident(s) => ContractExpr::Var(s.clone()),
            ExprKind::Field { base, field } if field == "len" => {
                if let ExprKind::Ident(s) = &self.ast.expr(*base).kind {
                    ContractExpr::Len(s.clone())
                } else {
                    ContractExpr::Bool(true)
                }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                ContractExpr::Bin(*op, Box::new(self.lower_contract(*lhs)), Box::new(self.lower_contract(*rhs)))
            }
            ExprKind::Unary { op: UnaryOp::Neg, expr } => {
                if let ExprKind::IntLit { value, .. } = &self.ast.expr(*expr).kind {
                    ContractExpr::Int(-(*value as i128))
                } else {
                    ContractExpr::Int(0)
                }
            }
            _ => ContractExpr::Bool(true),
        }
    }

    fn lower_stmt(&mut self, sid: StmtId) {
        let st = self.ast.stmt(sid);
        match &st.kind {
            StmtKind::Let { name, is_mut, ty, value } => {
                let expected = ty.as_ref().map(|t| resolve_type(t, self.structs, self.enums, Provenance::Owned(0), self.errs));
                let val_r = self.lower_expr(*value, expected.as_ref());
                let vty = expected.unwrap_or_else(|| self.vreg_types[val_r as usize].clone());
                let dst = self.alloc_vreg(vty.clone(), Some(name.as_str()));
                self.emit(MirInst::Copy { dst, src: val_r, ty: vty });
                self.vars.push((name.as_str(), dst, *is_mut));
            }
            StmtKind::Assign { target, op, value } => {
                self.lower_assign(*target, *op, *value, st.span);
            }
            StmtKind::If { cond, then_body, else_body } => {
                let c = self.lower_expr(*cond, Some(&MirType::Prim(PrimType::Bool)));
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
                let s_r = self.lower_expr(*start, Some(&MirType::Prim(PrimType::U64)));
                let e_r = self.lower_expr(*end, Some(&MirType::Prim(PrimType::U64)));
                let step_val: i64 = step.map(|se| match &self.ast.expr(se).kind {
                    ExprKind::IntLit { value, .. } => *value as i64,
                    _ => 1,
                }).unwrap_or(1);
                let step_r = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::ConstInt { dst: step_r, ty: PrimType::U64, val: step_val as u64 });

                let iv = self.alloc_vreg(MirType::Prim(PrimType::U64), Some(var.as_str()));
                self.emit(MirInst::Copy { dst: iv, src: s_r, ty: MirType::Prim(PrimType::U64) });
                let saved_scope = self.vars.len();
                self.vars.push((var.as_str(), iv, false));

                let header_bb = self.new_block();
                let body_bb = self.new_block();
                let exit_bb = self.new_block();

                self.emit(MirInst::LoopHint { header: header_bb, iv, start: s_r, end: e_r, step: step_val, inclusive: *inclusive });
                self.terminate(MirTerm::Goto(header_bb));

                self.cur_bb = header_bb;
                let cmp_op = if *inclusive { BinOp::Le } else { BinOp::Lt };
                let cond = self.alloc_vreg(MirType::Prim(PrimType::Bool), None);
                self.emit(MirInst::Binary { dst: cond, op: cmp_op, lhs: iv, rhs: e_r, ty: PrimType::U64, no_overflow_proven: true });
                self.terminate(MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb });

                self.cur_bb = body_bb;
                for &s in body { self.lower_stmt(s); }
                let next_iv = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                self.emit(MirInst::Binary { dst: next_iv, op: BinOp::AddWrap, lhs: iv, rhs: step_r, ty: PrimType::U64, no_overflow_proven: true });
                self.emit(MirInst::Copy { dst: iv, src: next_iv, ty: MirType::Prim(PrimType::U64) });
                self.terminate(MirTerm::Goto(header_bb));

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
                let saved_scope = self.vars.len();
                for &s in body { self.lower_stmt(s); }
                self.vars.truncate(saved_scope);
                self.emit(MirInst::LeaseExit { targets: tv, span: st.span });
            }
            StmtKind::ArenaScope { name, cap_bytes, body } => {
                let cap_r = self.lower_expr(*cap_bytes, Some(&MirType::Prim(PrimType::U64)));
                let ar = self.alloc_vreg(MirType::Arena(Some(name.clone())), Some(name.as_str()));
                self.emit(MirInst::ArenaInit { dst: ar, cap_bytes: cap_r, region_name: name.clone() });
                let saved_scope = self.vars.len();
                self.vars.push((name.as_str(), ar, true));
                for &s in body { self.lower_stmt(s); }
                self.emit(MirInst::ArenaReset { arena: ar, region_name: name.clone(), span: st.span });
                self.vars.truncate(saved_scope);
            }
            StmtKind::Return { value } => {
                let rv = value.map(|e| self.lower_expr(e, None));
                self.terminate(MirTerm::Return(rv));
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
                let final_r = self.apply_assign_op(dst, vr, op, &dty);
                self.emit(MirInst::Copy { dst, src: final_r, ty: dty });
            }
            ExprKind::Index { base, index } => {
                let br = self.lower_expr(*base, None);
                let ir = self.lower_expr(*index, Some(&MirType::Prim(PrimType::U64)));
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
                    let bty = self.vreg_types[br as usize].clone();
                    if let MirType::Table { struct_name, prov, .. } = bty {
                        if let Some(col) = self.structs.get(&struct_name).and_then(|l| l.find_col(&col_path)).cloned() {
                            let alias = prov_to_alias(prov);
                            let vr = self.lower_expr(value, Some(&MirType::Prim(col.elem)));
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
                            _ => SimdOp::Add,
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
                let from = match self.vreg_types[sr as usize] { MirType::Prim(p) => p, _ => PrimType::U64 };
                let to = match target_ty { MirType::Prim(p) => p, _ => PrimType::U64 };
                let dst = self.alloc_vreg(MirType::Prim(to), None);
                self.emit(MirInst::Cast { dst, src: sr, from, to });
                dst
            }
            ExprKind::Field { base, field } => {
                if field == "len" {
                    let br = self.lower_expr(*base, None);
                    let dst = self.alloc_vreg(MirType::Prim(PrimType::U64), None);
                    self.emit(MirInst::SliceLen { dst, slice: br });
                    return dst;
                }
                if let Some((base_e, idx_e, col_path)) = self.extract_table_field_chain(eid) {
                    let br = self.lower_expr(base_e, None);
                    let ir = self.lower_expr(idx_e, Some(&MirType::Prim(PrimType::U64)));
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
                        let elem = type_args.first().and_then(|a| PrimType::from_name(&a.name)).unwrap_or(PrimType::U8);
                        let len_r = args.first().map(|&a| self.lower_expr(a, Some(&MirType::Prim(PrimType::U64)))).unwrap_or(rr);
                        let aid = self.next_alias; self.next_alias += 1;
                        let reg = rname.unwrap_or_else(|| "arena".into());
                        let dst = self.alloc_vreg(MirType::MutSlice { elem, region: Some(reg.clone()), prov: Provenance::Owned(aid) }, None);
                        self.emit(MirInst::ArenaAllocSlice { dst, arena: rr, elem, len: len_r, region_name: reg });
                        dst
                    }
                    (MirType::Arena(rname), "alloc_table") => {
                        let sn = type_args.first().map(|a| a.name.clone()).unwrap_or_default();
                        let col_count = self.structs.get(&sn).map(|l| l.columns.len() as u32).unwrap_or(1);
                        let len_r = args.first().map(|&a| self.lower_expr(a, Some(&MirType::Prim(PrimType::U64)))).unwrap_or(rr);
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
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdBroadcast { dst, scalar: sc, ty: st });
                return dst;
            }
            "simd::load" if args.len() == 2 => {
                let br = self.lower_expr(args[0], None);
                let ir = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let elem = self.vreg_types[br as usize].elem_prim().unwrap_or(PrimType::F32);
                let st = match hint { Some(MirType::Simd(s)) => *s, _ => SimdType { elem, lanes: (64 / elem.byte_size()) as u8 } };
                let alias = self.vreg_types[br as usize].provenance().map(prov_to_alias).unwrap_or(AliasClass::MayAlias);
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdLoad { dst, base: br, index: ir, col: None, ty: st, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp });
                return dst;
            }
            "simd::store" if args.len() == 3 => {
                let br = self.lower_expr(args[0], None);
                let ir = self.lower_expr(args[1], Some(&MirType::Prim(PrimType::U64)));
                let vr = self.lower_expr(args[2], None);
                let st = match self.vreg_types[vr as usize] { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let alias = self.vreg_types[br as usize].provenance().map(prov_to_alias).unwrap_or(AliasClass::MayAlias);
                self.emit(MirInst::SimdStore { base: br, index: ir, val: vr, col: None, ty: st, bounds: BoundsProof::Unproven, align: AlignProof::Unaligned, alias, span: sp });
                return self.alloc_vreg(MirType::Prim(PrimType::Void), None);
            }
            "simd::fma" if args.len() == 3 => {
                let a = self.lower_expr(args[0], hint);
                let aty = self.vreg_types[a as usize].clone();
                let b = self.lower_expr(args[1], Some(&aty));
                let c = self.lower_expr(args[2], Some(&aty));
                let st = match aty { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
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
                let st = match aty { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdBin { dst, op, lhs: a, rhs: b, ty: st });
                return dst;
            }
            "simd::sqrt" if args.len() == 1 => {
                let a = self.lower_expr(args[0], hint);
                let st = match self.vreg_types[a as usize] { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdUnary { dst, op: SimdOp::Sqrt, src: a, ty: st });
                return dst;
            }
            "simd::hsum" | "simd::hmax" if args.len() == 1 => {
                let op = if callee == "simd::hsum" { SimdOp::HSum } else { SimdOp::HMax };
                let a = self.lower_expr(args[0], None);
                let st = match self.vreg_types[a as usize] { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let dst = self.alloc_vreg(MirType::Prim(st.elem), None);
                self.emit(MirInst::SimdReduce { dst, op, src: a, ty: st });
                return dst;
            }
            "simd::select" if args.len() == 3 => {
                let m = self.lower_expr(args[0], Some(&MirType::Prim(PrimType::U64)));
                let a = self.lower_expr(args[1], hint);
                let aty = self.vreg_types[a as usize].clone();
                let b = self.lower_expr(args[2], Some(&aty));
                let st = match aty { MirType::Simd(s) => s, _ => SimdType { elem: PrimType::F32, lanes: 16 } };
                let dst = self.alloc_vreg(MirType::Simd(st), None);
                self.emit(MirInst::SimdSelect { dst, mask: m, a, b, ty: st });
                return dst;
            }
            _ => {}
        }

        // User function or extern call (zero Vec<MirType> alloc on fast path!)
        let mut arg_regs = Vec::with_capacity(args.len());
        let (ret_ty, is_extern) = if let Some((ps, r, _)) = self.fn_sigs.get(callee) {
            for (i, &ae) in args.iter().enumerate() {
                arg_regs.push(self.lower_expr(ae, ps.get(i).map(|(t, _)| t)));
            }
            (r.clone(), false)
        } else if let Some(ex) = self.externs.get(callee) {
            for (i, &ae) in args.iter().enumerate() {
                arg_regs.push(self.lower_expr(ae, ex.param_tys.get(i)));
            }
            (ex.ret_ty.clone(), true)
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
