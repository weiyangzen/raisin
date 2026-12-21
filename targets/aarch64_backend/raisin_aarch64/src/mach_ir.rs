// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Backend-neutral `MachineIR` shared across Raisin v0.4 native targets (AArch64, RV64, x86-64).
//! Translates Raisin `FlatSSA-MIR` (`MirModule`) into explicit virtual-register machine operations
//! with separated GPR / 128-bit vector classes, structured control flow, and source line metadata.

use raisin_core::{
    BinOp, BlockId, MirFn, MirInst, MirModule, MirTerm, MirType, OsOp, PrimType, SimdOp, SimdType,
    UnaryOp, VReg,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegClass {
    Gpr,
    Fp,
    Vec128,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    B1,
    B4,
    B8,
    B16,
}

impl MemWidth {
    pub fn from_prim(p: PrimType) -> Self {
        match p.byte_size() {
            1 => Self::B1,
            4 => Self::B4,
            _ => Self::B8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MachAluOp {
    Add,
    Sub,
    Mul,
    SDiv,
    UDiv,
    SRem,
    URem,
    And,
    Or,
    Xor,
    Shl,
    LShr,
    AShr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MachCmpOp {
    Eq,
    Ne,
    SLt,
    SLe,
    SGt,
    SGe,
    ULt,
    ULe,
    UGt,
    UGe,
    FLt,
    FLe,
    FGt,
    FGe,
    FEq,
    FNe,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MachFpBinOp {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MachInst {
    ConstI64 { dst: VReg, val: u64 },
    ConstF32 { dst: VReg, bits: u32 },
    ConstF64 { dst: VReg, bits: u64 },
    Mov { dst: VReg, src: VReg, class: RegClass },
    Alu { dst: VReg, op: MachAluOp, lhs: VReg, rhs: VReg, is_32: bool },
    Neg { dst: VReg, src: VReg, is_float: bool, is_f64: bool },
    BitNot { dst: VReg, src: VReg },
    BoolNot { dst: VReg, src: VReg },
    Cmp { dst: VReg, op: MachCmpOp, lhs: VReg, rhs: VReg, is_f64: bool },
    FpBin { dst: VReg, op: MachFpBinOp, lhs: VReg, rhs: VReg, is_f64: bool },
    Cast { dst: VReg, src: VReg, from: PrimType, to: PrimType },
    Load { dst: VReg, base: VReg, index: VReg, width: MemWidth, col: Option<u32>, is_fp: bool },
    Store { base: VReg, index: VReg, val: VReg, width: MemWidth, col: Option<u32>, is_fp: bool },
    RodataAddr { dst: VReg, len_dst: VReg, rodata_id: u32, len: u64 },
    SliceLen { dst: VReg, slice: VReg },
    SubSlice { dst: VReg, len_dst: VReg, base: VReg, lo: VReg, hi: VReg, elem_bytes: u32 },
    SimdBroadcast { dst: VReg, scalar: VReg, ty: SimdType },
    SimdLoad { dst: VReg, base: VReg, index: VReg, col: Option<u32>, ty: SimdType },
    SimdStore { base: VReg, index: VReg, val: VReg, col: Option<u32>, ty: SimdType },
    SimdBin { dst: VReg, op: SimdOp, lhs: VReg, rhs: VReg, ty: SimdType },
    SimdFma { dst: VReg, a: VReg, b: VReg, c: VReg, ty: SimdType },
    SimdUnary { dst: VReg, op: SimdOp, src: VReg, ty: SimdType },
    SimdReduce { dst: VReg, op: SimdOp, src: VReg, ty: SimdType },
    SimdSelect { dst: VReg, mask: VReg, a: VReg, b: VReg, ty: SimdType },
    Crc32c { dst: VReg, acc: VReg, val: VReg, is_u64: bool },
    ArenaInit { dst: VReg, cap_bytes: VReg },
    ArenaAlloc { dst: VReg, arena: VReg, count: VReg, stride: u32 },
    ArenaReset { arena: VReg },
    Call { dst: Option<VReg>, callee: String, args: Vec<VReg>, ret_class: Option<RegClass>, is_extern: bool },
    OsCall { dst: Option<VReg>, op: OsOp, args: Vec<VReg> },
    AggregateMake { dst: VReg, fields: Vec<VReg> },
    AggregateGet { dst: VReg, agg: VReg, field_idx: u32 },
    InoutWriteBack { param: VReg, val: VReg },
    ReadTlsBase { dst: VReg },
    Nop,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MachTerm {
    Goto(BlockId),
    Branch { cond: VReg, then_bb: BlockId, else_bb: BlockId },
    Return(Option<(VReg, RegClass)>),
    Trap(&'static str),
}

#[derive(Debug, Clone)]
pub struct MachBlock {
    pub id: BlockId,
    pub insts: Vec<MachInst>,
    pub term: MachTerm,
}

#[derive(Debug, Clone)]
pub struct MachFn {
    pub name: String,
    pub export_sym: String,
    pub params: Vec<(VReg, RegClass, Option<VReg>)>,
    pub ret_class: Option<RegClass>,
    pub vreg_classes: Vec<RegClass>,
    pub blocks: Vec<MachBlock>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct MachModule {
    pub name: String,
    pub rodata: Vec<Vec<u8>>,
    pub funcs: Vec<MachFn>,
    pub main_fn: Option<String>,
}

pub fn mir_type_class(ty: &MirType) -> RegClass {
    match ty {
        MirType::Prim(PrimType::F32 | PrimType::F64) => RegClass::Fp,
        MirType::Simd(_) => RegClass::Vec128,
        _ => RegClass::Gpr,
    }
}

pub fn lower_mir_to_mach(module: &MirModule) -> Result<MachModule, String> {
    let mut funcs = Vec::with_capacity(module.funcs.len());
    let mut main_fn = None;
    for f in &module.funcs {
        if f.name == "main" {
            main_fn = Some(f.name.clone());
        }
        funcs.push(lower_fn_to_mach(f)?);
    }
    Ok(MachModule {
        name: module.name.clone(),
        rodata: module.rodata.clone(),
        funcs,
        main_fn,
    })
}

fn lower_fn_to_mach(f: &MirFn) -> Result<MachFn, String> {
    let vreg_classes: Vec<RegClass> = f.vreg_types.iter().map(mir_type_class).collect();
    let mut params = Vec::with_capacity(f.params.len());
    for p in &f.params {
        params.push((p.vreg, mir_type_class(&p.ty), p.len_vreg));
    }
    let ret_class = if f.ret_ty == MirType::Prim(PrimType::Void) {
        None
    } else {
        Some(mir_type_class(&f.ret_ty))
    };

    let mut blocks = Vec::with_capacity(f.blocks.len());
    for b in &f.blocks {
        let mut insts = Vec::with_capacity(b.insts.len());
        for inst in &b.insts {
            insts.push(lower_inst(inst));
        }
        let term = match &b.term {
            MirTerm::Goto(t) => MachTerm::Goto(*t),
            MirTerm::Branch { cond, then_bb, else_bb } => MachTerm::Branch {
                cond: *cond,
                then_bb: *then_bb,
                else_bb: *else_bb,
            },
            MirTerm::Return(None) => MachTerm::Return(None),
            MirTerm::Return(Some(v)) => {
                let cls = vreg_classes.get(*v as usize).copied().unwrap_or(RegClass::Gpr);
                MachTerm::Return(Some((*v, cls)))
            }
            MirTerm::Trap(msg) => MachTerm::Trap(*msg),
        };
        blocks.push(MachBlock { id: b.id, insts, term });
    }

    Ok(MachFn {
        name: f.name.clone(),
        export_sym: f.export_sym.clone().unwrap_or_else(|| f.name.clone()),
        params,
        ret_class,
        vreg_classes,
        blocks,
        line: f.span.line.max(1),
    })
}

fn lower_inst(inst: &MirInst) -> MachInst {
    match inst {
        MirInst::ConstInt { dst, val, .. } => MachInst::ConstI64 { dst: *dst, val: *val },
        MirInst::ConstFloat { dst, ty, bits } => {
            if *ty == PrimType::F32 {
                MachInst::ConstF32 { dst: *dst, bits: *bits as u32 }
            } else {
                MachInst::ConstF64 { dst: *dst, bits: *bits }
            }
        }
        MirInst::ConstBool { dst, val } => MachInst::ConstI64 {
            dst: *dst,
            val: if *val { 1 } else { 0 },
        },
        MirInst::Copy { dst, src, ty } => MachInst::Mov {
            dst: *dst,
            src: *src,
            class: mir_type_class(ty),
        },
        MirInst::Unary { dst, op, src, ty } => match op {
            UnaryOp::Neg => MachInst::Neg {
                dst: *dst,
                src: *src,
                is_float: ty.is_float(),
                is_f64: *ty == PrimType::F64,
            },
            UnaryOp::Not => MachInst::BoolNot { dst: *dst, src: *src },
            UnaryOp::BitNot => MachInst::BitNot { dst: *dst, src: *src },
        },
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => lower_binop(*dst, *op, *lhs, *rhs, *ty),
        MirInst::Cast { dst, src, from, to } => MachInst::Cast {
            dst: *dst,
            src: *src,
            from: *from,
            to: *to,
        },
        MirInst::SliceLen { dst, slice } => MachInst::SliceLen { dst: *dst, slice: *slice },
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => MachInst::RodataAddr {
            dst: *dst,
            len_dst: *len_dst,
            rodata_id: *rodata_id,
            len: *len,
        },
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, .. } => MachInst::SubSlice {
            dst: *dst,
            len_dst: *len_dst,
            base: *base,
            lo: *lo,
            hi: *hi,
            elem_bytes: elem.byte_size().max(1),
        },
        MirInst::Load { dst, base, index, elem, col, .. } => MachInst::Load {
            dst: *dst,
            base: *base,
            index: *index,
            width: MemWidth::from_prim(*elem),
            col: *col,
            is_fp: elem.is_float(),
        },
        MirInst::Store { base, index, val, elem, col, .. } => MachInst::Store {
            base: *base,
            index: *index,
            val: *val,
            width: MemWidth::from_prim(*elem),
            col: *col,
            is_fp: elem.is_float(),
        },
        MirInst::SimdBroadcast { dst, scalar, ty } => MachInst::SimdBroadcast {
            dst: *dst,
            scalar: *scalar,
            ty: *ty,
        },
        MirInst::SimdLoad { dst, base, index, col, ty, .. } => MachInst::SimdLoad {
            dst: *dst,
            base: *base,
            index: *index,
            col: *col,
            ty: *ty,
        },
        MirInst::SimdStore { base, index, val, col, ty, .. } => MachInst::SimdStore {
            base: *base,
            index: *index,
            val: *val,
            col: *col,
            ty: *ty,
        },
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => MachInst::SimdBin {
            dst: *dst,
            op: *op,
            lhs: *lhs,
            rhs: *rhs,
            ty: *ty,
        },
        MirInst::SimdFma { dst, a, b, c, ty } => MachInst::SimdFma {
            dst: *dst,
            a: *a,
            b: *b,
            c: *c,
            ty: *ty,
        },
        MirInst::SimdUnary { dst, op, src, ty } => MachInst::SimdUnary {
            dst: *dst,
            op: *op,
            src: *src,
            ty: *ty,
        },
        MirInst::SimdReduce { dst, op, src, ty } => MachInst::SimdReduce {
            dst: *dst,
            op: *op,
            src: *src,
            ty: *ty,
        },
        MirInst::SimdSelect { dst, mask, a, b, ty } => MachInst::SimdSelect {
            dst: *dst,
            mask: *mask,
            a: *a,
            b: *b,
            ty: *ty,
        },
        MirInst::Crc32c { dst, acc, val, is_u64 } => MachInst::Crc32c {
            dst: *dst,
            acc: *acc,
            val: *val,
            is_u64: *is_u64,
        },
        MirInst::ArenaInit { dst, cap_bytes, .. } => MachInst::ArenaInit {
            dst: *dst,
            cap_bytes: *cap_bytes,
        },
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => MachInst::ArenaAlloc {
            dst: *dst,
            arena: *arena,
            count: *len,
            stride: elem.byte_size().max(1),
        },
        MirInst::ArenaAllocTable { dst, arena, len, col_count, .. } => MachInst::ArenaAlloc {
            dst: *dst,
            arena: *arena,
            count: *len,
            stride: (*col_count).max(1) * 8,
        },
        MirInst::ArenaReset { arena, .. } => MachInst::ArenaReset { arena: *arena },
        MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } => MachInst::Call {
            dst: *dst,
            callee: callee.clone(),
            args: args.clone(),
            ret_class: if *ret_ty == MirType::Prim(PrimType::Void) {
                None
            } else {
                Some(mir_type_class(ret_ty))
            },
            is_extern: *is_extern,
        },
        MirInst::OsCall { dst, op, args, .. } => MachInst::OsCall {
            dst: *dst,
            op: *op,
            args: args.clone(),
        },
        MirInst::AggregateMake { dst, fields, .. } => MachInst::AggregateMake {
            dst: *dst,
            fields: fields.clone(),
        },
        MirInst::AggregateGet { dst, agg, field_idx, .. } => MachInst::AggregateGet {
            dst: *dst,
            agg: *agg,
            field_idx: *field_idx,
        },
        MirInst::InoutWriteBack { param, val, .. } => MachInst::InoutWriteBack {
            param: *param,
            val: *val,
        },
        MirInst::DisjointCheck { .. }
        | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => MachInst::Nop,
    }
}

fn lower_binop(dst: VReg, op: BinOp, lhs: VReg, rhs: VReg, ty: PrimType) -> MachInst {
    let is_f64 = ty == PrimType::F64;
    if ty.is_float() {
        return match op {
            BinOp::Add | BinOp::AddWrap => MachInst::FpBin { dst, op: MachFpBinOp::Add, lhs, rhs, is_f64 },
            BinOp::Sub | BinOp::SubWrap => MachInst::FpBin { dst, op: MachFpBinOp::Sub, lhs, rhs, is_f64 },
            BinOp::Mul | BinOp::MulWrap => MachInst::FpBin { dst, op: MachFpBinOp::Mul, lhs, rhs, is_f64 },
            BinOp::Div => MachInst::FpBin { dst, op: MachFpBinOp::Div, lhs, rhs, is_f64 },
            BinOp::Eq => MachInst::Cmp { dst, op: MachCmpOp::FEq, lhs, rhs, is_f64 },
            BinOp::Ne => MachInst::Cmp { dst, op: MachCmpOp::FNe, lhs, rhs, is_f64 },
            BinOp::Lt => MachInst::Cmp { dst, op: MachCmpOp::FLt, lhs, rhs, is_f64 },
            BinOp::Le => MachInst::Cmp { dst, op: MachCmpOp::FLe, lhs, rhs, is_f64 },
            BinOp::Gt => MachInst::Cmp { dst, op: MachCmpOp::FGt, lhs, rhs, is_f64 },
            BinOp::Ge => MachInst::Cmp { dst, op: MachCmpOp::FGe, lhs, rhs, is_f64 },
            _ => MachInst::Nop,
        };
    }

    let signed = ty.is_signed();
    let is_32 = matches!(ty, PrimType::I32 | PrimType::U32);
    match op {
        BinOp::Add | BinOp::AddWrap => MachInst::Alu { dst, op: MachAluOp::Add, lhs, rhs, is_32 },
        BinOp::Sub | BinOp::SubWrap => MachInst::Alu { dst, op: MachAluOp::Sub, lhs, rhs, is_32 },
        BinOp::Mul | BinOp::MulWrap => MachInst::Alu { dst, op: MachAluOp::Mul, lhs, rhs, is_32 },
        BinOp::Div => MachInst::Alu {
            dst,
            op: if signed { MachAluOp::SDiv } else { MachAluOp::UDiv },
            lhs,
            rhs,
            is_32,
        },
        BinOp::Rem => MachInst::Alu {
            dst,
            op: if signed { MachAluOp::SRem } else { MachAluOp::URem },
            lhs,
            rhs,
            is_32,
        },
        BinOp::BitAnd | BinOp::And => MachInst::Alu { dst, op: MachAluOp::And, lhs, rhs, is_32 },
        BinOp::BitOr | BinOp::Or => MachInst::Alu { dst, op: MachAluOp::Or, lhs, rhs, is_32 },
        BinOp::BitXor => MachInst::Alu { dst, op: MachAluOp::Xor, lhs, rhs, is_32 },
        BinOp::Shl => MachInst::Alu { dst, op: MachAluOp::Shl, lhs, rhs, is_32 },
        BinOp::Shr => MachInst::Alu {
            dst,
            op: if signed { MachAluOp::AShr } else { MachAluOp::LShr },
            lhs,
            rhs,
            is_32,
        },
        BinOp::Eq => MachInst::Cmp { dst, op: MachCmpOp::Eq, lhs, rhs, is_f64: false },
        BinOp::Ne => MachInst::Cmp { dst, op: MachCmpOp::Ne, lhs, rhs, is_f64: false },
        BinOp::Lt => MachInst::Cmp {
            dst,
            op: if signed { MachCmpOp::SLt } else { MachCmpOp::ULt },
            lhs,
            rhs,
            is_f64: false,
        },
        BinOp::Le => MachInst::Cmp {
            dst,
            op: if signed { MachCmpOp::SLe } else { MachCmpOp::ULe },
            lhs,
            rhs,
            is_f64: false,
        },
        BinOp::Gt => MachInst::Cmp {
            dst,
            op: if signed { MachCmpOp::SGt } else { MachCmpOp::UGt },
            lhs,
            rhs,
            is_f64: false,
        },
        BinOp::Ge => MachInst::Cmp {
            dst,
            op: if signed { MachCmpOp::SGe } else { MachCmpOp::UGe },
            lhs,
            rhs,
            is_f64: false,
        },
    }
}

pub fn mach_inst_defs(inst: &MachInst, mut f: impl FnMut(VReg)) {
    match inst {
        MachInst::ConstI64 { dst, .. }
        | MachInst::ConstF32 { dst, .. }
        | MachInst::ConstF64 { dst, .. }
        | MachInst::Mov { dst, .. }
        | MachInst::Alu { dst, .. }
        | MachInst::Neg { dst, .. }
        | MachInst::BitNot { dst, .. }
        | MachInst::BoolNot { dst, .. }
        | MachInst::Cmp { dst, .. }
        | MachInst::FpBin { dst, .. }
        | MachInst::Cast { dst, .. }
        | MachInst::Load { dst, .. }
        | MachInst::SliceLen { dst, .. }
        | MachInst::SimdBroadcast { dst, .. }
        | MachInst::SimdLoad { dst, .. }
        | MachInst::SimdBin { dst, .. }
        | MachInst::SimdFma { dst, .. }
        | MachInst::SimdUnary { dst, .. }
        | MachInst::SimdReduce { dst, .. }
        | MachInst::SimdSelect { dst, .. }
        | MachInst::Crc32c { dst, .. }
        | MachInst::ArenaInit { dst, .. }
        | MachInst::ArenaAlloc { dst, .. }
        | MachInst::AggregateMake { dst, .. }
        | MachInst::AggregateGet { dst, .. }
        | MachInst::ReadTlsBase { dst } => f(*dst),
        MachInst::RodataAddr { dst, len_dst, .. } | MachInst::SubSlice { dst, len_dst, .. } => {
            f(*dst);
            f(*len_dst);
        }
        MachInst::Call { dst, .. } | MachInst::OsCall { dst, .. } => {
            if let Some(d) = *dst {
                f(d);
            }
        }
        MachInst::Store { .. }
        | MachInst::SimdStore { .. }
        | MachInst::ArenaReset { .. }
        | MachInst::InoutWriteBack { .. }
        | MachInst::Nop => {}
    }
}

pub fn mach_inst_uses(inst: &MachInst, mut f: impl FnMut(VReg)) {
    match inst {
        MachInst::ConstI64 { .. }
        | MachInst::ConstF32 { .. }
        | MachInst::ConstF64 { .. }
        | MachInst::RodataAddr { .. }
        | MachInst::ReadTlsBase { .. }
        | MachInst::Nop => {}
        MachInst::Mov { src, .. }
        | MachInst::Neg { src, .. }
        | MachInst::BitNot { src, .. }
        | MachInst::BoolNot { src, .. }
        | MachInst::Cast { src, .. }
        | MachInst::SliceLen { slice: src, .. }
        | MachInst::SimdBroadcast { scalar: src, .. }
        | MachInst::SimdUnary { src, .. }
        | MachInst::SimdReduce { src, .. }
        | MachInst::ArenaInit { cap_bytes: src, .. }
        | MachInst::ArenaReset { arena: src }
        | MachInst::AggregateGet { agg: src, .. } => f(*src),
        MachInst::Alu { lhs, rhs, .. }
        | MachInst::Cmp { lhs, rhs, .. }
        | MachInst::FpBin { lhs, rhs, .. }
        | MachInst::Load { base: lhs, index: rhs, .. }
        | MachInst::SimdLoad { base: lhs, index: rhs, .. }
        | MachInst::SimdBin { lhs, rhs, .. }
        | MachInst::Crc32c { acc: lhs, val: rhs, .. }
        | MachInst::ArenaAlloc { arena: lhs, count: rhs, .. }
        | MachInst::InoutWriteBack { param: lhs, val: rhs } => {
            f(*lhs);
            f(*rhs);
        }
        MachInst::Store { base, index, val, .. } | MachInst::SimdStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MachInst::SubSlice { base, lo, hi, .. } => {
            f(*base);
            f(*lo);
            f(*hi);
        }
        MachInst::SimdFma { a, b, c, .. } => {
            f(*a);
            f(*b);
            f(*c);
        }
        MachInst::SimdSelect { mask, a, b, .. } => {
            f(*mask);
            f(*a);
            f(*b);
        }
        MachInst::Call { args, .. } | MachInst::OsCall { args, .. } => {
            for &a in args {
                f(a);
            }
        }
        MachInst::AggregateMake { fields, .. } => {
            for &fld in fields {
                f(fld);
            }
        }
    }
}
