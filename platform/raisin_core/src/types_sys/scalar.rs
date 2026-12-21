// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Complete systems scalar types (`i8`, `i16`, `u16`, `i128`, `u128`, `isize`, `usize`),
//! bit-exact value semantics, and strict operator legality checks (RSN-Z-002).

use crate::ast::{BinOp, UnaryOp};
use crate::diag::{Diagnostic, Span};
use crate::mir::PrimType;

/// Complete systems scalar primitive set extending Raisin v0.3 `PrimType`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SysScalar {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    I128,
    U128,
    ISize,
    USize,
    F32,
    F64,
    Bool,
    Void,
}

impl SysScalar {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "i8" => Some(Self::I8),
            "u8" => Some(Self::U8),
            "i16" => Some(Self::I16),
            "u16" => Some(Self::U16),
            "i32" => Some(Self::I32),
            "u32" => Some(Self::U32),
            "i64" => Some(Self::I64),
            "u64" => Some(Self::U64),
            "i128" => Some(Self::I128),
            "u128" => Some(Self::U128),
            "isize" => Some(Self::ISize),
            "usize" => Some(Self::USize),
            "f32" => Some(Self::F32),
            "f64" => Some(Self::F64),
            "bool" => Some(Self::Bool),
            "void" => Some(Self::Void),
            _ => None,
        }
    }

    pub fn canonical_name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::I16 => "i16",
            Self::U16 => "u16",
            Self::I32 => "i32",
            Self::U32 => "u32",
            Self::I64 => "i64",
            Self::U64 => "u64",
            Self::I128 => "i128",
            Self::U128 => "u128",
            Self::ISize => "isize",
            Self::USize => "usize",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Bool => "bool",
            Self::Void => "void",
        }
    }

    pub fn from_core_prim(p: PrimType) -> Self {
        match p {
            PrimType::I8 => Self::I8,
            PrimType::U8 => Self::U8,
            PrimType::I16 => Self::I16,
            PrimType::U16 => Self::U16,
            PrimType::I32 => Self::I32,
            PrimType::U32 => Self::U32,
            PrimType::I64 => Self::I64,
            PrimType::U64 => Self::U64,
            PrimType::F32 => Self::F32,
            PrimType::F64 => Self::F64,
            PrimType::Bool => Self::Bool,
            PrimType::Void => Self::Void,
        }
    }

    pub fn to_core_prim(self) -> Option<PrimType> {
        match self {
            Self::I8 => Some(PrimType::I8),
            Self::U8 => Some(PrimType::U8),
            Self::I16 => Some(PrimType::I16),
            Self::U16 => Some(PrimType::U16),
            Self::I32 => Some(PrimType::I32),
            Self::U32 => Some(PrimType::U32),
            Self::I64 | Self::ISize => Some(PrimType::I64),
            Self::U64 | Self::USize => Some(PrimType::U64),
            Self::F32 => Some(PrimType::F32),
            Self::F64 => Some(PrimType::F64),
            Self::Bool => Some(PrimType::Bool),
            Self::Void => Some(PrimType::Void),
            Self::I128 | Self::U128 => None,
        }
    }

    /// Byte size on 64-bit LP64 Linux ABIs (x86-64 SysV, AArch64 AAPCS64, RV64 psABI).
    pub const fn byte_size(self) -> u64 {
        match self {
            Self::Void => 0,
            Self::I8 | Self::U8 | Self::Bool => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::ISize | Self::USize | Self::F64 => 8,
            Self::I128 | Self::U128 => 16,
        }
    }

    pub const fn bit_width(self) -> u32 {
        (self.byte_size() * 8) as u32
    }

    /// Natural ABI alignment on LP64 Linux targets (`i128`/`u128` = 16 bytes).
    pub const fn natural_align(self) -> u64 {
        match self {
            Self::Void => 1,
            other => other.byte_size(),
        }
    }

    pub const fn is_int(self) -> bool {
        matches!(
            self,
            Self::I8
                | Self::U8
                | Self::I16
                | Self::U16
                | Self::I32
                | Self::U32
                | Self::I64
                | Self::U64
                | Self::I128
                | Self::U128
                | Self::ISize
                | Self::USize
        )
    }

    pub const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128 | Self::ISize
        )
    }

    pub const fn is_unsigned(self) -> bool {
        self.is_int() && !self.is_signed()
    }

    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    pub const fn min_signed(self) -> Option<i128> {
        match self {
            Self::I8 => Some(i8::MIN as i128),
            Self::I16 => Some(i16::MIN as i128),
            Self::I32 => Some(i32::MIN as i128),
            Self::I64 | Self::ISize => Some(i64::MIN as i128),
            Self::I128 => Some(i128::MIN),
            _ => None,
        }
    }

    pub const fn max_signed(self) -> Option<i128> {
        match self {
            Self::I8 => Some(i8::MAX as i128),
            Self::I16 => Some(i16::MAX as i128),
            Self::I32 => Some(i32::MAX as i128),
            Self::I64 | Self::ISize => Some(i64::MAX as i128),
            Self::I128 => Some(i128::MAX),
            _ => None,
        }
    }

    pub const fn max_unsigned(self) -> Option<u128> {
        match self {
            Self::U8 => Some(u8::MAX as u128),
            Self::U16 => Some(u16::MAX as u128),
            Self::U32 => Some(u32::MAX as u128),
            Self::U64 | Self::USize => Some(u64::MAX as u128),
            Self::U128 => Some(u128::MAX),
            _ => None,
        }
    }
}

/// Bit-exact systems runtime value for `RefEval` differential testing.
#[derive(Debug, Clone, PartialEq)]
pub enum SysVal {
    I8(i8),
    U8(u8),
    I16(i16),
    U16(u16),
    I32(i32),
    U32(u32),
    I64(i64),
    U64(u64),
    I128(i128),
    U128(u128),
    F32(f32),
    F64(f64),
    Bool(bool),
    Void,
    RawPtr(u64),
    MmioPtr { addr: u64, align: u32 },
    Array(Vec<SysVal>),
    TaggedUnion { tag: u64, bytes: Vec<u8> },
}

impl SysVal {
    pub fn scalar_ty(&self) -> Option<SysScalar> {
        match self {
            Self::I8(_) => Some(SysScalar::I8),
            Self::U8(_) => Some(SysScalar::U8),
            Self::I16(_) => Some(SysScalar::I16),
            Self::U16(_) => Some(SysScalar::U16),
            Self::I32(_) => Some(SysScalar::I32),
            Self::U32(_) => Some(SysScalar::U32),
            Self::I64(_) => Some(SysScalar::I64),
            Self::U64(_) => Some(SysScalar::U64),
            Self::I128(_) => Some(SysScalar::I128),
            Self::U128(_) => Some(SysScalar::U128),
            Self::F32(_) => Some(SysScalar::F32),
            Self::F64(_) => Some(SysScalar::F64),
            Self::Bool(_) => Some(SysScalar::Bool),
            Self::Void => Some(SysScalar::Void),
            _ => None,
        }
    }

    pub fn to_le_bytes(&self) -> Result<Vec<u8>, String> {
        Ok(match self {
            Self::I8(v) => v.to_le_bytes().to_vec(),
            Self::U8(v) => v.to_le_bytes().to_vec(),
            Self::I16(v) => v.to_le_bytes().to_vec(),
            Self::U16(v) => v.to_le_bytes().to_vec(),
            Self::I32(v) => v.to_le_bytes().to_vec(),
            Self::U32(v) => v.to_le_bytes().to_vec(),
            Self::I64(v) => v.to_le_bytes().to_vec(),
            Self::U64(v) => v.to_le_bytes().to_vec(),
            Self::I128(v) => v.to_le_bytes().to_vec(),
            Self::U128(v) => v.to_le_bytes().to_vec(),
            Self::F32(v) => v.to_le_bytes().to_vec(),
            Self::F64(v) => v.to_le_bytes().to_vec(),
            Self::Bool(b) => vec![u8::from(*b)],
            Self::Void => Vec::new(),
            Self::RawPtr(a) => a.to_le_bytes().to_vec(),
            Self::MmioPtr { addr, .. } => addr.to_le_bytes().to_vec(),
            Self::Array(elems) => {
                let mut out = Vec::new();
                for e in elems {
                    out.extend_from_slice(&e.to_le_bytes()?);
                }
                out
            }
            Self::TaggedUnion { bytes, .. } => bytes.clone(),
        })
    }

    pub fn from_le_bytes(ty: SysScalar, bytes: &[u8]) -> Result<Self, String> {
        let need = ty.byte_size() as usize;
        if bytes.len() < need {
            return Err(format!(
                "short read for {}: need {} bytes, got {}",
                ty.canonical_name(),
                need,
                bytes.len()
            ));
        }
        Ok(match ty {
            SysScalar::I8 => Self::I8(i8::from_le_bytes([bytes[0]])),
            SysScalar::U8 => Self::U8(bytes[0]),
            SysScalar::I16 => Self::I16(i16::from_le_bytes(bytes[0..2].try_into().unwrap())),
            SysScalar::U16 => Self::U16(u16::from_le_bytes(bytes[0..2].try_into().unwrap())),
            SysScalar::I32 => Self::I32(i32::from_le_bytes(bytes[0..4].try_into().unwrap())),
            SysScalar::U32 => Self::U32(u32::from_le_bytes(bytes[0..4].try_into().unwrap())),
            SysScalar::I64 | SysScalar::ISize => {
                Self::I64(i64::from_le_bytes(bytes[0..8].try_into().unwrap()))
            }
            SysScalar::U64 | SysScalar::USize => {
                Self::U64(u64::from_le_bytes(bytes[0..8].try_into().unwrap()))
            }
            SysScalar::I128 => Self::I128(i128::from_le_bytes(bytes[0..16].try_into().unwrap())),
            SysScalar::U128 => Self::U128(u128::from_le_bytes(bytes[0..16].try_into().unwrap())),
            SysScalar::F32 => Self::F32(f32::from_le_bytes(bytes[0..4].try_into().unwrap())),
            SysScalar::F64 => Self::F64(f64::from_le_bytes(bytes[0..8].try_into().unwrap())),
            SysScalar::Bool => Self::Bool(bytes[0] != 0),
            SysScalar::Void => Self::Void,
        })
    }

    pub fn as_i128(&self) -> Option<i128> {
        match *self {
            Self::I8(v) => Some(v as i128),
            Self::I16(v) => Some(v as i128),
            Self::I32(v) => Some(v as i128),
            Self::I64(v) => Some(v as i128),
            Self::I128(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_u128(&self) -> Option<u128> {
        match *self {
            Self::U8(v) => Some(v as u128),
            Self::U16(v) => Some(v as u128),
            Self::U32(v) => Some(v as u128),
            Self::U64(v) => Some(v as u128),
            Self::U128(v) => Some(v),
            _ => None,
        }
    }
}

/// Strict operator type legality check extending P0-04 to `i8..u128`.
pub fn check_scalar_binop(
    op: BinOp,
    lhs: SysScalar,
    rhs: SysScalar,
    span: Span,
) -> Result<SysScalar, Diagnostic> {
    if lhs != rhs {
        return Err(Diagnostic::err(
            "E_SYS_TYPE_MISMATCH",
            format!(
                "binary op {:?} requires identical scalar types, got '{}' and '{}' (no implicit narrowing/sign conversion)",
                op,
                lhs.canonical_name(),
                rhs.canonical_name()
            ),
            span,
        ));
    }
    match op {
        BinOp::And | BinOp::Or => {
            if lhs != SysScalar::Bool {
                return Err(Diagnostic::err(
                    "E_OP_BOOL_ONLY",
                    format!("logical {:?} requires bool, got {}", op, lhs.canonical_name()),
                    span,
                ));
            }
            Ok(SysScalar::Bool)
        }
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
            if !lhs.is_int() {
                return Err(Diagnostic::err(
                    "E_OP_INT_ONLY",
                    format!("bitwise {:?} requires integer type, got {}", op, lhs.canonical_name()),
                    span,
                ));
            }
            Ok(lhs)
        }
        BinOp::AddWrap | BinOp::SubWrap | BinOp::MulWrap => {
            if !lhs.is_int() {
                return Err(Diagnostic::err(
                    "E_OP_INT_ONLY",
                    format!("wrapping {:?} requires integer type, got {}", op, lhs.canonical_name()),
                    span,
                ));
            }
            Ok(lhs)
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
            if !lhs.is_int() && !lhs.is_float() {
                return Err(Diagnostic::err(
                    "E_OP_NUMERIC_ONLY",
                    format!("arithmetic {:?} requires numeric type, got {}", op, lhs.canonical_name()),
                    span,
                ));
            }
            if op == BinOp::Rem && lhs.is_float() {
                return Err(Diagnostic::err(
                    "E_OP_INT_ONLY",
                    format!("remainder requires integer type, got {}", lhs.canonical_name()),
                    span,
                ));
            }
            Ok(lhs)
        }
        BinOp::Eq | BinOp::Ne => {
            if lhs == SysScalar::Void {
                return Err(Diagnostic::err("E_OP_VOID", "cannot compare void", span));
            }
            Ok(SysScalar::Bool)
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if !lhs.is_int() && !lhs.is_float() {
                return Err(Diagnostic::err(
                    "E_OP_ORDERED_ONLY",
                    format!("comparison {:?} requires ordered numeric type, got {}", op, lhs.canonical_name()),
                    span,
                ));
            }
            Ok(SysScalar::Bool)
        }
    }
}

/// Strict implicit assignment check: never allows silent narrowing or sign flip.
pub fn check_implicit_assign(
    expected: SysScalar,
    actual: SysScalar,
    span: Span,
) -> Result<(), Diagnostic> {
    if expected == actual {
        return Ok(());
    }
    Err(Diagnostic::err(
        "E_NO_IMPLICIT_COERCION",
        format!(
            "cannot implicitly convert '{}' to '{}' (use explicit `as {}`)",
            actual.canonical_name(),
            expected.canonical_name(),
            expected.canonical_name()
        ),
        span,
    ))
}

fn wrap_signed(ty: SysScalar, v: i128) -> SysVal {
    match ty {
        SysScalar::I8 => SysVal::I8(v as i8),
        SysScalar::I16 => SysVal::I16(v as i16),
        SysScalar::I32 => SysVal::I32(v as i32),
        SysScalar::I64 | SysScalar::ISize => SysVal::I64(v as i64),
        SysScalar::I128 => SysVal::I128(v),
        _ => SysVal::Void,
    }
}

fn wrap_unsigned(ty: SysScalar, v: u128) -> SysVal {
    match ty {
        SysScalar::U8 => SysVal::U8(v as u8),
        SysScalar::U16 => SysVal::U16(v as u16),
        SysScalar::U32 => SysVal::U32(v as u32),
        SysScalar::U64 | SysScalar::USize => SysVal::U64(v as u64),
        SysScalar::U128 => SysVal::U128(v),
        _ => SysVal::Void,
    }
}

fn checked_signed(ty: SysScalar, v: i128) -> Result<SysVal, String> {
    let lo = ty.min_signed().ok_or("not signed")?;
    let hi = ty.max_signed().ok_or("not signed")?;
    if v < lo || v > hi {
        return Err(format!("TRAP_OVERFLOW: signed {} out of [{}, {}]", ty.canonical_name(), lo, hi));
    }
    Ok(wrap_signed(ty, v))
}

fn checked_unsigned(ty: SysScalar, v: u128) -> Result<SysVal, String> {
    let hi = ty.max_unsigned().ok_or("not unsigned")?;
    if v > hi {
        return Err(format!("TRAP_OVERFLOW: unsigned {} out of [0, {}]", ty.canonical_name(), hi));
    }
    Ok(wrap_unsigned(ty, v))
}

/// Bit-exact evaluator for all systems scalar binary operations including `i8/i16/u16/i128/u128`.
pub fn eval_scalar_binop(op: BinOp, lhs: &SysVal, rhs: &SysVal) -> Result<SysVal, String> {
    let ty = lhs.scalar_ty().ok_or("lhs is not scalar")?;
    let rty = rhs.scalar_ty().ok_or("rhs is not scalar")?;
    if ty != rty {
        return Err(format!("type mismatch: {:?} vs {:?}", ty, rty));
    }
    if ty.is_signed() {
        let a = lhs.as_i128().unwrap();
        let b = rhs.as_i128().unwrap();
        let bits = ty.bit_width();
        return match op {
            BinOp::Add => a.checked_add(b).ok_or_else(|| "TRAP_OVERFLOW: i128 add".to_string()).and_then(|v| checked_signed(ty, v)),
            BinOp::Sub => a.checked_sub(b).ok_or_else(|| "TRAP_OVERFLOW: i128 sub".to_string()).and_then(|v| checked_signed(ty, v)),
            BinOp::Mul => a.checked_mul(b).ok_or_else(|| "TRAP_OVERFLOW: i128 mul".to_string()).and_then(|v| checked_signed(ty, v)),
            BinOp::Div => {
                if b == 0 {
                    return Err("TRAP_DIV_ZERO".to_string());
                }
                if Some(a) == ty.min_signed() && b == -1 {
                    return Err("TRAP_OVERFLOW: MIN / -1".to_string());
                }
                checked_signed(ty, a / b)
            }
            BinOp::Rem => {
                if b == 0 {
                    return Err("TRAP_DIV_ZERO".to_string());
                }
                if Some(a) == ty.min_signed() && b == -1 {
                    return Err("TRAP_OVERFLOW: MIN % -1".to_string());
                }
                checked_signed(ty, a % b)
            }
            BinOp::AddWrap => Ok(wrap_signed(ty, a.wrapping_add(b))),
            BinOp::SubWrap => Ok(wrap_signed(ty, a.wrapping_sub(b))),
            BinOp::MulWrap => Ok(wrap_signed(ty, a.wrapping_mul(b))),
            BinOp::BitAnd => Ok(wrap_signed(ty, a & b)),
            BinOp::BitOr => Ok(wrap_signed(ty, a | b)),
            BinOp::BitXor => Ok(wrap_signed(ty, a ^ b)),
            BinOp::Shl => {
                if b < 0 || (b as u32) >= bits {
                    return Err(format!("TRAP_SHIFT_OOB: shift {} >= {}", b, bits));
                }
                Ok(wrap_signed(ty, a.wrapping_shl(b as u32)))
            }
            BinOp::Shr => {
                if b < 0 || (b as u32) >= bits {
                    return Err(format!("TRAP_SHIFT_OOB: shift {} >= {}", b, bits));
                }
                Ok(wrap_signed(ty, a.wrapping_shr(b as u32)))
            }
            BinOp::Eq => Ok(SysVal::Bool(a == b)),
            BinOp::Ne => Ok(SysVal::Bool(a != b)),
            BinOp::Lt => Ok(SysVal::Bool(a < b)),
            BinOp::Le => Ok(SysVal::Bool(a <= b)),
            BinOp::Gt => Ok(SysVal::Bool(a > b)),
            BinOp::Ge => Ok(SysVal::Bool(a >= b)),
            _ => Err(format!("invalid signed op {:?}", op)),
        };
    }
    if ty.is_unsigned() {
        let a = lhs.as_u128().unwrap();
        let b = rhs.as_u128().unwrap();
        let bits = ty.bit_width();
        return match op {
            BinOp::Add => a.checked_add(b).ok_or_else(|| "TRAP_OVERFLOW: u128 add".to_string()).and_then(|v| checked_unsigned(ty, v)),
            BinOp::Sub => a.checked_sub(b).ok_or_else(|| "TRAP_UNDERFLOW: unsigned sub".to_string()).and_then(|v| checked_unsigned(ty, v)),
            BinOp::Mul => a.checked_mul(b).ok_or_else(|| "TRAP_OVERFLOW: u128 mul".to_string()).and_then(|v| checked_unsigned(ty, v)),
            BinOp::Div => {
                if b == 0 {
                    return Err("TRAP_DIV_ZERO".to_string());
                }
                checked_unsigned(ty, a / b)
            }
            BinOp::Rem => {
                if b == 0 {
                    return Err("TRAP_DIV_ZERO".to_string());
                }
                checked_unsigned(ty, a % b)
            }
            BinOp::AddWrap => Ok(wrap_unsigned(ty, a.wrapping_add(b))),
            BinOp::SubWrap => Ok(wrap_unsigned(ty, a.wrapping_sub(b))),
            BinOp::MulWrap => Ok(wrap_unsigned(ty, a.wrapping_mul(b))),
            BinOp::BitAnd => Ok(wrap_unsigned(ty, a & b)),
            BinOp::BitOr => Ok(wrap_unsigned(ty, a | b)),
            BinOp::BitXor => Ok(wrap_unsigned(ty, a ^ b)),
            BinOp::Shl => {
                if b >= bits as u128 {
                    return Err(format!("TRAP_SHIFT_OOB: shift {} >= {}", b, bits));
                }
                Ok(wrap_unsigned(ty, a.wrapping_shl(b as u32)))
            }
            BinOp::Shr => {
                if b >= bits as u128 {
                    return Err(format!("TRAP_SHIFT_OOB: shift {} >= {}", b, bits));
                }
                Ok(wrap_unsigned(ty, a.wrapping_shr(b as u32)))
            }
            BinOp::Eq => Ok(SysVal::Bool(a == b)),
            BinOp::Ne => Ok(SysVal::Bool(a != b)),
            BinOp::Lt => Ok(SysVal::Bool(a < b)),
            BinOp::Le => Ok(SysVal::Bool(a <= b)),
            BinOp::Gt => Ok(SysVal::Bool(a > b)),
            BinOp::Ge => Ok(SysVal::Bool(a >= b)),
            _ => Err(format!("invalid unsigned op {:?}", op)),
        };
    }
    match (lhs, rhs, op) {
        (SysVal::Bool(a), SysVal::Bool(b), BinOp::And) => Ok(SysVal::Bool(*a && *b)),
        (SysVal::Bool(a), SysVal::Bool(b), BinOp::Or) => Ok(SysVal::Bool(*a || *b)),
        (SysVal::Bool(a), SysVal::Bool(b), BinOp::Eq) => Ok(SysVal::Bool(a == b)),
        (SysVal::Bool(a), SysVal::Bool(b), BinOp::Ne) => Ok(SysVal::Bool(a != b)),
        (SysVal::F32(a), SysVal::F32(b), BinOp::Add) => Ok(SysVal::F32(a + b)),
        (SysVal::F32(a), SysVal::F32(b), BinOp::Sub) => Ok(SysVal::F32(a - b)),
        (SysVal::F32(a), SysVal::F32(b), BinOp::Mul) => Ok(SysVal::F32(a * b)),
        (SysVal::F32(a), SysVal::F32(b), BinOp::Div) => Ok(SysVal::F32(a / b)),
        (SysVal::F64(a), SysVal::F64(b), BinOp::Add) => Ok(SysVal::F64(a + b)),
        (SysVal::F64(a), SysVal::F64(b), BinOp::Sub) => Ok(SysVal::F64(a - b)),
        (SysVal::F64(a), SysVal::F64(b), BinOp::Mul) => Ok(SysVal::F64(a * b)),
        (SysVal::F64(a), SysVal::F64(b), BinOp::Div) => Ok(SysVal::F64(a / b)),
        _ => Err(format!("unsupported scalar op {:?} on {:?}", op, ty)),
    }
}

pub fn eval_scalar_unary(op: UnaryOp, val: &SysVal) -> Result<SysVal, String> {
    match (op, val) {
        (UnaryOp::Not, SysVal::Bool(b)) => Ok(SysVal::Bool(!b)),
        (UnaryOp::Neg, SysVal::I8(v)) => v.checked_neg().map(SysVal::I8).ok_or_else(|| "TRAP_OVERFLOW".to_string()),
        (UnaryOp::Neg, SysVal::I16(v)) => v.checked_neg().map(SysVal::I16).ok_or_else(|| "TRAP_OVERFLOW".to_string()),
        (UnaryOp::Neg, SysVal::I32(v)) => v.checked_neg().map(SysVal::I32).ok_or_else(|| "TRAP_OVERFLOW".to_string()),
        (UnaryOp::Neg, SysVal::I64(v)) => v.checked_neg().map(SysVal::I64).ok_or_else(|| "TRAP_OVERFLOW".to_string()),
        (UnaryOp::Neg, SysVal::I128(v)) => v.checked_neg().map(SysVal::I128).ok_or_else(|| "TRAP_OVERFLOW".to_string()),
        (UnaryOp::BitNot, SysVal::I8(v)) => Ok(SysVal::I8(!v)),
        (UnaryOp::BitNot, SysVal::U8(v)) => Ok(SysVal::U8(!v)),
        (UnaryOp::BitNot, SysVal::I16(v)) => Ok(SysVal::I16(!v)),
        (UnaryOp::BitNot, SysVal::U16(v)) => Ok(SysVal::U16(!v)),
        (UnaryOp::BitNot, SysVal::I32(v)) => Ok(SysVal::I32(!v)),
        (UnaryOp::BitNot, SysVal::U32(v)) => Ok(SysVal::U32(!v)),
        (UnaryOp::BitNot, SysVal::I64(v)) => Ok(SysVal::I64(!v)),
        (UnaryOp::BitNot, SysVal::U64(v)) => Ok(SysVal::U64(!v)),
        (UnaryOp::BitNot, SysVal::I128(v)) => Ok(SysVal::I128(!v)),
        (UnaryOp::BitNot, SysVal::U128(v)) => Ok(SysVal::U128(!v)),
        _ => Err(format!("invalid unary {:?} on {:?}", op, val)),
    }
}

/// Explicit cast across all systems scalars (two-complement bit truncation/sign-extension).
pub fn eval_explicit_cast(val: &SysVal, target: SysScalar) -> Result<SysVal, String> {
    let raw_i128 = match *val {
        SysVal::I8(v) => v as i128,
        SysVal::U8(v) => v as i128,
        SysVal::I16(v) => v as i128,
        SysVal::U16(v) => v as i128,
        SysVal::I32(v) => v as i128,
        SysVal::U32(v) => v as i128,
        SysVal::I64(v) => v as i128,
        SysVal::U64(v) => v as i128,
        SysVal::I128(v) => v,
        SysVal::U128(v) => v as i128,
        SysVal::Bool(b) => i128::from(b),
        SysVal::RawPtr(a) => a as i128,
        SysVal::MmioPtr { addr, .. } => addr as i128,
        SysVal::F32(f) => f as i128,
        SysVal::F64(f) => f as i128,
        _ => return Err(format!("cannot cast {:?} to {:?}", val, target)),
    };
    let raw_u128 = match *val {
        SysVal::U128(v) => v,
        SysVal::U64(v) => v as u128,
        SysVal::U32(v) => v as u128,
        SysVal::U16(v) => v as u128,
        SysVal::U8(v) => v as u128,
        SysVal::RawPtr(a) => a as u128,
        SysVal::MmioPtr { addr, .. } => addr as u128,
        _ => raw_i128 as u128,
    };
    Ok(match target {
        SysScalar::I8 => SysVal::I8(raw_i128 as i8),
        SysScalar::U8 => SysVal::U8(raw_u128 as u8),
        SysScalar::I16 => SysVal::I16(raw_i128 as i16),
        SysScalar::U16 => SysVal::U16(raw_u128 as u16),
        SysScalar::I32 => SysVal::I32(raw_i128 as i32),
        SysScalar::U32 => SysVal::U32(raw_u128 as u32),
        SysScalar::I64 | SysScalar::ISize => SysVal::I64(raw_i128 as i64),
        SysScalar::U64 | SysScalar::USize => SysVal::U64(raw_u128 as u64),
        SysScalar::I128 => SysVal::I128(raw_i128),
        SysScalar::U128 => SysVal::U128(raw_u128),
        SysScalar::F32 => SysVal::F32(raw_i128 as f32),
        SysScalar::F64 => SysVal::F64(raw_i128 as f64),
        SysScalar::Bool => SysVal::Bool(raw_u128 != 0),
        SysScalar::Void => SysVal::Void,
    })
}
