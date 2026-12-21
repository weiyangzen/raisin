// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-overhead `.rsn` systems-type parser (built directly on `raisin_core::lexer`)
//! and `SysMirOp` bit-exact reference evaluator for `i8..u128`, `RawPtr`, `MmioPtr`, `[T; N]`,
//! and tagged C unions (RSN-Z-002).

use crate::ast::{BinOp, EffectKind, UnaryOp};
use crate::diag::{Diagnostic, Span};
use crate::lexer::{lex, Token, TokenKind};
use crate::mir::VReg;
use crate::types_sys::compound::{
    ReprKind, SysFieldDef, SysStructDef, SysTaggedUnionDef, SysType, SysTypeRegistry, SysUnionDef,
    TaggedVariant,
};
use crate::types_sys::ptr_mmio::{
    check_mmio_effect, MmioBarrier, MmioBusModel, MmioPtrType, MmioWidth, PtrMut, RawPtrType,
};
use crate::types_sys::scalar::{
    eval_explicit_cast, eval_scalar_binop, eval_scalar_unary, SysScalar, SysVal,
};
use std::collections::BTreeMap;

/// Parses `.rsn` systems type declarations (`@repr(...)`, `struct`, `union`, `tagged union`)
/// using the native `raisin_core::lexer` and validates all references & Law-1 acyclicity.
pub fn parse_sys_types(src: &str) -> Result<SysTypeRegistry, Vec<Diagnostic>> {
    let toks = lex(src)?;
    let mut p = SysParser {
        src,
        toks: &toks,
        pos: 0,
        reg: SysTypeRegistry::new(),
        errs: Vec::new(),
    };
    p.parse_all();
    if !p.errs.is_empty() {
        return Err(p.errs);
    }
    p.resolve_named_kinds();
    p.reg.validate_all()?;
    Ok(p.reg)
}

struct SysParser<'a> {
    src: &'a str,
    toks: &'a [Token],
    pos: usize,
    reg: SysTypeRegistry,
    errs: Vec<Diagnostic>,
}

impl<'a> SysParser<'a> {
    fn cur(&self) -> Token {
        self.toks[self.pos.min(self.toks.len() - 1)]
    }

    fn kind(&self) -> TokenKind {
        self.cur().kind
    }

    fn text(&self, t: Token) -> &'a str {
        t.slice(self.src)
    }

    fn bump(&mut self) -> Token {
        let t = self.cur();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, k: TokenKind) -> Option<Token> {
        if self.kind() == k {
            Some(self.bump())
        } else {
            let t = self.cur();
            self.errs.push(Diagnostic::err(
                "E_SYS_PARSE",
                format!("expected {:?}, got {:?} ('{}')", k, t.kind, self.text(t)),
                t.span(),
            ));
            None
        }
    }

    fn expect_ident(&mut self) -> Option<(String, Span)> {
        let t = self.cur();
        if matches!(t.kind, TokenKind::Ident | TokenKind::KwArena | TokenKind::KwSimd) {
            self.bump();
            Some((self.text(t).to_string(), t.span()))
        } else {
            self.errs.push(Diagnostic::err(
                "E_SYS_PARSE_IDENT",
                format!("expected identifier, got {:?} ('{}')", t.kind, self.text(t)),
                t.span(),
            ));
            None
        }
    }

    fn parse_u64_lit(&mut self) -> Option<u64> {
        let t = self.expect(TokenKind::IntLit)?;
        let raw = self.text(t).replace('_', "");
        let stripped = raw
            .trim_end_matches("u128")
            .trim_end_matches("i128")
            .trim_end_matches("u64")
            .trim_end_matches("i64")
            .trim_end_matches("u32")
            .trim_end_matches("i32")
            .trim_end_matches("u16")
            .trim_end_matches("i16")
            .trim_end_matches("u8")
            .trim_end_matches("i8")
            .trim_end_matches("usize")
            .trim_end_matches("isize");
        let parsed = if let Some(hex) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
            u64::from_str_radix(hex, 16)
        } else {
            stripped.parse::<u64>()
        };
        match parsed {
            Ok(v) => Some(v),
            Err(_) => {
                self.errs.push(Diagnostic::err(
                    "E_SYS_INT_LIT",
                    format!("invalid integer literal '{}'", self.text(t)),
                    t.span(),
                ));
                None
            }
        }
    }

    fn parse_all(&mut self) {
        while self.kind() != TokenKind::Eof {
            if self.kind() == TokenKind::KwModule {
                self.bump();
                let _ = self.expect_ident();
                let _ = self.expect(TokenKind::Semi);
                continue;
            }
            let repr = self.parse_repr_attrs();
            match self.kind() {
                TokenKind::KwStruct => self.parse_struct(repr),
                TokenKind::Ident => {
                    let word = self.text(self.cur());
                    if word == "union" {
                        self.parse_union(repr);
                    } else if word == "tagged" {
                        self.parse_tagged_union(repr);
                    } else {
                        let t = self.bump();
                        self.errs.push(Diagnostic::err(
                            "E_SYS_TOPLEVEL",
                            format!("unexpected token '{}' at systems type top level", self.text(t)),
                            t.span(),
                        ));
                    }
                }
                TokenKind::Eof => break,
                _ => {
                    let t = self.bump();
                    self.errs.push(Diagnostic::err(
                        "E_SYS_TOPLEVEL",
                        format!("unexpected token {:?} at systems type top level", t.kind),
                        t.span(),
                    ));
                }
            }
        }
    }

    fn parse_repr_attrs(&mut self) -> ReprKind {
        let mut repr = ReprKind::C;
        while self.kind() == TokenKind::At {
            let at = self.bump();
            let Some((attr_name, _)) = self.expect_ident() else { break };
            if attr_name != "repr" {
                if self.kind() == TokenKind::LParen {
                    self.skip_parens();
                }
                continue;
            }
            if self.expect(TokenKind::LParen).is_none() {
                break;
            }
            while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                let Some((arg, sp)) = self.expect_ident() else { break };
                match arg.as_str() {
                    "C" => {
                        if matches!(repr, ReprKind::C) {
                            repr = ReprKind::C;
                        }
                    }
                    "packed" => {
                        let pack_n = if self.kind() == TokenKind::LParen {
                            self.bump();
                            let n = self.parse_u64_lit().unwrap_or(1) as u32;
                            let _ = self.expect(TokenKind::RParen);
                            n
                        } else {
                            1
                        };
                        repr = ReprKind::Packed(pack_n);
                    }
                    "align" => {
                        let _ = self.expect(TokenKind::LParen);
                        let n = self.parse_u64_lit().unwrap_or(1) as u32;
                        let _ = self.expect(TokenKind::RParen);
                        repr = ReprKind::CAlign(n);
                    }
                    "transparent" => repr = ReprKind::Transparent,
                    "target_packed_x86" => repr = ReprKind::TargetPackedX86,
                    other => {
                        self.errs.push(Diagnostic::err(
                            "E_UNKNOWN_REPR",
                            format!("unknown @repr argument '{}'", other),
                            sp,
                        ));
                    }
                }
                if self.kind() == TokenKind::Comma {
                    self.bump();
                } else {
                    break;
                }
            }
            let _ = self.expect(TokenKind::RParen);
            if let Err(d) = repr.validate(at.span()) {
                self.errs.push(d);
            }
        }
        repr
    }

    fn skip_parens(&mut self) {
        let mut depth = 0i32;
        while self.kind() != TokenKind::Eof {
            match self.kind() {
                TokenKind::LParen => {
                    depth += 1;
                    self.bump();
                }
                TokenKind::RParen => {
                    depth -= 1;
                    self.bump();
                    if depth <= 0 {
                        break;
                    }
                }
                _ => {
                    self.bump();
                }
            }
        }
    }

    fn parse_struct(&mut self, repr: ReprKind) {
        let st = self.bump().span();
        let Some((name, _)) = self.expect_ident() else { return };
        if self.expect(TokenKind::LBrace).is_none() {
            return;
        }
        let mut fields = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let Some((fname, fsp)) = self.expect_ident() else { break };
            if self.expect(TokenKind::Colon).is_none() {
                break;
            }
            let Some(ty) = self.parse_type() else { break };
            fields.push(SysFieldDef { name: fname, ty, span: fsp });
            if self.kind() == TokenKind::Comma || self.kind() == TokenKind::Semi {
                self.bump();
            } else {
                break;
            }
        }
        let _ = self.expect(TokenKind::RBrace);
        if let Err(d) = self.reg.register_struct(SysStructDef {
            name,
            repr,
            fields,
            span: st,
        }) {
            self.errs.push(d);
        }
    }

    fn parse_union(&mut self, repr: ReprKind) {
        let st = self.bump().span();
        let Some((name, _)) = self.expect_ident() else { return };
        if self.expect(TokenKind::LBrace).is_none() {
            return;
        }
        let mut fields = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let Some((fname, fsp)) = self.expect_ident() else { break };
            if self.expect(TokenKind::Colon).is_none() {
                break;
            }
            let Some(ty) = self.parse_type() else { break };
            fields.push(SysFieldDef { name: fname, ty, span: fsp });
            if self.kind() == TokenKind::Comma || self.kind() == TokenKind::Semi {
                self.bump();
            } else {
                break;
            }
        }
        let _ = self.expect(TokenKind::RBrace);
        if let Err(d) = self.reg.register_union(SysUnionDef {
            name,
            repr,
            fields,
            span: st,
        }) {
            self.errs.push(d);
        }
    }

    fn parse_tagged_union(&mut self, repr: ReprKind) {
        let st = self.bump().span(); // `tagged`
        let Some((uword, usp)) = self.expect_ident() else { return };
        if uword != "union" {
            self.errs.push(Diagnostic::err("E_SYS_PARSE", "expected `union` after `tagged`", usp));
            return;
        }
        let Some((name, _)) = self.expect_ident() else { return };
        if self.expect(TokenKind::Colon).is_none() {
            return;
        }
        let Some((tag_name, tag_sp)) = self.expect_ident() else { return };
        let Some(tag_ty) = SysScalar::from_name(&tag_name) else {
            self.errs.push(Diagnostic::err(
                "E_TAGGED_UNION_BAD_TAG",
                format!("unknown scalar tag type '{}'", tag_name),
                tag_sp,
            ));
            return;
        };
        if self.expect(TokenKind::LBrace).is_none() {
            return;
        }
        let mut variants = Vec::new();
        let mut next_disc = 0u64;
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let Some((vname, vsp)) = self.expect_ident() else { break };
            let disc = if self.kind() == TokenKind::Eq {
                self.bump();
                self.parse_u64_lit().unwrap_or(next_disc)
            } else {
                next_disc
            };
            next_disc = disc.saturating_add(1);
            if self.expect(TokenKind::Colon).is_none() {
                break;
            }
            let Some(payload) = self.parse_type() else { break };
            variants.push(TaggedVariant {
                name: vname,
                discriminant: disc,
                payload,
                span: vsp,
            });
            if self.kind() == TokenKind::Comma || self.kind() == TokenKind::Semi {
                self.bump();
            } else {
                break;
            }
        }
        let _ = self.expect(TokenKind::RBrace);
        if let Err(d) = self.reg.register_tagged_union(SysTaggedUnionDef {
            name,
            tag_ty,
            repr,
            variants,
            span: st,
        }) {
            self.errs.push(d);
        }
    }

    fn parse_type(&mut self) -> Option<SysType> {
        if self.kind() == TokenKind::LBracket {
            let sp = self.bump().span();
            let elem = self.parse_type()?;
            self.expect(TokenKind::Semi)?;
            let len = self.parse_u64_lit()? as usize;
            self.expect(TokenKind::RBracket)?;
            return match SysType::fixed_array(elem, len, sp) {
                Ok(t) => Some(t),
                Err(d) => {
                    self.errs.push(d);
                    None
                }
            };
        }
        let (name, sp) = self.expect_ident()?;
        if let Some(sc) = SysScalar::from_name(&name) {
            return Some(SysType::Scalar(sc));
        }
        match name.as_str() {
            "RawPtr" => {
                self.expect(TokenKind::Lt)?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt)?;
                Some(SysType::RawPtr(RawPtrType::new(inner, PtrMut::Const)))
            }
            "RawPtrMut" => {
                self.expect(TokenKind::Lt)?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt)?;
                Some(SysType::RawPtr(RawPtrType::new(inner, PtrMut::Mut)))
            }
            "MmioPtr" => {
                self.expect(TokenKind::Lt)?;
                let inner = self.parse_type()?;
                self.expect(TokenKind::Gt)?;
                match MmioPtrType::try_new(&inner, sp) {
                    Ok(m) => Some(SysType::MmioPtr(m)),
                    Err(d) => {
                        self.errs.push(d);
                        None
                    }
                }
            }
            _ => Some(SysType::Struct(name)),
        }
    }

    fn resolve_named_kinds(&mut self) {
        let union_names: Vec<String> = self.reg.unions.keys().cloned().collect();
        let tagged_names: Vec<String> = self.reg.tagged_unions.keys().cloned().collect();
        let fix = |ty: &mut SysType| fix_kind(ty, &union_names, &tagged_names);
        for s in self.reg.structs.values_mut() {
            for f in &mut s.fields {
                fix(&mut f.ty);
            }
        }
        for u in self.reg.unions.values_mut() {
            for f in &mut u.fields {
                fix(&mut f.ty);
            }
        }
        for tu in self.reg.tagged_unions.values_mut() {
            for v in &mut tu.variants {
                fix(&mut v.payload);
            }
        }
    }
}

fn fix_kind(ty: &mut SysType, unions: &[String], tagged: &[String]) {
    match ty {
        SysType::Struct(n) => {
            if unions.iter().any(|u| u == n) {
                *ty = SysType::Union(n.clone());
            } else if tagged.iter().any(|t| t == n) {
                *ty = SysType::TaggedUnion(n.clone());
            }
        }
        SysType::RawPtr(rp) => fix_kind(&mut rp.pointee, unions, tagged),
        SysType::FixedArray { elem, .. } => fix_kind(elem, unions, tagged),
        _ => {}
    }
}

/// Typed systems MIR extension operations (`RSN-Z-002`) lowering to 3-ISA native backends.
#[derive(Debug, Clone, PartialEq)]
pub enum SysMirOp {
    Const { dst: VReg, val: SysVal },
    BinOp { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg },
    UnaryOp { dst: VReg, op: UnaryOp, src: VReg },
    Cast { dst: VReg, src: VReg, to: SysScalar },
    RawStore { addr: VReg, val: VReg },
    RawLoad { dst: VReg, addr: VReg, ty: SysScalar },
    MmioWrite { addr: VReg, width: MmioWidth, val: VReg, barrier: MmioBarrier },
    MmioRead { dst: VReg, addr: VReg, width: MmioWidth, ty: SysScalar, barrier: MmioBarrier },
    ArrayMake { dst: VReg, elems: Vec<VReg> },
    ArrayGet { dst: VReg, arr: VReg, idx: VReg },
    TaggedMake { dst: VReg, tag: u64, payload: VReg },
    TaggedRead { dst: VReg, union_vreg: VReg, expected_tag: u64, payload_ty: SysScalar },
}

#[derive(Debug, Default)]
pub struct SysEvalState {
    pub regs: BTreeMap<VReg, SysVal>,
    pub raw_mem: BTreeMap<u64, u8>,
    pub mmio: MmioBusModel,
}

impl SysEvalState {
    pub fn write_raw_bytes(&mut self, addr: u64, bytes: &[u8]) -> Result<(), String> {
        if addr == 0 {
            return Err("TRAP_NULL_PTR: raw store to null address".to_string());
        }
        for (i, &b) in bytes.iter().enumerate() {
            self.raw_mem.insert(addr + i as u64, b);
        }
        Ok(())
    }

    pub fn read_raw_bytes(&self, addr: u64, len: usize) -> Result<Vec<u8>, String> {
        if addr == 0 {
            return Err("TRAP_NULL_PTR: raw load from null address".to_string());
        }
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            out.push(*self.raw_mem.get(&(addr + i as u64)).unwrap_or(&0));
        }
        Ok(out)
    }
}

/// Bit-exact reference evaluator for `SysMirOp` programs (enforces effect discipline & traps).
pub fn eval_sys_mir(
    ops: &[SysMirOp],
    effect: EffectKind,
    state: &mut SysEvalState,
) -> Result<(), String> {
    for op in ops {
        match op {
            SysMirOp::Const { dst, val } => {
                state.regs.insert(*dst, val.clone());
            }
            SysMirOp::BinOp { dst, op, lhs, rhs } => {
                let a = state.regs.get(lhs).ok_or("missing lhs")?;
                let b = state.regs.get(rhs).ok_or("missing rhs")?;
                let out = eval_scalar_binop(*op, a, b)?;
                state.regs.insert(*dst, out);
            }
            SysMirOp::UnaryOp { dst, op, src } => {
                let v = state.regs.get(src).ok_or("missing src")?;
                let out = eval_scalar_unary(*op, v)?;
                state.regs.insert(*dst, out);
            }
            SysMirOp::Cast { dst, src, to } => {
                let v = state.regs.get(src).ok_or("missing src")?;
                let out = eval_explicit_cast(v, *to)?;
                state.regs.insert(*dst, out);
            }
            SysMirOp::RawStore { addr, val } => {
                check_mmio_effect(effect, Span::default()).map_err(|d| d.code)?;
                let SysVal::RawPtr(a) = state.regs.get(addr).ok_or("missing addr")? else {
                    return Err("RawStore requires RawPtr".to_string());
                };
                let v = state.regs.get(val).ok_or("missing val")?.clone();
                let bytes = v.to_le_bytes()?;
                state.write_raw_bytes(*a, &bytes)?;
            }
            SysMirOp::RawLoad { dst, addr, ty } => {
                check_mmio_effect(effect, Span::default()).map_err(|d| d.code)?;
                let SysVal::RawPtr(a) = state.regs.get(addr).ok_or("missing addr")? else {
                    return Err("RawLoad requires RawPtr".to_string());
                };
                let bytes = state.read_raw_bytes(*a, ty.byte_size() as usize)?;
                let out = SysVal::from_le_bytes(*ty, &bytes)?;
                state.regs.insert(*dst, out);
            }
            SysMirOp::MmioWrite { addr, width, val, barrier } => {
                check_mmio_effect(effect, Span::default()).map_err(|d| d.code)?;
                let SysVal::MmioPtr { addr: a, .. } = state.regs.get(addr).ok_or("missing mmio addr")? else {
                    return Err("MmioWrite requires MmioPtr".to_string());
                };
                let raw_val = match state.regs.get(val).ok_or("missing val")? {
                    SysVal::U8(v) => *v as u64,
                    SysVal::I8(v) => *v as u8 as u64,
                    SysVal::U16(v) => *v as u64,
                    SysVal::I16(v) => *v as u16 as u64,
                    SysVal::U32(v) => *v as u64,
                    SysVal::I32(v) => *v as u32 as u64,
                    SysVal::U64(v) => *v,
                    SysVal::I64(v) => *v as u64,
                    other => return Err(format!("invalid MMIO write value {:?}", other)),
                };
                state.mmio.volatile_write(*a, *width, raw_val, *barrier)?;
            }
            SysMirOp::MmioRead { dst, addr, width, ty, barrier } => {
                check_mmio_effect(effect, Span::default()).map_err(|d| d.code)?;
                let SysVal::MmioPtr { addr: a, .. } = state.regs.get(addr).ok_or("missing mmio addr")? else {
                    return Err("MmioRead requires MmioPtr".to_string());
                };
                let raw = state.mmio.volatile_read(*a, *width, *barrier)?;
                let bytes = raw.to_le_bytes();
                let out = SysVal::from_le_bytes(*ty, &bytes[..ty.byte_size() as usize])?;
                state.regs.insert(*dst, out);
            }
            SysMirOp::ArrayMake { dst, elems } => {
                let mut vs = Vec::with_capacity(elems.len());
                for r in elems {
                    vs.push(state.regs.get(r).ok_or("missing elem")?.clone());
                }
                state.regs.insert(*dst, SysVal::Array(vs));
            }
            SysMirOp::ArrayGet { dst, arr, idx } => {
                let SysVal::Array(vs) = state.regs.get(arr).ok_or("missing arr")? else {
                    return Err("ArrayGet requires Array".to_string());
                };
                let i = state
                    .regs
                    .get(idx)
                    .and_then(SysVal::as_u128)
                    .ok_or("ArrayGet index must be unsigned int")? as usize;
                let elem = vs
                    .get(i)
                    .ok_or_else(|| format!("E_ARRAY_OOB: index {} out of len {}", i, vs.len()))?
                    .clone();
                state.regs.insert(*dst, elem);
            }
            SysMirOp::TaggedMake { dst, tag, payload } => {
                let bytes = state.regs.get(payload).ok_or("missing payload")?.to_le_bytes()?;
                state.regs.insert(*dst, SysVal::TaggedUnion { tag: *tag, bytes });
            }
            SysMirOp::TaggedRead {
                dst,
                union_vreg,
                expected_tag,
                payload_ty,
            } => {
                let SysVal::TaggedUnion { tag, bytes } =
                    state.regs.get(union_vreg).ok_or("missing tagged union")?
                else {
                    return Err("TaggedRead requires TaggedUnion".to_string());
                };
                if tag != expected_tag {
                    return Err(format!(
                        "TRAP_UNION_TAG_MISMATCH: expected tag {}, active tag {}",
                        expected_tag, tag
                    ));
                }
                let out = SysVal::from_le_bytes(*payload_ty, bytes)?;
                state.regs.insert(*dst, out);
            }
        }
    }
    Ok(())
}
