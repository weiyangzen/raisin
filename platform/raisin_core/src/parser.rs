// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-overhead recursive-descent + Pratt parser emitting contiguous `AstArena` for Raisin v0.3.

use crate::ast::*;
use crate::diag::{Diagnostic, Span};
use crate::lexer::{decode_byte_char, decode_str_bytes, Token, TokenKind};

pub fn parse(src: &str, tokens: &[Token]) -> Result<AstArena, Vec<Diagnostic>> {
    parse_with_file(src, tokens, 0)
}

pub fn parse_with_file(src: &str, tokens: &[Token], file_id: u32) -> Result<AstArena, Vec<Diagnostic>> {
    let est = (tokens.len() / 3).max(32);
    let mut arena = AstArena::default();
    arena.exprs.reserve(est);
    arena.stmts.reserve(est / 3);
    arena.funcs.reserve((tokens.len() / 40).max(8));
    let mut p = Parser { src, tokens, pos: 0, file_id, arena, errs: Vec::new() };
    p.parse_module();
    if p.errs.is_empty() { Ok(p.arena) } else { Err(p.errs) }
}

struct Parser<'a> {
    src: &'a str,
    tokens: &'a [Token],
    pos: usize,
    file_id: u32,
    arena: AstArena,
    errs: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    #[inline] fn cur(&self) -> Token { self.tokens[self.pos.min(self.tokens.len() - 1)] }
    #[inline] fn peek(&self, off: usize) -> Token { self.tokens[(self.pos + off).min(self.tokens.len() - 1)] }
    #[inline] fn kind(&self) -> TokenKind { self.cur().kind }
    #[inline] fn text(&self, t: Token) -> &'a str { t.slice(self.src) }
    #[inline] fn sp(&self, t: Token) -> Span { t.span_in(self.file_id) }
    #[inline] fn bump(&mut self) -> Token {
        let t = self.cur();
        if self.pos + 1 < self.tokens.len() { self.pos += 1; }
        t
    }
    fn expect(&mut self, k: TokenKind) -> Option<Token> {
        if self.kind() == k {
            Some(self.bump())
        } else {
            let t = self.cur();
            self.errs.push(Diagnostic::err("E_PARSE_EXPECT", format!("expected {:?}, got {:?} ('{}')", k, t.kind, self.text(t)), self.sp(t)));
            None
        }
    }
    fn expect_ident(&mut self) -> Option<(String, Span)> {
        let t = self.cur();
        if t.kind == TokenKind::Ident || t.kind == TokenKind::KwArena || t.kind == TokenKind::KwSimd {
            self.bump();
            Some((self.text(t).to_string(), self.sp(t)))
        } else {
            self.errs.push(Diagnostic::err("E_PARSE_IDENT", format!("expected identifier, got {:?} ('{}')", t.kind, self.text(t)), self.sp(t)));
            None
        }
    }

    fn parse_type_params(&mut self) -> Vec<String> {
        let mut tps = Vec::new();
        if self.kind() == TokenKind::Lt {
            self.bump();
            while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                if let Some((tp, _)) = self.expect_ident() {
                    tps.push(tp);
                } else {
                    break;
                }
                if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
            }
            let _ = self.expect(TokenKind::Gt);
        }
        tps
    }

    fn parse_module(&mut self) {
        let mut pending_attrs = self.parse_attrs();
        if self.kind() == TokenKind::KwModule {
            self.arena.module_attrs = pending_attrs;
            pending_attrs = Vec::new();
            self.bump();
            if let Some((name, _)) = self.expect_ident() {
                self.arena.module_name = name;
                while self.kind() == TokenKind::ColonColon || self.kind() == TokenKind::Dot {
                    self.bump();
                    if let Some((seg, _)) = self.expect_ident() {
                        self.arena.module_name.push_str("::");
                        self.arena.module_name.push_str(&seg);
                    }
                }
            }
            let _ = self.expect(TokenKind::Semi);
        } else {
            self.arena.module_name = "main".into();
        }
        while self.kind() != TokenKind::Eof {
            let start_pos = self.pos;
            let attrs = if !pending_attrs.is_empty() {
                let mut a = std::mem::take(&mut pending_attrs);
                a.extend(self.parse_attrs());
                a
            } else {
                self.parse_attrs()
            };
            match self.kind() {
                TokenKind::KwImport => {
                    if let Some(imp) = self.parse_import() { self.arena.imports.push(imp); }
                }
                TokenKind::KwConst => {
                    if let Some(c) = self.parse_const() { self.arena.consts.push(c); }
                }
                TokenKind::KwStruct => {
                    if let Some(s) = self.parse_struct(attrs) { self.arena.structs.push(s); }
                }
                TokenKind::KwEnum => {
                    if let Some(e) = self.parse_enum() { self.arena.enums.push(e); }
                }
                TokenKind::KwImpl => {
                    if let Some(ib) = self.parse_impl() { self.arena.impls.push(ib); }
                }
                TokenKind::KwExtern => {
                    if let Some(ex) = self.parse_extern_fn() { self.arena.externs.push(ex); }
                }
                TokenKind::KwFn => {
                    if let Some(f) = self.parse_fn(attrs) { self.arena.funcs.push(f); }
                }
                TokenKind::KwTheorem => {
                    if let Some(th) = self.parse_theorem(attrs) { self.arena.theorems.push(th); }
                }
                TokenKind::Eof => break,
                _ => {
                    let t = self.cur();
                    self.errs.push(Diagnostic::err("E_PARSE_ITEM", format!("unexpected top-level token {:?}", t.kind), self.sp(t)));
                    self.bump();
                }
            }
            if self.pos == start_pos { self.bump(); }
        }
    }

    fn parse_import(&mut self) -> Option<ImportDecl> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let mut path = Vec::new();
        let mut is_relative = false;

        if self.kind() == TokenKind::StrLit {
            let t = self.bump();
            let raw = self.text(t).trim_matches('"');
            is_relative = raw.starts_with("./") || raw.starts_with("../") || !raw.starts_with("stdlib");
            for seg in raw.split('/') {
                if !seg.is_empty() {
                    path.push(seg.trim_end_matches(".rsn").to_string());
                }
            }
        } else {
            while self.kind() == TokenKind::Dot || self.kind() == TokenKind::DotDot {
                is_relative = true;
                if self.kind() == TokenKind::DotDot {
                    self.bump();
                    path.push("..".into());
                } else {
                    self.bump();
                    path.push(".".into());
                }
                if self.kind() == TokenKind::Slash {
                    self.bump();
                }
            }
            let (first, _) = self.expect_ident()?;
            path.push(first);
            while self.kind() == TokenKind::ColonColon || self.kind() == TokenKind::Slash {
                self.bump();
                let (seg, _) = self.expect_ident()?;
                path.push(seg);
            }
        }

        let alias = if self.kind() == TokenKind::KwAs {
            self.bump();
            self.expect_ident().map(|(a, _)| a)
        } else {
            None
        };
        let _ = self.expect(TokenKind::Semi);
        Some(ImportDecl { path, is_relative, alias, span: st })
    }

    fn parse_const(&mut self) -> Option<ConstDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let (name, _) = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Eq)?;
        let value = self.parse_expr(0)?;
        self.expect(TokenKind::Semi)?;
        Some(ConstDef { name, ty, value, span: st })
    }

    fn parse_attrs(&mut self) -> Vec<Attr> {
        let mut out = Vec::new();
        while self.kind() == TokenKind::At {
            let st_tok = self.bump();
            let st = self.sp(st_tok);
            let Some((name, _)) = self.expect_ident() else { break; };
            match name.as_str() {
                "fast_math" => out.push(Attr::FastMath(st)),
                "inline" => out.push(Attr::Inline(st)),
                "verify" => {
                    let _ = self.expect(TokenKind::LParen);
                    let mode = if let Some((m, _)) = self.expect_ident() {
                        if m == "checked" { VerifyMode::Checked } else { VerifyMode::Strict }
                    } else { VerifyMode::Strict };
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::Verify(mode, st));
                }
                "export" => {
                    let _ = self.expect(TokenKind::LParen);
                    let sym = if self.kind() == TokenKind::StrLit {
                        let t = self.bump();
                        self.text(t).trim_matches('"').to_string()
                    } else if let Some((id, _)) = self.expect_ident() { id } else { String::new() };
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::Export(sym, st));
                }
                "unroll" => {
                    let _ = self.expect(TokenKind::LParen);
                    let n = if self.kind() == TokenKind::IntLit {
                        let t = self.bump();
                        parse_u64_lit(self.text(t)).unwrap_or(4) as u32
                    } else { 4 };
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::Unroll(n, st));
                }
                "simd_width" => {
                    let _ = self.expect(TokenKind::LParen);
                    let n = if self.kind() == TokenKind::IntLit {
                        let t = self.bump();
                        parse_u64_lit(self.text(t)).unwrap_or(16) as u32
                    } else { 16 };
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::SimdWidth(n, st));
                }
                "repr" => {
                    let _ = self.expect(TokenKind::LParen);
                    let mut repr = crate::types_sys::ReprKind::C;
                    while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                        if let Some((arg, _)) = self.expect_ident() {
                            match arg.as_str() {
                                "C" => {
                                    if !matches!(repr, crate::types_sys::ReprKind::CAlign(_) | crate::types_sys::ReprKind::Packed(_)) {
                                        repr = crate::types_sys::ReprKind::C;
                                    }
                                }
                                "packed" => {
                                    let mut n = 1u32;
                                    if self.kind() == TokenKind::LParen {
                                        self.bump();
                                        if self.kind() == TokenKind::IntLit {
                                            let t = self.bump();
                                            n = parse_u64_lit(self.text(t)).unwrap_or(1) as u32;
                                        }
                                        let _ = self.expect(TokenKind::RParen);
                                    }
                                    repr = crate::types_sys::ReprKind::Packed(n);
                                }
                                "align" => {
                                    let mut n = 8u32;
                                    if self.kind() == TokenKind::LParen {
                                        self.bump();
                                        if self.kind() == TokenKind::IntLit {
                                            let t = self.bump();
                                            n = parse_u64_lit(self.text(t)).unwrap_or(8) as u32;
                                        }
                                        let _ = self.expect(TokenKind::RParen);
                                    }
                                    repr = crate::types_sys::ReprKind::CAlign(n);
                                }
                                "transparent" => repr = crate::types_sys::ReprKind::Transparent,
                                "epoll_packed" => repr = crate::types_sys::ReprKind::TargetPackedX86,
                                _ => {}
                            }
                        } else {
                            self.bump();
                        }
                        if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                    }
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::Repr(repr, st));
                }
                "test" => out.push(Attr::Test(st)),
                "expect_trap" => out.push(Attr::ExpectTrap(st)),
                "expect_err" => {
                    let _ = self.expect(TokenKind::LParen);
                    let code = if self.kind() == TokenKind::StrLit {
                        let t = self.bump();
                        self.text(t).trim_matches('"').to_string()
                    } else if let Some((id, _)) = self.expect_ident() { id } else { String::new() };
                    let mut line = None;
                    let mut col = None;
                    if self.kind() == TokenKind::Comma {
                        self.bump();
                        if self.kind() == TokenKind::IntLit {
                            let t = self.bump();
                            line = parse_u64_lit(self.text(t)).map(|v| v as u32);
                        }
                        if self.kind() == TokenKind::Comma {
                            self.bump();
                            if self.kind() == TokenKind::IntLit {
                                let t = self.bump();
                                col = parse_u64_lit(self.text(t)).map(|v| v as u32);
                            }
                        }
                    }
                    let _ = self.expect(TokenKind::RParen);
                    out.push(Attr::ExpectErr { code, line, col, span: st });
                }
                _ => {
                    if self.kind() == TokenKind::LParen {
                        self.bump();
                        while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof { self.bump(); }
                        let _ = self.expect(TokenKind::RParen);
                    }
                }
            }
        }
        out
    }

    fn parse_struct(&mut self, attrs: Vec<Attr>) -> Option<StructDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_type_params();
        self.expect(TokenKind::LBrace)?;
        let mut fields = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let (fname, fsp) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            fields.push(FieldDef { name: fname, ty, span: fsp });
            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
        }
        self.expect(TokenKind::RBrace)?;
        Some(StructDef { attrs, name, type_params, fields, span: st })
    }

    fn parse_enum(&mut self) -> Option<EnumDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_type_params();
        self.expect(TokenKind::LBrace)?;
        let mut variants = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let (vname, vsp) = self.expect_ident()?;
            let mut payload = Vec::new();
            if self.kind() == TokenKind::LParen {
                self.bump();
                while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                    payload.push(self.parse_type()?);
                    if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                }
                self.expect(TokenKind::RParen)?;
            }
            variants.push(VariantDef { name: vname, payload, span: vsp });
            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
        }
        self.expect(TokenKind::RBrace)?;
        Some(EnumDef { name, type_params, variants, span: st })
    }

    fn parse_impl(&mut self) -> Option<ImplBlock> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let mut type_params = self.parse_type_params();
        let (mut target_name, t_sp) = self.expect_ident()?;
        while self.kind() == TokenKind::ColonColon {
            self.bump();
            if let Some((seg, _)) = self.expect_ident() {
                target_name.push_str("::");
                target_name.push_str(&seg);
            }
        }
        let mut target_args = Vec::new();
        if self.kind() == TokenKind::Lt {
            self.bump();
            while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                target_args.push(self.parse_type()?);
                if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
            }
            self.expect(TokenKind::Gt)?;
        }
        if type_params.is_empty() && !target_args.is_empty() {
            for a in &target_args {
                if a.args.is_empty() && crate::mir::PrimType::from_name(&a.name).is_none() {
                    type_params.push(a.name.clone());
                }
            }
        }
        let self_ty = TypeExpr {
            name: target_name.clone(),
            args: target_args.clone(),
            region: None,
            span: t_sp,
        };
        self.expect(TokenKind::LBrace)?;
        let mut methods = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let before = self.pos;
            let attrs = self.parse_attrs();
            if self.kind() == TokenKind::KwFn {
                if let Some(m) = self.parse_fn_with_self(attrs, Some(&self_ty)) {
                    methods.push(m);
                }
            } else if self.kind() == TokenKind::RBrace {
                break;
            } else {
                let t = self.cur();
                self.errs.push(Diagnostic::err(
                    "E_PARSE_ITEM",
                    format!("expected `fn` inside impl block, got {:?}", t.kind),
                    self.sp(t),
                ));
                self.bump();
            }
            if self.pos == before { self.bump(); }
        }
        self.expect(TokenKind::RBrace)?;
        Some(ImplBlock { type_params, target_name, target_args, methods, span: st })
    }

    fn parse_extern_fn(&mut self) -> Option<ExternFnDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let abi = if self.kind() == TokenKind::StrLit {
            let t = self.bump();
            self.text(t).trim_matches('"').to_string()
        } else { "C".into() };
        self.expect(TokenKind::KwFn)?;
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_type_params();
        let params = self.parse_params()?;
        let ret = if self.kind() == TokenKind::Arrow {
            self.bump();
            self.parse_type()?
        } else {
            TypeExpr { name: "void".into(), args: vec![], region: None, span: st }
        };
        let mut effect = EffectKind::Io;
        if self.kind() == TokenKind::KwEffect {
            effect = self.parse_effect_clause();
        }
        self.expect(TokenKind::Semi)?;
        Some(ExternFnDef { abi, name, type_params, params, ret, effect, span: st })
    }

    fn parse_fn(&mut self, attrs: Vec<Attr>) -> Option<FnDef> {
        self.parse_fn_with_self(attrs, None)
    }

    fn parse_fn_with_self(&mut self, attrs: Vec<Attr>, self_ty: Option<&TypeExpr>) -> Option<FnDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let (name, _) = self.expect_ident()?;
        let type_params = self.parse_type_params();
        let params = self.parse_params_with_self(self_ty)?;
        let ret = if self.kind() == TokenKind::Arrow {
            self.bump();
            self.parse_type()?
        } else {
            TypeExpr { name: "void".into(), args: vec![], region: None, span: st }
        };
        let mut effect = EffectKind::Pure;
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            match self.kind() {
                TokenKind::KwEffect => effect = self.parse_effect_clause(),
                TokenKind::KwRequires => {
                    self.bump();
                    self.expect(TokenKind::LParen)?;
                    if let Some(e) = self.parse_expr(0) { requires.push(e); }
                    self.expect(TokenKind::RParen)?;
                }
                TokenKind::KwEnsures => {
                    self.bump();
                    self.expect(TokenKind::LParen)?;
                    if let Some(e) = self.parse_expr(0) { ensures.push(e); }
                    self.expect(TokenKind::RParen)?;
                }
                _ => break,
            }
        }
        let body = self.parse_block()?;
        Some(FnDef { attrs, name, type_params, params, ret, effect, requires, ensures, body, span: st })
    }

    fn parse_signed_i128(&mut self) -> Option<i128> {
        let neg = if self.kind() == TokenKind::Minus { self.bump(); true } else { false };
        let t = self.expect(TokenKind::IntLit)?;
        let s = self.text(t);
        let v = parse_u64_lit(s).or_else(|| s.replace('_', "").parse::<u128>().ok().map(|x| x as u64));
        if let Some(val) = v {
            let mag = val as i128;
            Some(if neg { -mag } else { mag })
        } else {
            let clean = s.replace('_', "");
            match clean.parse::<i128>() {
                Ok(mag) => Some(if neg { -mag } else { mag }),
                Err(_) => {
                    self.errs.push(Diagnostic::err("E_INT_LIT_OVERFLOW", format!("invalid i128 literal '{}'", s), self.sp(t)));
                    None
                }
            }
        }
    }

    fn parse_dbm_triple(&mut self) -> Option<(u32, u32, i128)> {
        self.expect(TokenKind::LParen)?;
        let a = self.parse_signed_i128()?;
        self.expect(TokenKind::Comma)?;
        let b = self.parse_signed_i128()?;
        self.expect(TokenKind::Comma)?;
        let c = self.parse_signed_i128()?;
        self.expect(TokenKind::RParen)?;
        if a < 0 || b < 0 || a > u32::MAX as i128 || b > u32::MAX as i128 {
            let csp = self.sp(self.cur());
            self.errs.push(Diagnostic::err("E_DBM_NODE_ID", "DBM node IDs must be non-negative u32", csp));
            return None;
        }
        Some((a as u32, b as u32, c))
    }

    fn parse_theorem(&mut self, attrs: Vec<Attr>) -> Option<TheoremDef> {
        let st_tok = self.bump();
        let st = self.sp(st_tok);
        let (name, _) = self.expect_ident()?;
        let params = if self.kind() == TokenKind::LParen {
            self.parse_params()?
        } else {
            Vec::new()
        };
        self.expect(TokenKind::Colon)?;
        let goal = if self.kind() == TokenKind::Ident && self.text(self.cur()) == "dbm" && self.peek(1).kind == TokenKind::LParen {
            self.bump();
            self.expect(TokenKind::LParen)?;
            self.expect(TokenKind::LBracket)?;
            let mut hyps = Vec::new();
            while self.kind() != TokenKind::RBracket && self.kind() != TokenKind::Eof {
                hyps.push(self.parse_dbm_triple()?);
                if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
            }
            self.expect(TokenKind::RBracket)?;
            self.expect(TokenKind::Turnstile)?;
            let (goal_a, goal_b, goal_c) = self.parse_dbm_triple()?;
            self.expect(TokenKind::RParen)?;
            TheoremGoal::Dbm { hyps, goal_a, goal_b, goal_c }
        } else {
            let lhs = self.parse_expr(6)?;
            self.expect(TokenKind::EqEq)?;
            let rhs = self.parse_expr(6)?;
            TheoremGoal::Eq { lhs, rhs }
        };
        self.expect(TokenKind::ColonEq)?;
        self.expect(TokenKind::KwBy)?;
        let (tac_name, tsp) = self.expect_ident()?;
        let tactic = match tac_name.as_str() {
            "refl" => TheoremTactic::Refl,
            "bv_norm" => TheoremTactic::BvNorm,
            "dbm_decide" => TheoremTactic::DbmDecide,
            other => {
                self.errs.push(Diagnostic::err("E_THEOREM_TACTIC", format!("unknown theorem tactic '{}' (expected refl, bv_norm, or dbm_decide)", other), tsp));
                TheoremTactic::Refl
            }
        };
        self.expect(TokenKind::Semi)?;
        Some(TheoremDef { attrs, name, params, goal, tactic, span: st })
    }

    fn parse_effect_clause(&mut self) -> EffectKind {
        self.bump();
        let _ = self.expect(TokenKind::LParen);
        let eff = if let Some((id, _)) = self.expect_ident() {
            match id.as_str() {
                "pure" => EffectKind::Pure,
                "mem" => EffectKind::Mem,
                "io" => EffectKind::Io,
                _ => EffectKind::Io,
            }
        } else { EffectKind::Pure };
        let _ = self.expect(TokenKind::RParen);
        eff
    }

    fn parse_params(&mut self) -> Option<Vec<Param>> {
        self.parse_params_with_self(None)
    }

    fn parse_params_with_self(&mut self, self_ty: Option<&TypeExpr>) -> Option<Vec<Param>> {
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
            // Support receiver shorthand inside `impl`: `self`, `mut self`, `inout self`
            if params.is_empty() {
                if let Some(sty) = self_ty {
                    let cur = self.cur();
                    if cur.kind == TokenKind::Ident && self.text(cur) == "self" && self.peek(1).kind != TokenKind::Colon {
                        self.bump();
                        params.push(Param { name: "self".into(), is_inout: false, is_mut: false, ty: sty.clone(), span: self.sp(cur) });
                        if self.kind() == TokenKind::Comma { self.bump(); continue; } else { break; }
                    }
                    if cur.kind == TokenKind::KwMut && self.peek(1).kind == TokenKind::Ident && self.text(self.peek(1)) == "self" && self.peek(2).kind != TokenKind::Colon {
                        self.bump();
                        let st = self.bump();
                        params.push(Param { name: "self".into(), is_inout: false, is_mut: true, ty: sty.clone(), span: self.sp(st) });
                        if self.kind() == TokenKind::Comma { self.bump(); continue; } else { break; }
                    }
                    if cur.kind == TokenKind::KwInout && self.peek(1).kind == TokenKind::Ident && self.text(self.peek(1)) == "self" && self.peek(2).kind != TokenKind::Colon {
                        self.bump();
                        let st = self.bump();
                        params.push(Param { name: "self".into(), is_inout: true, is_mut: true, ty: sty.clone(), span: self.sp(st) });
                        if self.kind() == TokenKind::Comma { self.bump(); continue; } else { break; }
                    }
                }
            }
            let mut is_mut = if self.kind() == TokenKind::KwMut { self.bump(); true } else { false };
            let (name, sp) = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let mut is_inout = false;
            if self.kind() == TokenKind::KwInout { self.bump(); is_inout = true; is_mut = true; }
            else if self.kind() == TokenKind::KwMut { self.bump(); is_mut = true; }
            let ty = self.parse_type()?;
            params.push(Param { name, is_inout, is_mut, ty, span: sp });
            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
        }
        self.expect(TokenKind::RParen)?;
        Some(params)
    }

    fn parse_type(&mut self) -> Option<TypeExpr> {
        if self.kind() == TokenKind::LBracket {
            let lb = self.bump();
            let span = self.sp(lb);
            let elem = self.parse_type()?;
            self.expect(TokenKind::Semi)?;
            let len_te = if self.kind() == TokenKind::IntLit {
                let t = self.bump();
                TypeExpr { name: self.text(t).to_string(), args: vec![], region: None, span: self.sp(t) }
            } else {
                let (id, isp) = self.expect_ident()?;
                TypeExpr { name: id, args: vec![], region: None, span: isp }
            };
            self.expect(TokenKind::RBracket)?;
            return Some(TypeExpr { name: "__array".to_string(), args: vec![elem, len_te], region: None, span });
        }
        let (mut name, span) = self.expect_ident()?;
        while self.kind() == TokenKind::ColonColon {
            self.bump();
            if let Some((seg, _)) = self.expect_ident() {
                name.push_str("::");
                name.push_str(&seg);
            }
        }
        let mut args = Vec::new();
        if self.kind() == TokenKind::Lt {
            self.bump();
            while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                if self.kind() == TokenKind::IntLit {
                    let t = self.bump();
                    args.push(TypeExpr { name: self.text(t).to_string(), args: vec![], region: None, span: self.sp(t) });
                } else {
                    args.push(self.parse_type()?);
                }
                if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
            }
            self.expect(TokenKind::Gt)?;
        }
        let region = if self.kind() == TokenKind::At {
            self.bump();
            self.expect_ident().map(|(r, _)| r)
        } else { None };
        Some(TypeExpr { name, args, region, span })
    }

    fn parse_block(&mut self) -> Option<Vec<StmtId>> {
        self.expect(TokenKind::LBrace)?;
        let mut stmts = Vec::new();
        while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
            let before = self.pos;
            if let Some(s) = self.parse_stmt() { stmts.push(s); }
            if self.pos == before { self.bump(); }
        }
        self.expect(TokenKind::RBrace)?;
        Some(stmts)
    }

    fn parse_stmt(&mut self) -> Option<StmtId> {
        let sp = self.sp(self.cur());
        match self.kind() {
            TokenKind::KwLet => {
                self.bump();
                let is_mut = if self.kind() == TokenKind::KwMut { self.bump(); true } else { false };
                let (name, _) = self.expect_ident()?;
                let ty = if self.kind() == TokenKind::Colon { self.bump(); Some(self.parse_type()?) } else { None };
                self.expect(TokenKind::Eq)?;
                let value = self.parse_expr(0)?;
                self.expect(TokenKind::Semi)?;
                Some(self.arena.push_stmt(StmtKind::Let { name, is_mut, ty, value }, sp))
            }
            TokenKind::KwIf => {
                self.bump();
                let cond = self.parse_expr(0)?;
                let then_body = self.parse_block()?;
                let else_body = if self.kind() == TokenKind::KwElse {
                    self.bump();
                    if self.kind() == TokenKind::KwIf {
                        vec![self.parse_stmt()?]
                    } else {
                        self.parse_block()?
                    }
                } else { vec![] };
                Some(self.arena.push_stmt(StmtKind::If { cond, then_body, else_body }, sp))
            }
            TokenKind::KwFor => {
                self.bump();
                let (var, _) = self.expect_ident()?;
                self.expect(TokenKind::KwIn)?;
                let start = self.parse_expr(0)?;
                let inclusive = if self.kind() == TokenKind::DotDotEq { self.bump(); true }
                else { self.expect(TokenKind::DotDot)?; false };
                let end = self.parse_expr(0)?;
                let step = if self.kind() == TokenKind::Ident && self.text(self.cur()) == "step" { self.bump(); Some(self.parse_expr(0)?) } else { None };
                let mut invariants = Vec::new();
                while self.kind() == TokenKind::KwInvariant {
                    self.bump();
                    self.expect(TokenKind::LParen)?;
                    if let Some(inv) = self.parse_expr(0) { invariants.push(inv); }
                    self.expect(TokenKind::RParen)?;
                }
                let body = self.parse_block()?;
                Some(self.arena.push_stmt(StmtKind::ForRange { var, start, end, inclusive, step, invariants, body }, sp))
            }
            TokenKind::KwWhile => {
                self.bump();
                let cond = self.parse_expr(0)?;
                let mut invariants = Vec::new();
                while self.kind() == TokenKind::KwInvariant {
                    self.bump();
                    self.expect(TokenKind::LParen)?;
                    if let Some(inv) = self.parse_expr(0) { invariants.push(inv); }
                    self.expect(TokenKind::RParen)?;
                }
                let body = self.parse_block()?;
                Some(self.arena.push_stmt(StmtKind::While { cond, invariants, body }, sp))
            }
            TokenKind::KwLoop => {
                self.bump();
                let mut invariants = Vec::new();
                while self.kind() == TokenKind::KwInvariant {
                    self.bump();
                    self.expect(TokenKind::LParen)?;
                    if let Some(inv) = self.parse_expr(0) { invariants.push(inv); }
                    self.expect(TokenKind::RParen)?;
                }
                let body = self.parse_block()?;
                let cond = self.arena.push_expr(ExprKind::BoolLit(true), sp);
                Some(self.arena.push_stmt(StmtKind::While { cond, invariants, body }, sp))
            }
            TokenKind::KwBreak => {
                self.bump();
                self.expect(TokenKind::Semi)?;
                Some(self.arena.push_stmt(StmtKind::Break, sp))
            }
            TokenKind::KwContinue => {
                self.bump();
                self.expect(TokenKind::Semi)?;
                Some(self.arena.push_stmt(StmtKind::Continue, sp))
            }
            TokenKind::KwMatch => {
                self.bump();
                let scrutinee = self.parse_expr(0)?;
                self.expect(TokenKind::LBrace)?;
                let mut arms = Vec::new();
                while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
                    let asp = self.sp(self.cur());
                    let first_pat = self.parse_match_pat_atom()?;
                    let pat = if self.kind() == TokenKind::Pipe {
                        let mut alts = vec![first_pat];
                        while self.kind() == TokenKind::Pipe {
                            self.bump();
                            alts.push(self.parse_match_pat_atom()?);
                        }
                        MatchPat::Or(alts)
                    } else {
                        first_pat
                    };
                    self.expect(TokenKind::FatArrow)?;
                    let body = if self.kind() == TokenKind::LBrace {
                        self.parse_block()?
                    } else {
                        vec![self.parse_stmt()?]
                    };
                    if self.kind() == TokenKind::Comma { self.bump(); }
                    arms.push(MatchArm { pat, body, span: asp });
                }
                self.expect(TokenKind::RBrace)?;
                Some(self.arena.push_stmt(StmtKind::Match { scrutinee, arms }, sp))
            }
            TokenKind::KwLease => {
                self.bump();
                self.expect(TokenKind::LParen)?;
                let mut targets = Vec::new();
                while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                    let (t, _) = self.expect_ident()?;
                    targets.push(t);
                    if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                }
                self.expect(TokenKind::RParen)?;
                let body = self.parse_block()?;
                Some(self.arena.push_stmt(StmtKind::Lease { targets, body }, sp))
            }
            TokenKind::KwArena => {
                self.bump();
                let (name, _) = self.expect_ident()?;
                self.expect(TokenKind::LParen)?;
                let cap_bytes = self.parse_expr(0)?;
                self.expect(TokenKind::RParen)?;
                let body = self.parse_block()?;
                Some(self.arena.push_stmt(StmtKind::ArenaScope { name, cap_bytes, body }, sp))
            }
            TokenKind::KwReturn => {
                self.bump();
                let value = if self.kind() == TokenKind::Semi { None } else { Some(self.parse_expr(0)?) };
                self.expect(TokenKind::Semi)?;
                Some(self.arena.push_stmt(StmtKind::Return { value }, sp))
            }
            _ => {
                let lhs = self.parse_expr(0)?;
                let assign_op = match self.kind() {
                    TokenKind::Eq => Some(AssignOp::Assign),
                    TokenKind::PlusEq => Some(AssignOp::AddEq),
                    TokenKind::MinusEq => Some(AssignOp::SubEq),
                    TokenKind::StarEq => Some(AssignOp::MulEq),
                    TokenKind::AmpEq => Some(AssignOp::BitAndEq),
                    TokenKind::PipeEq => Some(AssignOp::BitOrEq),
                    TokenKind::CaretEq => Some(AssignOp::BitXorEq),
                    _ => None,
                };
                if let Some(op) = assign_op {
                    self.bump();
                    let val = self.parse_expr(0)?;
                    self.expect(TokenKind::Semi)?;
                    Some(self.arena.push_stmt(StmtKind::Assign { target: lhs, op, value: val }, sp))
                } else {
                    self.expect(TokenKind::Semi)?;
                    Some(self.arena.push_stmt(StmtKind::ExprStmt { expr: lhs }, sp))
                }
            }
        }
    }

    fn parse_match_pat_atom(&mut self) -> Option<MatchPat> {
        if self.kind() == TokenKind::Ident && self.text(self.cur()) == "_" {
            self.bump();
            Some(MatchPat::Wildcard)
        } else if self.kind() == TokenKind::IntLit || self.kind() == TokenKind::Minus {
            let neg = if self.kind() == TokenKind::Minus { self.bump(); true } else { false };
            let it = self.expect(TokenKind::IntLit)?;
            let v = parse_int_and_suffix(self.text(it)).map(|(n, _)| n).unwrap_or(0) as i64;
            Some(MatchPat::Int(if neg { v.wrapping_neg() } else { v }))
        } else if self.kind() == TokenKind::ByteCharLit {
            let bt = self.bump();
            let bsp = self.sp(bt);
            let bv = match decode_byte_char(self.text(bt), bsp) {
                Ok(b) => b as i64,
                Err(d) => { self.errs.push(d); 0 }
            };
            Some(MatchPat::Int(bv))
        } else {
            let (first, _) = self.expect_ident()?;
            let mut segs = vec![first];
            while self.kind() == TokenKind::ColonColon {
                self.bump();
                if self.kind() == TokenKind::Lt {
                    // Skip optional turbofish `::<T, ...>` in match pattern `Option::<u64>::Some(v)`
                    self.bump();
                    while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                        let _ = self.parse_type();
                        if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                    }
                    let _ = self.expect(TokenKind::Gt);
                } else {
                    let (seg, _) = self.expect_ident()?;
                    segs.push(seg);
                }
            }
            let (enum_name, variant) = if segs.len() >= 2 {
                let var = segs.pop().unwrap();
                (Some(segs.join("::")), var)
            } else {
                (None, segs.pop().unwrap())
            };
            let mut bindings = Vec::new();
            if self.kind() == TokenKind::LParen {
                self.bump();
                while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                    let (bname, _) = self.expect_ident()?;
                    bindings.push(bname);
                    if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                }
                self.expect(TokenKind::RParen)?;
            }
            Some(MatchPat::Variant { enum_name, variant, bindings })
        }
    }

    fn parse_expr(&mut self, min_bp: u8) -> Option<ExprId> {
        let mut lhs = self.parse_prefix()?;
        loop {
            match self.kind() {
                TokenKind::Dot => {
                    let sp_tok = self.bump();
                    let sp = self.sp(sp_tok);
                    let (field, _) = self.expect_ident()?;
                    let mut type_args = Vec::new();
                    if self.kind() == TokenKind::ColonColon && self.peek(1).kind == TokenKind::Lt {
                        self.bump(); self.bump();
                        while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                            type_args.push(self.parse_type()?);
                            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                        }
                        self.expect(TokenKind::Gt)?;
                    }
                    if self.kind() == TokenKind::LParen {
                        self.bump();
                        let mut args = Vec::new();
                        while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                            args.push(self.parse_expr(0)?);
                            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                        }
                        self.expect(TokenKind::RParen)?;
                        lhs = self.arena.push_expr(ExprKind::MethodCall { receiver: lhs, method: field, type_args, args }, sp);
                    } else {
                        lhs = self.arena.push_expr(ExprKind::Field { base: lhs, field }, sp);
                    }
                    continue;
                }
                TokenKind::LBracket => {
                    let sp_tok = self.bump();
                    let sp = self.sp(sp_tok);
                    if self.kind() == TokenKind::DotDot {
                        self.bump();
                        let lo = self.arena.push_expr(ExprKind::IntLit { value: 0, suffix: Some("u64".into()) }, sp);
                        let hi = if self.kind() == TokenKind::RBracket {
                            self.arena.push_expr(ExprKind::Field { base: lhs, field: "len".into() }, sp)
                        } else {
                            self.parse_expr(0)?
                        };
                        self.expect(TokenKind::RBracket)?;
                        lhs = self.arena.push_expr(ExprKind::SubSlice { base: lhs, lo, hi }, sp);
                    } else {
                        let first = self.parse_expr(0)?;
                        if self.kind() == TokenKind::DotDot {
                            self.bump();
                            let hi = if self.kind() == TokenKind::RBracket {
                                self.arena.push_expr(ExprKind::Field { base: lhs, field: "len".into() }, sp)
                            } else {
                                self.parse_expr(0)?
                            };
                            self.expect(TokenKind::RBracket)?;
                            lhs = self.arena.push_expr(ExprKind::SubSlice { base: lhs, lo: first, hi }, sp);
                        } else {
                            self.expect(TokenKind::RBracket)?;
                            lhs = self.arena.push_expr(ExprKind::Index { base: lhs, index: first }, sp);
                        }
                    }
                    continue;
                }
                TokenKind::KwAs => {
                    if 13 < min_bp { break; }
                    let sp_tok = self.bump();
                    let sp = self.sp(sp_tok);
                    let ty = self.parse_type()?;
                    lhs = self.arena.push_expr(ExprKind::Cast { expr: lhs, ty }, sp);
                    continue;
                }
                _ => {}
            }

            let Some((op, lbp, rbp)) = infix_bp(self.kind()) else { break; };
            if lbp < min_bp { break; }
            let sp_tok = self.bump();
            let sp = self.sp(sp_tok);
            let rhs = self.parse_expr(rbp)?;
            lhs = self.arena.push_expr(ExprKind::Binary { op, lhs, rhs }, sp);
        }
        Some(lhs)
    }

    fn parse_prefix(&mut self) -> Option<ExprId> {
        let t = self.cur();
        let sp = self.sp(t);
        match t.kind {
            TokenKind::IntLit => {
                self.bump();
                let s = self.text(t);
                match parse_int_and_suffix(s) {
                    Some((val, suffix)) => Some(self.arena.push_expr(ExprKind::IntLit { value: val, suffix }, sp)),
                    None => {
                        self.errs.push(Diagnostic::err(
                            "E_INT_LIT_OVERFLOW",
                            format!("integer literal '{}' overflows 64-bit unsigned magnitude", s),
                            sp,
                        ));
                        Some(self.arena.push_expr(ExprKind::IntLit { value: 0, suffix: None }, sp))
                    }
                }
            }
            TokenKind::FloatLit => {
                self.bump();
                let s = self.text(t);
                let (is_f32, clean_str) = if let Some(rest) = s.strip_suffix("f32") {
                    (true, rest)
                } else if let Some(rest) = s.strip_suffix("f64") {
                    (false, rest)
                } else {
                    (false, s)
                };
                let clean = clean_str.replace('_', "");
                let value = match clean.parse::<f64>() {
                    Ok(v) if v.is_finite() => v,
                    _ => {
                        self.errs.push(Diagnostic::err(
                            "E_FLOAT_LIT_INVALID",
                            format!("invalid or non-finite float literal '{}'", s),
                            sp,
                        ));
                        0.0
                    }
                };
                Some(self.arena.push_expr(ExprKind::FloatLit { value, is_f32 }, sp))
            }
            TokenKind::StrLit | TokenKind::ByteStrLit => {
                self.bump();
                let is_byte = t.kind == TokenKind::ByteStrLit;
                match decode_str_bytes(self.text(t), is_byte, sp) {
                    Ok(bytes) => Some(self.arena.push_expr(ExprKind::ByteStrLit(bytes), sp)),
                    Err(d) => {
                        self.errs.push(d);
                        Some(self.arena.push_expr(ExprKind::ByteStrLit(Vec::new()), sp))
                    }
                }
            }
            TokenKind::ByteCharLit => {
                self.bump();
                match decode_byte_char(self.text(t), sp) {
                    Ok(b) => Some(self.arena.push_expr(ExprKind::IntLit { value: b as u64, suffix: Some("u8".into()) }, sp)),
                    Err(d) => {
                        self.errs.push(d);
                        Some(self.arena.push_expr(ExprKind::IntLit { value: 0, suffix: Some("u8".into()) }, sp))
                    }
                }
            }
            TokenKind::KwTrue => { self.bump(); Some(self.arena.push_expr(ExprKind::BoolLit(true), sp)) }
            TokenKind::KwFalse => { self.bump(); Some(self.arena.push_expr(ExprKind::BoolLit(false), sp)) }
            TokenKind::Minus => {
                self.bump();
                let e = self.parse_expr(14)?;
                Some(self.arena.push_expr(ExprKind::Unary { op: UnaryOp::Neg, expr: e }, sp))
            }
            TokenKind::Bang => {
                self.bump();
                let e = self.parse_expr(14)?;
                Some(self.arena.push_expr(ExprKind::Unary { op: UnaryOp::Not, expr: e }, sp))
            }
            TokenKind::Tilde => {
                self.bump();
                let e = self.parse_expr(14)?;
                Some(self.arena.push_expr(ExprKind::Unary { op: UnaryOp::BitNot, expr: e }, sp))
            }
            TokenKind::LParen => {
                self.bump();
                let e = self.parse_expr(0)?;
                self.expect(TokenKind::RParen)?;
                Some(e)
            }
            TokenKind::Ident | TokenKind::KwSimd | TokenKind::KwArena => {
                self.bump();
                let mut name = self.text(t).to_string();
                let mut type_args = Vec::new();
                while self.kind() == TokenKind::ColonColon {
                    self.bump();
                    if self.kind() == TokenKind::Lt {
                        self.bump();
                        while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                            type_args.push(self.parse_type()?);
                            if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                        }
                        self.expect(TokenKind::Gt)?;
                    } else if let Some((seg, _)) = self.expect_ident() {
                        name.push_str("::");
                        name.push_str(&seg);
                    }
                }
                let last_seg = name.rsplit("::").next().unwrap_or(&name);
                if self.kind() == TokenKind::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                        args.push(self.parse_expr(0)?);
                        if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                    }
                    self.expect(TokenKind::RParen)?;
                    Some(self.arena.push_expr(ExprKind::Call { callee: name, type_args, args }, sp))
                } else if self.kind() == TokenKind::LBrace
                    && last_seg.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
                    && (self.peek(1).kind == TokenKind::RBrace
                        || ((self.peek(1).kind == TokenKind::Ident
                            || self.peek(1).kind == TokenKind::KwArena
                            || self.peek(1).kind == TokenKind::KwSimd)
                            && self.peek(2).kind == TokenKind::Colon))
                {
                    self.bump();
                    let mut fields = Vec::new();
                    while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
                        let (fnm, _) = self.expect_ident()?;
                        self.expect(TokenKind::Colon)?;
                        let fv = self.parse_expr(0)?;
                        fields.push((fnm, fv));
                        if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                    }
                    self.expect(TokenKind::RBrace)?;
                    Some(self.arena.push_expr(ExprKind::StructLit { name, type_args, fields }, sp))
                } else if !type_args.is_empty() {
                    Some(self.arena.push_expr(ExprKind::GenericIdent { name, type_args }, sp))
                } else {
                    Some(self.arena.push_expr(ExprKind::Ident(name), sp))
                }
            }
            _ => {
                self.errs.push(Diagnostic::err("E_PARSE_EXPR", format!("unexpected expression token {:?} ('{}')", t.kind, self.text(t)), sp));
                None
            }
        }
    }
}

fn infix_bp(k: TokenKind) -> Option<(BinOp, u8, u8)> {
    Some(match k {
        TokenKind::OrOr => (BinOp::Or, 1, 2),
        TokenKind::AndAnd => (BinOp::And, 3, 4),
        TokenKind::EqEq => (BinOp::Eq, 5, 6),
        TokenKind::Ne => (BinOp::Ne, 5, 6),
        TokenKind::Lt => (BinOp::Lt, 5, 6),
        TokenKind::Le => (BinOp::Le, 5, 6),
        TokenKind::Gt => (BinOp::Gt, 5, 6),
        TokenKind::Ge => (BinOp::Ge, 5, 6),
        TokenKind::Pipe => (BinOp::BitOr, 7, 8),
        TokenKind::Caret => (BinOp::BitXor, 8, 9),
        TokenKind::Amp => (BinOp::BitAnd, 9, 10),
        TokenKind::Shl => (BinOp::Shl, 10, 11),
        TokenKind::Shr => (BinOp::Shr, 10, 11),
        TokenKind::Plus => (BinOp::Add, 11, 12),
        TokenKind::Minus => (BinOp::Sub, 11, 12),
        TokenKind::PlusWrap => (BinOp::AddWrap, 11, 12),
        TokenKind::MinusWrap => (BinOp::SubWrap, 11, 12),
        TokenKind::Star => (BinOp::Mul, 12, 13),
        TokenKind::Slash => (BinOp::Div, 12, 13),
        TokenKind::Percent => (BinOp::Rem, 12, 13),
        TokenKind::StarWrap => (BinOp::MulWrap, 12, 13),
        _ => return None,
    })
}

fn parse_u64_lit(s: &str) -> Option<u64> {
    let clean = s.replace('_', "");
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok()
    } else {
        clean.parse::<u64>().ok()
    }
}

fn parse_int_and_suffix(s: &str) -> Option<(u64, Option<String>)> {
    for suf in ["usize", "isize", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8"] {
        if let Some(num) = s.strip_suffix(suf) {
            return parse_u64_lit(num).map(|v| (v, Some(suf.to_string())));
        }
    }
    parse_u64_lit(s).map(|v| (v, None))
}
