// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-overhead recursive-descent + Pratt parser emitting contiguous `AstArena`.

use crate::ast::*;
use crate::diag::{Diagnostic, Span};
use crate::lexer::{Token, TokenKind};

pub fn parse(src: &str, tokens: &[Token]) -> Result<AstArena, Vec<Diagnostic>> {
    let est = (tokens.len() / 3).max(32);
    let mut arena = AstArena::default();
    arena.exprs.reserve(est);
    arena.stmts.reserve(est / 3);
    arena.funcs.reserve((tokens.len() / 40).max(8));
    let mut p = Parser { src, tokens, pos: 0, arena, errs: Vec::new() };
    p.parse_module();
    if p.errs.is_empty() { Ok(p.arena) } else { Err(p.errs) }
}

struct Parser<'a> {
    src: &'a str,
    tokens: &'a [Token],
    pos: usize,
    arena: AstArena,
    errs: Vec<Diagnostic>,
}

impl<'a> Parser<'a> {
    #[inline] fn cur(&self) -> Token { self.tokens[self.pos.min(self.tokens.len() - 1)] }
    #[inline] fn peek(&self, off: usize) -> Token { self.tokens[(self.pos + off).min(self.tokens.len() - 1)] }
    #[inline] fn kind(&self) -> TokenKind { self.cur().kind }
    #[inline] fn text(&self, t: Token) -> &'a str { t.slice(self.src) }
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
            self.errs.push(Diagnostic::err("E_PARSE_EXPECT", format!("expected {:?}, got {:?} ('{}')", k, t.kind, self.text(t)), t.span()));
            None
        }
    }
    fn expect_ident(&mut self) -> Option<(String, Span)> {
        let t = self.cur();
        if t.kind == TokenKind::Ident || t.kind == TokenKind::KwArena || t.kind == TokenKind::KwSimd {
            self.bump();
            Some((self.text(t).to_string(), t.span()))
        } else {
            self.errs.push(Diagnostic::err("E_PARSE_IDENT", format!("expected identifier, got {:?} ('{}')", t.kind, self.text(t)), t.span()));
            None
        }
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
                TokenKind::KwStruct => {
                    if let Some(s) = self.parse_struct() { self.arena.structs.push(s); }
                }
                TokenKind::KwEnum => {
                    if let Some(e) = self.parse_enum() { self.arena.enums.push(e); }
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
                    self.errs.push(Diagnostic::err("E_PARSE_ITEM", format!("unexpected top-level token {:?}", t.kind), t.span()));
                    self.bump();
                }
            }
            if self.pos == start_pos { self.bump(); }
        }
    }

    fn parse_attrs(&mut self) -> Vec<Attr> {
        let mut out = Vec::new();
        while self.kind() == TokenKind::At {
            let st = self.bump().span();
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

    fn parse_struct(&mut self) -> Option<StructDef> {
        let st = self.bump().span();
        let (name, _) = self.expect_ident()?;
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
        Some(StructDef { name, fields, span: st })
    }

    fn parse_enum(&mut self) -> Option<EnumDef> {
        let st = self.bump().span();
        let (name, _) = self.expect_ident()?;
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
        Some(EnumDef { name, variants, span: st })
    }

    fn parse_extern_fn(&mut self) -> Option<ExternFnDef> {
        let st = self.bump().span();
        let abi = if self.kind() == TokenKind::StrLit {
            let t = self.bump();
            self.text(t).trim_matches('"').to_string()
        } else { "C".into() };
        self.expect(TokenKind::KwFn)?;
        let (name, _) = self.expect_ident()?;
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
        Some(ExternFnDef { abi, name, params, ret, effect, span: st })
    }

    fn parse_fn(&mut self, attrs: Vec<Attr>) -> Option<FnDef> {
        let st = self.bump().span();
        let (name, _) = self.expect_ident()?;
        let params = self.parse_params()?;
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
        Some(FnDef { attrs, name, params, ret, effect, requires, ensures, body, span: st })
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
                    self.errs.push(Diagnostic::err("E_INT_LIT_OVERFLOW", format!("invalid i128 literal '{}'", s), t.span()));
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
            self.errs.push(Diagnostic::err("E_DBM_NODE_ID", "DBM node IDs must be non-negative u32", self.cur().span()));
            return None;
        }
        Some((a as u32, b as u32, c))
    }

    fn parse_theorem(&mut self, attrs: Vec<Attr>) -> Option<TheoremDef> {
        let st = self.bump().span();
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
            // Parse `lhs == rhs` equality proposition (`lhs` and `rhs` parsed above comparison precedence 6)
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
        self.expect(TokenKind::LParen)?;
        let mut params = Vec::new();
        while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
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
        let (name, span) = self.expect_ident()?;
        let mut args = Vec::new();
        if self.kind() == TokenKind::Lt {
            self.bump();
            while self.kind() != TokenKind::Gt && self.kind() != TokenKind::Eof {
                if self.kind() == TokenKind::IntLit {
                    let t = self.bump();
                    args.push(TypeExpr { name: self.text(t).to_string(), args: vec![], region: None, span: t.span() });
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
        let sp = self.cur().span();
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
            TokenKind::KwMatch => {
                self.bump();
                let scrutinee = self.parse_expr(0)?;
                self.expect(TokenKind::LBrace)?;
                let mut arms = Vec::new();
                while self.kind() != TokenKind::RBrace && self.kind() != TokenKind::Eof {
                    let asp = self.cur().span();
                    let pat = if self.kind() == TokenKind::Ident && self.text(self.cur()) == "_" {
                        self.bump();
                        MatchPat::Wildcard
                    } else if self.kind() == TokenKind::IntLit || self.kind() == TokenKind::Minus {
                        let neg = if self.kind() == TokenKind::Minus { self.bump(); true } else { false };
                        let it = self.expect(TokenKind::IntLit)?;
                        let v = parse_u64_lit(self.text(it)).unwrap_or(0) as i64;
                        MatchPat::Int(if neg { v.wrapping_neg() } else { v })
                    } else {
                        let (first, _) = self.expect_ident()?;
                        if self.kind() == TokenKind::ColonColon {
                            self.bump();
                            let (variant, _) = self.expect_ident()?;
                            MatchPat::Variant { enum_name: Some(first), variant }
                        } else {
                            MatchPat::Variant { enum_name: None, variant: first }
                        }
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

    fn parse_expr(&mut self, min_bp: u8) -> Option<ExprId> {
        let mut lhs = self.parse_prefix()?;
        loop {
            // Postfix: .field, .method(...), [idx], as Type
            match self.kind() {
                TokenKind::Dot => {
                    let sp = self.bump().span();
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
                    let sp = self.bump().span();
                    let index = self.parse_expr(0)?;
                    self.expect(TokenKind::RBracket)?;
                    lhs = self.arena.push_expr(ExprKind::Index { base: lhs, index }, sp);
                    continue;
                }
                TokenKind::KwAs => {
                    if 13 < min_bp { break; }
                    let sp = self.bump().span();
                    let ty = self.parse_type()?;
                    lhs = self.arena.push_expr(ExprKind::Cast { expr: lhs, ty }, sp);
                    continue;
                }
                _ => {}
            }

            let Some((op, lbp, rbp)) = infix_bp(self.kind()) else { break; };
            if lbp < min_bp { break; }
            let sp = self.bump().span();
            let rhs = self.parse_expr(rbp)?;
            lhs = self.arena.push_expr(ExprKind::Binary { op, lhs, rhs }, sp);
        }
        Some(lhs)
    }

    fn parse_prefix(&mut self) -> Option<ExprId> {
        let t = self.cur();
        let sp = t.span();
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
                        break;
                    } else if let Some((seg, _)) = self.expect_ident() {
                        name.push_str("::");
                        name.push_str(&seg);
                    }
                }
                if self.kind() == TokenKind::LParen {
                    self.bump();
                    let mut args = Vec::new();
                    while self.kind() != TokenKind::RParen && self.kind() != TokenKind::Eof {
                        args.push(self.parse_expr(0)?);
                        if self.kind() == TokenKind::Comma { self.bump(); } else { break; }
                    }
                    self.expect(TokenKind::RParen)?;
                    Some(self.arena.push_expr(ExprKind::Call { callee: name, type_args, args }, sp))
                } else if self.kind() == TokenKind::LBrace && name.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false) {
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
                    Some(self.arena.push_expr(ExprKind::StructLit { name, fields }, sp))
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
    for suf in ["u64", "i64", "u32", "i32", "u8"] {
        if let Some(num) = s.strip_suffix(suf) {
            return parse_u64_lit(num).map(|v| (v, Some(suf.to_string())));
        }
    }
    parse_u64_lit(s).map(|v| (v, None))
}
