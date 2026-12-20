// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-copy byte-slice arena lexer for Raisin (unified .rsn systems + theorem + @test grammar).

use crate::diag::{Diagnostic, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    // 25 Keywords (22 systems + 3 theorem/proof keywords)
    KwModule, KwFn, KwStruct, KwEnum, KwLet, KwMut, KwInout,
    KwIf, KwElse, KwFor, KwIn, KwWhile, KwMatch, KwReturn,
    KwRequires, KwEnsures, KwInvariant, KwLease, KwEffect,
    KwArena, KwSimd, KwExtern,
    KwTheorem, KwBy, KwForall,
    // Extra contextual literals/ops
    KwTrue, KwFalse, KwAs,
    // Literals & Identifiers
    Ident, IntLit, FloatLit, StrLit,
    // Punctuation & Delimiters
    LParen, RParen, LBrace, RBrace, LBracket, RBracket,
    Comma, Semi, Colon, ColonColon, ColonEq, Turnstile, Dot, DotDot, DotDotEq, Arrow, FatArrow, At, Hash,
    // Operators
    Plus, Minus, Star, Slash, Percent,
    PlusWrap, MinusWrap, StarWrap,
    Amp, Pipe, Caret, Tilde, Shl, Shr,
    Eq, EqEq, Ne, Lt, Le, Gt, Ge,
    AndAnd, OrOr, Bang,
    PlusEq, MinusEq, StarEq, AmpEq, PipeEq, CaretEq,
    Eof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub start: u32,
    pub len: u32,
    pub line: u32,
    pub col: u32,
}

impl Token {
    #[inline]
    pub fn slice<'a>(&self, src: &'a str) -> &'a str {
        let s = self.start as usize;
        &src[s..s + self.len as usize]
    }
    #[inline]
    pub fn span(&self) -> Span {
        Span::new(self.start, self.start + self.len, self.line, self.col)
    }
}

pub fn lex(src: &str) -> Result<Vec<Token>, Vec<Diagnostic>> {
    let b = src.as_bytes();
    let n = b.len();
    let mut i = 0usize;
    let mut line = 1u32;
    let mut col = 1u32;
    let mut out = Vec::with_capacity((n / 5).max(32));
    let mut errs = Vec::new();

    while i < n {
        let c = b[i];
        // Fast-path whitespace skip
        if c == b' ' || c == b'\t' || c == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if c == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        // Comments
        if c == b'/' && i + 1 < n && b[i + 1] == b'/' {
            i += 2;
            col += 2;
            while i < n && b[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        if c == b'/' && i + 1 < n && b[i + 1] == b'*' {
            let sl = line;
            let sc = col;
            let st = i as u32;
            i += 2;
            col += 2;
            let mut closed = false;
            while i + 1 < n {
                if b[i] == b'*' && b[i + 1] == b'/' {
                    i += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if b[i] == b'\n' { line += 1; col = 1; } else { col += 1; }
                i += 1;
            }
            if !closed {
                errs.push(Diagnostic::err("E_LEX_UNTERM_COMMENT", "unterminated block comment", Span::new(st, i as u32, sl, sc)));
            }
            continue;
        }

        let start = i as u32;
        let sc = col;

        // Identifiers & Keywords
        if c.is_ascii_alphabetic() || c == b'_' {
            i += 1;
            col += 1;
            while i < n && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
                col += 1;
            }
            let word = &b[start as usize..i];
            let kind = match word {
                b"module" => TokenKind::KwModule,
                b"fn" => TokenKind::KwFn,
                b"struct" => TokenKind::KwStruct,
                b"enum" => TokenKind::KwEnum,
                b"let" => TokenKind::KwLet,
                b"mut" => TokenKind::KwMut,
                b"inout" => TokenKind::KwInout,
                b"if" => TokenKind::KwIf,
                b"else" => TokenKind::KwElse,
                b"for" => TokenKind::KwFor,
                b"in" => TokenKind::KwIn,
                b"while" => TokenKind::KwWhile,
                b"match" => TokenKind::KwMatch,
                b"return" => TokenKind::KwReturn,
                b"requires" => TokenKind::KwRequires,
                b"ensures" => TokenKind::KwEnsures,
                b"invariant" => TokenKind::KwInvariant,
                b"lease" => TokenKind::KwLease,
                b"effect" => TokenKind::KwEffect,
                b"arena" => TokenKind::KwArena,
                b"simd" => TokenKind::KwSimd,
                b"extern" => TokenKind::KwExtern,
                b"theorem" => TokenKind::KwTheorem,
                b"by" => TokenKind::KwBy,
                b"forall" => TokenKind::KwForall,
                b"true" => TokenKind::KwTrue,
                b"false" => TokenKind::KwFalse,
                b"as" => TokenKind::KwAs,
                _ => TokenKind::Ident,
            };
            out.push(Token { kind, start, len: i as u32 - start, line, col: sc });
            continue;
        }

        // Numbers (hex / dec / float)
        if c.is_ascii_digit() {
            let mut is_float = false;
            if c == b'0' && i + 1 < n && (b[i + 1] == b'x' || b[i + 1] == b'X') {
                i += 2; col += 2;
                while i < n && (b[i].is_ascii_hexdigit() || b[i] == b'_') { i += 1; col += 1; }
            } else if c == b'0' && i + 1 < n && (b[i + 1] == b'b' || b[i + 1] == b'B') {
                i += 2; col += 2;
                while i < n && (b[i] == b'0' || b[i] == b'1' || b[i] == b'_') { i += 1; col += 1; }
            } else {
                while i < n && (b[i].is_ascii_digit() || b[i] == b'_') { i += 1; col += 1; }
                if i + 1 < n && b[i] == b'.' && b[i + 1].is_ascii_digit() {
                    is_float = true;
                    i += 1; col += 1;
                    while i < n && (b[i].is_ascii_digit() || b[i] == b'_') { i += 1; col += 1; }
                }
                if i < n && (b[i] == b'e' || b[i] == b'E') {
                    is_float = true;
                    i += 1; col += 1;
                    if i < n && (b[i] == b'+' || b[i] == b'-') { i += 1; col += 1; }
                    while i < n && (b[i].is_ascii_digit() || b[i] == b'_') { i += 1; col += 1; }
                }
            }
            // Optional type suffix like f32, u64, i32 (also consume trailing ident chars so malformed suffixes are rejected)
            if i < n && (b[i].is_ascii_alphabetic() || b[i] == b'_') {
                if b[i] == b'f' { is_float = true; }
                while i < n && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1; col += 1; }
            }
            out.push(Token {
                kind: if is_float { TokenKind::FloatLit } else { TokenKind::IntLit },
                start,
                len: i as u32 - start,
                line,
                col: sc,
            });
            continue;
        }

        // String literal
        if c == b'"' {
            i += 1; col += 1;
            let mut closed = false;
            while i < n {
                if b[i] == b'\\' && i + 1 < n {
                    i += 2; col += 2;
                    continue;
                }
                if b[i] == b'"' {
                    i += 1; col += 1;
                    closed = true;
                    break;
                }
                if b[i] == b'\n' { line += 1; col = 1; } else { col += 1; }
                i += 1;
            }
            if !closed {
                errs.push(Diagnostic::err("E_LEX_UNTERM_STR", "unterminated string literal", Span::new(start, i as u32, line, sc)));
            } else {
                out.push(Token { kind: TokenKind::StrLit, start, len: i as u32 - start, line, col: sc });
            }
            continue;
        }

        // Multi-char and single-char operators/punctuation
        let next = if i + 1 < n { b[i + 1] } else { 0 };
        let (kind, adv) = match (c, next) {
            (b'+', b'%') => (TokenKind::PlusWrap, 2),
            (b'-', b'%') => (TokenKind::MinusWrap, 2),
            (b'*', b'%') => (TokenKind::StarWrap, 2),
            (b'+', b'=') => (TokenKind::PlusEq, 2),
            (b'-', b'=') => (TokenKind::MinusEq, 2),
            (b'*', b'=') => (TokenKind::StarEq, 2),
            (b'&', b'=') => (TokenKind::AmpEq, 2),
            (b'|', b'=') => (TokenKind::PipeEq, 2),
            (b'^', b'=') => (TokenKind::CaretEq, 2),
            (b'-', b'>') => (TokenKind::Arrow, 2),
            (b'=', b'>') => (TokenKind::FatArrow, 2),
            (b'=', b'=') => (TokenKind::EqEq, 2),
            (b'!', b'=') => (TokenKind::Ne, 2),
            (b'<', b'=') => (TokenKind::Le, 2),
            (b'>', b'=') => (TokenKind::Ge, 2),
            (b'<', b'<') => (TokenKind::Shl, 2),
            (b'>', b'>') => (TokenKind::Shr, 2),
            (b'&', b'&') => (TokenKind::AndAnd, 2),
            (b'|', b'|') => (TokenKind::OrOr, 2),
            (b'|', b'-') => (TokenKind::Turnstile, 2),
            (b':', b':') => (TokenKind::ColonColon, 2),
            (b':', b'=') => (TokenKind::ColonEq, 2),
            (b'.', b'.') => {
                if i + 2 < n && b[i + 2] == b'=' {
                    (TokenKind::DotDotEq, 3)
                } else {
                    (TokenKind::DotDot, 2)
                }
            }
            (b'(', _) => (TokenKind::LParen, 1),
            (b')', _) => (TokenKind::RParen, 1),
            (b'{', _) => (TokenKind::LBrace, 1),
            (b'}', _) => (TokenKind::RBrace, 1),
            (b'[', _) => (TokenKind::LBracket, 1),
            (b']', _) => (TokenKind::RBracket, 1),
            (b',', _) => (TokenKind::Comma, 1),
            (b';', _) => (TokenKind::Semi, 1),
            (b':', _) => (TokenKind::Colon, 1),
            (b'.', _) => (TokenKind::Dot, 1),
            (b'@', _) => (TokenKind::At, 1),
            (b'#', _) => (TokenKind::Hash, 1),
            (b'+', _) => (TokenKind::Plus, 1),
            (b'-', _) => (TokenKind::Minus, 1),
            (b'*', _) => (TokenKind::Star, 1),
            (b'/', _) => (TokenKind::Slash, 1),
            (b'%', _) => (TokenKind::Percent, 1),
            (b'&', _) => (TokenKind::Amp, 1),
            (b'|', _) => (TokenKind::Pipe, 1),
            (b'^', _) => (TokenKind::Caret, 1),
            (b'~', _) => (TokenKind::Tilde, 1),
            (b'=', _) => (TokenKind::Eq, 1),
            (b'<', _) => (TokenKind::Lt, 1),
            (b'>', _) => (TokenKind::Gt, 1),
            (b'!', _) => (TokenKind::Bang, 1),
            _ => {
                errs.push(Diagnostic::err(
                    "E_LEX_UNEXPECTED",
                    format!("unexpected character '{}'", c as char),
                    Span::new(start, start + 1, line, sc),
                ));
                i += 1;
                col += 1;
                continue;
            }
        };
        i += adv;
        col += adv as u32;
        out.push(Token { kind, start, len: adv as u32, line, col: sc });
    }

    out.push(Token { kind: TokenKind::Eof, start: n as u32, len: 0, line, col });
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}
