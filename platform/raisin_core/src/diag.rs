// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Structured JSON-ready diagnostics and source spans for Raisin Ring-0.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
}

impl Span {
    pub const fn new(start: u32, end: u32, line: u32, col: u32) -> Self {
        Self { start, end, line, col }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub message: String,
    pub fix_hint: Option<String>,
    pub span: Span,
}

impl Diagnostic {
    pub fn err(code: &'static str, message: impl Into<String>, span: Span) -> Self {
        Self { code, message: message.into(), fix_hint: None, span }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.fix_hint = Some(hint.into());
        self
    }

    pub fn to_json(&self) -> String {
        let msg = escape_json(&self.message);
        match &self.fix_hint {
            Some(h) => format!(
                "{{\"code\":\"{}\",\"line\":{},\"col\":{},\"message\":\"{}\",\"fix_hint\":\"{}\"}}",
                self.code, self.span.line, self.span.col, msg, escape_json(h)
            ),
            None => format!(
                "{{\"code\":\"{}\",\"line\":{},\"col\":{},\"message\":\"{}\"}}",
                self.code, self.span.line, self.span.col, msg
            ),
        }
    }
}

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
