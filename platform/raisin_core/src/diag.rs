// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Structured JSON-ready diagnostics, multi-file SourceMap, caret renderer, and source spans for Raisin Ring-0.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
    pub file_id: u32,
}

impl Span {
    pub const fn new(start: u32, end: u32, line: u32, col: u32) -> Self {
        Self { start, end, line, col, file_id: 0 }
    }

    pub const fn with_file(file_id: u32, start: u32, end: u32, line: u32, col: u32) -> Self {
        Self { start, end, line, col, file_id }
    }

    pub const fn in_file(self, file_id: u32) -> Self {
        Self { file_id, ..self }
    }
}

#[derive(Debug, Clone, Default)]
pub struct SourceFile {
    pub path: String,
    pub source: String,
}

#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    pub files: Vec<SourceFile>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self { files: Vec::new() }
    }

    pub fn add_file(&mut self, path: impl Into<String>, source: impl Into<String>) -> u32 {
        let id = self.files.len() as u32;
        self.files.push(SourceFile { path: path.into(), source: source.into() });
        id
    }

    pub fn single(path: impl Into<String>, source: impl Into<String>) -> Self {
        let mut sm = Self::new();
        sm.add_file(path, source);
        sm
    }

    pub fn get(&self, file_id: u32) -> Option<&SourceFile> {
        self.files.get(file_id as usize)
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
        let fix_hint = default_fix_hint(code).map(str::to_string);
        Self { code, message: message.into(), fix_hint, span }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.fix_hint = Some(hint.into());
        self
    }

    pub fn to_json(&self) -> String {
        let msg = escape_json(&self.message);
        match &self.fix_hint {
            Some(h) => format!(
                "{{\"code\":\"{}\",\"file_id\":{},\"line\":{},\"col\":{},\"message\":\"{}\",\"fix_hint\":\"{}\"}}",
                self.code, self.span.file_id, self.span.line, self.span.col, msg, escape_json(h)
            ),
            None => format!(
                "{{\"code\":\"{}\",\"file_id\":{},\"line\":{},\"col\":{},\"message\":\"{}\"}}",
                self.code, self.span.file_id, self.span.line, self.span.col, msg
            ),
        }
    }

    pub fn format_with_source(&self, map: &SourceMap) -> String {
        let mut out = format!("error[{}]: {}\n", self.code, self.message);
        if let Some(sf) = map.get(self.span.file_id) {
            out.push_str(&format!(" --> {}:{}:{}\n", sf.path, self.span.line, self.span.col));
            if self.span.line > 0 {
                if let Some(line_str) = sf.source.lines().nth((self.span.line - 1) as usize) {
                    let lnum = self.span.line.to_string();
                    let pad = " ".repeat(lnum.len());
                    out.push_str(&format!("{} |\n", pad));
                    out.push_str(&format!("{} | {}\n", lnum, line_str));
                    let col0 = self.span.col.saturating_sub(1) as usize;
                    let span_len = self.span.end.saturating_sub(self.span.start).max(1) as usize;
                    let max_caret = line_str.len().saturating_sub(col0).max(1);
                    let width = span_len.min(max_caret).max(1);
                    let carets = if width <= 1 { "^".to_string() } else { format!("^{}", "~".repeat(width - 1)) };
                    out.push_str(&format!("{} | {}{}\n", pad, " ".repeat(col0), carets));
                }
            }
        } else {
            out.push_str(&format!(" --> <input>:{}:{}\n", self.span.line, self.span.col));
        }
        if let Some(h) = &self.fix_hint {
            out.push_str(&format!("  = help: {}\n", h));
        }
        out
    }
}

pub fn default_fix_hint(code: &str) -> Option<&'static str> {
    match code {
        "E_BOUNDS_UNPROVEN" => Some("Add `requires(s.len >= n)` or guard index with `if i < s.len { ... }` (or use `@verify(checked)`)."),
        "E_SIMD_BOUNDS_UNPROVEN" => Some("Prove `i + VL <= s.len` via `requires(s.len >= n)` and loop bound `0..n - VL` or `@verify(checked)`."),
        "E_SUBSLICE_BOUNDS_UNPROVEN" => Some("Prove `lo <= hi && hi <= s.len` via `requires(...)` or an `if` guard (or use `@verify(checked)`)."),
        "E_ARITH_OVERFLOW" => Some("Use wrapping operators `+%`, `-%`, `*%` or add `requires(...)` bounds."),
        "E_DIV_BY_ZERO_POSSIBLE" => Some("Add `requires(d > 0)` or guard with `if d != 0 { ... }`."),
        "E_ARENA_USE_AFTER_RESET" => Some("Do not use slices/tables allocated from an arena after `arena.reset()`."),
        "E_ARENA_ESCAPE" => Some("Pass `a: inout Arena` from the caller and annotate the return type with `@a`."),
        "E_LEASE_RESET" => Some("Move `arena.reset()` outside the active `lease(...) { ... }` scope."),
        "E_ALIAS_DUPLICATE_INOUT" => Some("Pass distinct non-aliasing slices/arenas to `inout` parameters or prove disjointness with `disjoint_check(a, b);`."),
        "E_ALIAS_EXTERN_UNCHECKED" => Some("Insert `disjoint_check(a, b);` before passing potentially aliasing slices to an `inout` parameter."),
        "E_EFFECT_VIOLATION" => Some("Elevate the caller's `effect(mem)` / `effect(io)` annotation or keep the callee `effect(pure)`."),
        "E_IMMUT_SLICE" => Some("Change the parameter type from `Slice<T>` to `MutSlice<T>` to allow writes."),
        "E_IMPORT_CYCLE" => Some("Break the circular `import` dependency by moving shared types/helpers into a lower module."),
        "E_EXTERN_ABI_UNSUPPORTED" => Some("Use primitive scalars, `Slice<T>`, `MutSlice<T>`, or `Arena` at `extern \"C\"` boundaries."),
        "E_MATCH_NON_EXHAUSTIVE" => Some("Add the missing enum variant arm(s) or a trailing `_ => { ... }` wildcard arm."),
        "E_UNUSED_MUST_USE" => Some("Bind the return value (or explicitly discard with `let _ = ...;`)."),
        "E_NO_MAIN" => Some("Add `fn main() -> u64` for executables, or pass `--emit obj` for libraries / `raisin test` for test modules."),
        "E_CONTRACT_UNSUPPORTED" => Some("Use supported contract forms (`var`, `s.len`, `self.field`, `self.field.len`, constants, or non-wrapping arithmetic)."),
        _ => None,
    }
}

/// Render a deduplicated sequence of diagnostics with source carets (preserving first-seen order).
pub fn render_diagnostics(errs: &[Diagnostic], map: &SourceMap) -> String {
    let mut out = String::new();
    let mut seen: std::collections::HashSet<(&'static str, u32, u32, u32, &str)> =
        std::collections::HashSet::with_capacity(errs.len());
    for d in errs {
        let key = (d.code, d.span.file_id, d.span.line, d.span.col, d.message.as_str());
        if seen.insert(key) {
            out.push_str(&d.format_with_source(map));
        }
    }
    out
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
