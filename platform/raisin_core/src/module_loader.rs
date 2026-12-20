// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Canonical-path topological DAG multi-file `import` loader & `SourceMap` builder for Raisin v0.3.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use crate::ast::*;
use crate::diag::{Diagnostic, SourceMap, Span};
use crate::lexer::lex_with_file;
use crate::parser::parse_with_file;

#[derive(Debug, Clone)]
pub struct LoadedProgram {
    pub ast: AstArena,
    pub source_map: SourceMap,
    /// Canonicalized paths in topological dependency order (dependencies first, entry module last).
    pub topo_files: Vec<PathBuf>,
}

/// Auto-locate the `stdlib/` directory by walking upward from `start_dir` (then CWD).
pub fn find_stdlib_dir(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = Some(start_dir);
    while let Some(d) = cur {
        let cand = d.join("stdlib");
        if cand.is_dir() {
            return Some(cand);
        }
        cur = d.parent();
    }
    if let Ok(cwd) = std::env::current_dir() {
        let mut cur = Some(cwd.as_path());
        while let Some(d) = cur {
            let cand = d.join("stdlib");
            if cand.is_dir() {
                return Some(cand);
            }
            cur = d.parent();
        }
    }
    None
}

/// Load a `.rsn` entry file and all transitive `import`ed modules into a single merged `AstArena` + `SourceMap`.
/// - Deduplicates diamond imports via canonicalized absolute paths.
/// - Detects circular imports and emits `E_IMPORT_CYCLE`.
/// - Preserves accurate `Span.file_id` across every imported AST node for cross-file caret diagnostics.
pub fn load_program_from_file(entry: &Path, stdlib_override: Option<&Path>) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    let mut sm = SourceMap::new();
    let canon_entry = std::fs::canonicalize(entry).map_err(|e| {
        (vec![Diagnostic::err("E_IMPORT_NOT_FOUND", format!("cannot open '{}': {}", entry.display(), e), Span::default())], sm.clone())
    })?;
    let stdlib_dir = stdlib_override
        .map(PathBuf::from)
        .or_else(|| canon_entry.parent().and_then(find_stdlib_dir));

    let mut state = LoaderState {
        stdlib_dir,
        source_map: sm,
        parsed: HashMap::new(),
        visiting: Vec::new(),
        visited: HashSet::new(),
        topo: Vec::new(),
        errs: Vec::new(),
    };

    state.visit_file(&canon_entry, Span::default(), None);
    sm = state.source_map;
    if !state.errs.is_empty() {
        return Err((state.errs, sm));
    }

    let merged = merge_modules(&state.topo, &state.parsed, &canon_entry);
    Ok(LoadedProgram {
        ast: merged,
        source_map: sm,
        topo_files: state.topo,
    })
}

/// Virtual in-memory graph loader for deterministic unit tests (e.g., diamond dedup & import cycle tests).
pub fn load_program_virtual(
    entry_key: &str,
    files: &BTreeMap<String, String>,
) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    let mut sm = SourceMap::new();
    let mut parsed: HashMap<String, (u32, AstArena)> = HashMap::new();
    let mut visiting: Vec<String> = Vec::new();
    let mut visited: HashSet<String> = HashSet::new();
    let mut topo: Vec<String> = Vec::new();
    let mut errs: Vec<Diagnostic> = Vec::new();

    fn resolve_virtual(cur: &str, imp: &ImportDecl) -> String {
        if imp.path.first().map(String::as_str) == Some("stdlib") {
            let mut s = imp.path.join("/");
            if !s.ends_with(".rsn") { s.push_str(".rsn"); }
            return s;
        }
        let dir = cur.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
        let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
        for seg in &imp.path {
            match seg.as_str() {
                "." => {}
                ".." => { parts.pop(); }
                s => parts.push(s),
            }
        }
        let mut joined = parts.join("/");
        if !joined.ends_with(".rsn") { joined.push_str(".rsn"); }
        joined
    }

    fn dfs(
        key: &str,
        imp_span: Span,
        files: &BTreeMap<String, String>,
        sm: &mut SourceMap,
        parsed: &mut HashMap<String, (u32, AstArena)>,
        visiting: &mut Vec<String>,
        visited: &mut HashSet<String>,
        topo: &mut Vec<String>,
        errs: &mut Vec<Diagnostic>,
    ) {
        if visiting.iter().any(|k| k == key) {
            errs.push(Diagnostic::err(
                "E_IMPORT_CYCLE",
                format!("circular import detected involving '{}'", key),
                imp_span,
            ));
            return;
        }
        if visited.contains(key) {
            return;
        }
        let Some(src) = files.get(key) else {
            errs.push(Diagnostic::err(
                "E_IMPORT_NOT_FOUND",
                format!("imported module '{}' not found", key),
                imp_span,
            ));
            return;
        };
        let fid = sm.add_file(key.to_string(), src.clone());
        let toks = match lex_with_file(src, fid) {
            Ok(t) => t,
            Err(mut e) => { errs.append(&mut e); return; }
        };
        let arena = match parse_with_file(src, &toks, fid) {
            Ok(a) => a,
            Err(mut e) => { errs.append(&mut e); return; }
        };
        let imports = arena.imports.clone();
        parsed.insert(key.to_string(), (fid, arena));
        visiting.push(key.to_string());
        for imp in &imports {
            let target = resolve_virtual(key, imp);
            dfs(&target, imp.span, files, sm, parsed, visiting, visited, topo, errs);
        }
        visiting.pop();
        visited.insert(key.to_string());
        topo.push(key.to_string());
    }

    dfs(entry_key, Span::default(), files, &mut sm, &mut parsed, &mut visiting, &mut visited, &mut topo, &mut errs);
    if !errs.is_empty() {
        return Err((errs, sm));
    }
    let topo_paths: Vec<PathBuf> = topo.iter().map(PathBuf::from).collect();
    let parsed_paths: HashMap<PathBuf, (u32, AstArena)> = parsed.into_iter().map(|(k, v)| (PathBuf::from(k), v)).collect();
    let merged = merge_modules(&topo_paths, &parsed_paths, Path::new(entry_key));
    Ok(LoadedProgram {
        ast: merged,
        source_map: sm,
        topo_files: topo_paths,
    })
}

struct LoaderState {
    stdlib_dir: Option<PathBuf>,
    source_map: SourceMap,
    parsed: HashMap<PathBuf, (u32, AstArena)>,
    visiting: Vec<PathBuf>,
    visited: HashSet<PathBuf>,
    topo: Vec<PathBuf>,
    errs: Vec<Diagnostic>,
}

impl LoaderState {
    fn resolve_import(&self, cur_file: &Path, imp: &ImportDecl) -> Option<PathBuf> {
        let cur_dir = cur_file.parent().unwrap_or_else(|| Path::new("."));
        if !imp.is_relative && imp.path.first().map(String::as_str) == Some("stdlib") {
            let std_root = self.stdlib_dir.as_ref()?;
            let mut p = std_root.clone();
            for seg in imp.path.iter().skip(1) {
                p.push(seg);
            }
            if p.extension().is_none() {
                p.set_extension("rsn");
            }
            return std::fs::canonicalize(&p).ok();
        }
        let mut p = cur_dir.to_path_buf();
        for seg in &imp.path {
            match seg.as_str() {
                "." => {}
                ".." => { p.pop(); }
                other => p.push(other),
            }
        }
        if p.extension().is_none() {
            p.set_extension("rsn");
        }
        if let Ok(c) = std::fs::canonicalize(&p) {
            return Some(c);
        }
        // Fallback: check under stdlib_dir if non-relative
        if !imp.is_relative {
            if let Some(std_root) = &self.stdlib_dir {
                let mut sp = std_root.clone();
                for seg in &imp.path { sp.push(seg); }
                if sp.extension().is_none() { sp.set_extension("rsn"); }
                if let Ok(c) = std::fs::canonicalize(&sp) {
                    return Some(c);
                }
            }
        }
        None
    }

    fn visit_file(&mut self, canon: &Path, imp_span: Span, _alias: Option<&str>) {
        if self.visiting.iter().any(|p| p == canon) {
            self.errs.push(Diagnostic::err(
                "E_IMPORT_CYCLE",
                format!("circular import detected involving '{}'", canon.display()),
                imp_span,
            ));
            return;
        }
        if self.visited.contains(canon) {
            return;
        }
        let src = match std::fs::read_to_string(canon) {
            Ok(s) => s,
            Err(e) => {
                self.errs.push(Diagnostic::err(
                    "E_IMPORT_NOT_FOUND",
                    format!("cannot read '{}': {}", canon.display(), e),
                    imp_span,
                ));
                return;
            }
        };
        let fid = self.source_map.add_file(canon.display().to_string(), src.clone());
        let toks = match lex_with_file(&src, fid) {
            Ok(t) => t,
            Err(mut e) => { self.errs.append(&mut e); return; }
        };
        let arena = match parse_with_file(&src, &toks, fid) {
            Ok(a) => a,
            Err(mut e) => { self.errs.append(&mut e); return; }
        };
        let imports = arena.imports.clone();
        self.parsed.insert(canon.to_path_buf(), (fid, arena));
        self.visiting.push(canon.to_path_buf());
        for imp in &imports {
            match self.resolve_import(canon, imp) {
                Some(target) => self.visit_file(&target, imp.span, imp.alias.as_deref()),
                None => {
                    self.errs.push(Diagnostic::err(
                        "E_IMPORT_NOT_FOUND",
                        format!("cannot resolve import '{}' from '{}'", imp.path.join("::"), canon.display()),
                        imp.span,
                    ));
                }
            }
        }
        self.visiting.pop();
        self.visited.insert(canon.to_path_buf());
        self.topo.push(canon.to_path_buf());
    }
}

/// Merge topologically sorted `AstArena`s into one flat `AstArena` by rebasing `ExprId`/`StmtId` offsets.
/// Qualified calls like `str::eq(...)` or `alias::foo(...)` are resolved cleanly when `foo` is defined in module `str`.
fn merge_modules(
    topo: &[PathBuf],
    parsed: &HashMap<PathBuf, (u32, AstArena)>,
    entry_path: &Path,
) -> AstArena {
    let mut out = AstArena::default();
    if let Some((_, entry_ast)) = parsed.get(entry_path) {
        out.module_name = entry_ast.module_name.clone();
        out.module_attrs = entry_ast.module_attrs.clone();
    }

    // Map `(module_qualifier, fn_name)` -> unqualified `fn_name` for rewriting `mod::fn(...)` calls.
    let mut qual_fn_map: HashMap<String, String> = HashMap::new();
    let mut qual_const_map: HashMap<String, String> = HashMap::new();
    let mut seen_theorems: HashSet<String> = HashSet::new();

    for path in topo {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        let mod_tail = ast.module_name.rsplit("::").next().unwrap_or(&ast.module_name).to_string();
        let file_stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("").to_string();
        for f in &ast.funcs {
            if !mod_tail.is_empty() {
                qual_fn_map.insert(format!("{}::{}", mod_tail, f.name), f.name.clone());
            }
            if !file_stem.is_empty() {
                qual_fn_map.insert(format!("{}::{}", file_stem, f.name), f.name.clone());
            }
        }
        for c in &ast.consts {
            if !mod_tail.is_empty() {
                qual_const_map.insert(format!("{}::{}", mod_tail, c.name), c.name.clone());
            }
            if !file_stem.is_empty() {
                qual_const_map.insert(format!("{}::{}", file_stem, c.name), c.name.clone());
            }
        }
    }
    // Also register explicit `import ... as alias;` aliases.
    for path in topo {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        for imp in &ast.imports {
            if let Some(alias) = &imp.alias {
                if let Some(last) = imp.path.last() {
                    let prefix = format!("{}::", last);
                    let extra: Vec<(String, String)> = qual_fn_map.iter()
                        .filter(|(k, _)| k.starts_with(&prefix))
                        .map(|(k, v)| (format!("{}::{}", alias, &k[prefix.len()..]), v.clone()))
                        .collect();
                    for (k, v) in extra { qual_fn_map.insert(k, v); }
                    let extra_c: Vec<(String, String)> = qual_const_map.iter()
                        .filter(|(k, _)| k.starts_with(&prefix))
                        .map(|(k, v)| (format!("{}::{}", alias, &k[prefix.len()..]), v.clone()))
                        .collect();
                    for (k, v) in extra_c { qual_const_map.insert(k, v); }
                }
            }
        }
    }

    for path in topo {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        let e_off = out.exprs.len() as u32;
        let s_off = out.stmts.len() as u32;
        let is_entry = path == entry_path;

        for e in &ast.exprs {
            out.exprs.push(rebase_expr(e, e_off, &qual_fn_map, &qual_const_map));
        }
        for s in &ast.stmts {
            out.stmts.push(rebase_stmt(s, e_off, s_off));
        }
        for c in &ast.consts {
            let mut c2 = c.clone();
            c2.value += e_off;
            out.consts.push(c2);
        }
        for st in &ast.structs {
            out.structs.push(st.clone());
        }
        for en in &ast.enums {
            out.enums.push(en.clone());
        }
        for ex in &ast.externs {
            out.externs.push(ex.clone());
        }
        for f in &ast.funcs {
            let mut f2 = f.clone();
            // Imported helper tests should not fire as entry-module `@test` unless entry file itself
            if !is_entry {
                f2.attrs.retain(|a| !matches!(a, Attr::Test(_) | Attr::ExpectTrap(_) | Attr::ExpectErr { .. }));
            }
            for r in &mut f2.requires { *r += e_off; }
            for e in &mut f2.ensures { *e += e_off; }
            for s in &mut f2.body { *s += s_off; }
            out.funcs.push(f2);
        }
        for th in &ast.theorems {
            // Deduplicate imported theorems cleanly across multi-file DAGs
            if !seen_theorems.insert(th.name.clone()) {
                continue;
            }
            let mut th2 = th.clone();
            if let TheoremGoal::Eq { ref mut lhs, ref mut rhs } = th2.goal {
                *lhs += e_off;
                *rhs += e_off;
            }
            out.theorems.push(th2);
        }
    }
    out
}

fn rebase_expr(
    node: &ExprNode,
    e_off: u32,
    qual_fn_map: &HashMap<String, String>,
    qual_const_map: &HashMap<String, String>,
) -> ExprNode {
    let kind = match &node.kind {
        ExprKind::IntLit { value, suffix } => ExprKind::IntLit { value: *value, suffix: suffix.clone() },
        ExprKind::FloatLit { value, is_f32 } => ExprKind::FloatLit { value: *value, is_f32: *is_f32 },
        ExprKind::BoolLit(b) => ExprKind::BoolLit(*b),
        ExprKind::ByteStrLit(v) => ExprKind::ByteStrLit(v.clone()),
        ExprKind::Ident(s) => {
            if let Some(target) = qual_const_map.get(s) {
                ExprKind::Ident(target.clone())
            } else {
                ExprKind::Ident(s.clone())
            }
        }
        ExprKind::Unary { op, expr } => ExprKind::Unary { op: *op, expr: expr + e_off },
        ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary { op: *op, lhs: lhs + e_off, rhs: rhs + e_off },
        ExprKind::Cast { expr, ty } => ExprKind::Cast { expr: expr + e_off, ty: ty.clone() },
        ExprKind::Call { callee, type_args, args } => {
            let resolved = qual_fn_map.get(callee).cloned().unwrap_or_else(|| callee.clone());
            ExprKind::Call {
                callee: resolved,
                type_args: type_args.clone(),
                args: args.iter().map(|a| a + e_off).collect(),
            }
        }
        ExprKind::MethodCall { receiver, method, type_args, args } => ExprKind::MethodCall {
            receiver: receiver + e_off,
            method: method.clone(),
            type_args: type_args.clone(),
            args: args.iter().map(|a| a + e_off).collect(),
        },
        ExprKind::Field { base, field } => ExprKind::Field { base: base + e_off, field: field.clone() },
        ExprKind::Index { base, index } => ExprKind::Index { base: base + e_off, index: index + e_off },
        ExprKind::SubSlice { base, lo, hi } => ExprKind::SubSlice { base: base + e_off, lo: lo + e_off, hi: hi + e_off },
        ExprKind::StructLit { name, type_args, fields } => ExprKind::StructLit {
            name: name.clone(),
            type_args: type_args.clone(),
            fields: fields.iter().map(|(k, v)| (k.clone(), v + e_off)).collect(),
        },
    };
    ExprNode { kind, span: node.span }
}

fn rebase_stmt(node: &StmtNode, e_off: u32, s_off: u32) -> StmtNode {
    let kind = match &node.kind {
        StmtKind::Let { name, is_mut, ty, value } => StmtKind::Let {
            name: name.clone(), is_mut: *is_mut, ty: ty.clone(), value: value + e_off,
        },
        StmtKind::Assign { target, op, value } => StmtKind::Assign {
            target: target + e_off, op: *op, value: value + e_off,
        },
        StmtKind::If { cond, then_body, else_body } => StmtKind::If {
            cond: cond + e_off,
            then_body: then_body.iter().map(|s| s + s_off).collect(),
            else_body: else_body.iter().map(|s| s + s_off).collect(),
        },
        StmtKind::ForRange { var, start, end, inclusive, step, invariants, body } => StmtKind::ForRange {
            var: var.clone(),
            start: start + e_off,
            end: end + e_off,
            inclusive: *inclusive,
            step: step.map(|x| x + e_off),
            invariants: invariants.iter().map(|x| x + e_off).collect(),
            body: body.iter().map(|s| s + s_off).collect(),
        },
        StmtKind::While { cond, invariants, body } => StmtKind::While {
            cond: cond + e_off,
            invariants: invariants.iter().map(|x| x + e_off).collect(),
            body: body.iter().map(|s| s + s_off).collect(),
        },
        StmtKind::Break => StmtKind::Break,
        StmtKind::Continue => StmtKind::Continue,
        StmtKind::Match { scrutinee, arms } => StmtKind::Match {
            scrutinee: scrutinee + e_off,
            arms: arms.iter().map(|a| MatchArm {
                pat: a.pat.clone(),
                body: a.body.iter().map(|s| s + s_off).collect(),
                span: a.span,
            }).collect(),
        },
        StmtKind::Lease { targets, body } => StmtKind::Lease {
            targets: targets.clone(),
            body: body.iter().map(|s| s + s_off).collect(),
        },
        StmtKind::ArenaScope { name, cap_bytes, body } => StmtKind::ArenaScope {
            name: name.clone(),
            cap_bytes: cap_bytes + e_off,
            body: body.iter().map(|s| s + s_off).collect(),
        },
        StmtKind::Return { value } => StmtKind::Return { value: value.map(|v| v + e_off) },
        StmtKind::ExprStmt { expr } => StmtKind::ExprStmt { expr: expr + e_off },
    };
    StmtNode { kind, span: node.span }
}
