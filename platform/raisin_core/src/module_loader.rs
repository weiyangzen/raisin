// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Canonical-path topological DAG multi-file `import` loader, hygienic per-module symbol
//! resolver (Issue #4), CWD-independent `stdlib::` discovery (Issue #5), and `SourceMap` builder.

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

fn walk_ancestors_for_stdlib(start: &Path) -> Option<PathBuf> {
    let mut cur = Some(start);
    while let Some(d) = cur {
        let cand = d.join("stdlib");
        if cand.is_dir() {
            return Some(std::fs::canonicalize(&cand).unwrap_or(cand));
        }
        cur = d.parent();
    }
    None
}

fn find_stdlib_relative_to_exe() -> Option<PathBuf> {
    let raw_exe = std::env::current_exe().ok()?;
    let mut exe_candidates = vec![raw_exe.clone()];
    if let Ok(canon) = std::fs::canonicalize(&raw_exe) {
        if canon != raw_exe {
            exe_candidates.push(canon);
        }
    }
    for exe in exe_candidates {
        if let Some(exe_dir) = exe.parent() {
            let direct = exe_dir.join("stdlib");
            if direct.is_dir() {
                return Some(std::fs::canonicalize(&direct).unwrap_or(direct));
            }
            let share = exe_dir.join("..").join("share").join("raisin").join("stdlib");
            if share.is_dir() {
                return Some(std::fs::canonicalize(&share).unwrap_or(share));
            }
            if let Some(found) = walk_ancestors_for_stdlib(exe_dir) {
                return Some(found);
            }
        }
    }
    None
}

/// 6-step CWD-independent `stdlib/` directory resolver (Issue #5):
/// 1. Explicit CLI `--stdlib <dir>` override (error if specified path is missing/not a dir)
/// 2. `RAISIN_STDLIB` environment variable
/// 3. `RAISIN_ROOT` environment variable (`$RAISIN_ROOT/stdlib`)
/// 4. Relative to `current_exe()` (`<exe_dir>/stdlib`, `<exe_dir>/../share/raisin/stdlib`, or ancestor `stdlib/`)
/// 5. Walk upward from `entry_dir`
/// 6. Walk upward from process CWD
pub fn resolve_stdlib_dir(
    entry_dir: Option<&Path>,
    cli_override: Option<&Path>,
) -> Result<Option<PathBuf>, Diagnostic> {
    if let Some(p) = cli_override {
        if p.is_dir() {
            return Ok(Some(std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())));
        }
        return Err(Diagnostic::err(
            "E_STDLIB_NOT_FOUND",
            format!("--stdlib directory '{}' does not exist or is not a directory", p.display()),
            Span::default(),
        ));
    }
    if let Some(env_std) = std::env::var_os("RAISIN_STDLIB") {
        if !env_std.is_empty() {
            let p = PathBuf::from(env_std);
            if p.is_dir() {
                return Ok(Some(std::fs::canonicalize(&p).unwrap_or(p)));
            }
        }
    }
    if let Some(env_root) = std::env::var_os("RAISIN_ROOT") {
        if !env_root.is_empty() {
            let p = PathBuf::from(env_root).join("stdlib");
            if p.is_dir() {
                return Ok(Some(std::fs::canonicalize(&p).unwrap_or(p)));
            }
        }
    }
    if let Some(found) = find_stdlib_relative_to_exe() {
        return Ok(Some(found));
    }
    if let Some(ed) = entry_dir {
        if let Some(found) = walk_ancestors_for_stdlib(ed) {
            return Ok(Some(found));
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        if let Some(found) = walk_ancestors_for_stdlib(&cwd) {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// Auto-locate the `stdlib/` directory using env vars, executable location, `start_dir`, then CWD.
pub fn find_stdlib_dir(start_dir: &Path) -> Option<PathBuf> {
    resolve_stdlib_dir(Some(start_dir), None).ok().flatten()
}

/// Load a `.rsn` entry file and all transitive `import`ed modules into a single hygienically
/// merged `AstArena` + `SourceMap`.
/// - Deduplicates diamond imports via canonicalized absolute paths.
/// - Detects circular imports and emits `E_IMPORT_CYCLE`.
/// - Isolates module-private `const`/`fn`/`struct`/`enum` names across unrelated modules (Issue #4).
/// - Preserves accurate `Span.file_id` across every imported AST node for cross-file caret diagnostics.
pub fn load_program_from_file(entry: &Path, stdlib_override: Option<&Path>) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    let mut sm = SourceMap::new();
    let canon_entry = std::fs::canonicalize(entry).map_err(|e| {
        (vec![Diagnostic::err("E_IMPORT_NOT_FOUND", format!("cannot open '{}': {}", entry.display(), e), Span::default())], sm.clone())
    })?;
    let stdlib_dir = match resolve_stdlib_dir(canon_entry.parent(), stdlib_override) {
        Ok(d) => d,
        Err(diag) => return Err((vec![diag], sm)),
    };

    let mut state = LoaderState {
        stdlib_dir,
        source_map: sm,
        parsed: HashMap::new(),
        direct_imports: HashMap::new(),
        visiting: Vec::new(),
        visited: HashSet::new(),
        topo: Vec::new(),
        errs: Vec::new(),
    };

    state.visit_file(&canon_entry, Span::default());
    sm = state.source_map;
    if !state.errs.is_empty() {
        return Err((state.errs, sm));
    }

    let merged = merge_modules(&state.topo, &state.parsed, &state.direct_imports, &canon_entry);
    Ok(LoadedProgram {
        ast: merged,
        source_map: sm,
        topo_files: state.topo,
    })
}

/// Virtual in-memory graph loader for deterministic unit tests (e.g., diamond dedup, hygiene & cycle tests).
pub fn load_program_virtual(
    entry_key: &str,
    files: &BTreeMap<String, String>,
) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    let mut sm = SourceMap::new();
    let mut parsed: HashMap<String, (u32, AstArena)> = HashMap::new();
    let mut direct_imports: HashMap<String, Vec<(Vec<String>, String)>> = HashMap::new();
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

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        key: &str,
        imp_span: Span,
        files: &BTreeMap<String, String>,
        sm: &mut SourceMap,
        parsed: &mut HashMap<String, (u32, AstArena)>,
        direct_imports: &mut HashMap<String, Vec<(Vec<String>, String)>>,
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
        let mut edges = Vec::with_capacity(imports.len());
        for imp in &imports {
            let target = resolve_virtual(key, imp);
            let mut quals = Vec::new();
            if let Some(al) = &imp.alias {
                quals.push(al.clone());
            }
            if let Some(last) = imp.path.last() {
                quals.push(last.clone());
            }
            edges.push((quals, target.clone()));
            dfs(&target, imp.span, files, sm, parsed, direct_imports, visiting, visited, topo, errs);
        }
        direct_imports.insert(key.to_string(), edges);
        visiting.pop();
        visited.insert(key.to_string());
        topo.push(key.to_string());
    }

    dfs(entry_key, Span::default(), files, &mut sm, &mut parsed, &mut direct_imports, &mut visiting, &mut visited, &mut topo, &mut errs);
    if !errs.is_empty() {
        return Err((errs, sm));
    }
    let topo_paths: Vec<PathBuf> = topo.iter().map(PathBuf::from).collect();
    let parsed_paths: HashMap<PathBuf, (u32, AstArena)> = parsed.into_iter().map(|(k, v)| (PathBuf::from(k), v)).collect();
    let imports_paths: HashMap<PathBuf, Vec<(Vec<String>, PathBuf)>> = direct_imports
        .into_iter()
        .map(|(k, v)| (PathBuf::from(k), v.into_iter().map(|(qs, t)| (qs, PathBuf::from(t))).collect()))
        .collect();
    let merged = merge_modules(&topo_paths, &parsed_paths, &imports_paths, Path::new(entry_key));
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
    direct_imports: HashMap<PathBuf, Vec<(Vec<String>, PathBuf)>>,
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

    fn visit_file(&mut self, canon: &Path, imp_span: Span) {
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
        let mut edges = Vec::with_capacity(imports.len());
        for imp in &imports {
            match self.resolve_import(canon, imp) {
                Some(target) => {
                    let mut quals = Vec::new();
                    if let Some(al) = &imp.alias {
                        quals.push(al.clone());
                    }
                    if let Some(last) = imp.path.last() {
                        quals.push(last.clone());
                    }
                    edges.push((quals, target.clone()));
                    self.visit_file(&target, imp.span);
                }
                None => {
                    self.errs.push(Diagnostic::err(
                        "E_IMPORT_NOT_FOUND",
                        format!("cannot resolve import '{}' from '{}'", imp.path.join("::"), canon.display()),
                        imp.span,
                    ));
                }
            }
        }
        self.direct_imports.insert(canon.to_path_buf(), edges);
        self.visiting.pop();
        self.visited.insert(canon.to_path_buf());
        self.topo.push(canon.to_path_buf());
    }
}

struct ModExports {
    mod_tail: String,
    file_stem: String,
    consts: HashMap<String, String>,
    funcs: HashMap<String, String>,
    types: HashMap<String, String>, // structs & enums
}

struct ModResolveEnv {
    qual_const: HashMap<String, String>,
    qual_fn: HashMap<String, String>,
    qual_type: HashMap<String, String>,
    bare_const: HashMap<String, String>,
    bare_fn: HashMap<String, String>,
    bare_type: HashMap<String, String>,
}

impl ModResolveEnv {
    fn resolve_type_name(&self, name: &str) -> String {
        if name.contains("::") {
            if let Some(t) = self.qual_type.get(name) {
                return t.clone();
            }
        } else if let Some(t) = self.bare_type.get(name) {
            return t.clone();
        }
        name.to_string()
    }

    fn rewrite_type_expr(&self, te: &TypeExpr) -> TypeExpr {
        let name = self.resolve_type_name(&te.name);
        let args = te.args.iter().map(|a| self.rewrite_type_expr(a)).collect();
        TypeExpr { name, args, region: te.region.clone(), span: te.span }
    }

    fn rewrite_match_pat(&self, pat: &MatchPat) -> MatchPat {
        match pat {
            MatchPat::Variant { enum_name, variant, bindings } => MatchPat::Variant {
                enum_name: enum_name.as_ref().map(|en| self.resolve_type_name(en)),
                variant: variant.clone(),
                bindings: bindings.clone(),
            },
            MatchPat::Or(alts) => MatchPat::Or(alts.iter().map(|p| self.rewrite_match_pat(p)).collect()),
            other => other.clone(),
        }
    }
}

fn collect_reachable_imports(
    root: &Path,
    direct: &HashMap<PathBuf, Vec<(Vec<String>, PathBuf)>>,
) -> Vec<PathBuf> {
    let mut visited = HashSet::new();
    let mut order = Vec::new();
    let mut stack = Vec::new();
    if let Some(edges) = direct.get(root) {
        for (_, t) in edges {
            stack.push(t.clone());
        }
    }
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        order.push(cur.clone());
        if let Some(edges) = direct.get(&cur) {
            for (_, t) in edges {
                stack.push(t.clone());
            }
        }
    }
    order
}

/// Merge topologically sorted `AstArena`s into one hygienically scoped `AstArena`.
/// - Non-entry module `const`/`fn`/`struct`/`enum` definitions are canonically namespaced
///   (`__m<idx>__<name>`) so unrelated modules never collide with `E_DUP_CONST`/`E_DUP_FN`/`E_DUP_STRUCT`/`E_DUP_ENUM`.
/// - Within every module `M`:
///   1. Qualified `mod::item` / `alias::item` resolves strictly to the imported module's canonical name.
///   2. Unqualified `item` resolves FIRST to `M`'s own local declaration (local-first shadowing!).
///   3. If `M` does not declare `item`, uniquely imported declarations from `M`'s imports remain usable unqualified.
fn merge_modules(
    topo: &[PathBuf],
    parsed: &HashMap<PathBuf, (u32, AstArena)>,
    direct_imports: &HashMap<PathBuf, Vec<(Vec<String>, PathBuf)>>,
    entry_path: &Path,
) -> AstArena {
    let mut out = AstArena::default();
    if let Some((_, entry_ast)) = parsed.get(entry_path) {
        out.module_name = entry_ast.module_name.clone();
        out.module_attrs = entry_ast.module_attrs.clone();
    }

    // Step 1: Assign canonical internal names for every module in topological order.
    let mut exports_by_path: HashMap<PathBuf, ModExports> = HashMap::with_capacity(topo.len());
    for (mi, path) in topo.iter().enumerate() {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        let is_entry = path == entry_path;
        let mangle = |name: &str| -> String {
            if is_entry { name.to_string() } else { format!("__m{}__{}", mi, name) }
        };
        let mod_tail = ast.module_name.rsplit("::").next().unwrap_or(&ast.module_name).to_string();
        let file_stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("").to_string();
        let mut consts = HashMap::new();
        for c in &ast.consts {
            consts.entry(c.name.clone()).or_insert_with(|| mangle(&c.name));
        }
        let mut funcs = HashMap::new();
        for f in &ast.funcs {
            funcs.entry(f.name.clone()).or_insert_with(|| mangle(&f.name));
        }
        let mut types = HashMap::new();
        for s in &ast.structs {
            types.entry(s.name.clone()).or_insert_with(|| mangle(&s.name));
        }
        for e in &ast.enums {
            types.entry(e.name.clone()).or_insert_with(|| mangle(&e.name));
        }
        exports_by_path.insert(path.clone(), ModExports { mod_tail, file_stem, consts, funcs, types });
    }

    // Step 2: Emit each module rewritten under its own hygienic resolution environment.
    let mut seen_theorems: HashSet<String> = HashSet::new();
    for path in topo {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        let Some(self_exp) = exports_by_path.get(path) else { continue; };
        let is_entry = path == entry_path;

        // Build per-module resolution env: qualified imports + local-first bare + unique-import bare fallback.
        let mut env = ModResolveEnv {
            qual_const: HashMap::new(),
            qual_fn: HashMap::new(),
            qual_type: HashMap::new(),
            bare_const: HashMap::new(),
            bare_fn: HashMap::new(),
            bare_type: HashMap::new(),
        };

        let mut register_qual = |q: &str, target: &ModExports| {
            if q.is_empty() { return; }
            for (k, v) in &target.consts { env.qual_const.insert(format!("{}::{}", q, k), v.clone()); }
            for (k, v) in &target.funcs { env.qual_fn.insert(format!("{}::{}", q, k), v.clone()); }
            for (k, v) in &target.types { env.qual_type.insert(format!("{}::{}", q, k), v.clone()); }
        };

        // Direct imports populate qualified maps (explicit alias + path tail + target module tail + file stem)
        if let Some(edges) = direct_imports.get(path) {
            for (quals, target_path) in edges {
                if let Some(texp) = exports_by_path.get(target_path) {
                    register_qual(&texp.mod_tail, texp);
                    register_qual(&texp.file_stem, texp);
                    for q in quals {
                        register_qual(q, texp);
                    }
                }
            }
        }
        // Self-qualification (`mod_tail::item`) also resolves to self
        register_qual(&self_exp.mod_tail, self_exp);

        // Unique unqualified fallback from reachable imports (strictly overridden by local definitions below!)
        let reachable = collect_reachable_imports(path, direct_imports);
        let mut imp_consts: HashMap<String, HashSet<String>> = HashMap::new();
        let mut imp_funcs: HashMap<String, HashSet<String>> = HashMap::new();
        let mut imp_types: HashMap<String, HashSet<String>> = HashMap::new();
        for tpath in &reachable {
            if let Some(texp) = exports_by_path.get(tpath) {
                for (k, v) in &texp.consts { imp_consts.entry(k.clone()).or_default().insert(v.clone()); }
                for (k, v) in &texp.funcs { imp_funcs.entry(k.clone()).or_default().insert(v.clone()); }
                for (k, v) in &texp.types { imp_types.entry(k.clone()).or_default().insert(v.clone()); }
            }
        }
        for (k, vs) in imp_consts {
            if vs.len() == 1 { env.bare_const.insert(k, vs.into_iter().next().unwrap()); }
        }
        for (k, vs) in imp_funcs {
            if vs.len() == 1 { env.bare_fn.insert(k, vs.into_iter().next().unwrap()); }
        }
        for (k, vs) in imp_types {
            if vs.len() == 1 { env.bare_type.insert(k, vs.into_iter().next().unwrap()); }
        }
        // Local-first shadowing: `M`'s own declarations ALWAYS win over any imported bare name!
        for (k, v) in &self_exp.consts { env.bare_const.insert(k.clone(), v.clone()); }
        for (k, v) in &self_exp.funcs { env.bare_fn.insert(k.clone(), v.clone()); }
        for (k, v) in &self_exp.types { env.bare_type.insert(k.clone(), v.clone()); }

        // Build per-expr local-variable shadowing sets so function params/locals never get rewritten to module consts!
        let mut expr_locals: Vec<Option<HashSet<String>>> = vec![None; ast.exprs.len()];
        for f in &ast.funcs {
            let locals = collect_fn_locals(ast, f);
            mark_fn_expr_locals(ast, f, &locals, &mut expr_locals);
        }
        for ib in &ast.impls {
            for m in &ib.methods {
                let locals = collect_fn_locals(ast, m);
                mark_fn_expr_locals(ast, m, &locals, &mut expr_locals);
            }
        }
        for th in &ast.theorems {
            let locals: HashSet<String> = th.params.iter().map(|p| p.name.clone()).collect();
            if let TheoremGoal::Eq { lhs, rhs } = th.goal {
                mark_expr_tree_locals(ast, lhs, &locals, &mut expr_locals);
                mark_expr_tree_locals(ast, rhs, &locals, &mut expr_locals);
            }
        }

        let e_off = out.exprs.len() as u32;
        let s_off = out.stmts.len() as u32;

        for (ei, e) in ast.exprs.iter().enumerate() {
            out.exprs.push(rebase_expr(e, e_off, &env, expr_locals[ei].as_ref()));
        }
        for s in &ast.stmts {
            out.stmts.push(rebase_stmt(s, e_off, s_off, &env));
        }
        for c in &ast.consts {
            let mut c2 = c.clone();
            c2.name = self_exp.consts.get(&c.name).cloned().unwrap_or_else(|| c.name.clone());
            c2.ty = env.rewrite_type_expr(&c.ty);
            c2.value += e_off;
            out.consts.push(c2);
        }
        for st in &ast.structs {
            let mut s2 = st.clone();
            s2.name = self_exp.types.get(&st.name).cloned().unwrap_or_else(|| st.name.clone());
            s2.fields = st.fields.iter().map(|fd| FieldDef {
                name: fd.name.clone(),
                ty: env.rewrite_type_expr(&fd.ty),
                span: fd.span,
            }).collect();
            out.structs.push(s2);
        }
        for en in &ast.enums {
            let mut e2 = en.clone();
            e2.name = self_exp.types.get(&en.name).cloned().unwrap_or_else(|| en.name.clone());
            e2.variants = en.variants.iter().map(|v| VariantDef {
                name: v.name.clone(),
                payload: v.payload.iter().map(|t| env.rewrite_type_expr(t)).collect(),
                span: v.span,
            }).collect();
            out.enums.push(e2);
        }
        for ib in &ast.impls {
            let mut ib2 = ib.clone();
            ib2.target_name = env.resolve_type_name(&ib.target_name);
            ib2.target_args = ib.target_args.iter().map(|t| env.rewrite_type_expr(t)).collect();
            ib2.methods = ib.methods.iter().map(|m| {
                let mut m2 = m.clone();
                if !is_entry {
                    m2.attrs.retain(|a| !matches!(a, Attr::Test(_) | Attr::ExpectTrap(_) | Attr::ExpectErr { .. }));
                }
                for p in &mut m2.params { p.ty = env.rewrite_type_expr(&p.ty); }
                m2.ret = env.rewrite_type_expr(&m2.ret);
                for r in &mut m2.requires { *r += e_off; }
                for e in &mut m2.ensures { *e += e_off; }
                for s in &mut m2.body { *s += s_off; }
                m2
            }).collect();
            out.impls.push(ib2);
        }
        for ex in &ast.externs {
            let mut ex2 = ex.clone();
            for p in &mut ex2.params { p.ty = env.rewrite_type_expr(&p.ty); }
            ex2.ret = env.rewrite_type_expr(&ex2.ret);
            out.externs.push(ex2);
        }
        for f in &ast.funcs {
            let mut f2 = f.clone();
            f2.name = self_exp.funcs.get(&f.name).cloned().unwrap_or_else(|| f.name.clone());
            if !is_entry {
                f2.attrs.retain(|a| !matches!(a, Attr::Test(_) | Attr::ExpectTrap(_) | Attr::ExpectErr { .. }));
            }
            for p in &mut f2.params { p.ty = env.rewrite_type_expr(&p.ty); }
            f2.ret = env.rewrite_type_expr(&f2.ret);
            for r in &mut f2.requires { *r += e_off; }
            for e in &mut f2.ensures { *e += e_off; }
            for s in &mut f2.body { *s += s_off; }
            out.funcs.push(f2);
        }
        for th in &ast.theorems {
            if !seen_theorems.insert(th.name.clone()) {
                continue;
            }
            let mut th2 = th.clone();
            for p in &mut th2.params { p.ty = env.rewrite_type_expr(&p.ty); }
            if let TheoremGoal::Eq { ref mut lhs, ref mut rhs } = th2.goal {
                *lhs += e_off;
                *rhs += e_off;
            }
            out.theorems.push(th2);
        }
    }
    out
}

fn collect_fn_locals(ast: &AstArena, f: &FnDef) -> HashSet<String> {
    let mut locals = HashSet::new();
    for p in &f.params {
        locals.insert(p.name.clone());
    }
    fn walk_pat_bindings(pat: &MatchPat, out: &mut HashSet<String>) {
        match pat {
            MatchPat::Variant { bindings, .. } => {
                for b in bindings { out.insert(b.clone()); }
            }
            MatchPat::Or(alts) => {
                for a in alts { walk_pat_bindings(a, out); }
            }
            _ => {}
        }
    }
    fn walk_stmts(ast: &AstArena, stmts: &[StmtId], out: &mut HashSet<String>) {
        for &sid in stmts {
            match &ast.stmt(sid).kind {
                StmtKind::Let { name, .. } => { out.insert(name.clone()); }
                StmtKind::If { then_body, else_body, .. } => {
                    walk_stmts(ast, then_body, out);
                    walk_stmts(ast, else_body, out);
                }
                StmtKind::ForRange { var, body, .. } => {
                    out.insert(var.clone());
                    walk_stmts(ast, body, out);
                }
                StmtKind::While { body, .. } | StmtKind::Lease { body, .. } => {
                    walk_stmts(ast, body, out);
                }
                StmtKind::ArenaScope { name, body, .. } => {
                    out.insert(name.clone());
                    walk_stmts(ast, body, out);
                }
                StmtKind::Match { arms, .. } => {
                    for a in arms {
                        walk_pat_bindings(&a.pat, out);
                        walk_stmts(ast, &a.body, out);
                    }
                }
                _ => {}
            }
        }
    }
    walk_stmts(ast, &f.body, &mut locals);
    locals
}

fn mark_expr_tree_locals(
    ast: &AstArena,
    eid: ExprId,
    locals: &HashSet<String>,
    slots: &mut [Option<HashSet<String>>],
) {
    if (eid as usize) >= slots.len() { return; }
    slots[eid as usize] = Some(locals.clone());
    match &ast.expr(eid).kind {
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => mark_expr_tree_locals(ast, *expr, locals, slots),
        ExprKind::Binary { lhs, rhs, .. } => {
            mark_expr_tree_locals(ast, *lhs, locals, slots);
            mark_expr_tree_locals(ast, *rhs, locals, slots);
        }
        ExprKind::Call { args, .. } => {
            for &a in args { mark_expr_tree_locals(ast, a, locals, slots); }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            mark_expr_tree_locals(ast, *receiver, locals, slots);
            for &a in args { mark_expr_tree_locals(ast, a, locals, slots); }
        }
        ExprKind::Field { base, .. } => mark_expr_tree_locals(ast, *base, locals, slots),
        ExprKind::Index { base, index } => {
            mark_expr_tree_locals(ast, *base, locals, slots);
            mark_expr_tree_locals(ast, *index, locals, slots);
        }
        ExprKind::SubSlice { base, lo, hi } => {
            mark_expr_tree_locals(ast, *base, locals, slots);
            mark_expr_tree_locals(ast, *lo, locals, slots);
            if let Some(h) = hi { mark_expr_tree_locals(ast, *h, locals, slots); }
        }
        ExprKind::StructLit { fields, .. } => {
            for &(_, fv) in fields { mark_expr_tree_locals(ast, fv, locals, slots); }
        }
        _ => {}
    }
}

fn mark_fn_expr_locals(
    ast: &AstArena,
    f: &FnDef,
    locals: &HashSet<String>,
    slots: &mut [Option<HashSet<String>>],
) {
    for &r in &f.requires { mark_expr_tree_locals(ast, r, locals, slots); }
    for &e in &f.ensures { mark_expr_tree_locals(ast, e, locals, slots); }
    fn walk(ast: &AstArena, stmts: &[StmtId], locals: &HashSet<String>, slots: &mut [Option<HashSet<String>>]) {
        for &sid in stmts {
            match &ast.stmt(sid).kind {
                StmtKind::Let { value, .. } => mark_expr_tree_locals(ast, *value, locals, slots),
                StmtKind::Assign { target, value, .. } => {
                    mark_expr_tree_locals(ast, *target, locals, slots);
                    mark_expr_tree_locals(ast, *value, locals, slots);
                }
                StmtKind::If { cond, then_body, else_body } => {
                    mark_expr_tree_locals(ast, *cond, locals, slots);
                    walk(ast, then_body, locals, slots);
                    walk(ast, else_body, locals, slots);
                }
                StmtKind::ForRange { start, end, step, invariants, body, .. } => {
                    mark_expr_tree_locals(ast, *start, locals, slots);
                    mark_expr_tree_locals(ast, *end, locals, slots);
                    if let Some(se) = step { mark_expr_tree_locals(ast, *se, locals, slots); }
                    for &inv in invariants { mark_expr_tree_locals(ast, inv, locals, slots); }
                    walk(ast, body, locals, slots);
                }
                StmtKind::While { cond, invariants, body } => {
                    mark_expr_tree_locals(ast, *cond, locals, slots);
                    for &inv in invariants { mark_expr_tree_locals(ast, inv, locals, slots); }
                    walk(ast, body, locals, slots);
                }
                StmtKind::Match { scrutinee, arms } => {
                    mark_expr_tree_locals(ast, *scrutinee, locals, slots);
                    for a in arms { walk(ast, &a.body, locals, slots); }
                }
                StmtKind::Lease { body, .. } => walk(ast, body, locals, slots),
                StmtKind::ArenaScope { cap_bytes, body, .. } => {
                    mark_expr_tree_locals(ast, *cap_bytes, locals, slots);
                    walk(ast, body, locals, slots);
                }
                StmtKind::Return { value } => {
                    if let Some(v) = value { mark_expr_tree_locals(ast, *v, locals, slots); }
                }
                StmtKind::ExprStmt { expr } => mark_expr_tree_locals(ast, *expr, locals, slots),
                StmtKind::Break | StmtKind::Continue => {}
            }
        }
    }
    walk(ast, &f.body, locals, slots);
}

fn is_builtin_callee(name: &str) -> bool {
    matches!(
        name,
        "disjoint_check"
            | "crc32c_u8"
            | "crc32c_u64"
            | "mem::load_u16_le"
            | "mem::load_u32_le"
            | "mem::load_u64_le"
            | "mem::store_u16_le"
            | "mem::store_u32_le"
            | "mem::store_u64_le"
            | "mem::load_u16_be"
            | "mem::load_u32_be"
            | "mem::load_u64_be"
            | "mem::store_u16_be"
            | "mem::store_u32_be"
            | "mem::store_u64_be"
            | "mem::copy"
            | "bit::rotl32"
            | "bit::rotr32"
            | "bit::rotl64"
            | "bit::rotr64"
            | "bit::mulhi_u64"
            | "os::arg_count"
            | "os::arg_len"
            | "os::arg_copy"
            | "os::read_file"
            | "os::write_file"
            | "os::stdout_write"
            | "os::stderr_write"
            | "os::exit"
            | "os::monotonic_ms"
            | "os::sleep_ms"
            | "os::stdin_read_timeout"
            | "os::stdin_raw"
            | "os::monotonic_ns"
            | "os::udp_bind"
            | "os::udp_local_port"
            | "os::udp_sendto"
            | "os::udp_recvfrom"
            | "os::udp_sendmmsg"
            | "os::udp_recvmmsg"
            | "os::udp_poll"
            | "os::fd_close"
            | "os::fork"
            | "os::waitpid"
            | "os::realtime_sec"
            | "os::getrandom"
            | "os::tcp_listen"
            | "os::tcp_accept"
            | "os::tcp_connect"
            | "os::tcp_bind_device"
            | "os::tcp_local_port"
            | "os::tcp_get_error"
            | "os::tcp_read"
            | "os::tcp_write"
            | "os::tcp_writev2"
            | "os::tcp_shutdown_wr"
            | "os::tcp_info"
            | "os::epoll_create"
            | "os::epoll_ctl"
            | "os::epoll_wait"
            | "os::pipe2"
            | "os::splice"
            | "os::kill"
            | "os::pin_cpu"
            | "crc::crc32c_slice"
            | "crc::crc32_ieee"
            | "crypto::aead_chacha20_poly1305_seal"
            | "crypto::aead_chacha20_poly1305_open"
            | "simd::broadcast"
            | "simd::load"
            | "simd::store"
            | "simd::fma"
            | "simd::fast_min"
            | "simd::fast_max"
            | "simd::ieee_min"
            | "simd::ieee_max"
            | "simd::sqrt"
            | "simd::hsum"
            | "simd::hmax"
            | "simd::select"
    )
}

fn rebase_expr(
    node: &ExprNode,
    e_off: u32,
    env: &ModResolveEnv,
    locals: Option<&HashSet<String>>,
) -> ExprNode {
    let kind = match &node.kind {
        ExprKind::IntLit { value, suffix } => ExprKind::IntLit { value: *value, suffix: suffix.clone() },
        ExprKind::FloatLit { value, is_f32 } => ExprKind::FloatLit { value: *value, is_f32: *is_f32 },
        ExprKind::BoolLit(b) => ExprKind::BoolLit(*b),
        ExprKind::ByteStrLit(v) => ExprKind::ByteStrLit(v.clone()),
        ExprKind::Ident(s) => {
            if s.contains("::") {
                if let Some(target) = env.qual_const.get(s) {
                    ExprKind::Ident(target.clone())
                } else if let Some((prefix, variant)) = s.rsplit_once("::") {
                    let resolved_ty = env.resolve_type_name(prefix);
                    if resolved_ty != prefix {
                        ExprKind::Ident(format!("{}::{}", resolved_ty, variant))
                    } else {
                        ExprKind::Ident(s.clone())
                    }
                } else {
                    ExprKind::Ident(s.clone())
                }
            } else if locals.is_some_and(|ls| ls.contains(s)) {
                ExprKind::Ident(s.clone())
            } else if let Some(target) = env.bare_const.get(s) {
                ExprKind::Ident(target.clone())
            } else {
                ExprKind::Ident(s.clone())
            }
        }
        ExprKind::GenericIdent { name, type_args } => {
            let resolved = if let Some((prefix, variant)) = name.rsplit_once("::") {
                let rty = env.resolve_type_name(prefix);
                format!("{}::{}", rty, variant)
            } else {
                name.clone()
            };
            ExprKind::GenericIdent {
                name: resolved,
                type_args: type_args.iter().map(|t| env.rewrite_type_expr(t)).collect(),
            }
        }
        ExprKind::Unary { op, expr } => ExprKind::Unary { op: *op, expr: expr + e_off },
        ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary { op: *op, lhs: lhs + e_off, rhs: rhs + e_off },
        ExprKind::Cast { expr, ty } => ExprKind::Cast { expr: expr + e_off, ty: env.rewrite_type_expr(ty) },
        ExprKind::Call { callee, type_args, args } => {
            let resolved = if is_builtin_callee(callee) {
                callee.clone()
            } else if let Some(target) = env.qual_fn.get(callee) {
                target.clone()
            } else if let Some((prefix, member)) = callee.rsplit_once("::") {
                let rty = env.resolve_type_name(prefix);
                if rty != prefix {
                    format!("{}::{}", rty, member)
                } else {
                    callee.clone()
                }
            } else if let Some(target) = env.bare_fn.get(callee) {
                target.clone()
            } else {
                callee.clone()
            };
            ExprKind::Call {
                callee: resolved,
                type_args: type_args.iter().map(|t| env.rewrite_type_expr(t)).collect(),
                args: args.iter().map(|a| a + e_off).collect(),
            }
        }
        ExprKind::MethodCall { receiver, method, type_args, args } => ExprKind::MethodCall {
            receiver: receiver + e_off,
            method: method.clone(),
            type_args: type_args.iter().map(|t| env.rewrite_type_expr(t)).collect(),
            args: args.iter().map(|a| a + e_off).collect(),
        },
        ExprKind::Field { base, field } => ExprKind::Field { base: base + e_off, field: field.clone() },
        ExprKind::Index { base, index } => ExprKind::Index { base: base + e_off, index: index + e_off },
        ExprKind::SubSlice { base, lo, hi } => ExprKind::SubSlice { base: base + e_off, lo: lo + e_off, hi: hi.map(|h| h + e_off) },
        ExprKind::StructLit { name, type_args, fields } => ExprKind::StructLit {
            name: env.resolve_type_name(name),
            type_args: type_args.iter().map(|t| env.rewrite_type_expr(t)).collect(),
            fields: fields.iter().map(|(k, v)| (k.clone(), v + e_off)).collect(),
        },
    };
    ExprNode { kind, span: node.span }
}

fn rebase_stmt(node: &StmtNode, e_off: u32, s_off: u32, env: &ModResolveEnv) -> StmtNode {
    let kind = match &node.kind {
        StmtKind::Let { name, is_mut, ty, value } => StmtKind::Let {
            name: name.clone(),
            is_mut: *is_mut,
            ty: ty.as_ref().map(|t| env.rewrite_type_expr(t)),
            value: value + e_off,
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
                pat: env.rewrite_match_pat(&a.pat),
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
