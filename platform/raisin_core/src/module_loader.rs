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
/// Line-preserving top-level preprocessor converting `use <mod_path>[ as <alias>];`
/// into `import <mod_path>[ as <alias>];` at brace depth 0 (outside comments/strings).
/// Preserves exact 1:1 line numbers so `SourceMap` caret diagnostics remain exact.
pub fn normalize_use_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len() + 32);
    let mut depth: i32 = 0;
    let mut in_block_comment = false;

    for chunk in src.split_inclusive('\n') {
        let (line, nl) = match chunk.strip_suffix('\n') {
            Some(l) => (l, "\n"),
            None => (chunk, ""),
        };
        let rewritten = if depth == 0 && !in_block_comment {
            let trimmed = line.trim_start();
            let ws_len = line.len() - trimmed.len();
            if let Some(rest) = trimmed.strip_prefix("use") {
                if rest.starts_with(' ') || rest.starts_with('\t') {
                    let mut l2 = String::with_capacity(line.len() + 3);
                    l2.push_str(&line[..ws_len]);
                    l2.push_str("import");
                    l2.push_str(rest);
                    Some(l2)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };

        let active_line = rewritten.as_deref().unwrap_or(line);
        out.push_str(active_line);
        out.push_str(nl);

        let bytes = line.as_bytes();
        let mut i = 0usize;
        let mut in_str = false;
        let mut in_chr = false;
        while i < bytes.len() {
            if in_block_comment {
                if i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                    continue;
                }
                i += 1;
                continue;
            }
            if in_str {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if in_chr {
                if bytes[i] == b'\\' {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'\'' {
                    in_chr = false;
                }
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
                break;
            }
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            match bytes[i] {
                b'"' => in_str = true,
                b'\'' => in_chr = true,
                b'{' => depth += 1,
                b'}' => depth = (depth - 1).max(0),
                _ => {}
            }
            i += 1;
        }
    }
    out
}

/// Returns true iff `src` contains a top-level `import` or `use` module directive.
pub fn has_module_imports(src: &str) -> bool {
    if src.contains("import ") {
        return true;
    }
    for line in src.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("use") {
            if rest.starts_with(' ') || rest.starts_with('\t') {
                return true;
            }
        }
    }
    false
}

/// Deterministic Itanium-style module-qualified symbol mangling (`_ZN<len><seg>...<len><name>E`),
/// matching `raisin_mod_cache::mangle_symbol` byte-for-byte so identical helper names across
/// separate modules never collide.
pub fn mangle_module_symbol(mod_segs: &[String], local_name: &str) -> String {
    let mut out = String::from("_ZN");
    for seg in mod_segs {
        let clean: String = seg
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect();
        if !clean.is_empty() {
            out.push_str(&clean.len().to_string());
            out.push_str(&clean);
        }
    }
    out.push_str(&local_name.len().to_string());
    out.push_str(local_name);
    out.push('E');
    out
}

pub fn load_program_from_file(entry: &Path, stdlib_override: Option<&Path>) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    load_program_from_file_with_includes(entry, stdlib_override, &[])
}

/// Multi-root `-I <dir>` topological DAG multi-file `import`/`use` loader with deterministic
/// module-qualified symbol mangling (RSN-Z-015).
pub fn load_program_from_file_with_includes(
    entry: &Path,
    stdlib_override: Option<&Path>,
    include_dirs: &[PathBuf],
) -> Result<LoadedProgram, (Vec<Diagnostic>, SourceMap)> {
    let mut sm = SourceMap::new();
    let canon_entry = std::fs::canonicalize(entry).map_err(|e| {
        (vec![Diagnostic::err("E_IMPORT_NOT_FOUND", format!("cannot open '{}': {}", entry.display(), e), Span::default())], sm.clone())
    })?;
    let stdlib_dir = match resolve_stdlib_dir(canon_entry.parent(), stdlib_override) {
        Ok(d) => d,
        Err(diag) => return Err((vec![diag], sm)),
    };

    let mut canon_includes = Vec::with_capacity(include_dirs.len());
    for inc in include_dirs {
        if !inc.is_dir() {
            return Err((
                vec![Diagnostic::err(
                    "E_INCLUDE_NOT_FOUND",
                    format!("-I include directory '{}' does not exist or is not a directory", inc.display()),
                    Span::default(),
                )],
                sm,
            ));
        }
        canon_includes.push(std::fs::canonicalize(inc).unwrap_or_else(|_| inc.clone()));
    }

    let mut state = LoaderState {
        stdlib_dir,
        include_dirs: canon_includes,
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

/// Compile a `.rsn` entry file + transitive imports across `-I <dir>` search roots to `MirModule`.
pub fn compile_file_to_mir_with_includes(
    path: &Path,
    stdlib_override: Option<&Path>,
    include_dirs: &[PathBuf],
) -> Result<(crate::mir::MirModule, SourceMap), (Vec<Diagnostic>, SourceMap)> {
    let loaded = load_program_from_file_with_includes(path, stdlib_override, include_dirs)?;
    match crate::mir::lower_module(&loaded.ast) {
        Ok(m) => Ok((m, loaded.source_map)),
        Err(es) => Err((es, loaded.source_map)),
    }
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
        let norm_src = normalize_use_imports(src);
        let toks = match lex_with_file(&norm_src, fid) {
            Ok(t) => t,
            Err(mut e) => { errs.append(&mut e); return; }
        };
        let arena = match parse_with_file(&norm_src, &toks, fid) {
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
            if !imp.is_relative && imp.path.len() >= 2 {
                quals.push(imp.path.join("::"));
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
    include_dirs: Vec<PathBuf>,
    source_map: SourceMap,
    parsed: HashMap<PathBuf, (u32, AstArena)>,
    direct_imports: HashMap<PathBuf, Vec<(Vec<String>, PathBuf)>>,
    visiting: Vec<PathBuf>,
    visited: HashSet<PathBuf>,
    topo: Vec<PathBuf>,
    errs: Vec<Diagnostic>,
}

fn try_resolve_under_root(root: &Path, segs: &[String]) -> Option<PathBuf> {
    if segs.is_empty() {
        return None;
    }
    let mut p = root.to_path_buf();
    for seg in segs {
        match seg.as_str() {
            "." => {}
            ".." => { p.pop(); }
            other => p.push(other),
        }
    }
    let mut file_cand = p.clone();
    if file_cand.extension().is_none() {
        file_cand.set_extension("rsn");
    }
    if let Ok(c) = std::fs::canonicalize(&file_cand) {
        if c.is_file() {
            return Some(c);
        }
    }
    let mod_cand = p.join("mod.rsn");
    if let Ok(c) = std::fs::canonicalize(&mod_cand) {
        if c.is_file() {
            return Some(c);
        }
    }
    None
}

impl LoaderState {
    fn resolve_import(&self, cur_file: &Path, imp: &ImportDecl) -> Option<PathBuf> {
        let cur_dir = cur_file.parent().unwrap_or_else(|| Path::new("."));
        if !imp.is_relative && imp.path.first().map(String::as_str) == Some("stdlib") {
            let tail = &imp.path[1..];
            if let Some(std_root) = &self.stdlib_dir {
                if let Some(c) = try_resolve_under_root(std_root, tail) {
                    return Some(c);
                }
            }
            for inc in &self.include_dirs {
                if let Some(c) = try_resolve_under_root(inc, &imp.path) {
                    return Some(c);
                }
                if inc.file_name().and_then(|s| s.to_str()) == Some("stdlib") {
                    if let Some(c) = try_resolve_under_root(inc, tail) {
                        return Some(c);
                    }
                }
            }
            return None;
        }
        if let Some(c) = try_resolve_under_root(cur_dir, &imp.path) {
            return Some(c);
        }
        if !imp.is_relative {
            for inc in &self.include_dirs {
                if let Some(c) = try_resolve_under_root(inc, &imp.path) {
                    return Some(c);
                }
                if imp.path.len() >= 2
                    && inc.file_name().and_then(|s| s.to_str()) == Some(imp.path[0].as_str())
                {
                    if let Some(c) = try_resolve_under_root(inc, &imp.path[1..]) {
                        return Some(c);
                    }
                }
            }
            if let Some(std_root) = &self.stdlib_dir {
                if let Some(c) = try_resolve_under_root(std_root, &imp.path) {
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
        let norm_src = normalize_use_imports(&src);
        let toks = match lex_with_file(&norm_src, fid) {
            Ok(t) => t,
            Err(mut e) => { self.errs.append(&mut e); return; }
        };
        let arena = match parse_with_file(&norm_src, &toks, fid) {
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
                    if !imp.is_relative && imp.path.len() >= 2 {
                        quals.push(imp.path.join("::"));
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
    full_mod_name: String,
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

    // Step 1: Assign deterministic module-qualified mangled names (`_ZN<mod><sym>E`, matching
    // `raisin_mod_cache::mangle_symbol`) for every non-entry module in topological order.
    let mut exports_by_path: HashMap<PathBuf, ModExports> = HashMap::with_capacity(topo.len());
    let mut seen_mod_prefixes: HashMap<Vec<String>, usize> = HashMap::new();
    for (mi, path) in topo.iter().enumerate() {
        let Some((_, ast)) = parsed.get(path) else { continue; };
        let is_entry = path == entry_path;
        let file_stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("").to_string();
        let mut mod_segs: Vec<String> = ast
            .module_name
            .split("::")
            .filter(|seg| !seg.is_empty())
            .map(|seg| seg.to_string())
            .collect();
        if mod_segs.is_empty() || (mod_segs.len() == 1 && mod_segs[0] == "main" && !is_entry && !file_stem.is_empty()) {
            mod_segs = vec![if file_stem.is_empty() { format!("m{}", mi) } else { file_stem.clone() }];
        }
        if !is_entry {
            let count = seen_mod_prefixes.entry(mod_segs.clone()).or_insert(0);
            if *count > 0 {
                mod_segs.push(format!("m{}", mi));
            }
            *count += 1;
        }
        let mangle = |name: &str| -> String {
            if is_entry {
                name.to_string()
            } else {
                mangle_module_symbol(&mod_segs, name)
            }
        };
        let full_mod_name = ast.module_name.clone();
        let mod_tail = ast.module_name.rsplit("::").next().unwrap_or(&ast.module_name).to_string();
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
        exports_by_path.insert(
            path.clone(),
            ModExports { full_mod_name, mod_tail, file_stem, consts, funcs, types },
        );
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

        // Direct imports populate qualified maps (full module name + explicit alias + full import path
        // + unambiguous tail / file stem)
        if let Some(edges) = direct_imports.get(path) {
            let mut qual_owners: HashMap<String, HashSet<PathBuf>> = HashMap::new();
            for (quals, target_path) in edges {
                if let Some(texp) = exports_by_path.get(target_path) {
                    for cand in [
                        texp.full_mod_name.as_str(),
                        texp.mod_tail.as_str(),
                        texp.file_stem.as_str(),
                    ] {
                        if !cand.is_empty() {
                            qual_owners.entry(cand.to_string()).or_default().insert(target_path.clone());
                        }
                    }
                    for q in quals {
                        if !q.is_empty() {
                            qual_owners.entry(q.clone()).or_default().insert(target_path.clone());
                        }
                    }
                }
            }
            for (quals, target_path) in edges {
                if let Some(texp) = exports_by_path.get(target_path) {
                    let mut cands: Vec<&str> = vec![
                        texp.full_mod_name.as_str(),
                        texp.mod_tail.as_str(),
                        texp.file_stem.as_str(),
                    ];
                    for q in quals {
                        cands.push(q.as_str());
                    }
                    for cand in cands {
                        if !cand.is_empty()
                            && qual_owners.get(cand).map(|set| set.len() == 1).unwrap_or(false)
                        {
                            register_qual(cand, texp);
                        }
                    }
                }
            }
        }
        // Self-qualification (`full_mod_name::item` and `mod_tail::item`) also resolves to self
        register_qual(&self_exp.full_mod_name, self_exp);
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
            mark_expr_tree_locals(ast, *hi, locals, slots);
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
            | "os::clock_ns"
            | "os::syscall0"
            | "os::syscall1"
            | "os::syscall2"
            | "os::syscall3"
            | "os::syscall4"
            | "os::syscall5"
            | "os::syscall6"
            | "os::slice_ptr"
            | "os::mut_slice_ptr"
            | "os::slice_len"
            | "os::mmap_fd"
            | "os::munmap_raw"
            | "os::munmap_slice"
            | "os::mem_load_u8"
            | "os::mem_load_u16"
            | "os::mem_load_u32"
            | "os::mem_load_u64"
            | "os::mem_store_u8"
            | "os::mem_store_u16"
            | "os::mem_store_u32"
            | "os::mem_store_u64"
            | "os::atomic_load_i64"
            | "os::atomic_store_i64"
            | "os::atomic_add_i64"
            | "os::atomic_cas_i64"
            | "os::atomic_fence"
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
        ExprKind::SubSlice { base, lo, hi } => ExprKind::SubSlice { base: base + e_off, lo: lo + e_off, hi: hi + e_off },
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rsn_z_015_multi_root_include_use_and_module_qualified_mangling() {
        let base = std::env::temp_dir().join(format!("rsn_z_015_loader_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let inc_a = base.join("root_a");
        let inc_b = base.join("root_b");
        let app_dir = base.join("app");
        std::fs::create_dir_all(inc_a.join("alpha")).unwrap();
        std::fs::create_dir_all(inc_b.join("beta")).unwrap();
        std::fs::create_dir_all(&app_dir).unwrap();

        std::fs::write(
            inc_a.join("alpha/util.rsn"),
            "module alpha::util;\nfn helper(x: u64) -> u64 effect(pure) { return x +% 10u64; }\nfn compute(x: u64) -> u64 effect(pure) { return helper(x) *% 2u64; }\n",
        ).unwrap();
        std::fs::write(
            inc_b.join("beta/util.rsn"),
            "module beta::util;\nfn helper(x: u64) -> u64 effect(pure) { return x +% 100u64; }\nfn compute(x: u64) -> u64 effect(pure) { return helper(x) *% 3u64; }\n",
        ).unwrap();
        std::fs::write(
            inc_b.join("gamma.rsn"),
            "module gamma;\nfn helper(x: u64) -> u64 effect(pure) { return x +% 7u64; }\n",
        ).unwrap();

        let entry = app_dir.join("main.rsn");
        std::fs::write(
            &entry,
            r#"module app;
import alpha::util;
import beta::util;
use gamma;

fn helper(x: u64) -> u64 effect(pure) {
    return x +% 1u64;
}

fn main() -> u64 effect(pure) {
    let a: u64 = alpha::util::compute(5u64);
    let b: u64 = beta::util::compute(5u64);
    let g: u64 = gamma::helper(5u64);
    let loc: u64 = helper(5u64);
    return a +% b +% g +% loc;
}
"#,
        ).unwrap();

        let loaded = load_program_from_file_with_includes(&entry, None, &[inc_a.clone(), inc_b.clone()])
            .expect("multi-root -I load with duplicate helper names must succeed");
        let fn_names: Vec<&str> = loaded.ast.funcs.iter().map(|f| f.name.as_str()).collect();
        assert!(fn_names.contains(&"_ZN5alpha4util6helperE"), "missing mangled alpha helper: {:?}", fn_names);
        assert!(fn_names.contains(&"_ZN4beta4util6helperE"), "missing mangled beta helper: {:?}", fn_names);
        assert!(fn_names.contains(&"_ZN5gamma6helperE"), "missing mangled gamma helper: {:?}", fn_names);
        assert!(fn_names.contains(&"helper"), "entry module helper keeps local name");

        let mir = crate::mir::lower_module(&loaded.ast).expect("lower merged multi-root AST");
        let mut heap = crate::ref_eval::EvalHeap::default();
        let res = crate::ref_eval::eval_fn(&mir, "main", &[], &mut heap).expect("eval main");
        // a = (5+10)*2 = 30, b = (5+100)*3 = 315, g = 5+7 = 12, loc = 5+1 = 6 -> sum = 363
        assert_eq!(res, crate::ref_eval::Val::Int(363));

        let _ = std::fs::remove_dir_all(&base);
    }
}
