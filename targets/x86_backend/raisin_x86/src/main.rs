// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `raisin` CLI — Ring-0 Verified Systems Compiler + `RaisinTT` Better-Lean Proof Kernel.

pub mod asm_x86;
pub mod bench_runner;
pub mod crc_fold;
mod disasm_oracle;
pub mod elf64;
pub mod grand_table;
pub mod lower_x86;
pub mod regalloc;
pub mod test_runner;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use asm_x86::{CpuFeatures, CpuTarget};
use elf64::{emit_c_header, emit_elf64_exec, emit_elf64_exec_full_opts, emit_elf64_obj_opts};
#[cfg(test)]
use elf64::{emit_elf64_exec_opts, emit_elf64_obj};
#[cfg(test)]
use lower_x86::compile_module_x86;
use lower_x86::compile_module_x86_with_features;
use raisin_core::{
    compile_file_to_mir_with_stdlib, eval_fn_with_config, lex, load_program_from_file,
    lower_module, parse, render_diagnostics, EvalConfig, EvalHeap, LoadedProgram, SourceMap,
};
use raisin_prove_opt::{optimize_module, prove_module, sha256_hex, IncrementalCache, OptLevel};
use raisin_tt::{
    batch::dedup_obligations, check_batch_parallel, export_to_lean4, generate_benchmark_suite,
    obligations_from_mir, ProofObligation,
};

const CODEGEN_ABI_VERSION: &str = "v0.11-abi1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitMode {
    Elf,
    Obj,
    Header,
}

#[derive(Debug, Clone)]
pub struct CheckOpts {
    pub path: String,
    pub json: bool,
    pub stdlib: Option<PathBuf>,
}

#[derive(Debug, Clone)]
pub struct BuildOpts {
    pub input: String,
    pub output: Option<String>,
    pub opt: OptLevel,
    pub cpu: CpuTarget,
    pub features: CpuFeatures,
    pub emit_mode: EmitMode,
    pub emit_obj: bool,
    pub emit_header: Option<String>,
    pub symbols: bool,
    pub debug_info: bool,
    pub cache_dir: Option<PathBuf>,
    pub stdlib: Option<PathBuf>,
    pub xray: bool,
}

#[derive(Debug, Clone)]
pub struct ProveOpts {
    pub path: Option<String>,
    pub bench_n: Option<usize>,
    pub threads: usize,
    pub export_path: Option<String>,
    pub stdlib: Option<PathBuf>,
}

fn split_flag<'a>(arg: &'a str) -> (&'a str, Option<&'a str>) {
    match arg.split_once('=') {
        Some((k, v)) => (k, Some(v)),
        None => (arg, None),
    }
}

fn take_val<'a>(args: &'a [String], i: &mut usize, inline: Option<&'a str>, flag: &str) -> Result<&'a str, String> {
    if let Some(v) = inline {
        if v.is_empty() {
            return Err(format!("flag {} requires a non-empty value", flag));
        }
        return Ok(v);
    }
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .filter(|v| !v.is_empty())
        .ok_or_else(|| format!("missing value for flag {}", flag))
}

fn parse_opt_val(v: &str) -> Result<OptLevel, String> {
    match v {
        "O0" | "0" => Ok(OptLevel::O0),
        "O2" | "2" => Ok(OptLevel::O2),
        "O3" | "3" => Ok(OptLevel::O3),
        _ => Err(format!("invalid --opt value `{}` (expected O0|O2|O3)", v)),
    }
}

fn parse_cpu_val(v: &str) -> Result<(CpuTarget, CpuFeatures), String> {
    match v {
        "auto" => Ok(CpuFeatures::detect_host()),
        "scalar" => Ok((CpuTarget::Scalar, CpuFeatures::from_target(CpuTarget::Scalar))),
        "avx2" => Ok((CpuTarget::Avx2, CpuFeatures::from_target(CpuTarget::Avx2))),
        "avx512" => Ok((CpuTarget::Avx512, CpuFeatures::from_target(CpuTarget::Avx512))),
        "dispatch" => Ok((CpuTarget::Scalar, CpuFeatures::dispatch())),
        _ => Err(format!("invalid --cpu value `{}` (expected auto|scalar|avx2|avx512|dispatch)", v)),
    }
}

fn parse_emit_val(v: &str) -> Result<EmitMode, String> {
    match v {
        "obj" => Ok(EmitMode::Obj),
        "elf" | "bin" => Ok(EmitMode::Elf),
        "header" | "h" => Ok(EmitMode::Header),
        _ => Err(format!("invalid --emit value `{}` (expected elf|bin|obj|header)", v)),
    }
}

/// Comment- and string-literal-safe detector for top-level `import` declarations (#13).
fn source_has_import(src: &str) -> bool {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        let b = bytes[i];
        // Line comment `// ...`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' { i += 1; }
            continue;
        }
        // Block comment `/* ... */`
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < n && !(bytes[i] == b'*' && bytes[i + 1] == b'/') { i += 1; }
            i = (i + 2).min(n);
            continue;
        }
        // String literal `"..."` or byte literal `b"..."`
        if b == b'"' {
            i += 1;
            while i < n {
                if bytes[i] == b'\\' { i += 2; continue; }
                if bytes[i] == b'"' { i += 1; break; }
                i += 1;
            }
            continue;
        }
        // Identifier scan
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
            if &src[start..i] == "import" {
                return true;
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Build the compiler-versioned, feature-aware incremental cache key (#13).
pub fn build_cache_key_salt(opt: OptLevel, features: CpuFeatures, emit_mode: EmitMode, symbols: bool) -> String {
    build_cache_key_salt_opts(opt, features, emit_mode, symbols, false)
}

pub fn build_cache_key_salt_opts(
    opt: OptLevel,
    features: CpuFeatures,
    emit_mode: EmitMode,
    symbols: bool,
    debug_info: bool,
) -> String {
    format!(
        "raisin-{}|{}|{}|{:?}|{:x}|{:?}|{}|{}|",
        env!("CARGO_PKG_VERSION"),
        CODEGEN_ABI_VERSION,
        env!("RAISIN_COMPILER_FINGERPRINT"),
        opt,
        features.bits(),
        emit_mode,
        symbols,
        debug_info
    )
}

pub fn parse_check_args(args: &[String]) -> Result<CheckOpts, String> {
    let mut path: Option<String> = None;
    let mut json = false;
    let mut stdlib: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--json" => {
                if inline.is_some() { return Err("--json does not take a value".into()); }
                json = true;
            }
            "--stdlib" => {
                let v = take_val(args, &mut i, inline, flag)?;
                stdlib = Some(PathBuf::from(v));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag for `check`: {}", args[i])),
            s => {
                if path.is_some() {
                    return Err(format!("unexpected extra positional argument: {}", s));
                }
                path = Some(s.to_string());
            }
        }
        i += 1;
    }
    let path = path.ok_or_else(|| "missing input .rsn file or directory".to_string())?;
    Ok(CheckOpts { path, json, stdlib })
}

pub fn parse_build_args(args: &[String]) -> Result<BuildOpts, String> {
    let mut input: Option<String> = None;
    let mut output: Option<String> = None;
    let mut opt = OptLevel::O3;
    // v0.10 (A7): Default to host-detected CpuFeatures (matching `raisin run`) so AVX2-only / Skylake-X
    // machines never SIGILL when invoking `raisin build` without an explicit `--cpu` flag!
    let mut features = CpuFeatures::detect_host().1;
    let mut feature_specs: Vec<String> = Vec::new();
    let mut emit_mode = EmitMode::Elf;
    let mut emit_header: Option<String> = None;
    let mut symbols = false;
    let mut debug_info = false;
    let mut cache_dir: Option<PathBuf> = None;
    let mut stdlib: Option<PathBuf> = None;
    let mut xray = false;

    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "-o" | "--output" => {
                let v = take_val(args, &mut i, inline, flag)?;
                output = Some(v.to_string());
            }
            "--opt" => {
                let v = take_val(args, &mut i, inline, flag)?;
                opt = parse_opt_val(v)?;
            }
            "--cpu" => {
                let v = take_val(args, &mut i, inline, flag)?;
                let (_, f) = parse_cpu_val(v)?;
                features = f;
            }
            "--cpu-features" => {
                let v = take_val(args, &mut i, inline, flag)?;
                feature_specs.push(v.to_string());
            }
            "--emit" => {
                let v = take_val(args, &mut i, inline, flag)?;
                emit_mode = parse_emit_val(v)?;
            }
            "--emit-header" => {
                let v = take_val(args, &mut i, inline, flag)?;
                emit_header = Some(v.to_string());
            }
            "--symbols" => {
                if inline.is_some() {
                    return Err("--symbols does not take a value".into());
                }
                symbols = true;
            }
            "--debug-info" => {
                if inline.is_some() {
                    return Err("--debug-info does not take a value".into());
                }
                debug_info = true;
                symbols = true;
            }
            "--cache-dir" => {
                let v = take_val(args, &mut i, inline, flag)?;
                cache_dir = Some(PathBuf::from(v));
            }
            "--stdlib" => {
                let v = take_val(args, &mut i, inline, flag)?;
                stdlib = Some(PathBuf::from(v));
            }
            "--xray" => {
                if inline.is_some() {
                    return Err("--xray does not take a value".into());
                }
                xray = true;
            }
            s if s.starts_with('-') => return Err(format!("unknown flag for `build`: {}", args[i])),
            s => {
                if input.is_some() {
                    return Err(format!("unexpected extra positional argument: {}", s));
                }
                input = Some(s.to_string());
            }
        }
        i += 1;
    }
    for spec in &feature_specs {
        features.apply_spec(spec)?;
    }
    let cpu = features.effective_target();
    let input = input.ok_or_else(|| "missing input .rsn file".to_string())?;
    let emit_obj = emit_mode == EmitMode::Obj;
    Ok(BuildOpts {
        input,
        output,
        opt,
        cpu,
        features,
        emit_mode,
        emit_obj,
        emit_header,
        symbols,
        debug_info,
        cache_dir,
        stdlib,
        xray,
    })
}

pub fn parse_prove_args(args: &[String]) -> Result<ProveOpts, String> {
    let mut path: Option<String> = None;
    let mut bench_n: Option<usize> = None;
    let mut threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let mut export_path: Option<String> = None;
    let mut stdlib: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--bench" => {
                let v = take_val(args, &mut i, inline, flag)?;
                let n: usize = v.parse().map_err(|_| format!("invalid --bench integer `{}`", v))?;
                if n == 0 {
                    return Err("--bench must be >= 1".into());
                }
                bench_n = Some(n);
            }
            "--threads" => {
                let v = take_val(args, &mut i, inline, flag)?;
                let t: usize = v.parse().map_err(|_| format!("invalid --threads integer `{}`", v))?;
                if t == 0 {
                    return Err("--threads must be >= 1".into());
                }
                threads = t;
            }
            "--export-lean" => {
                let v = take_val(args, &mut i, inline, flag)?;
                export_path = Some(v.to_string());
            }
            "--stdlib" => {
                let v = take_val(args, &mut i, inline, flag)?;
                stdlib = Some(PathBuf::from(v));
            }
            s if s.starts_with('-') => return Err(format!("unknown flag for `prove`: {}", args[i])),
            s => {
                if path.is_some() {
                    return Err(format!("unexpected extra positional argument: {}", s));
                }
                path = Some(s.to_string());
            }
        }
        i += 1;
    }
    Ok(ProveOpts { path, bench_n, threads, export_path, stdlib })
}

fn collect_rsn_files(p: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if p.is_file() {
        out.push(p.to_path_buf());
        return Ok(());
    }
    if !p.is_dir() {
        return Err(format!("path does not exist: {}", p.display()));
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(p)
        .map_err(|e| format!("read_dir {}: {}", p.display(), e))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for e in entries {
        if e.is_dir() {
            collect_rsn_files(&e, out)?;
        } else if e.extension().and_then(|s| s.to_str()) == Some("rsn") {
            out.push(e);
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!(
            "Usage:\n  raisin check <file.rsn|dir> [--json] [--stdlib DIR]\n  raisin build <file.rsn> [-o <out>] [--opt O0|O2|O3] [--cpu auto|avx512|avx2|scalar|dispatch] [--cpu-features SPEC] [--emit elf|bin|obj|header] [--emit-header PATH] [--symbols] [--debug-info] [--cache-dir DIR] [--stdlib DIR] [--xray]\n  raisin prove [<file.rsn|dir>] [--bench N] [--threads T] [--export-lean PATH] [--stdlib DIR]\n  raisin test [<file.rsn|dir>...] [--diff] [--cpu auto|scalar|avx2|avx512|dispatch|all] [--cpu-features SPEC] [--recursion-limit N] [--stdlib DIR] [--seed N] [--rand-count N] [--json] [--json-out PATH]\n  raisin bench [--repo-root DIR] [--cpu auto|avx512|avx2|scalar] [--suite all|b1|exec|b7] [--tag TAG] [--out-json PATH] [--xray-md PATH]\n  raisin table [--input Label=PATH]... [--peer Tag=PATH]... [--rattle-antt PATH] [--formal-json PATH] [--lint-file PATH] [--verify] [--out PATH]\n  raisin xray <file.rsn> [--opt O0|O2|O3] [--cpu auto|avx512|avx2|scalar|dispatch] [--cpu-features SPEC] [--stdlib DIR]\n  raisin run <file.rsn> [--opt O0|O2|O3] [--cpu auto|avx512|avx2|scalar|dispatch] [--cpu-features SPEC] [--recursion-limit N] [--stdlib DIR] [--ref]"
        );
        std::process::exit(2);
    }

    match args[1].as_str() {
        "check" => cmd_check(&args[2..]),
        "build" => cmd_build(&args[2..]),
        "prove" => cmd_prove(&args[2..]),
        "test" => test_runner::cmd_test(&args[2..]),
        "bench" => bench_runner::cmd_bench(&args[2..]),
        "table" => grand_table::cmd_table(&args[2..]),
        "xray" => cmd_xray(&args[2..]),
        "run" => cmd_run(&args[2..]),
        other => {
            eprintln!("Unknown subcommand: {}", other);
            std::process::exit(2);
        }
    }
}

fn cmd_check(args: &[String]) {
    let opts = parse_check_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let mut files = Vec::new();
    collect_rsn_files(Path::new(&opts.path), &mut files).unwrap_or_else(|e| {
        eprintln!("{}", e);
        std::process::exit(1);
    });
    let t0 = Instant::now();
    let mut total_prove_us = 0u128;
    let mut total_mem = 0usize;
    let mut total_static = 0usize;
    let mut total_aligned = 0usize;
    for f in &files {
        let (mut mir, sm) = match compile_file_to_mir_with_stdlib(f, opts.stdlib.as_deref()) {
            Ok(v) => v,
            Err((es, sm)) => exit_diags_with_map(&es, Some(&sm), opts.json),
        };
        let sum = match prove_module(&mut mir) {
            Ok(s) => s,
            Err(es) => exit_diags_with_map(&es, Some(&sm), opts.json),
        };
        total_prove_us += sum.elapsed_us as u128;
        total_mem += sum.total_mem_ops;
        total_static += sum.static_proven_ops;
        total_aligned += sum.aligned64_ops;
    }
    let total_us = t0.elapsed().as_micros();
    if opts.json {
        println!(
            "{{\"status\":\"ok\",\"files\":{},\"total_us\":{},\"prove_us\":{},\"total_mem_ops\":{},\"static_proven_ops\":{},\"aligned64_ops\":{}}}",
            files.len(), total_us, total_prove_us, total_mem, total_static, total_aligned
        );
    } else {
        println!(
            "OK {} ({} file(s), {} us, {}/{} mem ops statically proven, {} 64B-aligned)",
            opts.path, files.len(), total_us, total_static, total_mem, total_aligned
        );
    }
}

fn cmd_build(args: &[String]) {
    let opts = parse_build_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let out_path = opts.output.unwrap_or_else(|| match opts.emit_mode {
        EmitMode::Obj => "out.o".into(),
        EmitMode::Header => "out.h".into(),
        EmitMode::Elf => "a.out".into(),
    });
    let src = fs::read_to_string(&opts.input).unwrap_or_else(|e| {
        eprintln!("read {}: {}", opts.input, e);
        std::process::exit(1);
    });

    let has_imports = source_has_import(&src);
    let t_total = Instant::now();
    // v0.9 (#13): Authenticated incremental cache salted with Cargo package version, CODEGEN_ABI_VERSION,
    // compile-time source fingerprint (build.rs), opt level, exact CpuFeatures bitmask, emit mode, and --symbols.
    let salt = build_cache_key_salt_opts(opts.opt, opts.features, opts.emit_mode, opts.symbols, opts.debug_info);
    let mut preloaded_imports: Option<(LoadedProgram, u128)> = None;
    let cache_key = if !has_imports {
        sha256_hex(format!("{}{}", salt, src).as_bytes())
    } else {
        let tl = Instant::now();
        let loaded = match load_program_from_file(Path::new(&opts.input), opts.stdlib.as_deref()) {
            Ok(v) => v,
            Err((es, sm)) => exit_diags_with_map(&es, Some(&sm), opts.xray),
        };
        let load_us = tl.elapsed().as_micros();
        let mut combined = salt;
        for sf in &loaded.source_map.files {
            combined.push_str(&sf.path);
            combined.push('\0');
            combined.push_str(&sf.source);
            combined.push('\0');
        }
        let k = sha256_hex(combined.as_bytes());
        preloaded_imports = Some((loaded, load_us));
        k
    };
    if opts.emit_header.is_none() {
        if let Some(ref cdir) = opts.cache_dir {
            let cache = IncrementalCache::open(cdir);
            if let Some(cached_bytes) = cache.get(&cache_key) {
                write_output(&out_path, &cached_bytes, opts.emit_mode == EmitMode::Elf);
                let total_us = t_total.elapsed().as_micros();
                if opts.xray {
                    println!("{{\"cache_hit\":true,\"total_us\":{},\"out_bytes\":{}}}", total_us, cached_bytes.len());
                }
                return;
            }
        }
    }

    let (lex_us, parse_us, mir_us, mut mir, sm) = if let Some((loaded, load_us)) = preloaded_imports {
        let t2 = Instant::now();
        let m = match lower_module(&loaded.ast) {
            Ok(m) => m,
            Err(es) => exit_diags_with_map(&es, Some(&loaded.source_map), opts.xray),
        };
        (0u128, load_us, t2.elapsed().as_micros(), m, loaded.source_map)
    } else {
        let mut sm = SourceMap::new();
        sm.add_file(opts.input.clone(), src.clone());
        let t0 = Instant::now();
        let toks = match lex(&src) { Ok(t) => t, Err(es) => exit_diags_with_map(&es, Some(&sm), opts.xray) };
        let lex_us = t0.elapsed().as_micros();

        let t1 = Instant::now();
        let ast = match parse(&src, &toks) { Ok(a) => a, Err(es) => exit_diags_with_map(&es, Some(&sm), opts.xray) };
        let parse_us = t1.elapsed().as_micros();

        let t2 = Instant::now();
        let m = match lower_module(&ast) { Ok(m) => m, Err(es) => exit_diags_with_map(&es, Some(&sm), opts.xray) };
        (lex_us, parse_us, t2.elapsed().as_micros(), m, sm)
    };

    let t3 = Instant::now();
    let proof_sum = match prove_module(&mut mir) { Ok(s) => s, Err(es) => exit_diags_with_map(&es, Some(&sm), opts.xray) };
    let prove_us = t3.elapsed().as_micros();

    let keep_primary_exports = opts.emit_obj || opts.xray || opts.emit_mode == EmitMode::Header || opts.emit_header.is_some();
    let _pruned_fns = raisin_prove_opt::prune_unreachable_funcs_mode(&mut mir, keep_primary_exports);

    // v0.9 (#9): C99 header emission (`--emit header` or `--emit-header <PATH>`)
    if opts.emit_mode == EmitMode::Header {
        let header_src = emit_c_header(&mir).unwrap_or_else(|e| {
            eprintln!("header error: {}", e);
            std::process::exit(1);
        });
        write_output(&out_path, header_src.as_bytes(), false);
        if let Some(ref cdir) = opts.cache_dir {
            let cache = IncrementalCache::open(cdir);
            cache.put(&cache_key, header_src.as_bytes());
        }
        return;
    }
    if let Some(ref hpath) = opts.emit_header {
        let header_src = emit_c_header(&mir).unwrap_or_else(|e| {
            eprintln!("header error: {}", e);
            std::process::exit(1);
        });
        write_output(hpath, header_src.as_bytes(), false);
    }

    let t4 = Instant::now();
    let opt_stats = optimize_module(&mut mir, opts.opt);
    let opt_us = t4.elapsed().as_micros();

    let t5 = Instant::now();
    let mut compiled = compile_module_x86_with_features(&mir, opts.features, opts.opt).unwrap_or_else(|e| {
        eprintln!("codegen error: {}", e);
        std::process::exit(1);
    });
    compiled.source_files = sm.files.iter().map(|sf| sf.path.clone()).collect();
    let codegen_us = t5.elapsed().as_micros();

    let t6 = Instant::now();
    let out_bytes = if opts.emit_obj {
        emit_elf64_obj_opts(&compiled, opts.debug_info)
    } else {
        emit_elf64_exec_full_opts(&compiled, opts.symbols, opts.debug_info).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        })
    };
    write_output(&out_path, &out_bytes, !opts.emit_obj);
    if opts.emit_header.is_none() {
        if let Some(ref cdir) = opts.cache_dir {
            let cache = IncrementalCache::open(cdir);
            cache.put(&cache_key, &out_bytes);
        }
    }
    let elf_us = t6.elapsed().as_micros();
    let total_us = t_total.elapsed().as_micros();

    let vec_loops: usize = compiled.funcs.iter().map(|f| f.vectorized_loops).sum();
    if opts.xray {
        println!(
            "{{\"cache_hit\":false,\"cpu\":\"{:?}\",\"features\":\"{}\",\"lex_us\":{},\"parse_us\":{},\"mir_us\":{},\"prove_us\":{},\"opt_us\":{},\"codegen_us\":{},\"elf_us\":{},\"total_us\":{},\"code_bytes\":{},\"out_bytes\":{},\"static_proven_ops\":{},\"total_mem_ops\":{},\"strength_reduced\":{},\"vectorized_loops\":{}}}",
            opts.cpu, opts.features.format_summary(),
            lex_us, parse_us, mir_us, prove_us, opt_us, codegen_us, elf_us, total_us,
            compiled.code.len(), out_bytes.len(), proof_sum.static_proven_ops, proof_sum.total_mem_ops,
            opt_stats.strength_reduced, vec_loops
        );
    }
}

fn cmd_prove(args: &[String]) {
    let opts = parse_prove_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let obs: Vec<ProofObligation> = if let Some(ref p) = opts.path {
        let mut files = Vec::new();
        collect_rsn_files(Path::new(p), &mut files).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        });
        let mut all = Vec::new();
        for f in &files {
            let (mir, _sm) = match compile_file_to_mir_with_stdlib(f, opts.stdlib.as_deref()) {
                Ok(v) => v,
                Err((es, sm)) => exit_diags_with_map(&es, Some(&sm), true),
            };
            all.extend(obligations_from_mir(&mir));
        }
        dedup_obligations(all)
    } else {
        generate_benchmark_suite(opts.bench_n.unwrap_or(1000))
    };

    let res = check_batch_parallel(&obs, opts.threads);
    if let Some(ep) = opts.export_path {
        let lean_src = export_to_lean4("RaisinTTExport", &obs);
        fs::write(&ep, lean_src).unwrap_or_else(|e| {
            eprintln!("write {}: {}", ep, e);
            std::process::exit(1);
        });
    }
    println!(
        "{{\"checked\":{},\"passed\":{},\"failed\":{},\"elapsed_us\":{},\"threads\":{}}}",
        res.checked, res.passed, res.failed.len(), res.elapsed_us, res.threads_used
    );
    if !res.failed.is_empty() {
        for (name, err) in &res.failed {
            eprintln!("FAILED {}: {}", name, err);
        }
        std::process::exit(1);
    }
}

fn cmd_xray(args: &[String]) {
    let mut forwarded = args.to_vec();
    forwarded.push("--xray".into());
    forwarded.push("--emit=obj".into());
    let tmp = std::env::temp_dir().join(format!("raisin_xray_{}.o", std::process::id()));
    forwarded.push("-o".into());
    forwarded.push(tmp.to_string_lossy().into_owned());
    cmd_build(&forwarded);
    let _ = fs::remove_file(&tmp);
}

fn cmd_run(args: &[String]) {
    let mut input: Option<String> = None;
    let mut opt = OptLevel::O3;
    let mut features = CpuFeatures::detect_host().1;
    let mut feature_specs: Vec<String> = Vec::new();
    let mut stdlib: Option<PathBuf> = None;
    let mut use_ref = false;
    let mut recursion_limit = EvalConfig::default().max_recursion_depth;
    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--opt" => {
                let v = take_val(args, &mut i, inline, flag).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                opt = parse_opt_val(v).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
            }
            "--cpu" => {
                let v = take_val(args, &mut i, inline, flag).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                features = parse_cpu_val(v).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); }).1;
            }
            "--cpu-features" => {
                let v = take_val(args, &mut i, inline, flag).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                feature_specs.push(v.to_string());
            }
            "--recursion-limit" => {
                let v = take_val(args, &mut i, inline, flag).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                recursion_limit = v.parse::<usize>().ok().filter(|&n| n >= 1).unwrap_or_else(|| {
                    eprintln!("invalid --recursion-limit `{}` (expected integer >= 1)", v);
                    std::process::exit(2);
                });
            }
            "--stdlib" => {
                let v = take_val(args, &mut i, inline, flag).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(2); });
                stdlib = Some(PathBuf::from(v));
            }
            "--ref" => {
                if inline.is_some() { eprintln!("--ref takes no value"); std::process::exit(2); }
                use_ref = true;
            }
            s if s.starts_with('-') => { eprintln!("unknown flag for `run`: {}", args[i]); std::process::exit(2); }
            s => {
                if input.is_some() { eprintln!("unexpected extra positional argument: {}", s); std::process::exit(2); }
                input = Some(s.to_string());
            }
        }
        i += 1;
    }
    for spec in &feature_specs {
        if let Err(e) = features.apply_spec(spec) {
            eprintln!("argument error: {}", e);
            std::process::exit(2);
        }
    }
    let file = input.unwrap_or_else(|| { eprintln!("missing input .rsn file"); std::process::exit(2); });
    let (mut mir, sm) = match compile_file_to_mir_with_stdlib(Path::new(&file), stdlib.as_deref()) {
        Ok(v) => v,
        Err((es, sm)) => exit_diags_with_map(&es, Some(&sm), false),
    };
    let _ = match prove_module(&mut mir) { Ok(s) => s, Err(es) => exit_diags_with_map(&es, Some(&sm), false) };
    if !mir.funcs.iter().any(|f| f.name == "main") {
        eprintln!(
            "error[E_NO_MAIN]: cannot run `{}` because no `fn main` was found\n  = hint: add `fn main() -> i32`, or use `raisin build --emit obj` for libraries / `raisin test` for `@test` modules",
            file
        );
        std::process::exit(1);
    }
    optimize_module(&mut mir, opt);
    if use_ref || !(cfg!(target_os = "linux") && cfg!(target_arch = "x86_64")) {
        let mut heap = EvalHeap::default();
        let cfg = EvalConfig { max_recursion_depth: recursion_limit, ..EvalConfig::default() };
        match eval_fn_with_config(&mir, "main", &[], &mut heap, cfg) {
            Ok(v) => println!("{:?}", v),
            Err(e) => { eprintln!("trap: {:?}", e); std::process::exit(1); }
        }
        return;
    }
    let compiled = compile_module_x86_with_features(&mir, features, opt).unwrap_or_else(|e| { eprintln!("codegen error: {}", e); std::process::exit(1); });
    let elf = emit_elf64_exec(&compiled).unwrap_or_else(|e| { eprintln!("{}", e); std::process::exit(1); });
    let bin = std::env::temp_dir().join(format!("raisin_run_{}", std::process::id()));
    write_output(&bin.to_string_lossy(), &elf, true);
    let st = std::process::Command::new(&bin).status().unwrap_or_else(|e| { eprintln!("exec failed: {}", e); std::process::exit(1); });
    let _ = fs::remove_file(&bin);
    std::process::exit(st.code().unwrap_or(1));
}

fn write_output(path: &str, bytes: &[u8], make_exec: bool) {
    fs::write(path, bytes).unwrap_or_else(|e| { eprintln!("write {}: {}", path, e); std::process::exit(1); });
    #[cfg(unix)]
    if make_exec {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o755));
    }
}

fn exit_diags_with_map(diags: &[raisin_core::Diagnostic], sm: Option<&SourceMap>, json: bool) -> ! {
    if !json {
        if let Some(map) = sm {
            eprintln!("{}", render_diagnostics(diags, map));
            std::process::exit(1);
        }
    }
    let mut seen: std::collections::HashSet<(String, u32, u32, u32, String)> = std::collections::HashSet::new();
    for d in diags {
        if !seen.insert((d.code.to_string(), d.span.file_id, d.span.line, d.span.col, d.message.clone())) {
            continue;
        }
        if json {
            eprintln!("{}", d.to_json());
        } else {
            eprintln!("{}:{}:{}: {}", d.code, d.span.line, d.span.col, d.message);
        }
    }
    std::process::exit(1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emits_valid_elf64_exec_and_obj_with_avx512() {
        let src = r#"
module smoke;
struct Particle { x: f32, vx: f32 }
fn step_avx(n: u64, dt: f32, p: inout Table<Particle>) -> void
    effect(pure)
    requires(p.len >= n)
{
    for i in 0..n {
        p[i].x = p[i].x + p[i].vx * dt;
    }
}
fn main() -> u64 effect(pure) {
    let a: u64 = 20;
    let b: u64 = 22;
    return a +% b;
}
"#;
        let toks = lex(src).unwrap();
        let ast = parse(src, &toks).unwrap();
        let mut mir = lower_module(&ast).unwrap();
        let psum = prove_module(&mut mir).unwrap();
        assert_eq!(psum.static_proven_ops, 3);
        optimize_module(&mut mir, OptLevel::O3);
        let compiled = compile_module_x86(&mir, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(compiled.funcs[0].vectorized_loops, 1);
        assert!(compiled.funcs[0].used_avx);
        let exec = emit_elf64_exec(&compiled).unwrap();
        assert_eq!(&exec[0..4], b"\x7fELF");
        assert_eq!(exec[16], 2); // ET_EXEC
        let obj = emit_elf64_obj(&compiled);
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(obj[16], 1); // ET_REL
    }

    #[test]
    fn round3_backend_reloc_overflow_width_cast_and_simd_soundness() {
        use raisin_core::compile_to_mir;

        // R3-4 (F21): External call produces `.rela.text` R_X86_64_PLT32 relocation in ET_REL and is rejected in static ET_EXEC!
        let src_ext = r#"
module m_ext;
extern fn ext_add(x: u64) -> u64 effect(io);
fn caller(x: u64) -> u64 effect(io) {
    return ext_add(x);
}
"#;
        let mut mir_ext = compile_to_mir(src_ext).unwrap();
        prove_module(&mut mir_ext).unwrap();
        let comp_ext = compile_module_x86(&mir_ext, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_ext.reloc_calls.len(), 1);
        assert_eq!(comp_ext.reloc_calls[0].1, "ext_add");
        assert!(emit_elf64_exec(&comp_ext).is_err(), "F21 static ET_EXEC must reject unresolved external calls");
        let obj_ext = emit_elf64_obj(&comp_ext);
        let e_shnum = u16::from_le_bytes([obj_ext[60], obj_ext[61]]);
        assert_eq!(e_shnum, 7, "ET_REL with extern call must include .rela.text section");
        assert!(obj_ext.windows(10).any(|w| w == b".rela.text"), "ET_REL must contain .rela.text header name");
        assert!(obj_ext.windows(7).any(|w| w == b"ext_add"), "ET_REL must contain SHN_UNDEF ext_add symbol");

        // R3-4 (F20): ArenaAllocSlice emits pre-scale `u64::MAX / 4` overflow check (`0x3fff_ffff_ffff_ffff`)
        let src_alloc = r#"
module m_alloc;
fn alloc_f32(a: inout Arena, n: u64) -> u64 effect(pure) {
    let s = a.alloc_slice::<f32>(n);
    return s.len;
}
"#;
        let mut mir_alloc = compile_to_mir(src_alloc).unwrap();
        prove_module(&mut mir_alloc).unwrap();
        let comp_alloc = compile_module_x86(&mir_alloc, CpuTarget::Avx512, OptLevel::O3).unwrap();
        let max_f32_len_bytes = (u64::MAX / 4).to_le_bytes();
        assert!(
            comp_alloc.code.windows(8).any(|w| w == max_f32_len_bytes),
            "F20 ArenaAllocSlice must check len <= u64::MAX / elem_bytes before scaling"
        );

        // R3-4 (F15.a): Literal-bound vectorized loop (`0..16`) materializes end=16 via read_gpr cleanly
        let src_litloop = r#"
module m_litloop;
fn scale16(s: inout MutSlice<f32>, k: f32) -> void effect(pure) requires(s.len >= 16) {
    for i in 0..16 {
        s[i] = s[i] * k;
    }
}
"#;
        let mut mir_ll = compile_to_mir(src_litloop).unwrap();
        prove_module(&mut mir_ll).unwrap();
        let comp_ll = compile_module_x86(&mir_ll, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_ll.funcs[0].vectorized_loops, 1);

        // Turn-4 F06: Hand-crafted MIR with SIMD Call return or malformed Store/SimdReduce operand MUST fail backend lowering!
        {
            use raisin_core::mir::{MirInst, MirType, PrimType, SimdType};
            let mut bad_call = mir_ext.clone();
            let simd16 = MirType::Simd(SimdType { elem: PrimType::F32, lanes: 16 });
            let rv = bad_call.funcs[0].vreg_types.len() as u32;
            bad_call.funcs[0].vreg_types.push(simd16.clone());
            bad_call.funcs[0].blocks[0].insts.insert(0, MirInst::Call {
                dst: Some(rv),
                callee: "ext_simd".into(),
                args: vec![],
                ret_ty: simd16,
                is_extern: true,
                span: raisin_core::diag::Span::default(),
            });
            assert!(
                compile_module_x86(&bad_call, CpuTarget::Avx512, OptLevel::O0).is_err(),
                "Turn-4 F06: x86 backend must reject SIMD Call return in MIR"
            );
        }

        // R3-4 (F15): Unproven scalar Store MUST be rejected at backend boundary
        let src_store = r#"
module m_store;
fn bad_store(s: inout MutSlice<u32>, i: u64) -> void effect(pure) {
    s[i] = 1u32;
}
"#;
        let mir_store = compile_to_mir(src_store).unwrap();
        assert!(compile_module_x86(&mir_store, CpuTarget::Avx512, OptLevel::O3).is_err(), "F15 must reject Unproven Store");

        // R3-5 (F24.a + Cast + U8 + Scalar SIMD rejection):
        let src_width = r#"
module m_width;
fn cmp_and_cast(a: i32, b: i32, c: u8, f: f32) -> f64 effect(pure) {
    let mut r: i64 = 0i64;
    if a < b {
        r = a as i64;
    } else {
        r = b as i64;
    }
    let _not_c: u8 = ~c;
    let d: f64 = f as f64;
    return d + (r as f64);
}
"#;
        let mut mir_w = compile_to_mir(src_width).unwrap();
        prove_module(&mut mir_w).unwrap();
        let comp_w = compile_module_x86(&mir_w, CpuTarget::Avx512, OptLevel::O3).unwrap();
        // Verify movsxd (`48 63`) and cvtss2sd (`F3 0F 5A`) were actually emitted!
        assert!(comp_w.code.windows(2).any(|w| w == [0x48, 0x63]), "Cast I32->I64 must emit movsxd");
        assert!(comp_w.code.windows(3).any(|w| w == [0xF3, 0x0F, 0x5A]), "Cast F32->F64 must emit cvtss2sd");

        // R3-5: Scalar CPU target MUST reject SIMD Copy/Load instead of emitting AVX-512 ZMM instructions!
        let src_simd_scalar = r#"
module m_ss;
fn vcopy(s: Slice<f32>) -> f32 effect(pure) requires(s.len >= 16) {
    let v: v16f32 = simd::load(s, 0u64);
    let v2: v16f32 = v;
    return simd::hsum(v2);
}
"#;
        let mut mir_ss = compile_to_mir(src_simd_scalar).unwrap();
        prove_module(&mut mir_ss).unwrap();
        assert!(compile_module_x86(&mir_ss, CpuTarget::Scalar, OptLevel::O3).is_err(), "Scalar target must reject SIMD ops");
        assert!(compile_module_x86(&mir_ss, CpuTarget::Avx512, OptLevel::O3).is_ok());

        // Turn-5 P0-2 / F06: Loop-carried scalar recurrence (`y = s[i] + y; s[i] = y; return y;`) MUST NOT be vectorized!
        let src_rec = r#"
module m_rec;
fn prefix_sum(s: inout MutSlice<f32>) -> f32 effect(pure) {
    let mut y: f32 = 0.0f32;
    for i in 0..s.len {
        y = s[i] + y;
        s[i] = y;
    }
    return y;
}
"#;
        let mut mir_rec = compile_to_mir(src_rec).unwrap();
        prove_module(&mut mir_rec).unwrap();
        let comp_rec = compile_module_x86(&mir_rec, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_rec.funcs[0].vectorized_loops, 0, "P0-2: recurrence + live-out loop MUST NOT vectorize");
        // Verify RefEval produces exact prefix sum 16.0 on sixteen 1.0f32 elements!
        let mut heap = raisin_core::EvalHeap::default();
        let mut bytes = Vec::with_capacity(16 * 4);
        for _ in 0..16 { bytes.extend_from_slice(&1.0f32.to_le_bytes()); }
        let slice_val = heap.alloc_slice_from_bytes(raisin_core::PrimType::F32, bytes);
        let res = raisin_core::eval_fn(&mir_rec, "prefix_sum", &[slice_val], &mut heap).unwrap();
        assert_eq!(res, raisin_core::Val::F32(16.0), "P0-2: prefix_sum must return 16.0");

        // Turn-5 P0-5: Repeated assembler label binding MUST fail finalize()!
        let mut bad_asm = asm_x86::X86Asm::new();
        let l0 = bad_asm.new_label();
        bad_asm.bind_label(l0);
        bad_asm.bind_label(l0);
        assert!(bad_asm.finalize().is_err(), "P0-5: repeated bind_label must return Err from finalize()");

        // Turn-5 P0-4: Hand-crafted SliceLen on scalar (missing len_slot) MUST fail backend lowering!
        let mut bad_len = compile_to_mir("module m_bl; fn f(x: u64) -> u64 effect(pure) { return x; }").unwrap();
        let dst_v = bad_len.funcs[0].vreg_types.len() as u32;
        bad_len.funcs[0].vreg_types.push(raisin_core::MirType::Prim(raisin_core::PrimType::U64));
        bad_len.funcs[0].blocks[0].insts.insert(0, raisin_core::MirInst::SliceLen { dst: dst_v, slice: 0 });
        assert!(compile_module_x86(&bad_len, CpuTarget::Avx512, OptLevel::O0).is_err(), "P0-4: SliceLen missing len_slot must Err");
    }

    #[test]
    fn backend_soundness_rejects_unlowered_and_bad_abi() {
        use raisin_core::compile_to_mir;
        // F22 -> X86-002: >6 GPR call-site arguments now marshal via 16B-aligned SysV stack args cleanly!
        let src_abi = r#"
module m_abi;
fn many(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) -> u64 effect(pure) { return g; }
fn caller() -> u64 effect(pure) { return many(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64); }
"#;
        let mir_abi = compile_to_mir(src_abi).unwrap();
        let comp_abi = compile_module_x86(&mir_abi, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(comp_abi.funcs.len(), 2);

        // X86-002 + Wave-27 X86-027: Small ArenaInit (<= 32768B) promotes zero-syscall onto stack;
        // Large ArenaInit (> 32768B) lowers cleanly with sys_mmap + ud2 guards!
        let src_arena = r#"
module m_arena;
struct P2 { x: f32, y: f32 }
fn local_a() -> u64 effect(pure) {
    arena tmp(65536u64) {
        let s = tmp.alloc_slice::<u32>(4u64);
        let t = tmp.alloc_table::<P2>(8u64);
        return s.len +% t.len;
    }
}
fn local_stack_tier1() -> u64 effect(pure) {
    arena tmp(4096u64) {
        let s = tmp.alloc_slice::<u32>(4u64);
        return s.len;
    }
}
"#;
        let mut mir_arena = compile_to_mir(src_arena).unwrap();
        prove_module(&mut mir_arena).unwrap();
        let comp_arena = compile_module_x86(&mir_arena, CpuTarget::Avx512, OptLevel::O3).unwrap();
        // Verify Linux sys_mmap (`0F 05` syscall) and safety trap (`0F 0B` ud2) are emitted!
        assert!(comp_arena.code.windows(2).any(|w| w == [0x0F, 0x05]), "ArenaInit must emit sys_mmap syscall");
        assert!(comp_arena.code.windows(2).any(|w| w == [0x0F, 0x0B]), "ArenaInit/Alloc must emit ud2 trap guards");

        // F21: Unresolved call target rejected explicitly at backend boundary (never silent nop!)
        let src_call = r#"
module m_call;
fn helper(x: u64) -> u64 effect(pure) { return x; }
fn bad_call() -> u64 effect(pure) { return helper(1u64); }
"#;
        let mut mir_call = compile_to_mir(src_call).unwrap();
        for inst in &mut mir_call.funcs[1].blocks[0].insts {
            if let raisin_core::MirInst::Call { callee, .. } = inst {
                *callee = "nonexistent_fn".into();
            }
        }
        assert!(compile_module_x86(&mir_call, CpuTarget::Avx512, OptLevel::O3).is_err(), "F21 must reject unresolved call");

        // F15: Unproven SIMD load rejected at backend boundary
        let src_simd = r#"
module m_simd;
fn bad_simd(s: Slice<f32>, i: u64) -> f32 effect(pure) {
    let v: v16f32 = simd::load(s, i);
    return simd::hsum(v);
}
"#;
        let mir_simd = compile_to_mir(src_simd).unwrap();
        assert!(compile_module_x86(&mir_simd, CpuTarget::Avx512, OptLevel::O3).is_err(), "F15 must reject Unproven SIMD load");

        // F24: f64 comparisons lower cleanly on both AVX-512 and AVX2 (using ucomisd + PF NaN check)
        let src_f64 = r#"
module m_f64;
fn cmp_f64(a: f64, b: f64) -> bool effect(pure) {
    return a < b;
}
"#;
        let mut mir_f64 = compile_to_mir(src_f64).unwrap();
        prove_module(&mut mir_f64).unwrap();
        assert!(compile_module_x86(&mir_f64, CpuTarget::Avx512, OptLevel::O3).is_ok());
        assert!(compile_module_x86(&mir_f64, CpuTarget::Avx2, OptLevel::O3).is_ok());
    }

    #[test]
    fn x86_002_overlap_guard_gpr_pools_cmov_safety_and_o2_o3_split() {
        use raisin_core::compile_to_mir;
        use std::process::Command;

        let disasm = |obj: &[u8], tag: &str| -> String {
            let p = std::env::temp_dir().join(format!("raisin_x86_002_{}_{}.o", std::process::id(), tag));
            fs::write(&p, obj).unwrap();
            let out = Command::new("objdump").args(["-d", "-M", "intel"]).arg(&p).output().unwrap();
            let _ = fs::remove_file(&p);
            assert!(out.status.success());
            let s = String::from_utf8_lossy(&out.stdout).to_ascii_lowercase();
            assert!(!s.contains("(bad)") && !s.contains("<unknown>"), "bad disasm in {}:\n{}", tag, s);
            s
        };

        // 1. P0-01: Non-inout `MutSlice` copy MUST emit runtime overlap guard (`neg rax`) + `movss` scalar fallback on AVX-512!
        let src_overlap = r#"
module m_overlap;
fn cp_may_alias(s: MutSlice<f32>, d: MutSlice<f32>, n: u64) -> void
    effect(pure)
    requires(s.len >= n)
    requires(d.len >= n)
{
    for i in 0..n {
        d[i] = s[i];
    }
}
"#;
        let mut mir_ov = compile_to_mir(src_overlap).unwrap();
        prove_module(&mut mir_ov).unwrap();
        optimize_module(&mut mir_ov, OptLevel::O3);
        let c_ov_512 = compile_module_x86(&mir_ov, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(c_ov_512.funcs[0].vectorized_loops, 1);
        let d_ov_512 = disasm(&emit_elf64_obj(&c_ov_512), "ov_512");
        assert!(d_ov_512.contains("neg") && d_ov_512.contains("movss") && d_ov_512.contains("zmm"),
            "P0-01 AVX-512 MayAlias copy must contain overlap check + scalar movss fallback + zmm fast path:\n{}", d_ov_512);

        // 2. Zero-overhead Law 3 disjointness: `x: Slice<f32>, y: inout MutSlice<f32>` MUST NOT emit overlap guard (`neg`)!
        let src_saxpy = r#"
module m_saxpy;
fn saxpy(n: u64, a: f32, x: Slice<f32>, y: inout MutSlice<f32>) -> void
    effect(pure)
    requires(x.len >= n)
    requires(y.len >= n)
{
    for i in 0..n {
        y[i] = y[i] + a * x[i];
    }
}
"#;
        let mut mir_sx = compile_to_mir(src_saxpy).unwrap();
        prove_module(&mut mir_sx).unwrap();
        optimize_module(&mut mir_sx, OptLevel::O3);
        let c_sx_o2 = compile_module_x86(&mir_sx, CpuTarget::Avx512, OptLevel::O2).unwrap();
        let c_sx_o3 = compile_module_x86(&mir_sx, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(c_sx_o2.funcs[0].vectorized_loops, 0, "O2 must stay scalar (distinct from O3 vectorization)");
        assert_eq!(c_sx_o3.funcs[0].vectorized_loops, 1, "O3 must vectorize disjoint saxpy");
        let d_sx_o3 = disasm(&emit_elf64_obj(&c_sx_o3), "sx_o3");
        assert!(d_sx_o3.contains("zmm") && !d_sx_o3.contains("neg"),
            "Law 3 disjoint saxpy must vectorize with ZERO runtime overlap guard:\n{}", d_sx_o3);

        // 3. P1-04: 5-GPR (call), 8-GPR (arena alloc), and 11-GPR (pure leaf) spill-pressure matrix (14 live vars each!)
        let src_pools = r#"
module m_pools;
fn leaf_id(x: u64) -> u64 effect(pure) { return x +% 1u64; }
fn pool5_call(a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let c: u64 = leaf_id(a);
    return (((((((((((c +% v1) +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12;
}
fn pool8_arena(ar: inout Arena, a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let s = ar.alloc_slice::<u64>(2u64);
    s[0u64] = v1;
    return (((((((((((s[0u64] +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12);
}
fn pool11_leaf(a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let v13: u64 = a +% 13u64; let v14: u64 = a +% 14u64;
    return (((((((((((((v1 +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12) +% v13) +% v14);
}
"#;
        let mut mir_p = compile_to_mir(src_pools).unwrap();
        prove_module(&mut mir_p).unwrap();
        optimize_module(&mut mir_p, OptLevel::O3);
        let c_p = compile_module_x86(&mir_p, CpuTarget::Avx2, OptLevel::O3).unwrap();
        let d_p = disasm(&emit_elf64_obj(&c_p), "pools");
        assert!(d_p.contains("r15") && d_p.contains("rbx"), "callee-saved registers must be saved/restored");

        // 4. Trap-safe CMOV: pure branch emits `cmove` at O3; div branch MUST NOT emit `cmov`!
        let src_cmov = r#"
module m_cmov;
fn pure_sel(flag: u64, x: u64) -> u64 effect(pure) {
    let mut r: u64 = 0u64;
    if flag == 0u64 {
        r = x +% 11u64;
    } else {
        r = x +% 29u64;
    }
    return r;
}
@verify(checked)
fn trap_sel(flag: u64, x: u64, d: u64) -> u64 effect(pure) {
    let mut r: u64 = 0u64;
    if flag == 0u64 {
        r = x / d;
    } else {
        r = 1u64;
    }
    return r;
}
"#;
        let mut mir_cm = compile_to_mir(src_cmov).unwrap();
        prove_module(&mut mir_cm).unwrap();
        let mut mir_cm_o3 = mir_cm.clone();
        optimize_module(&mut mir_cm_o3, OptLevel::O3);
        let c_cm_o3 = compile_module_x86(&mir_cm_o3, CpuTarget::Avx2, OptLevel::O3).unwrap();
        let d_cm = disasm(&emit_elf64_obj(&c_cm_o3), "cmov");
        assert!(d_cm.contains("cmove"), "pure diamond at O3 should emit cmove:\n{}", d_cm);
        // Check trap_sel section specifically does not emit cmov
        let trap_sec = d_cm.split("<trap_sel>").nth(1).unwrap_or("");
        assert!(!trap_sec.contains("cmov"), "div arm MUST NOT speculate via cmov:\n{}", trap_sec);
    }

    #[test]
    fn x86_005_noalias_mayalias_guard_zero_loop_spills_and_fma() {
        use raisin_core::compile_to_mir;
        use std::process::Command;

        let disasm = |obj: &[u8], tag: &str| -> String {
            let p = std::env::temp_dir().join(format!("raisin_x86_005_{}_{}.o", std::process::id(), tag));
            fs::write(&p, obj).unwrap();
            let out = Command::new("objdump").args(["-d", "-M", "intel"]).arg(&p).output().unwrap();
            let _ = fs::remove_file(&p);
            assert!(out.status.success());
            let s = String::from_utf8_lossy(&out.stdout).to_ascii_lowercase();
            assert!(!s.contains("(bad)") && !s.contains("<unknown>"), "bad disasm in {}:\n{}", tag, s);
            s
        };

        // 1. Soundness regression: `(AliasClass::NoAlias, AliasClass::MayAlias)` MUST emit runtime overlap guard!
        // Here `d` is `inout MutSlice<f32>` (NoAlias) while `s` is `MutSlice<f32>` (MayAlias) — could alias `d` if caller violates C-ABI or passes aliased ptrs.
        let src_nm = r#"
module m_noalias_mayalias;
fn mix_nm(a: inout Arena, ext: MutSlice<f32>, n: u64) -> void
    effect(pure)
    requires(ext.len >= n)
{
    let loc: MutSlice<f32> = a.alloc_slice::<f32>(n);
    for i in 0..n {
        ext[i] = loc[i] + 1.0f32;
    }
}
"#;
        let mut mir_nm = compile_to_mir(src_nm).unwrap();
        prove_module(&mut mir_nm).unwrap();
        optimize_module(&mut mir_nm, OptLevel::O3);
        let c_nm = compile_module_x86(&mir_nm, CpuTarget::Avx512, OptLevel::O3).unwrap();
        assert_eq!(c_nm.funcs[0].vectorized_loops, 1);
        let d_nm = disasm(&emit_elf64_obj(&c_nm), "nm_512");
        assert!(d_nm.contains("neg") && d_nm.contains("movss") && d_nm.contains("zmm"),
            "X86-005 (NoAlias, MayAlias) MUST emit runtime overlap guard + scalar fallback + zmm path:\n{}", d_nm);

        // 2. B6 ExprC MUST compile with ZERO `[rbp-` loop-body spills!
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let b6_src = fs::read_to_string(repo_root.join("benchmarks/workloads/b6_exprc.rsn")).unwrap();
        let mut mir_b6 = compile_to_mir(&b6_src).unwrap();
        prove_module(&mut mir_b6).unwrap();
        optimize_module(&mut mir_b6, OptLevel::O3);
        let c_b6 = compile_module_x86(&mir_b6, CpuTarget::Avx512, OptLevel::O3).unwrap();
        let d_b6 = disasm(&emit_elf64_obj(&c_b6), "b6_512");
        // Parse `(addr, text)` per instruction and compute loop span `[min_back_target, max_back_addr]`.
        let mut insns: Vec<(u64, &str)> = Vec::new();
        for line in d_b6.lines() {
            let t = line.trim();
            if let Some((addr_s, rest)) = t.split_once(':') {
                if !addr_s.is_empty() && addr_s.chars().all(|c| c.is_ascii_hexdigit()) {
                    if let Ok(addr) = u64::from_str_radix(addr_s, 16) {
                        insns.push((addr, rest));
                    }
                }
            }
        }
        let mut loop_lo = u64::MAX;
        let mut loop_hi = 0u64;
        for &(addr, rest) in &insns {
            let ops = rest.split_once('\t').map(|(_, r)| r).unwrap_or("");
            // GNU objdump puts a second `\t` between hex bytes and mnemonic; LLVM puts `\t` between mnemonic and operand.
            let mut toks = ops.split_whitespace()
                .skip_while(|t| t.len() == 2 && t.chars().all(|c| c.is_ascii_hexdigit()));
            let mnem = toks.next().unwrap_or("");
            if mnem.starts_with('j') {
                if let Some(tgt_s) = toks.next() {
                    let clean = tgt_s.trim_start_matches("0x");
                    if let Ok(tgt) = u64::from_str_radix(clean, 16) {
                        if tgt < addr {
                            loop_lo = loop_lo.min(tgt);
                            loop_hi = loop_hi.max(addr);
                        }
                    }
                }
            }
        }
        assert!(loop_lo < loop_hi, "B6 ExprC must contain a loop:\n{}", d_b6);
        let b6_loop_spills = insns.iter()
            .filter(|&&(a, rest)| a >= loop_lo && a <= loop_hi && (rest.contains("[rbp-") || rest.contains("[rbp -")))
            .count();
        assert_eq!(b6_loop_spills, 0, "X86-005 B6 ExprC must have 0 loop-body stack spills:\n{}", d_b6);

        // 3. B5 RayTrace `@fast_math` MUST emit general DAG `vfmadd`/`vfmsub` on AVX-512 & AVX2!
        let b5_src = fs::read_to_string(repo_root.join("benchmarks/workloads/b5_raytrace.rsn")).unwrap();
        let mut mir_b5 = compile_to_mir(&b5_src).unwrap();
        prove_module(&mut mir_b5).unwrap();
        optimize_module(&mut mir_b5, OptLevel::O3);
        for (cpu, tag) in [(CpuTarget::Avx512, "b5_512"), (CpuTarget::Avx2, "b5_avx2")] {
            let c_b5 = compile_module_x86(&mir_b5, cpu, OptLevel::O3).unwrap();
            let d_b5 = disasm(&emit_elf64_obj(&c_b5), tag);
            assert!(d_b5.contains("vfmadd") && d_b5.contains("vfmsub"),
                "X86-005 B5 ({:?}) must emit vfmadd + vfmsub:\n{}", cpu, d_b5);
        }
    }

    #[test]
    fn v09_cli_cache_symbols_header_features_and_no_main_guards() {
        use raisin_core::compile_to_mir;

        // #10: Missing `fn main` MUST return E_NO_MAIN on ET_EXEC (never jump into helper offset 0!)
        let lib_src = "module m_lib;\n@export(\"lib_add\")\nfn lib_add(a: u64, b: u64) -> u64 effect(pure) { return a +% b; }\n";
        let mut mir_lib = compile_to_mir(lib_src).unwrap();
        prove_module(&mut mir_lib).unwrap();
        let comp_lib = compile_module_x86(&mir_lib, CpuTarget::Avx2, OptLevel::O3).unwrap();
        let err = emit_elf64_exec(&comp_lib).unwrap_err();
        assert!(err.contains("E_NO_MAIN"), "expected E_NO_MAIN, got: {}", err);

        // #9: C99 header emission reflects exact SysV ABI for primitives, Slice<T>, inout u64
        let abi_src = r#"
module m_abi_hdr;
struct Vec2 { x: f32, y: f32 }
@export("c_scale")
fn c_scale(xs: Slice<f32>, out: inout MutSlice<f32>, cnt: inout u64, tbl: Table<Vec2>) -> i32 effect(pure) {
    return 0i32;
}
"#;
        let mir_abi = compile_to_mir(abi_src).unwrap();
        let hdr = emit_c_header(&mir_abi).unwrap();
        assert!(hdr.contains("int32_t c_scale("), "header missing export decl:\n{}", hdr);
        assert!(hdr.contains("const float* xs_ptr, uint64_t xs_len"), "header missing Slice pair:\n{}", hdr);
        assert!(hdr.contains("float* out_ptr, uint64_t out_len"), "header missing MutSlice pair:\n{}", hdr);
        assert!(hdr.contains("uint64_t* cnt"), "header missing inout pointer:\n{}", hdr);
        assert!(hdr.contains("void* const* tbl_cols, uint64_t tbl_len"), "header missing Table pair:\n{}", hdr);

        // #9: `--symbols` emits valid ET_EXEC with 7 section headers (.symtab/.strtab/.shstrtab) and _start + main
        let main_src = "module m_sym;\nfn helper(x: u64) -> u64 effect(pure) { return x +% 1u64; }\nfn main() -> u64 effect(pure) { return helper(41u64); }\n";
        let mut mir_sym = compile_to_mir(main_src).unwrap();
        prove_module(&mut mir_sym).unwrap();
        let comp_sym = compile_module_x86(&mir_sym, CpuTarget::Avx2, OptLevel::O3).unwrap();
        let exec_sym = emit_elf64_exec_opts(&comp_sym, true).unwrap();
        let e_shnum = u16::from_le_bytes([exec_sym[60], exec_sym[61]]);
        assert_eq!(e_shnum, 7, "--symbols ET_EXEC must emit 7 section headers");
        assert!(exec_sym.windows(7).any(|w| w == b".symtab"), "missing .symtab");
        assert!(exec_sym.windows(6).any(|w| w == b"_start"), "missing _start symbol");
        assert!(exec_sym.windows(6).any(|w| w == b"helper"), "missing helper symbol");

        // #13: Comment-safe import detection + distinct versioned cache salt
        assert!(!source_has_import("module m;\n// import fake;\n/* import block */\nfn main() -> i32 effect(pure) { let s = b\"import x\"; return 0i32; }\n"));
        assert!(source_has_import("module m;\nimport std::net;\nfn main() -> i32 effect(pure) { return 0i32; }\n"));
        let f_skx = {
            let mut f = CpuFeatures::from_target(CpuTarget::Avx512);
            f.apply_spec("-sha,-vpclmul").unwrap();
            f
        };
        let s1 = build_cache_key_salt(OptLevel::O3, CpuFeatures::from_target(CpuTarget::Avx512), EmitMode::Elf, false);
        let s2 = build_cache_key_salt(OptLevel::O3, f_skx, EmitMode::Elf, false);
        let s3 = build_cache_key_salt(OptLevel::O3, CpuFeatures::from_target(CpuTarget::Avx512), EmitMode::Elf, true);
        assert_ne!(s1, s2, "distinct CpuFeatures must produce distinct cache keys");
        assert_ne!(s1, s3, "--symbols must produce a distinct cache key");
        assert!(s1.contains(env!("RAISIN_COMPILER_FINGERPRINT")), "cache key must embed build.rs compiler fingerprint");

        // #7: Flag-order independent `--cpu-features` parsing
        let args: Vec<String> = ["--cpu-features=-sha", "--cpu=avx512", "foo.rsn", "--symbols", "--emit=elf"]
            .iter().map(|s| s.to_string()).collect();
        let parsed = parse_build_args(&args).unwrap();
        assert!(parsed.features.avx512 && !parsed.features.sha_ni && parsed.symbols);
    }

    #[test]
    fn wave22_p0_trap04_freeze_no_stack_promo_zero_mseal_and_arrays() {
        let src = r#"
module w22_x86_unit;
struct Row { tag: u64, lanes: [u32; 8] }
fn freeze_it(a: inout Arena) -> void effect(pure) {
    a.freeze();
}
fn main() -> u64 effect(pure) {
    let mut ans: u64 = 0u64;
    // Small <= 2048B arena reaching ArenaFreeze via fn_freezes MUST NOT be stack-promoted!
    arena small_a(512u64) {
        let mut s: MutSlice<u8> = small_a.alloc_slice::<u8>(32u64);
        s[0] = 9u8;
        freeze_it(small_a);
        let ro: Slice<u8> = s[0..32];
        ans = ro[0] as u64;
    }
    let mut arr: [u32; 8] = [1u32; 8];
    arr[3] = 40u32;
    let r: Row = Row { tag: 1u64, lanes: arr };
    return ans +% r.tag +% (r.lanes[3] as u64);
}
"#;
        let mut mir = raisin_core::compile_to_mir(src).unwrap();
        prove_module(&mut mir).unwrap();
        let comp = compile_module_x86(&mir, CpuTarget::Scalar, OptLevel::O3).unwrap();
        let elf = emit_elf64_exec(&comp).unwrap();
        assert!(elf.starts_with(b"\x7fELF"));
        // Verify SYS_mprotect (mov eax, 10 -> b8 0a 00 00 00) is emitted and SYS_mseal (462 -> b8 ce 01 00 00) is NOT!
        assert!(comp.code.windows(5).any(|w| w == [0xB8, 10, 0, 0, 0]), "ArenaFreeze must emit SYS_mprotect (10)");
        assert!(!comp.code.windows(5).any(|w| w == [0xB8, 0xCE, 0x01, 0x00, 0x00]), "P0-TRAP-03: ArenaFreeze MUST NOT emit SYS_mseal (462)");
        // Verify SYS_mmap (9 -> b8 09 00 00 00) is emitted for small_a(512) (P0-TRAP-04: never stack-promoted!)
        assert!(comp.code.windows(5).any(|w| w == [0xB8, 9, 0, 0, 0]), "P0-TRAP-04: frozen 512B arena must use SYS_mmap, not stack_buf");
    }
}
