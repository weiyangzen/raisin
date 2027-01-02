// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Standalone Zero-Crate `raisin-arm64` CLI (`ARM-001` / `ARM-002` / `ARM-003`):
//! - Linux `aarch64` freestanding static ELF64 (`p_align = 64 KiB`, `AT_HWCAP`+`AT_PAGESZ` `_start`)
//! - Linux `aarch64` PIE `ET_REL` `.o` (`EM_AARCH64 = 183`)
//! - Apple Silicon `aarch64-apple-darwin` Mach-O 64-bit `MH_OBJECT` `.o` FFI emission
//! - Arch-neutral C99 `--emit header` (shared from `raisin_core::codegen_common`)
//! - MikroTik RouterOS `FROM scratch` 128 MB flash tar packager (`<= 512 KiB`)

mod asm_arm64;
mod elf64_arm64;
mod lower_arm64;
mod macho_arm64;
mod mikrotik_pkg;
mod neon_crypto;
mod regalloc_arm64;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use raisin_core::codegen_common::{emit_c_header, ArmCpuFeatures, TargetArch};
use raisin_core::{
    compile_file_to_mir_with_stdlib, eval_fn, render_diagnostics, EvalHeap, MirInst, MirModule,
    MirType, PrimType, Val,
};
use raisin_prove_opt::{optimize_module, optimize_module_with_config, prove_module, OptLevel, PassConfig};
use elf64_arm64::{emit_arm64_elf64_exec, emit_arm64_elf64_obj};
use lower_arm64::compile_module_arm64_for_target;
#[cfg(test)]
use lower_arm64::compile_module_arm64;
use macho_arm64::emit_arm64_macho_obj;
use mikrotik_pkg::build_mikrotik_arm64_tar;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EmitKind {
    Exec,
    Obj,
    MachoObj,
    Header,
}

fn usage() -> ! {
    eprintln!(
        "raisin-arm64 — Native Ring-0 AArch64 Compiler & MikroTik Packager\n\
         Usage:\n\
           raisin-arm64 build <input.rsn> [--stdlib <dir>] [--cpu baseline|dispatch|crypto|apple-silicon]\n\
                              [--emit exec|obj|macho-obj|header] [--symbols] [--debug-info] [-o <out>]\n\
           raisin-arm64 test <input.rsn|dir> [--stdlib <dir>] [--cpu baseline|dispatch|crypto|apple-silicon] [--diff]\n\
           raisin-arm64 mikrotik-pkg --pi <elf> --attach <elf> [--catalog <roslab>] -o <out.tar>"
    );
    process::exit(2);
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    match args[0].as_str() {
        "build" => cmd_build(&args[1..]),
        "test" => cmd_test(&args[1..]),
        "mikrotik-pkg" => cmd_mikrotik_pkg(&args[1..]),
        _ => usage(),
    }
}

fn cmd_build(args: &[String]) {
    if args.is_empty() {
        usage();
    }
    let mut input: Option<PathBuf> = None;
    let mut stdlib: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut cpu = ArmCpuFeatures::dispatch();
    let mut emit = EmitKind::Exec;
    let mut with_symbols = false;
    let mut with_debug_info = false;
    let mut opt_size = false;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--opt-size" | "-Os" => opt_size = true,
            "--stdlib" => {
                i += 1;
                stdlib = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
            }
            "--cpu" => {
                i += 1;
                let s = args.get(i).unwrap_or_else(|| usage());
                cpu = ArmCpuFeatures::from_cpu_flag(s).unwrap_or_else(|e| {
                    eprintln!("error: {}", e);
                    process::exit(1);
                });
            }
            "--emit" => {
                i += 1;
                let s = args.get(i).unwrap_or_else(|| usage());
                emit = match s.as_str() {
                    "exec" => EmitKind::Exec,
                    "obj" => EmitKind::Obj,
                    "macho-obj" => EmitKind::MachoObj,
                    "header" => EmitKind::Header,
                    _ => {
                        eprintln!("error: unknown --emit `{}`", s);
                        process::exit(1);
                    }
                };
            }
            "--symbols" => with_symbols = true,
            "--debug-info" | "-g" => {
                with_debug_info = true;
                with_symbols = true;
            }
            "-o" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
            }
            tok if tok.starts_with('-') => {
                eprintln!("error: unknown flag `{}`", tok);
                process::exit(1);
            }
            tok => {
                if input.is_none() {
                    input = Some(PathBuf::from(tok));
                } else {
                    eprintln!("error: unexpected positional arg `{}`", tok);
                    process::exit(1);
                }
            }
        }
        i += 1;
    }

    let in_path = input.unwrap_or_else(|| usage());
    let (mut mir, smap) = compile_file_to_mir_with_stdlib(&in_path, stdlib.as_deref()).unwrap_or_else(|(errs, sm)| {
        eprintln!("{}", render_diagnostics(&errs, &sm));
        process::exit(1);
    });
    let ps = prove_module(&mut mir).unwrap_or_else(|errs| {
        eprintln!("{}", render_diagnostics(&errs, &smap));
        process::exit(1);
    });
    if ps.unproven_ops > 0 {
        eprintln!("error: {} unproven safety obligations", ps.unproven_ops);
        process::exit(1);
    }
    if opt_size {
        optimize_module_with_config(
            &mut mir,
            PassConfig { inline: false, ..PassConfig::for_level(OptLevel::O2) },
        );
    } else {
        optimize_module(&mut mir, OptLevel::O2);
    }

    if emit == EmitKind::Header {
        let hdr = emit_c_header(&mir).unwrap_or_else(|e| {
            eprintln!("error: {}", e);
            process::exit(1);
        });
        let out = out_path.unwrap_or_else(|| in_path.with_extension("h"));
        fs::write(&out, hdr).unwrap_or_else(|e| {
            eprintln!("error writing {}: {}", out.display(), e);
            process::exit(1);
        });
        return;
    }

    let target = if emit == EmitKind::MachoObj {
        TargetArch::Arm64MacOS
    } else {
        TargetArch::Arm64Linux
    };
    let mut compiled = compile_module_arm64_for_target(&mir, cpu, OptLevel::O2, target).unwrap_or_else(|e| {
        eprintln!("error: {}", e);
        process::exit(1);
    });
    compiled.source_files = smap.files.iter().map(|sf| sf.path.clone()).collect();

    let bytes = match emit {
        EmitKind::Exec => emit_arm64_elf64_exec(&compiled, with_symbols, with_debug_info),
        EmitKind::Obj => emit_arm64_elf64_obj(&compiled, with_debug_info),
        EmitKind::MachoObj => emit_arm64_macho_obj(&compiled),
        EmitKind::Header => unreachable!(),
    }
    .unwrap_or_else(|e| {
        eprintln!("error: {}", e);
        process::exit(1);
    });

    let out = out_path.unwrap_or_else(|| match emit {
        EmitKind::Exec => in_path.with_extension("arm64"),
        EmitKind::Obj | EmitKind::MachoObj => in_path.with_extension("o"),
        EmitKind::Header => unreachable!(),
    });
    if let Some(parent) = out.parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    fs::write(&out, &bytes).unwrap_or_else(|e| {
        eprintln!("error writing {}: {}", out.display(), e);
        process::exit(1);
    });
}

fn cmd_mikrotik_pkg(args: &[String]) {
    let mut pi_path: Option<PathBuf> = None;
    let mut attach_path: Option<PathBuf> = None;
    let mut cat_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--pi" => { i += 1; pi_path = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage()))); }
            "--attach" => { i += 1; attach_path = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage()))); }
            "--catalog" => { i += 1; cat_path = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage()))); }
            "-o" => { i += 1; out_path = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage()))); }
            _ => usage(),
        }
        i += 1;
    }
    let pi_bytes = fs::read(pi_path.unwrap_or_else(|| usage())).expect("read --pi");
    let att_bytes = fs::read(attach_path.unwrap_or_else(|| usage())).expect("read --attach");
    let cat_bytes = cat_path.map(|p| fs::read(p).expect("read --catalog"));
    let tar = build_mikrotik_arm64_tar(&pi_bytes, &att_bytes, cat_bytes.as_deref()).unwrap_or_else(|e| {
        eprintln!("error: {}", e);
        process::exit(1);
    });
    let out = out_path.unwrap_or_else(|| Path::new("raisin-pi-mikrotik-arm64.tar").to_path_buf());
    fs::write(&out, &tar).expect("write tar");
}

fn collect_rsn_files(path: &Path, out: &mut Vec<PathBuf>) {
    if path.is_file() {
        if path.extension().and_then(|s| s.to_str()) == Some("rsn") {
            out.push(path.to_path_buf());
        }
        return;
    }
    if let Ok(rd) = fs::read_dir(path) {
        let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                collect_rsn_files(&p, out);
            } else if p.extension().and_then(|s| s.to_str()) == Some("rsn") {
                out.push(p);
            }
        }
    }
}

fn cone_has_os_or_extern(mir: &MirModule, root_idx: usize) -> (bool, Vec<usize>) {
    let mut fn_map: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for (i, f) in mir.funcs.iter().enumerate() {
        fn_map.insert(f.name.as_str(), i);
    }
    let mut seen = std::collections::HashSet::new();
    let mut work = vec![root_idx];
    let mut impure = false;
    seen.insert(root_idx);
    while let Some(fi) = work.pop() {
        for blk in &mir.funcs[fi].blocks {
            for inst in &blk.insts {
                match inst {
                    MirInst::OsCall { .. }
                    | MirInst::ExtentPoolInit { .. }
                    | MirInst::ExtentPoolDestroy { .. }
                    | MirInst::ExtentMapRo { .. }
                    | MirInst::ExtentUnmap { .. }
                    | MirInst::ExtentSlice { .. } => {
                        impure = true;
                    }
                    MirInst::Call { callee, is_extern, .. } => {
                        if *is_extern {
                            impure = true;
                        } else if let Some(&ci) = fn_map.get(callee.as_str()) {
                            if seen.insert(ci) {
                                work.push(ci);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut reach: Vec<usize> = seen.into_iter().collect();
    reach.sort_unstable();
    (impure, reach)
}

fn cmd_test(args: &[String]) {
    if args.is_empty() {
        usage();
    }
    let mut target_path: Option<PathBuf> = None;
    let mut stdlib: Option<PathBuf> = None;
    let mut cpu = if cfg!(target_os = "macos") {
        ArmCpuFeatures::apple_silicon()
    } else {
        ArmCpuFeatures::dispatch()
    };
    let mut diff_mode = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--stdlib" => {
                i += 1;
                stdlib = Some(PathBuf::from(args.get(i).unwrap_or_else(|| usage())));
            }
            "--cpu" => {
                i += 1;
                let s = args.get(i).unwrap_or_else(|| usage());
                cpu = ArmCpuFeatures::from_cpu_flag(s).unwrap_or_else(|e| {
                    eprintln!("error: {}", e);
                    process::exit(1);
                });
            }
            "--diff" => diff_mode = true,
            tok if tok.starts_with('-') => {
                eprintln!("error: unknown flag `{}`", tok);
                process::exit(2);
            }
            tok => {
                if target_path.is_none() {
                    target_path = Some(PathBuf::from(tok));
                } else {
                    eprintln!("error: unexpected arg `{}`", tok);
                    process::exit(2);
                }
            }
        }
        i += 1;
    }

    let root = target_path.unwrap_or_else(|| usage());
    let mut files = Vec::new();
    collect_rsn_files(&root, &mut files);
    if files.is_empty() {
        eprintln!("error: no .rsn files found at {}", root.display());
        process::exit(1);
    }

    let mut total_ref = 0usize;
    let mut total_native_diff = 0usize;
    let mut total_skipped_io = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for path in &files {
        let src = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(e) => {
                failures.push(format!("{}: read error: {}", path.display(), e));
                continue;
            }
        };
        if src.lines().any(|l| l.trim().starts_with("@expect_err(")) {
            continue;
        }
        let (mut mir, smap) = match compile_file_to_mir_with_stdlib(path, stdlib.as_deref()) {
            Ok(x) => x,
            Err((errs, sm)) => {
                failures.push(format!("{}:\n{}", path.display(), render_diagnostics(&errs, &sm)));
                continue;
            }
        };
        if let Err(errs) = prove_module(&mut mir) {
            failures.push(format!("{}:\n{}", path.display(), render_diagnostics(&errs, &smap)));
            continue;
        }
        optimize_module(&mut mir, OptLevel::O2);

        // 1. Reference interpreter evaluation for every `@test` fn
        struct TestCase {
            fn_idx: usize,
            name: String,
            ret_ty: MirType,
            expected: Val,
            impure: bool,
            reach: Vec<usize>,
        }
        let mut cases: Vec<TestCase> = Vec::new();
        for (fi, f) in mir.funcs.iter().enumerate() {
            if !f.is_test || !f.params.is_empty() {
                continue;
            }
            let mut heap = EvalHeap::default();
            let res = eval_fn(&mir, &f.name, &[], &mut heap);
            if f.expect_trap {
                if res.is_ok() {
                    failures.push(format!("{}::{}: expected trap, got {:?}", path.display(), f.name, res));
                } else {
                    total_ref += 1;
                }
                continue;
            }
            match res {
                Ok(val) => {
                    total_ref += 1;
                    let (impure, reach) = cone_has_os_or_extern(&mir, fi);
                    cases.push(TestCase {
                        fn_idx: fi,
                        name: f.name.clone(),
                        ret_ty: f.ret_ty.clone(),
                        expected: val,
                        impure,
                        reach,
                    });
                }
                Err(e) => {
                    failures.push(format!("{}::{}: RefEval failed: {}", path.display(), f.name, e));
                }
            }
        }

        // 2. Native ARM64 differential execution (`--diff`) on Apple Silicon macOS (Mach-O + Darwin mmap shim)
        if diff_mode && !cases.is_empty() {
            let mut live_indices = std::collections::BTreeSet::new();
            let mut runnable: Vec<&TestCase> = Vec::new();
            for tc in &cases {
                let scalar_ret = matches!(
                    tc.ret_ty,
                    MirType::Prim(
                        PrimType::Void | PrimType::Bool | PrimType::U8 | PrimType::I32
                        | PrimType::U32 | PrimType::I64 | PrimType::U64 | PrimType::F32 | PrimType::F64
                    )
                );
                if tc.impure || !scalar_ret {
                    total_skipped_io += 1;
                    continue;
                }
                for &ri in &tc.reach {
                    live_indices.insert(ri);
                }
                runnable.push(tc);
            }
            if runnable.is_empty() {
                continue;
            }
            // Build pruned module with exported `__rsn_t{k}` symbols for every pure/arena test cone
            let mut pruned = mir.clone();
            let mut kept_funcs = Vec::with_capacity(live_indices.len());
            let mut idx_remap: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
            for &old_i in &live_indices {
                idx_remap.insert(old_i, kept_funcs.len());
                let mut fclone = mir.funcs[old_i].clone();
                fclone.is_test = false;
                fclone.export_sym = None;
                kept_funcs.push(fclone);
            }
            for (k, tc) in runnable.iter().enumerate() {
                let new_i = idx_remap[&tc.fn_idx];
                kept_funcs[new_i].export_sym = Some(format!("__rsn_t{}", k));
            }
            pruned.funcs = kept_funcs;

            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            {
                let cm = match compile_module_arm64_for_target(&pruned, cpu, OptLevel::O2, TargetArch::Arm64MacOS) {
                    Ok(c) => c,
                    Err(e) => {
                        failures.push(format!("{}: arm64 macOS codegen error: {}", path.display(), e));
                        continue;
                    }
                };
                let macho = match emit_arm64_macho_obj(&cm) {
                    Ok(b) => b,
                    Err(e) => {
                        failures.push(format!("{}: Mach-O emit/verify error: {}", path.display(), e));
                        continue;
                    }
                };
                let pid = process::id();
                let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("test");
                let obj_p = env::temp_dir().join(format!("raisin_arm64_diff_{}_{}.o", pid, stem));
                let drv_p = env::temp_dir().join(format!("raisin_arm64_diff_{}_{}.c", pid, stem));
                let exe_p = env::temp_dir().join(format!("raisin_arm64_diff_{}_{}.bin", pid, stem));
                if let Err(e) = fs::write(&obj_p, &macho) {
                    failures.push(format!("{}: write obj: {}", path.display(), e));
                    continue;
                }
                // Compact 25-line Darwin MAP_PRIVATE|MAP_ANON=0x1002 C shim + test harness
                let mut csrc = String::from(
                    "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n#include <unistd.h>\n#include <sys/mman.h>\n\
                     static size_t rsn_pg(size_t n){ size_t p=(size_t)getpagesize(); if(n<p) n=p; return (n+p-1)&~(p-1); }\n\
                     void* __raisin_macos_mmap(uint64_t n){ void* p=mmap(NULL,rsn_pg((size_t)n),PROT_READ|PROT_WRITE,0x1002,-1,0); return p==MAP_FAILED?NULL:p; }\n\
                     void __raisin_macos_munmap(void* p,uint64_t n){ if(p) munmap(p,rsn_pg((size_t)n)); }\n\
                     int64_t __raisin_macos_mprotect(void* p,uint64_t n){ return (int64_t)mprotect(p,rsn_pg((size_t)n),PROT_READ); }\n"
                );
                for (k, tc) in runnable.iter().enumerate() {
                    let c_ret = match tc.ret_ty {
                        MirType::Prim(PrimType::Void) => "void",
                        MirType::Prim(PrimType::F32) => "float",
                        MirType::Prim(PrimType::F64) => "double",
                        _ => "uint64_t",
                    };
                    csrc.push_str(&format!("extern {} __rsn_t{}(void);\n", c_ret, k));
                }
                csrc.push_str("int main(void){\n");
                for (k, tc) in runnable.iter().enumerate() {
                    match tc.ret_ty {
                        MirType::Prim(PrimType::Void) => {
                            csrc.push_str(&format!("  __rsn_t{}(); printf(\"0\\n\");\n", k));
                        }
                        MirType::Prim(PrimType::F32) => {
                            csrc.push_str(&format!(
                                "  {{ float v=__rsn_t{}(); uint32_t b=0; memcpy(&b,&v,4); printf(\"%llu\\n\",(unsigned long long)b); }}\n",
                                k
                            ));
                        }
                        MirType::Prim(PrimType::F64) => {
                            csrc.push_str(&format!(
                                "  {{ double v=__rsn_t{}(); uint64_t b=0; memcpy(&b,&v,8); printf(\"%llu\\n\",(unsigned long long)b); }}\n",
                                k
                            ));
                        }
                        _ => {
                            csrc.push_str(&format!(
                                "  printf(\"%llu\\n\",(unsigned long long)__rsn_t{}());\n",
                                k
                            ));
                        }
                    }
                }
                csrc.push_str("  return 0;\n}\n");
                let _ = fs::write(&drv_p, &csrc);
                let link = process::Command::new("cc")
                    .args(["-O1", "-o"])
                    .arg(&exe_p)
                    .arg(&drv_p)
                    .arg(&obj_p)
                    .output();
                let _ = fs::remove_file(&drv_p);
                let _ = fs::remove_file(&obj_p);
                match link {
                    Ok(lo) if lo.status.success() => {
                        let run = process::Command::new(&exe_p).output();
                        let _ = fs::remove_file(&exe_p);
                        match run {
                            Ok(ro) if ro.status.success() => {
                                let stdout = String::from_utf8_lossy(&ro.stdout);
                                let lines: Vec<&str> = stdout.lines().collect();
                                if lines.len() != runnable.len() {
                                    failures.push(format!(
                                        "{}: arm64 diff output count {} != {}",
                                        path.display(), lines.len(), runnable.len()
                                    ));
                                } else {
                                    for (tc, &line) in runnable.iter().zip(lines.iter()) {
                                        let got: u64 = line.trim().parse().unwrap_or(u64::MAX);
                                        let ok = match &tc.expected {
                                            Val::Void => got == 0,
                                            Val::Bool(b) => (got & 1) == (*b as u64),
                                            Val::Int(x) => match tc.ret_ty {
                                                MirType::Prim(PrimType::U8) => (got & 0xFF) == (*x & 0xFF),
                                                MirType::Prim(PrimType::I32 | PrimType::U32) => (got as u32) == (*x as u32),
                                                _ => got == *x,
                                            },
                                            Val::F32(f) => {
                                                let gf = f32::from_bits(got as u32);
                                                (f.is_nan() && gf.is_nan()) || f.to_bits() == (got as u32)
                                            }
                                            Val::F64(f) => {
                                                let gf = f64::from_bits(got);
                                                (f.is_nan() && gf.is_nan()) || f.to_bits() == got
                                            }
                                            _ => false,
                                        };
                                        if ok {
                                            total_native_diff += 1;
                                        } else {
                                            failures.push(format!(
                                                "{}::{}: RefEval={:?} != arm64_native={:#x}",
                                                path.display(), tc.name, tc.expected, got
                                            ));
                                        }
                                    }
                                }
                            }
                            Ok(ro) => failures.push(format!(
                                "{}: native arm64 exit {:?}: {}",
                                path.display(), ro.status.code(), String::from_utf8_lossy(&ro.stderr)
                            )),
                            Err(e) => failures.push(format!("{}: exec failed: {}", path.display(), e)),
                        }
                    }
                    Ok(lo) => {
                        let _ = fs::remove_file(&exe_p);
                        failures.push(format!("{}: cc link failed: {}", path.display(), String::from_utf8_lossy(&lo.stderr)));
                    }
                    Err(e) => {
                        let _ = fs::remove_file(&exe_p);
                        failures.push(format!("{}: spawn cc failed: {}", path.display(), e));
                    }
                }
            }
            #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
            {
                let _ = &pruned;
                total_skipped_io += runnable.len();
            }
        }
    }

    println!(
        "[raisin-arm64 test] files={} ref_tests={} native_diff={} skipped_io={} failures={}",
        files.len(),
        total_ref,
        total_native_diff,
        total_skipped_io,
        failures.len()
    );
    for f in &failures {
        eprintln!("FAIL: {}", f);
    }
    if !failures.is_empty() {
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use raisin_core::compile_to_mir;

    fn disasm_obj(bytes: &[u8], tag: &str) -> String {
        let mut p = std::env::temp_dir();
        p.push(format!("raisin_arm64_oracle_{}_{}.o", std::process::id(), tag));
        fs::write(&p, bytes).unwrap();
        let tool = if Command::new("llvm-objdump").arg("--version").output().is_ok() {
            "llvm-objdump"
        } else {
            "objdump"
        };
        let out = Command::new(tool).args(["-d", "--no-show-raw-insn"]).arg(&p).output().unwrap();
        let _ = fs::remove_file(&p);
        assert!(out.status.success(), "disasm failed: {}", String::from_utf8_lossy(&out.stderr));
        let txt = String::from_utf8_lossy(&out.stdout).to_string();
        assert!(!txt.contains("<unknown>") && !txt.contains(".word"), "bad A64 encoding:\n{}", txt);
        txt
    }

    fn has_reg_x18(disasm: &str) -> bool {
        disasm
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(|tok| tok == "x18" || tok == "w18")
    }

    #[test]
    fn arm64_baseline_no_lse_no_x18_and_64k_palign() {
        let src = r#"
module m_arm64_base;
@verify(checked)
fn main() -> u64 effect(io) {
    arena a(4096u64) {
        let mut ctr: MutSlice<u64> = a.alloc_slice::<u64>(4u64);
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(64u64);
        atomic::store_u64(ctr, 0u64, 10u64);
        let old: u64 = atomic::fetch_add_u64(ctr, 0u64, 5u64);
        let prev: u64 = atomic::cas_u64(ctr, 0u64, 15u64, 42u64);
        let c: u32 = crc::crc32c_slice(0u32, buf, 0u64, 64u64);
        let m: u64 = simd::eq_mask_u8(buf, 0u64, 0u8);
        a.freeze();
        return old +% prev +% (c as u64) +% m;
    }
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        prove_module(&mut mir).unwrap();
        optimize_module(&mut mir, OptLevel::O2);

        // 1. Baseline ARMv8.0-A: ZERO LSE (`ldaddal`/`casal`), ZERO `x18`, ZERO `SYS_mseal` (462), `p_align == 65536`!
        let cm_base = compile_module_arm64(&mir, ArmCpuFeatures::baseline_v80(), OptLevel::O2).unwrap();
        let obj_base = emit_arm64_elf64_obj(&cm_base, true).unwrap();
        let dis_base = disasm_obj(&obj_base, "base").to_ascii_lowercase();
        assert!(dis_base.contains("ldaxr") && dis_base.contains("stlxr"), "baseline missing LL/SC:\n{}", dis_base);
        assert!(!dis_base.contains("ldaddal") && !dis_base.contains("casal"), "baseline leaked ARMv8.1 LSE:\n{}", dis_base);
        assert!(!has_reg_x18(&dis_base), "leaked Darwin x18:\n{}", dis_base);
        assert!(!dis_base.contains("crc32c"), "baseline leaked HW crc32c:\n{}", dis_base);

        let exec_base = emit_arm64_elf64_exec(&cm_base, true, false).unwrap();
        assert_eq!(&exec_base[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([exec_base[18], exec_base[19]]), 183); // EM_AARCH64
        // Verify PT_LOAD #0 p_align == 65536 (at offset 64 + 48)
        let p_align = u64::from_le_bytes(exec_base[64 + 48..64 + 56].try_into().unwrap());
        assert_eq!(p_align, 65536, "arm64 ELF p_align must be 64 KiB");

        // 2. Dispatch mode: emits BOTH HW (`ldaddal`, `casal`, `crc32cx`) AND LL/SC (`ldaxr`, `stlxr`), ZERO `x18`!
        let cm_dp = compile_module_arm64(&mir, ArmCpuFeatures::dispatch(), OptLevel::O2).unwrap();
        let dis_dp = disasm_obj(&emit_arm64_elf64_obj(&cm_dp, false).unwrap(), "dispatch").to_ascii_lowercase();
        for tok in ["ldaxr", "stlxr", "ldaddal", "casal", "crc32cx", "cmeq"] {
            assert!(dis_dp.contains(tok), "dispatch missing `{}`:\n{}", tok, dis_dp);
        }
        assert!(!has_reg_x18(&dis_dp), "dispatch leaked x18!");
    }

    #[test]
    fn arm64_macho_obj_decodes_clean_with_zero_svc_and_zero_x18() {
        let src = r#"
module m_macho_pure;
@export("arm64_crc_test")
@verify(checked)
fn arm64_crc_test(buf: Slice<u8>, off: u64, len: u64) -> u32 effect(pure) {
    if off > buf.len || len > buf.len - off { return 0u32; }
    return crc::crc32c_slice(0xFFFFFFFFu32, buf, off, len) ^ 0xFFFFFFFFu32;
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        prove_module(&mut mir).unwrap();
        optimize_module(&mut mir, OptLevel::O2);
        let cm = compile_module_arm64(&mir, ArmCpuFeatures::apple_silicon(), OptLevel::O2).unwrap();
        let macho = emit_arm64_macho_obj(&cm).unwrap();
        assert_eq!(u32::from_le_bytes(macho[0..4].try_into().unwrap()), 0xFEED_FACF);
        // Must NOT set MH_SUBSECTIONS_VIA_SYMBOLS (0x2000) while intra-section bl calls are pre-resolved.
        assert_eq!(u32::from_le_bytes(macho[24..28].try_into().unwrap()), 0);
        let dis = disasm_obj(&macho, "macho_crc").to_ascii_lowercase();
        assert!(dis.contains("crc32cx"), "apple silicon macho missing crc32cx:\n{}", dis);
        assert!(!dis.contains("svc"), "macho FFI must have 0 Linux svc:\n{}", dis);
        assert!(!has_reg_x18(&dis), "macho leaked x18:\n{}", dis);
    }
}
