// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-Python Native `.rsn` Test & 5-Way Differential Execution Engine (`raisin test [--diff]`).
//!
//! Compares `RefEval(O0) == RefEval(O2) == RefEval(O3) == Native(Scalar/AVX2/AVX-512)` on:
//! - Exact 64-bit return bits (via freestanding Linux `ET_EXEC` stdout write wrapper; zero truncation)
//! - Exact trap outcomes (`SIGILL` = 4 / `SIGFPE` = 8 matching `RefEval` trap)
//! - C-ABI hardware probes on Linux x86-64:
//!   1. `P0-01` overlapping slice full backing buffer differential (`15` lengths x `7` offsets = 105 cases)
//!   2. `B3` hardware CRC32C (`pclmulqdq` + `tail_4x` + `tail_1x`) across `31` lengths `0..1025`
//!   3. `P1-04` 5/8/11-GPR pool spill pressure + callee-saved canaries (`rbx, rbp, r12..r15, rsp`) + `R_X86_64_PLT32` C-link
//!   4. `P1-04` `mprotect(PROT_NONE)` guard-page inactive-lane EVEX `{k1}` masked load/store safety
//!   5. Caller-provided `Arena` cursor & full Auto-SoA `Table` column memory parity
//! - Seeded randomized `.rsn` differential suite (`>= 30` generated programs)
//! - `P1-08` authenticated incremental cache cold == warm & 3-mode corruption recovery
//! - `P1-07` 1-mutation positive/negative twin enforcement & `RaisinTT` `.rsn` theorem checking

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::asm_x86::{CpuFeatures, CpuTarget, Reg, X86Asm};
use crate::elf64::{emit_elf64_exec, emit_elf64_exec_with_stub, emit_elf64_obj};
use crate::lower_x86::{compile_module_x86_with_features, CompiledModule};
use raisin_core::{
    compile_file_to_mir_with_stdlib, eval_fn_with_config, lex, lower_module, parse,
    render_diagnostics, EvalConfig, EvalHeap, MirFn, MirInst, MirModule, MirType, PrimType,
    SourceMap, Val,
};
use raisin_prove_opt::{
    compiler_exe_fingerprint, compute_canonical_test_cone_hash, current_eval_config_bits,
    optimize_module, prove_module, sha256_hex, IncrementalCache, OptLevel, TestConeSpec,
    TEST_CONE_SCHEMA_VER,
};
use raisin_tt::{batch::dedup_obligations, check_batch_parallel, obligations_from_mir};

#[derive(Debug, Clone)]
pub struct TestOpts {
    pub paths: Vec<String>,
    pub diff: bool,
    pub cpu_mode: String, // auto | scalar | avx2 | avx512 | all
    pub cpu_features: Vec<String>,
    pub recursion_limit: usize,
    pub stdlib: Option<PathBuf>,
    pub json: bool,
    pub json_out: Option<String>,
    pub seed: u64,
    pub rand_count: usize,
    pub no_cache: bool,
}

#[derive(Debug, Default)]
pub struct TestReport {
    pub host_os: String,
    pub host_arch: String,
    pub native_cpus: Vec<String>,
    pub files_scanned: usize,
    pub positive_modules: usize,
    pub negative_modules: usize,
    pub twin_pairs_verified: usize,
    pub ref_test_runs: usize,
    pub native_test_runs: usize,
    pub native_skipped: usize,
    pub skipped_details: Vec<String>,
    pub ref_trap_runs: usize,
    pub native_trap_runs: usize,
    pub theorems_proven: usize,
    pub theorems_rejected_ok: usize,
    pub rand_programs_verified: usize,
    pub overlap_cases_verified: usize,
    pub crc_lengths_verified: usize,
    pub abi_canary_checks: usize,
    pub guard_page_checks: usize,
    pub cache_tamper_checks: usize,
    pub cone_cache_hits: usize,
    pub cone_cache_misses: usize,
    pub batched_native_binaries: usize,
    pub failures: Vec<String>,
    pub elapsed_ms: u128,
}

pub fn parse_test_args(args: &[String]) -> Result<TestOpts, String> {
    let mut paths = Vec::new();
    let mut diff = false;
    let mut cpu_mode = "auto".to_string();
    let mut cpu_features: Vec<String> = Vec::new();
    let mut recursion_limit = EvalConfig::default().max_recursion_depth;
    let mut stdlib: Option<PathBuf> = None;
    let mut json = false;
    let mut json_out = None;
    let mut seed = 0x5241_4953_494E_3333u64;
    let mut rand_count = 30usize;
    let mut no_cache = false;

    let mut i = 0;
    while i < args.len() {
        let (flag, inline) = match args[i].split_once('=') {
            Some((k, v)) => (k, Some(v)),
            None => (args[i].as_str(), None),
        };
        let mut need_val = |f: &str| -> Result<String, String> {
            if let Some(v) = inline {
                if v.is_empty() { return Err(format!("flag {} requires non-empty value", f)); }
                return Ok(v.to_string());
            }
            i += 1;
            args.get(i).filter(|v| !v.is_empty()).cloned().ok_or_else(|| format!("missing value for {}", f))
        };
        match flag {
            "--diff" => {
                if inline.is_some() { return Err("--diff takes no value".into()); }
                diff = true;
            }
            "--no-cache" => {
                if inline.is_some() { return Err("--no-cache takes no value".into()); }
                no_cache = true;
            }
            "--json" => {
                if inline.is_some() { return Err("--json takes no value".into()); }
                json = true;
            }
            "--cpu" => {
                let v = need_val("--cpu")?;
                if !matches!(v.as_str(), "auto" | "scalar" | "avx2" | "avx512" | "dispatch" | "all") {
                    return Err(format!("invalid --cpu `{}` (expected auto|scalar|avx2|avx512|dispatch|all)", v));
                }
                cpu_mode = v;
            }
            "--cpu-features" => {
                cpu_features.push(need_val("--cpu-features")?);
            }
            "--recursion-limit" => {
                let v = need_val("--recursion-limit")?;
                recursion_limit = v.parse::<usize>().ok().filter(|&n| n >= 1)
                    .ok_or_else(|| format!("invalid --recursion-limit `{}` (expected integer >= 1)", v))?;
            }
            "--json-out" => {
                json_out = Some(need_val("--json-out")?);
            }
            "--stdlib" => {
                stdlib = Some(PathBuf::from(need_val("--stdlib")?));
            }
            "--seed" => {
                let v = need_val("--seed")?;
                seed = v.parse().map_err(|_| format!("invalid --seed `{}`", v))?;
            }
            "--rand-count" => {
                let v = need_val("--rand-count")?;
                rand_count = v.parse().map_err(|_| format!("invalid --rand-count `{}`", v))?;
            }
            s if s.starts_with('-') => return Err(format!("unknown flag for `test`: {}", args[i])),
            s => paths.push(s.to_string()),
        }
        i += 1;
    }
    if paths.is_empty() {
        paths.push("stdlib".into());
        paths.push("tests".into());
    }
    Ok(TestOpts {
        paths,
        diff,
        cpu_mode,
        cpu_features,
        recursion_limit,
        stdlib,
        json,
        json_out,
        seed,
        rand_count,
        no_cache,
    })
}

fn intersect_host(base: CpuFeatures, host: CpuFeatures) -> CpuFeatures {
    CpuFeatures {
        avx2: base.avx2 && host.avx2,
        avx512: base.avx512 && host.avx512,
        sha_ni: base.sha_ni && host.sha_ni,
        pclmul: base.pclmul && host.pclmul,
        vpclmul: base.vpclmul && host.vpclmul,
        crc32: base.crc32 && host.crc32,
        aes: base.aes && host.aes,
        vaes: base.vaes && host.vaes,
        dispatch: base.dispatch,
    }
}

fn detect_host_cpus(mode: &str, specs: &[String]) -> Result<Vec<(CpuTarget, CpuFeatures)>, String> {
    let is_linux_x86 = cfg!(all(target_os = "linux", target_arch = "x86_64"));
    if !is_linux_x86 {
        // Still validate specs even when cross-compiling on macOS/ARM64
        let mut probe = CpuFeatures::from_target(CpuTarget::Avx2);
        for s in specs { probe.apply_spec(s)?; }
        return Ok(Vec::new());
    }
    let (_, host) = CpuFeatures::detect_host();
    let mut raw: Vec<CpuFeatures> = match mode {
        "scalar" => vec![CpuFeatures::from_target(CpuTarget::Scalar)],
        "dispatch" => vec![CpuFeatures::dispatch()],
        "avx2" => {
            if host.avx2 { vec![intersect_host(CpuFeatures::from_target(CpuTarget::Avx2), host)] }
            else { vec![CpuFeatures::from_target(CpuTarget::Scalar)] }
        }
        "avx512" => {
            if host.avx512 { vec![intersect_host(CpuFeatures::from_target(CpuTarget::Avx512), host)] }
            else if host.avx2 { vec![intersect_host(CpuFeatures::from_target(CpuTarget::Avx2), host)] }
            else { vec![CpuFeatures::from_target(CpuTarget::Scalar)] }
        }
        "all" | "auto" => {
            let mut v = vec![CpuFeatures::from_target(CpuTarget::Scalar)];
            if host.avx2 {
                let mut f2 = intersect_host(CpuFeatures::from_target(CpuTarget::Avx2), host);
                // Unlock host SHA-NI on AVX2-only EPYC/Zen2-3 boxes too!
                f2.sha_ni = host.sha_ni;
                v.push(f2);
            }
            if host.avx512 {
                v.push(intersect_host(CpuFeatures::from_target(CpuTarget::Avx512), host));
            }
            v
        }
        _ => vec![CpuFeatures::from_target(CpuTarget::Scalar)],
    };
    let mut out = Vec::with_capacity(raw.len());
    for f in &mut raw {
        for s in specs {
            f.apply_spec(s)?;
        }
        out.push((f.effective_target(), *f));
    }
    Ok(out)
}

fn cpu_name_for(c: CpuTarget, feats: CpuFeatures) -> &'static str {
    if feats.dispatch {
        return "dispatch";
    }
    match c {
        CpuTarget::Scalar => "scalar",
        CpuTarget::Avx2 => "avx2",
        CpuTarget::Avx512 => "avx512",
    }
}

fn collect_rsn(p: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if p.is_file() {
        if p.extension().and_then(|s| s.to_str()) == Some("rsn") {
            out.push(p.to_path_buf());
        }
        return Ok(());
    }
    if !p.is_dir() {
        return Err(format!("test path not found: {}", p.display()));
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(p)
        .map_err(|e| format!("read_dir {}: {}", p.display(), e))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for e in entries {
        if e.is_dir() {
            collect_rsn(&e, out)?;
        } else if e.extension().and_then(|s| s.to_str()) == Some("rsn") {
            out.push(e);
        }
    }
    Ok(())
}

/// Emit a freestanding Linux x86-64 `ET_EXEC` binary that invokes `target_fn` (by offset in
/// `compiled.code`), writes its exact 8-byte return bits (`rax`, or `xmm0` for float) to stdout,
/// and exits cleanly with status 0. Any trap (`ud2` / `idiv`) raises `SIGILL`/`SIGFPE` directly!
fn emit_test_probe_elf64(compiled: &CompiledModule, fn_offset: usize, is_float_ret: bool) -> Result<Vec<u8>, String> {
    let mut stub = X86Asm::new();
    // Save Linux `[rsp]` (argc) and `rsp + 8` (argv) into `.bss` BEFORE prctl/call so `os::arg_*` works in `@test`!
    stub.mov_load64(Reg::Rax, Reg::Rsp, 0);
    stub.mov_store64_rip_bss(0, Reg::Rax);
    stub.lea_disp(Reg::Rax, Reg::Rsp, 8);
    stub.mov_store64_rip_bss(8, Reg::Rax);
    // Initialize `.bss[16]` runtime CPUID caps if module was compiled with `--cpu dispatch`!
    if compiled.reloc_bss.iter().any(|&(_, off)| off == 16) {
        stub.emit_runtime_cpuid_probe();
        stub.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000u64);
        stub.or_rr(Reg::Rax, Reg::Rcx);
        stub.mov_store64_rip_bss(16, Reg::Rax);
    }
    // Disable core-dump / Ubuntu apport interception so intentional @expect_trap SIGILL/SIGFPE exits fast.
    stub.mov_ri64(Reg::Rdi, 4);
    stub.xor_rr32(Reg::Rsi, Reg::Rsi);
    stub.xor_rr32(Reg::Rdx, Reg::Rdx);
    stub.xor_rr32(Reg::R10, Reg::R10);
    stub.xor_rr32(Reg::R8, Reg::R8);
    stub.mov_ri64(Reg::Rax, 157);   // SYS_prctl = 157
    stub.syscall();
    let call_pos = stub.code.len();
    stub.code.push(0xE8);
    stub.code.extend_from_slice(&0i32.to_le_bytes());
    if is_float_ret {
        stub.movq_r_x(Reg::Rax, 0);
    }
    stub.push(Reg::Rax);            // [rsp] = exact 64-bit return bits
    stub.mov_ri64(Reg::Rdi, 1);     // fd = stdout
    stub.mov_rr(Reg::Rsi, Reg::Rsp);// buf = rsp
    stub.mov_ri64(Reg::Rdx, 8);     // len = 8
    stub.mov_ri64(Reg::Rax, 1);     // SYS_write = 1
    stub.syscall();
    stub.xor_rr32(Reg::Rdi, Reg::Rdi);
    stub.mov_ri64(Reg::Rax, 231);   // SYS_exit_group = 231
    stub.syscall();
    stub.finalize()?;
    stub.align16();

    let stub_len = stub.code.len();
    let rel = (stub_len + fn_offset) as isize - (call_pos + 5) as isize;
    stub.code[call_pos + 1..call_pos + 5].copy_from_slice(&(rel as i32).to_le_bytes());

    emit_elf64_exec_with_stub(compiled, &stub)
}

#[derive(Debug, PartialEq, Eq)]
enum NativeOutcome {
    Returned(u64),
    TrappedSignal(i32),
    OtherError(String),
}

fn run_native_probe(elf: &[u8], tmp_dir: &Path, tag: &str) -> NativeOutcome {
    let bin = tmp_dir.join(format!("probe_{}", tag));
    if let Err(e) = fs::write(&bin, elf) {
        return NativeOutcome::OtherError(format!("write probe: {}", e));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&bin, fs::Permissions::from_mode(0o755));
    }
    let out = match Command::new(&bin).output() {
        Ok(o) => o,
        Err(e) => {
            let _ = fs::remove_file(&bin);
            return NativeOutcome::OtherError(format!("exec probe: {}", e));
        }
    };
    let _ = fs::remove_file(&bin);
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = out.status.signal() {
            return NativeOutcome::TrappedSignal(sig);
        }
    }
    if !out.status.success() {
        return NativeOutcome::OtherError(format!("exit status {:?}", out.status.code()));
    }
    if out.stdout.len() < 8 {
        return NativeOutcome::OtherError(format!("expected >= 8 return bytes, got {}", out.stdout.len()));
    }
    let mut buf = [0u8; 8];
    let n = out.stdout.len();
    buf.copy_from_slice(&out.stdout[n - 8..n]);
    NativeOutcome::Returned(u64::from_le_bytes(buf))
}

const BATCH_SENTINEL: u64 = 0x5253_4E5F_4241_5431; // "RSN_BAT1"
const CONE_VERDICT_MAGIC: u64 = 0x5253_4E5F_434F_4E45; // "RSN_CONE"

/// Wave-26 (`X86-026`): Single-binary batched `@test` harness writing `8 * (N + 1)` bytes
/// (exact 64-bit return bits for all `N` pure tests + sentinel `0x5253_4E5F_4241_5431`) via ONE `SYS_write(1, ...)`.
fn emit_batched_test_probe_elf64(
    compiled: &CompiledModule,
    tests: &[(usize, bool)],
) -> Result<Vec<u8>, String> {
    let mut stub = X86Asm::new();
    stub.mov_load64(Reg::Rax, Reg::Rsp, 0);
    stub.mov_store64_rip_bss(0, Reg::Rax);
    stub.lea_disp(Reg::Rax, Reg::Rsp, 8);
    stub.mov_store64_rip_bss(8, Reg::Rax);
    if compiled.reloc_bss.iter().any(|&(_, off)| off == 16) {
        stub.emit_runtime_cpuid_probe();
        stub.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000u64);
        stub.or_rr(Reg::Rax, Reg::Rcx);
        stub.mov_store64_rip_bss(16, Reg::Rax);
    }
    stub.mov_ri64(Reg::Rdi, 4);
    stub.xor_rr32(Reg::Rsi, Reg::Rsi);
    stub.xor_rr32(Reg::Rdx, Reg::Rdx);
    stub.xor_rr32(Reg::R10, Reg::R10);
    stub.xor_rr32(Reg::R8, Reg::R8);
    stub.mov_ri64(Reg::Rax, 157); // SYS_prctl
    stub.syscall();

    let n_words = tests.len() + 1;
    let payload_bytes = (n_words * 8) as i32;
    let frame_alloc = (payload_bytes + 15) & !15;
    stub.sub_ri32(Reg::Rsp, frame_alloc);
    stub.mov_rr(Reg::R15, Reg::Rsp); // Callee-saved R15 preserves result buffer across all calls!

    let mut call_patches: Vec<(usize, usize)> = Vec::with_capacity(tests.len());
    for (k, &(fn_offset, is_float_ret)) in tests.iter().enumerate() {
        let call_pos = stub.code.len();
        stub.code.push(0xE8);
        stub.code.extend_from_slice(&0i32.to_le_bytes());
        call_patches.push((call_pos, fn_offset));
        if is_float_ret {
            stub.movq_r_x(Reg::Rax, 0);
        }
        stub.mov_store64(Reg::R15, (k as i32) * 8, Reg::Rax);
    }
    stub.mov_ri64(Reg::Rax, BATCH_SENTINEL);
    stub.mov_store64(Reg::R15, (tests.len() as i32) * 8, Reg::Rax);

    stub.mov_ri64(Reg::Rdi, 1);                  // fd = stdout
    stub.mov_rr(Reg::Rsi, Reg::R15);             // buf = result array
    stub.mov_ri64(Reg::Rdx, payload_bytes as u64);
    stub.mov_ri64(Reg::Rax, 1);                  // SYS_write = 1
    stub.syscall();
    stub.xor_rr32(Reg::Rdi, Reg::Rdi);
    stub.mov_ri64(Reg::Rax, 231);                // SYS_exit_group = 231
    stub.syscall();
    stub.finalize()?;
    stub.align16();

    let stub_len = stub.code.len();
    for (call_pos, fn_offset) in call_patches {
        let rel = (stub_len + fn_offset) as isize - (call_pos + 5) as isize;
        stub.code[call_pos + 1..call_pos + 5].copy_from_slice(&(rel as i32).to_le_bytes());
    }
    emit_elf64_exec_with_stub(compiled, &stub)
}

fn run_batched_native_probe(
    elf: &[u8],
    n_tests: usize,
    tmp_dir: &Path,
    tag: &str,
) -> Result<Vec<u64>, String> {
    let bin = tmp_dir.join(format!("batch_{}", tag));
    fs::write(&bin, elf).map_err(|e| format!("write batch probe: {}", e))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&bin, fs::Permissions::from_mode(0o755));
    }
    let out = Command::new(&bin).output();
    let _ = fs::remove_file(&bin);
    let out = out.map_err(|e| format!("exec batch probe: {}", e))?;
    if !out.status.success() {
        return Err(format!("batch probe exited {:?}", out.status));
    }
    let need = (n_tests + 1) * 8;
    if out.stdout.len() < need {
        return Err(format!("batch probe stdout {} < {} bytes", out.stdout.len(), need));
    }
    let tail = &out.stdout[out.stdout.len() - need..];
    let sentinel = u64::from_le_bytes(tail[n_tests * 8..need].try_into().unwrap());
    if sentinel != BATCH_SENTINEL {
        return Err(format!("batch probe sentinel mismatch: {:#018x}", sentinel));
    }
    let mut results = Vec::with_capacity(n_tests);
    for k in 0..n_tests {
        results.push(u64::from_le_bytes(tail[k * 8..(k + 1) * 8].try_into().unwrap()));
    }
    Ok(results)
}

fn encode_cpus_bits(native_cpus: &[(CpuTarget, CpuFeatures)]) -> u64 {
    let mut bits = 0u64;
    for (idx, &(c, f)) in native_cpus.iter().take(4).enumerate() {
        let mut lane = match c {
            CpuTarget::Scalar => 1u64,
            CpuTarget::Avx2 => 2u64,
            CpuTarget::Avx512 => 4u64,
        };
        if f.avx2 { lane |= 1 << 3; }
        if f.avx512 { lane |= 1 << 4; }
        if f.sha_ni { lane |= 1 << 5; }
        if f.pclmul { lane |= 1 << 6; }
        if f.vpclmul { lane |= 1 << 7; }
        if f.crc32 { lane |= 1 << 8; }
        if f.aes { lane |= 1 << 9; }
        if f.vaes { lane |= 1 << 10; }
        if f.dispatch { lane |= 1 << 11; }
        bits |= lane << (idx * 16);
    }
    bits
}

fn val_matches_native_bits(val: &Val, ret_ty: &MirType, native_bits: u64) -> bool {
    match (val, ret_ty) {
        (Val::Void, MirType::Prim(PrimType::Void)) => true,
        (Val::Bool(b), MirType::Prim(PrimType::Bool)) => (native_bits & 1) == (*b as u64),
        (Val::Int(v), MirType::Prim(PrimType::U8)) => (native_bits & 0xFF) == (*v & 0xFF),
        (Val::Int(v), MirType::Prim(PrimType::I32 | PrimType::U32)) => {
            (native_bits & 0xFFFF_FFFF) == (*v & 0xFFFF_FFFF)
        }
        (Val::Int(v), MirType::Prim(PrimType::I64 | PrimType::U64)) => native_bits == *v,
        (Val::F32(f), MirType::Prim(PrimType::F32)) => {
            let nf = f32::from_bits(native_bits as u32);
            if f.is_nan() { nf.is_nan() } else { f.to_bits() == nf.to_bits() }
        }
        (Val::F64(f), MirType::Prim(PrimType::F64)) => {
            let nf = f64::from_bits(native_bits);
            if f.is_nan() { nf.is_nan() } else { f.to_bits() == nf.to_bits() }
        }
        _ => false,
    }
}

fn vals_bit_equal(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::Void, Val::Void) => true,
        (Val::Bool(x), Val::Bool(y)) => x == y,
        (Val::Int(x), Val::Int(y)) => x == y,
        (Val::F32(x), Val::F32(y)) => (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits(),
        (Val::F64(x), Val::F64(y)) => (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

fn fn_max_simd_bytes(f: &MirFn) -> u32 {
    let mut max_b = 0u32;
    for ty in &f.vreg_types {
        if let MirType::Simd(st) = ty {
            max_b = max_b.max(st.total_bytes());
        }
    }
    max_b
}

/// Issue #62: Compute the set of functions reachable from `roots` via `MirInst::Call`.
fn reachable_fn_names(mir: &MirModule, roots: &[&str]) -> BTreeSet<String> {
    let fn_map: BTreeMap<&str, &MirFn> = mir.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut work: Vec<&str> = Vec::new();
    for &r in roots {
        if fn_map.contains_key(r) && visited.insert(r.to_string()) {
            work.push(r);
        }
    }
    while let Some(name) = work.pop() {
        if let Some(f) = fn_map.get(name) {
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Call { callee, .. } = inst {
                        if let Some(cf) = fn_map.get(callee.as_str()) {
                            if visited.insert(cf.name.clone()) {
                                work.push(cf.name.as_str());
                            }
                        }
                    }
                }
            }
        }
    }
    visited
}

fn reachable_max_simd_bytes(mir: &MirModule, root: &str) -> u32 {
    let reach = reachable_fn_names(mir, &[root]);
    let mut max_b = 0u32;
    for f in &mir.funcs {
        if reach.contains(&f.name) {
            max_b = max_b.max(fn_max_simd_bytes(f));
        }
    }
    max_b
}

fn prune_module_to_reachable(mir: &MirModule, reach: &BTreeSet<String>) -> MirModule {
    let mut pruned = mir.clone();
    pruned.funcs.retain(|f| reach.contains(&f.name));
    pruned
}

fn cpu_supports_simd(cpu: CpuTarget, feats: CpuFeatures, max_simd_bytes: u32) -> bool {
    if feats.dispatch {
        let (_, host) = CpuFeatures::detect_host();
        if host.avx512 { return true; }
        if host.avx2 { return max_simd_bytes <= 32; }
        return max_simd_bytes == 0;
    }
    match cpu {
        CpuTarget::Scalar => max_simd_bytes == 0,
        CpuTarget::Avx2 => max_simd_bytes <= 32,
        CpuTarget::Avx512 => true,
    }
}

fn compile_and_prove_source(src: &str) -> Result<MirModule, Vec<raisin_core::Diagnostic>> {
    let toks = lex(src)?;
    let ast = parse(src, &toks)?;
    let mut mir = lower_module(&ast)?;
    prove_module(&mut mir)?;
    Ok(mir)
}

fn compile_and_prove_file(
    path: &Path,
    stdlib_override: Option<&Path>,
) -> Result<(MirModule, SourceMap), (Vec<raisin_core::Diagnostic>, SourceMap)> {
    let (mut mir, sm) = compile_file_to_mir_with_stdlib(path, stdlib_override)?;
    if let Err(es) = prove_module(&mut mir) {
        return Err((es, sm));
    }
    Ok((mir, sm))
}

fn parse_header_expect_err(src: &str) -> Option<(String, Option<u32>, Option<u32>)> {
    for raw in src.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("//") { continue; }
        if let Some(rest) = line.strip_prefix("@expect_err(") {
            if let Some(inner) = rest.strip_suffix(')') {
                let parts: Vec<&str> = inner.split(',').map(|s| s.trim()).collect();
                if let Some(code_raw) = parts.first() {
                    let code = code_raw.trim_matches('"').to_string();
                    let ln = parts.get(1).and_then(|s| s.parse::<u32>().ok());
                    let cl = parts.get(2).and_then(|s| s.parse::<u32>().ok());
                    return Some((code, ln, cl));
                }
            }
        }
        break;
    }
    None
}

fn verify_one_module(
    path: &Path,
    native_cpus: &[(CpuTarget, CpuFeatures)],
    stdlib_override: Option<&Path>,
    eval_cfg: EvalConfig,
    tmp_dir: &Path,
    cone_cache: Option<&IncrementalCache>,
    report: &mut TestReport,
) {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            report.failures.push(format!("{}: read error {}", path.display(), e));
            return;
        }
    };
    let disp = path.display().to_string();

    // Handle header `@expect_err("E_CODE" [, line, col])` BEFORE parse() so lex/parse/import-phase errors match cleanly!
    if let Some((exp_code, exp_line, exp_col)) = parse_header_expect_err(&src) {
        report.negative_modules += 1;
        let res = compile_and_prove_file(path, stdlib_override);
        match res {
            Ok(_) => report.failures.push(format!("{}: expected error {}, but compiled cleanly!", disp, exp_code)),
            Err((diags, _sm)) => {
                let matched = diags.iter().any(|d| {
                    d.code == exp_code
                        && exp_line.map(|l| d.span.line == l).unwrap_or(true)
                        && exp_col.map(|c| d.span.col == c).unwrap_or(true)
                });
                if !matched {
                    let got: Vec<String> = diags.iter().map(|d| format!("{}@{}:{}", d.code, d.span.line, d.span.col)).collect();
                    report.failures.push(format!("{}: expected {}@{:?}:{:?}, got {:?}", disp, exp_code, exp_line, exp_col, got));
                }
            }
        }
        return;
    }

    report.positive_modules += 1;
    let (base_mir, _sm) = match compile_and_prove_file(path, stdlib_override) {
        Ok(v) => v,
        Err((es, sm)) => {
            report.failures.push(format!("{}: compile/prove failed:\n{}", disp, render_diagnostics(&es, &sm)));
            return;
        }
    };

    // Check embedded `.rsn` theorems (RaisinTT)
    if !base_mir.theorems.is_empty() {
        let obs = dedup_obligations(obligations_from_mir(&base_mir));
        let is_err_tt = path.file_name().and_then(|s| s.to_str()).map(|n| n.contains("_err")).unwrap_or(false);
        let batch1 = check_batch_parallel(&obs, 1);
        let batch4 = check_batch_parallel(&obs, 4);
        if batch1.passed != batch4.passed || batch1.failed.len() != batch4.failed.len() {
            report.failures.push(format!("{}: P1-05 thread-count divergence in RaisinTT batch", disp));
        }
        if is_err_tt {
            if batch1.passed != 0 || batch1.failed.len() != obs.len() {
                report.failures.push(format!("{}: false theorem file had passed={}/{}", disp, batch1.passed, obs.len()));
            } else {
                report.theorems_rejected_ok += batch1.failed.len();
            }
        } else if !batch1.failed.is_empty() {
            report.failures.push(format!("{}: RaisinTT theorem failure: {:?}", disp, batch1.failed));
        } else {
            report.theorems_proven += batch1.passed;
        }
    }

    let test_fns: Vec<&MirFn> = base_mir.funcs.iter().filter(|f| f.is_test && f.params.is_empty()).collect();
    let test_simd_bytes: Vec<(&MirFn, u32)> = test_fns
        .iter()
        .map(|&tf| (tf, reachable_max_simd_bytes(&base_mir, &tf.name)))
        .collect();

    // Wave-26 (`X86-026`): Per-test 8-field `TestConeSpec` warm verdict cache check!
    // ALWAYS runs `prove_module`, `@expect_err`, and `RaisinTT` theorems above; ONLY caches
    // pure (`is_pure == true`, zero `OsCall`, zero `is_extern`), non-trap `@test` execution verdicts!
    let cpus_bits = encode_cpus_bits(native_cpus);
    let eval_bits = current_eval_config_bits() ^ (eval_cfg.max_recursion_depth as u64).rotate_left(17);
    let target_triple = format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS);
    let exe_fp = compiler_exe_fingerprint();
    let mut fn_idx_map: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, f) in base_mir.funcs.iter().enumerate() {
        fn_idx_map.insert(f.name.as_str(), i);
    }

    struct TestConeMeta {
        key: String,
        is_pure: bool,
        cache_hit: bool,
        expected_native_runs: usize,
    }
    let mut test_cones: Vec<TestConeMeta> = Vec::with_capacity(test_fns.len());
    for &(tf, req_simd) in &test_simd_bytes {
        let reach_names = reachable_fn_names(&base_mir, &[tf.name.as_str()]);
        let reach_idxs: Vec<usize> = reach_names.iter().filter_map(|n| fn_idx_map.get(n.as_str()).copied()).collect();
        let (cone_sha, is_pure) = compute_canonical_test_cone_hash(&base_mir, &reach_idxs);
        let spec = TestConeSpec {
            compiler_fingerprint: exe_fp.to_string(),
            schema_ver: TEST_CONE_SCHEMA_VER,
            target_triple: target_triple.clone(),
            cpu_features_bits: cpus_bits,
            eval_config_bits: eval_bits,
            opt_level: 0x07, // O0 + O2 + O3 differential triple
            test_symbol: tf.name.clone(),
            canonical_cone_sha256: cone_sha,
        };
        let key = spec.key_hex();
        let eligible_cpus = native_cpus.iter().filter(|&&(c, f)| cpu_supports_simd(c, f, req_simd)).count();
        let expected_native_runs = eligible_cpus * 3;
        let cache_hit = if !tf.expect_trap && is_pure {
            if let Some(cache) = cone_cache {
                match cache.get(&key) {
                    Some(bytes) if bytes.len() == 16 && u64::from_le_bytes(bytes[0..8].try_into().unwrap()) == CONE_VERDICT_MAGIC => true,
                    _ => false,
                }
            } else {
                false
            }
        } else {
            false
        };
        if cache_hit {
            report.cone_cache_hits += 1;
            report.ref_test_runs += 3;
            report.native_test_runs += expected_native_runs;
            if !native_cpus.is_empty() {
                for &(cpu, feats) in native_cpus {
                    if !cpu_supports_simd(cpu, feats, req_simd) {
                        report.native_skipped += 3;
                        report.skipped_details.push(format!(
                            "{}::{}: {} skipped ({}-byte SIMD)",
                            disp, tf.name, cpu_name_for(cpu, feats), req_simd
                        ));
                    }
                }
            }
        } else if !tf.expect_trap {
            report.cone_cache_misses += 1;
        }
        test_cones.push(TestConeMeta { key, is_pure, cache_hit, expected_native_runs });
    }

    let any_uncached_test = test_cones.iter().any(|c| !c.cache_hit);
    if !test_fns.is_empty() && !any_uncached_test {
        return; // All pure `@test` cones in this module were warm cache hits (prover + theorems ALREADY ran!)
    }

    // Prepare O0, O2, O3 MIRs ONLY when there are uncached tests (or library modules without tests)
    let mut mir_o0 = base_mir.clone();
    let mut mir_o2 = base_mir.clone();
    let mut mir_o3 = base_mir.clone();
    optimize_module(&mut mir_o0, OptLevel::O0);
    optimize_module(&mut mir_o2, OptLevel::O2);
    optimize_module(&mut mir_o3, OptLevel::O3);

    // Always cross-compile O3 ET_REL for every supported CPU target (even on non-x86 hosts!)
    let compile_targets: Vec<(CpuTarget, CpuFeatures)> = if native_cpus.is_empty() {
        vec![
            (CpuTarget::Scalar, CpuFeatures::from_target(CpuTarget::Scalar)),
            (CpuTarget::Avx2, CpuFeatures::from_target(CpuTarget::Avx2)),
            (CpuTarget::Avx512, CpuFeatures::from_target(CpuTarget::Avx512)),
        ]
    } else {
        native_cpus.to_vec()
    };

    // Issue #62: Decide eligibility per `@test` reachable call graph (NOT whole-module imports!),
    // prune unreachable higher-SIMD functions before compiling for `cpu`, and explicitly record &
    // report any skipped (test, cpu) pairs instead of silently dropping them!
    let mut compiled_matrix: Vec<(OptLevel, CpuTarget, CompiledModule)> = Vec::new();
    for &(cpu, feats) in &compile_targets {
        let mut eligible_roots: Vec<&str> = Vec::new();
        for (&(tf, req_simd), meta) in test_simd_bytes.iter().zip(test_cones.iter()) {
            if meta.cache_hit {
                continue;
            }
            if cpu_supports_simd(cpu, feats, req_simd) {
                eligible_roots.push(tf.name.as_str());
            } else if !native_cpus.is_empty() {
                report.native_skipped += 3;
                report.skipped_details.push(format!(
                    "{}::{}: {} skipped ({}-byte SIMD)",
                    disp,
                    tf.name,
                    cpu_name_for(cpu, feats),
                    req_simd
                ));
            }
        }
        // If the module has no `@test` functions, still compile functions supported by `cpu` (e.g. `main`)
        let reach_set: BTreeSet<String> = if test_fns.is_empty() {
            let roots: Vec<&str> = base_mir
                .funcs
                .iter()
                .filter(|f| cpu_supports_simd(cpu, feats, reachable_max_simd_bytes(&base_mir, &f.name)))
                .map(|f| f.name.as_str())
                .collect();
            reachable_fn_names(&base_mir, &roots)
        } else {
            reachable_fn_names(&base_mir, &eligible_roots)
        };
        if reach_set.is_empty() {
            continue;
        }
        for &(opt, mir) in &[(OptLevel::O0, &mir_o0), (OptLevel::O2, &mir_o2), (OptLevel::O3, &mir_o3)] {
            let pruned = prune_module_to_reachable(mir, &reach_set);
            match compile_module_x86_with_features(&pruned, feats, opt) {
                Ok(cm) => {
                    let _obj = emit_elf64_obj(&cm);
                    compiled_matrix.push((opt, cpu, cm));
                }
                Err(e) => {
                    report.failures.push(format!("{}: codegen failed ({:?}/{:?}): {}", disp, opt, cpu, e));
                }
            }
        }
    }

    // 1. Run RefEval(O0/O2/O3) for all uncached `@test` / `@expect_trap` functions
    let mut ref_expected: Vec<Option<Val>> = vec![None; test_fns.len()];
    let mut test_failed: Vec<bool> = vec![false; test_fns.len()];
    for (ti, tf) in test_fns.iter().enumerate() {
        if test_cones[ti].cache_hit {
            continue;
        }
        let mut h0 = EvalHeap::default();
        let mut h2 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        let r0 = eval_fn_with_config(&mir_o0, &tf.name, &[], &mut h0, eval_cfg);
        let r2 = eval_fn_with_config(&mir_o2, &tf.name, &[], &mut h2, eval_cfg);
        let r3 = eval_fn_with_config(&mir_o3, &tf.name, &[], &mut h3, eval_cfg);

        if tf.expect_trap {
            report.ref_trap_runs += 3;
            if r0.is_ok() || r2.is_ok() || r3.is_ok() {
                report.failures.push(format!("{}::{}: @expect_trap returned Ok in RefEval (O0={:?}, O2={:?}, O3={:?})", disp, tf.name, r0, r2, r3));
                test_failed[ti] = true;
                continue;
            }
            if !native_cpus.is_empty() {
                let is_fp = matches!(tf.ret_ty, MirType::Prim(PrimType::F32 | PrimType::F64));
                for (opt, cpu, cm) in &compiled_matrix {
                    let Some(fi) = cm.funcs.iter().find(|x| x.name == tf.name) else { continue };
                    let Ok(elf) = emit_test_probe_elf64(cm, fi.offset, is_fp) else { continue };
                    let tag = format!("trap_{}_{:?}_{:?}", tf.name, opt, cpu);
                    let outcome = run_native_probe(&elf, tmp_dir, &tag);
                    report.native_trap_runs += 1;
                    match outcome {
                        NativeOutcome::TrappedSignal(4) | NativeOutcome::TrappedSignal(8) => {} // SIGILL or SIGFPE!
                        other => {
                            test_failed[ti] = true;
                            report.failures.push(format!(
                                "{}::{} ({:?}/{:?}): @expect_trap expected SIGILL(4)/SIGFPE(8), got {:?}",
                                disp, tf.name, opt, cpu, other
                            ));
                        }
                    }
                }
            }
        } else {
            report.ref_test_runs += 3;
            let (v0, v2, v3) = match (r0, r2, r3) {
                (Ok(a), Ok(b), Ok(c)) => (a, b, c),
                (e0, e2, e3) => {
                    test_failed[ti] = true;
                    report.failures.push(format!(
                        "{}::{}: @test trapped unexpectedly in RefEval (O0={:?}, O2={:?}, O3={:?})",
                        disp, tf.name, e0, e2, e3
                    ));
                    continue;
                }
            };
            if !vals_bit_equal(&v0, &v2) || !vals_bit_equal(&v0, &v3) {
                test_failed[ti] = true;
                report.failures.push(format!(
                    "{}::{}: RefEval opt-level mismatch O0={:?} O2={:?} O3={:?}",
                    disp, tf.name, v0, v2, v3
                ));
                continue;
            }
            match (&tf.ret_ty, &v0) {
                (MirType::Prim(PrimType::Bool), Val::Bool(false)) => {
                    test_failed[ti] = true;
                    report.failures.push(format!("{}::{}: @test returned false!", disp, tf.name));
                    continue;
                }
                (MirType::Prim(p), Val::Int(n)) if p.is_int() && *n != 0 => {
                    test_failed[ti] = true;
                    report.failures.push(format!(
                        "{}::{}: @test returned non-zero status {} (expected 0)",
                        disp, tf.name, n
                    ));
                    continue;
                }
                _ => {}
            }
            ref_expected[ti] = Some(v0);
        }
    }

    // 2. Native Differential Execution: Batch ALL pure non-trap tests per `(opt, cpu)` into ONE single ELF64
    //    writing `8 * (N + 1)` bytes + sentinel `0x5253_4E5F_4241_5431` via ONE `SYS_write(1, ...)`!
    let mut native_passed_counts = vec![0usize; test_fns.len()];
    if !native_cpus.is_empty() {
        for (opt, cpu, cm) in &compiled_matrix {
            let mut batch_indices: Vec<usize> = Vec::new();
            let mut batch_specs: Vec<(usize, bool)> = Vec::new();
            let mut single_indices: Vec<usize> = Vec::new();
            for (ti, tf) in test_fns.iter().enumerate() {
                if test_cones[ti].cache_hit || tf.expect_trap || test_failed[ti] || ref_expected[ti].is_none() {
                    continue;
                }
                let Some(fi) = cm.funcs.iter().find(|x| x.name == tf.name) else { continue };
                let is_fp = matches!(tf.ret_ty, MirType::Prim(PrimType::F32 | PrimType::F64));
                if test_cones[ti].is_pure {
                    batch_indices.push(ti);
                    batch_specs.push((fi.offset, is_fp));
                } else {
                    single_indices.push(ti);
                }
            }

            if batch_indices.len() >= 2 {
                let batch_ok = if let Ok(elf) = emit_batched_test_probe_elf64(cm, &batch_specs) {
                    let tag = format!("{}_{:?}_{:?}", path.file_stem().and_then(|s| s.to_str()).unwrap_or("m"), opt, cpu);
                    match run_batched_native_probe(&elf, batch_indices.len(), tmp_dir, &tag) {
                        Ok(bits_vec) => {
                            report.batched_native_binaries += 1;
                            for (&ti, bits) in batch_indices.iter().zip(bits_vec.into_iter()) {
                                report.native_test_runs += 1;
                                let tf = test_fns[ti];
                                let v0 = ref_expected[ti].as_ref().unwrap();
                                if val_matches_native_bits(v0, &tf.ret_ty, bits) {
                                    native_passed_counts[ti] += 1;
                                } else {
                                    test_failed[ti] = true;
                                    report.failures.push(format!(
                                        "{}::{} ({:?}/{:?}): RefEval={:?} != Native bits=0x{:016x}",
                                        disp, tf.name, opt, cpu, v0, bits
                                    ));
                                }
                            }
                            true
                        }
                        Err(_) => false, // Fall back to per-test probes to isolate exact failing test!
                    }
                } else {
                    false
                };
                if !batch_ok {
                    single_indices.extend(batch_indices);
                }
            } else {
                single_indices.extend(batch_indices);
            }

            for ti in single_indices {
                let tf = test_fns[ti];
                let v0 = ref_expected[ti].as_ref().unwrap();
                let Some(fi) = cm.funcs.iter().find(|x| x.name == tf.name) else { continue };
                let is_fp = matches!(tf.ret_ty, MirType::Prim(PrimType::F32 | PrimType::F64));
                let Ok(elf) = emit_test_probe_elf64(cm, fi.offset, is_fp) else { continue };
                let tag = format!("test_{}_{:?}_{:?}", tf.name, opt, cpu);
                let outcome = run_native_probe(&elf, tmp_dir, &tag);
                report.native_test_runs += 1;
                match outcome {
                    NativeOutcome::Returned(bits) => {
                        if val_matches_native_bits(v0, &tf.ret_ty, bits) {
                            native_passed_counts[ti] += 1;
                        } else {
                            test_failed[ti] = true;
                            report.failures.push(format!(
                                "{}::{} ({:?}/{:?}): RefEval={:?} != Native bits=0x{:016x}",
                                disp, tf.name, opt, cpu, v0, bits
                            ));
                        }
                    }
                    other => {
                        test_failed[ti] = true;
                        report.failures.push(format!(
                            "{}::{} ({:?}/{:?}): native execution failed: {:?}",
                            disp, tf.name, opt, cpu, other
                        ));
                    }
                }
            }
        }
    }

    // 3. Store authenticated 16-byte verdict into `TestConeSpec` cache for every passing pure test!
    if let Some(cache) = cone_cache {
        for (ti, tf) in test_fns.iter().enumerate() {
            let meta = &test_cones[ti];
            if meta.cache_hit || tf.expect_trap || !meta.is_pure || test_failed[ti] {
                continue;
            }
            if !native_cpus.is_empty() && native_passed_counts[ti] != meta.expected_native_runs {
                continue;
            }
            if let Some(ref v0) = ref_expected[ti] {
                let bits = match v0 {
                    Val::Void => 0u64,
                    Val::Bool(b) => *b as u64,
                    Val::Int(x) => *x,
                    Val::F32(f) => f.to_bits() as u64,
                    Val::F64(f) => f.to_bits(),
                    _ => continue,
                };
                let mut rec = [0u8; 16];
                rec[0..8].copy_from_slice(&CONE_VERDICT_MAGIC.to_le_bytes());
                rec[8..16].copy_from_slice(&bits.to_le_bytes());
                cache.put(&meta.key, &rec);
            }
        }
    }
}

/// P1-08: Verify cold == warm authenticated cache equality AND 3-mode tamper/truncation rejection!
fn run_cache_tamper_checks(tmp_dir: &Path, report: &mut TestReport) {
    let src = r#"
module m_cache_probe;
fn main() -> u64 effect(pure) {
    let mut s: u64 = 0u64;
    for i in 0..32u64 { s = s +% (i *% 3u64); }
    return s;
}
"#;
    let Ok(mut mir) = compile_and_prove_source(src) else {
        report.failures.push("cache probe failed to compile".into());
        return;
    };
    optimize_module(&mut mir, OptLevel::O3);
    let Ok(cm) = compile_module_x86_with_features(&mir, CpuFeatures::from_target(CpuTarget::Avx2), OptLevel::O3) else {
        report.failures.push("cache probe codegen failed".into());
        return;
    };
    let Ok(elf) = emit_elf64_exec(&cm) else {
        report.failures.push("cache probe elf64 failed".into());
        return;
    };
    let cdir = tmp_dir.join("cache_tamper_test");
    let _ = fs::create_dir_all(&cdir);
    let key = sha256_hex(b"raisin-v0.3|cache_probe");
    let cache = IncrementalCache::open(&cdir);
    cache.put(&key, &elf);

    // 1. Warm hit == cold bytes bit-for-bit
    match cache.get(&key) {
        Some(b) if b == elf => report.cache_tamper_checks += 1,
        _ => report.failures.push("P1-08: warm cache hit did not match cold artifact".into()),
    }
    let entry_path = cdir.join(format!("{}.bin", key));
    let orig_frame = fs::read(&entry_path).unwrap_or_default();

    // 2. Truncated to 8 bytes MUST be rejected & evicted
    let _ = fs::write(&entry_path, &orig_frame[..8.min(orig_frame.len())]);
    if cache.get(&key).is_none() {
        report.cache_tamper_checks += 1;
    } else {
        report.failures.push("P1-08: truncated 8-byte cache entry was falsely accepted!".into());
    }

    // 3. 1-bit payload flip MUST be rejected
    let mut flipped_payload = orig_frame.clone();
    if let Some(last) = flipped_payload.last_mut() { *last ^= 0x01; }
    let _ = fs::write(&entry_path, &flipped_payload);
    if cache.get(&key).is_none() {
        report.cache_tamper_checks += 1;
    } else {
        report.failures.push("P1-08: payload-corrupted cache entry was falsely accepted!".into());
    }

    // 4. 1-bit SHA-256 digest flip MUST be rejected, then clean rebuild recovers!
    let mut flipped_hash = orig_frame.clone();
    if flipped_hash.len() > 24 { flipped_hash[20] ^= 0x80; }
    let _ = fs::write(&entry_path, &flipped_hash);
    if cache.get(&key).is_none() {
        cache.put(&key, &elf);
        if cache.get(&key).as_deref() == Some(elf.as_slice()) {
            report.cache_tamper_checks += 1;
        } else {
            report.failures.push("P1-08: cache failed clean rebuild after eviction".into());
        }
    } else {
        report.failures.push("P1-08: digest-corrupted cache entry was falsely accepted!".into());
    }
}

/// Seeded xorshift64 random `.rsn` generator producing diverse arithmetic, shift, cast, branch,
/// loop, and local-arena programs for 5-way `RefEval(O0/O2/O3) == Native(...)` differential testing.
fn run_seeded_random_diff(
    seed: u64,
    count: usize,
    native_cpus: &[(CpuTarget, CpuFeatures)],
    eval_cfg: EvalConfig,
    tmp_dir: &Path,
    report: &mut TestReport,
) {
    let mut state = if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed };
    let mut next_u64 = || -> u64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    for idx in 0..count {
        let a = (next_u64() % 1000) + 1;
        let b = (next_u64() % 500) + 1;
        let c = (next_u64() % 250) + 1;
        let sh = next_u64() % 75; // deliberately exercises >= 64 shift masking!
        let n_len = [0u64, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33][idx % 11];
        let mode = idx % 3;

        let src = match mode {
            0 => format!(
                r#"module rand_m_{idx};
fn helper(x: u64, y: u64, z: u64, w: u64, p: u64, q: u64, r: u64) -> u64 effect(pure) {{
    let mut acc: u64 = (x +% y) ^ (z *% 3u64);
    if (acc & 1u64) == 0u64 {{
        acc = acc +% ((w << {sh}u64) ^ p);
    }} else {{
        acc = acc -% ((q >> ({sh}u64 & 63u64)) +% r);
    }}
    return acc;
}}
@test
fn run_rand_{idx}() -> u64 effect(pure) {{
    let mut t: u64 = helper({a}u64, {b}u64, {c}u64, 17u64, 31u64, 99u64, 12345u64);
    for i in 0..{n_len}u64 {{
        let k: i32 = (i as i32) -% 10i32;
        if k < 0i32 {{
            t = t +% ((i *% {b}u64) ^ {a}u64);
        }} else {{
            t = t ^ (i +% {c}u64);
        }}
    }}
    return t;
}}
"#,
                idx = idx, a = a, b = b, c = c, sh = sh, n_len = n_len
            ),
            1 => format!(
                r#"module rand_f_{idx};
struct Vec2 {{ x: f32, y: f32 }}
@test
fn run_rand_{idx}() -> u32 effect(pure) {{
    arena ws(8192u64) {{
        let tbl = ws.alloc_table::<Vec2>({n_len}u64);
        let dt: f32 = 0.25f32;
        for i in 0..{n_len}u64 {{
            tbl[i].x = ((i +% {a}u64) as f32) * 0.5f32;
            tbl[i].y = ((i +% {b}u64) as f32) - 3.0f32;
        }}
        for i in 0..{n_len}u64 {{
            tbl[i].x = tbl[i].x + tbl[i].y * dt;
        }}
        let mut sum: f32 = 0.0f32;
        for i in 0..{n_len}u64 {{
            sum = sum + tbl[i].x;
        }}
        return (sum as i32) as u32;
    }}
}}
"#,
                idx = idx, a = a % 37, b = b % 29, n_len = n_len.max(1)
            ),
            _ => format!(
                r#"module rand_c_{idx};
@test
fn run_rand_{idx}() -> u64 effect(pure) {{
    arena ws(16384u64) {{
        let s = ws.alloc_slice::<u64>({n_len}u64);
        for i in 0..s.len {{
            s[i] = (i *% 0x9E3779B97F4A7C15u64) +% {a}u64;
        }}
        let mut crc: u32 = 0xFFFFFFFFu32;
        for i in 0..s.len {{
            crc = crc32c_u64(crc, s[i]);
        }}
        return (crc ^ 0xFFFFFFFFu32) as u64;
    }}
}}
"#,
                idx = idx, a = a, n_len = n_len
            ),
        };

        let mut mir0 = match compile_and_prove_source(&src) {
            Ok(m) => m,
            Err(es) => {
                report.failures.push(format!("rand_{} failed compile: {:?}", idx, es));
                continue;
            }
        };
        let mut mir2 = mir0.clone();
        let mut mir3 = mir0.clone();
        optimize_module(&mut mir0, OptLevel::O0);
        optimize_module(&mut mir2, OptLevel::O2);
        optimize_module(&mut mir3, OptLevel::O3);

        let fn_name = format!("run_rand_{}", idx);
        let mut h0 = EvalHeap::default();
        let mut h2 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        let (Ok(v0), Ok(v2), Ok(v3)) = (
            eval_fn_with_config(&mir0, &fn_name, &[], &mut h0, eval_cfg),
            eval_fn_with_config(&mir2, &fn_name, &[], &mut h2, eval_cfg),
            eval_fn_with_config(&mir3, &fn_name, &[], &mut h3, eval_cfg),
        ) else {
            report.failures.push(format!("rand_{}: RefEval trapped", idx));
            continue;
        };
        if !vals_bit_equal(&v0, &v2) || !vals_bit_equal(&v0, &v3) {
            report.failures.push(format!("rand_{}: RefEval mismatch {:?} {:?} {:?}", idx, v0, v2, v3));
            continue;
        }
        let ret_ty = mir0.funcs.iter().find(|f| f.name == fn_name).unwrap().ret_ty.clone();
        let is_fp = matches!(ret_ty, MirType::Prim(PrimType::F32 | PrimType::F64));
        let cpus_to_check: Vec<(CpuTarget, CpuFeatures)> = if native_cpus.is_empty() {
            vec![
                (CpuTarget::Avx2, CpuFeatures::from_target(CpuTarget::Avx2)),
                (CpuTarget::Avx512, CpuFeatures::from_target(CpuTarget::Avx512)),
            ]
        } else {
            native_cpus.to_vec()
        };
        let mut ok_all = true;
        for &(opt, mir) in &[(OptLevel::O0, &mir0), (OptLevel::O2, &mir2), (OptLevel::O3, &mir3)] {
            for &(cpu, feats) in &cpus_to_check {
                let cm = match compile_module_x86_with_features(mir, feats, opt) {
                    Ok(c) => c,
                    Err(e) => {
                        report.failures.push(format!("rand_{} ({:?}/{:?}) codegen: {}", idx, opt, cpu, e));
                        ok_all = false;
                        continue;
                    }
                };
                if !native_cpus.is_empty() {
                    let fi = cm.funcs.iter().find(|x| x.name == fn_name).unwrap();
                    let elf = emit_test_probe_elf64(&cm, fi.offset, is_fp).unwrap();
                    match run_native_probe(&elf, tmp_dir, &format!("r{}_{:?}_{:?}", idx, opt, cpu)) {
                        NativeOutcome::Returned(bits) => {
                            if !val_matches_native_bits(&v0, &ret_ty, bits) {
                                report.failures.push(format!("rand_{} ({:?}/{:?}): Ref={:?} != Native=0x{:x}", idx, opt, cpu, v0, bits));
                                ok_all = false;
                            }
                        }
                        other => {
                            report.failures.push(format!("rand_{} ({:?}/{:?}): native fail {:?}", idx, opt, cpu, other));
                            ok_all = false;
                        }
                    }
                }
            }
        }
        if ok_all {
            report.rand_programs_verified += 1;
        }
    }
}

/// On Linux x86-64, compile & execute C-ABI silicon differential probes covering:
/// 1. P0-01 overlapping slices (15 lengths x 7 offsets = 105 cases per opt x CPU)
/// 2. B3 CRC32C pclmulqdq + tail_4x + tail_1x across 31 lengths (0..1025)
/// 3. P1-04 5/8/11-GPR spill pools + callee-saved canaries (rbx,rbp,r12..r15,rsp) + R_X86_64_PLT32 C-link
/// 4. P1-04 mprotect(PROT_NONE) guard-page inactive-lane EVEX `{k1}` masked load/store safety
/// 5. Caller-provided Arena cursor & Auto-SoA Table column parity
fn run_linux_silicon_cabi_probes(
    native_cpus: &[(CpuTarget, CpuFeatures)],
    tmp_dir: &Path,
    report: &mut TestReport,
) {
    if native_cpus.is_empty() {
        return;
    }

    let rsn_probe = r#"
module silicon_probes;

struct Particle { x: f32, vx: f32 }

extern fn c_ext_triple_plus(x: u64) -> u64 effect(io);

@export("call_ext_probe")
fn call_ext_probe(x: u64) -> u64 effect(io) {
    return c_ext_triple_plus(x) +% 19u64;
}

@export("cp_may_alias")
fn cp_may_alias(s: MutSlice<f32>, d: MutSlice<f32>, n: u64) -> void
    effect(pure)
    requires(s.len >= n)
    requires(d.len >= n)
{
    for i in 0..n {
        d[i] = s[i];
    }
}

@export("saxpy_disjoint")
fn saxpy_disjoint(n: u64, a: f32, x: Slice<f32>, y: inout MutSlice<f32>) -> void
    effect(pure)
    requires(x.len >= n)
    requires(y.len >= n)
{
    for i in 0..n {
        y[i] = y[i] + a * x[i];
    }
}

@export("crc_words_probe")
fn crc_words_probe(data: Slice<u64>, n: u64) -> u64
    effect(pure)
    requires(data.len >= n)
{
    let mut crc: u32 = 0xFFFFFFFFu32;
    for i in 0..n {
        crc = crc32c_u64(crc, data[i]);
    }
    return (crc ^ 0xFFFFFFFFu32) as u64;
}

fn helper_id(x: u64) -> u64 effect(pure) { return (x *% 3u64) +% 7u64; }

@export("pool5_call")
fn pool5_call(a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let c: u64 = helper_id(a);
    return (((((((((((c +% v1) +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12;
}

@export("pool8_arena")
fn pool8_arena(ar: inout Arena, a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let s = ar.alloc_slice::<u64>(4u64);
    s[0u64] = v1;
    let tbl = ar.alloc_table::<Particle>(8u64);
    for i in 0..8u64 {
        tbl[i].x = (i as f32) + 1.0f32;
        tbl[i].vx = 2.0f32;
    }
    for i in 0..8u64 {
        tbl[i].x = tbl[i].x + tbl[i].vx;
    }
    return (((((((((((s[0u64] +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12) +% (tbl[7u64].x as u64);
}

@export("pool11_leaf")
fn pool11_leaf(a: u64) -> u64 effect(pure) {
    let v1: u64 = a +% 1u64; let v2: u64 = a +% 2u64; let v3: u64 = a +% 3u64; let v4: u64 = a +% 4u64;
    let v5: u64 = a +% 5u64; let v6: u64 = a +% 6u64; let v7: u64 = a +% 7u64; let v8: u64 = a +% 8u64;
    let v9: u64 = a +% 9u64; let v10: u64 = a +% 10u64; let v11: u64 = a +% 11u64; let v12: u64 = a +% 12u64;
    let v13: u64 = a +% 13u64; let v14: u64 = a +% 14u64;
    return (((((((((((((v1 +% v2) +% v3) +% v4) +% v5) +% v6) +% v7) +% v8) +% v9) +% v10) +% v11) +% v12) +% v13) +% v14);
}
"#;

    let base_mir = match compile_and_prove_source(rsn_probe) {
        Ok(m) => m,
        Err(es) => {
            report.failures.push(format!("silicon_probes compile failed: {:?}", es));
            return;
        }
    };

    let c_driver = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct { uint64_t base; uint64_t cursor; uint64_t cap; } Arena;

uint64_t c_ext_triple_plus(uint64_t x) { return x * 3ULL + 5ULL; }

extern uint64_t call_ext_probe(uint64_t x);
extern void cp_may_alias(float *s, uint64_t slen, float *d, uint64_t dlen, uint64_t n);
extern void saxpy_disjoint(uint64_t n, float a, const float *x, uint64_t xlen, float *y, uint64_t ylen);
extern uint64_t crc_words_probe(const uint64_t *data, uint64_t dlen, uint64_t n);
extern uint64_t pool5_call(uint64_t a);
extern uint64_t pool8_arena(Arena *ar, uint64_t a);
extern uint64_t pool11_leaf(uint64_t a);

static uint32_t sw_crc32c_u64(uint32_t crc, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        crc ^= (uint32_t)((v >> (i * 8)) & 0xFFu);
        for (int b = 0; b < 8; b++) {
            crc = (crc >> 1) ^ ((crc & 1u) ? 0x82F63B78u : 0u);
        }
    }
    return crc;
}

static int check_callee_saved_u64(uint64_t (*fn)(uint64_t), uint64_t arg, uint64_t expected, const char *name) {
    uint64_t out_can[5] = {0, 0, 0, 0, 0};
    uint64_t res = 0;
    __asm__ volatile(
        "push %%rbx\n\t"
        "push %%r12\n\t"
        "push %%r13\n\t"
        "push %%r14\n\t"
        "push %%r15\n\t"
        "push %%rsi\n\t"
        "movabs $0x1122334455667788, %%rbx\n\t"
        "movabs $0x2233445566778899, %%r12\n\t"
        "movabs $0x33445566778899AA, %%r13\n\t"
        "movabs $0x445566778899AABB, %%r14\n\t"
        "movabs $0x5566778899AABBCC, %%r15\n\t"
        "call *%%rax\n\t"
        "pop %%r10\n\t"
        "mov %%rbx, 0(%%r10)\n\t"
        "mov %%r12, 8(%%r10)\n\t"
        "mov %%r13, 16(%%r10)\n\t"
        "mov %%r14, 24(%%r10)\n\t"
        "mov %%r15, 32(%%r10)\n\t"
        "pop %%r15\n\t"
        "pop %%r14\n\t"
        "pop %%r13\n\t"
        "pop %%r12\n\t"
        "pop %%rbx\n\t"
        : "=a"(res)
        : "a"(fn), "D"(arg), "S"(out_can)
        : "rcx", "rdx", "r8", "r9", "r10", "r11", "memory", "cc"
    );
    if (res != expected) {
        fprintf(stderr, "FAIL %s: expected %llu, got %llu\n", name, (unsigned long long)expected, (unsigned long long)res);
        return 1;
    }
    if (out_can[0] != 0x1122334455667788ULL || out_can[1] != 0x2233445566778899ULL ||
        out_can[2] != 0x33445566778899AAULL || out_can[3] != 0x445566778899AABBULL ||
        out_can[4] != 0x5566778899AABBCCULL) {
        fprintf(stderr, "FAIL %s: callee-saved canary clobbered!\n", name);
        return 1;
    }
    return 0;
}

int main(void) {
    int overlap_count = 0;
    const uint64_t lens[] = {0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65};
    const int offs[] = {-16, -8, -1, 0, 1, 8, 16};
    float buf_got[160], buf_ref[160];
    for (size_t li = 0; li < sizeof(lens)/sizeof(lens[0]); li++) {
        uint64_t n = lens[li];
        for (size_t oi = 0; oi < sizeof(offs)/sizeof(offs[0]); oi++) {
            int off = offs[oi];
            for (int k = 0; k < 160; k++) {
                buf_got[k] = (float)(k * 3 + 1) * 0.25f;
                buf_ref[k] = buf_got[k];
            }
            float *s_ref = &buf_ref[32];
            float *d_ref = &buf_ref[32 + off];
            for (uint64_t i = 0; i < n; i++) d_ref[i] = s_ref[i];
            cp_may_alias(&buf_got[32], n, &buf_got[32 + off], n, n);
            if (memcmp(buf_got, buf_ref, sizeof(buf_got)) != 0) {
                fprintf(stderr, "FAIL P0-01 overlap n=%llu off=%d!\n", (unsigned long long)n, off);
                return 10;
            }
            overlap_count++;
        }
    }

    int crc_count = 0;
    const uint64_t clens[] = {0,1,2,3,4,5,7,8,15,16,31,32,63,64,65,127,128,191,192,193,194,195,196,255,256,383,384,385,512,513,1025};
    uint64_t cbuf[1025];
    for (int i = 0; i < 1025; i++) cbuf[i] = (uint64_t)i * 0x9E3779B97F4A7C15ULL ^ 0xA5A55A5A12345678ULL;
    for (size_t ci = 0; ci < sizeof(clens)/sizeof(clens[0]); ci++) {
        uint64_t n = clens[ci];
        uint32_t ref_c = 0xFFFFFFFFu;
        for (uint64_t i = 0; i < n; i++) ref_c = sw_crc32c_u64(ref_c, cbuf[i]);
        uint64_t exp_c = (uint64_t)(ref_c ^ 0xFFFFFFFFu);
        uint64_t got_c = crc_words_probe(cbuf, n, n);
        if (got_c != exp_c) {
            fprintf(stderr, "FAIL B3 CRC n=%llu exp=0x%llx got=0x%llx\n",
                (unsigned long long)n, (unsigned long long)exp_c, (unsigned long long)got_c);
            return 20;
        }
        crc_count++;
    }

    // P1-04: 5/8/11-GPR spill pools + callee-saved canaries + R_X86_64_PLT32 C-link call!
    uint64_t a = 100ULL;
    // pool5_call(100) = (100*3+7) + sum_{k=1..12}(100+k) = 307 + 1200 + 78 = 1585
    if (check_callee_saved_u64(pool5_call, a, 1585ULL, "pool5_call")) return 30;
    // pool11_leaf(100) = sum_{k=1..14}(100+k) = 1400 + 105 = 1505
    if (check_callee_saved_u64(pool11_leaf, a, 1505ULL, "pool11_leaf")) return 31;
    // call_ext_probe(100) = (100*3+5) + 19 = 324
    if (check_callee_saved_u64(call_ext_probe, a, 324ULL, "call_ext_probe")) return 32;

    // Caller-provided Arena cursor + Auto-SoA Table parity
    uint8_t *abuf = aligned_alloc(64, 65536);
    memset(abuf, 0, 65536);
    Arena ar = { (uint64_t)abuf, 0ULL, 65536ULL };
    uint64_t p8 = pool8_arena(&ar, a);
    // sum_{k=1..12}(100+k) + (7+1+2) = 1278 + 10 = 1288
    if (p8 != 1288ULL || ar.cursor == 0ULL || ar.cursor > 65536ULL) {
        fprintf(stderr, "FAIL pool8_arena p8=%llu cursor=%llu\n", (unsigned long long)p8, (unsigned long long)ar.cursor);
        return 33;
    }
    free(abuf);

    // P1-04: mprotect(PROT_NONE) guard-page inactive-lane EVEX {k1} masked load/store safety!
    long ps = sysconf(_SC_PAGESIZE);
    uint8_t *gx = mmap(NULL, (size_t)ps * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *gy = mmap(NULL, (size_t)ps * 2, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (gx == MAP_FAILED || gy == MAP_FAILED) return 40;
    if (mprotect(gx + ps, (size_t)ps, PROT_NONE) != 0) return 41;
    if (mprotect(gy + ps, (size_t)ps, PROT_NONE) != 0) return 42;
    int guard_checks = 0;
    const uint64_t glens[] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,23,31,33,47};
    for (size_t gi = 0; gi < sizeof(glens)/sizeof(glens[0]); gi++) {
        uint64_t n = glens[gi];
        float *px = (float *)(gx + ps - n * sizeof(float));
        float *py = (float *)(gy + ps - n * sizeof(float));
        for (uint64_t i = 0; i < n; i++) {
            px[i] = (float)(i + 1) * 0.5f;
            py[i] = (float)(i + 10);
        }
        saxpy_disjoint(n, 2.0f, px, n, py, n);
        for (uint64_t i = 0; i < n; i++) {
            float exp = (float)(i + 10) + 2.0f * ((float)(i + 1) * 0.5f);
            if (py[i] != exp) {
                fprintf(stderr, "FAIL guard-page saxpy n=%llu i=%llu exp=%f got=%f\n",
                    (unsigned long long)n, (unsigned long long)i, exp, py[i]);
                return 43;
            }
        }
        guard_checks++;
    }
    munmap(gx, (size_t)ps * 2);
    munmap(gy, (size_t)ps * 2);

    printf("SILICON_OK %d %d 4 %d\n", overlap_count, crc_count, guard_checks);
    return 0;
}
"#;

    let c_path = tmp_dir.join("silicon_probe_driver.c");
    if let Err(e) = fs::write(&c_path, c_driver) {
        report.failures.push(format!("write silicon C driver: {}", e));
        return;
    }

    for opt in [OptLevel::O0, OptLevel::O2, OptLevel::O3] {
        let mut mir = base_mir.clone();
        optimize_module(&mut mir, opt);
        for &(cpu, feats) in native_cpus {
            let cm = match compile_module_x86_with_features(&mir, feats, opt) {
                Ok(c) => c,
                Err(e) => {
                    report.failures.push(format!("silicon_probes codegen ({:?}/{:?}): {}", opt, cpu, e));
                    continue;
                }
            };
            let obj_path = tmp_dir.join(format!("silicon_{:?}_{:?}.o", opt, cpu));
            let bin_path = tmp_dir.join(format!("silicon_{:?}_{:?}.bin", opt, cpu));
            if let Err(e) = fs::write(&obj_path, emit_elf64_obj(&cm)) {
                report.failures.push(format!("write silicon .o: {}", e));
                continue;
            }
            // v0.9 (#9): Verify PIE-clean link with `.note.GNU-stack` (zero `-no-pie` needed!)
            let cc = Command::new("cc")
                .args(["-O2", "-fPIE", "-pie"])
                .arg(&c_path)
                .arg(&obj_path)
                .arg("-o")
                .arg(&bin_path)
                .output();
            match cc {
                Ok(o) if o.status.success() => {}
                Ok(o) => {
                    report.failures.push(format!(
                        "cc link silicon probe ({:?}/{:?}) failed: {}",
                        opt, cpu, String::from_utf8_lossy(&o.stderr)
                    ));
                    continue;
                }
                Err(e) => {
                    report.failures.push(format!("cc spawn failed: {}", e));
                    continue;
                }
            }
            let run = Command::new(&bin_path).output();
            let _ = fs::remove_file(&obj_path);
            let _ = fs::remove_file(&bin_path);
            match run {
                Ok(o) if o.status.success() => {
                    let s = String::from_utf8_lossy(&o.stdout);
                    let toks: Vec<&str> = s.split_whitespace().collect();
                    if toks.len() >= 5 && toks[0] == "SILICON_OK" {
                        report.overlap_cases_verified += toks[1].parse::<usize>().unwrap_or(0);
                        report.crc_lengths_verified += toks[2].parse::<usize>().unwrap_or(0);
                        report.abi_canary_checks += toks[3].parse::<usize>().unwrap_or(0);
                        report.guard_page_checks += toks[4].parse::<usize>().unwrap_or(0);
                    } else {
                        report.failures.push(format!("silicon probe ({:?}/{:?}) unexpected output: {}", opt, cpu, s));
                    }
                }
                Ok(o) => {
                    report.failures.push(format!(
                        "silicon probe ({:?}/{:?}) FAILED ({:?}): {}",
                        opt, cpu, o.status, String::from_utf8_lossy(&o.stderr)
                    ));
                }
                Err(e) => {
                    report.failures.push(format!("silicon probe exec error: {}", e));
                }
            }
        }
    }
    let _ = fs::remove_file(&c_path);
}

fn verify_twins(files: &[PathBuf], report: &mut TestReport) {
    let mut err_twins: BTreeMap<PathBuf, PathBuf> = BTreeMap::new();
    let mut all_set: BTreeSet<PathBuf> = BTreeSet::new();
    for f in files {
        all_set.insert(f.clone());
        if f.to_string_lossy().contains("/twins/") || f.to_string_lossy().contains("\\twins\\") {
            if let Some(stem) = f.file_stem().and_then(|s| s.to_str()) {
                if let Some(prefix) = stem.strip_suffix("_err") {
                    let ok_twin = f.with_file_name(format!("{}_ok.rsn", prefix));
                    err_twins.insert(f.clone(), ok_twin);
                }
            }
        }
    }
    for (err_f, ok_f) in err_twins {
        if !all_set.contains(&ok_f) {
            report.failures.push(format!("P1-07: missing 1-mutation positive twin {} for {}", ok_f.display(), err_f.display()));
        } else {
            report.twin_pairs_verified += 1;
        }
    }
}

pub fn report_to_json(r: &TestReport) -> String {
    let cpus_json = r.native_cpus.iter().map(|c| format!("\"{}\"", c)).collect::<Vec<_>>().join(",");
    let skips_json = r
        .skipped_details
        .iter()
        .map(|s| format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n")))
        .collect::<Vec<_>>()
        .join(",");
    let fails_json = r
        .failures
        .iter()
        .map(|f| format!("\"{}\"", f.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n")))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "{{\n  \"status\": \"{}\",\n  \"host_os\": \"{}\",\n  \"host_arch\": \"{}\",\n  \"native_cpus\": [{}],\n  \"files_scanned\": {},\n  \"positive_modules\": {},\n  \"negative_modules\": {},\n  \"twin_pairs_verified\": {},\n  \"ref_test_runs\": {},\n  \"native_test_runs\": {},\n  \"native_skipped\": {},\n  \"skipped_details\": [{}],\n  \"ref_trap_runs\": {},\n  \"native_trap_runs\": {},\n  \"theorems_proven\": {},\n  \"theorems_rejected_ok\": {},\n  \"rand_programs_verified\": {},\n  \"overlap_cases_verified\": {},\n  \"crc_lengths_verified\": {},\n  \"abi_canary_checks\": {},\n  \"guard_page_checks\": {},\n  \"cache_tamper_checks\": {},\n  \"cone_cache_hits\": {},\n  \"cone_cache_misses\": {},\n  \"batched_native_binaries\": {},\n  \"elapsed_ms\": {},\n  \"failures\": [{}]\n}}\n",
        if r.failures.is_empty() { "PASS" } else { "FAIL" },
        r.host_os, r.host_arch, cpus_json,
        r.files_scanned, r.positive_modules, r.negative_modules, r.twin_pairs_verified,
        r.ref_test_runs, r.native_test_runs, r.native_skipped, skips_json, r.ref_trap_runs, r.native_trap_runs,
        r.theorems_proven, r.theorems_rejected_ok, r.rand_programs_verified,
        r.overlap_cases_verified, r.crc_lengths_verified, r.abi_canary_checks,
        r.guard_page_checks, r.cache_tamper_checks,
        r.cone_cache_hits, r.cone_cache_misses, r.batched_native_binaries,
        r.elapsed_ms, fails_json
    )
}

pub fn cmd_test(args: &[String]) {
    let opts = parse_test_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let t0 = Instant::now();
    let native_cpus = detect_host_cpus(&opts.cpu_mode, &opts.cpu_features).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });
    let eval_cfg = EvalConfig { max_recursion_depth: opts.recursion_limit, ..EvalConfig::default() };

    let mut files = Vec::new();
    for p in &opts.paths {
        if let Err(e) = collect_rsn(Path::new(p), &mut files) {
            eprintln!("{}", e);
            std::process::exit(1);
        }
    }
    files.sort();
    files.dedup();

    let tmp_dir = std::env::temp_dir().join(format!("raisin_test_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp_dir);

    let mut report = TestReport {
        host_os: std::env::consts::OS.to_string(),
        host_arch: std::env::consts::ARCH.to_string(),
        native_cpus: native_cpus.iter().map(|&(c, f)| cpu_name_for(c, f).to_string()).collect(),
        files_scanned: files.len(),
        ..Default::default()
    };

    let cone_cache_storage = if opts.no_cache {
        None
    } else {
        let dir = std::env::var("RAISIN_CACHE_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|_| std::env::temp_dir().join("raisin_v150_cone_cache"));
        Some(IncrementalCache::open(&dir))
    };

    verify_twins(&files, &mut report);
    for f in &files {
        verify_one_module(
            f,
            &native_cpus,
            opts.stdlib.as_deref(),
            eval_cfg,
            &tmp_dir,
            cone_cache_storage.as_ref(),
            &mut report,
        );
    }

    if opts.diff {
        run_cache_tamper_checks(&tmp_dir, &mut report);
        run_seeded_random_diff(opts.seed, opts.rand_count, &native_cpus, eval_cfg, &tmp_dir, &mut report);
        run_linux_silicon_cabi_probes(&native_cpus, &tmp_dir, &mut report);
    }

    let _ = fs::remove_dir_all(&tmp_dir);
    report.elapsed_ms = t0.elapsed().as_millis();

    let js = report_to_json(&report);
    if let Some(ref out_p) = opts.json_out {
        if let Some(parent) = Path::new(out_p).parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(out_p, &js).unwrap_or_else(|e| {
            eprintln!("write {}: {}", out_p, e);
            std::process::exit(1);
        });
    }
    if opts.json {
        print!("{}", js);
    } else {
        println!(
            "raisin test ({}/{}, cpus={:?}): {} files ({} pos, {} neg, {} twins), RefTest={} NativeTest={} Skipped={}, RefTrap={} NativeTrap={}, Theorems={}ok/{}rej, Rand={}, Overlap={}, CRC={}, ABI={}, GuardPage={}, Cache={}, ConeCache={}hit/{}miss, Batched={} in {} ms",
            report.host_os, report.host_arch, report.native_cpus,
            report.files_scanned, report.positive_modules, report.negative_modules, report.twin_pairs_verified,
            report.ref_test_runs, report.native_test_runs, report.native_skipped, report.ref_trap_runs, report.native_trap_runs,
            report.theorems_proven, report.theorems_rejected_ok, report.rand_programs_verified,
            report.overlap_cases_verified, report.crc_lengths_verified, report.abi_canary_checks,
            report.guard_page_checks, report.cache_tamper_checks,
            report.cone_cache_hits, report.cone_cache_misses, report.batched_native_binaries, report.elapsed_ms
        );
        for sk in &report.skipped_details {
            eprintln!("SKIP: {}", sk);
        }
        for f in &report.failures {
            eprintln!("FAIL: {}", f);
        }
    }
    if !report.failures.is_empty() {
        std::process::exit(1);
    }
}
