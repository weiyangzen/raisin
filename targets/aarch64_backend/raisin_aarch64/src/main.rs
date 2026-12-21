// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `raisin-aarch64` CLI driver for native AArch64 (`EM_AARCH64 = 183`) compilation.

use raisin_aarch64::{build_isa_coverage_pie, compile_rsn_source_aarch64, emit_and_coalesce_spill_demo_elf};
use raisin_elf64::inspect_elf64;
use raisin_prove_opt::OptLevel;
use std::env;
use std::fs;
use std::path::Path;

fn usage() -> &'static str {
    "Usage:\n  raisin-aarch64 build <input.rsn> -o <output> [--emit=pie|so|obj] [--opt=O0|O2|O3] [--soname=NAME]\n  raisin-aarch64 isa-selftest -o <output.pie>\n"
}

fn main() {
    if let Err(e) = run() {
        eprintln!("raisin-aarch64 error: {}", e);
        std::process::exit(1);
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        return Err(usage().to_string());
    }
    match args[1].as_str() {
        "ngp-coalesce-selftest" => {
            let mut raw_out = String::new();
            let mut opt_out = String::new();
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--raw-out" && i + 1 < args.len() {
                    raw_out = args[i + 1].clone();
                    i += 2;
                } else if args[i] == "--opt-out" && i + 1 < args.len() {
                    opt_out = args[i + 1].clone();
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if raw_out.is_empty() || opt_out.is_empty() {
                return Err("missing --raw-out <path> --opt-out <path>".to_string());
            }
            let (raw_elf, opt_elf, rep) = emit_and_coalesce_spill_demo_elf()?;
            fs::write(&raw_out, &raw_elf).map_err(|e| format!("{}: {}", raw_out, e))?;
            fs::write(&opt_out, &opt_elf).map_err(|e| format!("{}: {}", opt_out, e))?;
            println!(
                "raisin-aarch64 ngp-coalesce-selftest OK: words={}->{} stp_x={} ldp_x={} stp_q={} ldp_q={} hazards_avoided={} bytes_saved={}",
                rep.words_before, rep.words_after, rep.stp_x_formed, rep.ldp_x_formed,
                rep.stp_q_formed, rep.ldp_q_formed, rep.hazards_avoided, rep.bytes_saved
            );
            Ok(())
        }
        "isa-selftest" => {
            let mut out_path = String::new();
            let mut i = 2;
            while i < args.len() {
                if args[i] == "-o" && i + 1 < args.len() {
                    out_path = args[i + 1].clone();
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if out_path.is_empty() {
                return Err("missing -o <output.pie>".to_string());
            }
            let bytes = build_isa_coverage_pie()?;
            let sum = inspect_elf64(&bytes)?;
            fs::write(&out_path, &bytes).map_err(|e| format!("{}: {}", out_path, e))?;
            println!(
                "raisin-aarch64 isa-selftest OK -> {} ({} bytes, align=0x{:x}, relro={}, relr={}({}), tls={}, dwarf5={})",
                out_path, bytes.len(), sum.max_load_align, sum.has_relro, sum.has_relr, sum.relr_count, sum.has_tls, sum.has_debug_line
            );
            Ok(())
        }
        "build" => {
            if args.len() < 3 {
                return Err(usage().to_string());
            }
            let input_path = &args[2];
            let mut out_path = String::new();
            let mut emit = "pie".to_string();
            let mut opt = OptLevel::O2;
            let mut soname = "libraisin_a64.so".to_string();
            let mut i = 3;
            while i < args.len() {
                let a = &args[i];
                if a == "-o" && i + 1 < args.len() {
                    out_path = args[i + 1].clone();
                    i += 2;
                } else if let Some(v) = a.strip_prefix("--emit=") {
                    emit = v.to_string();
                    i += 1;
                } else if let Some(v) = a.strip_prefix("--opt=") {
                    opt = match v {
                        "O0" => OptLevel::O0,
                        "O2" => OptLevel::O2,
                        "O3" => OptLevel::O3,
                        _ => return Err(format!("unknown opt level '{}'", v)),
                    };
                    i += 1;
                } else if let Some(v) = a.strip_prefix("--soname=") {
                    soname = v.to_string();
                    i += 1;
                } else {
                    return Err(format!("unknown arg '{}'", a));
                }
            }
            if out_path.is_empty() {
                return Err("missing -o <output>".to_string());
            }
            let src = fs::read_to_string(input_path)
                .map_err(|e| format!("reading {}: {}", input_path, e))?;
            let fname = Path::new(input_path)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("module.rsn");
            let compiled = compile_rsn_source_aarch64(&src, fname, opt)?;
            let bytes = match emit.as_str() {
                "pie" => compiled.to_elf64_pie()?,
                "so" => compiled.to_elf64_so(&soname)?,
                "obj" | "o" => compiled.to_elf64_rel()?,
                other => return Err(format!("unsupported --emit={}", other)),
            };
            let sum = inspect_elf64(&bytes)?;
            fs::write(&out_path, &bytes).map_err(|e| format!("{}: {}", out_path, e))?;
            println!(
                "raisin-aarch64 build OK -> {} ({} bytes, funcs={}, machine={}, type={}, align=0x{:x})",
                out_path,
                bytes.len(),
                compiled.funcs.len(),
                sum.e_machine,
                sum.e_type,
                sum.max_load_align
            );
            Ok(())
        }
        _ => Err(usage().to_string()),
    }
}
