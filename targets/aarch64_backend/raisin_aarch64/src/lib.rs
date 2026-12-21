// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raisin v0.4 Native AArch64 (`EM_AARCH64 = 183`) Compiler Backend (RSN-Z-001).
//! Backend-neutral `MachineIR`, direct ARMv8.5-A/v9-A encoder (ALU, load/store, branches,
//! `SVC #0`, `PACIASP`/`AUTIASP`, `BTI c`, 128-bit NEON), 24-GPR/28-NEON linear-scan regalloc,
//! `MirModule -> AArch64` lowering, and 16 KiB-aligned `raisin_elf64` PIE/`.so`/`.o` emission.

pub mod asm_a64;
pub mod lower_a64;
pub mod mach_ir;
pub mod pair_coalesce;
pub mod regalloc_a64;
pub mod sys_lower;

pub use asm_a64::{A64Asm, Cond};
pub use lower_a64::{build_isa_coverage_pie, compile_mir_to_aarch64, CompiledA64Fn, CompiledA64Module};
pub use mach_ir::{lower_mir_to_mach, MachBlock, MachFn, MachInst, MachModule, MachTerm, RegClass};
pub use pair_coalesce::{coalesce_a64_bytes, coalesce_a64_load_store_pairs, emit_and_coalesce_spill_demo_elf, CoalesceReport};
pub use regalloc_a64::{allocate_a64_regs, A64Loc, A64RegAlloc, GPR_ALLOC_POOL, VEC_ALLOC_POOL};

use raisin_core::compile_to_mir;
use raisin_prove_opt::{optimize_module, prove_module, OptLevel};

/// End-to-end compile `.rsn` source -> MIR -> prove -> opt -> MachineIR -> AArch64 machine code.
pub fn compile_rsn_source_aarch64(
    src: &str,
    source_file: &str,
    opt: OptLevel,
) -> Result<CompiledA64Module, String> {
    let mut mir = compile_to_mir(src).map_err(|errs| {
        errs.into_iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    prove_module(&mut mir).map_err(|errs| {
        errs.into_iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect::<Vec<_>>()
            .join("\n")
    })?;
    let _ = optimize_module(&mut mir, opt);
    compile_mir_to_aarch64(&mir, source_file)
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::{eval_fn, EvalHeap, Val};
    use raisin_elf64::{inspect_elf64, EM_AARCH64, ET_DYN, ET_REL, PAGE_ALIGN_16K};

    #[test]
    fn compile_scalar_simd_and_table_to_16k_aarch64_pie() {
        let src = r#"
module arm64_demo;
struct Vec2 { x: f32, y: f32 }

fn fib(n: u64) -> u64 effect(pure) {
    let mut a: u64 = 0u64;
    let mut b: u64 = 1u64;
    for i in 0..n {
        let nxt: u64 = a +% b;
        a = b;
        b = nxt;
    }
    return a;
}

fn simd_scale(a: f32, b: f32) -> f32 effect(pure) {
    let va: v8f32 = simd::broadcast(a);
    let vb: v8f32 = simd::broadcast(b);
    let vc: v8f32 = simd::fma(va, vb, va);
    return simd::hsum(vc);
}

fn main() -> u64 effect(pure) {
    let f10: u64 = fib(10u64);
    let s: f32 = simd_scale(2.0f32, 3.0f32);
    if f10 == 55u64 && s > 30.0f32 {
        return 0u64;
    }
    return 1u64;
}
"#;
        // Verify RefEval ground truth first
        let mir = compile_to_mir(src).unwrap();
        let mut heap = EvalHeap::default();
        assert_eq!(eval_fn(&mir, "fib", &[Val::Int(10)], &mut heap).unwrap(), Val::Int(55));
        assert_eq!(eval_fn(&mir, "main", &[], &mut heap).unwrap(), Val::Int(0));

        // Compile to AArch64 PIE, .so, and .o
        let compiled = compile_rsn_source_aarch64(src, "arm64_demo.rsn", OptLevel::O2).unwrap();
        assert_eq!(compiled.funcs.len(), 3);
        assert!(compiled.funcs.iter().any(|f| f.name == "simd_scale" && f.used_neon));

        let pie = compiled.to_elf64_pie().unwrap();
        let sum = inspect_elf64(&pie).unwrap();
        assert_eq!(sum.e_type, ET_DYN);
        assert_eq!(sum.e_machine, EM_AARCH64);
        assert!(sum.is_pie);
        assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
        assert!(sum.has_relro && sum.has_relr && sum.has_tls && sum.has_debug_line);
        assert!(sum.bss_size > 4096);

        let so = compiled.to_elf64_so("libarm64_demo.so").unwrap();
        let so_sum = inspect_elf64(&so).unwrap();
        assert_eq!(so_sum.e_type, ET_DYN);
        assert!(!so_sum.is_pie);

        let obj = compiled.to_elf64_rel().unwrap();
        let obj_sum = inspect_elf64(&obj).unwrap();
        assert_eq!(obj_sum.e_type, ET_REL);
        assert_eq!(obj_sum.e_machine, EM_AARCH64);
    }

    #[test]
    fn regalloc_handles_high_register_pressure_without_bailout() {
        let mut src = String::from("module spill_test;\nfn heavy(x: u64) -> u64 effect(pure) {\n");
        for i in 0..32 {
            src.push_str(&format!("  let v{}: u64 = x +% {}u64;\n", i, i + 1));
        }
        src.push_str("  let mut acc: u64 = 0u64;\n");
        for i in 0..32 {
            src.push_str(&format!("  acc = acc +% v{};\n", i));
        }
        src.push_str("  return acc;\n}\n");

        let compiled = compile_rsn_source_aarch64(&src, "spill_test.rsn", OptLevel::O0).unwrap();
        assert_eq!(compiled.funcs.len(), 1);
        assert!(compiled.funcs[0].spilled_vregs > 0, "expected linear-scan spills when >24 GPRs live");
        let pie = compiled.to_elf64_pie().unwrap();
        assert_eq!(inspect_elf64(&pie).unwrap().e_machine, EM_AARCH64);
    }

    #[test]
    fn isa_coverage_pie_has_valid_elf64_headers() {
        let pie = build_isa_coverage_pie().unwrap();
        let sum = inspect_elf64(&pie).unwrap();
        assert_eq!(sum.e_type, ET_DYN);
        assert_eq!(sum.e_machine, EM_AARCH64);
        assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
        assert!(sum.has_relro && sum.has_relr && sum.has_tls && sum.has_debug_line);
    }
}
