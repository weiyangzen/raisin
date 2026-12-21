// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raisin v0.4 Direct Native RISC-V 64 (`RV64GC` + `RVV 1.0`, `EM_RISCV = 243`) Backend (RSN-Z-009).

pub mod asm_rv64;
pub mod lower_rv64;
pub mod regalloc_rv64;
pub mod sys_lower;

pub use asm_rv64::Rv64Asm;
pub use lower_rv64::{build_rv64_isa_coverage_pie, compile_mir_to_rv64, CompiledRv64Fn, CompiledRv64Module};
pub use regalloc_rv64::{allocate_rv64_regs, Rv64RegAlloc, RvLoc, RV_FP_POOL, RV_GPR_POOL, RV_VEC_POOL};

use raisin_core::compile_to_mir;
use raisin_prove_opt::{optimize_module, prove_module, OptLevel};

pub fn compile_rsn_source_rv64(
    src: &str,
    source_file: &str,
    opt: OptLevel,
) -> Result<CompiledRv64Module, String> {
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
    compile_mir_to_rv64(&mir, source_file)
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::{eval_fn, EvalHeap, Val};
    use raisin_elf64::{inspect_elf64, EM_RISCV, ET_DYN, ET_REL, PAGE_ALIGN_16K};

    #[test]
    fn compile_rv64gc_and_rvv_to_16k_pie_so_and_obj() {
        let src = r#"
module rv64_demo;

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

fn rvv_fma(a: f32, b: f32) -> f32 effect(pure) {
    let va: v8f32 = simd::broadcast(a);
    let vb: v8f32 = simd::broadcast(b);
    let vc: v8f32 = simd::fma(va, vb, va);
    return simd::hsum(vc);
}

fn main() -> u64 effect(pure) {
    let f10: u64 = fib(10u64);
    let r: f32 = rvv_fma(2.0f32, 3.0f32);
    if f10 == 55u64 && r > 30.0f32 {
        return 0u64;
    }
    return 1u64;
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let mut heap = EvalHeap::default();
        assert_eq!(eval_fn(&mir, "fib", &[Val::Int(10)], &mut heap).unwrap(), Val::Int(55));
        assert_eq!(eval_fn(&mir, "main", &[], &mut heap).unwrap(), Val::Int(0));

        let compiled = compile_rsn_source_rv64(src, "rv64_demo.rsn", OptLevel::O2).unwrap();
        assert!(compiled.funcs.iter().any(|f| f.name == "rvv_fma" && f.used_rvv));

        let pie = compiled.to_elf64_pie().unwrap();
        let sum = inspect_elf64(&pie).unwrap();
        assert_eq!(sum.e_type, ET_DYN);
        assert_eq!(sum.e_machine, EM_RISCV);
        assert!(sum.is_pie);
        assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
        assert!(sum.has_relro && sum.has_relr && sum.has_tls && sum.has_debug_line);

        let so = compiled.to_elf64_so("librv64_demo.so").unwrap();
        assert_eq!(inspect_elf64(&so).unwrap().e_type, ET_DYN);

        let obj = compiled.to_elf64_rel().unwrap();
        let obj_sum = inspect_elf64(&obj).unwrap();
        assert_eq!(obj_sum.e_type, ET_REL);
        assert_eq!(obj_sum.e_machine, EM_RISCV);
    }

    #[test]
    fn rv64_regalloc_spills_cleanly_under_pressure() {
        let mut src = String::from("module rv_spill;\nfn heavy(x: u64) -> u64 effect(pure) {\n");
        for i in 0..30 {
            src.push_str(&format!("  let v{}: u64 = x +% {}u64;\n", i, i + 1));
        }
        src.push_str("  let mut acc: u64 = 0u64;\n");
        for i in 0..30 {
            src.push_str(&format!("  acc = acc +% v{};\n", i));
        }
        src.push_str("  return acc;\n}\n");
        let compiled = compile_rsn_source_rv64(&src, "rv_spill.rsn", OptLevel::O0).unwrap();
        assert!(compiled.funcs[0].spilled_vregs > 0);
    }

    #[test]
    fn rv64_isa_coverage_pie_valid() {
        let pie = build_rv64_isa_coverage_pie().unwrap();
        let sum = inspect_elf64(&pie).unwrap();
        assert_eq!(sum.e_machine, EM_RISCV);
        assert_eq!(sum.e_type, ET_DYN);
        assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
    }
}
