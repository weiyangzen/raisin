// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-008: Live-Range Splitting Register Allocator (fixing `regalloc.rs:255` specialized-loop
//! 100%-spill bailout), Portable 128-bit NEON/AVX2/RVV SIMD Intrinsics, `Table DisjointCheck` (`F25`)
//! Lowering, and Static-Dispatch Monomorphized Traits.

pub mod disjoint_traits;
pub mod regalloc_split;
pub mod ngp_tuner;
pub mod simd128;

pub use disjoint_traits::{
    lower_table_disjoint_checks, verify_table_columns_disjoint, DisjointColumnCheck,
    MonoTraitRegistry, TableColSpan, TraitDef, TraitImpl, TraitMethodSig,
};
pub use regalloc_split::{
    allocate_with_live_range_splitting, build_intervals_from_mir, target_gpr_pool, AllocLoc,
    ClobberHole, LiveInterval, PhysReg, SplitMove, SplitRegAllocResult, SplitSegment,
};
pub use ngp_tuner::{allocate_with_tuned_cost, plan_and_emit_autovec, AutoVecReport, RegAllocCostModel, SpillXRayReport};
pub use simd128::{encode_simd128_insn, eval_simd128, Simd128Kind, Simd128Op, Vec128};

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::abi_layout::TargetAbi;
    use raisin_core::compile_to_mir;
    use raisin_core::diag::Span;
    use std::collections::{BTreeMap, BTreeSet};

    #[test]
    fn rsn_z_008_zero_bailout_spill_on_specialized_loop_and_splitting() {
        // Build a function with a specialized vector/CRC loop AND 4 loop-carried live VRegs
        let intervals = vec![
            LiveInterval { vreg: 0, start: 0, end: 40, weight: 200 },
            LiveInterval { vreg: 1, start: 0, end: 40, weight: 180 },
            LiveInterval { vreg: 2, start: 2, end: 38, weight: 150 },
            LiveInterval { vreg: 3, start: 4, end: 36, weight: 120 },
            // Two short-lived temporaries strictly outside the clobber hole
            LiveInterval { vreg: 4, start: 0, end: 6, weight: 10 },
            LiveInterval { vreg: 5, start: 32, end: 40, weight: 10 },
        ];
        let holes = vec![ClobberHole {
            start: 10,
            end: 28,
            is_specialized_loop: true,
        }];

        for target in TargetAbi::ALL {
            let res = allocate_with_live_range_splitting(target, &intervals, &holes);
            // Legacy `regalloc.rs:255` bailed out and spilled 6/6 (100%)!
            assert_eq!(res.legacy_bailout_spilled, 6);
            // New live-range-splitting allocator achieves 0/6 (0% spills!) across ALL 3 ISAs!
            assert_eq!(res.spilled_vregs, 0, "expected 0 spills on {}", target.name());
            res.verify_soundness(&holes).expect("allocation soundness");
        }

        // High-pressure test on x86-64 (8 long intervals crossing specialized loop > 5 callee-saved regs):
        // triggers precise live-range splitting around the clobber hole instead of global bailout!
        let mut pressure = Vec::new();
        for v in 0..8u32 {
            pressure.push(LiveInterval {
                vreg: v,
                start: 0,
                end: 40,
                weight: 100 - (v as u64) * 10,
            });
        }
        let res_hi = allocate_with_live_range_splitting(TargetAbi::X86_64SysV, &pressure, &holes);
        assert_eq!(res_hi.legacy_bailout_spilled, 8);
        assert!(res_hi.spilled_vregs < 8); // Top 5 stay pinned in callee-saved regs with 0 spills!
        assert!(!res_hi.split_moves.is_empty());
        res_hi.verify_soundness(&holes).expect("high-pressure split soundness");

        // Also test directly over a compiled MIR function
        let src = r#"
module loop_test;
fn sum_loop(a: Slice<u64>, n: u64) -> u64 effect(pure) requires(a.len >= n) {
    let mut acc: u64 = 0u64;
    for i in 0..n {
        acc = acc +% a[i];
    }
    return acc;
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let mut spec_blocks = BTreeSet::new();
        if mir.funcs[0].blocks.len() > 1 {
            spec_blocks.insert(mir.funcs[0].blocks[1].id);
        }
        let (ivs, mh) = build_intervals_from_mir(&mir.funcs[0], &spec_blocks);
        let r = allocate_with_live_range_splitting(TargetAbi::AArch64Aapcs64, &ivs, &mh);
        assert_eq!(r.spilled_vregs, 0);
        r.verify_soundness(&mh).unwrap();
    }

    #[test]
    fn rsn_z_008_portable_128bit_simd_3isa_and_ref_eval() {
        let a = Vec128::from_f32x4([1.0, 2.0, 3.0, 4.0]);
        let b = Vec128::from_f32x4([10.0, 20.0, 30.0, 40.0]);
        let c = Vec128::from_f32x4([0.5, 0.5, 0.5, 0.5]);
        let fma = eval_simd128(Simd128Kind::V4F32, Simd128Op::Fma, a, b, Some(c)).unwrap();
        assert_eq!(fma.to_f32x4(), [10.5, 40.5, 90.5, 160.5]);

        let u1 = Vec128::from_u8x16([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 250]);
        let u2 = Vec128::from_u8x16([1, 9, 3, 1, 5, 1, 7, 1, 9, 1, 11, 1, 13, 1, 15, 10]);
        let eq = eval_simd128(Simd128Kind::V16U8, Simd128Op::CmpEq, u1, u2, None).unwrap();
        assert_eq!(eq.0[0], 0xFF);
        assert_eq!(eq.0[1], 0x00);
        let add_u8 = eval_simd128(Simd128Kind::V16U8, Simd128Op::Add, u1, u2, None).unwrap();
        assert_eq!(add_u8.0[15], 4); // wrapping 250 + 10 = 4

        for target in TargetAbi::ALL {
            for (kind, op) in [
                (Simd128Kind::V4F32, Simd128Op::Add),
                (Simd128Kind::V4F32, Simd128Op::Fma),
                (Simd128Kind::V16U8, Simd128Op::Add),
                (Simd128Kind::V16U8, Simd128Op::Min),
                (Simd128Kind::V16U8, Simd128Op::CmpEq),
                (Simd128Kind::V4I32, Simd128Op::Add),
            ] {
                let enc = encode_simd128_insn(target, kind, op).unwrap();
                assert!(!enc.is_empty());
            }
        }
    }

    #[test]
    fn rsn_z_008_table_disjoint_check_f25_and_monomorphized_traits() {
        let src = r#"
module soa;
struct Pixel { r: u8, g: u8, b: u8, a: u8 }
fn touch(t: inout Table<Pixel>) -> void effect(pure) {}
"#;
        let mir = compile_to_mir(src).unwrap();
        let lay = &mir.structs["Pixel"];
        let checks = lower_table_disjoint_checks(lay, lay);
        assert_eq!(checks.len(), 16); // 4x4 column pairs

        let cols_a = vec![
            TableColSpan { col_index: 0, base_addr: 0x1000, byte_len: 256 },
            TableColSpan { col_index: 1, base_addr: 0x2000, byte_len: 256 },
        ];
        let cols_b_ok = vec![
            TableColSpan { col_index: 0, base_addr: 0x3000, byte_len: 256 },
            TableColSpan { col_index: 1, base_addr: 0x4000, byte_len: 256 },
        ];
        let cols_b_alias = vec![
            TableColSpan { col_index: 0, base_addr: 0x1080, byte_len: 256 }, // overlaps col 0!
        ];
        assert!(verify_table_columns_disjoint(&cols_a, &cols_b_ok).is_ok());
        assert!(verify_table_columns_disjoint(&cols_a, &cols_b_alias)
            .unwrap_err()
            .contains("TRAP_TABLE_ALIAS"));

        // Static-dispatch monomorphized traits
        let mut reg = MonoTraitRegistry::new();
        let sp = Span::default();
        reg.define_trait(TraitDef {
            name: "HalTransport".into(),
            methods: vec![TraitMethodSig { name: "submit".into(), param_count: 2 }],
            span: sp,
        })
        .unwrap();
        let mut methods = BTreeMap::new();
        methods.insert("submit".into(), "zbus_ring_submit".into());
        reg.register_impl(TraitImpl {
            trait_name: "HalTransport".into(),
            target_type: "Vls2Ring".into(),
            implemented_methods: methods,
            span: sp,
        })
        .unwrap();
        let sym = reg
            .resolve_static_call("HalTransport", "Vls2Ring", "submit", sp)
            .unwrap();
        assert_eq!(sym, "_ZTHalTransport_for_Vls2Ring_submit__zbus_ring_submit");
        assert_eq!(
            reg.resolve_static_call("HalTransport", "UnknownRing", "submit", sp)
                .unwrap_err()
                .code,
            "E_TRAIT_UNIMPLEMENTED"
        );
    }
}
