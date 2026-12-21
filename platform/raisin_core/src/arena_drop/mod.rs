// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-005: Lexical `ArenaScope` Deterministic `SYS_munmap` Epilogue Lowering,
//! Region Escape Analysis, 3-ISA Epilogue Machine-Code Emitters, `StaticArena<N>`,
//! and Live Linux 100,000-Iteration `/proc/self/maps` VMA Conservation Verifier.

pub mod epilogue_asm;
pub mod scope_ir;
pub mod vma_soak;

pub use epilogue_asm::{
    emit_aarch64_munmap_epilogue, emit_munmap_epilogue_bytes, emit_rv64_munmap_epilogue,
    emit_x86_64_munmap_epilogue,
};
pub use scope_ir::{
    arena_mapped_len, plan_arena_drops, ArenaDropOp, ArenaDropPlan, ArenaDropSite, DropPointKind,
    StaticArena, TrackedArena, ARENA_HDR_BYTES, ARENA_HDR_OFF_BASE, ARENA_HDR_OFF_CAP,
    ARENA_HDR_OFF_CURSOR, ARENA_HDR_OFF_MAPPED_LEN,
};
pub use vma_soak::{
    count_proc_self_vmas, proc_maps_contains_addr, run_vma_conservation_soak,
    verify_vma_detector_is_live, LiveArenaScope, VmaSoakReport,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi_layout::target_abi::TargetAbi;
    use crate::compile_to_mir;
    use crate::mir::{MirBlock, MirFn, MirInst, MirTerm, MirType, PrimType, Provenance};

    #[test]
    fn rsn_z_005_lexical_arena_drop_plan_and_escape_rejection() {
        let ok_src = r#"
module arena_ok;
fn worker(n: u64) -> u64 effect(pure) {
    let mut sum: u64 = 0u64;
    arena ws(4096u64) {
        let s = ws.alloc_slice::<u64>(n);
        for i in 0..n {
            s[i] = i;
            sum = sum +% s[i];
        }
    }
    return sum;
}
"#;
        let mir = compile_to_mir(ok_src).expect("compile arena_ok");
        let func = mir.funcs.iter().find(|f| f.name == "worker").unwrap();
        for target in TargetAbi::ALL {
            let plan = plan_arena_drops(func, target).expect("valid arena drop plan");
            assert_eq!(plan.arenas.len(), 1);
            assert!(plan.total_drop_ops() >= 1);
            plan.verify_complete_coverage().expect("100% arena coverage");
            let epilogue = emit_munmap_epilogue_bytes(target, plan.arenas[0].hdr_slot_offset)
                .expect("emit epilogue");
            assert!(!epilogue.is_empty());
        }

        let x86_code = emit_x86_64_munmap_epilogue(-32);
        assert!(x86_code.windows(2).any(|w| w == [0x0F, 0x05]));
        assert!(x86_code.windows(2).any(|w| w == [0x0F, 0x0B]));
        let a64 = emit_aarch64_munmap_epilogue(-32).unwrap();
        assert!(a64.contains(&0xD400_0001));
        assert!(a64.contains(&(0xD280_0000 | (215 << 5) | 8)));
        let rv64 = emit_rv64_munmap_epilogue(-32).unwrap();
        assert!(rv64.contains(&0x0000_0073));
        assert!(rv64.contains(&((215u32 << 20) | (17 << 7) | 0x13)));

        let mut bad_fn = func.clone();
        bad_fn.name = "leak_slice".to_string();
        bad_fn.vreg_types = vec![
            MirType::Prim(PrimType::U64),
            MirType::Arena(Some("local_ws".to_string())),
            MirType::MutSlice {
                elem: PrimType::U64,
                region: Some("local_ws".to_string()),
                prov: Provenance::Owned(1),
            },
        ];
        bad_fn.blocks = vec![MirBlock {
            id: 0,
            insts: vec![
                MirInst::ConstInt { dst: 0, ty: PrimType::U64, val: 4096 },
                MirInst::ArenaInit {
                    dst: 1,
                    cap_bytes: 0,
                    region_name: "local_ws".to_string(),
                },
                MirInst::ArenaAllocSlice {
                    dst: 2,
                    arena: 1,
                    elem: PrimType::U64,
                    len: 0,
                    region_name: "local_ws".to_string(),
                },
            ],
            term: MirTerm::Return(Some(2)),
        }];
        let errs = plan_arena_drops(&bad_fn, TargetAbi::X86_64SysV).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_ARENA_SCOPE_ESCAPE"));

        let mut loop_fn: MirFn = func.clone();
        loop_fn.name = "loop_arena".to_string();
        loop_fn.vreg_types = vec![
            MirType::Prim(PrimType::U64),
            MirType::Arena(Some("iter_ws".to_string())),
            MirType::Prim(PrimType::Bool),
        ];
        loop_fn.blocks = vec![
            MirBlock {
                id: 0,
                insts: vec![MirInst::ConstInt { dst: 0, ty: PrimType::U64, val: 4096 }],
                term: MirTerm::Goto(1),
            },
            MirBlock {
                id: 1,
                insts: vec![
                    MirInst::ArenaInit {
                        dst: 1,
                        cap_bytes: 0,
                        region_name: "iter_ws".to_string(),
                    },
                    MirInst::ConstBool { dst: 2, val: false },
                ],
                term: MirTerm::Branch { cond: 2, then_bb: 1, else_bb: 2 },
            },
            MirBlock {
                id: 2,
                insts: Vec::new(),
                term: MirTerm::Return(None),
            },
        ];
        let lplan = plan_arena_drops(&loop_fn, TargetAbi::AArch64Aapcs64).unwrap();
        assert!(lplan.arenas[0].is_loop_local);
        assert!(lplan
            .drop_sites
            .iter()
            .any(|s| matches!(s.kind, DropPointKind::LoopBackEdge { target_header: 1 })));
    }

    #[test]
    fn rsn_z_005_static_arena_zero_syscall() {
        let mut sa = StaticArena::<256>::new();
        assert_eq!(sa.capacity(), 256);
        let a = sa.alloc_aligned(13, 1).unwrap();
        a.fill(0xAA);
        let b = sa.alloc_aligned(64, 64).unwrap();
        assert_eq!(b.as_ptr() as usize % 64, 0);
        b.fill(0x55);
        assert!(sa.alloc_aligned(200, 8).is_none());
        sa.reset();
        assert_eq!(sa.used(), 0);
        assert!(sa.alloc_aligned(256, 64).is_some());
    }

    #[test]
    fn rsn_z_005_live_linux_100k_vma_conservation_soak() {
        assert_eq!(arena_mapped_len(0, 4096), 4096);
        assert_eq!(arena_mapped_len(1, 4096), 4096);
        assert_eq!(arena_mapped_len(4096, 4096), 4096);
        assert_eq!(arena_mapped_len(4097, 4096), 8192);

        let report = run_vma_conservation_soak(100_000).expect("100K VMA soak PASS");
        assert_eq!(report.iterations, 100_000);
        assert_eq!(report.vma_delta, 0);
        assert!(report.total_bytes_mapped_and_unmapped > 1_000_000_000);
        eprintln!(
            "[RSN-Z-005 SOAK] 100,000 mmap/munmap iters in {:.1} ms | VMAs {}->{} (delta={}) | {:.2} GiB cycled",
            report.elapsed_ms,
            report.vmas_before,
            report.vmas_after,
            report.vma_delta,
            report.total_bytes_mapped_and_unmapped as f64 / (1024.0 * 1024.0 * 1024.0)
        );
    }
}
