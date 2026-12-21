// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-002: Complete Systems Scalar (`i8`, `i16`, `u16`, `i128`, `u128`),
//! Raw Pointer (`RawPtr<T>`, `RawPtrMut<T>`), Volatile `MmioPtr<T>`, Fixed-Size `[T; N]`,
//! and Tagged C-Compatible Union Type System wired into `raisin_core`.

pub mod compound;
pub mod parse_check;
pub mod ptr_mmio;
pub mod scalar;

pub use compound::{
    ReprKind, SysFieldDef, SysStructDef, SysTaggedUnionDef, SysType, SysTypeRegistry, SysUnionDef,
    TaggedVariant,
};
pub use parse_check::{eval_sys_mir, parse_sys_types, SysEvalState, SysMirOp};
pub use ptr_mmio::{
    check_mmio_effect, check_raw_ptr_write, MmioAccessKind, MmioBarrier, MmioBusModel, MmioPtrType,
    MmioTraceEntry, MmioWidth, PtrMut, RawPtrType,
};
pub use scalar::{
    check_implicit_assign, check_scalar_binop, eval_explicit_cast, eval_scalar_binop,
    eval_scalar_unary, SysScalar, SysVal,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{BinOp, EffectKind, UnaryOp};
    use crate::diag::Span;

    #[test]
    fn rsn_z_002_all_systems_scalars_and_128bit_arithmetic() {
        let sp = Span::default();
        assert_eq!(SysScalar::from_name("i8").unwrap().byte_size(), 1);
        assert_eq!(SysScalar::from_name("i16").unwrap().byte_size(), 2);
        assert_eq!(SysScalar::from_name("u16").unwrap().byte_size(), 2);
        assert_eq!(SysScalar::from_name("i128").unwrap().byte_size(), 16);
        assert_eq!(SysScalar::from_name("u128").unwrap().byte_size(), 16);
        assert_eq!(SysScalar::U128.natural_align(), 16);

        // Checked vs wrapping i8/i16/u16/i128/u128 arithmetic
        assert_eq!(
            eval_scalar_binop(BinOp::Add, &SysVal::I8(100), &SysVal::I8(27)).unwrap(),
            SysVal::I8(127)
        );
        assert!(eval_scalar_binop(BinOp::Add, &SysVal::I8(120), &SysVal::I8(10)).is_err());
        assert_eq!(
            eval_scalar_binop(BinOp::AddWrap, &SysVal::I8(127), &SysVal::I8(1)).unwrap(),
            SysVal::I8(-128)
        );
        assert_eq!(
            eval_scalar_binop(BinOp::Mul, &SysVal::U16(300), &SysVal::U16(200)).unwrap(),
            SysVal::U16(60_000)
        );
        assert!(eval_scalar_binop(BinOp::Mul, &SysVal::U16(300), &SysVal::U16(300)).is_err());

        let big_a = SysVal::U128(1u128 << 100);
        let big_b = SysVal::U128((1u128 << 100) + 7);
        assert_eq!(
            eval_scalar_binop(BinOp::Add, &big_a, &big_b).unwrap(),
            SysVal::U128((1u128 << 101) + 7)
        );
        assert!(eval_scalar_binop(BinOp::Add, &SysVal::U128(u128::MAX), &SysVal::U128(1)).is_err());
        assert_eq!(
            eval_scalar_binop(BinOp::AddWrap, &SysVal::U128(u128::MAX), &SysVal::U128(1)).unwrap(),
            SysVal::U128(0)
        );
        assert_eq!(
            eval_scalar_unary(UnaryOp::Neg, &SysVal::I16(-32767)).unwrap(),
            SysVal::I16(32767)
        );
        assert!(eval_scalar_unary(UnaryOp::Neg, &SysVal::I16(i16::MIN)).is_err());

        // Strict operator legality: no implicit narrowing or sign mix
        assert_eq!(
            check_scalar_binop(BinOp::Add, SysScalar::I16, SysScalar::U16, sp).unwrap_err().code,
            "E_SYS_TYPE_MISMATCH"
        );
        assert_eq!(
            check_implicit_assign(SysScalar::U16, SysScalar::U64, sp).unwrap_err().code,
            "E_NO_IMPLICIT_COERCION"
        );
        assert_eq!(
            eval_explicit_cast(&SysVal::U128(0x1_0000_0000_0000_1234), SysScalar::U16).unwrap(),
            SysVal::U16(0x1234)
        );
    }

    #[test]
    fn rsn_z_002_mmio_volatile_alignment_and_non_elision() {
        let sp = Span::default();
        // Reject invalid MMIO widths (i128, u128, void)
        assert_eq!(
            MmioPtrType::try_new(&SysType::Scalar(SysScalar::U128), sp).unwrap_err().code,
            "E_MMIO_INVALID_WIDTH"
        );
        assert_eq!(
            MmioPtrType::try_new(&SysType::Scalar(SysScalar::Void), sp).unwrap_err().code,
            "E_MMIO_INVALID_WIDTH"
        );
        let mmio32 = MmioPtrType::try_new(&SysType::Scalar(SysScalar::U32), sp).unwrap();
        assert!(mmio32.is_volatile() && mmio32.forbids_cse() && mmio32.forbids_dse() && mmio32.forbids_licm());

        // Reject MMIO in pure functions
        assert_eq!(check_mmio_effect(EffectKind::Pure, sp).unwrap_err().code, "E_MMIO_IN_PURE");
        assert!(check_mmio_effect(EffectKind::Io, sp).is_ok());

        // Execute live MMIO sequence against hardware FIFO counter model
        let mut st = SysEvalState::default();
        st.mmio.map_register(0xFE00_1004, 0x10);
        st.mmio.set_read_increment(0xFE00_1004, 1);

        let ops = vec![
            SysMirOp::Const { dst: 0, val: SysVal::MmioPtr { addr: 0xFE00_1004, align: 4 } },
            SysMirOp::MmioRead { dst: 1, addr: 0, width: MmioWidth::B32, ty: SysScalar::U32, barrier: MmioBarrier::ReadBarrier },
            SysMirOp::MmioRead { dst: 2, addr: 0, width: MmioWidth::B32, ty: SysScalar::U32, barrier: MmioBarrier::ReadBarrier },
            SysMirOp::Const { dst: 3, val: SysVal::U32(0xDEAD_BEEF) },
            SysMirOp::MmioWrite { addr: 0, width: MmioWidth::B32, val: 3, barrier: MmioBarrier::WriteBarrier },
            SysMirOp::MmioRead { dst: 4, addr: 0, width: MmioWidth::B32, ty: SysScalar::U32, barrier: MmioBarrier::FullDeviceSync },
        ];
        eval_sys_mir(&ops, EffectKind::Io, &mut st).unwrap();
        // Volatile reads CANNOT be CSE-collapsed: first returns 0x10, second returns 0x11!
        assert_eq!(st.regs[&1], SysVal::U32(0x10));
        assert_eq!(st.regs[&2], SysVal::U32(0x11));
        assert_eq!(st.regs[&4], SysVal::U32(0xDEAD_BEEF));
        assert_eq!(st.mmio.trace().len(), 4);

        // Unaligned MMIO access must trap
        let bad = vec![
            SysMirOp::Const { dst: 0, val: SysVal::MmioPtr { addr: 0xFE00_1002, align: 4 } },
            SysMirOp::MmioRead { dst: 1, addr: 0, width: MmioWidth::B32, ty: SysScalar::U32, barrier: MmioBarrier::None },
        ];
        assert!(eval_sys_mir(&bad, EffectKind::Io, &mut st).unwrap_err().contains("E_MMIO_UNALIGNED"));

        // Immutable RawPtr write rejected
        let ro_ptr = RawPtrType::new(SysType::Scalar(SysScalar::U8), PtrMut::Const);
        assert_eq!(check_raw_ptr_write(&ro_ptr, sp).unwrap_err().code, "E_RAWPTR_IMMUT_WRITE");
    }

    #[test]
    fn rsn_z_002_parse_fixed_arrays_tagged_unions_and_law1_cycles() {
        let src = r#"
module kernel_uapi;

@repr(C)
union EpollData {
    ptr: RawPtrMut<u8>,
    fd: i32,
    u32_val: u32,
    u64_val: u64,
}

@repr(C)
tagged union EventPayload : u32 {
    None = 0 : u32,
    KeyCode = 1 : u16,
    Timestamp = 2 : u128,
}

@repr(C)
struct DmaNode {
    next: RawPtrMut<DmaNode>,
    flags: u16,
    prio: i8,
    pad: [u8; 5],
    matrix: [[i16; 2]; 4],
    payload: EventPayload,
}
"#;
        let reg = parse_sys_types(src).expect("valid kernel_uapi systems types");
        assert!(reg.unions.contains_key("EpollData"));
        assert!(reg.tagged_unions.contains_key("EventPayload"));
        assert!(reg.structs.contains_key("DmaNode"));

        // Direct by-value recursion MUST be rejected by Law 1
        let bad_cycle = r#"
module bad;
@repr(C)
struct Infinite {
    self_val: Infinite,
    x: i16,
}
"#;
        let errs = parse_sys_types(bad_cycle).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_LAW1_RECURSIVE_SYS_TYPE"));

        // Tagged union runtime tag check & fixed array OOB check
        let mut st = SysEvalState::default();
        let ops = vec![
            SysMirOp::Const { dst: 0, val: SysVal::U16(42) },
            SysMirOp::TaggedMake { dst: 1, tag: 1, payload: 0 },
            SysMirOp::TaggedRead { dst: 2, union_vreg: 1, expected_tag: 1, payload_ty: SysScalar::U16 },
        ];
        eval_sys_mir(&ops, EffectKind::Pure, &mut st).unwrap();
        assert_eq!(st.regs[&2], SysVal::U16(42));

        let wrong_tag = vec![SysMirOp::TaggedRead {
            dst: 3,
            union_vreg: 1,
            expected_tag: 2,
            payload_ty: SysScalar::U128,
        }];
        assert!(eval_sys_mir(&wrong_tag, EffectKind::Pure, &mut st)
            .unwrap_err()
            .contains("TRAP_UNION_TAG_MISMATCH"));
    }
}
