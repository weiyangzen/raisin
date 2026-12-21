// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-003: Exact `@repr(C)`, `@repr(packed)`, `@repr(align(N))`, `[T; N]`, and C-Union
//! ABI Layout Engine (`sizeof`/`alignof`/`offsetof`) & `RaisinTT` Tactics across
//! x86-64 SysV, AArch64 AAPCS64, and RISC-V 64 psABI.

pub mod engine;
pub mod tactics;
pub mod target_abi;
pub mod uapi_catalog;

pub use engine::{align_up, AbiLayoutEngine, FieldLayout, LoweredFieldAccess, TypeLayout};
pub use tactics::{
    prove_alignof, prove_offsetof, prove_sizeof, LayoutObligation, LayoutProofCert, LayoutProofStep,
};
pub use target_abi::{classify_aggregate_pass, AbiPassClass, TargetAbi};
pub use uapi_catalog::{
    build_linux_uapi_registry, cross_check_real_gcc_uapi, probe_real_gcc_uapi, UapiParitySummary,
    LINUX_UAPI_RSN_SRC, UAPI_SPECS,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types_sys::parse_sys_types;

    #[test]
    fn rsn_z_003_repr_c_packed_align_arrays_and_tagged_unions() {
        let src = r#"
module layout_cases;

@repr(C)
struct MixedC {
    a: u8,
    b: u32,
    c: u16,
    d: u64,
    e: u128,
}

@repr(packed)
struct PackedWire {
    tag: u8,
    len: u16,
    addr: u64,
    crc: u32,
}

@repr(packed(2))
struct Packed2 {
    a: u8,
    b: u32,
    c: u64,
}

@repr(align(64))
struct CacheLineRing {
    head: u64,
    tail: u64,
    slots: [u32; 4],
}

@repr(C)
tagged union MsgPacket : u16 {
    Ping = 1 : u32,
    Dma = 2 : u128,
}
"#;
        let reg = parse_sys_types(src).expect("parse layout_cases");
        for target in TargetAbi::ALL {
            let mut eng = AbiLayoutEngine::new(target, &reg);

            // MixedC: a@0(1), pad(3), b@4(4), c@8(2), pad(6), d@16(8), pad(8), e@32(16) -> size=48, align=16
            let mixed = eng.layout_of_named("MixedC").unwrap();
            assert_eq!((mixed.size, mixed.align), (48, 16));
            assert_eq!(eng.offsetof("MixedC", "a").unwrap(), 0);
            assert_eq!(eng.offsetof("MixedC", "b").unwrap(), 4);
            assert_eq!(eng.offsetof("MixedC", "c").unwrap(), 8);
            assert_eq!(eng.offsetof("MixedC", "d").unwrap(), 16);
            assert_eq!(eng.offsetof("MixedC", "e").unwrap(), 32);

            // PackedWire: 1 + 2 + 8 + 4 = 15, align 1, unaligned accesses flagged
            let pw = eng.layout_of_named("PackedWire").unwrap();
            assert_eq!((pw.size, pw.align), (15, 1));
            assert_eq!(eng.offsetof("PackedWire", "addr").unwrap(), 3);
            let plan = eng.lower_aggregate_plan("PackedWire").unwrap();
            assert!(plan.iter().find(|f| f.field_name == "addr").unwrap().requires_unaligned_access);
            assert_eq!(plan.iter().find(|f| f.field_name == "tag").unwrap().access_bytes, 1);

            // Packed2: a@0(1), pad(1), b@2(4), c@6(8) -> size=14, align=2
            let p2 = eng.layout_of_named("Packed2").unwrap();
            assert_eq!((p2.size, p2.align), (14, 2));
            assert_eq!(eng.offsetof("Packed2", "b").unwrap(), 2);
            assert_eq!(eng.offsetof("Packed2", "c").unwrap(), 6);

            // CacheLineRing: 8 + 8 + 16 = 32, padded to align 64 -> size=64, align=64
            let cl = eng.layout_of_named("CacheLineRing").unwrap();
            assert_eq!((cl.size, cl.align, cl.tail_padding), (64, 64, 32));

            // Tagged union MsgPacket: tag(u16)@0, pad(14), payload(u128)@16 -> size=32, align=16
            let mp = eng.layout_of_named("MsgPacket").unwrap();
            assert_eq!((mp.size, mp.align), (32, 16));
            assert_eq!(eng.offsetof("MsgPacket", "__tag").unwrap(), 0);
            assert_eq!(eng.offsetof("MsgPacket", "Dma").unwrap(), 16);
        }
    }

    #[test]
    fn rsn_z_003_epoll_target_divergence_and_nested_offsetof_path() {
        let reg = build_linux_uapi_registry().unwrap();

        // x86-64: epoll_event is packed (12 bytes, align 1, data@4)
        let mut x86 = AbiLayoutEngine::new(TargetAbi::X86_64SysV, &reg);
        assert_eq!((x86.sizeof("epoll_event").unwrap(), x86.alignof("epoll_event").unwrap()), (12, 1));
        assert_eq!(x86.offsetof("epoll_event", "data").unwrap(), 4);

        // AArch64 & RV64: epoll_event is natural C (16 bytes, align 8, data@8)
        for t in [TargetAbi::AArch64Aapcs64, TargetAbi::RiscV64PsAbi] {
            let mut eng = AbiLayoutEngine::new(t, &reg);
            assert_eq!((eng.sizeof("epoll_event").unwrap(), eng.alignof("epoll_event").unwrap()), (16, 8));
            assert_eq!(eng.offsetof("epoll_event", "data").unwrap(), 8);
        }

        // Nested field path: v4l2_buffer.timestamp.tv_usec = 24 + 8 = 32
        assert_eq!(x86.offsetof_path("v4l2_buffer", &["timestamp", "tv_usec"]).unwrap(), 32);
        // Nested field path: io_uring_params.sq_off.user_addr = 40 + 32 = 72
        assert_eq!(x86.offsetof_path("io_uring_params", &["sq_off", "user_addr"]).unwrap(), 72);

        // Proof cert negative test: tampering breaks verification
        let mut cert = prove_sizeof(&mut x86, "v4l2_buffer", 88).unwrap();
        assert!(cert.verify_cert().is_ok());
        cert.computed_size = 96;
        assert!(cert.verify_cert().is_err());
    }

    #[test]
    fn rsn_z_003_live_3arch_gcc_kernel_uapi_parity() {
        for target in TargetAbi::ALL {
            let summary = cross_check_real_gcc_uapi(target)
                .unwrap_or_else(|e| panic!("{} real GCC UAPI cross-check failed: {}", target.name(), e));
            assert_eq!(summary.structs_verified, 7);
            assert!(summary.fields_verified >= 40);
            assert!(summary.certs_verified >= 54);
        }
    }
}
