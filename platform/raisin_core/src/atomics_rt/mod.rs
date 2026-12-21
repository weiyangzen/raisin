// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-004: 3-ISA Hardware Atomics (`SeqCst`/`AcqRel` + Linux `SYS_futex`) and
//! Static `@realtime` Zero-Alloc / Zero-Blocking Callgraph Prover.

pub mod atomics_isa;
pub mod realtime_prover;

pub use atomics_isa::{
    encode_aarch64_lse_atomic64, encode_atomic64_bytes, encode_rv64a_atomic64,
    encode_x86_64_atomic64, raw_sys_futex, run_live_atomics_and_futex_stress, AtomicOrdering,
    AtomicRmwOp, FUTEX_WAIT_PRIVATE, FUTEX_WAKE_PRIVATE,
};
pub use realtime_prover::{
    is_blocking_os_op, prove_realtime_module, RealtimeProofReport, RealtimeViolation,
    RealtimeViolationKind,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi_layout::target_abi::TargetAbi;
    use crate::compile_to_mir;
    use std::collections::BTreeSet;

    #[test]
    fn rsn_z_004_3isa_hardware_atomic_encodings_and_ordering_guards() {
        // Invalid orderings MUST be rejected
        assert!(encode_x86_64_atomic64(AtomicRmwOp::Load, AtomicOrdering::Release).is_err());
        assert!(encode_aarch64_lse_atomic64(AtomicRmwOp::Store, AtomicOrdering::Acquire).is_err());
        assert!(encode_rv64a_atomic64(AtomicRmwOp::Fence, AtomicOrdering::Relaxed).is_err());

        // Verify exact machine code signatures across all 3 ISAs
        let x86_cas = encode_x86_64_atomic64(AtomicRmwOp::Cas, AtomicOrdering::SeqCst).unwrap();
        assert_eq!(x86_cas, vec![0xF0, 0x48, 0x0F, 0xB1, 0x37]); // lock cmpxchg [rdi], rsi
        let x86_add = encode_x86_64_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::AcqRel).unwrap();
        assert!(x86_add.windows(4).any(|w| w == [0xF0, 0x48, 0x0F, 0xC1])); // lock xadd
        assert_eq!(
            encode_x86_64_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst).unwrap(),
            vec![0x0F, 0xAE, 0xF0] // mfence
        );

        let a64_add = encode_aarch64_lse_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::AcqRel).unwrap();
        assert_eq!(a64_add[0] & 0xFFE0_FC00, 0xF8E0_0000); // LDADDAL
        assert_eq!(
            encode_aarch64_lse_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst).unwrap(),
            vec![0xD503_3BBF] // dmb ish
        );

        let rv_add = encode_rv64a_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::AcqRel).unwrap();
        assert_eq!(rv_add[0] & 0x7F, 0x2F); // AMO opcode
        assert_eq!((rv_add[0] >> 25) & 0b11, 0b11); // aq=1, rl=1

        for target in TargetAbi::ALL {
            for op in [
                AtomicRmwOp::Load,
                AtomicRmwOp::Store,
                AtomicRmwOp::Swap,
                AtomicRmwOp::Cas,
                AtomicRmwOp::FetchAdd,
                AtomicRmwOp::FetchSub,
                AtomicRmwOp::FetchAnd,
                AtomicRmwOp::FetchOr,
                AtomicRmwOp::FetchXor,
                AtomicRmwOp::Fence,
            ] {
                let bytes = encode_atomic64_bytes(target, op, AtomicOrdering::SeqCst).unwrap();
                assert!(!bytes.is_empty());
            }
        }
    }

    #[test]
    fn rsn_z_004_live_4thread_atomics_and_linux_sys_futex() {
        let (total_ops, _wakes) =
            run_live_atomics_and_futex_stress(25_000).expect("live atomics + SYS_futex PASS");
        assert_eq!(total_ops, 100_000);
    }

    #[test]
    fn rsn_z_004_realtime_static_zero_alloc_callgraph_prover() {
        let good_src = r#"
module dsp_rt;
fn biquad_step(x: f32, gain: f32) -> f32 effect(pure) {
    return x * gain;
}
fn audio_cb(buf: inout MutSlice<f32>, n: u64, gain: f32) -> f32
    effect(pure)
    requires(buf.len >= n)
{
    let mut acc: f32 = 0.0f32;
    for i in 0..n {
        let y = biquad_step(buf[i], gain);
        buf[i] = y;
        acc = acc + y;
    }
    return acc;
}
"#;
        let mir_good = compile_to_mir(good_src).expect("compile dsp_rt");
        let report = prove_realtime_module(&mir_good, &["audio_cb"], &BTreeSet::new())
            .expect("audio_cb certified @realtime zero-alloc");
        assert_eq!(report.reachable_checked, 2);
        assert_eq!(report.max_call_depth, 2);

        // Transitive dynamic ArenaInit inside helper MUST be statically rejected!
        let bad_alloc = r#"
module dsp_bad;
fn helper_alloc() -> u64 effect(pure) {
    let mut r: u64 = 0u64;
    arena tmp(4096u64) {
        let s = tmp.alloc_slice::<u64>(4u64);
        s[0] = 7u64;
        r = s[0];
    }
    return r;
}
fn audio_cb() -> u64 effect(pure) {
    return helper_alloc();
}
"#;
        let mir_bad = compile_to_mir(bad_alloc).expect("compile dsp_bad");
        let errs = prove_realtime_module(&mir_bad, &["audio_cb"], &BTreeSet::new()).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_REALTIME_ALLOC_VIOLATION"));
        assert!(errs.iter().any(|d| d.message.contains("audio_cb -> helper_alloc")));

        // Transitive IO / uncertified extern call MUST be statically rejected!
        let bad_io = r#"
module dsp_bad_io;
extern "C" fn malloc_raw(sz: u64) -> u64 effect(mem);
fn audio_cb() -> u64 effect(mem) {
    return malloc_raw(64u64);
}
"#;
        let mir_io = compile_to_mir(bad_io).expect("compile dsp_bad_io");
        let errs_io = prove_realtime_module(&mir_io, &["audio_cb"], &BTreeSet::new()).unwrap_err();
        assert!(errs_io.iter().any(|d| d.code == "E_REALTIME_UNCERTIFIED_EXTERN"));
    }
}
