// SPDX-License-Identifier: Apache-2.0
//! Raisin Ring-0 Always-On Static Prover, Mid-End Optimizer, and SHA-256 Incremental Cache.

pub mod cache;
pub mod opt;
pub mod prover;

pub use cache::{sha256, sha256_hex, IncrementalCache};
pub use opt::{optimize_module, OptLevel, OptStats};
pub use prover::{prove_module, Interval, ProofEnv, ProofSummary};

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::*;

    #[test]
    fn proves_table_bounds_and_alignment() {
        let src = r#"
module t;
struct P { x: f32, y: f32 }
fn adv(n: u64, p: inout Table<P>) -> void
    effect(pure)
    requires(p.len >= n)
{
    for i in 0..n {
        p[i].x = p[i].x + 1.0f32;
    }
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        let sum = prove_module(&mut mir).unwrap();
        assert_eq!(sum.total_mem_ops, 2);
        assert_eq!(sum.static_proven_ops, 2);
        assert_eq!(sum.unproven_ops, 0);
        // i steps by 1 (4 bytes) so NOT 64B aligned -> must emit Unaligned (vmovups, 63a #4)!
        assert_eq!(sum.aligned64_ops, 0);
    }

    #[test]
    fn rejects_arena_use_after_reset_63a_2() {
        let src = r#"
module uaf;
fn h(a: inout Arena) -> MutSlice<u32>@a effect(pure) {
    return a.alloc_slice::<u32>(4);
}
fn bad(a: inout Arena) -> u32 effect(pure) {
    let s = h(a);
    a.reset();
    return s[0];
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        let errs = prove_module(&mut mir).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_ARENA_USE_AFTER_RESET"), "got: {:?}", errs);
    }

    #[test]
    fn rejects_unchecked_extern_alias_63a_1() {
        let src = r#"
module alias_bad;
extern "C" fn get() -> MutSlice<u32> effect(mem);
fn f(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void
    effect(pure)
    requires(a.len >= 1)
    requires(b.len >= 1)
{
    a[0] = 1u32;
    b[0] = 2u32;
}
fn caller() -> void effect(mem) {
    let x = get();
    let y = get();
    f(x, y);
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        let errs = prove_module(&mut mir).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_ALIAS_EXTERN_UNCHECKED"), "got: {:?}", errs);
    }

    #[test]
    fn allows_extern_alias_after_disjoint_check() {
        let src = r#"
module alias_ok;
extern "C" fn get() -> MutSlice<u32> effect(mem);
fn f(a: inout MutSlice<u32>, b: inout MutSlice<u32>) -> void
    effect(pure)
    requires(a.len >= 1)
    requires(b.len >= 1)
{
    a[0] = 1u32;
    b[0] = 2u32;
}
fn caller() -> void effect(mem) {
    let x = get();
    let y = get();
    if x.len >= 1 {
        if y.len >= 1 {
            disjoint_check(x, y);
            f(x, y);
        }
    }
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        assert!(prove_module(&mut mir).is_ok());
    }

    #[test]
    fn strength_reduction_preserves_ref_eval() {
        let src = r#"
module opt_test;
fn calc(x: u32) -> u32 effect(pure) {
    let a = x *% 8u32;
    let b = a / 4u32;
    let c = b % 16u32;
    return c +% (x ^ x);
}
"#;
        let mut pre = compile_to_mir(src).unwrap();
        prove_module(&mut pre).unwrap();
        let mut post = pre.clone();
        let st = optimize_module(&mut post, OptLevel::O3);
        assert!(st.strength_reduced >= 3);
        let mut h1 = EvalHeap::default();
        let mut h2 = EvalHeap::default();
        for x in [0u32, 1, 7, 19, 1023, 0xFFFF_FFFF] {
            let v1 = eval_fn(&pre, "calc", &[Val::Int(x as u64)], &mut h1).unwrap();
            let v2 = eval_fn(&post, "calc", &[Val::Int(x as u64)], &mut h2).unwrap();
            assert_eq!(v1, v2, "mismatch at x={}", x);
        }
    }

    #[test]
    fn sha256_known_vector() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
