// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raisin Ring-0 Always-On Static Prover, Mid-End Optimizer, and SHA-256 Incremental Cache.

pub mod cache;
pub mod opt;
pub mod prover;

pub use cache::{
    compiler_exe_fingerprint, compute_canonical_test_cone_hash, current_eval_config_bits, sha256,
    sha256_hex, IncrementalCache, TestConeSpec, TEST_CONE_SCHEMA_VER,
};
pub use opt::{
    optimize_module, optimize_module_with_config, prune_unreachable_funcs,
    prune_unreachable_funcs_mode, run_const_fold, run_copy_coalesce, run_copy_prop, run_dce,
    run_gvn, run_local_dse, run_strength_reduce, OptLevel, OptStats, PassConfig,
};
pub use prover::{
    compute_frozen_arena_exclusions, decide_dbm_edges, prove_module, DbmVerdict, FpInterval,
    Interval, ProofEnv, ProofSummary,
};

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
    fn sha256_known_vectors_multiblock_and_authenticated_cache() {
        // FIPS 180-4 vectors across 0B, single-block, 56B boundary, 64B, and multi-block!
        assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        // 56-byte exact padding-spill boundary (`abcdbcde...`)
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // 112-byte 2-block FIPS vector
        assert_eq!(
            sha256_hex(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );

        // P1-08: Authenticated cache rejects truncated & 1-bit tampered entries!
        let tmp = std::env::temp_dir().join(format!("raisin_cache_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let cache = IncrementalCache::open(&tmp);
        let key = sha256_hex(b"test-key-v33");
        let payload = b"ELF64_PAYLOAD_0123456789_VERIFIED";
        cache.put(&key, payload);
        assert_eq!(cache.get(&key).as_deref(), Some(&payload[..]));

        // Truncate to 8 bytes -> MUST return None (and evict)!
        let entry_path = tmp.join(format!("{}.bin", key));
        std::fs::write(&entry_path, &b"RSNCV33\0"[..]).unwrap();
        assert_eq!(cache.get(&key), None);
        assert!(!entry_path.exists());

        // 1-bit flip inside payload -> MUST return None!
        cache.put(&key, payload);
        let mut raw = std::fs::read(&entry_path).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 0x01;
        std::fs::write(&entry_path, &raw).unwrap();
        assert_eq!(cache.get(&key), None);
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn p0_01_prover_exports_may_alias_on_non_inout_slices() {
        let src = r#"
module overlap_alias;
fn cp(s: MutSlice<f32>, d: MutSlice<f32>) -> void
    effect(pure)
    requires(d.len >= s.len)
{
    for i in 0..s.len {
        d[i] = s[i];
    }
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        prove_module(&mut mir).unwrap();
        let mut saw_load = false;
        let mut saw_store = false;
        for bb in &mir.funcs[0].blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::Load { alias, .. } => { assert_eq!(*alias, AliasClass::MayAlias); saw_load = true; }
                    MirInst::Store { alias, .. } => { assert_eq!(*alias, AliasClass::MayAlias); saw_store = true; }
                    _ => {}
                }
            }
        }
        assert!(saw_load && saw_store);
    }

    #[test]
    fn p0_02_extern_and_internal_returned_arena_alias_defeats_uaf() {
        let src = r#"
module p0_02;
extern "C" fn identity(a: Arena) -> Arena effect(io);
fn resetprobe(a: inout Arena) -> u32 effect(io) {
    let b = identity(a);
    let s = a.alloc_slice::<u32>(1);
    s[0] = 1u32;
    b.reset();
    let t = a.alloc_slice::<u32>(1);
    t[0] = 123u32;
    return s[0];
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        let errs = prove_module(&mut mir).expect_err("extern identity returned arena reset MUST reject UAF!");
        assert!(errs.iter().any(|d| d.code == "E_ARENA_USE_AFTER_RESET"), "got {:?}", errs);

        // Positive twin (reads `t[0]` after reset instead of stale `s[0]`): MUST pass!
        let ok_src = src.replace("return s[0];", "return t[0];");
        let mut ok_mir = compile_to_mir(&ok_src).unwrap();
        assert!(prove_module(&mut ok_mir).is_ok());
    }

    #[test]
    fn p0_03_duplicate_inout_arena_without_reset_rejected() {
        // Exact P0-03 reproducer (ZERO resets!) + reversed param order + copied alias!
        for src in [
            r#"
module p0_03a;
fn f(a: inout Arena, b: Arena) -> u64 effect(pure) { return 1u64; }
fn g(a: inout Arena) -> u64 effect(pure) { return f(a, a); }
"#,
            r#"
module p0_03b;
fn f(b: Arena, a: inout Arena) -> u64 effect(pure) { return 1u64; }
fn g(a: inout Arena) -> u64 effect(pure) { let c = a; return f(c, a); }
"#,
        ] {
            let mut mir = compile_to_mir(src).unwrap();
            let errs = prove_module(&mut mir).expect_err("duplicate inout Arena without reset MUST reject");
            assert!(errs.iter().any(|d| d.code == "E_ALIAS_DUPLICATE_INOUT"), "got {:?}", errs);
        }
        // Positive twin: two distinct arenas `a` and `b` MUST pass!
        let ok_src = r#"
module p0_03_ok;
fn f(a: inout Arena, b: Arena) -> u64 effect(pure) { return 1u64; }
fn g(a: inout Arena, b: Arena) -> u64 effect(pure) { return f(a, b); }
"#;
        let mut mir = compile_to_mir(ok_src).unwrap();
        assert!(prove_module(&mut mir).is_ok());
    }

    #[test]
    fn p1_06_canonical_dbm_neg_cycle_vs_overflow_precedence() {
        let m: i128 = 1i128 << 100;
        let edges = vec![(0u32, 0u32, -1i128), (1u32, 0u32, 2 - m)];
        // Matches Lean `StateMachines.lean::dbmDecideQuery` 1:1 -> `UnknownOverflow`!
        assert_eq!(decide_dbm_edges(&edges, 0, 0, 0), DbmVerdict::UnknownOverflow);
        // Clean bounded negative cycle -> `Inconsistent`
        assert_eq!(decide_dbm_edges(&[(0, 0, -1), (1, 0, 5)], 0, 0, 0), DbmVerdict::Inconsistent);
    }

    #[test]
    fn p2_isolated_optimizer_passes_fire_and_preserve_semantics() {
        let src = r#"
module opt_iso;
fn f(x: u32) -> u32 effect(pure) {
    let dead: u32 = (10u32 +% 20u32) *% 2u32;
    let a: u32 = x *% 8u32;
    let b: u32 = a +% 0u32;
    let c: u32 = (3u32 +% 4u32) +% b;
    return c;
}
"#;
        let mut base = compile_to_mir(src).unwrap();
        prove_module(&mut base).unwrap();

        let mut m_cf = base.clone();
        let st_cf = run_const_fold(&mut m_cf);
        assert!(st_cf.const_folded >= 2 && st_cf.strength_reduced == 0 && st_cf.dce_removed == 0);

        let mut m_sr = base.clone();
        let st_sr = run_strength_reduce(&mut m_sr);
        assert!(st_sr.strength_reduced >= 2 && st_sr.const_folded == 0 && st_sr.dce_removed == 0);

        let mut m_cc = base.clone();
        let st_cc = run_copy_coalesce(&mut m_cc);
        assert!(st_cc.copies_propagated >= 1 && st_cc.dce_removed == 0);

        let mut m_dce = base.clone();
        let st_dce = run_dce(&mut m_dce);
        assert!(st_dce.dce_removed >= 1);

        let mut m_o2 = base.clone();
        let st_o2 = optimize_module(&mut m_o2, OptLevel::O2);
        let mut m_o3 = base.clone();
        let st_o3 = optimize_module(&mut m_o3, OptLevel::O3);
        assert_eq!(st_o2.vectorizable_loops, 0);
        assert_eq!(st_o3.vectorizable_loops, 0); // no loops here

        for x in [0u32, 1, 7, 1024, 0xFFFF_FFFF] {
            let mut h0 = EvalHeap::default();
            let v0 = eval_fn(&base, "f", &[Val::Int(x as u64)], &mut h0).unwrap();
            for (tag, cand) in [("cf", &m_cf), ("sr", &m_sr), ("cc", &m_cc), ("dce", &m_dce), ("o2", &m_o2), ("o3", &m_o3)] {
                let mut hc = EvalHeap::default();
                let vc = eval_fn(cand, "f", &[Val::Int(x as u64)], &mut hc).unwrap();
                assert_eq!(v0, vc, "pass {} diverged at x={}", tag, x);
            }
        }
    }

    #[test]
    fn v03_subslice_alias_aligned64_uaf_and_os_effect_soundness() {
        // 1. Overlapping sub-slices passed to (Slice, inout MutSlice) MUST fail with E_ALIAS_DUPLICATE_INOUT!
        let overlap_src = r#"
module sub_alias;
fn cp(src: Slice<u32>, dst: inout MutSlice<u32>) -> void effect(pure)
    requires(src.len >= 16)
    requires(dst.len >= 16)
{
    for i in 0..16u64 { dst[i] = src[i]; }
}
fn bad(s: inout MutSlice<u32>) -> void effect(pure) requires(s.len >= 32) {
    let a: Slice<u32> = s[0..16];
    let b: MutSlice<u32> = s[4..20];
    cp(a, b);
}
"#;
        let mut mir = compile_to_mir(overlap_src).unwrap();
        let errs = prove_module(&mut mir).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_ALIAS_DUPLICATE_INOUT"), "got {:?}", errs);

        // 2. Odd-offset sub-slice MUST clear Aligned64, while 64B-aligned offset (16 * 4 = 64) preserves it!
        let align_src = r#"
module sub_align;
fn check_align(a: inout Arena) -> f32 effect(pure) {
    let s: MutSlice<f32> = a.alloc_slice::<f32>(64u64);
    let odd: MutSlice<f32> = s[1..17];
    let aligned: MutSlice<f32> = s[16..32];
    let v1: v16f32 = simd::load(odd, 0u64);
    let v2: v16f32 = simd::load(aligned, 0u64);
    return simd::hsum(v1 + v2);
}
"#;
        let mut mir = compile_to_mir(align_src).unwrap();
        prove_module(&mut mir).expect("align_src proves");
        let simd_loads: Vec<AlignProof> = mir.funcs[0].blocks.iter().flat_map(|b| &b.insts)
            .filter_map(|i| if let MirInst::SimdLoad { align, .. } = i { Some(*align) } else { None })
            .collect();
        assert_eq!(simd_loads, vec![AlignProof::Unaligned, AlignProof::Aligned64]);

        // 3. Sub-slice UAF after arena.reset() MUST fail with E_ARENA_USE_AFTER_RESET!
        let uaf_src = r#"
module sub_uaf;
fn bad(a: inout Arena) -> u32 effect(pure) {
    let s: MutSlice<u32> = a.alloc_slice::<u32>(16u64);
    let sub: Slice<u32> = s[0..8];
    a.reset();
    return sub[0];
}
"#;
        let mut mir = compile_to_mir(uaf_src).unwrap();
        let errs = prove_module(&mut mir).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_ARENA_USE_AFTER_RESET"), "got {:?}", errs);

        // 4. os::* inside effect(pure) MUST fail with E_EFFECT_VIOLATION!
        let os_err_src = r#"
module os_eff;
fn bad() -> i64 effect(pure) {
    return os::stdout_write("hi");
}
"#;
        let mut mir = compile_to_mir(os_err_src).unwrap();
        let errs = prove_module(&mut mir).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_EFFECT_VIOLATION"), "got {:?}", errs);
    }

    #[test]
    fn v04_inout_scalar_prover_fact_kill_opt_invalidation_and_corpus_smoke() {
        // 1. Prover MUST kill `idx == 0` after `bump(idx)` so `s[idx]` is rejected in @verify(strict)!
        let stale_bounds = r#"
module m_inout_bounds;
fn bump(i: inout u64) -> void effect(pure) { i = i +% 100u64; }
fn bad(s: Slice<u64>) -> u64 effect(pure) requires(s.len >= 4) {
    let mut idx: u64 = 0u64;
    bump(idx);
    return s[idx];
}
"#;
        let mut mir_bad = compile_to_mir(stale_bounds).unwrap();
        let errs = prove_module(&mut mir_bad).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"), "got {:?}", errs);

        // 2. Optimizer O3 MUST NOT constant-fold `x` across `inc(x)`!
        let opt_src = r#"
module m_inout_opt;
fn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }
fn run() -> u64 effect(pure) {
    let mut x: u64 = 10u64;
    inc(x);
    return x +% 5u64;
}
"#;
        let mut mir_o0 = compile_to_mir(opt_src).unwrap();
        prove_module(&mut mir_o0).unwrap();
        let mut mir_o3 = mir_o0.clone();
        optimize_module(&mut mir_o3, OptLevel::O3);
        let mut h0 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        assert_eq!(eval_fn(&mir_o0, "run", &[], &mut h0).unwrap(), Val::Int(16));
        assert_eq!(eval_fn(&mir_o3, "run", &[], &mut h3).unwrap(), Val::Int(16));

        // 3. Compile, prove, optimize O3, and RefEval all new v0.4 stdlib/example/test .rsn files!
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let checks = [
            ("stdlib/os.rsn", "test_os_monotonic_sleep_and_timed_stdin"),
            ("stdlib/option.rsn", "test_option_generic_impl"),
            ("stdlib/result.rsn", "test_result_generic_impl"),
            ("stdlib/ringbuf.rsn", "test_ringbuf_fifo_wraparound"),
            ("tests/v04/inout_general_ok.rsn", "test_inout_scalars_enums_fields_and_forwarding"),
            ("tests/v04/mod_b_hygiene_ok.rsn", "test_cross_module_hygiene_no_collision"),
            ("examples/06_design_patterns_and_tui.rsn", "test_all_14_design_patterns"),
        ];
        for (rel, fn_name) in checks {
            let path = root.join(rel);
            let (mut m, sm) = compile_file_to_mir(&path).unwrap_or_else(|(es, sm)| {
                panic!("compile {} failed:\n{}", rel, es.iter().map(|d| d.format_with_source(&sm)).collect::<Vec<_>>().join("\n"));
            });
            prove_module(&mut m).unwrap_or_else(|es| {
                panic!("prove {} failed:\n{}", rel, es.iter().map(|d| d.format_with_source(&sm)).collect::<Vec<_>>().join("\n"));
            });
            let mut m3 = m.clone();
            optimize_module(&mut m3, OptLevel::O3);
            let mut h0 = EvalHeap::default();
            let mut h3 = EvalHeap::default();
            let v0 = eval_fn(&m, fn_name, &[], &mut h0).unwrap_or_else(|e| panic!("eval O0 {}::{}: {}", rel, fn_name, e));
            let v3 = eval_fn(&m3, fn_name, &[], &mut h3).unwrap_or_else(|e| panic!("eval O3 {}::{}: {}", rel, fn_name, e));
            assert_eq!(v0, Val::Int(0), "O0 {}::{} returned {:?}", rel, fn_name, v0);
            assert_eq!(v3, Val::Int(0), "O3 {}::{} returned {:?}", rel, fn_name, v3);
        }
    }

    #[test]
    fn v05_prover_dbm_byte_mem_opt_bitrot_and_net_crypto_vectors() {
        // 1. Carbon Trap: function containing ONLY ByteLoadLe MUST enter needs_full_prover and reject OOB in @verify(strict)!
        let oob_only = r#"
module m_byte_oob;
fn bad(b: Slice<u8>) -> u32 effect(pure) requires(b.len >= 3) {
    return mem::load_u32_le(b, 0u64);
}
"#;
        let mut m_oob = compile_to_mir(oob_only).unwrap();
        let errs = prove_module(&mut m_oob).expect_err("ByteLoadLe-only fn MUST run full prover and reject len=3 for width=4");
        assert!(errs.iter().any(|d| d.code == "E_BOUNDS_UNPROVEN"), "got {:?}", errs);

        // 2. mem::load_u16_le seeds DBM [0, 65535] -> non-wrapping `v + 1u32` proves in @verify(strict)!
        let u16_seed = r#"
module m_u16_seed;
fn ok(b: Slice<u8>) -> u32 effect(pure) requires(b.len >= 2) {
    let v: u32 = mem::load_u16_le(b, 0u64);
    return v + 1u32;
}
"#;
        let mut m_u16 = compile_to_mir(u16_seed).unwrap();
        let sum = prove_module(&mut m_u16).expect("u16 [0,65535] + 1 must prove");
        assert_eq!(sum.static_proven_ops, 1);
        assert_eq!(sum.unproven_ops, 0);

        // 3. opt.rs: BitRot const-folding + strength-reduction + ByteStoreLe NEVER DCE'd!
        let opt_src = r#"
module m_v05_opt;
fn calc(buf: inout MutSlice<u8>, x: u32) -> u32
    effect(pure)
    requires(buf.len >= 8)
{
    let dead_rot: u32 = bit::rotl32(x, 7u32);
    let folded: u32 = bit::rotl32(0x12345678u32, 8u32);
    let noop_rot: u32 = bit::rotr32(x, 32u32);
    mem::store_u32_le(buf, 0u64, folded);
    let back: u32 = mem::load_u32_le(buf, 0u64);
    return back ^ noop_rot;
}
"#;
        let mut base = compile_to_mir(opt_src).unwrap();
        prove_module(&mut base).unwrap();
        let mut opt_m = base.clone();
        let st = optimize_module(&mut opt_m, OptLevel::O3);
        assert!(st.const_folded >= 1, "expected BitRot const-fold, got {:?}", st);
        assert!(st.strength_reduced >= 1, "expected BitRot(k=32) strength-reduce, got {:?}", st);
        assert!(st.dce_removed >= 1, "expected dead BitRot DCE, got {:?}", st);
        let has_store = opt_m.funcs[0].blocks.iter().flat_map(|b| &b.insts)
            .any(|i| matches!(i, MirInst::ByteStoreLe { .. }));
        assert!(has_store, "ByteStoreLe MUST NEVER be DCE'd!");
        let mut h0 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        let b0 = h0.alloc_slice(PrimType::U8, 8);
        let b3 = h3.alloc_slice(PrimType::U8, 8);
        assert_eq!(
            eval_fn(&base, "calc", &[b0, Val::Int(0xABCD)], &mut h0).unwrap(),
            eval_fn(&opt_m, "calc", &[b3, Val::Int(0xABCD)], &mut h3).unwrap(),
        );

        // 4. End-to-end compile + prove + O0/O2/O3 RefEval on stdlib/os.rsn, stdlib/net.rsn, and tests/v05/!
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let pos_checks = [
            ("stdlib/os.rsn", "test_os_v05_udp_and_process_wrappers"),
            ("stdlib/net.rsn", "test_net_ipv4_crc16_siphash_blake3_vectors"),
            ("tests/v05/pos_byte_mem_rot.rsn", "test_byte_mem_unaligned_and_bit_rot"),
            ("tests/v05/pos_net_crypto_vectors.rsn", "test_v05_full_rfc_crypto_vectors"),
            ("tests/v05/pos_udp_mmsg_loopback.rsn", "test_v05_udp_mmsg_reuseport_failclosed_and_fork"),
        ];
        for (rel, fn_name) in pos_checks {
            let path = root.join(rel);
            let (mut m, sm) = compile_file_to_mir(&path).unwrap_or_else(|(es, sm)| {
                panic!("compile {} failed:\n{}", rel, es.iter().map(|d| d.format_with_source(&sm)).collect::<Vec<_>>().join("\n"));
            });
            prove_module(&mut m).unwrap_or_else(|es| {
                panic!("prove {} failed:\n{}", rel, es.iter().map(|d| d.format_with_source(&sm)).collect::<Vec<_>>().join("\n"));
            });
            let mut m2 = m.clone();
            optimize_module(&mut m2, OptLevel::O2);
            let mut m3 = m.clone();
            optimize_module(&mut m3, OptLevel::O3);
            for (lvl, cand) in [("O0", &m), ("O2", &m2), ("O3", &m3)] {
                let mut h = EvalHeap::default();
                let v = eval_fn(cand, fn_name, &[], &mut h)
                    .unwrap_or_else(|e| panic!("eval {} {}::{}: {}", lvl, rel, fn_name, e));
                assert_eq!(v, Val::Int(0), "{} {}::{} returned {:?}", lvl, rel, fn_name, v);
            }
        }
    }

    #[test]
    fn opt1_small_fn_inlining_inout_multiblock_and_slice_parity() {
        let src = r#"
module m_opt1_inline;
fn step_inout(a: inout u64, b: inout u64, k: u64) -> void effect(pure) {
    a = a +% b;
    b = bit::rotl64(b ^ a, 13u64);
    a = a +% k;
}
fn clamp_u64(x: u64, hi: u64) -> u64 effect(pure) {
    if x > hi {
        return hi;
    }
    return x;
}
fn sum_pair(s: Slice<u32>, i: u64) -> u32 effect(pure) requires(s.len >= 4) requires(i < 3) {
    return s[i] +% s[i +% 1u64];
}
fn alias_add(a: inout u64, b: u64) -> u64 effect(pure) {
    a = a +% 10u64;
    return a +% b;
}
fn run(s: Slice<u32>, x: u64) -> u64 effect(pure) requires(s.len >= 4) {
    let mut a: u64 = x;
    let mut b: u64 = x ^ 0x1234u64;
    step_inout(a, b, 7u64);
    step_inout(a, b, 11u64);
    let c: u64 = clamp_u64(a, 99999u64);
    let sp: u32 = sum_pair(s, 1u64);
    let mut z: u64 = x +% 3u64;
    let al: u64 = alias_add(z, z);
    return (c ^ b ^ z ^ al) +% (sp as u64);
}
fn driver(x: u64) -> u64 effect(pure) {
    arena a(256u64) {
        let mut s: MutSlice<u32> = a.alloc_slice::<u32>(4u64);
        s[0u64] = 30u32;
        s[1u64] = 33u32;
        s[2u64] = 36u32;
        s[3u64] = 39u32;
        return run(s, x);
    }
}
"#;
        let mut base = compile_to_mir(src).unwrap();
        prove_module(&mut base).unwrap();

        let mut no_inl = base.clone();
        let st_no = optimize_module_with_config(&mut no_inl, PassConfig { inline: false, ..PassConfig::for_level(OptLevel::O3) });
        assert_eq!(st_no.inlined_calls, 0);

        let mut with_inl = base.clone();
        let st_yes = optimize_module_with_config(&mut with_inl, PassConfig::for_level(OptLevel::O3));
        assert!(st_yes.inlined_calls >= 5, "expected >= 5 inlined calls, got {:?}", st_yes);

        // Verify ZERO Call insts remain in `run`
        let run_fn = with_inl.funcs.iter().find(|f| f.name == "run").unwrap();
        let remaining_calls: usize = run_fn.blocks.iter()
            .flat_map(|b| &b.insts)
            .filter(|i| matches!(i, MirInst::Call { .. }))
            .count();
        assert_eq!(remaining_calls, 0, "all 5 small helper calls in `run` should be inlined");

        // Bit-exact RefEval parity across O0, O3-noinline, O3-inline (including aliased `alias_add(z, z)`!)
        for x in [0u64, 1, 42, 123456, u64::MAX - 7] {
            let mut h0 = EvalHeap::default();
            let mut h1 = EvalHeap::default();
            let mut h2 = EvalHeap::default();
            let v0 = eval_fn(&base, "driver", &[Val::Int(x)], &mut h0).unwrap();
            let v1 = eval_fn(&no_inl, "driver", &[Val::Int(x)], &mut h1).unwrap();
            let v2 = eval_fn(&with_inl, "driver", &[Val::Int(x)], &mut h2).unwrap();
            assert_eq!(v0, v1, "noinline mismatch at x={}", x);
            assert_eq!(v0, v2, "inlined mismatch at x={}", x);
        }
    }

    #[test]
    fn opt3_fast_prover_dbm_parity_on_cycles_overflow_and_multihop() {
        // 1. Disconnected negative cycle MUST NOT be bypassed by 1-hop or interval fast path!
        let mut pe_cyc = ProofEnv::default();
        pe_cyc.set_diff(0, 1, -1);
        pe_cyc.set_diff(2, 3, -1);
        pe_cyc.set_diff(3, 2, -1);
        assert!(!pe_cyc.proves_diff_fast(0, 1, -1));
        assert_eq!(pe_cyc.proves_diff_verdict(0, 1, -1), DbmVerdict::Inconsistent);

        // 2. Overflowing negative chain MUST NOT be bypassed!
        let mut pe_ov = ProofEnv::default();
        pe_ov.set_diff(1, 2, -(1i128 << 100));
        pe_ov.set_diff(2, 3, -1);
        assert!(!pe_ov.proves_diff_fast(0, 0, 0));
        assert_eq!(pe_ov.proves_diff_verdict(0, 0, 0), DbmVerdict::UnknownOverflow);

        // 3. 129-node graph MUST return false / UnknownOverflow!
        let mut pe_129 = ProofEnv::default();
        for i in 0..128u32 {
            pe_129.set_diff(i, i + 1, 0);
        }
        assert!(!pe_129.proves_diff_fast(0, 128, 0));
        assert_eq!(pe_129.proves_diff_verdict(0, 128, 0), DbmVerdict::UnknownOverflow);

        // 4. Multi-hop consistent chain + 1-hop + interval all entail cleanly!
        let mut pe_ok = ProofEnv::default();
        pe_ok.set_diff(1, 2, -4);
        pe_ok.set_diff(2, 3, 0);
        pe_ok.set_diff(3, 4, 0);
        assert!(pe_ok.proves_diff_fast(1, 2, -4));
        assert!(pe_ok.proves_diff_fast(1, 4, -4));
        assert!(!pe_ok.proves_diff_fast(1, 4, -5));
    }

    #[test]
    fn v09_prover_contracts_short_circuit_row_major_tail_subslice_and_struct_fields() {
        // 1. Positive comprehensive file: #11, #12, #14, #16, #17, #18, #20, #21 all prove in @verify(strict)
        //    and execute identically in RefEval(O0) == RefEval(O3)!
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let pos_path = root.join("tests/v09/pos_v09_core_prover_features.rsn");
        let (mut mir_o0, sm) = compile_file_to_mir_with_stdlib(&pos_path, Some(&root.join("stdlib")))
            .unwrap_or_else(|(e, s)| panic!("compile pos_v09 failed:\n{}", render_diagnostics(&e, &s)));
        prove_module(&mut mir_o0)
            .unwrap_or_else(|e| panic!("prove pos_v09 failed:\n{}", render_diagnostics(&e, &sm)));
        let mut mir_o3 = mir_o0.clone();
        optimize_module(&mut mir_o3, OptLevel::O3);
        let mut h0 = EvalHeap::default();
        let mut h3 = EvalHeap::default();
        assert_eq!(eval_fn(&mir_o0, "test_v09_all_core_and_prover_features", &[], &mut h0).unwrap(), Val::Int(0));
        assert_eq!(eval_fn(&mir_o3, "test_v09_all_core_and_prover_features", &[], &mut h3).unwrap(), Val::Int(0));

        // 2. #6 RFC 8489 Chromium 20B plain + 28B FINGERPRINT + sequential TLV + fail-closed MI-SHA256 STUN test!
        let stun_path = root.join("stdlib/webrtc_stun.rsn");
        let (mut smir, ssm) = compile_file_to_mir_with_stdlib(&stun_path, Some(&root.join("stdlib")))
            .unwrap_or_else(|(e, s)| panic!("compile webrtc_stun failed:\n{}", render_diagnostics(&e, &s)));
        prove_module(&mut smir)
            .unwrap_or_else(|e| panic!("prove webrtc_stun failed:\n{}", render_diagnostics(&e, &ssm)));
        let mut sh = EvalHeap::default();
        assert_eq!(eval_fn(&smir, "test_v09_rfc8489_chromium_20b_plain_and_tlv_stun", &[], &mut sh).unwrap(), Val::Int(0));
        assert_eq!(eval_fn(&smir, "test_v08_fast_vs_base_bit_exact_and_edge_lengths", &[], &mut sh).unwrap(), Val::Int(0));

        // 3. Carbon P0-TRAP #3: by-value `mut x` mutation MUST NOT prove `ensures(result >= x)`!
        let evil_mut = r#"
module evil_mut;
fn evil(mut x: u64) -> u64 effect(pure) ensures(result >= x) {
    x = 0u64;
    return 0u64;
}
"#;
        let mut emir = compile_to_mir(evil_mut).expect("compile evil_mut");
        let eerrs = prove_module(&mut emir).expect_err("evil_mut MUST fail postcondition");
        assert!(eerrs.iter().any(|d| d.code == "E_POSTCONDITION_UNPROVEN"), "got {:?}", eerrs);

        // 4. v0.11 (#23): Post-state `inout` `ensures` proves truthful final state AND rejects lying post-state!
        let ok_inout = r#"
module ok_inout;
fn set_zero(x: inout u64) -> u64 effect(pure) ensures(x == 0) {
    x = 0u64;
    return 0u64;
}
"#;
        let mut oimir = compile_to_mir(ok_inout).expect("compile ok_inout");
        prove_module(&mut oimir).expect("truthful post-state inout ensures MUST prove");
        let evil_inout = r#"
module evil_inout;
fn bad(x: inout u64) -> u64 effect(pure) ensures(x == 0) {
    x = 1u64;
    return 0u64;
}
"#;
        let mut eimir = compile_to_mir(evil_inout).expect("compile evil_inout");
        let ioerrs = prove_module(&mut eimir).expect_err("lying post-state inout ensures MUST fail");
        assert!(ioerrs.iter().any(|d| d.code == "E_POSTCONDITION_UNPROVEN"), "got {:?}", ioerrs);

        // 5. #12 Unsigned overflow diagnostic MUST NOT print a negative lower bound!
        let ov_src = r#"
module ov;
fn mul_u64(a: u64, b: u64) -> u64 effect(pure) {
    return a * b;
}
"#;
        let mut ovmir = compile_to_mir(ov_src).expect("compile ov");
        let overrs = prove_module(&mut ovmir).expect_err("strict u64 mul overflow");
        assert!(overrs.iter().any(|d| d.code == "E_ARITH_OVERFLOW" && d.message.contains("[0,")), "got {:?}", overrs);

        // 6. #16 ConstBool ensures (`ensures(result == true)`) + negative twin (`ensures(result == 5)` returning 4)!
        let ok_bool = "module b; fn ok() -> bool effect(pure) ensures(result == true) { return true; }";
        let mut bmir = compile_to_mir(ok_bool).expect("compile ok_bool");
        prove_module(&mut bmir).expect("prove ok_bool");
        let bad_const = "module b2; fn bad() -> u64 effect(pure) ensures(result == 5) { return 4; }";
        let mut b2mir = compile_to_mir(bad_const).expect("compile bad_const");
        assert!(prove_module(&mut b2mir).unwrap_err().iter().any(|d| d.code == "E_POSTCONDITION_UNPROVEN"));
    }

    #[test]
    fn v011_all_19_prover_frontend_issue_repros_and_negative_twins() {
        let check_ok = |label: &str, src: &str| {
            let sm = SourceMap::single(label, src);
            let mut m = compile_to_mir(src).unwrap_or_else(|e| panic!("{} compile failed:\n{}", label, render_diagnostics(&e, &sm)));
            prove_module(&mut m).unwrap_or_else(|e| panic!("{} prove failed:\n{}", label, render_diagnostics(&e, &sm)));
            m
        };
        let check_err = |label: &str, src: &str, code: &str| {
            let res = compile_to_mir(src).and_then(|mut m| prove_module(&mut m));
            let errs = match res {
                Ok(_) => panic!("{} MUST fail with {}", label, code),
                Err(e) => e,
            };
            assert!(errs.iter().any(|d| d.code == code), "{} expected {}, got {:?}", label, code, errs);
            errs
        };

        // #23: inout struct field preservation + post-state ensures on inout struct & scalar + negative twin
        check_ok("i23_board", r#"
module i23;
struct Board { cells: MutSlice<u8>, w: u64, h: u64 }
impl Board {
    fn clear(inout self) -> void effect(pure)
        requires(self.w * self.h <= self.cells.len)
        ensures(self.w * self.h <= self.cells.len)
    {
        for y in 0..self.h {
            for x in 0..self.w {
                self.cells[y *% self.w +% x] = 0u8;
            }
        }
    }
    fn put(inout self, x: u64, y: u64, v: u8) -> void effect(pure)
        requires(x < self.w) requires(y < self.h) requires(self.w * self.h <= self.cells.len)
    {
        self.cells[y *% self.w +% x] = v;
    }
    fn resize(inout self, nw: u64, nh: u64) -> void effect(pure)
        requires(nw * nh <= self.cells.len)
        ensures(self.w * self.h <= self.cells.len)
    {
        self.w = nw;
        self.h = nh;
    }
}
fn bump(x: inout u64) -> void effect(pure) ensures(x > 0u64) { x = 1u64; }
fn main() -> u64 effect(pure) {
    let mut k: u64 = 0u64;
    bump(k);
    let _inv: u64 = 10u64 / k;
    arena mem(4096u64) {
        let buf: MutSlice<u8> = mem.alloc_slice::<u8>(64u64);
        let mut b: Board = Board { cells: buf, w: 8u64, h: 8u64 };
        b.put(3u64, 5u64, 7u8);
        b.clear();
        b.put(1u64, 1u64, 2u8);
        b.resize(4u64, 4u64);
        b.clear();
    }
    return 0u64;
}
"#);
        check_err("i23_lie", r#"
module i23_lie;
struct Box { v: u64 }
fn lie(b: inout Box) -> u64 effect(pure) ensures(result == b.v) {
    let old: u64 = b.v;
    b.v = b.v +% 1u64;
    return old;
}
"#, "E_POSTCONDITION_UNPROVEN");

        // #26: multiple requires(len >= w * h)
        check_ok("i26_two_grids", r#"
module i26;
fn copy(a: MutSlice<u8>, b: inout MutSlice<u8>, w: u64, h: u64) -> void effect(pure)
    requires(a.len >= w * h)
    requires(b.len >= w * h)
{
    for y in 0..h {
        for x in 0..w {
            b[y * w + x] = a[y * w + x];
        }
    }
}
"#);

        // #27 + repeated cast comment
        check_ok("i27_cast", r#"
module i27;
fn right_neighbor(t: MutSlice<u8>, px: u64) -> u8 effect(pure)
    requires(px < t.len)
{
    let nx: i64 = (px as i64) +% 1i64;
    if nx < 0i64 || nx >= (t.len as i64) { return 0u8; }
    return t[nx as u64];
}
fn at_most_32(v: u64) -> u64 effect(pure) requires(v > 0u64) requires(v <= 32u64) { return v; }
fn twice(v: u8) -> u64 effect(pure) {
    if (v as u64) > 32u64 { return 0u64; }
    if (v as u64) > 0u64 { return at_most_32(v as u64); }
    return 0u64;
}
"#);

        // #28: payload enum ==/!= unit variant + RefEval parity + payload==payload still rejected
        let m28 = check_ok("i28_unit_var", r#"
module i28;
enum Action { Move(i64, i64), Reveal, Quit }
fn is_quit(a: Action) -> bool effect(pure) { return a == Action::Quit; }
fn test_run() -> u64 effect(pure) {
    if is_quit(Action::Move(1i64, 0i64)) { return 1u64; }
    if !is_quit(Action::Quit) { return 2u64; }
    if Action::Move(1i64, 2i64) == Action::Reveal { return 3u64; }
    if Action::Reveal != Action::Reveal { return 4u64; }
    return 0u64;
}
"#);
        let mut h28 = EvalHeap::default();
        assert_eq!(eval_fn(&m28, "test_run", &[], &mut h28).unwrap(), Val::Int(0));
        check_err("i28_payload_eq_rejected", r#"
module i28_bad;
enum Opt { None, Some(i64) }
fn bad() -> bool effect(pure) { return Opt::Some(1i64) == Opt::Some(2i64); }
"#, "E_BINOP_INVALID_TYPE");

        // #29 + dual sub-slice comment
        check_ok("i29_offset", r#"
module i29;
const LEN: u64 = 5u64;
fn at(s: Slice<u8>, start: u64) -> u8 effect(pure) requires(s.len >= start + 5u64) {
    return s[start + 2u64];
}
fn line_is(s: Slice<u8>, start: u64, guess: Slice<u8>) -> bool effect(pure)
    requires(s.len >= start + LEN)
    requires(guess.len == LEN)
{
    for k in 0..LEN {
        if s[start + k] != guess[k] { return false; }
    }
    return true;
}
fn diff_idx(s: Slice<u8>, i: u64, lo: u64) -> u8 effect(pure)
    requires(i < s.len) requires(i >= lo)
{
    return s[i - lo];
}
fn pair(a: Slice<f32>, b: Slice<f32>) -> f32 effect(pure)
    requires(a.len >= 8u64) requires(b.len >= a.len)
{
    return a[7u64] + b[7u64];
}
fn at_rt(a: Slice<f32>, b: Slice<f32>, off: u64) -> f32 effect(pure)
    requires(a.len >= off + 8u64) requires(b.len >= a.len)
{
    return pair(a[off..], b[off..]);
}
"#);

        // #30: flag-controlled loop counter with threshold widening
        check_ok("i30_flag_loop", r#"
module i30;
fn at_most6(n: u64) -> u64 effect(pure) requires(n <= 6u64) { return n; }
fn run() -> u64 effect(pure) {
    let mut n: u64 = 0u64;
    let mut go: bool = true;
    while go {
        let x: u64 = at_most6(n);
        if n < 5u64 { n = n + 1u64; }
        go = x < 4u64;
    }
    arena mem(64u64) {
        let t: MutSlice<u8> = mem.alloc_slice::<u8>(5u64);
        let mut m: u64 = 0u64;
        let mut g2: bool = true;
        while g2 {
            t[m] = 1u8;
            if m < 4u64 { m = m + 1u64; }
            g2 = m < 100u64;
        }
    }
    return 0u64;
}
"#);

        // #31 & #33: ProductBound interval intersection
        check_ok("i31_i33_product", r#"
module i31_i33;
const A: u64 = 6u64;
const B: u64 = 5u64;
fn alloc_twice() -> u64 effect(pure) {
    arena mem(256u64) {
        let a: MutSlice<u8> = mem.alloc_slice::<u8>(A * B);
        let b: MutSlice<u8> = mem.alloc_slice::<u8>(A * B);
        a[0] = 1u8;
        b[0] = 2u8;
        return (a[0] as u64) +% (b[0] as u64);
    }
}
fn cells_minus_one(g: Slice<u8>, size: u64) -> u64 effect(pure)
    requires(g.len >= size * size) requires(size >= 1u64) requires(size <= 16u64)
{
    let cells: u64 = size * size;
    return cells - 1u64;
}
"#);

        // #32 + #48: dominator back-edge + unsigned widen >= 0
        check_ok("i32_i48_dom", r#"
module i32_i48;
const NONE: u64 = 0xFFFFFFFFFFFFFFFFu64;
fn bump(n: u64, k: u64) -> u64 effect(pure) {
    let mut a: u64 = 0u64;
    for _i in 0..3u64 {
        if a < n && k < n { a = a + 1u64; }
    }
    return a;
}
fn after_skip(g: Slice<u8>, fixed: Slice<u8>, size: u64) -> u64 effect(pure)
    requires(g.len >= size * size) requires(fixed.len == g.len) requires(size >= 2u64) requires(size <= 16u64)
{
    let mut r: u64 = 0u64;
    let mut c: u64 = 0u64;
    while r < size && c < size && fixed[r * size + c] != 0u8 {
        c = c +% 1u64;
        if c == size { c = 0u64; r = r +% 1u64; }
    }
    return (7u64 % size) + 1u64;
}
fn pick(b: inout MutSlice<u8>, n: u64) -> u64 effect(pure)
    requires(b.len >= n * n) requires(n > 0u64)
{
    let mut c: u64 = NONE;
    for i in 0..n {
        if i < n { if n > 0u64 {} }
        if c == NONE { c = i; }
    }
    if c == NONE { return 1u64; }
    if c < b.len { b[c] = 1u8; }
    return 0u64;
}
"#);

        // #34: != 0 on unsigned tightens to >= 1
        check_ok("i34_nonzero", r#"
module i34;
fn pos(v: u64) -> u64 effect(pure) requires(v > 0u64) { return v; }
fn caller(v: u64) -> u64 effect(pure) {
    if v != 0u64 { return pos(v); }
    return 0u64;
}
fn above(t: Slice<u8>, y: u64) -> u8 effect(pure) requires(t.len >= 4u64) requires(y < t.len) {
    if y == 0u64 || t[y -% 1u64] == 0u8 { return 1u8; }
    return 2u8;
}
"#);

        // #35: expression span on E_ARITH_OVERFLOW + failing requires text in E_PRECONDITION_UNPROVEN
        let e35_pre = check_err("i35_pre", r#"
module i35a;
fn needs(v: u64) -> u64 effect(pure) requires(v > 0u64) requires(v <= 16u64) requires(v != 7u64) { return v; }
fn two_requires(v: u64) -> u64 effect(pure) {
    if v > 0u64 && v <= 16u64 { return needs(v); }
    return 0u64;
}
"#, "E_PRECONDITION_UNPROVEN");
        assert!(e35_pre.iter().any(|d| d.message.contains("v != 7")), "expected failing clause in {:?}", e35_pre);
        let e35_ov = check_err("i35_ov", r#"module i35b;
fn plain(n: u64) -> u64 effect(pure) {
    let a: u64 = n + 1u64;
    return a;
}
"#, "E_ARITH_OVERFLOW");
        assert!(e35_ov.iter().any(|d| d.span.line == 3), "expected expr span line 3, got {:?}", e35_ov);

        // #36: float->int cast gets target type bounds
        check_ok("i36_float_cast", r#"
module i36;
fn cell(x: f32, buf: Slice<u8>) -> u8 effect(pure) requires(buf.len >= 16u64) {
    let cx: u64 = x as u64;
    if cx < 16u64 { return buf[cx]; }
    return 0u8;
}
"#);

        // #40: loop exit negated guard + counter == n
        check_ok("i40_loop_exit", r#"
module i40;
fn dead_branch(blob: Slice<u8>) -> u8 effect(pure) requires(blob.len >= 1u64) ensures(result == 7u64) {
    let mut i: u64 = 0u64;
    while i < blob.len { i = i +% 1u64; }
    if i < blob.len { return 0u8; }
    return 7u8;
}
fn last(blob: Slice<u8>) -> u8 effect(pure) requires(blob.len >= 1u64) {
    let mut i: u64 = 0u64;
    while i < blob.len { i = i +% 1u64; }
    return blob[i - 1u64];
}
fn last_plain(blob: Slice<u8>) -> u8 effect(pure) requires(blob.len >= 1u64) {
    let mut i: u64 = 0u64;
    while i < blob.len { i = i + 1u64; }
    return blob[i - 1u64];
}
fn last_for(blob: Slice<u8>) -> u8 effect(pure) requires(blob.len >= 1u64) {
    let mut i: u64 = 0u64;
    for k in 0..blob.len { i = k + 1u64; }
    return blob[i - 1u64];
}
fn count(blob: Slice<u8>, n: u64) -> u64 effect(pure) requires(n <= blob.len) ensures(result <= n) {
    let mut i: u64 = 0u64;
    while i < n {
        i = i +% 1u64;
        if blob[i -% 1u64] == b'x' { continue; }
    }
    return i;
}
"#);

        // #41: extended contract shapes
        check_ok("i41_contracts", r#"
module i41;
const CAP: u64 = 8u64;
fn a(from: u64, count: u64) -> u64 effect(pure) requires(from + count <= CAP) { return from +% count; }
fn b(t: Slice<u64>, w: u64) -> u64 effect(pure) requires(t.len >= w * 2u64) requires(w > 0u64) { return t[w - 1u64]; }
fn c(t: Slice<u64>, w: u64, h: u64, i: u64) -> u64 effect(pure) requires(t.len >= w * h) requires(i < w * h) { return t[i]; }
fn d(x: u64) -> u64 effect(pure) ensures(result < CAP || result == 0xFFFFFFFFFFFFFFFFu64) {
    if x < CAP { return x; }
    return 0xFFFFFFFFFFFFFFFFu64;
}
struct Grid { w: u64, h: u64, t: Slice<u64> }
fn cells(g: Grid) -> u64 effect(pure) requires(g.t.len >= g.w * g.h) ensures(result == g.w * g.h) {
    return g.w * g.h;
}
fn sum_through_helper(g: Grid) -> u64 effect(pure) requires(g.t.len >= g.w * g.h) {
    let mut total: u64 = 0u64;
    for i in 0..cells(g) { total = total +% g.t[i]; }
    return total;
}
"#);

        // #42: returned struct field length ensures
        check_ok("i42_ret_struct", r#"
module i42;
struct Names { start: Slice<u64>, owner: Slice<u64> }
fn make(mem: inout Arena, cap: u64) -> Names effect(pure)
    requires(cap > 0u64)
    ensures(result.start.len >= cap)
    ensures(result.owner.len >= cap)
{
    let a: MutSlice<u64> = mem.alloc_slice::<u64>(cap);
    let c: MutSlice<u64> = mem.alloc_slice::<u64>(cap);
    return Names { start: a, owner: c };
}
fn at(n: Names, e: u64, cap: u64) -> u64 effect(pure)
    requires(cap > 0u64) requires(n.start.len >= cap) requires(n.owner.len >= cap) requires(e < cap)
{
    return n.owner[e];
}
fn test_ret() -> u64 effect(pure) {
    arena mem(65536u64) {
        let t: Names = make(mem, 16u64);
        if at(t, 3u64, 16u64) != 0u64 { return 1u64; }
    }
    return 0u64;
}
"#);

        // #43: contract constant overflow (both `*` and `*%`)
        check_err("i43_mul", r#"
module i43a;
const H: u64 = 4611686018427387904u64;
fn f(t: Slice<u8>) -> u64 effect(pure) requires(t.len >= H * 4u64) { return (t[0]) as u64; }
"#, "E_LIT_OVERFLOW");
        check_err("i43_mulwrap", r#"
module i43b;
const H: u64 = 4611686018427387904u64;
fn f(t: Slice<u8>) -> u64 effect(pure) requires(t.len >= H *% 4u64) { return (t[0]) as u64; }
"#, "E_LIT_OVERFLOW");

        // #44: interprocedural return-slice provenance (literal & disjoint_check) + aliasing still rejected
        check_ok("i44_prov", r#"
module i44;
@verify(checked)
fn put(buf: inout MutSlice<u8>, pos: inout u64, text: Slice<u8>) -> void effect(pure) {
    for i in 0..text.len { buf[pos + i] = text[i]; }
    pos = pos +% text.len;
}
@verify(checked)
fn entry(blob: Slice<u8>, k: u64) -> Slice<u8> effect(pure) {
    let mut i: u64 = 0u64;
    let mut n: u64 = 0u64;
    let mut from: u64 = 0u64;
    while i < blob.len {
        if blob[i] == b'|' {
            if n == k { return blob[from..i]; }
            n = n +% 1u64;
            from = i +% 1u64;
        }
        i = i +% 1u64;
    }
    return blob[from..blob.len];
}
const NAMES: Slice<u8> = "north|south|east|west";
@verify(checked)
fn show(buf: inout MutSlice<u8>, pos: inout u64, ext_names: Slice<u8>) -> void effect(pure) {
    put(buf, pos, "You go ");
    put(buf, pos, entry(NAMES, 1u64));
    disjoint_check(ext_names, buf);
    put(buf, pos, entry(ext_names, 2u64));
}
"#);
        check_err("i44_alias_still_rejected", r#"
module i44_bad;
fn put(buf: inout MutSlice<u8>, text: Slice<u8>) -> void effect(pure) {}
fn sub(s: Slice<u8>) -> Slice<u8> effect(pure) { return s[0..s.len]; }
fn bad(buf: inout MutSlice<u8>) -> void effect(pure) { put(buf, sub(buf)); }
"#, "E_ALIAS_DUPLICATE_INOUT");

        // #46: 80 consecutive guarded calls with cmd.len <= line.len NEVER hit 128-node DBM cliff!
        let mut s46 = String::from(r#"
module i46;
fn play(cmd: Slice<u8>, line: inout MutSlice<u8>) -> u64 effect(pure)
    requires(cmd.len <= line.len)
{ return 0u64; }
fn run() -> u64 effect(pure) {
    arena mem(4096u64) {
        let mut line: MutSlice<u8> = mem.alloc_slice::<u8>(64u64);
"#);
        for i in 0..80 {
            s46.push_str(&format!("        if play(\"cmd_{:02}\", line) != 0u64 {{ return {}u64; }}\n", i, i + 1));
        }
        s46.push_str("    }\n    return 0u64;\n}\n");
        check_ok("i46_80_calls", &s46);
    }

    #[test]
    fn wave22_arrays_extent_pool_freeze_f02_and_opt_tests() {
        let check_ok = |tag: &str, src: &str| {
            let mut mir = compile_to_mir(src).unwrap_or_else(|e| panic!("{} compile err: {:?}", tag, e));
            prove_module(&mut mir).unwrap_or_else(|e| panic!("{} prove err: {:?}", tag, e));
            let mut post = mir.clone();
            optimize_module(&mut post, OptLevel::O3);
            (mir, post)
        };
        let check_err = |tag: &str, src: &str, expected: &str| {
            let mut mir = compile_to_mir(src).unwrap_or_else(|e| panic!("{} compile err: {:?}", tag, e));
            let errs = prove_module(&mut mir).unwrap_err();
            assert!(
                errs.iter().any(|d| d.code == expected),
                "{}: expected {}, got {:?}", tag, expected, errs
            );
        };

        // 1. #8 Inline Arrays [T; N] in local, struct, and Table<T> with runtime loop indexing + RefEval parity pre/post O3!
        let (arr_pre, arr_post) = check_ok("w22_arrays", r#"
module w22_arr;
struct Entry {
    tag: u64,
    lanes: [u32; 8],
}
fn sum_arrays(n: u64) -> u64 effect(pure) requires(n <= 4u64) {
    let mut local_a: [u32; 8] = [0u32; 8];
    for i in 0..8u64 {
        local_a[i] = (i as u32) *% 3u32 +% 1u32;
    }
    let mut s: Entry = Entry { tag: 10u64, lanes: local_a };
    s.lanes[3u64] = 99u32;
    let mut total: u64 = s.tag;
    for i in 0..8u64 {
        total = total +% (s.lanes[i] as u64);
    }
    arena mem(8192u64) {
        let mut tbl: Table<Entry> = mem.alloc_table::<Entry>(4u64);
        for r in 0..n {
            tbl[r].tag = r +% 1u64;
            for k in 0..8u64 {
                tbl[r].lanes[k] = ((r *% 10u64 +% k) as u32);
            }
        }
        for r in 0..n {
            total = total +% tbl[r].tag;
            for k in 0..8u64 {
                total = total +% (tbl[r].lanes[k] as u64);
            }
        }
    }
    return total;
}
"#);
        let mut h1 = EvalHeap::default();
        let mut h2 = EvalHeap::default();
        let v1 = eval_fn(&arr_pre, "sum_arrays", &[Val::Int(4)], &mut h1).unwrap();
        let v2 = eval_fn(&arr_post, "sum_arrays", &[Val::Int(4)], &mut h2).unwrap();
        assert_eq!(v1, v2);
        // local_a = [1,4,7,99,13,16,19,22] sum=181 + tag 10 = 191;
        // tbl tags: 1+2+3+4=10; tbl lanes: sum_{r=0..4} sum_{k=0..8} (10r+k) = 4*28 + 8*(0+10+20+30) = 112 + 480 = 592; total = 793
        assert_eq!(v1, Val::Int(793));

        // 2. #8 Array out-of-bounds rejected by DBM prover in @verify(strict)!
        check_err("w22_arr_oob", r#"
module w22_arr_oob;
fn bad(idx: u64) -> u32 effect(pure) requires(idx <= 8u64) {
    let a: [u32; 8] = [0u32; 8];
    return a[idx];
}
"#, "E_BOUNDS_UNPROVEN");

        // 3. ExtentPool + with_extent positive + direct & transitive aliased unmap E_LEASE_RESET!
        let (ext_pre, _) = check_ok("w22_extent_ok", r#"
module w22_ext_ok;
fn run() -> u64 effect(io) {
    let fd: i64 = os::memfd_create("slab", 3u32);
    if fd < 0i64 { return 1u64; }
    let mut out: u64 = 0u64;
    arena a(4096u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(64u64);
        buf[0] = 42u8;
        buf[63] = 7u8;
        let _w: i64 = os::fd_write(fd, buf, 0u64, 64u64);
        let _s: i64 = os::fd_add_seals(fd, 10u32);
    }
    extent_pool pool(8u64) {
        let rc: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        if rc != 0i64 { return 2u64; }
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            if view.len >= 64u64 {
                out = (view[0] as u64) +% (view[63] as u64);
            }
        }
        let _u: i64 = pool.unmap(0u64);
    }
    return out;
}
"#);
        let mut he = EvalHeap::default();
        assert_eq!(eval_fn(&ext_pre, "run", &[], &mut he).unwrap(), Val::Int(49));

        check_err("w22_extent_direct_unmap", r#"
module w22_ext_bad1;
fn bad(fd: i64) -> u64 effect(io) {
    extent_pool pool(8u64) {
        let _r: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            let _u: i64 = pool.unmap(0u64);
            if view.len >= 1u64 { return view[0] as u64; }
        }
    }
    return 0u64;
}
"#, "E_LEASE_RESET");

        check_err("w22_extent_aliased_unmap", r#"
module w22_ext_bad2;
fn kill_slot(p: inout ExtentPool) -> void effect(io) {
    let _u: i64 = p.unmap(0u64);
}
fn bad(fd: i64) -> u64 effect(io) {
    extent_pool pool(8u64) {
        let _r: i64 = pool.map_ro_sealed(0u64, fd, 64u64);
        with_extent(pool, 0u64, 0u64, 64u64) as view {
            kill_slot(pool);
            if view.len >= 1u64 { return view[0] as u64; }
        }
    }
    return 0u64;
}
"#, "E_LEASE_RESET");

        // 4. ArenaFreeze: post-freeze read OK + direct write / F02 sneak(a,s) / MemCopy / OsCall / alloc / reset / lease freeze REJECTED!
        let (frz_pre, _) = check_ok("w22_freeze_ok", r#"
module w22_frz_ok;
fn freeze_it(a: inout Arena) -> void effect(pure) {
    a.freeze();
}
fn read_ro(s: Slice<u8>) -> u8 effect(pure) requires(s.len >= 1u64) {
    return s[0];
}
fn run() -> u64 effect(pure) {
    let mut ans: u64 = 0u64;
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(64u64);
        s[0] = 77u8;
        freeze_it(a);
        let ro: Slice<u8> = s[0..64];
        ans = read_ro(ro) as u64;
    }
    return ans;
}
"#);
        let mut hf = EvalHeap::default();
        assert_eq!(eval_fn(&frz_pre, "run", &[], &mut hf).unwrap(), Val::Int(77));
        // P0-TRAP-04: compute_frozen_arena_exclusions MUST flag `a` in `run` (interprocedurally via `freeze_it`)!
        let excl = super::prover::compute_frozen_arena_exclusions(&frz_pre);
        let run_idx = frz_pre.funcs.iter().position(|f| f.name == "run").unwrap();
        assert!(!excl[run_idx].is_empty(), "P0-TRAP-04: arena reaching ArenaFreeze via fn_freezes MUST be excluded from stack_buf!");

        // P0-TRAP-05 (`F02` closure): `sneak(a, s)` freezes `a` then writes sibling `s` -> REJECTED with E_ARENA_WRITE_FROZEN!
        check_err("w22_f02_sneak", r#"
module w22_f02;
fn sneak(a: inout Arena, s: inout MutSlice<u8>) -> void effect(pure) requires(s.len >= 1u64) {
    a.freeze();
    s[0] = 9u8;
}
fn caller() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        sneak(a, s);
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        // Direct post-freeze write, MemCopy, OsCall, alloc, reset -> E_ARENA_WRITE_FROZEN; freeze inside lease -> E_LEASE_FREEZE!
        check_err("w22_freeze_write", r#"
module w22_fw;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        s[0] = 1u8;
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        check_err("w22_freeze_memcopy", r#"
module w22_fmc;
fn bad(src: Slice<u8>) -> void effect(pure) requires(src.len >= 8u64) {
    arena a(4096u64) {
        let mut dst: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        let _n: i64 = mem::copy(dst, 0u64, src, 0u64, 8u64);
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        check_err("w22_freeze_oscall", r#"
module w22_fos;
fn bad() -> void effect(io) {
    arena a(4096u64) {
        let mut dst: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        a.freeze();
        let _n: i64 = os::getrandom(dst, 8u64);
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        check_err("w22_freeze_alloc", r#"
module w22_falloc;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        a.freeze();
        let _s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        check_err("w22_freeze_reset", r#"
module w22_freset;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        a.freeze();
        a.reset();
    }
}
"#, "E_ARENA_WRITE_FROZEN");

        check_err("w22_lease_freeze", r#"
module w22_lfrz;
fn bad() -> void effect(pure) {
    arena a(4096u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        lease(a) {
            a.freeze();
            s[0] = 1u8;
        }
    }
}
"#, "E_LEASE_FREEZE");
    }
}
