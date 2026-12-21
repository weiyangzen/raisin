// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-007: Symbol-Mangled Hierarchical Module System, Separate `.rmeta` Compilation,
//! Single-File `mmap` `RSNCV34` Content-Addressed Slab Cache, and Dense Arena-Bitset `ProofEnv`.

pub mod bitset_proof_env;
pub mod driver_wire;
pub mod mangle_rmeta;
pub mod parallel_build;
pub mod sha256_zero;
pub mod shard_sched;
pub mod slab_cache;

pub use driver_wire::{
    compute_driver_cache_key, hash_single_source, hex_digest, load_program_with_mod_cache,
    DriverBuildKey, DriverLoadOutput, DriverSlabStore,
};
pub use bitset_proof_env::{
    bench_bitset_vs_hashmap_join, BitsetProofEnv, CompactInterval, DenseBitset, ProofEnvBenchReport,
};
pub use mangle_rmeta::{
    mangle_symbol, HierarchicalSymbolTable, ModuleSymbol, RmetaUnit, Visibility, RMETA_MAGIC,
};
pub use parallel_build::{run_100k_loc_parallel_scale_check, SyntheticWorkspaceReport};
pub use sha256_zero::sha256;
pub use shard_sched::{build_skewed_zroid_module_dag, run_rmeta_shard_benchmark, ModuleTaskSpec, ShardBenchReport, ShardPolicy};
pub use slab_cache::{MmapSlabCache, SLAB_MAGIC};

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_core::diag::Span;

    #[test]
    fn rsn_z_007_mangling_visibility_and_rmeta_roundtrip() {
        let m_audio = vec!["zroid".into(), "audio".into()];
        let m_net = vec!["zroid".into(), "net".into()];
        assert_eq!(mangle_symbol(&m_audio, "init"), "_ZN5zroid5audio4initE");
        assert_eq!(mangle_symbol(&m_net, "init"), "_ZN5zroid3net4initE");

        let u_audio = RmetaUnit::build(
            m_audio.clone(),
            vec![],
            vec![
                ModuleSymbol {
                    local_name: "init".into(),
                    mangled_name: mangle_symbol(&m_audio, "init"),
                    vis: Visibility::Public,
                    sig_fingerprint: sha256(b"pub fn init()"),
                    body_fingerprint: sha256(b"audio_v1"),
                },
                ModuleSymbol {
                    local_name: "secret".into(),
                    mangled_name: mangle_symbol(&m_audio, "secret"),
                    vis: Visibility::Private,
                    sig_fingerprint: sha256(b"fn secret()"),
                    body_fingerprint: sha256(b"secret_v1"),
                },
            ],
        );
        let u_net = RmetaUnit::build(
            m_net.clone(),
            vec![m_audio.clone()],
            vec![ModuleSymbol {
                local_name: "init".into(),
                mangled_name: mangle_symbol(&m_net, "init"),
                vis: Visibility::Public,
                sig_fingerprint: sha256(b"pub fn init()"),
                body_fingerprint: sha256(b"net_v1"),
            }],
        );

        let raw = u_audio.to_bytes();
        let decoded = RmetaUnit::from_bytes(&raw).expect(".rmeta decode");
        assert_eq!(decoded, u_audio);

        let mut sym = HierarchicalSymbolTable::new();
        sym.insert_unit(&u_audio).unwrap();
        sym.insert_unit(&u_net).unwrap();
        assert_eq!(sym.unique_mangled_count(), 3);

        let sp = Span::default();
        // Public cross-module call succeeds
        assert_eq!(
            sym.resolve_call(&m_net, &m_audio, "init", sp).unwrap().mangled_name,
            "_ZN5zroid5audio4initE"
        );
        // Intra-module private call succeeds
        assert!(sym.resolve_call(&m_audio, &m_audio, "secret", sp).is_ok());
        // Cross-module private call MUST be rejected with E_VIS_PRIVATE!
        assert_eq!(
            sym.resolve_call(&m_net, &m_audio, "secret", sp).unwrap_err().code,
            "E_VIS_PRIVATE"
        );
    }

    #[test]
    fn rsn_z_007_mmap_rsncv34_slab_cache_and_tamper_detection() {
        let p = std::env::temp_dir().join(format!("rsncv34_test_{}.slab", std::process::id()));
        let _ = std::fs::remove_file(&p);
        {
            let mut slab = MmapSlabCache::open_or_create(&p, 256, 256 * 1024).unwrap();
            let k1 = sha256(b"mod::audio::init");
            let v1 = b"ELF_OBJECT_BYTES_AUDIO_INIT_PAYLOAD";
            slab.put(&k1, v1).unwrap();
            assert_eq!(slab.get(&k1).unwrap().unwrap(), v1);
            assert_eq!(slab.entry_count(), 1);
            // Flip 1 bit in mmap payload -> MUST detect SHA-256 tamper!
            assert!(slab.flip_payload_bit_for_test(&k1));
            assert!(slab.get(&k1).unwrap_err().contains("E_SLAB_CORRUPT"));
        }
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn rsn_z_007_bitset_proof_env_speedup_and_100k_loc_scale() {
        let bench = bench_bitset_vs_hashmap_join(256, 5_000);
        eprintln!(
            "[RSN-Z-007 BITSET] 5000 joins x 256 vregs: bitset={:.1}us vs hashmap={:.1}us ({:.2}x speedup)",
            bench.bitset_us, bench.hashmap_us, bench.speedup_x
        );
        assert!(bench.speedup_x > 2.0, "expected BitsetProofEnv >2x faster than HashMap");

        let p = std::env::temp_dir().join(format!("rsncv34_100k_{}.slab", std::process::id()));
        let _ = std::fs::remove_file(&p);
        let rep = run_100k_loc_parallel_scale_check(&p, 200, 500).expect("100K LOC scale PASS");
        let _ = std::fs::remove_file(&p);
        eprintln!(
            "[RSN-Z-007 SCALE] {} modules ({} LOC), {} mangled syms, cold={:.1} ms (<1800ms), incr_rebuilt={}",
            rep.modules, rep.total_loc, rep.unique_mangled_symbols, rep.cold_build_ms, rep.incremental_rebuilt_modules
        );
        assert_eq!(rep.total_loc, 100_000);
        assert_eq!(rep.unique_mangled_symbols, 800);
        assert_eq!(rep.incremental_rebuilt_modules, 1);
        assert!(rep.cold_build_ms < 1800.0);
    }
}
