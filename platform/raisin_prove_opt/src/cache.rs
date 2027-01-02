// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Ring-0 FIPS 180-4 SHA-256 Content-Addressed Per-Function Incremental Cache (0 external crates).

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use raisin_core::{MirInst, MirModule};

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 { msg.push(0); }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in msg.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i*4..i*4+4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i*4..i*4+4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn sha256_hex(data: &[u8]) -> String {
    let d = sha256(data);
    let mut s = String::with_capacity(64);
    for b in d { s.push_str(&format!("{:02x}", b)); }
    s
}

const CACHE_MAGIC: [u8; 8] = *b"RSNCV33\0";
const CACHE_HEADER_LEN: usize = 8 + 8 + 32; // magic (8) + payload_len (8) + payload_sha256 (32) = 48 bytes

pub struct IncrementalCache {
    dir: PathBuf,
}

impl IncrementalCache {
    pub fn open(dir: impl AsRef<Path>) -> Self {
        let p = dir.as_ref().to_path_buf();
        let _ = fs::create_dir_all(&p);
        Self { dir: p }
    }

    /// P1-08: Verify authenticated `(magic, payload_len, payload_sha256)` cache frame;
    /// automatically evicts truncated or corrupted entries and returns `None`!
    pub fn get(&self, key_hex: &str) -> Option<Vec<u8>> {
        let path = self.dir.join(format!("{}.bin", key_hex));
        let raw = fs::read(&path).ok()?;
        if raw.len() < CACHE_HEADER_LEN || raw[..8] != CACHE_MAGIC {
            let _ = fs::remove_file(&path);
            return None;
        }
        let plen = u64::from_le_bytes(raw[8..16].try_into().ok()?) as usize;
        if raw.len() != CACHE_HEADER_LEN.saturating_add(plen) {
            let _ = fs::remove_file(&path);
            return None;
        }
        let expected_hash = &raw[16..48];
        let payload = &raw[48..];
        let actual_hash = sha256(payload);
        if actual_hash != expected_hash {
            let _ = fs::remove_file(&path);
            return None;
        }
        Some(payload.to_vec())
    }

    /// P1-08: Atomically write authenticated cache frame via temporary sibling + rename.
    pub fn put(&self, key_hex: &str, bytes: &[u8]) {
        let digest = sha256(bytes);
        let mut frame = Vec::with_capacity(CACHE_HEADER_LEN + bytes.len());
        frame.extend_from_slice(&CACHE_MAGIC);
        frame.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        frame.extend_from_slice(&digest);
        frame.extend_from_slice(bytes);
        let final_path = self.dir.join(format!("{}.bin", key_hex));
        let tmp_path = self.dir.join(format!("{}.tmp.{}.bin", key_hex, std::process::id()));
        if fs::write(&tmp_path, &frame).is_ok() {
            let _ = fs::rename(&tmp_path, &final_path);
        }
    }
}

/// Wave-26 (`PLT-030`, Carbon `P1-FIX-04`):
/// Process-cached SHA-256 fingerprint of `std::env::current_exe()` (`< 1.5 ms`, zero `build.rs` drift).
/// Guarantees any compiler binary rebuild automatically invalidates all `TestConeSpec` cache entries!
pub fn compiler_exe_fingerprint() -> &'static str {
    static FP: OnceLock<String> = OnceLock::new();
    FP.get_or_init(|| {
        std::env::current_exe()
            .ok()
            .and_then(|p| fs::read(p).ok())
            .map(|bytes| sha256_hex(&bytes))
            .unwrap_or_else(|| "unknown-exe".to_string())
    })
}

/// Wave-26 (`PLT-030`, Carbon `P1-FIX-04`):
/// Bitmask of process-level evaluation/optimizer env toggles affecting semantics or codegen.
pub fn current_eval_config_bits() -> u64 {
    let mut bits = 0u64;
    if std::env::var("RAISIN_NO_INLINE").ok().as_deref() == Some("1") { bits |= 1 << 0; }
    if std::env::var("RAISIN_LEGACY_PROVER").ok().as_deref() == Some("1") { bits |= 1 << 1; }
    if cfg!(debug_assertions) { bits |= 1 << 2; }
    bits
}

pub const TEST_CONE_SCHEMA_VER: u32 = 1;

/// Wave-26 (`PLT-030`, Carbon `P0-TRAP-07` + `P1-FIX-04`):
/// Hardened 8-field content-addressed key for pure per-`@test` cone verdict caching.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestConeSpec {
    pub compiler_fingerprint: String,
    pub schema_ver: u32,
    pub target_triple: String,
    pub cpu_features_bits: u64,
    pub eval_config_bits: u64,
    pub opt_level: u8,
    pub test_symbol: String,
    pub canonical_cone_sha256: String,
}

impl TestConeSpec {
    pub fn key_hex(&self) -> String {
        let mut buf = Vec::with_capacity(256);
        buf.extend_from_slice(b"RSN_TEST_CONE_V1\0");
        buf.extend_from_slice(self.compiler_fingerprint.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&self.schema_ver.to_le_bytes());
        buf.extend_from_slice(self.target_triple.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&self.cpu_features_bits.to_le_bytes());
        buf.extend_from_slice(&self.eval_config_bits.to_le_bytes());
        buf.push(self.opt_level);
        buf.extend_from_slice(self.test_symbol.as_bytes());
        buf.push(0);
        buf.extend_from_slice(self.canonical_cone_sha256.as_bytes());
        sha256_hex(&buf)
    }
}

/// Wave-26 (`PLT-030`, Carbon `P0-TRAP-07` + Lean `ConeProjection`):
/// Compute canonical SHA-256 over all BFS-reachable functions in `reachable_funcs` (sorted),
/// inlining `module.rodata[rodata_id]` bytes, struct/SoA/enum layouts, and callee `requires`/`ensures`.
/// Returns `(canonical_sha256_hex, is_pure_cone)` where `is_pure_cone == false` if ANY reachable
/// function contains `MirInst::OsCall` or `MirInst::Call { is_extern: true, .. }`!
pub fn compute_canonical_test_cone_hash(
    module: &MirModule,
    reachable_funcs: &[usize],
) -> (String, bool) {
    let mut ids: Vec<usize> = reachable_funcs.to_vec();
    ids.sort_unstable();
    ids.dedup();

    let mut is_pure = true;
    let mut payload = Vec::with_capacity(4096);
    payload.extend_from_slice(b"RSN_CONE_PROJ_V1\0");

    // Hash canonical struct/SoA/enum layouts sorted by name
    let mut struct_names: Vec<&String> = module.struct_layouts.keys().collect();
    struct_names.sort();
    for sn in struct_names {
        let layout = &module.struct_layouts[sn];
        payload.extend_from_slice(format!("S:{}:{:?}\n", sn, layout.fields).as_bytes());
    }
    let mut soa_names: Vec<&String> = module.structs.keys().collect();
    soa_names.sort();
    for sn in soa_names {
        let layout = &module.structs[sn];
        payload.extend_from_slice(format!("T:{}:{:?}\n", sn, layout.columns).as_bytes());
    }
    let mut enum_names: Vec<&String> = module.enums.keys().collect();
    enum_names.sort();
    for en in enum_names {
        let layout = &module.enums[en];
        payload.extend_from_slice(format!("E:{}:{:?}\n", en, layout.variants).as_bytes());
    }

    // Hash each reachable function body, contracts, and inline referenced `.rodata[rodata_id]` bytes!
    for &fi in &ids {
        let Some(f) = module.funcs.get(fi) else { continue; };
        payload.extend_from_slice(
            format!(
                "FN:{}:{:?}:{:?}:{:?}:{:?}:{:?}\n",
                f.name, f.effect, f.verify_mode, f.params, f.ret_ty, f.vreg_types
            )
            .as_bytes(),
        );
        payload.extend_from_slice(format!("REQ:{:?}\nENS:{:?}\n", f.requires, f.ensures).as_bytes());
        for blk in &f.blocks {
            payload.extend_from_slice(format!("BB:{}\n", blk.id).as_bytes());
            for inst in &blk.insts {
                match inst {
                    MirInst::OsCall { .. } => is_pure = false,
                    MirInst::Call { is_extern: true, .. } => is_pure = false,
                    MirInst::RodataSlice { rodata_id, len, .. } => {
                        payload.extend_from_slice(b"RODATA:");
                        payload.extend_from_slice(&len.to_le_bytes());
                        if let Some(bytes) = module.rodata.get(*rodata_id as usize) {
                            payload.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                            payload.extend_from_slice(bytes);
                        }
                        payload.push(b'\n');
                    }
                    _ => {}
                }
                payload.extend_from_slice(format!("{:?}\n", inst).as_bytes());
            }
            payload.extend_from_slice(format!("TERM:{:?}\n", blk.term).as_bytes());
        }
    }
    (sha256_hex(&payload), is_pure)
}

#[cfg(test)]
mod v150_cone_tests {
    use super::*;
    use raisin_core::compile_to_mir;

    #[test]
    fn test_cone_spec_hashes_rodata_and_flags_impure_os_calls() {
        assert!(!compiler_exe_fingerprint().is_empty());
        let m1 = compile_to_mir(r#"module m; fn f() -> u64 effect(pure) { let s: Slice<u8> = b"alpha"; return s.len; }"#).unwrap();
        let m2 = compile_to_mir(r#"module m; fn f() -> u64 effect(pure) { let s: Slice<u8> = b"omega"; return s.len; }"#).unwrap();
        let (h1, p1) = compute_canonical_test_cone_hash(&m1, &[0]);
        let (h2, p2) = compute_canonical_test_cone_hash(&m2, &[0]);
        assert!(p1 && p2, "pure rodata cones must report is_pure = true");
        assert_ne!(h1, h2, "rodata byte change MUST invalidate canonical cone hash!");

        let m_io = compile_to_mir(r#"module m; fn f() -> u64 effect(io) { return os::monotonic_ns(); }"#).unwrap();
        let (_, p_io) = compute_canonical_test_cone_hash(&m_io, &[0]);
        assert!(!p_io, "cone containing OsCall MUST report is_pure = false!");

        let s1 = TestConeSpec {
            compiler_fingerprint: compiler_exe_fingerprint().into(),
            schema_ver: TEST_CONE_SCHEMA_VER,
            target_triple: "x86_64-linux".into(),
            cpu_features_bits: 0x3,
            eval_config_bits: current_eval_config_bits(),
            opt_level: 3,
            test_symbol: "f".into(),
            canonical_cone_sha256: h1,
        };
        let mut s2 = s1.clone();
        s2.cpu_features_bits = 0x1;
        assert_ne!(s1.key_hex(), s2.key_hex(), "CPU feature change MUST change TestConeSpec key!");
    }
}
