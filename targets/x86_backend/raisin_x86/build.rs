// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-dependency deterministic compiler source fingerprint for authenticated build caching (#13).
//! Resolves compiler source trees from `CARGO_MANIFEST_DIR` and hashes lexicographically sorted
//! relative paths so fingerprints are identical across APFS, ext4, and arbitrary build CWDs.

use std::fs;
use std::path::{Path, PathBuf};

fn collect_rs_files(base: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) {
    let Ok(rd) = fs::read_dir(dir) else { return; };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_rs_files(base, &p, out);
        } else if p.extension().and_then(|s| s.to_str()) == Some("rs") {
            let rel = p
                .strip_prefix(base)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, p));
        }
    }
}

fn fnv1a_update(h: &mut u64, bytes: &[u8]) {
    for &b in bytes {
        *h ^= b as u64;
        *h = h.wrapping_mul(0x100000001b3u64);
    }
}

fn main() {
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| ".".into()));
    let repo_root = manifest_dir
        .join("../../..")
        .canonicalize()
        .unwrap_or_else(|_| manifest_dir.clone());

    let dirs = [
        manifest_dir.join("src"),
        manifest_dir.join("../../../platform/raisin_core/src"),
        manifest_dir.join("../../../platform/raisin_prove_opt/src"),
        manifest_dir.join("../../../platform/raisin_tt/src"),
    ];

    println!("cargo:rerun-if-changed=build.rs");
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    for d in &dirs {
        if let Ok(canon) = d.canonicalize() {
            collect_rs_files(&repo_root, &canon, &mut files);
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));

    let mut h1: u64 = 0xcbf29ce484222325u64;
    let mut h2: u64 = 0x84222325cbf29ce4u64;
    for (rel, path) in &files {
        println!("cargo:rerun-if-changed={}", path.display());
        fnv1a_update(&mut h1, rel.as_bytes());
        fnv1a_update(&mut h1, b"\0");
        fnv1a_update(&mut h2, rel.as_bytes());
        fnv1a_update(&mut h2, b"\xff");
        if let Ok(bytes) = fs::read(path) {
            fnv1a_update(&mut h1, &bytes);
            fnv1a_update(&mut h2, &(bytes.len() as u64).to_le_bytes());
            fnv1a_update(&mut h2, &bytes);
        }
    }
    println!("cargo:rustc-env=RAISIN_COMPILER_FINGERPRINT={:016x}{:016x}", h1, h2);
}
