// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Live compiler driver wiring for `raisin_mod_cache` (RSN-Z-015):
//! Connects multi-root `-I <dir>` loading (`raisin_core::module_loader`), deterministic Itanium-style
//! module-qualified symbol mangling (`RmetaUnit` + `HierarchicalSymbolTable`), and single-file
//! `mmap` `RSNCV34` content-addressed slab caching (`MmapSlabCache`) directly into the `raisin` CLI.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use raisin_core::diag::{Diagnostic, SourceMap};
use raisin_core::lexer::lex_with_file;
use raisin_core::module_loader::{
    load_program_from_file_with_includes, normalize_use_imports, LoadedProgram,
};
use raisin_core::parser::parse_with_file;

use crate::mangle_rmeta::{
    mangle_symbol, HierarchicalSymbolTable, ModuleSymbol, RmetaUnit, Visibility,
};
use crate::sha256_zero::sha256;
use crate::slab_cache::MmapSlabCache;

/// Content-addressed driver cache key salted with compiler version, opt, target, emit mode,
/// `--lang-note <TAG>`, and `.bss` reservation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DriverBuildKey {
    pub digest: [u8; 32],
    pub hex: String,
}

/// Result of loading a multi-file Raisin program through `raisin_mod_cache`.
#[derive(Debug)]
pub struct DriverLoadOutput {
    pub loaded: LoadedProgram,
    pub rmeta_units: Vec<RmetaUnit>,
    pub symbol_table: HierarchicalSymbolTable,
    pub unique_mangled_symbols: usize,
    pub source_digest: [u8; 32],
}

pub fn hex_digest(d: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in d {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0F) as usize] as char);
    }
    out
}

/// Hash a single-file `.rsn` source string via zero-dependency `raisin_mod_cache::sha256`.
pub fn hash_single_source(src: &str) -> [u8; 32] {
    sha256(src.as_bytes())
}

/// Compute a deterministic cache key across source digest and all output-affecting driver flags.
pub fn compute_driver_cache_key(
    source_digest: &[u8; 32],
    opt_tag: &str,
    cpu_tag: &str,
    emit_obj: bool,
    lang_note: &str,
    bss_size: u64,
) -> DriverBuildKey {
    let mut payload = Vec::with_capacity(128);
    payload.extend_from_slice(b"raisin-v0.4-rsn-z-015|");
    payload.extend_from_slice(source_digest);
    payload.push(b'|');
    payload.extend_from_slice(opt_tag.as_bytes());
    payload.push(b'|');
    payload.extend_from_slice(cpu_tag.as_bytes());
    payload.push(b'|');
    payload.push(if emit_obj { b'1' } else { b'0' });
    payload.push(b'|');
    payload.extend_from_slice(lang_note.as_bytes());
    payload.push(b'|');
    payload.extend_from_slice(&bss_size.to_le_bytes());
    let digest = sha256(&payload);
    let hex = hex_digest(&digest);
    DriverBuildKey { digest, hex }
}

/// Load a `.rsn` entry file and all transitive `import`/`use` dependencies across `-I <dir>` roots,
/// construct `.rmeta` units (`RmetaUnit`), populate `HierarchicalSymbolTable` with module-qualified
/// mangled symbols, and compute a full transitive SHA-256 `source_digest`.
pub fn load_program_with_mod_cache(
    entry: &Path,
    stdlib_override: Option<&Path>,
    include_dirs: &[PathBuf],
) -> Result<DriverLoadOutput, (Vec<Diagnostic>, SourceMap)> {
    let loaded = load_program_from_file_with_includes(entry, stdlib_override, include_dirs)?;

    let mut combined = Vec::new();
    let mut src_by_path: HashMap<String, &str> = HashMap::with_capacity(loaded.source_map.files.len());
    for sf in &loaded.source_map.files {
        combined.extend_from_slice(sf.path.as_bytes());
        combined.push(0);
        combined.extend_from_slice(sf.source.as_bytes());
        combined.push(0);
        src_by_path.insert(sf.path.clone(), sf.source.as_str());
    }
    let source_digest = sha256(&combined);

    let mut rmeta_units = Vec::with_capacity(loaded.topo_files.len());
    let mut symbol_table = HierarchicalSymbolTable::new();
    let mut seen_mod_paths: HashMap<Vec<String>, usize> = HashMap::new();

    for (mi, path) in loaded.topo_files.iter().enumerate() {
        let key_str = path.display().to_string();
        let raw_src = match src_by_path.get(&key_str).copied() {
            Some(s) => s,
            None => continue,
        };
        let norm = normalize_use_imports(raw_src);
        let Ok(toks) = lex_with_file(&norm, mi as u32) else {
            continue;
        };
        let Ok(ast) = parse_with_file(&norm, &toks, mi as u32) else {
            continue;
        };

        let file_stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("mod")
            .to_string();
        let mut mod_segs: Vec<String> = ast
            .module_name
            .split("::")
            .filter(|seg| !seg.is_empty())
            .map(|seg| seg.to_string())
            .collect();
        if mod_segs.is_empty() {
            mod_segs.push(file_stem.clone());
        }
        let dup_cnt = seen_mod_paths.entry(mod_segs.clone()).or_insert(0);
        if *dup_cnt > 0 {
            mod_segs.push(format!("m{}", mi));
        }
        *dup_cnt += 1;

        let deps: Vec<Vec<String>> = ast.imports.iter().map(|imp| imp.path.clone()).collect();
        let mut exports = Vec::with_capacity(ast.funcs.len() + ast.consts.len());
        let mut seen_locals = std::collections::HashSet::new();
        for f in &ast.funcs {
            if !seen_locals.insert(f.name.clone()) {
                continue;
            }
            let sig_str = format!(
                "fn {}({:?})->{:?}",
                f.name,
                f.params.iter().map(|p| &p.ty.name).collect::<Vec<_>>(),
                f.ret.name
            );
            let body_str = format!("{}|{}|stmts={}", ast.module_name, f.name, f.body.len());
            exports.push(ModuleSymbol {
                local_name: f.name.clone(),
                mangled_name: mangle_symbol(&mod_segs, &f.name),
                vis: Visibility::Public,
                sig_fingerprint: sha256(sig_str.as_bytes()),
                body_fingerprint: sha256(body_str.as_bytes()),
            });
        }
        for c in &ast.consts {
            if !seen_locals.insert(c.name.clone()) {
                continue;
            }
            let sig_str = format!("const {}:{}", c.name, c.ty.name);
            exports.push(ModuleSymbol {
                local_name: c.name.clone(),
                mangled_name: mangle_symbol(&mod_segs, &c.name),
                vis: Visibility::Public,
                sig_fingerprint: sha256(sig_str.as_bytes()),
                body_fingerprint: sha256(raw_src.as_bytes()),
            });
        }

        let unit = RmetaUnit::build(mod_segs, deps, exports);
        let _ = symbol_table.insert_unit(&unit);
        rmeta_units.push(unit);
    }

    let unique_mangled_symbols = symbol_table.unique_mangled_count();
    Ok(DriverLoadOutput {
        loaded,
        rmeta_units,
        symbol_table,
        unique_mangled_symbols,
        source_digest,
    })
}

/// Live driver wrapper over `MmapSlabCache` (`RSNCV34` single-file `mmap` cache) for `.rmeta`
/// metadata units and compiled ELF64 build artifacts.
pub struct DriverSlabStore {
    slab: MmapSlabCache,
}

impl DriverSlabStore {
    pub const SLAB_FILENAME: &'static str = "raisin_driver_rsncv34.slab";

    /// Open or create `<cache_dir>/raisin_driver_rsncv34.slab` (`RSNCV34` mmap slab).
    pub fn open(cache_dir: &Path) -> Result<Self, String> {
        std::fs::create_dir_all(cache_dir)
            .map_err(|e| format!("create cache dir {}: {}", cache_dir.display(), e))?;
        let slab_path = cache_dir.join(Self::SLAB_FILENAME);
        let slab = MmapSlabCache::open_or_create(&slab_path, 1024, 16 * 1024 * 1024)?;
        Ok(Self { slab })
    }

    pub fn get_artifact(&self, key: &[u8; 32]) -> Result<Option<Vec<u8>>, String> {
        self.slab.get(key)
    }

    pub fn put_artifact(&mut self, key: &[u8; 32], bytes: &[u8]) -> Result<(), String> {
        self.slab.put(key, bytes)
    }

    /// Persist every `.rmeta` unit into the `RSNCV34` slab cache (round-trip verifiable via `RmetaUnit::from_bytes`).
    pub fn put_rmeta_units(&mut self, units: &[RmetaUnit]) -> Result<usize, String> {
        let mut stored = 0usize;
        for u in units {
            let mut key_in = Vec::with_capacity(40);
            key_in.extend_from_slice(b"rmeta|");
            key_in.extend_from_slice(&u.full_impl_hash);
            let key = sha256(&key_in);
            let raw = u.to_bytes();
            self.slab.put(&key, &raw)?;
            stored += 1;
        }
        Ok(stored)
    }

    pub fn entry_count(&self) -> u64 {
        self.slab.entry_count()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn driver_wire_loads_multi_root_imports_mangles_and_caches_in_rsncv34_slab() {
        let base = std::env::temp_dir().join(format!("rsn_z_015_driver_wire_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let inc1 = base.join("inc1");
        let inc2 = base.join("inc2");
        let cdir = base.join("cache");
        std::fs::create_dir_all(inc1.join("foo")).unwrap();
        std::fs::create_dir_all(inc2.join("bar")).unwrap();

        std::fs::write(
            inc1.join("foo/math.rsn"),
            "module foo::math;\nfn helper(v: u64) -> u64 effect(pure) { return v +% 11u64; }\n",
        )
        .unwrap();
        std::fs::write(
            inc2.join("bar/math.rsn"),
            "module bar::math;\nfn helper(v: u64) -> u64 effect(pure) { return v +% 22u64; }\n",
        )
        .unwrap();
        let entry = base.join("main.rsn");
        std::fs::write(
            &entry,
            "module entry_app;\nimport foo::math;\nuse bar::math;\nfn main() -> u64 effect(pure) { return foo::math::helper(1u64) +% bar::math::helper(2u64); }\n",
        )
        .unwrap();

        let out = load_program_with_mod_cache(&entry, None, &[inc1.clone(), inc2.clone()])
            .expect("driver_wire multi-root load");
        assert_eq!(out.rmeta_units.len(), 3);
        assert!(out.unique_mangled_symbols >= 3);

        // Cache key MUST distinguish `--lang-note` tags!
        let k_raisin = compute_driver_cache_key(&out.source_digest, "O3", "Avx2", false, "RAISIN_V04", 0);
        let k_vuro = compute_driver_cache_key(&out.source_digest, "O3", "Avx2", false, "VURO_V16_BRIDGE", 0);
        assert_ne!(k_raisin.digest, k_vuro.digest);

        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            let mut store = DriverSlabStore::open(&cdir).expect("open RSNCV34 slab");
            let stored_rmeta = store.put_rmeta_units(&out.rmeta_units).expect("store rmeta");
            assert_eq!(stored_rmeta, 3);
            let fake_elf = b"\x7fELF_RSN_Z_015_DRIVER_CACHE_TEST";
            store.put_artifact(&k_raisin.digest, fake_elf).expect("put artifact");
            assert_eq!(store.get_artifact(&k_raisin.digest).unwrap().as_deref(), Some(fake_elf.as_slice()));
            assert!(store.get_artifact(&k_vuro.digest).unwrap().is_none());
        }

        let _ = std::fs::remove_dir_all(&base);
    }
}
