// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Hierarchical Symbol Mangling (`_ZN...E`), `pub`/private Visibility Enforcement,
//! and Separate `.rmeta` Interface Serialization with Incremental Public-ABI Hashing (RSN-Z-007).

use crate::sha256_zero::sha256;
use raisin_core::diag::{Diagnostic, Span};
use std::collections::BTreeMap;

pub const RMETA_MAGIC: &[u8; 8] = b"RMETA04\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Visibility {
    Public,
    Private,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleSymbol {
    pub local_name: String,
    pub mangled_name: String,
    pub vis: Visibility,
    pub sig_fingerprint: [u8; 32],
    pub body_fingerprint: [u8; 32],
}

/// Deterministic hierarchical mangling eliminating flat unqualified F03 collisions:
/// `["zroid", "audio", "pcm"]` + `"init"` -> `_ZN5zroid5audio3pcm4initE`.
pub fn mangle_symbol(module_path: &[String], local_name: &str) -> String {
    let mut out = String::from("_ZN");
    for seg in module_path {
        out.push_str(&seg.len().to_string());
        out.push_str(seg);
    }
    out.push_str(&local_name.len().to_string());
    out.push_str(local_name);
    out.push('E');
    out
}

/// Separate compilation unit interface metadata (`.rmeta`) consumed by downstream modules
/// without re-parsing upstream `.rsn` implementation bodies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RmetaUnit {
    pub module_path: Vec<String>,
    pub deps: Vec<Vec<String>>,
    pub exports: Vec<ModuleSymbol>,
    pub public_abi_hash: [u8; 32],
    pub full_impl_hash: [u8; 32],
}

impl RmetaUnit {
    pub fn build(module_path: Vec<String>, deps: Vec<Vec<String>>, symbols: Vec<ModuleSymbol>) -> Self {
        let mut pub_buf = Vec::new();
        let mut full_buf = Vec::new();
        for seg in &module_path {
            pub_buf.extend_from_slice(seg.as_bytes());
            pub_buf.push(0);
            full_buf.extend_from_slice(seg.as_bytes());
            full_buf.push(0);
        }
        let mut sorted = symbols;
        sorted.sort_by(|a, b| a.mangled_name.cmp(&b.mangled_name));
        for sym in &sorted {
            full_buf.extend_from_slice(sym.mangled_name.as_bytes());
            full_buf.extend_from_slice(&sym.sig_fingerprint);
            full_buf.extend_from_slice(&sym.body_fingerprint);
            if sym.vis == Visibility::Public {
                pub_buf.extend_from_slice(sym.mangled_name.as_bytes());
                pub_buf.extend_from_slice(&sym.sig_fingerprint);
            }
        }
        let public_abi_hash = sha256(&pub_buf);
        let full_impl_hash = sha256(&full_buf);
        Self {
            module_path,
            deps,
            exports: sorted,
            public_abi_hash,
            full_impl_hash,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(RMETA_MAGIC);
        out.extend_from_slice(&self.public_abi_hash);
        out.extend_from_slice(&self.full_impl_hash);
        write_str_vec(&mut out, &self.module_path);
        out.extend_from_slice(&(self.deps.len() as u32).to_le_bytes());
        for d in &self.deps {
            write_str_vec(&mut out, d);
        }
        out.extend_from_slice(&(self.exports.len() as u32).to_le_bytes());
        for sym in &self.exports {
            write_str(&mut out, &sym.local_name);
            write_str(&mut out, &sym.mangled_name);
            out.push(if sym.vis == Visibility::Public { 1 } else { 0 });
            out.extend_from_slice(&sym.sig_fingerprint);
            out.extend_from_slice(&sym.body_fingerprint);
        }
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, String> {
        if raw.len() < 8 + 64 || &raw[0..8] != RMETA_MAGIC {
            return Err("invalid .rmeta header magic".to_string());
        }
        let mut cur = 8usize;
        let public_abi_hash: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
        cur += 32;
        let full_impl_hash: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
        cur += 32;
        let module_path = read_str_vec(raw, &mut cur)?;
        let dep_cnt = read_u32(raw, &mut cur)? as usize;
        let mut deps = Vec::with_capacity(dep_cnt);
        for _ in 0..dep_cnt {
            deps.push(read_str_vec(raw, &mut cur)?);
        }
        let exp_cnt = read_u32(raw, &mut cur)? as usize;
        let mut exports = Vec::with_capacity(exp_cnt);
        for _ in 0..exp_cnt {
            let local_name = read_str(raw, &mut cur)?;
            let mangled_name = read_str(raw, &mut cur)?;
            if cur >= raw.len() {
                return Err("truncated .rmeta vis".to_string());
            }
            let vis = if raw[cur] == 1 { Visibility::Public } else { Visibility::Private };
            cur += 1;
            if cur + 64 > raw.len() {
                return Err("truncated .rmeta hashes".to_string());
            }
            let sig_fingerprint: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
            cur += 32;
            let body_fingerprint: [u8; 32] = raw[cur..cur + 32].try_into().unwrap();
            cur += 32;
            exports.push(ModuleSymbol {
                local_name,
                mangled_name,
                vis,
                sig_fingerprint,
                body_fingerprint,
            });
        }
        Ok(Self {
            module_path,
            deps,
            exports,
            public_abi_hash,
            full_impl_hash,
        })
    }
}

/// Workspace-wide hierarchical symbol table enforcing zero collisions and `pub`/private access.
#[derive(Debug, Default)]
pub struct HierarchicalSymbolTable {
    by_module: BTreeMap<Vec<String>, BTreeMap<String, ModuleSymbol>>,
    by_mangled: BTreeMap<String, Vec<String>>,
}

impl HierarchicalSymbolTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert_unit(&mut self, unit: &RmetaUnit) -> Result<(), Diagnostic> {
        let mod_entry = self.by_module.entry(unit.module_path.clone()).or_default();
        for sym in &unit.exports {
            if let Some(prev_mod) = self.by_mangled.get(&sym.mangled_name) {
                if prev_mod != &unit.module_path {
                    return Err(Diagnostic::err(
                        "E_MANGLED_COLLISION",
                        format!("duplicate mangled symbol '{}'", sym.mangled_name),
                        Span::default(),
                    ));
                }
            }
            self.by_mangled
                .insert(sym.mangled_name.clone(), unit.module_path.clone());
            mod_entry.insert(sym.local_name.clone(), sym.clone());
        }
        Ok(())
    }

    pub fn resolve_call(
        &self,
        caller_mod: &[String],
        target_mod: &[String],
        local_name: &str,
        span: Span,
    ) -> Result<&ModuleSymbol, Diagnostic> {
        let Some(tbl) = self.by_module.get(target_mod) else {
            return Err(Diagnostic::err(
                "E_UNKNOWN_MODULE",
                format!("unknown module '{}'", target_mod.join("::")),
                span,
            ));
        };
        let Some(sym) = tbl.get(local_name) else {
            return Err(Diagnostic::err(
                "E_UNKNOWN_SYMBOL",
                format!("symbol '{}' not found in '{}'", local_name, target_mod.join("::")),
                span,
            ));
        };
        if sym.vis == Visibility::Private && caller_mod != target_mod {
            return Err(Diagnostic::err(
                "E_VIS_PRIVATE",
                format!(
                    "symbol '{}::{}' is private and cannot be called from '{}'",
                    target_mod.join("::"),
                    local_name,
                    caller_mod.join("::")
                ),
                span,
            ));
        }
        Ok(sym)
    }

    pub fn unique_mangled_count(&self) -> usize {
        self.by_mangled.len()
    }
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

fn write_str_vec(out: &mut Vec<u8>, v: &[String]) {
    out.extend_from_slice(&(v.len() as u32).to_le_bytes());
    for s in v {
        write_str(out, s);
    }
}

fn read_u32(raw: &[u8], cur: &mut usize) -> Result<u32, String> {
    if *cur + 4 > raw.len() {
        return Err("truncated u32".to_string());
    }
    let v = u32::from_le_bytes(raw[*cur..*cur + 4].try_into().unwrap());
    *cur += 4;
    Ok(v)
}

fn read_str(raw: &[u8], cur: &mut usize) -> Result<String, String> {
    let n = read_u32(raw, cur)? as usize;
    if *cur + n > raw.len() {
        return Err("truncated string".to_string());
    }
    let s = std::str::from_utf8(&raw[*cur..*cur + n])
        .map_err(|e| format!("utf8: {}", e))?
        .to_string();
    *cur += n;
    Ok(s)
}

fn read_str_vec(raw: &[u8], cur: &mut usize) -> Result<Vec<String>, String> {
    let n = read_u32(raw, cur)? as usize;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(read_str(raw, cur)?);
    }
    Ok(out)
}
