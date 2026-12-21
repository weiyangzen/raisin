// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `Table DisjointCheck` (`F25`) Multi-Column SoA Lowering & Static-Dispatch
//! Monomorphized `trait` Resolver (zero dynamic vtables) (RSN-Z-008).

use raisin_core::diag::{Diagnostic, Span};
use raisin_core::mir::SoaLayout;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TableColSpan {
    pub col_index: u32,
    pub base_addr: u64,
    pub byte_len: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DisjointColumnCheck {
    pub col_a: u32,
    pub col_b: u32,
    pub stride_a: u64,
    pub stride_b: u64,
}

/// Lowers `MirInst::DisjointCheck { a, b }` on two Auto-SoA `Table<S>` descriptors into
/// exact per-column non-overlap range guards (`F25`).
pub fn lower_table_disjoint_checks(layout_a: &SoaLayout, layout_b: &SoaLayout) -> Vec<DisjointColumnCheck> {
    let mut checks = Vec::with_capacity(layout_a.columns.len() * layout_b.columns.len());
    for ca in &layout_a.columns {
        for cb in &layout_b.columns {
            checks.push(DisjointColumnCheck {
                col_a: ca.col_index,
                col_b: cb.col_index,
                stride_a: ca.elem.byte_size() as u64,
                stride_b: cb.elem.byte_size() as u64,
            });
        }
    }
    checks
}

/// Runtime / RefEval oracle verifying all column address ranges `[base, base+len)` of table A
/// are strictly disjoint from every column of table B (traps with `TRAP_TABLE_ALIAS` on overlap!).
pub fn verify_table_columns_disjoint(
    cols_a: &[TableColSpan],
    cols_b: &[TableColSpan],
) -> Result<(), String> {
    for ca in cols_a {
        let a_end = ca.base_addr.checked_add(ca.byte_len).ok_or("addr overflow A")?;
        for cb in cols_b {
            let b_end = cb.base_addr.checked_add(cb.byte_len).ok_or("addr overflow B")?;
            let disjoint = (a_end <= cb.base_addr) || (b_end <= ca.base_addr);
            if !disjoint {
                return Err(format!(
                    "TRAP_TABLE_ALIAS: col {} [0x{:x}, 0x{:x}) overlaps col {} [0x{:x}, 0x{:x})",
                    ca.col_index, ca.base_addr, a_end, cb.col_index, cb.base_addr, b_end
                ));
            }
        }
    }
    Ok(())
}

// ============================================================================
// Zero-Vtable Monomorphized Trait Registry & Static Dispatch Resolver
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitMethodSig {
    pub name: String,
    pub param_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitDef {
    pub name: String,
    pub methods: Vec<TraitMethodSig>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitImpl {
    pub trait_name: String,
    pub target_type: String,
    pub implemented_methods: BTreeMap<String, String>,
    pub span: Span,
}

#[derive(Debug, Default)]
pub struct MonoTraitRegistry {
    traits: BTreeMap<String, TraitDef>,
    impls: BTreeMap<(String, String), TraitImpl>,
}

impl MonoTraitRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn define_trait(&mut self, def: TraitDef) -> Result<(), Diagnostic> {
        if self.traits.contains_key(&def.name) {
            return Err(Diagnostic::err(
                "E_DUP_TRAIT",
                format!("duplicate trait '{}'", def.name),
                def.span,
            ));
        }
        self.traits.insert(def.name.clone(), def);
        Ok(())
    }

    pub fn register_impl(&mut self, imp: TraitImpl) -> Result<(), Diagnostic> {
        let Some(tdef) = self.traits.get(&imp.trait_name) else {
            return Err(Diagnostic::err(
                "E_UNKNOWN_TRAIT",
                format!("cannot impl unknown trait '{}'", imp.trait_name),
                imp.span,
            ));
        };
        let key = (imp.trait_name.clone(), imp.target_type.clone());
        if self.impls.contains_key(&key) {
            return Err(Diagnostic::err(
                "E_OVERLAPPING_TRAIT_IMPL",
                format!("overlapping impl {} for {}", imp.trait_name, imp.target_type),
                imp.span,
            ));
        }
        let required: BTreeSet<&str> = tdef.methods.iter().map(|m| m.name.as_str()).collect();
        for req in required {
            if !imp.implemented_methods.contains_key(req) {
                return Err(Diagnostic::err(
                    "E_TRAIT_MISSING_METHOD",
                    format!(
                        "impl {} for {} is missing required method '{}'",
                        imp.trait_name, imp.target_type, req
                    ),
                    imp.span,
                ));
            }
        }
        self.impls.insert(key, imp);
        Ok(())
    }

    /// Resolves a static-dispatch call `<T as Trait>::method` into a unique monomorphized symbol
    /// with zero vtable indirection.
    pub fn resolve_static_call(
        &self,
        trait_name: &str,
        concrete_type: &str,
        method: &str,
        span: Span,
    ) -> Result<String, Diagnostic> {
        let key = (trait_name.to_string(), concrete_type.to_string());
        let Some(imp) = self.impls.get(&key) else {
            return Err(Diagnostic::err(
                "E_TRAIT_UNIMPLEMENTED",
                format!("type '{}' does not implement trait '{}'", concrete_type, trait_name),
                span,
            ));
        };
        let Some(body_sym) = imp.implemented_methods.get(method) else {
            return Err(Diagnostic::err(
                "E_TRAIT_UNKNOWN_METHOD",
                format!("trait '{}' has no method '{}'", trait_name, method),
                span,
            ));
        };
        Ok(format!(
            "_ZT{}_for_{}_{}__{}",
            trait_name, concrete_type, method, body_sym
        ))
    }
}
