// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Systems compound types: fixed-size `[T; N]`, C structs, untagged C unions,
//! tagged C-compatible unions, Law-1 recursive value-cycle detection, and `SysTypeRegistry` (RSN-Z-002).

use crate::diag::{Diagnostic, Span};
use crate::mir::{MirType, MAX_CANONICAL_LEN};
use crate::types_sys::ptr_mmio::{MmioPtrType, RawPtrType};
use crate::types_sys::scalar::SysScalar;
use std::collections::{BTreeMap, BTreeSet};

/// Representation attribute controlling C/kernel-UAPI memory layout (consumed by `abi_layout`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReprKind {
    /// Standard C11/ABI natural alignment and field ordering (`@repr(C)`).
    C,
    /// Packed layout (`@repr(packed)` => align 1, or `@repr(packed(N))` => cap align at N).
    Packed(u32),
    /// Over-aligned C layout (`@repr(align(N))` / `@repr(C, align(N))`, N power of two).
    CAlign(u32),
    /// Single-field transparent wrapper (`@repr(transparent)`).
    Transparent,
    /// Linux UAPI `EPOLL_PACKED`: packed(1) on x86-64 SysV, natural C on AArch64/RV64.
    TargetPackedX86,
}

impl ReprKind {
    pub fn validate(self, span: Span) -> Result<Self, Diagnostic> {
        match self {
            Self::Packed(n) | Self::CAlign(n) => {
                if n == 0 || !n.is_power_of_two() || n > 4096 {
                    return Err(Diagnostic::err(
                        "E_REPR_INVALID_ALIGN",
                        format!("@repr alignment/pack {} must be a power of two in 1..=4096", n),
                        span,
                    ));
                }
                Ok(self)
            }
            other => Ok(other),
        }
    }
}

/// Complete systems type tree (strict superset of `raisin_core::mir::MirType`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SysType {
    Scalar(SysScalar),
    RawPtr(RawPtrType),
    MmioPtr(MmioPtrType),
    FixedArray { elem: Box<SysType>, len: usize },
    Struct(String),
    Union(String),
    TaggedUnion(String),
    CoreMir(MirType),
}

impl SysType {
    pub fn from_mir_type(m: &MirType) -> Self {
        match m {
            MirType::Prim(p) => Self::Scalar(SysScalar::from_core_prim(*p)),
            MirType::Struct(name) => Self::Struct(name.clone()),
            other => Self::CoreMir(other.clone()),
        }
    }

    pub fn is_pointer(&self) -> bool {
        matches!(self, Self::RawPtr(_) | Self::MmioPtr(_))
    }

    pub fn is_volatile(&self) -> bool {
        matches!(self, Self::MmioPtr(_))
    }

    pub fn fixed_array(elem: SysType, len: usize, span: Span) -> Result<Self, Diagnostic> {
        if (len as u64) > MAX_CANONICAL_LEN {
            return Err(Diagnostic::err(
                "E_ARRAY_LEN_OVERFLOW",
                format!("fixed array length {} exceeds MAX_CANONICAL_LEN", len),
                span,
            ));
        }
        Ok(Self::FixedArray {
            elem: Box::new(elem),
            len,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SysFieldDef {
    pub name: String,
    pub ty: SysType,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SysStructDef {
    pub name: String,
    pub repr: ReprKind,
    pub fields: Vec<SysFieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SysUnionDef {
    pub name: String,
    pub repr: ReprKind,
    pub fields: Vec<SysFieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaggedVariant {
    pub name: String,
    pub discriminant: u64,
    pub payload: SysType,
    pub span: Span,
}

/// Tagged C-compatible union: laid out in C ABI as
/// `struct { <tag_ty> tag; union { <variants...> } payload; }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SysTaggedUnionDef {
    pub name: String,
    pub tag_ty: SysScalar,
    pub repr: ReprKind,
    pub variants: Vec<TaggedVariant>,
    pub span: Span,
}

/// Central registry of all systems structs, unions, and tagged C unions with Law-1 validation.
#[derive(Debug, Default, Clone)]
pub struct SysTypeRegistry {
    pub structs: BTreeMap<String, SysStructDef>,
    pub unions: BTreeMap<String, SysUnionDef>,
    pub tagged_unions: BTreeMap<String, SysTaggedUnionDef>,
}

impl SysTypeRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register_struct(&mut self, def: SysStructDef) -> Result<(), Diagnostic> {
        def.repr.validate(def.span)?;
        if self.has_type_name(&def.name) {
            return Err(Diagnostic::err(
                "E_DUP_TYPE_DEF",
                format!("duplicate systems type definition '{}'", def.name),
                def.span,
            ));
        }
        let mut seen = BTreeSet::new();
        for f in &def.fields {
            if !seen.insert(f.name.clone()) {
                return Err(Diagnostic::err(
                    "E_DUP_FIELD",
                    format!("duplicate field '{}' in struct '{}'", f.name, def.name),
                    f.span,
                ));
            }
        }
        if matches!(def.repr, ReprKind::Transparent) && def.fields.len() != 1 {
            return Err(Diagnostic::err(
                "E_REPR_TRANSPARENT_ARITY",
                format!(
                    "@repr(transparent) struct '{}' must have exactly 1 field, found {}",
                    def.name,
                    def.fields.len()
                ),
                def.span,
            ));
        }
        self.structs.insert(def.name.clone(), def);
        Ok(())
    }

    pub fn register_union(&mut self, def: SysUnionDef) -> Result<(), Diagnostic> {
        def.repr.validate(def.span)?;
        if self.has_type_name(&def.name) {
            return Err(Diagnostic::err(
                "E_DUP_TYPE_DEF",
                format!("duplicate systems type definition '{}'", def.name),
                def.span,
            ));
        }
        if def.fields.is_empty() {
            return Err(Diagnostic::err(
                "E_EMPTY_UNION",
                format!("C union '{}' must declare at least one field", def.name),
                def.span,
            ));
        }
        let mut seen = BTreeSet::new();
        for f in &def.fields {
            if !seen.insert(f.name.clone()) {
                return Err(Diagnostic::err(
                    "E_DUP_FIELD",
                    format!("duplicate field '{}' in union '{}'", f.name, def.name),
                    f.span,
                ));
            }
        }
        self.unions.insert(def.name.clone(), def);
        Ok(())
    }

    pub fn register_tagged_union(&mut self, def: SysTaggedUnionDef) -> Result<(), Diagnostic> {
        def.repr.validate(def.span)?;
        if !def.tag_ty.is_int() {
            return Err(Diagnostic::err(
                "E_TAGGED_UNION_BAD_TAG",
                format!(
                    "tagged union '{}' tag must be an integer scalar, got '{}'",
                    def.name,
                    def.tag_ty.canonical_name()
                ),
                def.span,
            ));
        }
        if self.has_type_name(&def.name) {
            return Err(Diagnostic::err(
                "E_DUP_TYPE_DEF",
                format!("duplicate systems type definition '{}'", def.name),
                def.span,
            ));
        }
        if def.variants.is_empty() {
            return Err(Diagnostic::err(
                "E_EMPTY_TAGGED_UNION",
                format!("tagged union '{}' must declare at least one variant", def.name),
                def.span,
            ));
        }
        let mut seen_names = BTreeSet::new();
        let mut seen_disc = BTreeSet::new();
        for v in &def.variants {
            if !seen_names.insert(v.name.clone()) {
                return Err(Diagnostic::err(
                    "E_DUP_VARIANT",
                    format!("duplicate variant '{}' in tagged union '{}'", v.name, def.name),
                    v.span,
                ));
            }
            if !seen_disc.insert(v.discriminant) {
                return Err(Diagnostic::err(
                    "E_DUP_DISCRIMINANT",
                    format!(
                        "duplicate discriminant {} in tagged union '{}'",
                        v.discriminant, def.name
                    ),
                    v.span,
                ));
            }
        }
        self.tagged_unions.insert(def.name.clone(), def);
        Ok(())
    }

    pub fn has_type_name(&self, name: &str) -> bool {
        self.structs.contains_key(name)
            || self.unions.contains_key(name)
            || self.tagged_unions.contains_key(name)
    }

    /// Validates all named references exist AND enforces Law-1 acyclicity across value containment
    /// (`RawPtr<T>` and `MmioPtr<T>` legitimately break recursion for linked lists/kernel nodes!).
    pub fn validate_all(&self) -> Result<(), Vec<Diagnostic>> {
        let mut errs = Vec::new();
        for s in self.structs.values() {
            for f in &s.fields {
                self.check_refs(&f.ty, f.span, &mut errs);
            }
        }
        for u in self.unions.values() {
            for f in &u.fields {
                self.check_refs(&f.ty, f.span, &mut errs);
            }
        }
        for tu in self.tagged_unions.values() {
            for v in &tu.variants {
                self.check_refs(&v.payload, v.span, &mut errs);
            }
        }
        if !errs.is_empty() {
            return Err(errs);
        }

        let mut visiting = BTreeSet::new();
        let mut visited = BTreeSet::new();
        for name in self
            .structs
            .keys()
            .chain(self.unions.keys())
            .chain(self.tagged_unions.keys())
        {
            if let Err(d) = self.dfs_cycle(name, &mut visiting, &mut visited) {
                errs.push(d);
            }
        }
        if errs.is_empty() {
            Ok(())
        } else {
            Err(errs)
        }
    }

    fn check_refs(&self, ty: &SysType, span: Span, errs: &mut Vec<Diagnostic>) {
        match ty {
            SysType::Scalar(_) | SysType::MmioPtr(_) | SysType::CoreMir(_) => {}
            SysType::RawPtr(rp) => {
                // Allow forward/recursive named references behind raw pointers, only verify existence.
                self.check_refs(&rp.pointee, span, errs);
            }
            SysType::FixedArray { elem, .. } => self.check_refs(elem, span, errs),
            SysType::Struct(n) | SysType::Union(n) | SysType::TaggedUnion(n) => {
                if !self.has_type_name(n) {
                    errs.push(Diagnostic::err(
                        "E_UNKNOWN_SYS_TYPE",
                        format!("unknown systems type '{}'", n),
                        span,
                    ));
                }
            }
        }
    }

    fn dfs_cycle(
        &self,
        name: &str,
        visiting: &mut BTreeSet<String>,
        visited: &mut BTreeSet<String>,
    ) -> Result<(), Diagnostic> {
        if visited.contains(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            let span = self
                .structs
                .get(name)
                .map(|s| s.span)
                .or_else(|| self.unions.get(name).map(|u| u.span))
                .or_else(|| self.tagged_unions.get(name).map(|t| t.span))
                .unwrap_or_default();
            return Err(Diagnostic::err(
                "E_LAW1_RECURSIVE_SYS_TYPE",
                format!(
                    "recursive by-value systems type '{}' has infinite size (break cycle with RawPtr<{}>)",
                    name, name
                ),
                span,
            ));
        }
        let mut children = Vec::new();
        if let Some(s) = self.structs.get(name) {
            for f in &s.fields {
                collect_by_value_refs(&f.ty, &mut children);
            }
        } else if let Some(u) = self.unions.get(name) {
            for f in &u.fields {
                collect_by_value_refs(&f.ty, &mut children);
            }
        } else if let Some(t) = self.tagged_unions.get(name) {
            for v in &t.variants {
                collect_by_value_refs(&v.payload, &mut children);
            }
        }
        for child in children {
            self.dfs_cycle(&child, visiting, visited)?;
        }
        visiting.remove(name);
        visited.insert(name.to_string());
        Ok(())
    }
}

fn collect_by_value_refs(ty: &SysType, out: &mut Vec<String>) {
    match ty {
        SysType::Scalar(_) | SysType::RawPtr(_) | SysType::MmioPtr(_) | SysType::CoreMir(_) => {}
        SysType::FixedArray { elem, .. } => collect_by_value_refs(elem, out),
        SysType::Struct(n) | SysType::Union(n) | SysType::TaggedUnion(n) => out.push(n.clone()),
    }
}
