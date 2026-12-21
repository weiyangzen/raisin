// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Exact `@repr(C)`, `@repr(packed)`, `@repr(align(N))`, `[T; N]`, and C-union ABI layout engine
//! replacing uniform 8-byte struct slot lowering across x86-64, AArch64, and RV64 (RSN-Z-003).

use crate::abi_layout::target_abi::{classify_aggregate_pass, AbiPassClass, TargetAbi};
use crate::diag::{Diagnostic, Span};
use crate::mir::MAX_CANONICAL_LEN;
use crate::types_sys::compound::{ReprKind, SysFieldDef, SysType, SysTypeRegistry};
use crate::types_sys::scalar::SysScalar;
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldLayout {
    pub name: String,
    pub ty: SysType,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
    pub padding_before: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeLayout {
    pub target: TargetAbi,
    pub size: u64,
    pub align: u64,
    pub stride: u64,
    pub tail_padding: u64,
    pub is_packed: bool,
    pub is_union: bool,
    pub fields: Vec<FieldLayout>,
}

impl TypeLayout {
    pub fn field(&self, name: &str) -> Option<&FieldLayout> {
        self.fields.iter().find(|f| f.name == name)
    }

    pub fn pass_class(&self) -> AbiPassClass {
        let all_f32 = !self.fields.is_empty()
            && self
                .fields
                .iter()
                .all(|f| matches!(f.ty, SysType::Scalar(SysScalar::F32)));
        classify_aggregate_pass(self.target, self.size, self.align, all_f32, self.fields.len())
    }
}

/// Exact byte-level field load/store lowering descriptor (replaces `lower_x86.rs:55-82` uniform 8B slots).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredFieldAccess {
    pub field_name: String,
    pub byte_offset: u64,
    pub access_bytes: u64,
    pub natural_align: u64,
    pub requires_unaligned_access: bool,
    pub is_volatile: bool,
}

/// Recursive memoized C11/ABI layout engine over a `SysTypeRegistry`.
#[derive(Debug, Clone)]
pub struct AbiLayoutEngine<'a> {
    pub target: TargetAbi,
    pub reg: &'a SysTypeRegistry,
    cache: BTreeMap<String, TypeLayout>,
}

impl<'a> AbiLayoutEngine<'a> {
    pub fn new(target: TargetAbi, reg: &'a SysTypeRegistry) -> Self {
        Self {
            target,
            reg,
            cache: BTreeMap::new(),
        }
    }

    pub fn layout_of_named(&mut self, name: &str) -> Result<TypeLayout, Diagnostic> {
        if let Some(cached) = self.cache.get(name) {
            return Ok(cached.clone());
        }
        let layout = if let Some(s) = self.reg.structs.get(name) {
            self.compute_struct_layout(&s.fields, s.repr, s.span)?
        } else if let Some(u) = self.reg.unions.get(name) {
            self.compute_union_layout(&u.fields, u.repr, u.span)?
        } else if let Some(tu) = self.reg.tagged_unions.get(name) {
            self.compute_tagged_union_layout(name, tu.tag_ty, tu.repr, tu.span)?
        } else {
            return Err(Diagnostic::err(
                "E_ABI_UNKNOWN_TYPE",
                format!("cannot compute ABI layout for unknown type '{}'", name),
                Span::default(),
            ));
        };
        self.cache.insert(name.to_string(), layout.clone());
        Ok(layout)
    }

    pub fn layout_of_type(&mut self, ty: &SysType) -> Result<TypeLayout, Diagnostic> {
        match ty {
            SysType::Scalar(sc) => {
                let sz = self.target.scalar_size(*sc);
                let al = self.target.scalar_align(*sc);
                Ok(TypeLayout {
                    target: self.target,
                    size: sz,
                    align: al,
                    stride: sz,
                    tail_padding: 0,
                    is_packed: false,
                    is_union: false,
                    fields: Vec::new(),
                })
            }
            SysType::RawPtr(_) | SysType::MmioPtr(_) => Ok(TypeLayout {
                target: self.target,
                size: self.target.pointer_size(),
                align: self.target.pointer_align(),
                stride: self.target.pointer_size(),
                tail_padding: 0,
                is_packed: false,
                is_union: false,
                fields: Vec::new(),
            }),
            SysType::FixedArray { elem, len } => {
                let el = self.layout_of_type(elem)?;
                let total = el.stride.checked_mul(*len as u64).ok_or_else(|| {
                    Diagnostic::err(
                        "E_ABI_ARRAY_OVERFLOW",
                        format!("array byte size overflow: {} * {}", el.stride, len),
                        Span::default(),
                    )
                })?;
                if total > MAX_CANONICAL_LEN {
                    return Err(Diagnostic::err(
                        "E_ABI_ARRAY_OVERFLOW",
                        format!("array byte size {} exceeds MAX_CANONICAL_LEN", total),
                        Span::default(),
                    ));
                }
                Ok(TypeLayout {
                    target: self.target,
                    size: total,
                    align: el.align,
                    stride: total,
                    tail_padding: 0,
                    is_packed: el.is_packed,
                    is_union: false,
                    fields: Vec::new(),
                })
            }
            SysType::Struct(n) | SysType::Union(n) | SysType::TaggedUnion(n) => {
                self.layout_of_named(n)
            }
            SysType::CoreMir(mt) => {
                let (sz, al) = match mt {
                    crate::mir::MirType::Prim(p) => {
                        let sc = SysScalar::from_core_prim(*p);
                        (self.target.scalar_size(sc), self.target.scalar_align(sc))
                    }
                    crate::mir::MirType::Slice { .. }
                    | crate::mir::MirType::MutSlice { .. }
                    | crate::mir::MirType::Table { .. } => (16, 8),
                    crate::mir::MirType::Simd(st) => {
                        let b = st.total_bytes() as u64;
                        (b, b.min(64).max(16))
                    }
                    crate::mir::MirType::Arena(_) => (24, 8),
                    crate::mir::MirType::Struct(sn) => return self.layout_of_named(sn),
                    crate::mir::MirType::Enum(_) => (16, 8),
                };
                Ok(TypeLayout {
                    target: self.target,
                    size: sz,
                    align: al,
                    stride: sz,
                    tail_padding: 0,
                    is_packed: false,
                    is_union: false,
                    fields: Vec::new(),
                })
            }
        }
    }

    pub fn sizeof(&mut self, name: &str) -> Result<u64, Diagnostic> {
        Ok(self.layout_of_named(name)?.size)
    }

    pub fn alignof(&mut self, name: &str) -> Result<u64, Diagnostic> {
        Ok(self.layout_of_named(name)?.align)
    }

    pub fn offsetof(&mut self, type_name: &str, field_name: &str) -> Result<u64, Diagnostic> {
        let lay = self.layout_of_named(type_name)?;
        lay.field(field_name)
            .map(|f| f.offset)
            .ok_or_else(|| {
                Diagnostic::err(
                    "E_ABI_NO_SUCH_FIELD",
                    format!("type '{}' has no field '{}'", type_name, field_name),
                    Span::default(),
                )
            })
    }

    /// Computes nested byte offset along a field path (e.g., `offsetof_path("v4l2_buffer", &["timestamp", "tv_usec"])`).
    pub fn offsetof_path(&mut self, root_type: &str, path: &[&str]) -> Result<u64, Diagnostic> {
        let mut cur_layout = self.layout_of_named(root_type)?;
        let mut total_off = 0u64;
        for (idx, seg) in path.iter().enumerate() {
            let f = cur_layout.field(seg).cloned().ok_or_else(|| {
                Diagnostic::err(
                    "E_ABI_NO_SUCH_FIELD",
                    format!("missing field '{}' at path segment {}", seg, idx),
                    Span::default(),
                )
            })?;
            total_off = total_off.checked_add(f.offset).ok_or_else(|| {
                Diagnostic::err("E_ABI_OFFSET_OVERFLOW", "nested offset overflow", Span::default())
            })?;
            if idx + 1 < path.len() {
                cur_layout = self.layout_of_type(&f.ty)?;
            }
        }
        Ok(total_off)
    }

    /// Generates exact non-uniform byte-width field lowering plans (replacing uniform 8B slots).
    pub fn lower_aggregate_plan(&mut self, name: &str) -> Result<Vec<LoweredFieldAccess>, Diagnostic> {
        let lay = self.layout_of_named(name)?;
        let mut plan = Vec::with_capacity(lay.fields.len());
        for f in &lay.fields {
            let unaligned = f.align > 1 && (f.offset % f.align != 0 || lay.is_packed);
            plan.push(LoweredFieldAccess {
                field_name: f.name.clone(),
                byte_offset: f.offset,
                access_bytes: f.size,
                natural_align: f.align,
                requires_unaligned_access: unaligned,
                is_volatile: f.ty.is_volatile(),
            });
        }
        Ok(plan)
    }

    fn effective_pack_and_min_align(&self, repr: ReprKind) -> (Option<u64>, u64) {
        match repr {
            ReprKind::C | ReprKind::Transparent => (None, 1),
            ReprKind::Packed(n) => (Some(n as u64), 1),
            ReprKind::CAlign(n) => (None, n as u64),
            ReprKind::TargetPackedX86 => {
                if self.target.epoll_is_packed() {
                    (Some(1), 1)
                } else {
                    (None, 1)
                }
            }
        }
    }

    fn compute_struct_layout(
        &mut self,
        fields: &[SysFieldDef],
        repr: ReprKind,
        span: Span,
    ) -> Result<TypeLayout, Diagnostic> {
        repr.validate(span)?;
        let (pack_cap, min_align) = self.effective_pack_and_min_align(repr);
        let mut cursor = 0u64;
        let mut max_align = min_align;
        let mut out_fields = Vec::with_capacity(fields.len());

        for f in fields {
            let fl = self.layout_of_type(&f.ty)?;
            let eff_align = match pack_cap {
                Some(cap) => fl.align.min(cap).max(1),
                None => fl.align.max(1),
            };
            let aligned_off = align_up(cursor, eff_align, span)?;
            let pad = aligned_off - cursor;
            cursor = aligned_off.checked_add(fl.size).ok_or_else(|| {
                Diagnostic::err("E_ABI_SIZE_OVERFLOW", "struct size overflow", f.span)
            })?;
            if eff_align > max_align {
                max_align = eff_align;
            }
            out_fields.push(FieldLayout {
                name: f.name.clone(),
                ty: f.ty.clone(),
                offset: aligned_off,
                size: fl.size,
                align: fl.align,
                padding_before: pad,
            });
        }

        let final_align = match pack_cap {
            Some(cap) => max_align.min(cap).max(min_align),
            None => max_align.max(min_align),
        };
        let final_size = align_up(cursor, final_align, span)?;
        let tail_padding = final_size - cursor;

        // Sanity invariant: struct fields must be non-overlapping and strictly within [0, final_size].
        for w in out_fields.windows(2) {
            debug_assert!(w[0].offset + w[0].size <= w[1].offset);
        }

        Ok(TypeLayout {
            target: self.target,
            size: final_size,
            align: final_align,
            stride: final_size,
            tail_padding,
            is_packed: pack_cap.is_some(),
            is_union: false,
            fields: out_fields,
        })
    }

    fn compute_union_layout(
        &mut self,
        fields: &[SysFieldDef],
        repr: ReprKind,
        span: Span,
    ) -> Result<TypeLayout, Diagnostic> {
        repr.validate(span)?;
        let (pack_cap, min_align) = self.effective_pack_and_min_align(repr);
        let mut max_size = 0u64;
        let mut max_align = min_align;
        let mut out_fields = Vec::with_capacity(fields.len());

        for f in fields {
            let fl = self.layout_of_type(&f.ty)?;
            let eff_align = match pack_cap {
                Some(cap) => fl.align.min(cap).max(1),
                None => fl.align.max(1),
            };
            max_size = max_size.max(fl.size);
            max_align = max_align.max(eff_align);
            out_fields.push(FieldLayout {
                name: f.name.clone(),
                ty: f.ty.clone(),
                offset: 0,
                size: fl.size,
                align: fl.align,
                padding_before: 0,
            });
        }
        let final_align = match pack_cap {
            Some(cap) => max_align.min(cap).max(min_align),
            None => max_align.max(min_align),
        };
        let final_size = align_up(max_size, final_align, span)?;
        Ok(TypeLayout {
            target: self.target,
            size: final_size,
            align: final_align,
            stride: final_size,
            tail_padding: final_size - max_size,
            is_packed: pack_cap.is_some(),
            is_union: true,
            fields: out_fields,
        })
    }

    fn compute_tagged_union_layout(
        &mut self,
        name: &str,
        tag_ty: SysScalar,
        repr: ReprKind,
        span: Span,
    ) -> Result<TypeLayout, Diagnostic> {
        repr.validate(span)?;
        let (pack_cap, min_align) = self.effective_pack_and_min_align(repr);
        let tu = self.reg.tagged_unions[name].clone();

        let tag_sz = self.target.scalar_size(tag_ty);
        let tag_al = match pack_cap {
            Some(cap) => self.target.scalar_align(tag_ty).min(cap).max(1),
            None => self.target.scalar_align(tag_ty),
        };

        let mut payload_max_sz = 0u64;
        let mut payload_max_al = 1u64;
        for v in &tu.variants {
            let vl = self.layout_of_type(&v.payload)?;
            let eff_al = match pack_cap {
                Some(cap) => vl.align.min(cap).max(1),
                None => vl.align.max(1),
            };
            payload_max_sz = payload_max_sz.max(vl.size);
            payload_max_al = payload_max_al.max(eff_al);
        }
        let payload_union_size = align_up(payload_max_sz, payload_max_al, span)?;
        let payload_off = align_up(tag_sz, payload_max_al, span)?;
        let struct_align = tag_al.max(payload_max_al).max(min_align);
        let total_raw = payload_off.checked_add(payload_union_size).ok_or_else(|| {
            Diagnostic::err("E_ABI_SIZE_OVERFLOW", "tagged union size overflow", span)
        })?;
        let final_size = align_up(total_raw, struct_align, span)?;

        let mut fields = Vec::with_capacity(1 + tu.variants.len());
        fields.push(FieldLayout {
            name: "__tag".to_string(),
            ty: SysType::Scalar(tag_ty),
            offset: 0,
            size: tag_sz,
            align: self.target.scalar_align(tag_ty),
            padding_before: 0,
        });
        for v in &tu.variants {
            let vl = self.layout_of_type(&v.payload)?;
            fields.push(FieldLayout {
                name: v.name.clone(),
                ty: v.payload.clone(),
                offset: payload_off,
                size: vl.size,
                align: vl.align,
                padding_before: payload_off - tag_sz,
            });
        }

        Ok(TypeLayout {
            target: self.target,
            size: final_size,
            align: struct_align,
            stride: final_size,
            tail_padding: final_size - total_raw,
            is_packed: pack_cap.is_some(),
            is_union: false,
            fields,
        })
    }
}

pub fn align_up(val: u64, align: u64, span: Span) -> Result<u64, Diagnostic> {
    let a = align.max(1);
    let rem = val % a;
    if rem == 0 {
        Ok(val)
    } else {
        val.checked_add(a - rem)
            .ok_or_else(|| Diagnostic::err("E_ABI_ALIGN_OVERFLOW", "alignment overflow", span))
    }
}
