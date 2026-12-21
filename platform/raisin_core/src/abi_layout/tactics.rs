// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! `RaisinTT`-compatible compile-time `sizeof`/`alignof`/`offsetof` proof tactics
//! and independently replayable layout derivation certificates (RSN-Z-003).

use crate::abi_layout::engine::{AbiLayoutEngine, TypeLayout};
use crate::abi_layout::target_abi::TargetAbi;
use crate::diag::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LayoutObligation {
    SizeOfEq {
        target: TargetAbi,
        ty: String,
        expected: u64,
    },
    AlignOfEq {
        target: TargetAbi,
        ty: String,
        expected: u64,
    },
    OffsetOfEq {
        target: TargetAbi,
        ty: String,
        field: String,
        expected: u64,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayoutProofStep {
    pub field: String,
    pub prev_end: u64,
    pub padding: u64,
    pub offset: u64,
    pub size: u64,
    pub align: u64,
}

/// Replayable `RaisinTT` proof certificate for `sizeof`/`alignof`/`offsetof` goals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayoutProofCert {
    pub obligation: LayoutObligation,
    pub computed_size: u64,
    pub computed_align: u64,
    pub steps: Vec<LayoutProofStep>,
    pub cert_digest_fnv64: u64,
}

impl LayoutProofCert {
    /// Independent kernel-side certificate re-verifier (zero trust in tactic search).
    pub fn verify_cert(&self) -> Result<(), String> {
        let mut cursor = 0u64;
        for step in &self.steps {
            if step.prev_end != cursor {
                return Err(format!(
                    "proof step '{}' prev_end {} != cursor {}",
                    step.field, step.prev_end, cursor
                ));
            }
            if step.prev_end + step.padding != step.offset {
                return Err(format!(
                    "proof step '{}' offset arithmetic mismatch",
                    step.field
                ));
            }
            cursor = step.offset + step.size;
        }
        if cursor > self.computed_size {
            return Err("final cursor exceeds computed_size".to_string());
        }
        if !self.computed_align.is_power_of_two() {
            return Err("computed_align is not power of two".to_string());
        }
        if self.computed_size % self.computed_align != 0 {
            return Err("computed_size is not multiple of computed_align".to_string());
        }
        let recomputed = fnv1a_cert_digest(&self.obligation, self.computed_size, self.computed_align, &self.steps);
        if recomputed != self.cert_digest_fnv64 {
            return Err("certificate digest tamper detected".to_string());
        }
        match &self.obligation {
            LayoutObligation::SizeOfEq { expected, .. } => {
                if self.computed_size != *expected {
                    return Err(format!("sizeof {} != expected {}", self.computed_size, expected));
                }
            }
            LayoutObligation::AlignOfEq { expected, .. } => {
                if self.computed_align != *expected {
                    return Err(format!("alignof {} != expected {}", self.computed_align, expected));
                }
            }
            LayoutObligation::OffsetOfEq { field, expected, .. } => {
                let Some(s) = self.steps.iter().find(|s| &s.field == field) else {
                    return Err(format!("field '{}' absent from derivation steps", field));
                };
                if s.offset != *expected {
                    return Err(format!("offsetof {} != expected {}", s.offset, expected));
                }
            }
        }
        Ok(())
    }
}

fn build_steps(layout: &TypeLayout) -> Vec<LayoutProofStep> {
    let mut out = Vec::with_capacity(layout.fields.len());
    if layout.is_union {
        for f in &layout.fields {
            out.push(LayoutProofStep {
                field: f.name.clone(),
                prev_end: 0,
                padding: 0,
                offset: 0,
                size: f.size,
                align: f.align,
            });
        }
        return out;
    }
    let mut prev_end = 0u64;
    for f in &layout.fields {
        out.push(LayoutProofStep {
            field: f.name.clone(),
            prev_end,
            padding: f.offset.saturating_sub(prev_end),
            offset: f.offset,
            size: f.size,
            align: f.align,
        });
        prev_end = f.offset + f.size;
    }
    out
}

fn fnv1a_cert_digest(
    ob: &LayoutObligation,
    size: u64,
    align: u64,
    steps: &[LayoutProofStep],
) -> u64 {
    let mut h = 0xcbf29ce484222325u64;
    let mut feed = |bytes: &[u8]| {
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3u64);
        }
    };
    match ob {
        LayoutObligation::SizeOfEq { target, ty, expected } => {
            feed(b"SIZE");
            feed(target.name().as_bytes());
            feed(ty.as_bytes());
            feed(&expected.to_le_bytes());
        }
        LayoutObligation::AlignOfEq { target, ty, expected } => {
            feed(b"ALIGN");
            feed(target.name().as_bytes());
            feed(ty.as_bytes());
            feed(&expected.to_le_bytes());
        }
        LayoutObligation::OffsetOfEq { target, ty, field, expected } => {
            feed(b"OFF");
            feed(target.name().as_bytes());
            feed(ty.as_bytes());
            feed(field.as_bytes());
            feed(&expected.to_le_bytes());
        }
    }
    feed(&size.to_le_bytes());
    feed(&align.to_le_bytes());
    for s in steps {
        feed(s.field.as_bytes());
        feed(&s.offset.to_le_bytes());
        feed(&s.size.to_le_bytes());
    }
    h
}

/// Discharges `sizeof(ty) == expected` via `abi_layout` tactic.
pub fn prove_sizeof(
    engine: &mut AbiLayoutEngine<'_>,
    ty: &str,
    expected: u64,
) -> Result<LayoutProofCert, Diagnostic> {
    let lay = engine.layout_of_named(ty)?;
    if lay.size != expected {
        return Err(Diagnostic::err(
            "E_PROOF_SIZEOF_MISMATCH",
            format!(
                "sizeof({}) on {} is {}, expected {}",
                ty,
                engine.target.name(),
                lay.size,
                expected
            ),
            Span::default(),
        ));
    }
    let obligation = LayoutObligation::SizeOfEq {
        target: engine.target,
        ty: ty.to_string(),
        expected,
    };
    let steps = build_steps(&lay);
    let cert_digest_fnv64 = fnv1a_cert_digest(&obligation, lay.size, lay.align, &steps);
    Ok(LayoutProofCert {
        obligation,
        computed_size: lay.size,
        computed_align: lay.align,
        steps,
        cert_digest_fnv64,
    })
}

/// Discharges `alignof(ty) == expected` via `abi_layout` tactic.
pub fn prove_alignof(
    engine: &mut AbiLayoutEngine<'_>,
    ty: &str,
    expected: u64,
) -> Result<LayoutProofCert, Diagnostic> {
    let lay = engine.layout_of_named(ty)?;
    if lay.align != expected {
        return Err(Diagnostic::err(
            "E_PROOF_ALIGNOF_MISMATCH",
            format!(
                "alignof({}) on {} is {}, expected {}",
                ty,
                engine.target.name(),
                lay.align,
                expected
            ),
            Span::default(),
        ));
    }
    let obligation = LayoutObligation::AlignOfEq {
        target: engine.target,
        ty: ty.to_string(),
        expected,
    };
    let steps = build_steps(&lay);
    let cert_digest_fnv64 = fnv1a_cert_digest(&obligation, lay.size, lay.align, &steps);
    Ok(LayoutProofCert {
        obligation,
        computed_size: lay.size,
        computed_align: lay.align,
        steps,
        cert_digest_fnv64,
    })
}

/// Discharges `offsetof(ty, field) == expected` via `abi_layout` tactic.
pub fn prove_offsetof(
    engine: &mut AbiLayoutEngine<'_>,
    ty: &str,
    field: &str,
    expected: u64,
) -> Result<LayoutProofCert, Diagnostic> {
    let lay = engine.layout_of_named(ty)?;
    let actual = lay
        .field(field)
        .ok_or_else(|| {
            Diagnostic::err(
                "E_ABI_NO_SUCH_FIELD",
                format!("type '{}' has no field '{}'", ty, field),
                Span::default(),
            )
        })?
        .offset;
    if actual != expected {
        return Err(Diagnostic::err(
            "E_PROOF_OFFSETOF_MISMATCH",
            format!(
                "offsetof({}, {}) on {} is {}, expected {}",
                ty,
                field,
                engine.target.name(),
                actual,
                expected
            ),
            Span::default(),
        ));
    }
    let obligation = LayoutObligation::OffsetOfEq {
        target: engine.target,
        ty: ty.to_string(),
        field: field.to_string(),
        expected,
    };
    let steps = build_steps(&lay);
    let cert_digest_fnv64 = fnv1a_cert_digest(&obligation, lay.size, lay.align, &steps);
    Ok(LayoutProofCert {
        obligation,
        computed_size: lay.size,
        computed_align: lay.align,
        steps,
        cert_digest_fnv64,
    })
}
