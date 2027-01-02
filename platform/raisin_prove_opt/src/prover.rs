// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Always-On `<3 ms` Decidable Static Prover (NGP-Boost Round 2 Hardened: F01–F06, F01.a, F01.b, F05.a):
//! - Genuine CFG post-fixpoint iteration with explicit kill-on-redef (`F01`, `F01.a`) & exact start congruence (`F01.b`)
//! - Union region-origin sets, strict LIFO lease stack, and per-region allocation epochs (`F02`)
//! - Pairwise `inout` & `Owned(r)` duplicate-root + `ExternMayAlias` disjointness for BOTH internal & extern calls (`F03`)
//! - Overflow-free 4-corner interval multiplication (`!(-MAX..=MAX).contains(&v)`, zero `i128::MIN.abs()` panic, `F04`)
//! - Exact `prim_bounds` scalar init + exact modular wrapping semantics (`255u8 +% 1u8 = 0`, `F05`, `F05.a`)
//! - Checked multi-hop Bellman-Ford DBM closure returning explicit `DbmVerdict` & path witnesses (`F06`)

use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use raisin_core::*;

#[derive(Default)]
pub struct FnvHasher(u64);
impl Hasher for FnvHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = if self.0 == 0 { 0xcbf29ce484222325u64 } else { self.0 };
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x100000001b3u64);
        }
        self.0 = h;
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        let h = if self.0 == 0 { 0xcbf29ce484222325u64 } else { self.0 };
        self.0 = (h.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95u64);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        let h = if self.0 == 0 { 0xcbf29ce484222325u64 } else { self.0 };
        self.0 = (h.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95u64);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
    #[inline]
    fn finish(&self) -> u64 { self.0 }
}
pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FnvHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FnvHasher>>;

#[inline]
fn fast_map_with_cap<K, V>(cap: usize) -> FastMap<K, V> {
    HashMap::with_capacity_and_hasher(cap, BuildHasherDefault::default())
}

const FLAG_INTERVAL: u8 = 1 << 0;
const FLAG_NONZERO: u8 = 1 << 1;
const FLAG_DIFF: u8 = 1 << 2;
const FLAG_SLICE_LEN: u8 = 1 << 3;
const FLAG_DISJOINT: u8 = 1 << 4;
const FLAG_CMP_DEF: u8 = 1 << 5;
const FLAG_OTHER: u8 = 1 << 6;
/// Wave-26 (`PLT-029` / `#59`): Dedicated bit-7 flag for ternary `SubRel(a, b, c, k)` (`a + b - c <= k`).
const FLAG_SUB_REL: u8 = 1 << 7;

const MAX_SUB_RELS: usize = 64;
const MAX_FP_LE: usize = 32;

/// Wave-26 (`PLT-029` / `#58`, Carbon `P0-TRAP-03`):
/// 4-state IEEE-754 finite-height interval lattice evaluated natively in Rust `f32`/`f64`
/// under fixed `roundTiesToEven` (bit-tight for `uniform01 < 1.0`, zero `next_up` bloat on `Mul`,
/// explicit `can_be_nan` + `can_be_neg_zero` tracking).
#[derive(Debug, Clone, Copy)]
pub struct FpInterval {
    pub lo: f64,
    pub hi: f64,
    pub can_be_nan: bool,
    pub can_be_neg_zero: bool,
    pub is_f32: bool,
}

impl PartialEq for FpInterval {
    fn eq(&self, other: &Self) -> bool {
        self.lo.to_bits() == other.lo.to_bits()
            && self.hi.to_bits() == other.hi.to_bits()
            && self.can_be_nan == other.can_be_nan
            && self.can_be_neg_zero == other.can_be_neg_zero
            && self.is_f32 == other.is_f32
    }
}

impl Eq for FpInterval {}

impl FpInterval {
    pub fn top(is_f32: bool) -> Self {
        Self { lo: f64::NEG_INFINITY, hi: f64::INFINITY, can_be_nan: true, can_be_neg_zero: true, is_f32 }
    }

    pub fn exact_bits(ty: PrimType, bits: u64) -> Self {
        let is_f32 = ty == PrimType::F32;
        let v = if is_f32 { f32::from_bits(bits as u32) as f64 } else { f64::from_bits(bits) };
        if v.is_nan() {
            Self { lo: f64::INFINITY, hi: f64::NEG_INFINITY, can_be_nan: true, can_be_neg_zero: false, is_f32 }
        } else {
            let neg_zero = v == 0.0 && v.is_sign_negative();
            let norm = if v == 0.0 { 0.0 } else { v };
            Self { lo: norm, hi: norm, can_be_nan: false, can_be_neg_zero: neg_zero, is_f32 }
        }
    }

    pub fn exact_val(is_f32: bool, v: f64) -> Self {
        if is_f32 {
            Self::exact_bits(PrimType::F32, (v as f32).to_bits() as u64)
        } else {
            Self::exact_bits(PrimType::F64, v.to_bits())
        }
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        !self.can_be_nan && self.lo > self.hi
    }

    #[inline]
    pub fn has_non_nan_range(self) -> bool {
        self.lo <= self.hi
    }

    pub fn hull(self, other: Self) -> Self {
        let (lo, hi) = match (self.has_non_nan_range(), other.has_non_nan_range()) {
            (true, true) => (self.lo.min(other.lo), self.hi.max(other.hi)),
            (true, false) => (self.lo, self.hi),
            (false, true) => (other.lo, other.hi),
            (false, false) => (f64::INFINITY, f64::NEG_INFINITY),
        };
        Self {
            lo: if lo == 0.0 { 0.0 } else { lo },
            hi: if hi == 0.0 { 0.0 } else { hi },
            can_be_nan: self.can_be_nan || other.can_be_nan,
            can_be_neg_zero: self.can_be_neg_zero || other.can_be_neg_zero,
            is_f32: self.is_f32,
        }
    }

    pub fn neg(self) -> Self {
        if !self.has_non_nan_range() {
            return self;
        }
        let nlo = -self.hi;
        let nhi = -self.lo;
        // Negating +0.0 produces -0.0; negating -0.0 produces +0.0.
        let may_pos_zero = self.lo <= 0.0 && self.hi >= 0.0;
        Self {
            lo: if nlo == 0.0 { 0.0 } else { nlo },
            hi: if nhi == 0.0 { 0.0 } else { nhi },
            can_be_nan: self.can_be_nan,
            can_be_neg_zero: may_pos_zero,
            is_f32: self.is_f32,
        }
    }

    fn next_up_val(is_f32: bool, v: f64) -> f64 {
        if is_f32 {
            let f = v as f32;
            if f == 0.0 { f32::from_bits(1) as f64 }
            else if f.is_nan() || f == f32::INFINITY { f as f64 }
            else if f == f32::NEG_INFINITY { f32::MIN as f64 }
            else if f > 0.0 { f32::from_bits(f.to_bits() + 1) as f64 }
            else {
                let b = f.to_bits() - 1;
                if b == 0x8000_0000 { 0.0 } else { f32::from_bits(b) as f64 }
            }
        } else if v == 0.0 {
            f64::from_bits(1)
        } else if v.is_nan() || v == f64::INFINITY {
            v
        } else if v == f64::NEG_INFINITY {
            f64::MIN
        } else if v > 0.0 {
            f64::from_bits(v.to_bits() + 1)
        } else {
            let b = v.to_bits() - 1;
            if b == 0x8000_0000_0000_0000 { 0.0 } else { f64::from_bits(b) }
        }
    }

    fn next_down_val(is_f32: bool, v: f64) -> f64 {
        -Self::next_up_val(is_f32, -v)
    }

    /// Narrow `self` on a **positive** IEEE-754 comparison `self <op> c` (`!c.is_nan()`).
    pub fn narrow_cmp_const(self, op: BinOp, c: f64) -> Self {
        if c.is_nan() {
            return if op == BinOp::Ne {
                self
            } else {
                Self { lo: f64::INFINITY, hi: f64::NEG_INFINITY, can_be_nan: false, can_be_neg_zero: false, is_f32: self.is_f32 }
            };
        }
        let c_norm = if c == 0.0 { 0.0 } else { c };
        match op {
            BinOp::Ge => {
                // `x >= c`: excludes NaN; if `c == 0.0`, `-0.0 >= 0.0` is TRUE so keep `can_be_neg_zero`!
                let nlo = self.lo.max(c_norm);
                let neg_z = if c_norm > 0.0 { false } else { self.can_be_neg_zero };
                Self { lo: if nlo == 0.0 { 0.0 } else { nlo }, hi: self.hi, can_be_nan: false, can_be_neg_zero: neg_z, is_f32: self.is_f32 }
            }
            BinOp::Gt => {
                // `x > c`: excludes NaN; if `c >= 0.0`, `-0.0 > 0.0` is FALSE so clear `can_be_neg_zero`!
                let bound = Self::next_up_val(self.is_f32, c_norm);
                let nlo = self.lo.max(bound);
                let neg_z = if c_norm >= 0.0 { false } else { self.can_be_neg_zero };
                Self { lo: if nlo == 0.0 { 0.0 } else { nlo }, hi: self.hi, can_be_nan: false, can_be_neg_zero: neg_z, is_f32: self.is_f32 }
            }
            BinOp::Le => {
                let nhi = self.hi.min(c_norm);
                let neg_z = if c_norm < 0.0 { false } else { self.can_be_neg_zero };
                Self { lo: self.lo, hi: if nhi == 0.0 { 0.0 } else { nhi }, can_be_nan: false, can_be_neg_zero: neg_z, is_f32: self.is_f32 }
            }
            BinOp::Lt => {
                let bound = Self::next_down_val(self.is_f32, c_norm);
                let nhi = self.hi.min(bound);
                let neg_z = if c_norm <= 0.0 { false } else { self.can_be_neg_zero };
                Self { lo: self.lo, hi: if nhi == 0.0 { 0.0 } else { nhi }, can_be_nan: false, can_be_neg_zero: neg_z, is_f32: self.is_f32 }
            }
            BinOp::Eq => {
                let nlo = self.lo.max(c_norm);
                let nhi = self.hi.min(c_norm);
                let neg_z = if c_norm == 0.0 { self.can_be_neg_zero } else { false };
                Self { lo: if nlo == 0.0 { 0.0 } else { nlo }, hi: if nhi == 0.0 { 0.0 } else { nhi }, can_be_nan: false, can_be_neg_zero: neg_z, is_f32: self.is_f32 }
            }
            BinOp::Ne => self, // `x != c` can still be NaN!
            _ => self,
        }
    }

    /// Check whether every value in `self` satisfies `x <op> c` under IEEE-754 semantics.
    pub fn proves_cmp_const(self, op: BinOp, c: f64) -> bool {
        if c.is_nan() {
            return op == BinOp::Ne;
        }
        if self.can_be_nan {
            return false;
        }
        if !self.has_non_nan_range() {
            return true; // bottom / unreachable
        }
        match op {
            BinOp::Ge => self.lo >= c,
            BinOp::Gt => self.lo > c,
            BinOp::Le => self.hi <= c,
            BinOp::Lt => self.hi < c,
            BinOp::Eq => self.lo == c && self.hi == c,
            BinOp::Ne => self.hi < c || self.lo > c,
            _ => false,
        }
    }

    /// Native IEEE-754 `roundTiesToEven` 4-corner arithmetic transfer (bit-tight in `f32` or `f64`).
    pub fn eval_bin(op: BinOp, a: Self, b: Self) -> Self {
        let is_f32 = a.is_f32;
        if !a.has_non_nan_range() || !b.has_non_nan_range() {
            return Self::top(is_f32);
        }
        let mut can_nan = a.can_be_nan || b.can_be_nan;
        // Guard division by an interval containing ±0.0 -> ±inf or NaN
        if op == BinOp::Div && b.lo <= 0.0 && b.hi >= 0.0 {
            let mut out = Self::top(is_f32);
            // Only preserve finite sign if divisor is strictly +0.0? Too fragile with -0.0; stay conservative TOP!
            out.can_be_nan = true;
            return out;
        }
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        let mut neg_zero = false;
        let a_pts = [a.lo, a.hi];
        let b_pts = [b.lo, b.hi];
        for &av in &a_pts {
            for &bv in &b_pts {
                let r = if is_f32 {
                    let af = av as f32;
                    let bf = bv as f32;
                    let rf = match op {
                        BinOp::Add => af + bf,
                        BinOp::Sub => af - bf,
                        BinOp::Mul => af * bf,
                        BinOp::Div => af / bf,
                        _ => f32::NAN,
                    };
                    if rf == 0.0 && rf.is_sign_negative() { neg_zero = true; }
                    rf as f64
                } else {
                    let rf = match op {
                        BinOp::Add => av + bv,
                        BinOp::Sub => av - bv,
                        BinOp::Mul => av * bv,
                        BinOp::Div => av / bv,
                        _ => f64::NAN,
                    };
                    if rf == 0.0 && rf.is_sign_negative() { neg_zero = true; }
                    rf
                };
                if r.is_nan() {
                    can_nan = true;
                } else {
                    if r < lo { lo = r; }
                    if r > hi { hi = r; }
                }
            }
        }
        // Check interior 0 * inf or inf - inf hazards
        if matches!(op, BinOp::Add | BinOp::Sub) && (a.lo.is_infinite() || a.hi.is_infinite() || b.lo.is_infinite() || b.hi.is_infinite()) {
            let a_has_pos_inf = a.hi == f64::INFINITY;
            let a_has_neg_inf = a.lo == f64::NEG_INFINITY;
            let b_has_pos_inf = if op == BinOp::Add { b.hi == f64::INFINITY } else { b.lo == f64::NEG_INFINITY };
            let b_has_neg_inf = if op == BinOp::Add { b.lo == f64::NEG_INFINITY } else { b.hi == f64::INFINITY };
            if (a_has_pos_inf && b_has_neg_inf) || (a_has_neg_inf && b_has_pos_inf) {
                can_nan = true;
            }
        }
        if op == BinOp::Mul {
            let a_has_zero = a.lo <= 0.0 && a.hi >= 0.0;
            let b_has_zero = b.lo <= 0.0 && b.hi >= 0.0;
            let a_has_inf = a.lo.is_infinite() || a.hi.is_infinite();
            let b_has_inf = b.lo.is_infinite() || b.hi.is_infinite();
            if (a_has_zero && b_has_inf) || (b_has_zero && a_has_inf) {
                can_nan = true;
            }
            if (a.can_be_neg_zero && b.hi >= 0.0) || (b.can_be_neg_zero && a.hi >= 0.0)
                || (a.lo < 0.0 && b_has_zero) || (b.lo < 0.0 && a_has_zero)
            {
                neg_zero = true;
            }
        }
        if matches!(op, BinOp::Add | BinOp::Sub) && lo <= 0.0 && hi >= 0.0 && (a.can_be_neg_zero || b.can_be_neg_zero) {
            neg_zero = true;
        }
        if lo == 0.0 { lo = 0.0; }
        if hi == 0.0 { hi = 0.0; }
        Self { lo, hi, can_be_nan: can_nan, can_be_neg_zero: neg_zero, is_f32 }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DbmCacheState {
    Dirty,
    Consistent { node_count: usize, safe_phase2: bool },
    Inconsistent,
    Overflow,
    NodeLimitExceeded,
}

impl Default for DbmCacheState {
    fn default() -> Self { Self::Dirty }
}

const MAX_DBM_ABS: i128 = 1i128 << 100;

#[inline]
fn in_dbm_range(v: i128) -> bool {
    (-MAX_DBM_ABS..=MAX_DBM_ABS).contains(&v)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    pub const TOP: Self = Self { lo: i128::MIN / 4, hi: i128::MAX / 4 };
    pub const U64_CANON: Self = Self { lo: 0, hi: MAX_CANONICAL_LEN as i128 };
    pub fn exact(v: i128) -> Self { Self { lo: v, hi: v } }
    pub fn non_neg(hi: i128) -> Self { Self { lo: 0, hi } }
    pub fn hull(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }
    pub fn contains_zero(self) -> bool { self.lo <= 0 && self.hi >= 0 }
}

pub fn prim_bounds(ty: PrimType) -> Option<(i128, i128)> {
    match ty {
        PrimType::U8 => Some((0, u8::MAX as i128)),
        PrimType::I32 => Some((i32::MIN as i128, i32::MAX as i128)),
        PrimType::U32 => Some((0, u32::MAX as i128)),
        PrimType::I64 => Some((i64::MIN as i128, i64::MAX as i128)),
        PrimType::U64 => Some((0, u64::MAX as i128)),
        _ => None,
    }
}

/// Exact modular wrap for wrapping operators (`+%`, `-%`, `*%`, `F05.a`) on exact constants.
fn wrap_exact_prim(v: i128, ty: PrimType) -> Option<i128> {
    match ty {
        PrimType::U8 => Some(v.rem_euclid(256)),
        PrimType::U32 => Some(v.rem_euclid(1i128 << 32)),
        PrimType::U64 => Some(v.rem_euclid(1i128 << 64)),
        PrimType::I32 => {
            let m = v.rem_euclid(1i128 << 32);
            Some(if m >= (1i128 << 31) { m - (1i128 << 32) } else { m })
        }
        PrimType::I64 => {
            let m = v.rem_euclid(1i128 << 64);
            Some(if m >= (1i128 << 63) { m - (1i128 << 64) } else { m })
        }
        _ => None,
    }
}

/// F04: Sound 4-corner checked interval multiplication (never calls `.abs()` on `i128::MIN`!).
/// v0.9 (#12): Preserves `lo >= 0` when both operands are non-negative even on `i128`/DBM-range overflow.
pub fn interval_mul_checked(a: Interval, b: Interval) -> Interval {
    let both_nonneg = a.lo >= 0 && b.lo >= 0;
    let overflow_iv = if both_nonneg {
        Interval { lo: 0, hi: Interval::TOP.hi }
    } else {
        Interval::TOP
    };
    let corners = [
        a.lo.checked_mul(b.lo),
        a.lo.checked_mul(b.hi),
        a.hi.checked_mul(b.lo),
        a.hi.checked_mul(b.hi),
    ];
    let mut lo = i128::MAX;
    let mut hi = i128::MIN;
    for c in corners {
        let Some(v) = c else { return overflow_iv; };
        if !in_dbm_range(v) {
            return overflow_iv;
        }
        if v < lo { lo = v; }
        if v > hi { hi = v; }
    }
    if both_nonneg && lo < 0 { lo = 0; }
    Interval { lo, hi }
}

/// F06: Explicit DBM query verdict distinguishing entailment, non-entailment, inconsistency, and overflow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DbmVerdict {
    Entailed(Vec<(VReg, VReg, i128)>),
    NotEntailed,
    Inconsistent,
    UnknownOverflow,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RegionSet {
    bits: u128,
    extra: Option<Box<HashSet<String>>>,
}

impl RegionSet {
    #[inline]
    fn from_id(id: u32, name: &str) -> Self {
        if id < 128 {
            Self { bits: 1u128 << id, extra: None }
        } else {
            let mut hs = HashSet::new();
            hs.insert(name.to_string());
            Self { bits: 0, extra: Some(Box::new(hs)) }
        }
    }
    #[inline]
    fn is_empty(&self) -> bool {
        self.bits == 0 && self.extra.as_ref().map_or(true, |s| s.is_empty())
    }
    #[inline]
    fn clear(&mut self) {
        self.bits = 0;
        self.extra = None;
    }
    #[inline]
    fn intersects(&self, other: &Self) -> bool {
        if (self.bits & other.bits) != 0 {
            return true;
        }
        if let (Some(a), Some(b)) = (&self.extra, &other.extra) {
            return a.iter().any(|x| b.contains(x));
        }
        false
    }
    #[inline]
    fn union_in_place(&mut self, other: &Self) -> bool {
        let mut changed = false;
        let nb = self.bits | other.bits;
        if nb != self.bits {
            self.bits = nb;
            changed = true;
        }
        if let Some(ref b) = other.extra {
            if !b.is_empty() {
                let dst = self.extra.get_or_insert_with(|| Box::new(HashSet::new()));
                for x in b.iter() {
                    if dst.insert(x.clone()) {
                        changed = true;
                    }
                }
            }
        }
        changed
    }
}

#[derive(Default)]
struct RegionInterner {
    name_to_id: FastMap<String, u32>,
    id_to_name: Vec<String>,
}

impl RegionInterner {
    #[inline]
    fn intern(&mut self, name: &str) -> RegionSet {
        if let Some(&id) = self.name_to_id.get(name) {
            return RegionSet::from_id(id, name);
        }
        let id = self.id_to_name.len() as u32;
        self.id_to_name.push(name.to_string());
        self.name_to_id.insert(name.to_string(), id);
        RegionSet::from_id(id, name)
    }

    #[inline]
    fn first_name<'a>(&'a self, set: &'a RegionSet) -> &'a str {
        if set.bits != 0 {
            let id = set.bits.trailing_zeros() as usize;
            if let Some(s) = self.id_to_name.get(id) {
                return s.as_str();
            }
        }
        if let Some(ref ex) = set.extra {
            if let Some(s) = ex.iter().next() {
                return s.as_str();
            }
        }
        "arena"
    }
}

/// Path-sensitive abstract proof state attached to each CFG point (R3-1, R3-2, R3-3, R3-7).
#[derive(Debug, Clone, Default)]
pub struct ProofEnv {
    pub intervals: FastMap<VReg, Interval>,
    /// VRegs proven non-zero (killed on EVERY redefinition, F01.a!)
    pub nonzero: FastSet<VReg>,
    /// `(a, b) -> c` meaning `val(a) - val(b) <= c` in exact mathematical `i128`
    pub diffs: FastMap<(VReg, VReg), i128>,
    /// `slice_vreg -> len_vreg`
    pub slice_lens: FastMap<VReg, VReg>,
    /// Wave-21 (#49): Finite-height slice-length interval directly keyed by slice VReg (0 fresh VRegs in meet_in_place!).
    pub slice_len_intervals: FastMap<VReg, Interval>,
    /// R3-2/F01: Finite per-VReg region-origin set (UNION at CFG join — finite height!).
    pub region_origins: FastMap<VReg, RegionSet>,
    /// R3-2/F01: Finite set of VRegs invalidated by `ArenaReset` (UNION at CFG join — guaranteed finite convergence!).
    pub stale_handles: FastSet<VReg>,
    /// `vreg -> Provenance`
    pub provs: FastMap<VReg, Provenance>,
    /// Pairs `(a, b)` proven disjoint via `DisjointCheck`
    pub disjoint_pairs: FastSet<(VReg, VReg)>,
    /// `vreg -> (exact_start, exact_step)` for proven alignment congruence (F01.b!)
    pub iv_stride: FastMap<VReg, (i128, i128)>,
    /// `vreg -> bool` if base pointer is known 64B aligned (Table col / Arena alloc)
    pub base_aligned64: FastSet<VReg>,
    /// R3-2/F01.a: Path-sensitive comparison definitions invalidated whenever `lhs` or `rhs` is redefined!
    pub cmp_defs: FastMap<VReg, CmpDef>,
    /// v0.9 (#12): Exact mathematical non-negative product bounds `(a, b, bound_v)` meaning `a * b <= bound_v` (NEVER from wrapping `*%`!).
    pub product_bounds: Vec<(VReg, VReg, VReg)>,
    /// v0.11 (BLAS): Exact mathematical constant-stride product bounds `(w, k, bound_v)` meaning `w * k <= bound_v` (`w >= 0, k >= 1`).
    pub const_product_bounds: Vec<(VReg, i128, VReg)>,
    /// v0.9 (#12): Path-sensitive product definitions `dst -> (lhs, rhs)` invalidated on redef.
    pub mul_defs: FastMap<VReg, (VReg, VReg)>,
    /// v0.9 (#21): Aggregate field bindings `(agg_vreg, field_idx) -> field_vreg` for struct-field contracts.
    pub agg_fields: FastMap<(VReg, u32), VReg>,
    /// v0.11 (#27): Path-sensitive integer cast cache `(src_vreg, target_ty) -> dst_vreg` for repeated casts.
    pub cast_defs: FastMap<(VReg, PrimType), VReg>,
    /// v0.11 (#29): Path-sensitive sub-slice length definition `len_vreg -> (lo_vreg, hi_vreg)` for dual sub-slices.
    pub subslice_defs: FastMap<VReg, (VReg, VReg)>,
    /// v0.11 (#23): Final post-state VReg written back for each `inout` parameter via `InoutWriteBack`.
    pub inout_final: FastMap<VReg, VReg>,
    /// Wave-26 (`PLT-029` / `#59`): Wrap-safe ternary affine relations `(a, b, c, k)` meaning `a + b - c <= k`
    /// (mathematical non-wrapping sum when operands are non-negative and `c` fits type width).
    pub sub_rels: Vec<(VReg, VReg, VReg, i128)>,
    /// Wave-26 (`PLT-029` / `#58`): 4-state IEEE-754 float interval bounds (`F32`/`F64`).
    pub fp_intervals: FastMap<VReg, FpInterval>,
    /// Wave-26 (`PLT-029` / `#58`): Path-sensitive non-NaN float partial-order `(a, b, strict)` (`a <= b` / `a < b`).
    pub fp_le: Vec<(VReg, VReg, bool)>,
    /// F02: Strict LIFO lease stack on this path
    pub lease_stack: Vec<VReg>,
    /// R3-3/F02: Active leased VRegs + backing regions (UNION at CFG join!)
    pub active_leases: FastSet<VReg>,
    pub leased_regions: RegionSet,
    /// Wave-22 (`P0-TRAP-05`): Monotone set of frozen arena regions (UNION at CFG join!).
    pub frozen_regions: RegionSet,
    /// R3-3/F02: Set true if incoming CFG paths disagree on `lease_stack`!
    pub lease_mismatch: bool,
    /// Opt-3: Dense per-VReg bitmask tracking which abstract maps mention `v` (sound over-approximation -> O(1) kill_vreg!).
    vreg_flags: Vec<u8>,
    /// Opt-3: Cached global DBM consistency verdict for current `diffs` state (invalidated on any `diffs` mutation).
    dbm_cache: Cell<DbmCacheState>,
    dbm_cached_len: Cell<usize>,
    /// v0.11 (#46): Set true if a connected-component DBM query hit the 128-node safety cap.
    dbm_overflow_hit: Cell<bool>,
}

impl PartialEq for ProofEnv {
    fn eq(&self, other: &Self) -> bool {
        self.lease_mismatch == other.lease_mismatch
            && self.lease_stack == other.lease_stack
            && self.intervals == other.intervals
            && self.nonzero == other.nonzero
            && self.diffs == other.diffs
            && self.slice_lens == other.slice_lens
            && self.slice_len_intervals == other.slice_len_intervals
            && self.region_origins == other.region_origins
            && self.stale_handles == other.stale_handles
            && self.provs == other.provs
            && self.disjoint_pairs == other.disjoint_pairs
            && self.iv_stride == other.iv_stride
            && self.base_aligned64 == other.base_aligned64
            && self.cmp_defs == other.cmp_defs
            && self.product_bounds == other.product_bounds
            && self.const_product_bounds == other.const_product_bounds
            && self.mul_defs == other.mul_defs
            && self.agg_fields == other.agg_fields
            && self.cast_defs == other.cast_defs
            && self.subslice_defs == other.subslice_defs
            && self.inout_final == other.inout_final
            && self.sub_rels == other.sub_rels
            && self.fp_intervals == other.fp_intervals
            && self.fp_le == other.fp_le
            && self.active_leases == other.active_leases
            && self.leased_regions == other.leased_regions
            && self.frozen_regions == other.frozen_regions
    }
}

impl Eq for ProofEnv {}

impl ProofEnv {
    fn with_vreg_cap(nregs: usize) -> Self {
        Self {
            vreg_flags: vec![0u8; nregs],
            ..Self::default()
        }
    }

    #[inline]
    fn mark_flag(&mut self, v: VReg, bit: u8) {
        let idx = v as usize;
        if idx >= self.vreg_flags.len() {
            if idx < 65536 {
                self.vreg_flags.resize(idx + 1, 0);
                self.vreg_flags[idx] |= bit;
            }
        } else {
            self.vreg_flags[idx] |= bit;
        }
    }

    #[inline]
    fn get_flag(&self, v: VReg) -> u8 {
        let idx = v as usize;
        if idx < self.vreg_flags.len() {
            self.vreg_flags[idx]
        } else if idx >= 65536 {
            0xFF
        } else {
            0
        }
    }

    #[inline]
    fn invalidate_dbm_cache(&self) {
        self.dbm_cache.set(DbmCacheState::Dirty);
    }

    #[inline]
    fn insert_interval(&mut self, v: VReg, iv: Interval) {
        self.intervals.insert(v, iv);
        self.mark_flag(v, FLAG_INTERVAL);
    }

    #[inline]
    fn insert_sub_rel(&mut self, a: VReg, b: VReg, c: VReg, k: i128) {
        if !in_dbm_range(k) { return; }
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        if let Some(ex) = self.sub_rels.iter_mut().find(|(ea, eb, ec, _)| *ea == x && *eb == y && *ec == c) {
            if k < ex.3 { ex.3 = k; }
            return;
        }
        if self.sub_rels.len() < MAX_SUB_RELS {
            self.sub_rels.push((x, y, c, k));
            self.mark_flag(x, FLAG_SUB_REL);
            self.mark_flag(y, FLAG_SUB_REL);
            self.mark_flag(c, FLAG_SUB_REL);
        }
    }

    #[inline]
    fn insert_fp_interval(&mut self, v: VReg, iv: FpInterval) {
        self.fp_intervals.insert(v, iv);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_fp_le(&mut self, a: VReg, b: VReg, strict: bool) {
        if a == b && !strict { return; }
        if let Some(ex) = self.fp_le.iter_mut().find(|(ea, eb, _)| *ea == a && *eb == b) {
            if strict { ex.2 = true; }
            return;
        }
        if self.fp_le.len() < MAX_FP_LE {
            self.fp_le.push((a, b, strict));
            self.mark_flag(a, FLAG_OTHER);
            self.mark_flag(b, FLAG_OTHER);
        }
    }

    /// Wave-26 (`#58`): Check if `fp_le` or `fp_intervals` proves `a <= b` (`strict=false`) or `a < b` (`strict=true`)
    /// with both operands guaranteed non-NaN.
    fn proves_fp_le(&self, a: VReg, b: VReg, strict: bool) -> bool {
        let fa = self.fp_intervals.get(&a).copied();
        let fb = self.fp_intervals.get(&b).copied();
        if fa.is_some_and(|x| x.can_be_nan) || fb.is_some_and(|x| x.can_be_nan) {
            return false;
        }
        if a == b && !strict {
            return fa.is_some_and(|x| !x.can_be_nan);
        }
        if self.fp_le.iter().any(|&(ea, eb, es)| ea == a && eb == b && (!strict || es)) {
            return true;
        }
        // 1-hop transitivity: a <= m <= b
        for &(ea, em, s1) in &self.fp_le {
            if ea == a {
                for &(em2, eb, s2) in &self.fp_le {
                    if em2 == em && eb == b && (!strict || s1 || s2) {
                        return true;
                    }
                }
            }
        }
        if let (Some(xa), Some(xb)) = (fa, fb) {
            if !xa.can_be_nan && !xb.can_be_nan && xa.has_non_nan_range() && xb.has_non_nan_range() {
                return if strict { xa.hi < xb.lo } else { xa.hi <= xb.lo };
            }
        }
        false
    }

    /// Wave-26 (`#59`): Query `sub_rels` for any bound `(base_len, slack)` such that `lhs + rhs - base_len <= slack`
    /// where `slack <= 0` (proving `lhs + rhs <= base_len + slack`).
    fn prove_sub_rel_sum_bounds(&self, lhs: VReg, rhs: VReg, legacy_prover: bool) -> Vec<(VReg, i128)> {
        let mut out: Vec<(VReg, i128)> = Vec::new();
        if self.sub_rels.is_empty() {
            return out;
        }
        if !legacy_prover && ((self.get_flag(lhs) | self.get_flag(rhs)) & FLAG_SUB_REL) == 0 {
            // Still check if lhs or rhs has a diff edge to a SubRel member (e.g., `i < len` where `len` has FLAG_SUB_REL!)
            if ((self.get_flag(lhs) | self.get_flag(rhs)) & FLAG_DIFF) == 0 {
                return out;
            }
        }
        for &(ra, rb, rc, rk) in &self.sub_rels {
            // Match either `(lhs <= ra, rhs <= rb)` or `(lhs <= rb, rhs <= ra)` with tightest diff slack!
            for (pa, pb) in [(ra, rb), (rb, ra)] {
                // Check strict (`-1`) first, then non-strict (`0`) on each pair.
                let da = if lhs == pa {
                    Some(0)
                } else if self.proves_diff_mode(lhs, pa, -1, legacy_prover) {
                    Some(-1)
                } else if self.proves_diff_mode(lhs, pa, 0, legacy_prover) {
                    Some(0)
                } else {
                    None
                };
                let Some(da) = da else { continue; };
                let db = if rhs == pb {
                    Some(0)
                } else if self.proves_diff_mode(rhs, pb, -1, legacy_prover) {
                    Some(-1)
                } else if self.proves_diff_mode(rhs, pb, 0, legacy_prover) {
                    Some(0)
                } else {
                    None
                };
                let Some(db) = db else { continue; };
                if let Some(total) = rk.checked_add(da).and_then(|s| s.checked_add(db)) {
                    if total <= 0 {
                        if let Some(ex) = out.iter_mut().find(|(ec, _)| *ec == rc) {
                            if total < ex.1 { ex.1 = total; }
                        } else {
                            out.push((rc, total));
                        }
                    }
                }
            }
        }
        out
    }

    #[inline]
    fn intersect_interval(&mut self, v: VReg, iv: Interval) {
        let cur = self.intervals.get(&v).copied().unwrap_or(Interval::TOP);
        let next = Interval { lo: cur.lo.max(iv.lo), hi: cur.hi.min(iv.hi) };
        self.insert_interval(v, next);
        if next.lo > 0 || next.hi < 0 {
            self.insert_nonzero(v);
        }
    }

    #[inline]
    fn insert_nonzero(&mut self, v: VReg) {
        self.nonzero.insert(v);
        self.mark_flag(v, FLAG_NONZERO);
    }

    #[inline]
    fn insert_slice_len(&mut self, s: VReg, l: VReg) {
        self.slice_lens.insert(s, l);
        self.mark_flag(s, FLAG_SLICE_LEN);
        self.mark_flag(l, FLAG_SLICE_LEN);
    }

    #[inline]
    fn insert_slice_len_interval(&mut self, s: VReg, iv: Interval) {
        self.slice_len_intervals.insert(s, iv);
        self.mark_flag(s, FLAG_SLICE_LEN);
    }

    #[inline]
    fn effective_slice_len_interval(&self, s: VReg) -> Option<Interval> {
        let from_lv = self.slice_lens.get(&s).and_then(|lv| self.intervals.get(lv).copied());
        let from_direct = self.slice_len_intervals.get(&s).copied();
        match (from_lv, from_direct) {
            (Some(a), Some(b)) => Some(Interval { lo: a.lo.max(b.lo), hi: a.hi.min(b.hi) }),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    }

    #[inline]
    fn insert_disjoint(&mut self, a: VReg, b: VReg) {
        self.disjoint_pairs.insert((a, b));
        self.disjoint_pairs.insert((b, a));
        self.mark_flag(a, FLAG_DISJOINT);
        self.mark_flag(b, FLAG_DISJOINT);
    }

    #[inline]
    fn insert_cmp_def(&mut self, c: VReg, cd: CmpDef) {
        self.cmp_defs.insert(c, cd);
        self.mark_flag(c, FLAG_CMP_DEF);
        self.mark_flag(cd.lhs, FLAG_CMP_DEF);
        self.mark_flag(cd.rhs, FLAG_CMP_DEF);
    }

    #[inline]
    fn insert_region_origin(&mut self, v: VReg, rs: &RegionSet) {
        self.region_origins.entry(v).or_default().union_in_place(rs);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn set_region_origins(&mut self, v: VReg, origins: RegionSet) {
        self.region_origins.insert(v, origins);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_stale(&mut self, v: VReg) {
        self.stale_handles.insert(v);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_prov(&mut self, v: VReg, p: Provenance) {
        self.provs.insert(v, p);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_iv_stride(&mut self, v: VReg, st: (i128, i128)) {
        self.iv_stride.insert(v, st);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_aligned64(&mut self, v: VReg) {
        self.base_aligned64.insert(v);
        self.mark_flag(v, FLAG_OTHER);
    }

    #[inline]
    fn insert_product_bound(&mut self, a: VReg, b: VReg, bound_v: VReg) {
        let entry = (a, b, bound_v);
        if !self.product_bounds.contains(&entry) && self.product_bounds.len() < 32 {
            self.product_bounds.push(entry);
            self.mark_flag(a, FLAG_OTHER);
            self.mark_flag(b, FLAG_OTHER);
            self.mark_flag(bound_v, FLAG_OTHER);
        }
    }

    #[inline]
    fn insert_const_product_bound(&mut self, w: VReg, k: i128, bound_v: VReg) {
        if k < 1 || !in_dbm_range(k) { return; }
        let entry = (w, k, bound_v);
        if !self.const_product_bounds.contains(&entry) && self.const_product_bounds.len() < 32 {
            self.const_product_bounds.push(entry);
            self.mark_flag(w, FLAG_OTHER);
            self.mark_flag(bound_v, FLAG_OTHER);
        }
    }

    #[inline]
    fn insert_mul_def(&mut self, dst: VReg, lhs: VReg, rhs: VReg) {
        self.mul_defs.insert(dst, (lhs, rhs));
        self.mark_flag(dst, FLAG_OTHER);
        self.mark_flag(lhs, FLAG_OTHER);
        self.mark_flag(rhs, FLAG_OTHER);
    }

    #[inline]
    fn insert_agg_field(&mut self, agg: VReg, field_idx: u32, fv: VReg) {
        self.agg_fields.insert((agg, field_idx), fv);
        self.mark_flag(agg, FLAG_OTHER);
        self.mark_flag(fv, FLAG_OTHER);
    }

    #[inline]
    fn insert_cast_def(&mut self, src: VReg, to: PrimType, dst: VReg) {
        self.cast_defs.insert((src, to), dst);
        self.mark_flag(src, FLAG_OTHER);
        self.mark_flag(dst, FLAG_OTHER);
    }

    #[inline]
    fn insert_subslice_def(&mut self, len_v: VReg, lo: VReg, hi: VReg) {
        self.subslice_defs.insert(len_v, (lo, hi));
        self.mark_flag(len_v, FLAG_OTHER);
        self.mark_flag(lo, FLAG_OTHER);
        self.mark_flag(hi, FLAG_OTHER);
    }

    /// v0.11 (#32/#40): Soundly detect an unreachable/contradictory abstract state (empty interval or negative DBM cycle).
    fn is_bottom(&self) -> bool {
        if self.intervals.values().any(|iv| iv.lo > iv.hi) {
            return true;
        }
        if self.fp_intervals.values().any(|fp| fp.is_empty()) {
            return true;
        }
        self.ensure_dbm_consistent() == DbmCacheState::Inconsistent
    }

    /// Sound O(1) interval check for `u - v <= c` (used by semantic meet/widen on diff edges, #40).
    #[inline]
    fn interval_implies_diff(&self, u: VReg, v: VReg, c: i128) -> bool {
        if u == v { return 0 <= c; }
        if let (Some(iu), Some(iv)) = (self.intervals.get(&u), self.intervals.get(&v)) {
            if let Some(d) = iu.hi.checked_sub(iv.lo) {
                return in_dbm_range(d) && d <= c;
            }
        }
        false
    }

    /// v0.9 (#12) + v0.11 (#26): Prove monotone row-major index `0 <= y * w + x < bound_v <= u64::MAX`
    /// returning ALL matching established non-wrapping mathematical `ProductBound(rows, cols, bound_v)`.
    fn prove_row_major_bounds(&self, y: VReg, w: VReg, x: VReg, legacy_prover: bool) -> Vec<VReg> {
        let mut out = Vec::new();
        if self.product_bounds.is_empty() {
            return out;
        }
        let y_nonneg = self.intervals.get(&y).is_some_and(|iv| iv.lo >= 0);
        let x_nonneg = self.intervals.get(&x).is_some_and(|iv| iv.lo >= 0);
        if !y_nonneg || !x_nonneg {
            return out;
        }
        // `0 <= x < w` automatically implies `w >= 1` (`w > 0`)!
        if !self.proves_diff_mode(x, w, -1, legacy_prover) {
            return out;
        }
        for &(r_lim, c_lim, bound_v) in &self.product_bounds {
            let bound_fits_u64 = self.intervals.get(&bound_v).is_some_and(|iv| iv.hi <= u64::MAX as i128);
            if !bound_fits_u64 {
                continue;
            }
            for (rows, cols) in [(r_lim, c_lim), (c_lim, r_lim)] {
                if self.proves_diff_mode(w, cols, 0, legacy_prover)
                    && self.proves_diff_mode(y, rows, -1, legacy_prover)
                {
                    if !out.contains(&bound_v) {
                        out.push(bound_v);
                    }
                    break;
                }
            }
        }
        out
    }

    /// v0.9 (#12) + v0.11 (#26/BLAS): Prove `a * b <= bound_v - slack` (`bound_v <= u64::MAX`, `slack >= 0`),
    /// returning ALL matching `(bound_v, max_proven_slack)` pairs across both `product_bounds` and `const_product_bounds`!
    fn prove_product_le_bounds(&self, a: VReg, b: VReg, legacy_prover: bool) -> Vec<(VReg, i128)> {
        let mut out: Vec<(VReg, i128)> = Vec::new();
        if self.product_bounds.is_empty() && self.const_product_bounds.is_empty() {
            return out;
        }
        let Some(a_iv) = self.intervals.get(&a).copied() else { return out; };
        let Some(b_iv) = self.intervals.get(&b).copied() else { return out; };
        if a_iv.lo < 0 || b_iv.lo < 0 {
            return out;
        }
        let mut push_bound = |bound_v: VReg, slack: i128| {
            let s = if in_dbm_range(slack) && slack >= 0 { slack } else { 0 };
            if let Some(existing) = out.iter_mut().find(|(bv, _)| *bv == bound_v) {
                existing.1 = existing.1.max(s);
            } else {
                out.push((bound_v, s));
            }
        };
        for &(r_lim, c_lim, bound_v) in &self.product_bounds {
            let bound_fits_u64 = self.intervals.get(&bound_v).is_some_and(|iv| iv.hi <= u64::MAX as i128);
            if !bound_fits_u64 {
                continue;
            }
            for (rows, cols) in [(r_lim, c_lim), (c_lim, r_lim)] {
                if self.proves_diff_mode(a, rows, 0, legacy_prover)
                    && self.proves_diff_mode(b, cols, 0, legacy_prover)
                {
                    let mut slack = 0i128;
                    if self.proves_diff_mode(a, rows, -1, legacy_prover) && b_iv.lo >= 1 {
                        slack = slack.max(b_iv.lo);
                    }
                    if self.proves_diff_mode(b, cols, -1, legacy_prover) && a_iv.lo >= 1 {
                        slack = slack.max(a_iv.lo);
                    }
                    push_bound(bound_v, slack);
                    break;
                }
            }
        }
        // v0.11 (BLAS): `w * k <= bound_v`: if `0 <= a <= w - 1` and `0 <= b <= k`, then
        // `a * b <= (w - 1) * k = w * k - k <= bound_v - k`!
        for &(w_lim, k, bound_v) in &self.const_product_bounds {
            let bound_fits_u64 = self.intervals.get(&bound_v).is_some_and(|iv| iv.hi <= u64::MAX as i128);
            if !bound_fits_u64 {
                continue;
            }
            if b_iv.hi <= k {
                if self.proves_diff_mode(a, w_lim, -1, legacy_prover) {
                    push_bound(bound_v, k);
                } else if self.proves_diff_mode(a, w_lim, 0, legacy_prover) {
                    push_bound(bound_v, 0);
                }
            }
        }
        out
    }

    /// F01.a + R3-2: Invalidate EVERY stale fact attached to `dst` (including dependent `cmp_defs`!)
    pub fn kill_vreg(&mut self, dst: VReg) {
        self.kill_vreg_mode(dst, false);
    }

    fn kill_vreg_mode(&mut self, dst: VReg, legacy_prover: bool) {
        if legacy_prover {
            self.intervals.remove(&dst);
            self.nonzero.remove(&dst);
            let before = self.diffs.len();
            self.diffs.retain(|&(a, b), _| a != dst && b != dst);
            if self.diffs.len() != before { self.invalidate_dbm_cache(); }
            self.slice_lens.retain(|&s, l| s != dst && *l != dst);
            self.slice_len_intervals.remove(&dst);
            self.region_origins.remove(&dst);
            self.stale_handles.remove(&dst);
            self.provs.remove(&dst);
            self.disjoint_pairs.retain(|&(a, b)| a != dst && b != dst);
            self.iv_stride.remove(&dst);
            self.base_aligned64.remove(&dst);
            self.cmp_defs.retain(|&c, cd| c != dst && cd.lhs != dst && cd.rhs != dst);
            self.product_bounds.retain(|&(a, b, bv)| a != dst && b != dst && bv != dst);
            self.const_product_bounds.retain(|&(w, _, bv)| w != dst && bv != dst);
            self.mul_defs.retain(|&m, &mut (a, b)| m != dst && a != dst && b != dst);
            self.agg_fields.retain(|&(ag, _), &mut fv| ag != dst && fv != dst);
            self.cast_defs.retain(|&(src, _), &mut d| src != dst && d != dst);
            self.subslice_defs.retain(|&lv, &mut (lo, hi)| lv != dst && lo != dst && hi != dst);
            self.inout_final.retain(|&p, &mut v| p != dst && v != dst);
            if (dst as usize) < self.vreg_flags.len() {
                self.vreg_flags[dst as usize] = 0;
            }
            return;
        }
        let fl = self.get_flag(dst);
        if fl == 0 {
            return;
        }
        if (fl & FLAG_INTERVAL) != 0 {
            self.intervals.remove(&dst);
        }
        if (fl & FLAG_NONZERO) != 0 {
            self.nonzero.remove(&dst);
        }
        if (fl & FLAG_DIFF) != 0 && !self.diffs.is_empty() {
            let before = self.diffs.len();
            self.diffs.retain(|&(a, b), _| a != dst && b != dst);
            if self.diffs.len() != before {
                self.invalidate_dbm_cache();
            }
        }
        if (fl & FLAG_SLICE_LEN) != 0 {
            if !self.slice_lens.is_empty() {
                self.slice_lens.retain(|&s, l| s != dst && *l != dst);
            }
            if !self.slice_len_intervals.is_empty() {
                self.slice_len_intervals.remove(&dst);
            }
        }
        if (fl & FLAG_OTHER) != 0 {
            if !self.region_origins.is_empty() { self.region_origins.remove(&dst); }
            if !self.stale_handles.is_empty() { self.stale_handles.remove(&dst); }
            if !self.provs.is_empty() { self.provs.remove(&dst); }
            if !self.iv_stride.is_empty() { self.iv_stride.remove(&dst); }
            if !self.base_aligned64.is_empty() { self.base_aligned64.remove(&dst); }
            if !self.product_bounds.is_empty() {
                self.product_bounds.retain(|&(a, b, bv)| a != dst && b != dst && bv != dst);
            }
            if !self.const_product_bounds.is_empty() {
                self.const_product_bounds.retain(|&(w, _, bv)| w != dst && bv != dst);
            }
            if !self.mul_defs.is_empty() {
                self.mul_defs.retain(|&m, &mut (a, b)| m != dst && a != dst && b != dst);
            }
            if !self.agg_fields.is_empty() {
                self.agg_fields.retain(|&(ag, _), &mut fv| ag != dst && fv != dst);
            }
            if !self.cast_defs.is_empty() {
                self.cast_defs.retain(|&(src, _), &mut d| src != dst && d != dst);
            }
            if !self.subslice_defs.is_empty() {
                self.subslice_defs.retain(|&lv, &mut (lo, hi)| lv != dst && lo != dst && hi != dst);
            }
            if !self.inout_final.is_empty() {
                self.inout_final.retain(|&p, &mut v| p != dst && v != dst);
            }
            if !self.fp_intervals.is_empty() {
                self.fp_intervals.remove(&dst);
            }
            if !self.fp_le.is_empty() {
                self.fp_le.retain(|&(a, b, _)| a != dst && b != dst);
            }
        }
        if (fl & FLAG_SUB_REL) != 0 && !self.sub_rels.is_empty() {
            self.sub_rels.retain(|&(a, b, c, _)| a != dst && b != dst && c != dst);
        }
        if (fl & FLAG_DISJOINT) != 0 && !self.disjoint_pairs.is_empty() {
            self.disjoint_pairs.retain(|&(a, b)| a != dst && b != dst);
        }
        if (fl & FLAG_CMP_DEF) != 0 && !self.cmp_defs.is_empty() {
            self.cmp_defs.retain(|&c, cd| c != dst && cd.lhs != dst && cd.rhs != dst);
        }
        if (dst as usize) < self.vreg_flags.len() {
            self.vreg_flags[dst as usize] = 0;
        }
    }

    pub fn set_diff(&mut self, a: VReg, b: VReg, c: i128) {
        if !in_dbm_range(c) {
            return;
        }
        let mut changed = false;
        match self.diffs.get_mut(&(a, b)) {
            Some(entry) => {
                if c < *entry {
                    *entry = c;
                    changed = true;
                }
            }
            None => {
                self.diffs.insert((a, b), c);
                self.mark_flag(a, FLAG_DIFF);
                self.mark_flag(b, FLAG_DIFF);
                changed = true;
            }
        }
        if changed {
            self.invalidate_dbm_cache();
        }
    }

    /// Wave-21 (#52): Eliminate dead VReg `dead` from `self.diffs` using 1-pivot Fourier-Motzkin
    /// transitive edge splicing (`(u, dead, c1)` + `(dead, w, c2)` => `(u, w, c1 + c2)`) BEFORE
    /// removing `dead`, so transitive bounds between live nodes are NEVER lost!
    pub fn eliminate_dead_dbm_node(&mut self, dead: VReg) -> bool {
        if self.diffs.is_empty() {
            return false;
        }
        let mut incoming: Vec<(VReg, i128)> = Vec::new();
        let mut outgoing: Vec<(VReg, i128)> = Vec::new();
        for (&(a, b), &w) in &self.diffs {
            if b == dead && a != dead {
                incoming.push((a, w));
            } else if a == dead && b != dead {
                outgoing.push((b, w));
            }
        }
        let self_edge = self.diffs.get(&(dead, dead)).copied();
        if incoming.is_empty() && outgoing.is_empty() && self_edge.is_none() {
            return false;
        }
        if self_edge.is_some_and(|w| w < 0) {
            return false;
        }
        if incoming.len().saturating_mul(outgoing.len()) > 64 {
            return false;
        }
        let mut spliced: Vec<(VReg, VReg, i128)> = Vec::with_capacity(incoming.len() * outgoing.len());
        for &(u, c1) in &incoming {
            for &(w, c2) in &outgoing {
                let Some(sum) = c1.checked_add(c2) else { continue; };
                if !in_dbm_range(sum) { continue; }
                if u == w {
                    if sum < 0 {
                        spliced.push((u, u, sum));
                    }
                } else {
                    spliced.push((u, w, sum));
                }
            }
        }
        self.diffs.retain(|&(a, b), _| a != dead && b != dead);
        for (u, w, sum) in spliced {
            self.set_diff(u, w, sum);
        }
        self.invalidate_dbm_cache();
        true
    }

    /// Wave-21 (#52): Prune all non-live DBM nodes via 1-pivot Fourier-Motzkin elimination while keeping
    /// every live VReg, postcondition root, and active relational/slice/struct metadata target intact.
    fn prune_dead_dbm_nodes(&mut self, live_vregs: &FastSet<VReg>, keep_roots: &FastSet<VReg>) {
        if self.diffs.is_empty() {
            return;
        }
        let mut keep: FastSet<VReg> = FastSet::default();
        for &v in live_vregs { keep.insert(v); }
        for &v in keep_roots { keep.insert(v); }
        for &(a, b, bv) in &self.product_bounds {
            keep.insert(a);
            keep.insert(b);
            keep.insert(bv);
        }
        for &(w, _, bv) in &self.const_product_bounds {
            keep.insert(w);
            keep.insert(bv);
        }
        for &(a, b, c, _) in &self.sub_rels {
            keep.insert(a);
            keep.insert(b);
            keep.insert(c);
        }
        for _ in 0..3 {
            let before = keep.len();
            let cur: Vec<VReg> = keep.iter().copied().collect();
            for v in cur {
                if let Some(&lv) = self.slice_lens.get(&v) { keep.insert(lv); }
                if let Some(&cd) = self.cmp_defs.get(&v) {
                    keep.insert(cd.lhs);
                    keep.insert(cd.rhs);
                }
                if let Some(&(a, b)) = self.mul_defs.get(&v) {
                    keep.insert(a);
                    keep.insert(b);
                }
                if let Some(&(lo, hi)) = self.subslice_defs.get(&v) {
                    keep.insert(lo);
                    keep.insert(hi);
                }
                if let Some(&fv) = self.inout_final.get(&v) {
                    keep.insert(fv);
                }
            }
            for (&(ag, _), &fv) in &self.agg_fields {
                if keep.contains(&ag) {
                    keep.insert(fv);
                }
            }
            if keep.len() == before { break; }
        }
        let mut dead_set: FastSet<VReg> = FastSet::default();
        for &(a, b) in self.diffs.keys() {
            if !keep.contains(&a) { dead_set.insert(a); }
            if !keep.contains(&b) { dead_set.insert(b); }
        }
        if dead_set.is_empty() {
            return;
        }
        let mut dead_nodes: Vec<VReg> = dead_set.into_iter().collect();
        dead_nodes.sort_unstable();
        for dead in dead_nodes {
            self.eliminate_dead_dbm_node(dead);
        }
    }

    /// R3-2/F01: Mark all handles whose origin intersects `target_regions` (excluding `arena_vreg` itself) as stale.
    pub fn invalidate_region_set(&mut self, target_regions: &RegionSet, arena_vreg: Option<VReg>) {
        if self.region_origins.is_empty() || target_regions.is_empty() { return; }
        let to_stale: Vec<VReg> = self.region_origins.iter()
            .filter(|(&v, rs)| Some(v) != arena_vreg && rs.intersects(target_regions))
            .map(|(&v, _)| v)
            .collect();
        for v in to_stale {
            self.insert_stale(v);
            if (self.get_flag(v) & FLAG_DISJOINT) != 0 && !self.disjoint_pairs.is_empty() {
                self.disjoint_pairs.retain(|&(a, b)| a != v && b != v);
            }
        }
    }

    /// F02: Check if handle `v` has been invalidated by an `arena.reset()`.
    fn is_handle_reset(&self, v: VReg, regions: &RegionInterner) -> Option<String> {
        if self.stale_handles.is_empty() || !self.stale_handles.contains(&v) {
            return None;
        }
        Some(
            self.region_origins.get(&v)
                .map(|s| regions.first_name(s).to_string())
                .unwrap_or_else(|| "arena".into()),
        )
    }

    /// Wave-22 (`P0-TRAP-05`): Check if handle or arena `v` is backed by a frozen region.
    fn is_region_frozen(&self, v: VReg, regions: &RegionInterner) -> Option<String> {
        if self.frozen_regions.is_empty() {
            return None;
        }
        let rs = self.region_origins.get(&v)?;
        if rs.intersects(&self.frozen_regions) {
            Some(regions.first_name(rs).to_string())
        } else {
            None
        }
    }

    /// Wave-22 (#8): Prove `0 <= idx < const_len` using interval bounds + DBM relations.
    fn proves_in_const_bounds(&self, idx: VReg, const_len: i128, legacy_prover: bool) -> bool {
        if const_len <= 0 {
            return false;
        }
        let Some(iv) = self.intervals.get(&idx).copied() else {
            return false;
        };
        if iv.lo < 0 {
            return false;
        }
        if iv.hi < const_len {
            return true;
        }
        // Check DBM against any VReg `k` whose upper bound is `<= const_len` (for `idx < k`)
        // or `< const_len` (for `idx <= k`).
        for (&k, &kiv) in &self.intervals {
            if kiv.hi <= const_len && self.proves_diff_mode(idx, k, -1, legacy_prover) {
                return true;
            }
            if kiv.hi < const_len && self.proves_diff_mode(idx, k, 0, legacy_prover) {
                return true;
            }
        }
        false
    }

    /// Opt-3: In-place finite-height lattice meet returning `true` iff `self` changed (zero allocations on steady state!).
    fn meet_in_place(&mut self, other: &Self) -> bool {
        let mut changed = false;
        // Wave-21 (#49): Snapshot finite-height `slice_len_intervals` across CFG meet BEFORE dropping
        // mismatched `slice_lens` keys or mutating `self.intervals` (ZERO fresh VRegs created!).
        let mut next_sli: Vec<(VReg, Interval)> = Vec::new();
        for &s in self.slice_lens.keys().chain(self.slice_len_intervals.keys()) {
            let same_lv = match (self.slice_lens.get(&s), other.slice_lens.get(&s)) {
                (Some(l1), Some(l2)) => l1 == l2,
                _ => false,
            };
            if !same_lv || self.slice_len_intervals.contains_key(&s) {
                if let (Some(a), Some(b)) = (
                    self.effective_slice_len_interval(s),
                    other.effective_slice_len_interval(s),
                ) {
                    if !next_sli.iter().any(|&(k, _)| k == s) {
                        next_sli.push((s, a.hull(b)));
                    }
                }
            }
        }

        // v0.11 (#40): Check semantic diff entailment BEFORE mutating `self.intervals` to the hull!
        let mut to_add_diffs: Vec<((VReg, VReg), i128)> = Vec::new();
        for (&(u, v), &c2) in &other.diffs {
            if !self.diffs.contains_key(&(u, v)) && self.interval_implies_diff(u, v, c2) {
                to_add_diffs.push(((u, v), c2));
            }
        }
        self.intervals.retain(|&k, iv1| {
            if let Some(&iv2) = other.intervals.get(&k) {
                let h = iv1.hull(iv2);
                if h != *iv1 {
                    *iv1 = h;
                    changed = true;
                }
                true
            } else {
                changed = true;
                false
            }
        });
        let before_nz = self.nonzero.len();
        self.nonzero.retain(|k| other.nonzero.contains(k));
        if self.nonzero.len() != before_nz { changed = true; }

        let mut diffs_changed = false;
        self.diffs.retain(|&(u, v), c1| {
            if let Some(&c2) = other.diffs.get(&(u, v)) {
                let m = (*c1).max(c2);
                if m != *c1 {
                    *c1 = m;
                    diffs_changed = true;
                }
                true
            } else if other.interval_implies_diff(u, v, *c1) {
                true
            } else {
                diffs_changed = true;
                false
            }
        });
        for ((u, v), c) in to_add_diffs {
            self.diffs.insert((u, v), c);
            self.mark_flag(u, FLAG_DIFF);
            self.mark_flag(v, FLAG_DIFF);
            diffs_changed = true;
        }
        if diffs_changed {
            self.invalidate_dbm_cache();
            changed = true;
        }

        let before_sl = self.slice_lens.len();
        self.slice_lens.retain(|s, l1| other.slice_lens.get(s) == Some(l1));
        if self.slice_lens.len() != before_sl { changed = true; }

        let before_sli = self.slice_len_intervals.len();
        self.slice_len_intervals.retain(|&s, iv| {
            if let Some(&(_, h)) = next_sli.iter().find(|&&(k, _)| k == s) {
                if *iv != h {
                    *iv = h;
                    changed = true;
                }
                true
            } else {
                false
            }
        });
        if self.slice_len_intervals.len() != before_sli { changed = true; }
        for (s, h) in next_sli {
            if self.slice_len_intervals.get(&s) != Some(&h) {
                self.insert_slice_len_interval(s, h);
                changed = true;
            }
        }

        if !other.region_origins.is_empty() {
            for (&v, s2) in &other.region_origins {
                if s2.is_empty() { continue; }
                let entry = self.region_origins.entry(v).or_default();
                if entry.union_in_place(s2) {
                    self.mark_flag(v, FLAG_OTHER);
                    changed = true;
                }
            }
        }
        for &v in &other.stale_handles {
            if self.stale_handles.insert(v) {
                self.mark_flag(v, FLAG_OTHER);
                changed = true;
            }
        }
        self.provs.retain(|v, p1| {
            if let Some(&p2) = other.provs.get(v) {
                if *p1 != p2 && *p1 != Provenance::ExternMayAlias {
                    *p1 = Provenance::ExternMayAlias;
                    changed = true;
                }
                true
            } else {
                changed = true;
                false
            }
        });
        let before_dj = self.disjoint_pairs.len();
        self.disjoint_pairs.retain(|p| other.disjoint_pairs.contains(p));
        if self.disjoint_pairs.len() != before_dj { changed = true; }

        let before_st = self.iv_stride.len();
        self.iv_stride.retain(|v, st1| other.iv_stride.get(v) == Some(st1));
        if self.iv_stride.len() != before_st { changed = true; }

        let before_al = self.base_aligned64.len();
        self.base_aligned64.retain(|v| other.base_aligned64.contains(v));
        if self.base_aligned64.len() != before_al { changed = true; }

        let before_cd = self.cmp_defs.len();
        self.cmp_defs.retain(|c, cd1| other.cmp_defs.get(c) == Some(cd1));
        if self.cmp_defs.len() != before_cd { changed = true; }

        let before_pb = self.product_bounds.len();
        self.product_bounds.retain(|pb| other.product_bounds.contains(pb));
        if self.product_bounds.len() != before_pb { changed = true; }

        let before_cpb = self.const_product_bounds.len();
        self.const_product_bounds.retain(|pb| other.const_product_bounds.contains(pb));
        if self.const_product_bounds.len() != before_cpb { changed = true; }

        let before_md = self.mul_defs.len();
        self.mul_defs.retain(|m, md1| other.mul_defs.get(m) == Some(md1));
        if self.mul_defs.len() != before_md { changed = true; }

        let before_af = self.agg_fields.len();
        self.agg_fields.retain(|k, f1| other.agg_fields.get(k) == Some(f1));
        if self.agg_fields.len() != before_af { changed = true; }

        let before_cd2 = self.cast_defs.len();
        self.cast_defs.retain(|k, d1| other.cast_defs.get(k) == Some(d1));
        if self.cast_defs.len() != before_cd2 { changed = true; }

        let before_sd = self.subslice_defs.len();
        self.subslice_defs.retain(|k, s1| other.subslice_defs.get(k) == Some(s1));
        if self.subslice_defs.len() != before_sd { changed = true; }

        let before_iof = self.inout_final.len();
        self.inout_final.retain(|k, v1| other.inout_final.get(k) == Some(v1));
        if self.inout_final.len() != before_iof { changed = true; }

        // Wave-26 (`#59`): Meet `sub_rels` keeping common `(a, b, c)` with `k1.max(k2)`.
        let before_sr = self.sub_rels.clone();
        self.sub_rels.retain_mut(|(a, b, c, k1)| {
            if let Some((_, _, _, k2)) = other.sub_rels.iter().find(|&&(oa, ob, oc, _)| oa == *a && ob == *b && oc == *c) {
                *k1 = (*k1).max(*k2);
                true
            } else {
                false
            }
        });
        if self.sub_rels != before_sr { changed = true; }

        // Wave-26 (`#58`): Meet `fp_intervals` via hull & `fp_le` via intersection.
        let mut next_fp: FastMap<VReg, FpInterval> = fast_map_with_cap(self.fp_intervals.len());
        for (&v, &f1) in &self.fp_intervals {
            if let Some(&f2) = other.fp_intervals.get(&v) {
                let h = f1.hull(f2);
                if h != f1 { changed = true; }
                next_fp.insert(v, h);
            } else {
                changed = true;
            }
        }
        if next_fp.len() != self.fp_intervals.len() { changed = true; }
        self.fp_intervals = next_fp;
        let before_fple = self.fp_le.clone();
        self.fp_le.retain_mut(|(a, b, s1)| {
            if let Some(&(_, _, s2)) = other.fp_le.iter().find(|&&(oa, ob, _)| oa == *a && ob == *b) {
                *s1 = *s1 && s2;
                true
            } else {
                false
            }
        });
        if self.fp_le != before_fple { changed = true; }

        for &v in &other.active_leases {
            if self.active_leases.insert(v) { changed = true; }
        }
        if self.leased_regions.union_in_place(&other.leased_regions) {
            changed = true;
        }
        if self.frozen_regions.union_in_place(&other.frozen_regions) {
            changed = true;
        }
        let new_mm = self.lease_mismatch || other.lease_mismatch || (self.lease_stack != other.lease_stack);
        if new_mm != self.lease_mismatch {
            self.lease_mismatch = new_mm;
            changed = true;
        }
        if self.lease_stack != other.lease_stack && !self.lease_stack.is_empty() {
            self.lease_stack.clear();
            changed = true;
        }
        changed
    }

    /// Opt-3 + v0.11 (#30/#40/#48): In-place monotone widening with typed bounds clamping
    /// (unsigned NEVER widens below 0!) and per-VReg comparison threshold widening (<= 8 thresholds/VReg).
    fn widen_in_place(&mut self, next: &Self) -> bool {
        self.widen_in_place_typed(next, &[], &FastMap::default())
    }

    fn widen_in_place_typed(&mut self, next: &Self, vreg_types: &[MirType], vreg_thresholds: &FastMap<VReg, Vec<i128>>) -> bool {
        let mut changed = false;
        // Wave-21 (#49): Snapshot finite-height `slice_len_intervals` before widening intervals/slice_lens!
        let mut next_sli_w: Vec<(VReg, Interval)> = Vec::new();
        for &s in self.slice_lens.keys().chain(self.slice_len_intervals.keys()) {
            let same_lv = match (self.slice_lens.get(&s), next.slice_lens.get(&s)) {
                (Some(l1), Some(l2)) => l1 == l2,
                _ => false,
            };
            if !same_lv || self.slice_len_intervals.contains_key(&s) {
                if let (Some(iv_old), Some(iv_new)) = (
                    self.effective_slice_len_interval(s),
                    next.effective_slice_len_interval(s),
                ) {
                    if !next_sli_w.iter().any(|&(k, _)| k == s) {
                        let tlo = 0i128;
                        let thi = MAX_CANONICAL_LEN as i128;
                        let lo = if iv_new.lo < iv_old.lo { tlo } else { iv_old.lo };
                        let hi = if iv_new.hi > iv_old.hi { thi } else { iv_old.hi };
                        next_sli_w.push((s, Interval { lo: lo.max(tlo), hi: hi.min(thi) }));
                    }
                }
            }
        }

        // Preserve diff edges entailed on `self` before widening intervals!
        let mut to_add_diffs: Vec<((VReg, VReg), i128)> = Vec::new();
        for (&(u, v), &c2) in &next.diffs {
            if !self.diffs.contains_key(&(u, v)) && self.interval_implies_diff(u, v, c2) {
                to_add_diffs.push(((u, v), c2));
            }
        }
        self.intervals.retain(|&k, iv_old| {
            if let Some(&iv_new) = next.intervals.get(&k) {
                let (tlo, thi) = type_bounds_for_vreg(vreg_types, k);
                let thresholds: &[i128] = vreg_thresholds.get(&k).map(Vec::as_slice).unwrap_or(&[]);
                let lo = if iv_new.lo < iv_old.lo {
                    thresholds.iter().rev().copied()
                        .find(|&t| t >= tlo && t <= iv_new.lo)
                        .unwrap_or(tlo)
                } else {
                    iv_old.lo
                };
                let hi = if iv_new.hi > iv_old.hi {
                    thresholds.iter().copied()
                        .find(|&t| t <= thi && t >= iv_new.hi)
                        .unwrap_or(thi)
                } else {
                    iv_old.hi
                };
                let widened = Interval { lo: lo.max(tlo), hi: hi.min(thi) };
                if widened != *iv_old {
                    *iv_old = widened;
                    changed = true;
                }
                true
            } else {
                changed = true;
                false
            }
        });
        let before_nz = self.nonzero.len();
        self.nonzero.retain(|k| next.nonzero.contains(k));
        if self.nonzero.len() != before_nz { changed = true; }

        // Drop any diff edge missing in `next` (unless implied by `next` intervals) or that grew looser (`next_c > old_c`)
        let before_df = self.diffs.len();
        self.diffs.retain(|&(u, v), old_c| {
            next.diffs.get(&(u, v)).is_some_and(|&c2| c2 <= *old_c)
                || next.interval_implies_diff(u, v, *old_c)
        });
        let mut df_changed = self.diffs.len() != before_df;
        for ((u, v), c) in to_add_diffs {
            self.diffs.insert((u, v), c);
            self.mark_flag(u, FLAG_DIFF);
            self.mark_flag(v, FLAG_DIFF);
            df_changed = true;
        }
        if df_changed {
            self.invalidate_dbm_cache();
            changed = true;
        }

        let before_sl = self.slice_lens.len();
        self.slice_lens.retain(|s, l1| next.slice_lens.get(s) == Some(l1));
        if self.slice_lens.len() != before_sl { changed = true; }

        let before_sli = self.slice_len_intervals.len();
        self.slice_len_intervals.retain(|&s, iv| {
            if let Some(&(_, w)) = next_sli_w.iter().find(|&&(k, _)| k == s) {
                if *iv != w {
                    *iv = w;
                    changed = true;
                }
                true
            } else {
                false
            }
        });
        if self.slice_len_intervals.len() != before_sli { changed = true; }
        for (s, w) in next_sli_w {
            if self.slice_len_intervals.get(&s) != Some(&w) {
                self.insert_slice_len_interval(s, w);
                changed = true;
            }
        }

        if !next.region_origins.is_empty() {
            for (&v, s2) in &next.region_origins {
                if s2.is_empty() { continue; }
                let entry = self.region_origins.entry(v).or_default();
                if entry.union_in_place(s2) {
                    self.mark_flag(v, FLAG_OTHER);
                    changed = true;
                }
            }
        }
        for &v in &next.stale_handles {
            if self.stale_handles.insert(v) {
                self.mark_flag(v, FLAG_OTHER);
                changed = true;
            }
        }
        self.provs.retain(|v, p1| {
            if let Some(&p2) = next.provs.get(v) {
                if *p1 != p2 && *p1 != Provenance::ExternMayAlias {
                    *p1 = Provenance::ExternMayAlias;
                    changed = true;
                }
                true
            } else {
                changed = true;
                false
            }
        });
        let before_dj = self.disjoint_pairs.len();
        self.disjoint_pairs.retain(|p| next.disjoint_pairs.contains(p));
        if self.disjoint_pairs.len() != before_dj { changed = true; }

        let before_st = self.iv_stride.len();
        self.iv_stride.retain(|v, st1| next.iv_stride.get(v) == Some(st1));
        if self.iv_stride.len() != before_st { changed = true; }

        let before_al = self.base_aligned64.len();
        self.base_aligned64.retain(|v| next.base_aligned64.contains(v));
        if self.base_aligned64.len() != before_al { changed = true; }

        let before_cd = self.cmp_defs.len();
        self.cmp_defs.retain(|c, cd1| next.cmp_defs.get(c) == Some(cd1));
        if self.cmp_defs.len() != before_cd { changed = true; }

        let before_pb = self.product_bounds.len();
        self.product_bounds.retain(|pb| next.product_bounds.contains(pb));
        if self.product_bounds.len() != before_pb { changed = true; }

        let before_cpb = self.const_product_bounds.len();
        self.const_product_bounds.retain(|pb| next.const_product_bounds.contains(pb));
        if self.const_product_bounds.len() != before_cpb { changed = true; }

        let before_md = self.mul_defs.len();
        self.mul_defs.retain(|m, md1| next.mul_defs.get(m) == Some(md1));
        if self.mul_defs.len() != before_md { changed = true; }

        let before_af = self.agg_fields.len();
        self.agg_fields.retain(|k, f1| next.agg_fields.get(k) == Some(f1));
        if self.agg_fields.len() != before_af { changed = true; }

        let before_cd2 = self.cast_defs.len();
        self.cast_defs.retain(|k, d1| next.cast_defs.get(k) == Some(d1));
        if self.cast_defs.len() != before_cd2 { changed = true; }

        let before_sd = self.subslice_defs.len();
        self.subslice_defs.retain(|k, s1| next.subslice_defs.get(k) == Some(s1));
        if self.subslice_defs.len() != before_sd { changed = true; }

        let before_iof = self.inout_final.len();
        self.inout_final.retain(|k, v1| next.inout_final.get(k) == Some(v1));
        if self.inout_final.len() != before_iof { changed = true; }

        // Wave-26 (`#59`): Widen `sub_rels` keeping `(a, b, c, k_old)` iff `next` proves `k_next <= k_old`.
        let before_sr = self.sub_rels.len();
        self.sub_rels.retain(|&(a, b, c, k_old)| {
            next.sub_rels.iter().any(|&(na, nb, nc, k_next)| na == a && nb == b && nc == c && k_next <= k_old)
        });
        if self.sub_rels.len() != before_sr { changed = true; }

        // Wave-26 (`#58`): Widen `fp_intervals` (standard float widening to ±inf on moving endpoints) & `fp_le`.
        let mut next_fp: FastMap<VReg, FpInterval> = fast_map_with_cap(self.fp_intervals.len());
        for (&v, &f1) in &self.fp_intervals {
            if let Some(&f2) = next.fp_intervals.get(&v) {
                let mut w = f1;
                if f2.lo < f1.lo { w.lo = f64::NEG_INFINITY; }
                if f2.hi > f1.hi { w.hi = f64::INFINITY; }
                w.can_be_nan = f1.can_be_nan || f2.can_be_nan;
                w.can_be_neg_zero = f1.can_be_neg_zero || f2.can_be_neg_zero;
                if w != f1 { changed = true; }
                next_fp.insert(v, w);
            } else {
                changed = true;
            }
        }
        if next_fp.len() != self.fp_intervals.len() { changed = true; }
        self.fp_intervals = next_fp;
        let before_fple = self.fp_le.len();
        self.fp_le.retain(|&(a, b, s1)| {
            next.fp_le.iter().any(|&(na, nb, s2)| na == a && nb == b && (!s1 || s2))
        });
        if self.fp_le.len() != before_fple { changed = true; }

        for &v in &next.active_leases {
            if self.active_leases.insert(v) { changed = true; }
        }
        if self.leased_regions.union_in_place(&next.leased_regions) {
            changed = true;
        }
        if self.frozen_regions.union_in_place(&next.frozen_regions) {
            changed = true;
        }
        let new_mm = self.lease_mismatch || next.lease_mismatch || (self.lease_stack != next.lease_stack);
        if new_mm != self.lease_mismatch {
            self.lease_mismatch = new_mm;
            changed = true;
        }
        if self.lease_stack != next.lease_stack && !self.lease_stack.is_empty() {
            self.lease_stack.clear();
            changed = true;
        }
        changed
    }

    /// Opt-3 + v0.11 (#48): In-place hard top-widen clamped to each VReg's primitive type bounds.
    fn widen_to_top_in_place(&mut self, next: &Self) -> bool {
        self.widen_to_top_in_place_typed(next, &[])
    }

    fn widen_to_top_in_place_typed(&mut self, next: &Self, vreg_types: &[MirType]) -> bool {
        let mut changed = self.meet_in_place(next);
        for (&k, iv) in self.intervals.iter_mut() {
            let (tlo, thi) = type_bounds_for_vreg(vreg_types, k);
            let target = Interval { lo: tlo, hi: thi };
            if *iv != target {
                *iv = target;
                changed = true;
            }
        }
        for (_, iv) in self.slice_len_intervals.iter_mut() {
            if *iv != Interval::U64_CANON {
                *iv = Interval::U64_CANON;
                changed = true;
            }
        }
        if !self.diffs.is_empty() { self.diffs.clear(); self.invalidate_dbm_cache(); changed = true; }
        if !self.nonzero.is_empty() { self.nonzero.clear(); changed = true; }
        if !self.iv_stride.is_empty() { self.iv_stride.clear(); changed = true; }
        if !self.base_aligned64.is_empty() { self.base_aligned64.clear(); changed = true; }
        if !self.disjoint_pairs.is_empty() { self.disjoint_pairs.clear(); changed = true; }
        if !self.cmp_defs.is_empty() { self.cmp_defs.clear(); changed = true; }
        if !self.product_bounds.is_empty() { self.product_bounds.clear(); changed = true; }
        if !self.mul_defs.is_empty() { self.mul_defs.clear(); changed = true; }
        if !self.cast_defs.is_empty() { self.cast_defs.clear(); changed = true; }
        if !self.subslice_defs.is_empty() { self.subslice_defs.clear(); changed = true; }
        if !self.sub_rels.is_empty() { self.sub_rels.clear(); changed = true; }
        if !self.fp_intervals.is_empty() { self.fp_intervals.clear(); changed = true; }
        if !self.fp_le.is_empty() { self.fp_le.clear(); changed = true; }
        changed
    }

    /// F01 + F02 + R3-2: Sound finite-height lattice meet at CFG join points (`pred1 ⊔ pred2`).
    pub fn meet(&self, other: &Self) -> Self {
        let mut out = self.clone();
        out.meet_in_place(other);
        out
    }

    /// Sound monotone widening for loop headers so fixpoint converges to a genuine post-fixpoint!
    pub fn widen(&self, next: &Self) -> Self {
        let mut out = self.clone();
        out.widen_in_place(next);
        out
    }

    /// Hard top-widen fallback guaranteeing post-fixpoint convergence in finite steps without dropping edges!
    pub fn widen_to_top(&self, next: &Self) -> Self {
        let mut out = self.clone();
        out.widen_to_top_in_place(next);
        out
    }

    /// Opt-3: Verify and cache global DBM consistency once per `diffs` state (exact 1:1 with `decide_dbm_edges` Phase 1!).
    fn ensure_dbm_consistent(&self) -> DbmCacheState {
        let cur = self.dbm_cache.get();
        let dlen = self.diffs.len();
        if cur != DbmCacheState::Dirty && self.dbm_cached_len.get() == dlen {
            return cur;
        }
        let state = if dlen == 0 {
            DbmCacheState::Consistent { node_count: 0, safe_phase2: true }
        } else {
            let mut nodes: Vec<u32> = Vec::with_capacity((dlen * 2).min(130));
            let mut node_idx: FastMap<u32, usize> = fast_map_with_cap((dlen * 2).min(130));
            let mut edges: Vec<(usize, usize, i128)> = Vec::with_capacity(dlen);
            let mut has_neg = false;
            let mut max_abs_w: i128 = 0;
            let mut weight_overflow = false;
            let mut node_limit_hit = false;
            for (&(u, v), &w) in &self.diffs {
                if !in_dbm_range(w) {
                    weight_overflow = true;
                    break;
                }
                let aw = w.abs();
                if aw > max_abs_w { max_abs_w = aw; }
                if w < 0 { has_neg = true; }
                if !node_limit_hit {
                    let ui = *node_idx.entry(u).or_insert_with(|| { let i = nodes.len(); nodes.push(u); i });
                    let vi = *node_idx.entry(v).or_insert_with(|| { let i = nodes.len(); nodes.push(v); i });
                    if nodes.len() > 128 {
                        node_limit_hit = true;
                    } else {
                        edges.push((ui, vi, w));
                    }
                }
            }
            if weight_overflow {
                DbmCacheState::Overflow
            } else if node_limit_hit {
                if max_abs_w > (1i128 << 60) {
                    DbmCacheState::Overflow
                } else {
                    DbmCacheState::NodeLimitExceeded
                }
            } else if !has_neg {
                // Every edge weight is >= 0 and in_dbm_range -> cyc_dist stays 0 on all nodes -> guaranteed Consistent!
                DbmCacheState::Consistent {
                    node_count: nodes.len(),
                    safe_phase2: max_abs_w <= (1i128 << 60),
                }
            } else if max_abs_w > (1i128 << 60) {
                // Rare extreme weights (> 2^60): fall back to canonical sorted Bellman-Ford for exact precedence
                let mut sorted: Vec<(u32, u32, i128)> = self.diffs.iter().map(|(&(u, v), &w)| (u, v, w)).collect();
                sorted.sort_unstable();
                match decide_dbm_edges(&sorted, nodes[0], nodes[0], 0) {
                    DbmVerdict::Inconsistent => DbmCacheState::Inconsistent,
                    DbmVerdict::UnknownOverflow => DbmCacheState::Overflow,
                    _ => DbmCacheState::Consistent { node_count: nodes.len(), safe_phase2: false },
                }
            } else {
                // Standard bounded weights (|w| <= 2^60): Phase 1 cannot overflow MAX_DBM_ABS (2^100)!
                let n = nodes.len();
                let mut cyc_dist: Vec<i128> = vec![0i128; n];
                for _ in 0..n {
                    let mut changed = false;
                    for &(u, v, w) in &edges {
                        let nd = cyc_dist[v] + w;
                        if nd < cyc_dist[u] {
                            cyc_dist[u] = nd;
                            changed = true;
                        }
                    }
                    if !changed { break; }
                }
                let mut any_improved = false;
                for &(u, v, w) in &edges {
                    if cyc_dist[v] + w < cyc_dist[u] {
                        any_improved = true;
                        break;
                    }
                }
                if any_improved {
                    DbmCacheState::Inconsistent
                } else {
                    DbmCacheState::Consistent { node_count: n, safe_phase2: true }
                }
            }
        };
        self.dbm_cache.set(state);
        self.dbm_cached_len.set(dlen);
        state
    }

    /// Opt-3: Fast multi-hop Phase-2 query when global DBM is already verified consistent & overflow-free.
    fn proves_diff_multihop_fast(&self, a: VReg, b: VReg, limit: i128) -> bool {
        let mut nodes: Vec<u32> = Vec::with_capacity(self.diffs.len().min(128) + 2);
        let mut node_idx: FastMap<u32, usize> = fast_map_with_cap(self.diffs.len().min(128) + 2);
        let mut add_node = |v: u32| -> usize {
            *node_idx.entry(v).or_insert_with(|| {
                let i = nodes.len();
                nodes.push(v);
                i
            })
        };
        let src = add_node(a);
        let dst = add_node(b);
        let mut edges: Vec<(usize, usize, i128)> = Vec::with_capacity(self.diffs.len());
        for (&(u, v), &w) in &self.diffs {
            let ui = add_node(u);
            let vi = add_node(v);
            edges.push((ui, vi, w));
        }
        let n = nodes.len();
        if n > 128 { return false; }
        let mut dist: Vec<Option<i128>> = vec![None; n];
        dist[dst] = Some(0);
        for _ in 0..n {
            let mut changed = false;
            for &(u, v, w) in &edges {
                let Some(dv) = dist[v] else { continue; };
                let nd = dv + w;
                if dist[u].map_or(true, |cur| nd < cur) {
                    dist[u] = Some(nd);
                    if u == src && nd <= limit {
                        return true;
                    }
                    changed = true;
                }
            }
            if !changed { break; }
        }
        dist[src].is_some_and(|best| best <= limit)
    }

    /// v0.11 (#46): Connected-component DBM solver when global `self.diffs` exceeds 128 nodes.
    /// Extracts ONLY the undirected component containing `{a, b}` (preserving the exact 128-node safety cap
    /// per component so a single 129-node chain still returns `false`, while independent components never fail!).
    fn proves_diff_component_fast(&self, a: VReg, b: VReg, limit: i128) -> bool {
        // First reject if ANY edge weight is outside DBM range (matches `decide_dbm_edges`).
        for &w in self.diffs.values() {
            if !in_dbm_range(w) {
                self.dbm_overflow_hit.set(true);
                return false;
            }
        }
        let mut comp_set: FastSet<VReg> = FastSet::default();
        let mut queue: VecDeque<VReg> = VecDeque::new();
        comp_set.insert(a);
        queue.push_back(a);
        if comp_set.insert(b) {
            queue.push_back(b);
        }
        // Build adjacency over undirected edges on demand (bounded by 128 nodes in component)
        while let Some(cur) = queue.pop_front() {
            for (&(u, v), _) in &self.diffs {
                let nb = if u == cur { Some(v) } else if v == cur { Some(u) } else { None };
                if let Some(n) = nb {
                    if comp_set.insert(n) {
                        if comp_set.len() > 128 {
                            self.dbm_overflow_hit.set(true);
                            return false;
                        }
                        queue.push_back(n);
                    }
                }
            }
        }
        let mut comp_edges: Vec<(u32, u32, i128)> = self.diffs.iter()
            .filter(|(&(u, v), _)| comp_set.contains(&u) && comp_set.contains(&v))
            .map(|(&(u, v), &w)| (u, v, w))
            .collect();
        comp_edges.sort_unstable();
        match decide_dbm_edges(&comp_edges, a, b, limit) {
            DbmVerdict::Entailed(_) => true,
            DbmVerdict::NotEntailed => {
                if let (Some(ia), Some(ib)) = (self.intervals.get(&a), self.intervals.get(&b)) {
                    if let Some(d) = ia.hi.checked_sub(ib.lo) {
                        return in_dbm_range(d) && d <= limit;
                    }
                }
                false
            }
            DbmVerdict::UnknownOverflow => {
                self.dbm_overflow_hit.set(true);
                false
            }
            DbmVerdict::Inconsistent => false,
        }
    }

    /// Opt-3 + v0.11 (#46): Cached-consistency + 1-hop + direct-interval + component fallback for DBM entailment.
    pub fn proves_diff_fast(&self, a: VReg, b: VReg, limit: i128) -> bool {
        if !in_dbm_range(limit) {
            return false;
        }
        match self.ensure_dbm_consistent() {
            DbmCacheState::Inconsistent | DbmCacheState::Overflow | DbmCacheState::Dirty => false,
            DbmCacheState::NodeLimitExceeded => self.proves_diff_component_fast(a, b, limit),
            DbmCacheState::Consistent { node_count, safe_phase2 } => {
                if node_count >= 127 || !safe_phase2 {
                    return matches!(self.proves_diff_verdict(a, b, limit), DbmVerdict::Entailed(_));
                }
                if a == b {
                    return 0 <= limit;
                }
                // 1-Hop Direct Diff Fast Path: O(1)
                if let Some(&w) = self.diffs.get(&(a, b)) {
                    if w <= limit {
                        return true;
                    }
                }
                // Direct Interval Fast Path: O(1) (sound since global DBM consistency already verified!)
                if let (Some(ia), Some(ib)) = (self.intervals.get(&a), self.intervals.get(&b)) {
                    if let Some(d) = ia.hi.checked_sub(ib.lo) {
                        if in_dbm_range(d) && d <= limit {
                            return true;
                        }
                    }
                }
                if (self.get_flag(a) & FLAG_DIFF) == 0 || (self.get_flag(b) & FLAG_DIFF) == 0 {
                    return false;
                }
                self.proves_diff_multihop_fast(a, b, limit)
            }
        }
    }

    /// F06 + R3-7 + P1-06: Checked multi-hop Bellman-Ford DBM closure returning explicit `DbmVerdict`!
    /// Delegates to canonical `decide_dbm_edges` matching `kernel.rs` AND `StateMachines.lean` 1:1.
    pub fn proves_diff_verdict(&self, a: VReg, b: VReg, limit: i128) -> DbmVerdict {
        let mut sorted: Vec<(u32, u32, i128)> = self.diffs.iter().map(|(&(u, v), &w)| (u, v, w)).collect();
        sorted.sort_unstable();
        match decide_dbm_edges(&sorted, a, b, limit) {
            DbmVerdict::NotEntailed => {
                // Checked interval fallback (only after global DBM consistency confirmed!)
                if let (Some(ia), Some(ib)) = (self.intervals.get(&a), self.intervals.get(&b)) {
                    if let Some(d) = ia.hi.checked_sub(ib.lo) {
                        if in_dbm_range(d) && d <= limit {
                            return DbmVerdict::Entailed(Vec::new());
                        }
                    }
                }
                DbmVerdict::NotEntailed
            }
            DbmVerdict::UnknownOverflow => {
                self.dbm_overflow_hit.set(true);
                DbmVerdict::UnknownOverflow
            }
            other => other,
        }
    }

    pub fn proves_diff_witness(&self, a: VReg, b: VReg, limit: i128) -> Option<Vec<(VReg, VReg, i128)>> {
        match self.proves_diff_verdict(a, b, limit) {
            DbmVerdict::Entailed(path) => Some(path),
            _ => None,
        }
    }

    pub fn proves_diff(&self, a: VReg, b: VReg, limit: i128) -> bool {
        self.proves_diff_fast(a, b, limit)
    }

    fn proves_diff_mode(&self, a: VReg, b: VReg, limit: i128, legacy_prover: bool) -> bool {
        if legacy_prover {
            matches!(self.proves_diff_verdict(a, b, limit), DbmVerdict::Entailed(_))
        } else {
            self.proves_diff_fast(a, b, limit)
        }
    }

    pub fn proves_in_bounds(&self, idx: VReg, base: VReg, width: i128) -> bool {
        self.proves_in_bounds_mode(idx, base, width, false)
    }

    fn proves_in_bounds_mode(&self, idx: VReg, base: VReg, width: i128, legacy_prover: bool) -> bool {
        let non_neg = self.intervals.get(&idx).map(|iv| iv.lo >= 0).unwrap_or(false);
        if !non_neg { return false; }
        if let Some(&len_v) = self.slice_lens.get(&base) {
            if self.proves_diff_mode(idx, len_v, -width, legacy_prover) {
                return true;
            }
        }
        if let Some(len_iv) = self.slice_len_intervals.get(&base) {
            if let Some(idx_iv) = self.intervals.get(&idx) {
                if let Some(end) = idx_iv.hi.checked_add(width) {
                    if end <= len_iv.lo {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// F01.b: Only prove 64B alignment from exact constant offset OR proven `(exact_start, exact_step)` congruence!
    pub fn proves_aligned64(&self, base: VReg, idx: VReg, elem_bytes: u32) -> bool {
        if !self.base_aligned64.contains(&base) { return false; }
        let eb = elem_bytes as i128;
        if let Some(iv) = self.intervals.get(&idx) {
            if iv.lo == iv.hi && iv.lo >= 0 {
                if let Some(off) = iv.lo.checked_mul(eb) {
                    if off % 64 == 0 { return true; }
                }
            }
        }
        if let Some(&(exact_start, exact_step)) = self.iv_stride.get(&idx) {
            if exact_start >= 0 && exact_step > 0 {
                if let (Some(s0), Some(st)) = (exact_start.checked_mul(eb), exact_step.checked_mul(eb)) {
                    if s0 % 64 == 0 && st % 64 == 0 { return true; }
                }
            }
        }
        false
    }
}

#[derive(Debug, Clone, Default)]
pub struct ProofSummary {
    pub total_mem_ops: usize,
    pub static_proven_ops: usize,
    pub aligned64_ops: usize,
    pub runtime_checked_ops: usize,
    pub unproven_ops: usize,
    pub dbm_witnesses: usize,
    pub elapsed_us: u64,
}

pub fn decide_dbm_edges(raw_edges: &[(u32, u32, i128)], a: u32, b: u32, limit: i128) -> DbmVerdict {
    if !in_dbm_range(limit) {
        return DbmVerdict::UnknownOverflow;
    }
    for &(_, _, w) in raw_edges {
        if !in_dbm_range(w) {
            return DbmVerdict::UnknownOverflow;
        }
    }
    let mut nodes: Vec<u32> = Vec::new();
    let mut node_idx: FastMap<u32, usize> = fast_map_with_cap(raw_edges.len().min(128) + 2);
    let mut add_node = |v: u32| -> usize {
        if let Some(&i) = node_idx.get(&v) {
            i
        } else {
            let i = nodes.len();
            nodes.push(v);
            node_idx.insert(v, i);
            i
        }
    };
    let src = add_node(a);
    let dst = add_node(b);
    let mut edges: Vec<(usize, usize, i128)> = Vec::with_capacity(raw_edges.len());
    for &(u, v, w) in raw_edges {
        let ui = add_node(u);
        let vi = add_node(v);
        edges.push((ui, vi, w));
    }
    let n = nodes.len();
    if n > 128 {
        return DbmVerdict::UnknownOverflow;
    }

    // Phase 1 (P1-06): Exact `n`-round relaxation + full mutating 1-round check matching Lean `relaxOnceAll` 1:1!
    let mut cyc_dist: Vec<i128> = vec![0i128; n];
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmVerdict::UnknownOverflow; };
            if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
            if nd < cyc_dist[u] {
                cyc_dist[u] = nd;
                changed = true;
            }
        }
        if !changed { break; }
    }
    let mut any_improved = false;
    for &(u, v, w) in &edges {
        let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmVerdict::UnknownOverflow; };
        if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
        if nd < cyc_dist[u] {
            cyc_dist[u] = nd;
            any_improved = true;
        }
    }
    if any_improved {
        return DbmVerdict::Inconsistent;
    }

    if a == b {
        return if 0 <= limit { DbmVerdict::Entailed(Vec::new()) } else { DbmVerdict::NotEntailed };
    }

    // Phase 2: Backward single-source shortest path from `dst` to `src` (`n` rounds).
    let mut dist: Vec<Option<i128>> = vec![None; n];
    let mut next_hop: Vec<Option<(usize, i128)>> = vec![None; n];
    dist[dst] = Some(0);
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(dv) = dist[v] else { continue; };
            let Some(nd) = dv.checked_add(w) else { return DbmVerdict::UnknownOverflow; };
            if !in_dbm_range(nd) { return DbmVerdict::UnknownOverflow; }
            if dist[u].map_or(true, |cur| nd < cur) {
                dist[u] = Some(nd);
                next_hop[u] = Some((v, w));
                changed = true;
            }
        }
        if !changed { break; }
    }
    if let Some(best) = dist[src] {
        if best <= limit {
            let mut path = Vec::new();
            let mut cur = src;
            let mut guard = 0usize;
            while cur != dst && guard <= n {
                guard += 1;
                let Some((nxt, w)) = next_hop[cur] else { return DbmVerdict::NotEntailed; };
                path.push((nodes[cur], nodes[nxt], w));
                cur = nxt;
            }
            if cur == dst {
                return DbmVerdict::Entailed(path);
            }
        }
    }
    DbmVerdict::NotEntailed
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CmpDef {
    pub op: BinOp,
    pub lhs: VReg,
    pub rhs: VReg,
    pub is_float: bool,
}

/// v0.11 (#44): Interprocedural return-slice provenance summary for Raisin functions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RetSliceProv {
    /// Always returns a freshly allocated arena slice or static `.rodata` slice.
    FreshOrStatic,
    /// Returns a slice / sub-slice derived from parameters in `bitmask` (bit `i` = param `i`), plus optional static data.
    FromParams(u64),
    /// Unknown / extern-sourced / mixed -> degrades conservatively to `ExternMayAlias`.
    Unknown,
}

fn type_bounds_for_vreg(vreg_types: &[MirType], v: VReg) -> (i128, i128) {
    if let Some(MirType::Prim(pt)) = vreg_types.get(v as usize) {
        if let Some((plo, phi)) = prim_bounds(*pt) {
            return (plo, phi);
        }
    }
    (Interval::TOP.lo, Interval::TOP.hi)
}

fn fmt_bound(v: i128) -> String {
    if v <= Interval::TOP.lo / 2 {
        "-unbounded".to_string()
    } else if v >= Interval::TOP.hi / 2 {
        "unbounded".to_string()
    } else {
        v.to_string()
    }
}

fn fmt_contract(c: &ContractExpr) -> String {
    match c {
        ContractExpr::Bool(b) => b.to_string(),
        ContractExpr::Int(k) => k.to_string(),
        ContractExpr::Float { ty, bits } => {
            if *ty == PrimType::F32 {
                format!("{}f32", f32::from_bits(*bits as u32))
            } else {
                format!("{}", f64::from_bits(*bits))
            }
        }
        ContractExpr::Var(s) => s.clone(),
        ContractExpr::Len(s) => format!("{}.len", s),
        ContractExpr::Field(p, f) => format!("{}.{}", p, f),
        ContractExpr::FieldLen(p, f) => format!("{}.{}.len", p, f),
        ContractExpr::Bin(op, l, r) => {
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::AddWrap => "+%",
                BinOp::SubWrap => "-%",
                BinOp::MulWrap => "*%",
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                BinOp::BitXor => "^",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "&&",
                BinOp::Or => "||",
            };
            format!("{} {} {}", fmt_contract(l), sym, fmt_contract(r))
        }
    }
}

/// v0.11 (#32/#48): Exact iterative bitset dominators over reachable CFG blocks from entry 0.
fn compute_dominators(f: &MirFn, id_to_idx: &FastMap<BlockId, usize>) -> Vec<Vec<u64>> {
    let n = f.blocks.len();
    let words = (n + 63) / 64;
    if n == 0 { return Vec::new(); }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut reach = vec![false; n];
    let mut q = VecDeque::new();
    reach[0] = true;
    q.push_back(0usize);
    while let Some(bi) = q.pop_front() {
        let mut push_succ = |tid: BlockId| {
            if let Some(&ti) = id_to_idx.get(&tid) {
                preds[ti].push(bi);
                if !reach[ti] {
                    reach[ti] = true;
                    q.push_back(ti);
                }
            }
        };
        match f.blocks[bi].term {
            MirTerm::Goto(t) => push_succ(t),
            MirTerm::Branch { then_bb, else_bb, .. } => {
                push_succ(then_bb);
                push_succ(else_bb);
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }
    }
    let mut all_reach = vec![0u64; words];
    for (i, &r) in reach.iter().enumerate() {
        if r { all_reach[i / 64] |= 1u64 << (i % 64); }
    }
    let mut doms: Vec<Vec<u64>> = vec![all_reach.clone(); n];
    doms[0] = vec![0u64; words];
    doms[0][0] = 1u64;
    for i in 1..n {
        if !reach[i] {
            doms[i] = vec![0u64; words];
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for bi in 1..n {
            if !reach[bi] { continue; }
            let mut new_dom = all_reach.clone();
            let mut any_pred = false;
            for &p in &preds[bi] {
                if !reach[p] { continue; }
                any_pred = true;
                for w in 0..words {
                    new_dom[w] &= doms[p][w];
                }
            }
            if !any_pred {
                new_dom.fill(0);
            }
            new_dom[bi / 64] |= 1u64 << (bi % 64);
            if new_dom != doms[bi] {
                doms[bi] = new_dom;
                changed = true;
            }
        }
    }
    doms
}

#[inline]
fn dominates(doms: &[Vec<u64>], a: usize, b: usize) -> bool {
    doms.get(b)
        .and_then(|bits| bits.get(a / 64))
        .is_some_and(|&w| (w & (1u64 << (a % 64))) != 0)
}

/// v0.11 (#30/#40): Harvest per-VReg comparison thresholds ONLY from constants directly compared
/// against each VReg (`if n < 5`, `while i < 16`) so non-compared loop variables widen in 1 step
/// while guarded loop counters converge cleanly at their exact guard bound (capped at 8 thresholds/VReg!).
fn collect_fn_thresholds(f: &MirFn) -> FastMap<VReg, Vec<i128>> {
    let mut const_vals: FastMap<VReg, i128> = FastMap::default();
    let mut multi_def: FastSet<VReg> = FastSet::default();
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::ConstInt { dst, val, ty } = *inst {
                let v = match ty {
                    PrimType::U8 => (val & 0xFF) as i128,
                    PrimType::U32 => (val & 0xFFFF_FFFF) as i128,
                    PrimType::I32 => (val as i32) as i128,
                    PrimType::I64 => (val as i64) as i128,
                    _ => val as i128,
                };
                if const_vals.insert(dst, v).is_some() {
                    multi_def.insert(dst);
                }
            }
        }
    }
    for v in multi_def { const_vals.remove(&v); }
    let mut out: FastMap<VReg, Vec<i128>> = FastMap::default();
    let mut push_t = |vr: VReg, k: i128| {
        if k > Interval::TOP.lo / 2 && k < Interval::TOP.hi / 2 {
            let entry = out.entry(vr).or_default();
            if entry.len() < 12 {
                entry.push(k);
                if let Some(m1) = k.checked_sub(1) { entry.push(m1); }
                if let Some(p1) = k.checked_add(1) { entry.push(p1); }
            }
        }
    };
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::Binary { op, lhs, rhs, .. } = *inst {
                if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) {
                    if let Some(&rk) = const_vals.get(&rhs) {
                        push_t(lhs, rk);
                    }
                    if let Some(&lk) = const_vals.get(&lhs) {
                        push_t(rhs, lk);
                    }
                }
            }
        }
    }
    for vals in out.values_mut() {
        vals.sort_unstable();
        vals.dedup();
        if vals.len() > 8 {
            vals.truncate(8);
        }
    }
    out
}

struct InterprocTables {
    fn_id_map: FastMap<String, usize>,
    fn_effects: Vec<EffectKind>,
    fn_inout_flags: Vec<Vec<bool>>,
    /// v0.4 (Issue #2): Per-param flag for value-inout params (`Prim | Struct | Enum`)
    /// whose caller facts MUST be killed across `Call`.
    fn_value_inout_flags: Vec<Vec<bool>>,
    fn_contracts: Vec<(Vec<String>, Vec<ContractExpr>)>,
    /// v0.9 (#16, #21): Callee postconditions & parameter layouts for call-site `ensures` injection and struct-field contracts.
    fn_ensures: Vec<Vec<ContractExpr>>,
    fn_param_names: Vec<Vec<String>>,
    fn_param_tys: Vec<Vec<MirType>>,
    fn_param_is_inout: Vec<Vec<bool>>,
    fn_ret_tys: Vec<MirType>,
    /// v0.11 (#23): Provably unmodified `(param_idx, field_idx)` pairs for `inout Struct` parameters.
    fn_unchanged_struct_fields: Vec<Vec<(usize, u32)>>,
    /// v0.11 (#44): Interprocedural return-slice provenance summary per Raisin function.
    fn_ret_prov: Vec<RetSliceProv>,
    struct_layouts: std::collections::BTreeMap<String, MirStructLayout>,
    fn_resets: Vec<Vec<usize>>,
    /// Wave-22 (`P0-TRAP-05` / `P0-TRAP-04`): Interprocedural arena-freeze summary per function.
    fn_freezes: Vec<Vec<usize>>,
    extern_effects: FastMap<String, EffectKind>,
    extern_inout_flags: FastMap<String, Vec<bool>>,
    /// v0.10 (S2-ext1): Track extern value-inout params so caller facts are killed on extern calls too!
    extern_value_inout_flags: FastMap<String, Vec<bool>>,
    extern_rets: FastMap<String, Provenance>,
}

pub fn prove_module(module: &mut MirModule) -> Result<ProofSummary, Vec<Diagnostic>> {
    let t0 = std::time::Instant::now();
    let mut errs = Vec::new();
    let mut summary = ProofSummary::default();

    let nfuncs = module.funcs.len();
    let mut fn_id_map: FastMap<String, usize> =
        HashMap::with_capacity_and_hasher(nfuncs, BuildHasherDefault::default());
    let mut fn_effects: Vec<EffectKind> = Vec::with_capacity(nfuncs);
    let mut fn_inout_flags: Vec<Vec<bool>> = Vec::with_capacity(nfuncs);
    let mut fn_value_inout_flags: Vec<Vec<bool>> = Vec::with_capacity(nfuncs);
    let mut fn_contracts: Vec<(Vec<String>, Vec<ContractExpr>)> = Vec::with_capacity(nfuncs);
    let mut fn_ensures: Vec<Vec<ContractExpr>> = Vec::with_capacity(nfuncs);
    let mut fn_param_names: Vec<Vec<String>> = Vec::with_capacity(nfuncs);
    let mut fn_param_tys: Vec<Vec<MirType>> = Vec::with_capacity(nfuncs);
    let mut fn_param_is_inout: Vec<Vec<bool>> = Vec::with_capacity(nfuncs);
    let mut fn_ret_tys: Vec<MirType> = Vec::with_capacity(nfuncs);
    let mut has_any_arena = false;

    for (fi, f) in module.funcs.iter().enumerate() {
        fn_id_map.insert(f.name.clone(), fi);
        fn_effects.push(f.effect);
        let mut io_flags = Vec::with_capacity(f.params.len());
        let mut val_io_flags = Vec::with_capacity(f.params.len());
        let mut p_inouts = Vec::with_capacity(f.params.len());
        for p in &f.params {
            if p.ty.is_region_mgr() { has_any_arena = true; }
            io_flags.push(p.is_inout && (p.ty.is_slice_like() || matches!(p.ty, MirType::Table { .. }) || p.ty.is_region_mgr()));
            val_io_flags.push(p.is_inout && is_value_inout_ty(&p.ty));
            p_inouts.push(p.is_inout);
        }
        fn_inout_flags.push(io_flags);
        fn_value_inout_flags.push(val_io_flags);
        let pnames: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let ptys: Vec<MirType> = f.params.iter().map(|p| p.ty.clone()).collect();
        if f.requires.is_empty() {
            fn_contracts.push((Vec::new(), Vec::new()));
        } else {
            fn_contracts.push((pnames.clone(), f.requires.clone()));
        }
        fn_ensures.push(f.ensures.clone());
        fn_param_names.push(pnames);
        fn_param_tys.push(ptys);
        fn_param_is_inout.push(p_inouts);
        fn_ret_tys.push(f.ret_ty.clone());
    }

    let mut extern_effects: FastMap<String, EffectKind> =
        HashMap::with_capacity_and_hasher(module.externs.len(), BuildHasherDefault::default());
    let mut extern_inout_flags: FastMap<String, Vec<bool>> =
        HashMap::with_capacity_and_hasher(module.externs.len(), BuildHasherDefault::default());
    let mut extern_value_inout_flags: FastMap<String, Vec<bool>> =
        HashMap::with_capacity_and_hasher(module.externs.len(), BuildHasherDefault::default());
    let mut extern_rets: FastMap<String, Provenance> =
        HashMap::with_capacity_and_hasher(module.externs.len(), BuildHasherDefault::default());
    for (k, v) in &module.externs {
        extern_effects.insert(k.clone(), v.effect);
        extern_inout_flags.insert(
            k.clone(),
            v.param_tys.iter().zip(v.param_inouts.iter())
                .map(|(t, &io)| io && (t.is_slice_like() || matches!(t, MirType::Table { .. } | MirType::Arena(_))))
                .collect(),
        );
        extern_value_inout_flags.insert(
            k.clone(),
            v.param_tys.iter().zip(v.param_inouts.iter())
                .map(|(t, &io)| io && is_value_inout_ty(t))
                .collect(),
        );
        extern_rets.insert(k.clone(), Provenance::ExternMayAlias);
    }

    // Dense Vec-indexed transitive arena/extent-pool reset & freeze summaries!
    let mut fn_resets: Vec<Vec<usize>> = vec![Vec::new(); nfuncs];
    let mut fn_freezes: Vec<Vec<usize>> = vec![Vec::new(); nfuncs];
    if has_any_arena {
        let mut fn_resets_sets: Vec<HashSet<usize>> = vec![HashSet::new(); nfuncs];
        let mut fn_freezes_sets: Vec<HashSet<usize>> = vec![HashSet::new(); nfuncs];
        let mut fn_arena_aliases: Vec<HashMap<VReg, HashSet<usize>>> = Vec::with_capacity(nfuncs);
        for (fi, f) in module.funcs.iter().enumerate() {
            let mut amap: HashMap<VReg, HashSet<usize>> = HashMap::new();
            for (pi, p) in f.params.iter().enumerate() {
                if p.ty.is_region_mgr() {
                    amap.entry(p.vreg).or_default().insert(pi);
                }
            }
            if !amap.is_empty() {
                let mut changed_a = true;
                while changed_a {
                    changed_a = false;
                    for bb in &f.blocks {
                        for inst in &bb.insts {
                            match inst {
                                MirInst::Copy { dst, src, .. } => {
                                    if let Some(srcs) = amap.get(src).cloned() {
                                        let entry = amap.entry(*dst).or_default();
                                        for idx in srcs {
                                            if entry.insert(idx) { changed_a = true; }
                                        }
                                    }
                                }
                                MirInst::Call { dst: Some(d), args, .. }
                                    if f.vreg_types[*d as usize].is_region_mgr() =>
                                {
                                    let mut inherited = Vec::new();
                                    for &a in args {
                                        if let Some(srcs) = amap.get(&a) {
                                            inherited.extend(srcs.iter().copied());
                                        }
                                    }
                                    if !inherited.is_empty() {
                                        let entry = amap.entry(*d).or_default();
                                        for idx in inherited {
                                            if entry.insert(idx) { changed_a = true; }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                let rset = &mut fn_resets_sets[fi];
                let fset = &mut fn_freezes_sets[fi];
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } => {
                                if let Some(pis) = amap.get(arena) {
                                    rset.extend(pis.iter().copied());
                                }
                            }
                            MirInst::ExtentUnmap { pool, .. } | MirInst::ExtentPoolDestroy { pool, .. } => {
                                if let Some(pis) = amap.get(pool) {
                                    rset.extend(pis.iter().copied());
                                }
                            }
                            MirInst::ArenaFreeze { arena, .. } => {
                                if let Some(pis) = amap.get(arena) {
                                    fset.extend(pis.iter().copied());
                                }
                            }
                            MirInst::Call { callee, args, is_extern, .. } if *is_extern || !fn_id_map.contains_key(callee) => {
                                for &arg_v in args {
                                    if let Some(pis) = amap.get(&arg_v) {
                                        rset.extend(pis.iter().copied());
                                        if matches!(f.vreg_types.get(arg_v as usize), Some(MirType::Arena(_))) {
                                            fset.extend(pis.iter().copied());
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            fn_arena_aliases.push(amap);
        }
        let mut changed_r = true;
        while changed_r {
            changed_r = false;
            for (fi, f) in module.funcs.iter().enumerate() {
                let amap = &fn_arena_aliases[fi];
                if amap.is_empty() { continue; }
                let mut newly_reset: Vec<usize> = Vec::new();
                let mut newly_frozen: Vec<usize> = Vec::new();
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        if let MirInst::Call { callee, args, is_extern: false, .. } = inst {
                            if let Some(&cid) = fn_id_map.get(callee) {
                                for &ci in &fn_resets_sets[cid] {
                                    if let Some(&arg_v) = args.get(ci) {
                                        if let Some(pis) = amap.get(&arg_v) {
                                            newly_reset.extend(pis.iter().copied());
                                        }
                                    }
                                }
                                for &ci in &fn_freezes_sets[cid] {
                                    if let Some(&arg_v) = args.get(ci) {
                                        if let Some(pis) = amap.get(&arg_v) {
                                            newly_frozen.extend(pis.iter().copied());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for pi in newly_reset {
                    if fn_resets_sets[fi].insert(pi) { changed_r = true; }
                }
                for pi in newly_frozen {
                    if fn_freezes_sets[fi].insert(pi) { changed_r = true; }
                }
            }
        }
        for (fi, s) in fn_resets_sets.into_iter().enumerate() {
            if !s.is_empty() {
                let mut v: Vec<usize> = s.into_iter().collect();
                v.sort_unstable();
                fn_resets[fi] = v;
            }
        }
        for (fi, s) in fn_freezes_sets.into_iter().enumerate() {
            if !s.is_empty() {
                let mut v: Vec<usize> = s.into_iter().collect();
                v.sort_unstable();
                fn_freezes[fi] = v;
            }
        }
    }

    // v0.11 (#23): Sound per-function summary of provably unmodified `inout Struct` fields.
    let mut fn_unchanged_struct_fields: Vec<Vec<(usize, u32)>> = vec![Vec::new(); nfuncs];
    for (fi, f) in module.funcs.iter().enumerate() {
        let mut has_io_struct = false;
        for p in &f.params {
            if p.is_inout && matches!(p.ty, MirType::Struct(_)) {
                has_io_struct = true;
                break;
            }
        }
        if !has_io_struct || f.blocks.is_empty() { continue; }
        let mut entry_fields: HashMap<(VReg, u32), VReg> = HashMap::new();
        for inst in &f.blocks[0].insts {
            if let MirInst::AggregateGet { dst, agg, field_idx, .. } = *inst {
                entry_fields.entry((agg, field_idx)).or_insert(dst);
            }
        }
        let mut def_count: Vec<u32> = vec![0; f.vreg_types.len()];
        let mut value_inout_used: Vec<bool> = vec![false; f.vreg_types.len()];
        let mut agg_make_fields: HashMap<VReg, Vec<VReg>> = HashMap::new();
        let mut agg_make_count: HashMap<VReg, u32> = HashMap::new();
        let mut writebacks: Vec<(VReg, VReg)> = Vec::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::AggregateMake { dst, fields, .. } = inst {
                    agg_make_fields.insert(*dst, fields.clone());
                    *agg_make_count.entry(*dst).or_insert(0) += 1;
                }
                if let MirInst::InoutWriteBack { param, val, .. } = *inst {
                    writebacks.push((param, val));
                }
                if let MirInst::Call { callee, args, is_extern, .. } = inst {
                    let vio_opt: Option<&[bool]> = if *is_extern {
                        extern_value_inout_flags.get(callee).map(Vec::as_slice)
                    } else {
                        fn_id_map.get(callee).map(|&cid| fn_value_inout_flags[cid].as_slice())
                    };
                    if let Some(vio) = vio_opt {
                        for (idx, &a) in args.iter().enumerate() {
                            if vio.get(idx).copied().unwrap_or(false) && (a as usize) < value_inout_used.len() {
                                value_inout_used[a as usize] = true;
                            }
                        }
                    }
                }
                let mut mark_def = |d: VReg| {
                    if (d as usize) < def_count.len() {
                        def_count[d as usize] = def_count[d as usize].saturating_add(1);
                    }
                };
                match inst {
                    MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. }
                    | MirInst::Copy { dst, .. } | MirInst::Unary { dst, .. } | MirInst::Binary { dst, .. }
                    | MirInst::Cast { dst, .. } | MirInst::SliceLen { dst, .. } | MirInst::Load { dst, .. }
                    | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdLoad { dst, .. } | MirInst::SimdBin { dst, .. }
                    | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. } | MirInst::SimdReduce { dst, .. }
                    | MirInst::SimdSelect { dst, .. } | MirInst::Crc32c { dst, .. }
                    | MirInst::ByteLoadLe { dst, .. } | MirInst::ByteLoadBe { dst, .. }
                    | MirInst::BitRot { dst, .. } | MirInst::MulHiU64 { dst, .. } | MirInst::BitCtz64 { dst, .. } | MirInst::BitCast { dst, .. }
                    | MirInst::SimdEqMaskU8 { dst, .. } | MirInst::CpuCaps { dst } | MirInst::MemCopy { dst, .. }
                    | MirInst::Sha256Compress { dst, .. } | MirInst::ChaCha20Xor { dst, .. }
                    | MirInst::Poly1305Blocks { dst, .. } | MirInst::Crc32Slice { dst, .. }
                    | MirInst::AeadChaCha20Poly1305 { dst, .. }
                    | MirInst::AesEnc { dst, .. } | MirInst::AesEncLast { dst, .. }
                    | MirInst::AesKeyGen { dst, .. } | MirInst::VaesEnc4 { dst, .. }
                    | MirInst::GhashMul { dst, .. } | MirInst::ArenaInit { dst, .. }
                    | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. }
                    | MirInst::ExtentPoolInit { dst, .. } | MirInst::ExtentMapRo { dst, .. } | MirInst::ExtentUnmap { dst, .. }
                    | MirInst::ArrayInit { dst, .. } | MirInst::ArrayLoad { dst, .. } | MirInst::TableArrayLoad { dst, .. }
                    | MirInst::AggregateMake { dst, .. } | MirInst::AggregateGet { dst, .. } => mark_def(*dst),
                    MirInst::RodataSlice { dst, len_dst, .. } | MirInst::SubSlice { dst, len_dst, .. }
                    | MirInst::ExtentSlice { dst, len_dst, .. } => {
                        mark_def(*dst); mark_def(*len_dst);
                    }
                    MirInst::Call { dst: Some(d), .. } | MirInst::OsCall { dst: Some(d), .. } | MirInst::Atomic { dst: Some(d), .. } => mark_def(*d),
                    _ => {}
                }
            }
        }
        for (pi, p) in f.params.iter().enumerate() {
            if !p.is_inout { continue; }
            let MirType::Struct(ref sn) = p.ty else { continue; };
            let Some(layout) = module.struct_layouts.get(sn) else { continue; };
            let p_wbs: Vec<VReg> = writebacks.iter().filter(|&&(param, _)| param == p.vreg).map(|&(_, val)| val).collect();
            if p_wbs.is_empty() { continue; }
            for fidx in 0..layout.fields.len() {
                let Some(&entry_fv) = entry_fields.get(&(p.vreg, fidx as u32)) else { continue; };
                if def_count.get(entry_fv as usize).copied().unwrap_or(2) != 1 { continue; }
                if value_inout_used.get(entry_fv as usize).copied().unwrap_or(true) { continue; }
                let all_match = p_wbs.iter().all(|&wb_val| {
                    agg_make_count.get(&wb_val).copied().unwrap_or(0) == 1
                        && agg_make_fields.get(&wb_val)
                            .and_then(|fs| fs.get(fidx))
                            .copied() == Some(entry_fv)
                });
                if all_match {
                    fn_unchanged_struct_fields[fi].push((pi, fidx as u32));
                }
            }
        }
    }

    // v0.11 (#44): Sound fixed-point interprocedural return-slice provenance summary.
    let mut fn_ret_prov: Vec<RetSliceProv> = vec![RetSliceProv::FreshOrStatic; nfuncs];
    for (fi, f) in module.funcs.iter().enumerate() {
        if !(f.ret_ty.is_slice_like() || matches!(f.ret_ty, MirType::Table { .. })) {
            fn_ret_prov[fi] = RetSliceProv::Unknown;
        }
    }
    let join_ret_prov = |a: RetSliceProv, b: RetSliceProv| -> RetSliceProv {
        match (a, b) {
            (RetSliceProv::Unknown, _) | (_, RetSliceProv::Unknown) => RetSliceProv::Unknown,
            (RetSliceProv::FreshOrStatic, other) | (other, RetSliceProv::FreshOrStatic) => other,
            (RetSliceProv::FromParams(m1), RetSliceProv::FromParams(m2)) => RetSliceProv::FromParams(m1 | m2),
        }
    };
    for _iter in 0..8 {
        let mut changed_rp = false;
        for (fi, f) in module.funcs.iter().enumerate() {
            if !(f.ret_ty.is_slice_like() || matches!(f.ret_ty, MirType::Table { .. })) {
                continue;
            }
            let mut vprov: Vec<Option<RetSliceProv>> = vec![None; f.vreg_types.len()];
            for (pi, p) in f.params.iter().enumerate() {
                if (p.vreg as usize) < vprov.len() && (p.ty.is_slice_like() || matches!(p.ty, MirType::Table { .. })) {
                    vprov[p.vreg as usize] = if pi < 64 {
                        Some(RetSliceProv::FromParams(1u64 << pi))
                    } else {
                        Some(RetSliceProv::Unknown)
                    };
                }
            }
            let mut changed_v = true;
            while changed_v {
                changed_v = false;
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        let (dst_opt, src_p) = match inst {
                            MirInst::RodataSlice { dst, .. }
                            | MirInst::ArenaAllocSlice { dst, .. }
                            | MirInst::ArenaAllocTable { dst, .. }
                            | MirInst::ExtentSlice { dst, .. } => (Some(*dst), RetSliceProv::FreshOrStatic),
                            MirInst::Copy { dst, src, .. } => {
                                let sp = vprov.get(*src as usize).and_then(|&x| x).unwrap_or(RetSliceProv::Unknown);
                                (Some(*dst), sp)
                            }
                            MirInst::SubSlice { dst, base, .. } => {
                                let sp = vprov.get(*base as usize).and_then(|&x| x).unwrap_or(RetSliceProv::Unknown);
                                (Some(*dst), sp)
                            }
                            MirInst::Call { dst: Some(d), callee, args, is_extern, .. }
                                if f.vreg_types.get(*d as usize).is_some_and(|t| t.is_slice_like() || matches!(t, MirType::Table { .. })) =>
                            {
                                let sp = if *is_extern {
                                    RetSliceProv::Unknown
                                } else if let Some(&cid) = fn_id_map.get(callee) {
                                    match fn_ret_prov[cid] {
                                        RetSliceProv::FreshOrStatic => RetSliceProv::FreshOrStatic,
                                        RetSliceProv::Unknown => RetSliceProv::Unknown,
                                        RetSliceProv::FromParams(mask) => {
                                            let mut acc = RetSliceProv::FreshOrStatic;
                                            for pi in 0..64usize {
                                                if (mask & (1u64 << pi)) != 0 {
                                                    let ap = args.get(pi)
                                                        .and_then(|&av| vprov.get(av as usize).and_then(|&x| x))
                                                        .unwrap_or(RetSliceProv::Unknown);
                                                    acc = join_ret_prov(acc, ap);
                                                }
                                            }
                                            acc
                                        }
                                    }
                                } else {
                                    RetSliceProv::Unknown
                                };
                                (Some(*d), sp)
                            }
                            MirInst::AggregateGet { dst, .. }
                                if f.vreg_types.get(*dst as usize).is_some_and(|t| t.is_slice_like() || matches!(t, MirType::Table { .. })) =>
                            {
                                (Some(*dst), RetSliceProv::Unknown)
                            }
                            _ => (None, RetSliceProv::Unknown),
                        };
                        if let Some(d) = dst_opt {
                            if (d as usize) < vprov.len() {
                                let next = match vprov[d as usize] {
                                    None => src_p,
                                    Some(prev) => join_ret_prov(prev, src_p),
                                };
                                if vprov[d as usize] != Some(next) {
                                    vprov[d as usize] = Some(next);
                                    changed_v = true;
                                }
                            }
                        }
                    }
                }
            }
            let mut merged = RetSliceProv::FreshOrStatic;
            let mut saw_ret = false;
            for bb in &f.blocks {
                if let MirTerm::Return(Some(rv)) = bb.term {
                    saw_ret = true;
                    let rp = vprov.get(rv as usize).and_then(|&x| x).unwrap_or(RetSliceProv::Unknown);
                    merged = join_ret_prov(merged, rp);
                }
            }
            let final_rp = if saw_ret { merged } else { RetSliceProv::Unknown };
            if fn_ret_prov[fi] != final_rp {
                fn_ret_prov[fi] = final_rp;
                changed_rp = true;
            }
        }
        if !changed_rp { break; }
    }

    let tables = InterprocTables {
        fn_id_map,
        fn_effects,
        fn_inout_flags,
        fn_value_inout_flags,
        fn_contracts,
        fn_ensures,
        fn_param_names,
        fn_param_tys,
        fn_param_is_inout,
        fn_ret_tys,
        fn_unchanged_struct_fields,
        fn_ret_prov,
        struct_layouts: module.struct_layouts.clone(),
        fn_resets,
        fn_freezes,
        extern_effects,
        extern_inout_flags,
        extern_value_inout_flags,
        extern_rets,
    };

    let legacy_prover = std::env::var("RAISIN_LEGACY_PROVER").ok().as_deref() == Some("1");

    for f in &mut module.funcs {
        let needs_full_prover = !f.requires.is_empty() || !f.ensures.is_empty() || f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(
            i,
            MirInst::Load { .. } | MirInst::Store { .. } | MirInst::SimdLoad { .. } | MirInst::SimdStore { .. }
            | MirInst::ByteLoadLe { .. } | MirInst::ByteStoreLe { .. } | MirInst::BitRot { .. }
            | MirInst::ByteLoadBe { .. } | MirInst::ByteStoreBe { .. } | MirInst::MulHiU64 { .. }
            | MirInst::BitCtz64 { .. } | MirInst::BitCast { .. } | MirInst::SimdEqMaskU8 { .. } | MirInst::Prefetch { .. }
            | MirInst::Unary { op: UnaryOp::Neg, .. }
            | MirInst::MemCopy { .. }
            | MirInst::Sha256Compress { .. }
            | MirInst::ChaCha20Xor { .. }
            | MirInst::Poly1305Blocks { .. }
            | MirInst::Crc32Slice { .. }
            | MirInst::AeadChaCha20Poly1305 { .. }
            | MirInst::AesEnc { .. }
            | MirInst::AesEncLast { .. }
            | MirInst::AesKeyGen { .. }
            | MirInst::VaesEnc4 { .. }
            | MirInst::GhashMul { .. }
            | MirInst::Call { .. } | MirInst::ArenaInit { .. } | MirInst::ArenaAllocSlice { .. }
            | MirInst::ArenaAllocTable { .. } | MirInst::ArenaReset { .. } | MirInst::ArenaDestroy { .. }
            | MirInst::ArenaFreeze { .. } | MirInst::ExtentPoolInit { .. } | MirInst::ExtentPoolDestroy { .. }
            | MirInst::ExtentMapRo { .. } | MirInst::ExtentUnmap { .. } | MirInst::ExtentSlice { .. }
            | MirInst::ArrayInit { .. } | MirInst::ArrayLoad { .. } | MirInst::ArrayStore { .. }
            | MirInst::TableArrayLoad { .. } | MirInst::TableArrayStore { .. } | MirInst::LeaseEnter { .. }
            | MirInst::LeaseExit { .. } | MirInst::SliceLen { .. } | MirInst::DisjointCheck { .. }
            | MirInst::RodataSlice { .. } | MirInst::SubSlice { .. } | MirInst::OsCall { .. } | MirInst::Atomic { .. }
            | MirInst::AggregateMake { .. } | MirInst::AggregateGet { .. } | MirInst::InoutWriteBack { .. }
            | MirInst::Binary { op: BinOp::Div | BinOp::Rem | BinOp::Add | BinOp::Sub | BinOp::Mul, .. }
        )));
        if !needs_full_prover {
            continue;
        }
        prove_fn(f, &tables, legacy_prover, &mut summary, &mut errs);
    }
    summary.elapsed_us = t0.elapsed().as_micros() as u64;
    if errs.is_empty() { Ok(summary) } else { Err(errs) }
}

fn build_cfg_block_index(f: &MirFn) -> FastMap<BlockId, usize> {
    let mut m = fast_map_with_cap(f.blocks.len());
    for (i, b) in f.blocks.iter().enumerate() {
        m.insert(b.id, i);
    }
    m
}

fn compute_rpo_ranks(f: &MirFn, id_to_idx: &FastMap<BlockId, usize>) -> Vec<usize> {
    let n = f.blocks.len();
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    // Iterative DFS post-order starting from block 0
    if n > 0 {
        let mut stack: Vec<(usize, u8)> = Vec::with_capacity(n);
        visited[0] = true;
        stack.push((0, 0));
        while let Some((bi, state)) = stack.pop() {
            if state == 0 {
                stack.push((bi, 1));
                match f.blocks[bi].term {
                    MirTerm::Goto(t) => {
                        if let Some(&ti) = id_to_idx.get(&t) {
                            if !visited[ti] {
                                visited[ti] = true;
                                stack.push((ti, 0));
                            }
                        }
                    }
                    MirTerm::Branch { then_bb, else_bb, .. } => {
                        // Push `then_bb` (loop body) FIRST and `else_bb` (exit/continuation) SECOND so DFS pops
                        // `else_bb` first -> `else_bb` finishes first in postorder -> reversed RPO visits `then_bb`
                        // BEFORE `else_bb` (so every loop converges completely before downstream blocks ever run!).
                        if let Some(&ti) = id_to_idx.get(&then_bb) {
                            if !visited[ti] {
                                visited[ti] = true;
                                stack.push((ti, 0));
                            }
                        }
                        if let Some(&ei) = id_to_idx.get(&else_bb) {
                            if !visited[ei] {
                                visited[ei] = true;
                                stack.push((ei, 0));
                            }
                        }
                    }
                    MirTerm::Return(_) | MirTerm::Trap(_) => {}
                }
            } else {
                postorder.push(bi);
            }
        }
    }
    let mut ranks = vec![n; n];
    let total = postorder.len();
    for (i, &bi) in postorder.iter().enumerate() {
        ranks[bi] = total - 1 - i;
    }
    ranks
}

fn refine_edge_guard(env: &mut ProofEnv, cmp: CmpDef, truth: bool, legacy_prover: bool) {
    if cmp.is_float {
        // Wave-26 (`#58`, Carbon `P0-TRAP-03`): On IEEE-754 float comparisons:
        // - `truth == true` (`then`) on `<`/`<=`/`>`/`>=`/`==` proves BOTH operands are non-NaN and narrows intervals + `fp_le`.
        // - `truth == false` (`else`) MUST retain `can_be_nan = true` because `NaN` takes the `else` branch!
        if !truth {
            return;
        }
        let lf = env.fp_intervals.get(&cmp.lhs).copied().unwrap_or_else(|| FpInterval::top(false));
        let rf = env.fp_intervals.get(&cmp.rhs).copied().unwrap_or_else(|| FpInterval::top(false));
        let (nl, nr) = match cmp.op {
            BinOp::Ge => {
                let nl = if !rf.can_be_nan && rf.has_non_nan_range() { lf.narrow_cmp_const(BinOp::Ge, rf.lo) } else { FpInterval { can_be_nan: false, ..lf } };
                let nr = if !lf.can_be_nan && lf.has_non_nan_range() { rf.narrow_cmp_const(BinOp::Le, lf.hi) } else { FpInterval { can_be_nan: false, ..rf } };
                env.insert_fp_le(cmp.rhs, cmp.lhs, false);
                (nl, nr)
            }
            BinOp::Gt => {
                let nl = if !rf.can_be_nan && rf.has_non_nan_range() { lf.narrow_cmp_const(BinOp::Gt, rf.lo) } else { FpInterval { can_be_nan: false, ..lf } };
                let nr = if !lf.can_be_nan && lf.has_non_nan_range() { rf.narrow_cmp_const(BinOp::Lt, lf.hi) } else { FpInterval { can_be_nan: false, ..rf } };
                env.insert_fp_le(cmp.rhs, cmp.lhs, true);
                (nl, nr)
            }
            BinOp::Le => {
                let nl = if !rf.can_be_nan && rf.has_non_nan_range() { lf.narrow_cmp_const(BinOp::Le, rf.hi) } else { FpInterval { can_be_nan: false, ..lf } };
                let nr = if !lf.can_be_nan && lf.has_non_nan_range() { rf.narrow_cmp_const(BinOp::Ge, lf.lo) } else { FpInterval { can_be_nan: false, ..rf } };
                env.insert_fp_le(cmp.lhs, cmp.rhs, false);
                (nl, nr)
            }
            BinOp::Lt => {
                let nl = if !rf.can_be_nan && rf.has_non_nan_range() { lf.narrow_cmp_const(BinOp::Lt, rf.hi) } else { FpInterval { can_be_nan: false, ..lf } };
                let nr = if !lf.can_be_nan && lf.has_non_nan_range() { rf.narrow_cmp_const(BinOp::Gt, lf.lo) } else { FpInterval { can_be_nan: false, ..rf } };
                env.insert_fp_le(cmp.lhs, cmp.rhs, true);
                (nl, nr)
            }
            BinOp::Eq => {
                let nl = if !rf.can_be_nan && rf.has_non_nan_range() && rf.lo == rf.hi {
                    lf.narrow_cmp_const(BinOp::Eq, rf.lo)
                } else {
                    FpInterval { lo: lf.lo.max(rf.lo), hi: lf.hi.min(rf.hi), can_be_nan: false, can_be_neg_zero: lf.can_be_neg_zero || rf.can_be_neg_zero, is_f32: lf.is_f32 }
                };
                let nr = FpInterval { lo: nl.lo, hi: nl.hi, can_be_nan: false, can_be_neg_zero: nl.can_be_neg_zero, is_f32: rf.is_f32 };
                env.insert_fp_le(cmp.lhs, cmp.rhs, false);
                env.insert_fp_le(cmp.rhs, cmp.lhs, false);
                (nl, nr)
            }
            _ => return,
        };
        env.insert_fp_interval(cmp.lhs, nl);
        env.insert_fp_interval(cmp.rhs, nr);
        return;
    }
    let eff_op = if truth {
        cmp.op
    } else {
        match cmp.op {
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            BinOp::Eq => BinOp::Ne,
            BinOp::Ne => BinOp::Eq,
            other => other,
        }
    };
    let tighten_with_aliases = |env: &mut ProofEnv, v: VReg, new_lo: Option<i128>, new_hi: Option<i128>| {
        let cur = env.intervals.get(&v).copied().unwrap_or(Interval::TOP);
        let lo = new_lo.map_or(cur.lo, |l| cur.lo.max(l));
        let hi = new_hi.map_or(cur.hi, |h| cur.hi.min(h));
        env.insert_interval(v, Interval { lo, hi });
        if lo > 0 || hi < 0 { env.insert_nonzero(v); }
        // Wave-21 (#50): Propagate tightened lower/upper bounds along outgoing & incoming `diffs` edges
        // (`u - w <= c` => `w >= u.lo - c` AND `u <= w.hi + c`), subsuming exact `c == 0` aliases!
        if (legacy_prover || (env.get_flag(v) & FLAG_DIFF) != 0) && !env.diffs.is_empty() && lo <= hi {
            let mut work: VecDeque<(VReg, u8)> = VecDeque::new();
            work.push_back((v, 0));
            let mut relax_steps: usize = 0;
            while let Some((u, depth)) = work.pop_front() {
                if depth >= 4 || relax_steps >= 64 { break; }
                let Some(iu) = env.intervals.get(&u).copied() else { continue; };
                if iu.lo > iu.hi { continue; }
                let neighbors: Vec<(VReg, i128, bool)> = env.diffs.iter()
                    .filter_map(|(&(a, b), &c)| {
                        if a == u && b != u {
                            Some((b, c, true))
                        } else if b == u && a != u {
                            Some((a, c, false))
                        } else {
                            None
                        }
                    })
                    .collect();
                for (w, c, is_outgoing) in neighbors {
                    if relax_steps >= 64 { break; }
                    let cur_w = env.intervals.get(&w).copied().unwrap_or(Interval::TOP);
                    if cur_w.lo > cur_w.hi { continue; }
                    let mut nlo = cur_w.lo;
                    let mut nhi = cur_w.hi;
                    if is_outgoing {
                        // u - w <= c  ==>  w >= u - c
                        if iu.lo > Interval::TOP.lo {
                            if let Some(cand_lo) = iu.lo.checked_sub(c) {
                                if in_dbm_range(cand_lo) && cand_lo > nlo {
                                    nlo = cand_lo;
                                }
                            }
                        }
                    } else {
                        // w - u <= c  ==>  w <= u + c
                        if iu.hi < Interval::TOP.hi {
                            if let Some(cand_hi) = iu.hi.checked_add(c) {
                                if in_dbm_range(cand_hi) && cand_hi < nhi {
                                    nhi = cand_hi;
                                }
                            }
                        }
                    }
                    if nlo != cur_w.lo || nhi != cur_w.hi {
                        env.insert_interval(w, Interval { lo: nlo, hi: nhi });
                        if nlo > 0 || nhi < 0 { env.insert_nonzero(w); }
                        relax_steps += 1;
                        if nlo <= nhi {
                            work.push_back((w, depth + 1));
                        }
                    }
                }
            }
        }
    };
    let li = env.intervals.get(&cmp.lhs).copied();
    let ri = env.intervals.get(&cmp.rhs).copied();
    // v0.11 (#46): Only skip `set_diff` on `BinOp::Eq` against a bare disconnected constant
    // (like `if call() != 0 { return; }` false edge); ALWAYS emit relational diffs for `<, <=, >, >=`
    // AND sync them to equal aliases (e.g., `SliceLen` temp <-> param `len_vreg` for `#40`)!
    let l_bare_const = li.is_some_and(|l| l.lo == l.hi) && (env.get_flag(cmp.lhs) & FLAG_DIFF) == 0;
    let r_bare_const = ri.is_some_and(|r| r.lo == r.hi) && (env.get_flag(cmp.rhs) & FLAG_DIFF) == 0;
    let eq_aliases = |env: &ProofEnv, v: VReg| -> Vec<VReg> {
        if legacy_prover || (env.get_flag(v) & FLAG_DIFF) != 0 {
            env.diffs.iter()
                .filter(|&(&(a, b), &c)| a == v && c == 0 && env.diffs.get(&(b, v)) == Some(&0))
                .map(|(&(_, b), _)| b)
                .collect()
        } else {
            Vec::new()
        }
    };
    match eff_op {
        BinOp::Lt => {
            let r_als = eq_aliases(env, cmp.rhs);
            env.set_diff(cmp.lhs, cmp.rhs, -1);
            for ra in r_als { env.set_diff(cmp.lhs, ra, -1); }
            if let Some(r) = ri {
                if r.hi < Interval::TOP.hi {
                    if let Some(hi) = r.hi.checked_sub(1) {
                        tighten_with_aliases(env, cmp.lhs, None, Some(hi));
                    }
                }
            }
            // v0.9 (#12) + v0.10 (P1): `a < b` also implies `b >= a.lo + 1`, synced to equal-length aliases!
            if let Some(l) = li {
                if l.lo > Interval::TOP.lo {
                    if let Some(lo) = l.lo.checked_add(1) {
                        tighten_with_aliases(env, cmp.rhs, Some(lo), None);
                    }
                }
            }
        }
        BinOp::Le => {
            let r_als = eq_aliases(env, cmp.rhs);
            env.set_diff(cmp.lhs, cmp.rhs, 0);
            for ra in r_als { env.set_diff(cmp.lhs, ra, 0); }
            if let Some(r) = ri {
                if r.hi < Interval::TOP.hi {
                    tighten_with_aliases(env, cmp.lhs, None, Some(r.hi));
                }
            }
            if let Some(l) = li {
                if l.lo > Interval::TOP.lo {
                    tighten_with_aliases(env, cmp.rhs, Some(l.lo), None);
                }
            }
        }
        BinOp::Gt => {
            let l_als = eq_aliases(env, cmp.lhs);
            env.set_diff(cmp.rhs, cmp.lhs, -1);
            for la in l_als { env.set_diff(cmp.rhs, la, -1); }
            if let Some(r) = ri {
                if r.lo > Interval::TOP.lo {
                    if let Some(lo) = r.lo.checked_add(1) {
                        tighten_with_aliases(env, cmp.lhs, Some(lo), None);
                    }
                }
            }
            if let Some(l) = li {
                if l.hi < Interval::TOP.hi {
                    if let Some(hi) = l.hi.checked_sub(1) {
                        tighten_with_aliases(env, cmp.rhs, None, Some(hi));
                    }
                }
            }
        }
        BinOp::Ge => {
            let l_als = eq_aliases(env, cmp.lhs);
            env.set_diff(cmp.rhs, cmp.lhs, 0);
            for la in l_als { env.set_diff(cmp.rhs, la, 0); }
            if let Some(r) = ri {
                if r.lo > Interval::TOP.lo {
                    tighten_with_aliases(env, cmp.lhs, Some(r.lo), None);
                }
            }
            if let Some(l) = li {
                if l.hi < Interval::TOP.hi {
                    tighten_with_aliases(env, cmp.rhs, None, Some(l.hi));
                }
            }
        }
        BinOp::Eq => {
            if !(l_bare_const || r_bare_const) {
                env.set_diff(cmp.lhs, cmp.rhs, 0);
                env.set_diff(cmp.rhs, cmp.lhs, 0);
            }
            if let Some(r) = ri {
                if r.lo == r.hi {
                    tighten_with_aliases(env, cmp.lhs, Some(r.lo), Some(r.hi));
                    if r.lo == 0 { env.nonzero.remove(&cmp.lhs); }
                }
            }
            if let Some(l) = li {
                if l.lo == l.hi {
                    tighten_with_aliases(env, cmp.rhs, Some(l.lo), Some(l.hi));
                    if l.lo == 0 { env.nonzero.remove(&cmp.rhs); }
                }
            }
        }
        BinOp::Ne => {
            if let Some(r) = ri {
                if r.lo == r.hi {
                    let k = r.lo;
                    if k == 0 {
                        env.insert_nonzero(cmp.lhs);
                    }
                    // v0.11 (#34): For non-negative / endpoint values, `v != k` tightens interval endpoints!
                    if let Some(l) = li {
                        if l.lo == k {
                            if let Some(nlo) = k.checked_add(1) {
                                tighten_with_aliases(env, cmp.lhs, Some(nlo), None);
                            }
                        } else if l.hi == k {
                            if let Some(nhi) = k.checked_sub(1) {
                                tighten_with_aliases(env, cmp.lhs, None, Some(nhi));
                            }
                        }
                    }
                }
            }
            if let Some(l) = li {
                if l.lo == l.hi {
                    let k = l.lo;
                    if k == 0 {
                        env.insert_nonzero(cmp.rhs);
                    }
                    if let Some(r) = ri {
                        if r.lo == k {
                            if let Some(nlo) = k.checked_add(1) {
                                tighten_with_aliases(env, cmp.rhs, Some(nlo), None);
                            }
                        } else if r.hi == k {
                            if let Some(nhi) = k.checked_sub(1) {
                                tighten_with_aliases(env, cmp.rhs, None, Some(nhi));
                            }
                        }
                    }
                }
            }
            // Wave-21 (#53): Variable-to-variable `Ne(lhs, rhs)` refines `lhs <= rhs` into `lhs < rhs`
            // (and symmetrically `rhs <= lhs` into `rhs < lhs`)!
            if cmp.lhs != cmp.rhs {
                let lhs_le_rhs = env.proves_diff_mode(cmp.lhs, cmp.rhs, 0, legacy_prover);
                let rhs_le_lhs = env.proves_diff_mode(cmp.rhs, cmp.lhs, 0, legacy_prover);
                if lhs_le_rhs {
                    let r_als = eq_aliases(env, cmp.rhs);
                    env.set_diff(cmp.lhs, cmp.rhs, -1);
                    for ra in r_als { env.set_diff(cmp.lhs, ra, -1); }
                    if let Some(r) = env.intervals.get(&cmp.rhs).copied() {
                        if r.hi < Interval::TOP.hi {
                            if let Some(hi) = r.hi.checked_sub(1) {
                                tighten_with_aliases(env, cmp.lhs, None, Some(hi));
                            }
                        }
                    }
                    if let Some(l) = env.intervals.get(&cmp.lhs).copied() {
                        if l.lo > Interval::TOP.lo {
                            if let Some(lo) = l.lo.checked_add(1) {
                                tighten_with_aliases(env, cmp.rhs, Some(lo), None);
                            }
                        }
                    }
                }
                if rhs_le_lhs {
                    let l_als = eq_aliases(env, cmp.lhs);
                    env.set_diff(cmp.rhs, cmp.lhs, -1);
                    for la in l_als { env.set_diff(cmp.rhs, la, -1); }
                    if let Some(r) = env.intervals.get(&cmp.rhs).copied() {
                        if r.lo > Interval::TOP.lo {
                            if let Some(lo) = r.lo.checked_add(1) {
                                tighten_with_aliases(env, cmp.lhs, Some(lo), None);
                            }
                        }
                    }
                    if let Some(l) = env.intervals.get(&cmp.lhs).copied() {
                        if l.hi < Interval::TOP.hi {
                            if let Some(hi) = l.hi.checked_sub(1) {
                                tighten_with_aliases(env, cmp.rhs, None, Some(hi));
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

/// Apply binary arithmetic abstract transfer (shared identically between convergence and annotation, F01.a + F05.a!).
fn apply_binary_transfer(
    env: &mut ProofEnv,
    dst: VReg,
    op: BinOp,
    lhs: VReg,
    rhs: VReg,
    ty: PrimType,
    legacy_prover: bool,
) -> (Option<Interval>, bool) {
    let li = env.intervals.get(&lhs).copied().unwrap_or(Interval::TOP);
    let ri = env.intervals.get(&rhs).copied().unwrap_or(Interval::TOP);
    let need_lhs_diffs = legacy_prover || (
        (env.get_flag(lhs) & FLAG_DIFF) != 0
        && match op {
            BinOp::Add | BinOp::AddWrap => ri.hi < Interval::TOP.hi,
            BinOp::Sub | BinOp::SubWrap => ri.lo >= 0,
            _ => false,
        }
    );
    let lhs_diffs: Vec<(VReg, i128)> = if need_lhs_diffs {
        env.diffs.iter()
            .filter(|((a, k), _)| *a == lhs && *k != dst)
            .map(|((_, k), &d)| (*k, d))
            .collect()
    } else {
        Vec::new()
    };
    let lhs_diffs_in: Vec<(VReg, i128)> = if (legacy_prover || (env.get_flag(lhs) & FLAG_DIFF) != 0)
        && matches!(op, BinOp::Add | BinOp::AddWrap)
        && ri.lo == ri.hi
    {
        env.diffs.iter()
            .filter(|((k, b), _)| *b == lhs && *k != dst)
            .map(|((k, _), &d)| (*k, d))
            .collect()
    } else {
        Vec::new()
    };
    let need_rhs_diffs = legacy_prover || (
        (env.get_flag(rhs) & FLAG_DIFF) != 0
        && matches!(op, BinOp::Add | BinOp::AddWrap)
        && li.hi < Interval::TOP.hi
    );
    let rhs_diffs: Vec<(VReg, i128)> = if need_rhs_diffs {
        env.diffs.iter()
            .filter(|((a, k), _)| *a == rhs && *k != dst)
            .map(|((_, k), &d)| (*k, d))
            .collect()
    } else {
        Vec::new()
    };
    let lhs_stride = if matches!(op, BinOp::Mul | BinOp::MulWrap) {
        env.iv_stride.get(&lhs).copied()
    } else {
        None
    };
    // v0.9 (#12) + v0.11 (#26): Snapshot ALL row-major / monotone product proofs BEFORE killing `dst`!
    let row_major_bounds: Vec<VReg> = if matches!(op, BinOp::Add | BinOp::AddWrap) && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8) {
        let mut all_bounds = Vec::new();
        let mut try_pair = |mul_v: VReg, add_v: VReg| {
            if let Some((ma, mb)) = env.mul_defs.get(&mul_v).copied() {
                for bv in env.prove_row_major_bounds(ma, mb, add_v, legacy_prover) {
                    if !all_bounds.contains(&bv) { all_bounds.push(bv); }
                }
                for bv in env.prove_row_major_bounds(mb, ma, add_v, legacy_prover) {
                    if !all_bounds.contains(&bv) { all_bounds.push(bv); }
                }
            }
        };
        try_pair(lhs, rhs);
        try_pair(rhs, lhs);
        all_bounds
    } else {
        Vec::new()
    };
    let mul_le_bounds: Vec<(VReg, i128)> = if matches!(op, BinOp::Mul | BinOp::MulWrap) && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8) {
        let mut all_bounds = env.prove_product_le_bounds(lhs, rhs, legacy_prover);
        for (bv, sl) in env.prove_product_le_bounds(rhs, lhs, legacy_prover) {
            if let Some(ex) = all_bounds.iter_mut().find(|(ebv, _)| *ebv == bv) {
                ex.1 = ex.1.max(sl);
            } else {
                all_bounds.push((bv, sl));
            }
        }
        all_bounds
    } else {
        Vec::new()
    };
    // Wave-26 (`#58`): Handle IEEE-754 float binary ops & float comparisons before integer transfers!
    let is_fp_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne)
        && (env.fp_intervals.contains_key(&lhs) || env.fp_intervals.contains_key(&rhs));
    if ty.is_float() || is_fp_cmp {
        let is_f32 = ty == PrimType::F32
            || env.fp_intervals.get(&lhs).is_some_and(|x| x.is_f32)
            || env.fp_intervals.get(&rhs).is_some_and(|x| x.is_f32);
        let lf = env.fp_intervals.get(&lhs).copied().unwrap_or_else(|| FpInterval::top(is_f32));
        let rf = env.fp_intervals.get(&rhs).copied().unwrap_or_else(|| FpInterval::top(is_f32));
        env.kill_vreg_mode(dst, legacy_prover);
        if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) {
            if lhs != dst && rhs != dst {
                env.insert_cmp_def(dst, CmpDef { op, lhs, rhs, is_float: true });
            }
            env.insert_interval(dst, Interval { lo: 0, hi: 1 });
            return (Some(Interval { lo: 0, hi: 1 }), true);
        }
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) {
            let res_fp = FpInterval::eval_bin(op, lf, rf);
            env.insert_fp_interval(dst, res_fp);
        }
        return (None, true);
    }

    // Wave-26 (`#59`, Carbon `P0-TRAP-02`): Snapshot wrap-safe `SubRel` sum bounds BEFORE killing `dst`!
    let sub_rel_bounds: Vec<(VReg, i128)> = if matches!(op, BinOp::Add | BinOp::AddWrap)
        && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8)
        && li.lo >= 0 && ri.lo >= 0
    {
        env.prove_sub_rel_sum_bounds(lhs, rhs, legacy_prover)
    } else {
        Vec::new()
    };
    let sub_rhs_le_lhs = matches!(op, BinOp::Sub | BinOp::SubWrap)
        && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8)
        && li.lo >= 0 && ri.lo >= 0
        && env.proves_diff_mode(rhs, lhs, 0, legacy_prover);

    let nonneg_operands = li.lo >= 0 && ri.lo >= 0;
    // Kill stale facts on dst BEFORE storing new ones (F01.a)!
    env.kill_vreg_mode(dst, legacy_prover);

    if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) && lhs != dst && rhs != dst {
        env.insert_cmp_def(dst, CmpDef { op, lhs, rhs, is_float: false });
    }

    match op {
        BinOp::Add | BinOp::AddWrap => {
            let raw_lo = li.lo.checked_add(ri.lo).unwrap_or(Interval::TOP.lo);
            let raw_hi = li.hi.checked_add(ri.hi).unwrap_or(Interval::TOP.hi);
            if !row_major_bounds.is_empty() {
                if let Some((plo, phi)) = prim_bounds(ty) {
                    // v0.10 (S3) + v0.11 (#26): Strictly require `b_iv.hi <= phi` and emit diffs for ALL matching bounds!
                    let mut best_hi: Option<i128> = None;
                    let mut valid_bounds: Vec<VReg> = Vec::new();
                    for bound_v in row_major_bounds {
                        if let Some(b_iv) = env.intervals.get(&bound_v).copied() {
                            if b_iv.hi <= phi {
                                let rh = b_iv.hi.saturating_sub(1).max(0);
                                best_hi = Some(best_hi.map_or(rh, |prev: i128| prev.min(rh)));
                                valid_bounds.push(bound_v);
                            }
                        }
                    }
                    if let Some(bh) = best_hi {
                        let res_lo = plo.max(0).max(if nonneg_operands { raw_lo.max(0) } else { 0 });
                        let res_hi = bh.min(raw_hi).max(res_lo);
                        let res_iv = Interval { lo: res_lo, hi: res_hi };
                        env.insert_interval(dst, res_iv);
                        if res_lo > 0 { env.insert_nonzero(dst); }
                        for bv in valid_bounds {
                            env.set_diff(dst, bv, -1);
                        }
                        return (Some(res_iv), true);
                    }
                }
            }
            let lo = raw_lo;
            let hi = raw_hi;
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = lo >= plo && hi <= phi;
                if fits {
                    env.insert_interval(dst, Interval { lo, hi });
                    if lo > 0 || hi < 0 { env.insert_nonzero(dst); }
                    if ri.lo == ri.hi {
                        let c = ri.lo;
                        if lhs != dst {
                            env.set_diff(dst, lhs, c);
                            if let Some(nc) = c.checked_neg() {
                                env.set_diff(lhs, dst, nc);
                            }
                        }
                        for (k, d) in lhs_diffs_in {
                            if let Some(d2) = d.checked_sub(c) { env.set_diff(k, dst, d2); }
                        }
                    } else if ri.lo >= 0 && lhs != dst {
                        // `dst = lhs + rhs >= lhs` -> `lhs - dst <= -ri.lo`
                        if let Some(nlo) = ri.lo.checked_neg() {
                            env.set_diff(lhs, dst, nlo);
                        }
                    }
                    // v0.11 (#29): General sound diff propagation `lhs - k <= d` & `rhs <= ri.hi` => `(lhs + rhs) - k <= d + ri.hi`!
                    if ri.hi < Interval::TOP.hi {
                        for (k, d) in lhs_diffs {
                            if let Some(d2) = d.checked_add(ri.hi) { env.set_diff(dst, k, d2); }
                        }
                    }
                    if li.hi < Interval::TOP.hi {
                        for (k, d) in rhs_diffs {
                            if let Some(d2) = d.checked_add(li.hi) { env.set_diff(dst, k, d2); }
                        }
                    }
                    // Wave-26 (`#59`): Also emit any tighter `SubRel` bounds `dst - bv <= slack` alongside exact diffs!
                    if !sub_rel_bounds.is_empty() && nonneg_operands {
                        for (bv, slack) in sub_rel_bounds {
                            if slack <= 0 && env.intervals.get(&bv).is_some_and(|b_iv| b_iv.hi <= phi) {
                                env.set_diff(dst, bv, slack);
                            }
                        }
                    }
                    return (Some(Interval { lo, hi }), true);
                } else {
                    // Wave-26 (`#59`, Carbon `P0-TRAP-02`): When `!fits` (e.g. `integers_u64` `lo +% rem_v`
                    // where `lo.hi + rem_v.hi > u64::MAX`), override via wrap-safe `SubRel` if `b_iv.hi <= phi`!
                    if !sub_rel_bounds.is_empty() && nonneg_operands {
                        let mut best_hi: Option<i128> = None;
                        let mut valid_sr: Vec<(VReg, i128)> = Vec::new();
                        for (bound_v, slack) in sub_rel_bounds {
                            if slack <= 0 {
                                if let Some(b_iv) = env.intervals.get(&bound_v).copied() {
                                    if b_iv.hi <= phi {
                                        let rh = b_iv.hi.saturating_add(slack).max(0);
                                        best_hi = Some(best_hi.map_or(rh, |prev: i128| prev.min(rh)));
                                        valid_sr.push((bound_v, slack));
                                    }
                                }
                            }
                        }
                        if let Some(bh) = best_hi {
                            let res_lo = plo.max(0).max(raw_lo.max(0));
                            let res_hi = bh.min(raw_hi).max(res_lo);
                            let res_iv = Interval { lo: res_lo, hi: res_hi };
                            env.insert_interval(dst, res_iv);
                            if res_lo > 0 { env.insert_nonzero(dst); }
                            for (bv, slack) in valid_sr {
                                env.set_diff(dst, bv, slack);
                            }
                            if lhs != dst {
                                if let Some(nlo) = ri.lo.checked_neg() { env.set_diff(lhs, dst, nlo); }
                            }
                            if rhs != dst {
                                if let Some(nlo) = li.lo.checked_neg() { env.set_diff(rhs, dst, nlo); }
                            }
                            return (Some(res_iv), true);
                        }
                    }
                    // R3-1/F05: Runtime wraps when overflowing! NEVER store out-of-range `[256,256]` as nonzero!
                    if lo == hi {
                        if let Some(w) = wrap_exact_prim(lo, ty) {
                            env.insert_interval(dst, Interval::exact(w));
                            if w != 0 { env.insert_nonzero(dst); }
                            return (Some(Interval { lo, hi }), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.insert_interval(dst, full);
                    return (Some(Interval { lo, hi }), false);
                }
            }
            env.insert_interval(dst, Interval { lo, hi });
            (Some(Interval { lo, hi }), false)
        }
        BinOp::Sub | BinOp::SubWrap => {
            let mut lo = li.lo.checked_sub(ri.hi).unwrap_or(Interval::TOP.lo);
            let hi = li.hi.checked_sub(ri.lo).unwrap_or(Interval::TOP.hi);
            // v0.10 (P5): If DBM proves `rhs <= lhs` (`diff(rhs, lhs) <= 0`), then `lhs - rhs >= 0`!
            if lo < 0 && sub_rhs_le_lhs {
                lo = 0;
            }
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = lo >= plo && hi <= phi;
                if fits {
                    env.insert_interval(dst, Interval { lo, hi });
                    if lo > 0 || hi < 0 { env.insert_nonzero(dst); }
                    if sub_rhs_le_lhs && lhs != dst && rhs != dst {
                        // Wave-26 (`#59` / `#57`): Exact non-underflowing `span = hi - lo` => `lo + span <= hi`!
                        env.insert_sub_rel(rhs, dst, lhs, 0);
                    }
                    if ri.lo == ri.hi && ri.lo >= 0 {
                        if lhs != dst {
                            env.set_diff(dst, lhs, -ri.lo);
                            env.set_diff(lhs, dst, ri.lo);
                        }
                    } else if ri.lo >= 0 && lhs != dst {
                        env.set_diff(dst, lhs, -ri.lo);
                    }
                    // v0.11 (#29): `lhs - k <= d` & `rhs >= ri.lo >= 0` => `(lhs - rhs) - k <= d - ri.lo`!
                    if ri.lo >= 0 {
                        for (k, d) in lhs_diffs {
                            if let Some(d2) = d.checked_sub(ri.lo) { env.set_diff(dst, k, d2); }
                        }
                    }
                    return (Some(Interval { lo, hi }), true);
                } else {
                    if lo == hi {
                        if let Some(w) = wrap_exact_prim(lo, ty) {
                            env.insert_interval(dst, Interval::exact(w));
                            if w != 0 { env.insert_nonzero(dst); }
                            return (Some(Interval { lo, hi }), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.insert_interval(dst, full);
                    return (Some(Interval { lo, hi }), false);
                }
            }
            env.insert_interval(dst, Interval { lo, hi });
            (Some(Interval { lo, hi }), false)
        }
        BinOp::Mul | BinOp::MulWrap => {
            if lhs != dst && rhs != dst {
                env.insert_mul_def(dst, lhs, rhs);
            }
            let mi = interval_mul_checked(li, ri);
            if !mul_le_bounds.is_empty() {
                if let Some((plo, phi)) = prim_bounds(ty) {
                    // v0.10 (S3) + v0.11 (#26/#31/#33): Intersect ALL fitting ProductBounds with `mi`
                    // so `A * B` keeps `[30, 30]` and `size * size` with `size in [1, 16]` keeps `[1, 256]`!
                    let mut best_hi: Option<i128> = None;
                    let mut valid_bounds: Vec<(VReg, i128)> = Vec::new();
                    for (bound_v, slack) in mul_le_bounds {
                        if let Some(b_iv) = env.intervals.get(&bound_v).copied() {
                            if b_iv.hi <= phi {
                                let rh = b_iv.hi.saturating_sub(slack).max(0);
                                best_hi = Some(best_hi.map_or(rh, |prev: i128| prev.min(rh)));
                                valid_bounds.push((bound_v, slack));
                            }
                        }
                    }
                    if let Some(bh) = best_hi {
                        let res_lo = plo.max(0).max(if nonneg_operands { mi.lo.max(0) } else { 0 });
                        let res_hi = bh.min(mi.hi).max(res_lo);
                        let res_iv = Interval { lo: res_lo, hi: res_hi };
                        env.insert_interval(dst, res_iv);
                        if res_lo > 0 { env.insert_nonzero(dst); }
                        if let (Some((st, step)), true) = (lhs_stride, ri.lo == ri.hi && ri.lo > 0) {
                            if let (Some(nst), Some(nstep)) = (st.checked_mul(ri.lo), step.checked_mul(ri.lo)) {
                                env.insert_iv_stride(dst, (nst, nstep));
                            }
                        }
                        for (bv, slack) in valid_bounds {
                            env.set_diff(dst, bv, -slack);
                        }
                        if op == BinOp::Mul && nonneg_operands && lhs != dst && rhs != dst {
                            env.insert_product_bound(lhs, rhs, dst);
                        }
                        return (Some(res_iv), true);
                    }
                }
            }
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = mi.lo >= plo && mi.hi <= phi;
                if fits {
                    env.insert_interval(dst, mi);
                    if mi.lo > 0 || mi.hi < 0 { env.insert_nonzero(dst); }
                    if let (Some((st, step)), true) = (lhs_stride, ri.lo == ri.hi && ri.lo > 0) {
                        if let (Some(nst), Some(nstep)) = (st.checked_mul(ri.lo), step.checked_mul(ri.lo)) {
                            env.insert_iv_stride(dst, (nst, nstep));
                        }
                    }
                    if op == BinOp::Mul && nonneg_operands && lhs != dst && rhs != dst {
                        env.insert_product_bound(lhs, rhs, dst);
                    }
                    return (Some(mi), true);
                } else {
                    if mi.lo == mi.hi {
                        if let Some(w) = wrap_exact_prim(mi.lo, ty) {
                            env.insert_interval(dst, Interval::exact(w));
                            if w != 0 { env.insert_nonzero(dst); }
                            return (Some(mi), false);
                        }
                    }
                    let full = Interval { lo: plo, hi: phi };
                    env.insert_interval(dst, full);
                    // v0.10 (S1): NEVER insert `ProductBound` when `!fits`, because neither x86 nor RefEval
                    // traps on `@verify(checked)` Mul overflow (silently wraps mod 2^W -> OOB `StaticProven`)!
                    return (Some(mi), false);
                }
            }
            env.insert_interval(dst, mi);
            (Some(mi), false)
        }
        BinOp::BitAnd => {
            // v0.10 (P-04): Constant & variable-mask BitAnd upper bound (`0 <= x & m <= m` for non-negative `m`).
            // Keep upper bound independent of `li.hi` so loop-carried `li` growth never triggers widening to TOP!
            if ri.lo >= 0 && ri.hi >= 0 {
                env.insert_interval(dst, Interval::non_neg(ri.hi));
                if rhs != dst { env.set_diff(dst, rhs, 0); }
            } else if li.lo >= 0 && li.hi >= 0 {
                env.insert_interval(dst, Interval::non_neg(li.hi));
                if lhs != dst { env.set_diff(dst, lhs, 0); }
            } else if let Some((plo, phi)) = prim_bounds(ty) {
                env.insert_interval(dst, Interval { lo: plo, hi: phi });
            } else {
                env.insert_interval(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), true)
        }
        BinOp::Div if li.lo >= 0 && ri.lo >= 1 => {
            // v0.10 (P6): Non-negative Div bounds `0 <= a / b <= a` and `a / b <= a.hi / b.lo`.
            let hi = li.hi / ri.lo;
            let lo = if ri.hi > 0 { li.lo / ri.hi } else { 0 };
            env.insert_interval(dst, Interval { lo, hi });
            if lhs != dst { env.set_diff(dst, lhs, 0); }
            if lo > 0 { env.insert_nonzero(dst); }
            (Some(Interval { lo, hi }), true)
        }
        BinOp::Rem if li.lo >= 0 && ri.lo >= 1 => {
            // v0.10 (P6): Non-negative Rem bounds `0 <= a % b <= b - 1` and `diff(dst, rhs, -1)`
            // (kept independent of `li.hi` so loop-carried `li` growth never triggers widening to TOP).
            let hi = ri.hi.saturating_sub(1).max(0);
            env.insert_interval(dst, Interval { lo: 0, hi });
            if rhs != dst { env.set_diff(dst, rhs, -1); }
            (Some(Interval { lo: 0, hi }), true)
        }
        BinOp::Shr => {
            // Wave-21 (#51): Sound unsigned right-shift transfer strictly guarded by
            // `!ty.is_signed() && li.lo >= 0 && 0 <= k < bit_width` (signed & `k >= width` stay conservative!).
            let bit_width: i128 = match ty {
                PrimType::U8 => 8,
                PrimType::U32 => 32,
                PrimType::U64 => 64,
                _ => 0,
            };
            if !ty.is_signed() && bit_width > 0 && li.lo >= 0 && ri.lo >= 0 && ri.hi < bit_width {
                if let Some((_, phi)) = prim_bounds(ty) {
                    if li.hi <= phi {
                        let k_lo = ri.lo as u32;
                        let k_hi = ri.hi as u32;
                        let lo = ((li.lo as u128) >> k_hi) as i128;
                        let hi = ((li.hi as u128) >> k_lo) as i128;
                        let iv = Interval { lo, hi };
                        env.insert_interval(dst, iv);
                        if lo > 0 { env.insert_nonzero(dst); }
                        if lhs != dst { env.set_diff(dst, lhs, 0); }
                        return (Some(iv), true);
                    }
                }
            }
            if let Some((plo, phi)) = prim_bounds(ty) {
                env.insert_interval(dst, Interval { lo: plo, hi: phi });
            } else {
                env.insert_interval(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), false)
        }
        BinOp::Shl => {
            // Wave-21 (#51): Sound unsigned left-shift transfer strictly guarded by
            // `!ty.is_signed() && li.lo >= 0 && 0 <= k < bit_width` AND `(li.hi << k_hi) <= type_max`!
            let bit_width: i128 = match ty {
                PrimType::U8 => 8,
                PrimType::U32 => 32,
                PrimType::U64 => 64,
                _ => 0,
            };
            if !ty.is_signed() && bit_width > 0 && li.lo >= 0 && ri.lo >= 0 && ri.hi < bit_width {
                if let Some((_, phi)) = prim_bounds(ty) {
                    if li.hi <= phi {
                        let k_lo = ri.lo as u32;
                        let k_hi = ri.hi as u32;
                        if let Some(hi_u128) = (li.hi as u128).checked_shl(k_hi) {
                            if hi_u128 <= phi as u128 {
                                let lo = ((li.lo as u128) << k_lo) as i128;
                                let hi = hi_u128 as i128;
                                let iv = Interval { lo, hi };
                                env.insert_interval(dst, iv);
                                if lo > 0 { env.insert_nonzero(dst); }
                                if lhs != dst { env.set_diff(lhs, dst, 0); }
                                return (Some(iv), true);
                            }
                        }
                    }
                }
            }
            if let Some((plo, phi)) = prim_bounds(ty) {
                env.insert_interval(dst, Interval { lo: plo, hi: phi });
            } else {
                env.insert_interval(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), false)
        }
        _ => {
            if let Some((plo, phi)) = prim_bounds(ty) {
                env.insert_interval(dst, Interval { lo: plo, hi: phi });
            } else {
                env.insert_interval(dst, Interval::TOP);
            }
            (env.intervals.get(&dst).copied(), false)
        }
    }
}

/// Wave-21 (#52): True iff a MIR type carries numeric/boolean scalar values eligible for DBM `diffs`.
#[inline]
fn is_numeric_mir_type(ty: &MirType) -> bool {
    matches!(ty, MirType::Prim(pt) if pt.is_int() || *pt == PrimType::Bool)
}

/// Wave-21 (#52): True iff `c` references `result.<fname>` / `ret.<fname>` (value or `.len`).
fn contract_mentions_ret_field(c: &ContractExpr, fname: &str) -> bool {
    match c {
        ContractExpr::Field(base, f) | ContractExpr::FieldLen(base, f) => {
            (base == "result" || base == "ret") && f == fname
        }
        ContractExpr::Bin(_, l, r) => {
            contract_mentions_ret_field(l, fname) || contract_mentions_ret_field(r, fname)
        }
        _ => false,
    }
}

fn ensures_mentions_ret_field(ensures: &[ContractExpr], fname: &str) -> bool {
    ensures.iter().any(|c| contract_mentions_ret_field(c, fname))
}

fn collect_inst_uses(inst: &MirInst, out: &mut Vec<VReg>) {
    match inst {
        MirInst::ConstInt { .. } | MirInst::ConstFloat { .. } | MirInst::ConstBool { .. }
        | MirInst::RodataSlice { .. } | MirInst::CpuCaps { .. } => {}
        MirInst::Copy { src, .. } | MirInst::Unary { src, .. } | MirInst::Cast { src, .. }
        | MirInst::BitCtz64 { src, .. } | MirInst::BitCast { src, .. }
        | MirInst::SimdUnary { src, .. } | MirInst::SimdReduce { src, .. } => out.push(*src),
        MirInst::Binary { lhs, rhs, .. } | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::MulHiU64 { lhs, rhs, .. } => { out.push(*lhs); out.push(*rhs); }
        MirInst::SliceLen { slice, .. } => out.push(*slice),
        MirInst::Load { base, index, .. } | MirInst::SimdLoad { base, index, .. } => {
            out.push(*base); out.push(*index);
        }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
            out.push(*base); out.push(*index); out.push(*val);
        }
        MirInst::SimdBroadcast { scalar, .. } => out.push(*scalar),
        MirInst::SimdFma { a, b, c, .. } => { out.push(*a); out.push(*b); out.push(*c); }
        MirInst::SimdSelect { mask, a, b, .. } => { out.push(*mask); out.push(*a); out.push(*b); }
        MirInst::Crc32c { acc, val, .. } => { out.push(*acc); out.push(*val); }
        MirInst::ArenaInit { cap_bytes, .. } => out.push(*cap_bytes),
        MirInst::ArenaAllocSlice { arena, len, .. } | MirInst::ArenaAllocTable { arena, len, .. } => {
            out.push(*arena); out.push(*len);
        }
        MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } => out.push(*arena),
        MirInst::DisjointCheck { a, b, .. } => { out.push(*a); out.push(*b); }
        MirInst::LeaseEnter { targets, .. } | MirInst::LeaseExit { targets, .. } => out.extend_from_slice(targets),
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => out.extend_from_slice(args),
        MirInst::LoopHint { iv, start, end, .. } => { out.push(*iv); out.push(*start); out.push(*end); }
        MirInst::SubSlice { base, lo, hi, .. } => { out.push(*base); out.push(*lo); out.push(*hi); }
        MirInst::AggregateMake { fields, .. } => out.extend_from_slice(fields),
        MirInst::AggregateGet { agg, .. } => out.push(*agg),
        MirInst::InoutWriteBack { param, val, .. } => { out.push(*param); out.push(*val); }
        MirInst::ByteLoadLe { base, byte_off, .. } | MirInst::ByteLoadBe { base, byte_off, .. }
        | MirInst::Prefetch { base, byte_off } => { out.push(*base); out.push(*byte_off); }
        MirInst::ByteStoreLe { base, byte_off, val, .. } | MirInst::ByteStoreBe { base, byte_off, val, .. } => {
            out.push(*base); out.push(*byte_off); out.push(*val);
        }
        MirInst::BitRot { val, count, .. } => { out.push(*val); out.push(*count); }
        MirInst::SimdEqMaskU8 { base, byte_off, needle, .. } => {
            out.push(*base); out.push(*byte_off); out.push(*needle);
        }
        MirInst::MemCopy { dst_buf, dst_off, src_buf, src_off, len, .. } => {
            out.extend_from_slice(&[*dst_buf, *dst_off, *src_buf, *src_off, *len]);
        }
        MirInst::Sha256Compress { st, data, off, blocks, .. } => {
            out.extend_from_slice(&[*st, *data, *off, *blocks]);
        }
        MirInst::ChaCha20Xor { key, nonce, counter, inp, in_off, out: out_buf, out_off, len, .. } => {
            out.extend_from_slice(&[*key, *nonce, *counter, *inp, *in_off, *out_buf, *out_off, *len]);
        }
        MirInst::Poly1305Blocks { st, data, off, blocks, hibit, .. } => {
            out.extend_from_slice(&[*st, *data, *off, *blocks, *hibit]);
        }
        MirInst::Crc32Slice { seed, data, off, len, .. } => {
            out.extend_from_slice(&[*seed, *data, *off, *len]);
        }
        MirInst::AeadChaCha20Poly1305 { key, key_off, nonce, nonce_off, aad, aad_off, aad_len, inp, in_off, len, out: out_buf, out_off, tag, tag_off, .. } => {
            out.extend_from_slice(&[*key, *key_off, *nonce, *nonce_off, *aad, *aad_off, *aad_len, *inp, *in_off, *len, *out_buf, *out_off, *tag, *tag_off]);
        }
        MirInst::AesEnc { state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { state, state_off, rkey, rkey_off, .. } => {
            out.extend_from_slice(&[*state, *state_off, *rkey, *rkey_off]);
        }
        MirInst::AesKeyGen { prev_key, prev_off, out_key, out_off, rcon, .. } => {
            out.extend_from_slice(&[*prev_key, *prev_off, *out_key, *out_off, *rcon]);
        }
        MirInst::VaesEnc4 { blocks, blocks_off, rkey, rkey_off, .. } => {
            out.extend_from_slice(&[*blocks, *blocks_off, *rkey, *rkey_off]);
        }
        MirInst::GhashMul { acc, acc_off, h, h_off, .. } => {
            out.extend_from_slice(&[*acc, *acc_off, *h, *h_off]);
        }
        MirInst::Atomic { buf, idx, val, desired, .. } => {
            if let Some(v) = buf { out.push(*v); }
            if let Some(v) = idx { out.push(*v); }
            if let Some(v) = val { out.push(*v); }
            if let Some(v) = desired { out.push(*v); }
        }
        MirInst::ArenaFreeze { arena, .. } => out.push(*arena),
        MirInst::ExtentPoolInit { max_slots, .. } => out.push(*max_slots),
        MirInst::ExtentPoolDestroy { pool, .. } => out.push(*pool),
        MirInst::ExtentMapRo { pool, slot, fd, len, .. } => {
            out.extend_from_slice(&[*pool, *slot, *fd, *len]);
        }
        MirInst::ExtentUnmap { pool, slot, .. } => {
            out.push(*pool); out.push(*slot);
        }
        MirInst::ExtentSlice { pool, slot, off, len, .. } => {
            out.extend_from_slice(&[*pool, *slot, *off, *len]);
        }
        MirInst::ArrayInit { elems, .. } => out.extend_from_slice(elems),
        MirInst::ArrayLoad { base, index, .. } => {
            out.push(*base); out.push(*index);
        }
        MirInst::ArrayStore { base, index, val, .. } => {
            out.push(*base); out.push(*index); out.push(*val);
        }
        MirInst::TableArrayLoad { base, row, index, .. } => {
            out.extend_from_slice(&[*base, *row, *index]);
        }
        MirInst::TableArrayStore { base, row, index, val, .. } => {
            out.extend_from_slice(&[*base, *row, *index, *val]);
        }
    }
}

fn collect_inst_defs(inst: &MirInst, out: &mut Vec<VReg>) {
    match inst {
        MirInst::ConstInt { dst, .. } | MirInst::ConstFloat { dst, .. } | MirInst::ConstBool { dst, .. }
        | MirInst::Copy { dst, .. } | MirInst::Unary { dst, .. } | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. } | MirInst::SliceLen { dst, .. } | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdLoad { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. } | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. } | MirInst::Crc32c { dst, .. } | MirInst::ArenaInit { dst, .. }
        | MirInst::ArenaAllocSlice { dst, .. } | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::ExtentPoolInit { dst, .. } | MirInst::ExtentMapRo { dst, .. } | MirInst::ExtentUnmap { dst, .. }
        | MirInst::ArrayInit { dst, .. } | MirInst::ArrayLoad { dst, .. } | MirInst::TableArrayLoad { dst, .. }
        | MirInst::AggregateMake { dst, .. } | MirInst::AggregateGet { dst, .. }
        | MirInst::ByteLoadLe { dst, .. } | MirInst::ByteLoadBe { dst, .. } | MirInst::BitRot { dst, .. }
        | MirInst::MulHiU64 { dst, .. } | MirInst::BitCtz64 { dst, .. } | MirInst::BitCast { dst, .. }
        | MirInst::SimdEqMaskU8 { dst, .. } | MirInst::MemCopy { dst, .. }
        | MirInst::Sha256Compress { dst, .. } | MirInst::ChaCha20Xor { dst, .. }
        | MirInst::Poly1305Blocks { dst, .. } | MirInst::Crc32Slice { dst, .. }
        | MirInst::AeadChaCha20Poly1305 { dst, .. }
        | MirInst::AesEnc { dst, .. } | MirInst::AesEncLast { dst, .. }
        | MirInst::AesKeyGen { dst, .. } | MirInst::VaesEnc4 { dst, .. }
        | MirInst::GhashMul { dst, .. } | MirInst::CpuCaps { dst } => out.push(*dst),
        MirInst::RodataSlice { dst, len_dst, .. } | MirInst::SubSlice { dst, len_dst, .. }
        | MirInst::ExtentSlice { dst, len_dst, .. } => {
            out.push(*dst); out.push(*len_dst);
        }
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } | MirInst::Atomic { dst, .. } => {
            if let Some(d) = dst { out.push(*d); }
        }
        MirInst::Store { .. } | MirInst::SimdStore { .. } | MirInst::ArenaReset { .. }
        | MirInst::ArenaDestroy { .. } | MirInst::ArenaFreeze { .. } | MirInst::ExtentPoolDestroy { .. }
        | MirInst::ArrayStore { .. } | MirInst::TableArrayStore { .. }
        | MirInst::DisjointCheck { .. } | MirInst::LeaseEnter { .. }
        | MirInst::LeaseExit { .. } | MirInst::LoopHint { .. } | MirInst::InoutWriteBack { .. }
        | MirInst::ByteStoreLe { .. } | MirInst::ByteStoreBe { .. } | MirInst::Prefetch { .. } => {}
    }
}

/// Wave-22 (`P0-TRAP-05`): True iff `ty` contains any writable buffer/region capability
/// (`MutSlice`, `Table`, `Arena`, `ExtentPool`, or a `Struct` holding one). Immutable `Slice` returns `false`!
fn is_writable_handle_ty(ty: &MirType, struct_layouts: &std::collections::BTreeMap<String, MirStructLayout>) -> bool {
    match ty {
        MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_) | MirType::ExtentPool(_) => true,
        MirType::Struct(sn) => struct_layouts.get(sn)
            .is_some_and(|l| l.fields.iter().any(|(_, ft)| is_writable_handle_ty(ft, struct_layouts))),
        _ => false,
    }
}

/// Wave-22 (`P0-TRAP-05`): Exact `OsOp` write-destination argument indices (guards `MutSlice` writes against frozen arenas).
fn os_op_writes_arg(op: OsOp, arg_idx: usize) -> bool {
    match op {
        OsOp::ArgCopy | OsOp::ReadFile | OsOp::StdinReadTimeout | OsOp::TcpAccept | OsOp::TcpRead
        | OsOp::TcpInfo | OsOp::FdRead => arg_idx == 1,
        OsOp::GetRandom | OsOp::Pipe2 => arg_idx == 0,
        OsOp::UdpRecvFrom | OsOp::EpollWait | OsOp::RecvmsgScmRights => arg_idx == 1 || arg_idx == 2,
        OsOp::UdpRecvMmsg => matches!(arg_idx, 1 | 3 | 4),
        OsOp::ThreadClone => arg_idx == 0 || arg_idx == 1,
        OsOp::RtSigprocmask => arg_idx == 2,
        OsOp::Getsockopt => arg_idx == 3 || arg_idx == 4,
        _ => false,
    }
}

/// Wave-22 (`P0-TRAP-04`): Shared interprocedural analysis computing, for every function in `module`,
/// the exact set of local `ArenaInit` VRegs that may reach `ArenaFreeze` (locally, via transitive
/// `fn_freezes`, or via any `extern` call taking an `Arena`). Backends MUST exclude these VRegs
/// from Tier-1 `arena_stack_buf` stack promotion so `ArenaFreeze` always targets 4K-aligned `mmap` pages!
pub fn compute_frozen_arena_exclusions(module: &MirModule) -> Vec<HashSet<VReg>> {
    let nfuncs = module.funcs.len();
    let mut fn_id_map: FastMap<&str, usize> =
        HashMap::with_capacity_and_hasher(nfuncs, BuildHasherDefault::default());
    for (fi, f) in module.funcs.iter().enumerate() {
        fn_id_map.insert(f.name.as_str(), fi);
    }
    // Step 1: Compute transitive `fn_freezes[fi]` (param indices that may be frozen by `fi`).
    let mut fn_freezes: Vec<HashSet<usize>> = vec![HashSet::new(); nfuncs];
    let mut param_aliases: Vec<HashMap<VReg, HashSet<usize>>> = Vec::with_capacity(nfuncs);
    for (fi, f) in module.funcs.iter().enumerate() {
        let mut amap: HashMap<VReg, HashSet<usize>> = HashMap::new();
        for (pi, p) in f.params.iter().enumerate() {
            if matches!(p.ty, MirType::Arena(_)) {
                amap.entry(p.vreg).or_default().insert(pi);
            }
        }
        if !amap.is_empty() {
            let mut ch = true;
            while ch {
                ch = false;
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        if let MirInst::Copy { dst, src, .. } = inst {
                            if let Some(srcs) = amap.get(src).cloned() {
                                let e = amap.entry(*dst).or_default();
                                for pi in srcs { if e.insert(pi) { ch = true; } }
                            }
                        }
                    }
                }
            }
            for bb in &f.blocks {
                for inst in &bb.insts {
                    match inst {
                        MirInst::ArenaFreeze { arena, .. } => {
                            if let Some(pis) = amap.get(arena) {
                                fn_freezes[fi].extend(pis.iter().copied());
                            }
                        }
                        MirInst::Call { callee, args, is_extern, .. }
                            if *is_extern || !fn_id_map.contains_key(callee.as_str()) =>
                        {
                            for &av in args {
                                if let Some(pis) = amap.get(&av) {
                                    fn_freezes[fi].extend(pis.iter().copied());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        param_aliases.push(amap);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (fi, f) in module.funcs.iter().enumerate() {
            let amap = &param_aliases[fi];
            if amap.is_empty() { continue; }
            let mut add = Vec::new();
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Call { callee, args, is_extern: false, .. } = inst {
                        if let Some(&cid) = fn_id_map.get(callee.as_str()) {
                            for &ci in &fn_freezes[cid] {
                                if let Some(&av) = args.get(ci) {
                                    if let Some(pis) = amap.get(&av) {
                                        add.extend(pis.iter().copied());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for pi in add {
                if fn_freezes[fi].insert(pi) { changed = true; }
            }
        }
    }
    // Step 2: For each function, trace local `ArenaInit` VRegs through `Copy` to any freeze / freezing call / extern call.
    let mut out = vec![HashSet::new(); nfuncs];
    for (fi, f) in module.funcs.iter().enumerate() {
        let mut init_origins: HashMap<VReg, HashSet<VReg>> = HashMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ArenaInit { dst, .. } = *inst {
                    init_origins.entry(dst).or_default().insert(dst);
                }
            }
        }
        if init_origins.is_empty() { continue; }
        let mut ch = true;
        while ch {
            ch = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Copy { dst, src, .. } = inst {
                        if let Some(srcs) = init_origins.get(src).cloned() {
                            let e = init_origins.entry(*dst).or_default();
                            for orig in srcs { if e.insert(orig) { ch = true; } }
                        }
                    }
                }
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ArenaFreeze { arena, .. } => {
                        if let Some(origs) = init_origins.get(arena) {
                            out[fi].extend(origs.iter().copied());
                        }
                    }
                    MirInst::Call { callee, args, is_extern, .. } => {
                        if *is_extern {
                            for &av in args {
                                if let Some(origs) = init_origins.get(&av) {
                                    out[fi].extend(origs.iter().copied());
                                }
                            }
                        } else if let Some(&cid) = fn_id_map.get(callee.as_str()) {
                            for &ci in &fn_freezes[cid] {
                                if let Some(&av) = args.get(ci) {
                                    if let Some(origs) = init_origins.get(&av) {
                                        out[fi].extend(origs.iter().copied());
                                    }
                                }
                            }
                        } else {
                            for &av in args {
                                if let Some(origs) = init_origins.get(&av) {
                                    out[fi].extend(origs.iter().copied());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn collect_term_uses(term: &MirTerm, out: &mut Vec<VReg>) {
    match term {
        MirTerm::Branch { cond, .. } => out.push(*cond),
        MirTerm::Return(Some(v)) => out.push(*v),
        MirTerm::Return(None) | MirTerm::Goto(_) | MirTerm::Trap(_) => {}
    }
}

fn compute_vreg_liveness(
    f: &MirFn,
    id_to_idx: &FastMap<BlockId, usize>,
    body_to_hint: &FastMap<BlockId, (VReg, VReg, VReg, i64, bool)>,
) -> Vec<FastSet<VReg>> {
    let n = f.blocks.len();
    let mut blk_use: Vec<FastSet<VReg>> = vec![FastSet::default(); n];
    let mut blk_def: Vec<FastSet<VReg>> = vec![FastSet::default(); n];
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut uses_buf: Vec<VReg> = Vec::with_capacity(16);
    let mut defs_buf: Vec<VReg> = Vec::with_capacity(4);
    for (bi, bb) in f.blocks.iter().enumerate() {
        if let Some(&(_, start, end, _, _)) = body_to_hint.get(&bb.id) {
            blk_use[bi].insert(start);
            blk_use[bi].insert(end);
        }
        for inst in &bb.insts {
            uses_buf.clear();
            defs_buf.clear();
            collect_inst_uses(inst, &mut uses_buf);
            collect_inst_defs(inst, &mut defs_buf);
            for &u in &uses_buf {
                if !blk_def[bi].contains(&u) {
                    blk_use[bi].insert(u);
                }
            }
            for &d in &defs_buf {
                blk_def[bi].insert(d);
            }
        }
        uses_buf.clear();
        collect_term_uses(&bb.term, &mut uses_buf);
        for &u in &uses_buf {
            if !blk_def[bi].contains(&u) {
                blk_use[bi].insert(u);
            }
        }
        match bb.term {
            MirTerm::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) { succs[bi].push(ti); }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                if let Some(&ti) = id_to_idx.get(&then_bb) { succs[bi].push(ti); }
                if let Some(&ei) = id_to_idx.get(&else_bb) { succs[bi].push(ei); }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }
    }
    let mut live_in: Vec<FastSet<VReg>> = vec![FastSet::default(); n];
    let mut live_out: Vec<FastSet<VReg>> = vec![FastSet::default(); n];
    for _ in 0..(n * 8 + 8) {
        let mut changed = false;
        for bi in (0..n).rev() {
            let mut new_out: FastSet<VReg> = FastSet::default();
            for &si in &succs[bi] {
                for &v in &live_in[si] {
                    new_out.insert(v);
                }
            }
            let mut new_in = blk_use[bi].clone();
            for &v in &new_out {
                if !blk_def[bi].contains(&v) {
                    new_in.insert(v);
                }
            }
            if new_out != live_out[bi] || new_in != live_in[bi] {
                live_out[bi] = new_out;
                live_in[bi] = new_in;
                changed = true;
            }
        }
        if !changed { break; }
    }
    live_out
}

fn compute_block_live_after(bb: &MirBlock, live_out: &FastSet<VReg>) -> Vec<FastSet<VReg>> {
    let m = bb.insts.len();
    let mut live_after: Vec<FastSet<VReg>> = vec![FastSet::default(); m];
    let mut cur = live_out.clone();
    let mut uses_buf: Vec<VReg> = Vec::with_capacity(16);
    let mut defs_buf: Vec<VReg> = Vec::with_capacity(4);
    collect_term_uses(&bb.term, &mut uses_buf);
    for &u in &uses_buf { cur.insert(u); }
    for ii in (0..m).rev() {
        live_after[ii] = cur.clone();
        uses_buf.clear();
        defs_buf.clear();
        collect_inst_uses(&bb.insts[ii], &mut uses_buf);
        collect_inst_defs(&bb.insts[ii], &mut defs_buf);
        for &d in &defs_buf { cur.remove(&d); }
        for &u in &uses_buf { cur.insert(u); }
    }
    live_after
}

fn prove_fn(
    f: &mut MirFn,
    tables: &InterprocTables,
    legacy_prover: bool,
    summary: &mut ProofSummary,
    errs: &mut Vec<Diagnostic>,
) {
    if f.blocks.is_empty() { return; }

    // v0.9 (#16, #21) + v0.11 (#23, #42): Pre-assign dense deterministic synthetic VRegs for struct parameter fields,
    // slice-returning call lengths, struct-returning call fields, and post-call `inout Struct` mutated fields!
    let mut next_synth = f.vreg_types.len() as VReg;
    let mut call_ret_lens: FastMap<VReg, VReg> = FastMap::default();
    let mut call_ret_struct_fields: FastMap<(VReg, u32), (VReg, Option<VReg>)> = FastMap::default();
    let mut call_inout_struct_fields: FastMap<(usize, usize, usize, u32), (VReg, Option<VReg>)> = FastMap::default();
    for (bi, b) in f.blocks.iter().enumerate() {
        for (ii, inst) in b.insts.iter().enumerate() {
            if let MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } = inst {
                if let Some(d) = dst {
                    if ret_ty.is_slice_like() || matches!(ret_ty, MirType::Table { .. }) {
                        call_ret_lens.entry(*d).or_insert_with(|| {
                            let lv = next_synth;
                            next_synth += 1;
                            lv
                        });
                    } else if let MirType::Struct(ref sn) = ret_ty {
                        // Wave-21 (#52): ONLY allocate synthetic returned-struct field VRegs for fields
                        // actually referenced by callee `ensures(...)`, eliminating DBM bloat on struct bindings!
                        if !*is_extern {
                            if let Some(&cid) = tables.fn_id_map.get(callee) {
                                if !tables.fn_ensures[cid].is_empty() {
                                    if let Some(layout) = tables.struct_layouts.get(sn) {
                                        for (fidx, (fname, fty)) in layout.fields.iter().enumerate() {
                                            if ensures_mentions_ret_field(&tables.fn_ensures[cid], fname) {
                                                call_ret_struct_fields.entry((*d, fidx as u32)).or_insert_with(|| {
                                                    let sf = next_synth;
                                                    next_synth += 1;
                                                    let sfl = if fty.is_slice_like() || matches!(fty, MirType::Table { .. }) {
                                                        let lv = next_synth;
                                                        next_synth += 1;
                                                        Some(lv)
                                                    } else {
                                                        None
                                                    };
                                                    (sf, sfl)
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if !*is_extern {
                    if let Some(&cid) = tables.fn_id_map.get(callee) {
                        let val_io = &tables.fn_value_inout_flags[cid];
                        for (ai, &arg_v) in args.iter().enumerate() {
                            if !val_io.get(ai).copied().unwrap_or(false) { continue; }
                            if let Some(MirType::Struct(ref sn)) = f.vreg_types.get(arg_v as usize) {
                                if let Some(layout) = tables.struct_layouts.get(sn) {
                                    for (fidx, (_, fty)) in layout.fields.iter().enumerate() {
                                        let sf = next_synth;
                                        next_synth += 1;
                                        let sfl = if fty.is_slice_like() || matches!(fty, MirType::Table { .. }) {
                                            let lv = next_synth;
                                            next_synth += 1;
                                            Some(lv)
                                        } else {
                                            None
                                        };
                                        call_inout_struct_fields.insert((bi, ii, ai, fidx as u32), (sf, sfl));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut entry_env = ProofEnv::with_vreg_cap((next_synth as usize) + 32);
    let mut regions = RegionInterner::default();
    let mut name_to_vreg: FastMap<String, VReg> = fast_map_with_cap(f.params.len() * 2);
    let mut name_to_len: FastMap<String, VReg> = fast_map_with_cap(f.params.len() * 2);

    for p in &f.params {
        name_to_vreg.insert(p.name.clone(), p.vreg);
        if let MirType::Prim(pt) = p.ty {
            if let Some((lo, hi)) = prim_bounds(pt) {
                entry_env.insert_interval(p.vreg, Interval { lo, hi });
            } else if pt.is_float() {
                entry_env.insert_fp_interval(p.vreg, FpInterval::top(pt == PrimType::F32));
            } else {
                entry_env.insert_interval(p.vreg, Interval::TOP);
            }
        }
        if let Some(lv) = p.len_vreg {
            entry_env.insert_slice_len(p.vreg, lv);
            entry_env.insert_interval(lv, Interval::U64_CANON);
            name_to_len.insert(p.name.clone(), lv);
        }
        // v0.9 (#21): Populate entry synthetic field vregs for Struct parameters so `requires(self.w > 0)`
        // and `requires(self.w * self.h <= self.cells.len)` bind cleanly to `AggregateGet` in bb0!
        if let MirType::Struct(ref sn) = p.ty {
            if let Some(layout) = tables.struct_layouts.get(sn) {
                for (fidx, (fname, fty)) in layout.fields.iter().enumerate() {
                    let sf = next_synth;
                    next_synth += 1;
                    entry_env.insert_agg_field(p.vreg, fidx as u32, sf);
                    let key = format!("{}.{}", p.name, fname);
                    name_to_vreg.insert(key.clone(), sf);
                    if let MirType::Prim(pt) = fty {
                        if let Some((lo, hi)) = prim_bounds(*pt) {
                            entry_env.insert_interval(sf, Interval { lo, hi });
                        } else {
                            entry_env.insert_interval(sf, Interval::TOP);
                        }
                    } else if fty.is_slice_like() || matches!(fty, MirType::Table { .. }) {
                        let sfl = next_synth;
                        next_synth += 1;
                        entry_env.insert_slice_len(sf, sfl);
                        entry_env.insert_interval(sfl, Interval::U64_CANON);
                        name_to_len.insert(key, sfl);
                    }
                }
            }
        }
        if let Some(rn) = p.ty.region_name() {
            let rs = regions.intern(rn);
            entry_env.insert_region_origin(p.vreg, &rs);
        }
        if let Some(prov) = p.ty.provenance() {
            if p.is_inout {
                entry_env.insert_prov(p.vreg, prov);
            } else {
                entry_env.insert_prov(p.vreg, Provenance::ExternMayAlias);
            }
        }
        if matches!(p.ty, MirType::Table { .. }) {
            entry_env.insert_aligned64(p.vreg);
        }
    }
    // Entry contract: every `inout` buffer param is pairwise disjoint from all other buffer params of `f`!
    for i in 0..f.params.len() {
        let pi = &f.params[i];
        if !(pi.ty.is_slice_like() || matches!(pi.ty, MirType::Table { .. })) { continue; }
        for j in (i + 1)..f.params.len() {
            let pj = &f.params[j];
            if !(pj.ty.is_slice_like() || matches!(pj.ty, MirType::Table { .. })) { continue; }
            if pi.is_inout || pj.is_inout {
                entry_env.insert_disjoint(pi.vreg, pj.vreg);
            }
        }
    }

    // Wave-21 (#56): Reject untranslatable contract shapes explicitly, then ingest `f.requires`
    // to a bounded fixpoint (intersecting intervals + diff propagation) so clause ordering is invariant!
    for req in &f.requires {
        if !is_contract_supported(req, &name_to_vreg, &name_to_len) {
            errs.push(Diagnostic::err(
                "E_CONTRACT_UNSUPPORTED",
                format!("unsupported requires contract shape in function '{}'", f.name),
                f.span,
            ));
        }
    }
    ingest_contracts_fixpoint(&f.requires, &name_to_vreg, &name_to_len, &mut entry_env);

    // Wave-21 (#49): Build signature-level contract support maps (`sig_vars`, `sig_lens`) from declared
    // params & return type so post-state resolution losses emit `E_POSTCONDITION_UNPROVEN`, NOT `E_CONTRACT_UNSUPPORTED`!
    let mut sig_vars = name_to_vreg.clone();
    let mut sig_lens = name_to_len.clone();
    if f.ret_ty != MirType::Prim(PrimType::Void) {
        sig_vars.insert("result".into(), 0);
        sig_vars.insert("ret".into(), 0);
        if f.ret_ty.is_slice_like() || matches!(f.ret_ty, MirType::Table { .. }) {
            sig_lens.insert("result".into(), 0);
            sig_lens.insert("ret".into(), 0);
        }
        if let MirType::Struct(ref sn) = f.ret_ty {
            if let Some(layout) = tables.struct_layouts.get(sn) {
                for (fname, fty) in &layout.fields {
                    let k1 = format!("result.{}", fname);
                    let k2 = format!("ret.{}", fname);
                    sig_vars.insert(k1.clone(), 0);
                    sig_vars.insert(k2.clone(), 0);
                    if fty.is_slice_like() || matches!(fty, MirType::Table { .. }) {
                        sig_lens.insert(k1, 0);
                        sig_lens.insert(k2, 0);
                    }
                }
            }
        }
    }

    // Wave-21 (#52): Roots that must remain live in DBM until Return when `f.ensures` is non-empty.
    let mut keep_roots: FastSet<VReg> = FastSet::default();
    if !f.ensures.is_empty() {
        for &v in name_to_vreg.values() { keep_roots.insert(v); }
        for &v in name_to_len.values() { keep_roots.insert(v); }
    }

    let mut local_arenas = RegionSet::default();
    let mut loop_iv_bounds: FastMap<BlockId, (VReg, VReg, VReg, i64, bool)> = FastMap::default();
    for b in &f.blocks {
        for inst in &b.insts {
            match inst {
                MirInst::ArenaInit { region_name, .. } | MirInst::ExtentPoolInit { region_name, .. } => {
                    let rs = regions.intern(region_name);
                    local_arenas.union_in_place(&rs);
                }
                MirInst::LoopHint { header, iv, start, end, step, inclusive } => {
                    loop_iv_bounds.insert(*header, (*iv, *start, *end, *step, *inclusive));
                }
                _ => {}
            }
        }
    }

    let mut body_to_hint: FastMap<BlockId, (VReg, VReg, VReg, i64, bool)> = FastMap::default();
    let mut loop_header_ids: FastSet<BlockId> = FastSet::default();
    for b in &f.blocks {
        if let Some(&hint) = loop_iv_bounds.get(&b.id) {
            loop_header_ids.insert(b.id);
            if let MirTerm::Branch { then_bb, .. } = b.term {
                body_to_hint.insert(then_bb, hint);
            }
        }
    }

    let id_to_idx = build_cfg_block_index(f);
    let nblocks = f.blocks.len();
    // v0.11 (#30/#32/#40/#48): Exact CFG dominators & finite threshold constants for sound back-edge widening.
    let doms = compute_dominators(f, &id_to_idx);
    let thresholds = collect_fn_thresholds(f);
    // Wave-21 (#52): Backward CFG VReg liveness for 1-pivot Fourier-Motzkin dead-VReg DBM pruning.
    let live_out = if !legacy_prover {
        compute_vreg_liveness(f, &id_to_idx, &body_to_hint)
    } else {
        vec![FastSet::default(); nblocks]
    };

    // F01 + R3-2: Genuine forward CFG worklist post-fixpoint with explicit MAX_ITERS=256 bound!
    const MAX_ITERS: usize = 256;
    let mut in_states: Vec<Option<ProofEnv>> = vec![None; nblocks];
    let mut visit_count: Vec<u32> = vec![0; nblocks];
    in_states[0] = Some(entry_env);
    let mut total_iters: usize = 0;

    let rpo_ranks = if !legacy_prover { compute_rpo_ranks(f, &id_to_idx) } else { Vec::new() };
    let mut rpo_heap: BinaryHeap<Reverse<(usize, usize)>> = BinaryHeap::new();
    let mut in_heap: Vec<bool> = vec![false; nblocks];
    let mut fifo_worklist: VecDeque<usize> = VecDeque::new();
    if legacy_prover {
        fifo_worklist.push_back(0);
    } else {
        rpo_heap.push(Reverse((rpo_ranks[0], 0)));
        in_heap[0] = true;
    }

    loop {
        let bi_opt = if legacy_prover {
            fifo_worklist.pop_front()
        } else {
            rpo_heap.pop().map(|Reverse((_, bi))| {
                in_heap[bi] = false;
                bi
            })
        };
        let Some(bi) = bi_opt else { break; };
        total_iters += 1;
        if total_iters > MAX_ITERS * nblocks.max(1) {
            errs.push(Diagnostic::err("E_PROVER_NONCONVERGENT", "CFG prover fixpoint exceeded iteration budget", f.span));
            break;
        }
        let Some(mut env) = in_states[bi].clone() else { continue; };
        let b_id = f.blocks[bi].id;

        if let Some((iv, start, end, step, inclusive)) = body_to_hint.get(&b_id).copied() {
            let start_iv = env.intervals.get(&start).copied();
            let end_iv = env.intervals.get(&end).copied();
            env.kill_vreg_mode(iv, legacy_prover);
            // F01: Establish non-wrapping progress BEFORE installing lower bound `lo = start_iv.lo`!
            // If `step == 1 && !inclusive`, `iv < end <= u64::MAX` implies `iv + 1 <= u64::MAX` (never wraps).
            // Otherwise require `step > 0` AND `end_iv.hi <= u64::MAX - step` so `iv + step` cannot wrap!
            let non_wrapping = step > 0 && (
                (!inclusive && step == 1)
                || end_iv.is_some_and(|e| e.hi <= (u64::MAX as i128) - (step as i128))
            );
            let lo = if non_wrapping { start_iv.map(|s| s.lo.max(0)).unwrap_or(0) } else { 0 };
            let hi = end_iv
                .map(|e| if inclusive { e.hi.min(u64::MAX as i128) } else { e.hi.saturating_sub(1).min(u64::MAX as i128) })
                .unwrap_or(u64::MAX as i128);
            let iv_bounds = if lo <= hi { Interval { lo, hi } } else { Interval { lo: 0, hi: u64::MAX as i128 } };
            env.insert_interval(iv, iv_bounds);
            env.set_diff(iv, end, if inclusive { 0 } else { -1 });
            if non_wrapping {
                // v0.10 (P5): Establish `start <= iv` (`diff(start, iv, 0)`) so `i - lo` is proven non-underflowing!
                if start != iv {
                    env.set_diff(start, iv, 0);
                }
                if let Some(siv) = start_iv {
                    if siv.lo == siv.hi && siv.lo >= 0 && step > 0 {
                        env.insert_iv_stride(iv, (siv.lo, step as i128));
                    }
                }
            }
        }

        transfer_block_readonly(
            bi,
            &f.blocks[bi],
            &f.vreg_types,
            tables,
            &call_ret_lens,
            &call_ret_struct_fields,
            &call_inout_struct_fields,
            &live_out[bi],
            &keep_roots,
            &mut regions,
            legacy_prover,
            &mut env,
        );

        let mut succs: Vec<(usize, ProofEnv)> = Vec::with_capacity(2);
        match f.blocks[bi].term {
            MirTerm::Goto(t) => {
                if let Some(&ti) = id_to_idx.get(&t) {
                    succs.push((ti, env));
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                let mut then_env = env.clone();
                let mut else_env = env;
                // R3-2/F01.a: Use path-sensitive `env.cmp_defs` (killed on operand redef!), NOT global unversioned map!
                if let Some(&cmp) = then_env.cmp_defs.get(&cond) {
                    refine_edge_guard(&mut then_env, cmp, true, legacy_prover);
                    refine_edge_guard(&mut else_env, cmp, false, legacy_prover);
                }
                // v0.11 (#32/#40): Prune provably unreachable/contradictory edges (`lo > hi` or negative DBM cycle).
                if let Some(&ti) = id_to_idx.get(&then_bb) {
                    if !then_env.is_bottom() { succs.push((ti, then_env)); }
                }
                if let Some(&ei) = id_to_idx.get(&else_bb) {
                    if !else_env.is_bottom() { succs.push((ei, else_env)); }
                }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }

        for (si, edge_env) in succs {
            // v0.11 (#32/#48): Use true CFG dominance `dominates(&doms, si, bi)` instead of `si <= bi`
            // so forward joins of `&&`/`||` and nested `if`/`else if` are NEVER falsely widened!
            let is_header = loop_header_ids.contains(&f.blocks[si].id) || dominates(&doms, si, bi);
            if legacy_prover {
                let merged = match &in_states[si] {
                    None => edge_env,
                    Some(prev) => {
                        let mut m = prev.clone();
                        if visit_count[si] >= 64 {
                            m.widen_to_top_in_place_typed(&edge_env, &f.vreg_types);
                        } else if is_header && visit_count[si] >= 2 {
                            m.widen_in_place_typed(&edge_env, &f.vreg_types, &thresholds);
                        } else {
                            m.meet_in_place(&edge_env);
                        }
                        m
                    }
                };
                if in_states[si].as_ref() != Some(&merged) {
                    in_states[si] = Some(merged);
                    visit_count[si] += 1;
                    fifo_worklist.push_back(si);
                }
            } else {
                let changed = match &mut in_states[si] {
                    None => {
                        in_states[si] = Some(edge_env);
                        true
                    }
                    Some(prev) => {
                        if visit_count[si] >= 64 {
                            prev.widen_to_top_in_place_typed(&edge_env, &f.vreg_types)
                        } else if is_header && visit_count[si] >= 2 {
                            prev.widen_in_place_typed(&edge_env, &f.vreg_types, &thresholds)
                        } else {
                            prev.meet_in_place(&edge_env)
                        }
                    }
                };
                if changed {
                    visit_count[si] += 1;
                    if !in_heap[si] {
                        in_heap[si] = true;
                        rpo_heap.push(Reverse((rpo_ranks[si], si)));
                    }
                }
            }
        }
    }

    // Phase 2: Annotate instructions & emit diagnostics using converged post-fixpoint `in_states[bi]`!
    for bi in 0..nblocks {
        let Some(mut env) = (if legacy_prover { in_states[bi].clone() } else { in_states[bi].take() }) else {
            // Provably unreachable block (contradictory guard or disconnected CFG):
            // fail closed with an explicit Trap so O0/O2/O3 codegen never lowers Unproven ops!
            f.blocks[bi].insts.clear();
            f.blocks[bi].term = MirTerm::Trap("provably unreachable block");
            continue;
        };
        if env.lease_mismatch {
            errs.push(Diagnostic::err("E_LEASE_UNBALANCED", "incompatible lease stacks at CFG join point", f.span));
        }
        let b_id = f.blocks[bi].id;
        if let Some((iv, start, end, step, inclusive)) = body_to_hint.get(&b_id).copied() {
            let start_iv = env.intervals.get(&start).copied();
            let end_iv = env.intervals.get(&end).copied();
            env.kill_vreg_mode(iv, legacy_prover);
            let non_wrapping = step > 0 && (
                (!inclusive && step == 1)
                || end_iv.is_some_and(|e| e.hi <= (u64::MAX as i128) - (step as i128))
            );
            let lo = if non_wrapping { start_iv.map(|s| s.lo.max(0)).unwrap_or(0) } else { 0 };
            let hi = end_iv
                .map(|e| if inclusive { e.hi.min(u64::MAX as i128) } else { e.hi.saturating_sub(1).min(u64::MAX as i128) })
                .unwrap_or(u64::MAX as i128);
            let iv_bounds = if lo <= hi { Interval { lo, hi } } else { Interval { lo: 0, hi: u64::MAX as i128 } };
            env.insert_interval(iv, iv_bounds);
            env.set_diff(iv, end, if inclusive { 0 } else { -1 });
            if non_wrapping {
                // v0.10 (P5): Establish `start <= iv` (`diff(start, iv, 0)`) so `i - lo` is proven non-underflowing!
                if start != iv {
                    env.set_diff(start, iv, 0);
                }
                if let Some(siv) = start_iv {
                    if siv.lo == siv.hi && siv.lo >= 0 && step > 0 {
                        env.insert_iv_stride(iv, (siv.lo, step as i128));
                    }
                }
            }
        }

        let inst_count = f.blocks[bi].insts.len();
        let mut block_live_after: Option<Vec<FastSet<VReg>>> = None;
        for ii in 0..inst_count {
            let prune_here = matches!(
                f.blocks[bi].insts[ii],
                MirInst::Call { .. } | MirInst::AggregateGet { .. } | MirInst::Copy { .. } | MirInst::Binary { .. }
            );
            let inst = &mut f.blocks[bi].insts[ii];
            match inst {
                MirInst::Unary { dst, op: UnaryOp::Neg, src, ty, .. } => {
                    // v0.10 (S5): Unary `-x` has two's-complement semantics (no separate unary `-%` syntax),
                    // so soundly widen to `[plo, phi]` whenever `INT_MIN` is possible (`siv.lo <= plo`) and
                    // propagate exact negated `[-hi, -lo]` only when proven strictly above `INT_MIN`!
                    let src_iv = env.intervals.get(src).copied();
                    let src_fp = env.fp_intervals.get(src).copied();
                    env.kill_vreg_mode(*dst, legacy_prover);
                    if ty.is_float() {
                        let fp = src_fp.unwrap_or_else(|| FpInterval::top(*ty == PrimType::F32)).neg();
                        env.insert_fp_interval(*dst, fp);
                    } else if let Some((plo, phi)) = prim_bounds(*ty) {
                        if let Some(siv) = src_iv {
                            let nlo = siv.hi.checked_neg().unwrap_or(Interval::TOP.lo);
                            let nhi = siv.lo.checked_neg().unwrap_or(Interval::TOP.hi);
                            if (!ty.is_signed() || siv.lo > plo) && nlo >= plo && nhi <= phi {
                                env.insert_interval(*dst, Interval { lo: nlo, hi: nhi });
                                if nlo > 0 || nhi < 0 { env.insert_nonzero(*dst); }
                            } else {
                                env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                            }
                        } else {
                            env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                        }
                    }
                }
                MirInst::SimdEqMaskU8 { dst, base, byte_off, bounds, span, .. } => {
                    summary.total_mem_ops += 1;
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err("E_ARENA_USE_AFTER_RESET", format!("simd::eq_mask_u8 on @{} handle after arena.reset()", rn), *span));
                    }
                    if env.proves_in_bounds_mode(*byte_off, *base, 64, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err("E_BOUNDS_UNPROVEN", "simd::eq_mask_u8 requires `off + 64 <= slice.len` in @verify(strict)", *span));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: 0, hi: u64::MAX as i128 });
                }
                MirInst::Prefetch { .. } => {}
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven, span } => {
                    let li = env.intervals.get(lhs).copied().unwrap_or(Interval::TOP);
                    let ri = env.intervals.get(rhs).copied().unwrap_or(Interval::TOP);
                    let rhs_nz = env.nonzero.contains(rhs);
                    match op {
                        BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::Mul | BinOp::MulWrap => {
                            let (res_iv, fits) = apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty, legacy_prover);
                            *no_overflow_proven = fits;
                            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && !fits && ty.is_int() && f.verify_mode == VerifyMode::Strict {
                                let (plo, phi) = prim_bounds(*ty).unwrap_or((0, 0));
                                let mut iv = res_iv.unwrap_or(Interval::TOP);
                                if plo == 0 && matches!(op, BinOp::Add | BinOp::Mul) && li.lo >= 0 && ri.lo >= 0 && iv.lo < 0 {
                                    iv.lo = 0;
                                }
                                let err_span = if span.line > 0 { *span } else { f.span };
                                errs.push(Diagnostic::err(
                                    "E_ARITH_OVERFLOW",
                                    format!("non-wrapping {:?} op [{}, {}] not proven within [{}, {}] in @verify(strict)", ty, fmt_bound(iv.lo), fmt_bound(iv.hi), plo, phi),
                                    err_span,
                                ).with_hint("Use `+%`, `-%`, `*%` for wrapping arithmetic or add `requires(...)` bounds."));
                            }
                        }
                        BinOp::Div | BinOp::Rem => {
                            let mut div_safe = true;
                            let err_span = if span.line > 0 { *span } else { f.span };
                            if ty.is_int() {
                                let may_be_zero = ri.contains_zero() && !rhs_nz;
                                if may_be_zero {
                                    div_safe = false;
                                    if f.verify_mode == VerifyMode::Strict {
                                        errs.push(Diagnostic::err(
                                            "E_DIV_BY_ZERO_POSSIBLE",
                                            "divisor not statically proven non-zero in @verify(strict)",
                                            err_span,
                                        ).with_hint("Add requires(d > 0) or guard with if d != 0 { ... }"));
                                    }
                                }
                                if ty.is_signed() {
                                    if let Some((plo, _)) = prim_bounds(*ty) {
                                        let lhs_can_min = li.lo <= plo;
                                        let rhs_can_neg1 = ri.lo <= -1 && ri.hi >= -1;
                                        if lhs_can_min && rhs_can_neg1 {
                                            div_safe = false;
                                            if f.verify_mode == VerifyMode::Strict {
                                                errs.push(Diagnostic::err(
                                                    "E_DIV_OVERFLOW_POSSIBLE",
                                                    format!("signed {:?} division/remainder may trap on INT_MIN / -1 in @verify(strict)", ty),
                                                    err_span,
                                                ).with_hint("Add requires(d > 0) or requires(a > INT_MIN)."));
                                            }
                                        }
                                    }
                                }
                            }
                            *no_overflow_proven = div_safe;
                            apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty, legacy_prover);
                        }
                        _ => {
                            apply_binary_transfer(&mut env, *dst, *op, *lhs, *rhs, *ty, legacy_prover);
                        }
                    }
                }
                MirInst::ArenaAllocSlice { arena, .. } | MirInst::ArenaAllocTable { arena, .. } => {
                    if let Some(rn) = env.is_region_frozen(*arena, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("cannot allocate from frozen arena '@{}'", rn),
                            f.span,
                        ));
                    }
                    transfer_single_inst_non_diag(inst, &f.vreg_types, &mut regions, legacy_prover, &mut env);
                }
                MirInst::ArenaReset { arena, region_name, span } => {
                    // F02: Resolve ALL dynamic region origins from `env.region_origins[arena]`, NOT just static region_name!
                    let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    if targets.intersects(&env.frozen_regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("cannot reset frozen arena '{}'", region_name),
                            *span,
                        ));
                    }
                    let lease_hit = env.active_leases.contains(arena)
                        || env.lease_stack.contains(arena)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot reset leased arena '{}'", region_name), *span));
                    }
                    // R3-2/F01/F02: Finite freshness invalidation across ALL aliased regions!
                    env.invalidate_region_set(&targets, Some(*arena));
                }
                MirInst::ArenaDestroy { arena, region_name, span } => {
                    // P0-TRAP-03: ArenaDestroy (`SYS_munmap`) IS allowed on frozen arenas, only blocked if leased!
                    let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    let lease_hit = env.active_leases.contains(arena)
                        || env.lease_stack.contains(arena)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot destroy leased arena '{}'", region_name), *span));
                    }
                    env.invalidate_region_set(&targets, Some(*arena));
                }
                MirInst::ArenaFreeze { arena, region_name, span } => {
                    let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    let lease_hit = env.active_leases.contains(arena)
                        || env.lease_stack.contains(arena)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_FREEZE", format!("cannot freeze leased arena '{}'", region_name), *span));
                    }
                    env.frozen_regions.union_in_place(&targets);
                }
                MirInst::ExtentPoolDestroy { pool, region_name, span } => {
                    let mut targets = env.region_origins.get(pool).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    let lease_hit = env.active_leases.contains(pool)
                        || env.lease_stack.contains(pool)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot destroy leased extent pool '{}'", region_name), *span));
                    }
                    env.invalidate_region_set(&targets, Some(*pool));
                }
                MirInst::ExtentUnmap { dst, pool, region_name, span, .. } => {
                    let mut targets = env.region_origins.get(pool).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    let lease_hit = env.active_leases.contains(pool)
                        || env.lease_stack.contains(pool)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot unmap leased extent pool '{}'", region_name), *span));
                    }
                    env.invalidate_region_set(&targets, Some(*pool));
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: i64::MIN as i128, hi: 0 });
                }
                MirInst::ExtentMapRo { dst, span, .. } => {
                    if effect_rank(EffectKind::Io) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot map extent FD requiring effect(io)", f.name, f.effect),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: i64::MIN as i128, hi: 0 });
                }
                MirInst::ExtentSlice { .. } => {
                    transfer_single_inst_non_diag(inst, &f.vreg_types, &mut regions, legacy_prover, &mut env);
                }
                MirInst::ArrayInit { dst, .. } => {
                    env.kill_vreg_mode(*dst, legacy_prover);
                }
                MirInst::ArrayLoad { dst, index, elem, len, bounds, span, .. } => {
                    summary.total_mem_ops += 1;
                    if env.proves_in_const_bounds(*index, *len as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("inline array load index not statically proven in [0, {}) in @verify(strict)", len),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    if let Some((plo, phi)) = prim_bounds(*elem) {
                        env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                    }
                }
                MirInst::ArrayStore { index, len, bounds, span, .. } => {
                    summary.total_mem_ops += 1;
                    if env.proves_in_const_bounds(*index, *len as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("inline array store index not statically proven in [0, {}) in @verify(strict)", len),
                            *span,
                        ));
                    }
                }
                MirInst::TableArrayLoad { dst, base, row, index, elem, arr_len, bounds, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err("E_ARENA_USE_AFTER_RESET", format!("table @{} used after arena.reset()", rn), *span));
                    }
                    let row_ok = env.proves_in_bounds_mode(*row, *base, 1, legacy_prover);
                    let idx_ok = env.proves_in_const_bounds(*index, *arr_len as i128, legacy_prover);
                    if row_ok && idx_ok {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("table array load not statically proven in row [0, len) and elem [0, {}) in @verify(strict)", arr_len),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    if let Some((plo, phi)) = prim_bounds(*elem) {
                        env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                    }
                }
                MirInst::TableArrayStore { base, row, index, arr_len, bounds, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err("E_ARENA_USE_AFTER_RESET", format!("table @{} written after arena.reset()", rn), *span));
                    }
                    if let Some(rn) = env.is_region_frozen(*base, &regions) {
                        errs.push(Diagnostic::err("E_ARENA_WRITE_FROZEN", format!("table @{} written after arena.freeze()", rn), *span));
                    }
                    let row_ok = env.proves_in_bounds_mode(*row, *base, 1, legacy_prover);
                    let idx_ok = env.proves_in_const_bounds(*index, *arr_len as i128, legacy_prover);
                    if row_ok && idx_ok {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("table array store not statically proven in row [0, len) and elem [0, {}) in @verify(strict)", arr_len),
                            *span,
                        ));
                    }
                }
                MirInst::LeaseEnter { targets, .. } => {
                    for &t in targets.iter() {
                        env.lease_stack.push(t);
                        env.active_leases.insert(t);
                        if let Some(rs) = env.region_origins.get(&t).cloned() {
                            env.leased_regions.union_in_place(&rs);
                        }
                    }
                }
                MirInst::LeaseExit { targets, span } => {
                    // F02: Strict LIFO stack discipline!
                    for &t in targets.iter().rev() {
                        if env.lease_stack.last() == Some(&t) {
                            env.lease_stack.pop();
                            if !env.lease_stack.contains(&t) {
                                env.active_leases.remove(&t);
                            }
                            env.leased_regions.clear();
                            for &lt in &env.lease_stack {
                                if let Some(rs) = env.region_origins.get(&lt) {
                                    env.leased_regions.union_in_place(rs);
                                }
                            }
                        } else {
                            errs.push(Diagnostic::err(
                                "E_LEASE_UNBALANCED",
                                format!("non-LIFO or unmatched lease exit for v{}", t),
                                *span,
                            ));
                        }
                    }
                }
                MirInst::SliceLen { dst, slice } => {
                    if let Some(rn) = env.is_handle_reset(*slice, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice.len read on stale @{} handle after arena.reset()", rn),
                            f.span,
                        ));
                    }
                    transfer_single_inst_non_diag(&MirInst::SliceLen { dst: *dst, slice: *slice }, &f.vreg_types, &mut regions, legacy_prover, &mut env);
                }
                MirInst::DisjointCheck { a, b, span } => {
                    if let Some(rn) = env.is_handle_reset(*a, &regions).or_else(|| env.is_handle_reset(*b, &regions)) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("disjoint_check on stale @{} handle after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.insert_disjoint(*a, *b);
                }
                MirInst::Load { dst, base, index, elem, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    // P0-01: Write authoritative prover provenance back to MIR Load `alias` for sound vectorization!
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice/table tagged @{} used after arena.reset()", rn),
                            *span,
                        ).with_hint("Move arena.reset() after the last access to @r slices."));
                    }
                    env.dbm_overflow_hit.set(false);
                    if env.proves_in_bounds_mode(*index, *base, 1, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        let ov_note = if env.dbm_overflow_hit.get() {
                            " (DBM 128-node relational graph capacity exceeded)"
                        } else {
                            ""
                        };
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("memory access index not statically proven in bounds [0, len) in @verify(strict){}", ov_note),
                            *span,
                        ).with_hint("Add requires(buf.len >= n) or iterate for i in 0..buf.len."));
                    }
                    if env.proves_aligned64(*base, *index, elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    if let Some((plo, phi)) = prim_bounds(*elem) {
                        env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                    }
                }
                MirInst::Store { base, index, elem, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    // P0-01: Write authoritative prover provenance back to MIR Store `alias` for sound vectorization!
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("slice/table tagged @{} written after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("slice/table tagged @{} written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.dbm_overflow_hit.set(false);
                    if env.proves_in_bounds_mode(*index, *base, 1, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        let ov_note = if env.dbm_overflow_hit.get() {
                            " (DBM 128-node relational graph capacity exceeded)"
                        } else {
                            ""
                        };
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("memory store index not statically proven in bounds [0, len) in @verify(strict){}", ov_note),
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                }
                MirInst::SimdLoad { dst, base, index, ty, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("SIMD load from @{} after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds_mode(*index, *base, ty.lanes as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_SIMD_BOUNDS_UNPROVEN",
                            format!("SIMD access requires mathematical proof i + {} <= len", ty.lanes),
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, ty.elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                }
                MirInst::SimdStore { base, index, ty, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    *alias = match env.provs.get(base) {
                        Some(Provenance::Owned(id)) => AliasClass::NoAlias(*id),
                        _ => AliasClass::MayAlias,
                    };
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("SIMD store to @{} after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("SIMD store to @{} after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds_mode(*index, *base, ty.lanes as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_SIMD_BOUNDS_UNPROVEN",
                            format!("SIMD store requires mathematical proof i + {} <= len", ty.lanes),
                            *span,
                        ));
                    }
                    if env.proves_aligned64(*base, *index, ty.elem.byte_size()) {
                        *align = AlignProof::Aligned64;
                        summary.aligned64_ops += 1;
                    } else {
                        *align = AlignProof::Unaligned;
                    }
                }
                MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, bounds, align, alias, span, .. } => {
                    summary.total_mem_ops += 1;
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("sub-slice of @{} after arena.reset()", rn),
                            *span,
                        ));
                    }
                    let (proven_ok, aligned_ok, root_prov) =
                        apply_subslice_transfer(&mut env, *dst, *len_dst, *base, *lo, *hi, *elem, legacy_prover);
                    *alias = match root_prov {
                        Provenance::Owned(id) => AliasClass::NoAlias(id),
                        Provenance::ExternMayAlias => AliasClass::MayAlias,
                    };
                    *align = if aligned_ok { AlignProof::Aligned64 } else { AlignProof::Unaligned };
                    if proven_ok {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_SUBSLICE_BOUNDS_UNPROVEN",
                            "sub-slice bounds `0 <= lo <= hi <= base.len` not statically proven in @verify(strict)",
                            *span,
                        ));
                    }
                }
                MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, span }
                | MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, span } => {
                    summary.total_mem_ops += 1;
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("byte load from @{} handle after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds_mode(*byte_off, *base, *width as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("byte load of width {} not statically proven in bounds [0, len - {}] in @verify(strict)", width, width),
                            *span,
                        ).with_hint("Prove `off + width <= buf.len` via `requires(...)` or a loop/if guard (or use `@verify(checked)`)."));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    let hi = match *width {
                        2 => 65535i128,
                        4 => u32::MAX as i128,
                        _ => u64::MAX as i128,
                    };
                    env.insert_interval(*dst, Interval { lo: 0, hi });
                }
                MirInst::ByteStoreLe { base, byte_off, width, bounds, span, .. }
                | MirInst::ByteStoreBe { base, byte_off, width, bounds, span, .. } => {
                    summary.total_mem_ops += 1;
                    if let Some(rn) = env.is_handle_reset(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("byte store to @{} handle after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*base, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("byte store to @{} handle after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if env.proves_in_bounds_mode(*byte_off, *base, *width as i128, legacy_prover) {
                        *bounds = BoundsProof::StaticProven;
                        summary.static_proven_ops += 1;
                        summary.dbm_witnesses += 1;
                    } else if f.verify_mode == VerifyMode::Checked {
                        *bounds = BoundsProof::RuntimeChecked;
                        summary.runtime_checked_ops += 1;
                    } else {
                        *bounds = BoundsProof::Unproven;
                        summary.unproven_ops += 1;
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            format!("byte store of width {} not statically proven in bounds [0, len - {}] in @verify(strict)", width, width),
                            *span,
                        ).with_hint("Prove `off + width <= buf.len` via `requires(...)` or a loop/if guard (or use `@verify(checked)`)."));
                    }
                }
                MirInst::MemCopy { dst, dst_buf, src_buf, span, .. } => {
                    if let Some(rn) = env.is_handle_reset(*dst_buf, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("mem::copy dst @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*dst_buf, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("mem::copy dst @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_handle_reset(*src_buf, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("mem::copy src @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::Sha256Compress { dst, st, data, span, .. } => {
                    if let Some(rn) = env.is_handle_reset(*st, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("crypto::sha256_compress st @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*st, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::sha256_compress st @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_handle_reset(*data, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("crypto::sha256_compress data @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::ChaCha20Xor { dst, key, nonce, inp, out, span, .. } => {
                    for (label, vr) in [("key", *key), ("nonce", *nonce), ("inp", *inp), ("out", *out)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::chacha20_xor {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*out, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::chacha20_xor out @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::Poly1305Blocks { dst, st, data, span, .. } => {
                    if let Some(rn) = env.is_handle_reset(*st, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("crypto::poly1305_blocks st @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_region_frozen(*st, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::poly1305_blocks st @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if let Some(rn) = env.is_handle_reset(*data, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("crypto::poly1305_blocks data @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::Crc32Slice { dst, data, span, .. } => {
                    if let Some(rn) = env.is_handle_reset(*data, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("crc32 slice data @{} handle used after arena.reset()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: 0, hi: u32::MAX as i128 });
                }
                MirInst::AeadChaCha20Poly1305 { dst, key, nonce, aad, inp, out, tag, is_open, span, .. } => {
                    for (label, vr) in [("key", *key), ("nonce", *nonce), ("aad", *aad), ("inp", *inp), ("out", *out), ("tag", *tag)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::aead_chacha20_poly1305 {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*out, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::aead_chacha20_poly1305 out @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    if !*is_open {
                        if let Some(rn) = env.is_region_frozen(*tag, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_WRITE_FROZEN",
                                format!("crypto::aead_chacha20_poly1305 tag @{} handle written after arena.freeze()", rn),
                                *span,
                            ));
                        }
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::AesEnc { dst, state, rkey, span, .. }
                | MirInst::AesEncLast { dst, state, rkey, span, .. } => {
                    for (label, vr) in [("state", *state), ("rkey", *rkey)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::aes_enc {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*state, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::aes_enc state @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: 16 });
                }
                MirInst::AesKeyGen { dst, prev_key, out_key, span, .. } => {
                    for (label, vr) in [("prev_key", *prev_key), ("out_key", *out_key)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::aes_keygen {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*out_key, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::aes_keygen out_key @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: 16 });
                }
                MirInst::VaesEnc4 { dst, blocks, rkey, span, .. } => {
                    for (label, vr) in [("blocks", *blocks), ("rkey", *rkey)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::vaes_enc4 {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*blocks, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::vaes_enc4 blocks @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: 64 });
                }
                MirInst::GhashMul { dst, acc, h, span, .. } => {
                    for (label, vr) in [("acc", *acc), ("h", *h)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::ghash_mul {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    if let Some(rn) = env.is_region_frozen(*acc, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_WRITE_FROZEN",
                            format!("crypto::ghash_mul acc @{} handle written after arena.freeze()", rn),
                            *span,
                        ));
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: 16 });
                }
                MirInst::OsCall { dst, op, args, span, .. } => {
                    if effect_rank(EffectKind::Io) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot invoke os syscall requiring effect(io)", f.name, f.effect),
                            *span,
                        ));
                    }
                    for (idx, &a) in args.iter().enumerate() {
                        if let Some(rn) = env.is_handle_reset(a, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle passed to os syscall after arena.reset()", rn),
                                *span,
                            ));
                        }
                        if os_op_writes_arg(*op, idx) {
                            if let Some(rn) = env.is_region_frozen(a, &regions) {
                                errs.push(Diagnostic::err(
                                    "E_ARENA_WRITE_FROZEN",
                                    format!("frozen @{} MutSlice passed as write target to os::{:?}", rn, op),
                                    *span,
                                ));
                            }
                        }
                    }
                    if let Some(d) = dst {
                        env.kill_vreg_mode(*d, legacy_prover);
                        if let Some(MirType::Prim(pt)) = f.vreg_types.get(*d as usize) {
                            if let Some((lo, hi)) = prim_bounds(*pt) {
                                env.insert_interval(*d, Interval { lo, hi });
                            }
                        }
                    }
                }
                MirInst::Atomic { dst, op, buf, idx, bounds, span, .. } => {
                    if let (Some(b), Some(i)) = (*buf, *idx) {
                        if let Some(rn) = env.is_handle_reset(b, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle passed to atomic op after arena.reset()", rn),
                                *span,
                            ));
                        }
                        if matches!(op, raisin_core::AtomicOp::StoreU32 | raisin_core::AtomicOp::StoreU64 | raisin_core::AtomicOp::FetchAddU32 | raisin_core::AtomicOp::FetchAddU64 | raisin_core::AtomicOp::CasU32 | raisin_core::AtomicOp::CasU64) {
                            if matches!(f.vreg_types.get(b as usize), Some(MirType::Slice { .. })) {
                                errs.push(Diagnostic::err("E_IMMUT_SLICE", "mutating atomic operation on immutable Slice", *span));
                            }
                            if let Some(rn) = env.is_region_frozen(b, &regions) {
                                errs.push(Diagnostic::err(
                                    "E_ARENA_WRITE_FROZEN",
                                    format!("mutating atomic op on frozen @{} slice after arena.freeze()", rn),
                                    *span,
                                ));
                            }
                        }
                        let proven = env.proves_in_bounds_mode(i, b, 1, legacy_prover);
                        if proven {
                            *bounds = BoundsProof::StaticProven;
                            summary.static_proven_ops += 1;
                        } else if f.verify_mode == VerifyMode::Strict {
                            summary.unproven_ops += 1;
                            errs.push(Diagnostic::err(
                                "E_BOUNDS_UNPROVEN",
                                "atomic memory access index not statically proven in bounds [0, len) in @verify(strict)",
                                *span,
                            ));
                        } else {
                            *bounds = BoundsProof::RuntimeChecked;
                            summary.runtime_checked_ops += 1;
                        }
                    }
                    if let Some(d) = dst {
                        env.kill_vreg_mode(*d, legacy_prover);
                        if let Some(MirType::Prim(pt)) = f.vreg_types.get(*d as usize) {
                            if let Some((lo, hi)) = prim_bounds(*pt) {
                                env.insert_interval(*d, Interval { lo, hi });
                            }
                        }
                    }
                }
                MirInst::AggregateMake { dst, fields, .. } => {
                    let mut merged_origins = RegionSet::default();
                    let field_list: Vec<VReg> = fields.clone();
                    for &fv in fields.iter() {
                        if let Some(rn) = env.is_handle_reset(fv, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle packed into aggregate after arena.reset()", rn),
                                f.span,
                            ));
                        }
                        if let Some(os) = env.region_origins.get(&fv) {
                            merged_origins.union_in_place(os);
                        }
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    for (idx, fv) in field_list.into_iter().enumerate() {
                        env.insert_agg_field(*dst, idx as u32, fv);
                    }
                    if !merged_origins.is_empty() {
                        env.set_region_origins(*dst, merged_origins);
                    }
                }
                MirInst::InoutWriteBack { param, val, .. } => {
                    if let Some(rn) = env.is_handle_reset(*val, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("stale @{} handle written back through inout struct", rn),
                            f.span,
                        ));
                    }
                    env.inout_final.insert(*param, *val);
                    env.mark_flag(*param, FLAG_OTHER);
                    env.mark_flag(*val, FLAG_OTHER);
                }
                MirInst::Call { dst, callee, args, is_extern, span, .. } => {
                    let callee_id = if !*is_extern { tables.fn_id_map.get(callee).copied() } else { None };
                    let callee_eff = if *is_extern {
                        match tables.extern_effects.get(callee) {
                            Some(&e) => e,
                            None => {
                                errs.push(Diagnostic::err("E_CALL_UNKNOWN", format!("unknown extern '{}'", callee), *span));
                                EffectKind::Io
                            }
                        }
                    } else {
                        match callee_id {
                            Some(cid) => tables.fn_effects[cid],
                            None => {
                                errs.push(Diagnostic::err("E_CALL_UNKNOWN", format!("unknown callee '{}'", callee), *span));
                                EffectKind::Io
                            }
                        }
                    };
                    if effect_rank(callee_eff) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot call '{}' ({:?})", f.name, f.effect, callee, callee_eff),
                            *span,
                        ).with_hint("Elevate caller effect(...) or refactor callee to effect(pure)."));
                    }
                    // F-01: Check ALL pairs `(i, j)` of slice/mut-slice/table args where AT LEAST ONE is `inout`!
                    // Closes `(Slice, inout MutSlice)` overlapping sub-slices `f(s[0..16], s[4..20])` as well as `(inout, inout)`!
                    let inouts_opt: Option<&[bool]> = if *is_extern {
                        tables.extern_inout_flags.get(callee).map(Vec::as_slice)
                    } else {
                        callee_id.map(|cid| tables.fn_inout_flags[cid].as_slice())
                    };
                    if let Some(inouts) = inouts_opt {
                        let buf_args: Vec<(VReg, bool)> = args.iter().enumerate()
                            .filter_map(|(idx, &a)| {
                                let is_buf = f.vreg_types.get(a as usize)
                                    .is_some_and(|t| t.is_slice_like() || matches!(t, MirType::Table { .. }));
                                if is_buf {
                                    Some((a, inouts.get(idx).copied().unwrap_or(false)))
                                } else {
                                    None
                                }
                            })
                            .collect();
                        for i in 0..buf_args.len() {
                            for j in (i + 1)..buf_args.len() {
                                let (a, io_a) = buf_args[i];
                                let (b, io_b) = buf_args[j];
                                if !(io_a || io_b) { continue; }
                                let pa = env.provs.get(&a).copied().unwrap_or(Provenance::ExternMayAlias);
                                let pb = env.provs.get(&b).copied().unwrap_or(Provenance::ExternMayAlias);
                                let same_owned_root = matches!((pa, pb), (Provenance::Owned(r1), Provenance::Owned(r2)) if r1 == r2);
                                if a == b || (same_owned_root && !env.disjoint_pairs.contains(&(a, b))) {
                                    errs.push(Diagnostic::err(
                                        "E_ALIAS_DUPLICATE_INOUT",
                                        format!("aliasing slice root passed alongside inout noalias param of '{}'", callee),
                                        *span,
                                    ));
                                } else {
                                    let either_extern_or_may = matches!(pa, Provenance::ExternMayAlias) || matches!(pb, Provenance::ExternMayAlias);
                                    if either_extern_or_may && !env.disjoint_pairs.contains(&(a, b)) {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_EXTERN_UNCHECKED",
                                            format!("ExternMayAlias slice passed alongside inout noalias param of '{}' without disjoint_check(a, b)", callee),
                                            *span,
                                        ).with_hint("Insert disjoint_check(a, b); before the call."));
                                    }
                                }
                            }
                        }
                    }
                    // Reject passing any stale post-reset arena handle to a call!
                    for &a in args.iter() {
                        if let Some(rn) = env.is_handle_reset(a, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle passed to call '{}' after arena.reset()", rn, callee),
                                *span,
                            ));
                        }
                    }
                    if !*is_extern {
                        if let Some(cid) = callee_id {
                            let (_, reqs) = &tables.fn_contracts[cid];
                            if !reqs.is_empty() {
                                let (c_vars, c_lens) = build_call_contract_maps(cid, args, None, None, tables, &env, false);
                                for req in reqs {
                                    env.dbm_overflow_hit.set(false);
                                    if !check_contract_entailed(req, &c_vars, &c_lens, &env, legacy_prover) {
                                        let ov_note = if env.dbm_overflow_hit.get() {
                                            " (DBM relational graph capacity exceeded)"
                                        } else {
                                            ""
                                        };
                                        errs.push(Diagnostic::err(
                                            "E_PRECONDITION_UNPROVEN",
                                            format!("caller '{}' failed to prove precondition '{}' of '{}'{}", f.name, fmt_contract(req), callee, ov_note),
                                            *span,
                                        ));
                                    }
                                }
                            }
                            let reset_idxs = &tables.fn_resets[cid];
                            for &ri in reset_idxs {
                                if let Some(&arg_v) = args.get(ri) {
                                    let reset_rs = env.region_origins.get(&arg_v).cloned().unwrap_or_default();
                                    for (j, &sib_v) in args.iter().enumerate() {
                                        if j == ri { continue; }
                                        let overlaps = sib_v == arg_v
                                            || env.region_origins.get(&sib_v)
                                                .is_some_and(|srs| srs.intersects(&reset_rs));
                                        if overlaps {
                                            errs.push(Diagnostic::err(
                                                "E_ARENA_USE_AFTER_RESET",
                                                format!("call '{}' resets arena arg #{} which aliases sibling arg #{}", callee, ri, j),
                                                *span,
                                            ));
                                        }
                                    }
                                    if !reset_rs.is_empty() {
                                        if reset_rs.intersects(&env.leased_regions) || env.active_leases.contains(&arg_v) {
                                            errs.push(Diagnostic::err("E_LEASE_RESET", format!("callee '{}' resets leased arena/extent '{}'", callee, regions.first_name(&reset_rs)), *span));
                                        }
                                        if reset_rs.intersects(&env.frozen_regions) {
                                            errs.push(Diagnostic::err("E_ARENA_WRITE_FROZEN", format!("callee '{}' resets frozen arena '{}'", callee, regions.first_name(&reset_rs)), *span));
                                        }
                                        env.invalidate_region_set(&reset_rs, Some(arg_v));
                                    }
                                }
                            }
                            // Wave-22 (`P0-TRAP-05` / `F02` Closure):
                            // 1) Reject passing any already-frozen region into a writable callee param (`MutSlice`/`Table`/`Arena`, NOT `Slice`!).
                            let callee_ptys = &tables.fn_param_tys[cid];
                            for (k, &arg_v) in args.iter().enumerate() {
                                if let Some(pty) = callee_ptys.get(k) {
                                    if is_writable_handle_ty(pty, &tables.struct_layouts) {
                                        if let Some(rn) = env.is_region_frozen(arg_v, &regions) {
                                            errs.push(Diagnostic::err(
                                                "E_ARENA_WRITE_FROZEN",
                                                format!("frozen @{} handle passed to writable parameter #{} of '{}'", rn, k, callee),
                                                *span,
                                            ));
                                        }
                                    }
                                }
                            }
                            // 2) For every `ri ∈ fn_freezes[cid]`, reject overlap between `args[ri]` and ANY sibling writable arg!
                            //    (Immutable `Slice<T>` sibling stays legal!)
                            let freeze_idxs = &tables.fn_freezes[cid];
                            for &ri in freeze_idxs {
                                if let Some(&arg_v) = args.get(ri) {
                                    let freeze_rs = env.region_origins.get(&arg_v).cloned().unwrap_or_default();
                                    for (j, &sib_v) in args.iter().enumerate() {
                                        if j == ri { continue; }
                                        let sib_writable = callee_ptys.get(j)
                                            .is_some_and(|pty| is_writable_handle_ty(pty, &tables.struct_layouts));
                                        if !sib_writable { continue; }
                                        let overlaps = sib_v == arg_v
                                            || env.region_origins.get(&sib_v)
                                                .is_some_and(|srs| srs.intersects(&freeze_rs));
                                        if overlaps {
                                            errs.push(Diagnostic::err(
                                                "E_ARENA_WRITE_FROZEN",
                                                format!("F02: call '{}' freezes arena arg #{} which aliases writable sibling arg #{}", callee, ri, j),
                                                *span,
                                            ));
                                        }
                                    }
                                    if !freeze_rs.is_empty() {
                                        if freeze_rs.intersects(&env.leased_regions) || env.active_leases.contains(&arg_v) {
                                            errs.push(Diagnostic::err("E_LEASE_FREEZE", format!("callee '{}' freezes leased arena '{}'", callee, regions.first_name(&freeze_rs)), *span));
                                        }
                                        env.frozen_regions.union_in_place(&freeze_rs);
                                    }
                                }
                            }
                            let inouts = &tables.fn_inout_flags[cid];
                            for i in 0..args.len() {
                                if !f.vreg_types.get(args[i] as usize).is_some_and(MirType::is_region_mgr) { continue; }
                                for j in (i + 1)..args.len() {
                                    if !f.vreg_types.get(args[j] as usize).is_some_and(MirType::is_region_mgr) { continue; }
                                    let either_inout = inouts.get(i).copied().unwrap_or(false)
                                        || inouts.get(j).copied().unwrap_or(false);
                                    if !either_inout { continue; }
                                    let overlaps = args[i] == args[j]
                                        || match (env.region_origins.get(&args[i]), env.region_origins.get(&args[j])) {
                                            (Some(r1), Some(r2)) => r1.intersects(r2),
                                            _ => false,
                                        };
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_DUPLICATE_INOUT",
                                            format!("aliasing Arena passed to multiple arena params of '{}' with inout exclusivity", callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                            // v0.4 (Issue #2) + v0.11 (#23): Kill caller DBM/interval/nonzero facts for every value-inout arg!
                            let val_inouts = &tables.fn_value_inout_flags[cid];
                            let unchanged = &tables.fn_unchanged_struct_fields[cid];
                            for (i, &arg_v) in args.iter().enumerate() {
                                if val_inouts.get(i).copied().unwrap_or(false) {
                                    let mut saved_fields: Vec<(u32, VReg)> = Vec::new();
                                    let struct_name_opt = match f.vreg_types.get(arg_v as usize) {
                                        Some(MirType::Struct(sn)) => Some(sn.clone()),
                                        _ => None,
                                    };
                                    if let Some(ref sn) = struct_name_opt {
                                        if let Some(layout) = tables.struct_layouts.get(sn) {
                                            for fidx in 0..layout.fields.len() {
                                                if unchanged.contains(&(i, fidx as u32)) {
                                                    if let Some(&old_fv) = env.agg_fields.get(&(arg_v, fidx as u32)) {
                                                        saved_fields.push((fidx as u32, old_fv));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    env.kill_vreg_mode(arg_v, legacy_prover);
                                    if let Some(MirType::Prim(pt)) = f.vreg_types.get(arg_v as usize) {
                                        if let Some((lo, hi)) = prim_bounds(*pt) {
                                            env.insert_interval(arg_v, Interval { lo, hi });
                                        }
                                    } else if let Some(ref sn) = struct_name_opt {
                                        if let Some(layout) = tables.struct_layouts.get(sn) {
                                            for (fidx, (_, fty)) in layout.fields.iter().enumerate() {
                                                let fidx_u = fidx as u32;
                                                if let Some(&(_, old_fv)) = saved_fields.iter().find(|&&(k, _)| k == fidx_u) {
                                                    env.insert_agg_field(arg_v, fidx_u, old_fv);
                                                } else if let Some(&(sf, sfl_opt)) = call_inout_struct_fields.get(&(bi, ii, i, fidx_u)) {
                                                    env.kill_vreg_mode(sf, legacy_prover);
                                                    env.insert_agg_field(arg_v, fidx_u, sf);
                                                    if let MirType::Prim(pt) = fty {
                                                        if let Some((lo, hi)) = prim_bounds(*pt) {
                                                            env.insert_interval(sf, Interval { lo, hi });
                                                        }
                                                    } else if let Some(sfl) = sfl_opt {
                                                        env.kill_vreg_mode(sfl, legacy_prover);
                                                        env.insert_slice_len(sf, sfl);
                                                        env.insert_interval(sfl, Interval::U64_CANON);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        if let Some(inouts) = tables.extern_inout_flags.get(callee) {
                            for i in 0..args.len() {
                                if !matches!(f.vreg_types.get(args[i] as usize), Some(MirType::Arena(_))) { continue; }
                                for j in (i + 1)..args.len() {
                                    if !matches!(f.vreg_types.get(args[j] as usize), Some(MirType::Arena(_))) { continue; }
                                    let either_inout = inouts.get(i).copied().unwrap_or(false)
                                        || inouts.get(j).copied().unwrap_or(false);
                                    if !either_inout { continue; }
                                    let overlaps = args[i] == args[j]
                                        || match (env.region_origins.get(&args[i]), env.region_origins.get(&args[j])) {
                                            (Some(r1), Some(r2)) => r1.intersects(r2),
                                            _ => false,
                                        };
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ALIAS_DUPLICATE_INOUT",
                                            format!("aliasing Arena passed to multiple arena params of extern '{}' with inout exclusivity", callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                        }
                        // v0.10 (S2-ext1): Kill caller DBM/interval/nonzero facts for extern value-inout args too!
                        if let Some(ext_val_io) = tables.extern_value_inout_flags.get(callee) {
                            for (i, &arg_v) in args.iter().enumerate() {
                                if ext_val_io.get(i).copied().unwrap_or(false) {
                                    env.kill_vreg_mode(arg_v, legacy_prover);
                                    if let Some(MirType::Prim(pt)) = f.vreg_types.get(arg_v as usize) {
                                        if let Some((lo, hi)) = prim_bounds(*pt) {
                                            env.insert_interval(arg_v, Interval { lo, hi });
                                        }
                                    }
                                }
                            }
                        }
                        for (ri, &arg_v) in args.iter().enumerate() {
                            if matches!(f.vreg_types.get(arg_v as usize), Some(MirType::Arena(_))) {
                                let reset_rs = env.region_origins.get(&arg_v).cloned().unwrap_or_default();
                                for (j, &sib_v) in args.iter().enumerate() {
                                    if j == ri { continue; }
                                    let overlaps = sib_v == arg_v
                                        || env.region_origins.get(&sib_v)
                                            .is_some_and(|srs| srs.intersects(&reset_rs));
                                    if overlaps {
                                        errs.push(Diagnostic::err(
                                            "E_ARENA_USE_AFTER_RESET",
                                            format!("extern call '{}' may reset arena arg #{} which aliases sibling arg #{}", callee, ri, j),
                                            *span,
                                        ));
                                    }
                                }
                                if !reset_rs.is_empty() {
                                    if reset_rs.intersects(&env.leased_regions) || env.active_leases.contains(&arg_v) {
                                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("extern callee '{}' may reset leased arena '{}'", callee, regions.first_name(&reset_rs)), *span));
                                    }
                                    env.invalidate_region_set(&reset_rs, Some(arg_v));
                                }
                            }
                        }
                    }
                    if let Some(d) = dst {
                        let mut inherited_origins = RegionSet::default();
                        if matches!(
                            f.vreg_types[*d as usize],
                            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_) | MirType::Struct(_) | MirType::Enum(_)
                        ) {
                            for &a in args.iter() {
                                if let Some(os) = env.region_origins.get(&a) {
                                    inherited_origins.union_in_place(os);
                                }
                            }
                        }
                        let mut inherited_prov: Option<Provenance> = None;
                        let mut inherited_disjoint: Vec<VReg> = Vec::new();
                        if !*is_extern {
                            if let Some(cid) = callee_id {
                                match tables.fn_ret_prov[cid] {
                                    RetSliceProv::FreshOrStatic => {
                                        inherited_prov = Some(Provenance::Owned(*d + 2000));
                                    }
                                    RetSliceProv::FromParams(mask) if mask.count_ones() == 1 => {
                                        let pi = mask.trailing_zeros() as usize;
                                        if let Some(&src_arg) = args.get(pi) {
                                            inherited_prov = env.provs.get(&src_arg).copied();
                                            if legacy_prover || (env.get_flag(src_arg) & FLAG_DISJOINT) != 0 {
                                                inherited_disjoint = env.disjoint_pairs.iter()
                                                    .filter(|&&(a, _)| a == src_arg)
                                                    .map(|&(_, b)| b)
                                                    .collect();
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        env.kill_vreg_mode(*d, legacy_prover);
                        if let Some(MirType::Prim(pt)) = f.vreg_types.get(*d as usize) {
                            if let Some((lo, hi)) = prim_bounds(*pt) {
                                env.insert_interval(*d, Interval { lo, hi });
                            }
                        }
                        if *is_extern {
                            if let Some(&pr) = tables.extern_rets.get(callee) {
                                env.insert_prov(*d, pr);
                            }
                        } else if let Some(pr) = inherited_prov {
                            env.insert_prov(*d, pr);
                            for other in inherited_disjoint {
                                if other != *d {
                                    env.insert_disjoint(*d, other);
                                }
                            }
                        }
                        if !inherited_origins.is_empty() {
                            env.set_region_origins(*d, inherited_origins);
                        }
                        if let Some(&ret_lv) = call_ret_lens.get(d) {
                            env.insert_slice_len(*d, ret_lv);
                            env.insert_interval(ret_lv, Interval::U64_CANON);
                        }
                        if let Some(MirType::Struct(ref sn)) = f.vreg_types.get(*d as usize) {
                            if let Some(layout) = tables.struct_layouts.get(sn) {
                                for (fidx, (_, fty)) in layout.fields.iter().enumerate() {
                                    if let Some(&(sf, sfl_opt)) = call_ret_struct_fields.get(&(*d, fidx as u32)) {
                                        env.kill_vreg_mode(sf, legacy_prover);
                                        env.insert_agg_field(*d, fidx as u32, sf);
                                        if let MirType::Prim(pt) = fty {
                                            if let Some((lo, hi)) = prim_bounds(*pt) {
                                                env.insert_interval(sf, Interval { lo, hi });
                                            }
                                        } else if let Some(sfl) = sfl_opt {
                                            env.kill_vreg_mode(sfl, legacy_prover);
                                            env.insert_slice_len(sf, sfl);
                                            env.insert_interval(sfl, Interval::U64_CANON);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // v0.9 (#16) + Wave-21 (#56): Inject verified callee `ensures(...)` to fixpoint into caller `ProofEnv`!
                    if !*is_extern {
                        if let Some(cid) = callee_id {
                            if !tables.fn_ensures[cid].is_empty() {
                                let ret_lv = dst.and_then(|d| call_ret_lens.get(&d).copied());
                                let (e_vars, e_lens) = build_call_contract_maps(cid, args, *dst, ret_lv, tables, &env, true);
                                ingest_contracts_fixpoint(&tables.fn_ensures[cid], &e_vars, &e_lens, &mut env);
                            }
                        }
                    }
                }
                _ => {
                    transfer_single_inst_non_diag(inst, &f.vreg_types, &mut regions, legacy_prover, &mut env);
                }
            }
            if !legacy_prover && prune_here && env.diffs.len() >= 24 {
                let la = block_live_after.get_or_insert_with(|| compute_block_live_after(&f.blocks[bi], &live_out[bi]));
                env.prune_dead_dbm_nodes(&la[ii], &keep_roots);
            }
        }
        if !legacy_prover && !env.diffs.is_empty() {
            let mut end_live = live_out[bi].clone();
            let mut term_uses = Vec::with_capacity(2);
            collect_term_uses(&f.blocks[bi].term, &mut term_uses);
            for u in term_uses { end_live.insert(u); }
            env.prune_dead_dbm_nodes(&end_live, &keep_roots);
        }

        // F02 + R3-1 + P0-6: Check balanced lease stack, return values, AND `ensures(...)` postconditions on ALL returns!
        if let MirTerm::Return(ret_opt) = f.blocks[bi].term {
            if !env.lease_stack.is_empty() {
                errs.push(Diagnostic::err(
                    "E_LEASE_LEAK_ON_RETURN",
                    format!("function '{}' returns with {} unclosed lease(s) still active", f.name, env.lease_stack.len()),
                    f.span,
                ));
            }
            if let Some(rv) = ret_opt {
                if let Some(rn) = env.is_handle_reset(rv, &regions) {
                    errs.push(Diagnostic::err(
                        "E_ARENA_USE_AFTER_RESET",
                        format!("cannot return stale @{} handle after arena.reset()", rn),
                        f.span,
                    ));
                }
                if let Some(origins) = env.region_origins.get(&rv) {
                    if origins.intersects(&local_arenas) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_ESCAPE",
                            format!("cannot return value tagged @{} from locally created arena", regions.first_name(origins)),
                            f.span,
                        ).with_hint("Pass arena: inout Arena from caller and annotate return type @arena."));
                    }
                }
            }
            if !f.ensures.is_empty() {
                // v0.11 (#23 + #42): Bind `inout` parameters & struct fields to their FINAL post-state VRegs
                // (from `InoutWriteBack`, NOT stale entry fields!), AND bind returned struct `result.<field>`!
                let mut e_vars = name_to_vreg.clone();
                let mut e_lens = name_to_len.clone();
                for p in &f.params {
                    if p.is_inout {
                        e_vars.remove(&p.name);
                        e_lens.remove(&p.name);
                        let final_v = env.inout_final.get(&p.vreg).copied().unwrap_or(p.vreg);
                        e_vars.insert(p.name.clone(), final_v);
                        if let Some(&lv) = env.slice_lens.get(&final_v) {
                            e_lens.insert(p.name.clone(), lv);
                        } else if let Some(lv) = p.len_vreg {
                            e_lens.insert(p.name.clone(), lv);
                        }
                        if let MirType::Struct(ref sn) = p.ty {
                            if let Some(layout) = tables.struct_layouts.get(sn) {
                                for (fidx, (fname, _)) in layout.fields.iter().enumerate() {
                                    let key = format!("{}.{}", p.name, fname);
                                    e_vars.remove(&key);
                                    e_lens.remove(&key);
                                    if let Some(&fvr) = env.agg_fields.get(&(final_v, fidx as u32)) {
                                        e_vars.insert(key.clone(), fvr);
                                        if let Some(&flv) = env.slice_lens.get(&fvr) {
                                            e_lens.insert(key, flv);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(rv) = ret_opt {
                    e_vars.insert("result".into(), rv);
                    e_vars.insert("ret".into(), rv);
                    if let Some(&lv) = env.slice_lens.get(&rv) {
                        e_lens.insert("result".into(), lv);
                        e_lens.insert("ret".into(), lv);
                    }
                    if let MirType::Struct(ref sn) = f.ret_ty {
                        if let Some(layout) = tables.struct_layouts.get(sn) {
                            for (fidx, (fname, _)) in layout.fields.iter().enumerate() {
                                if let Some(&fvr) = env.agg_fields.get(&(rv, fidx as u32)) {
                                    let k1 = format!("result.{}", fname);
                                    let k2 = format!("ret.{}", fname);
                                    e_vars.insert(k1.clone(), fvr);
                                    e_vars.insert(k2.clone(), fvr);
                                    if let Some(&flv) = env.slice_lens.get(&fvr) {
                                        e_lens.insert(k1, flv);
                                        e_lens.insert(k2, flv);
                                    }
                                }
                            }
                        }
                    }
                }
                for ens in &f.ensures {
                    if !is_contract_supported(ens, &sig_vars, &sig_lens) {
                        errs.push(Diagnostic::err(
                            "E_CONTRACT_UNSUPPORTED",
                            format!("unsupported ensures contract '{}' in function '{}'", fmt_contract(ens), f.name),
                            f.span,
                        ));
                    } else {
                        env.dbm_overflow_hit.set(false);
                        if !check_contract_entailed(ens, &e_vars, &e_lens, &env, legacy_prover) {
                            let ov_note = if env.dbm_overflow_hit.get() {
                                " (DBM 128-node relational graph capacity exceeded)"
                            } else {
                                ""
                            };
                            errs.push(Diagnostic::err(
                                "E_POSTCONDITION_UNPROVEN",
                                format!("function '{}' failed to prove postcondition '{}' at return{}", f.name, fmt_contract(ens), ov_note),
                                f.span,
                            ));
                        }
                    }
                }
            }
        }
    }
}

fn apply_subslice_transfer(
    env: &mut ProofEnv,
    dst: VReg,
    len_dst: VReg,
    base: VReg,
    lo: VReg,
    hi: VReg,
    elem: PrimType,
    legacy_prover: bool,
) -> (bool, bool, Provenance) {
    let root_prov = env.provs.get(&base).copied().unwrap_or(Provenance::ExternMayAlias);
    let base_origins = env.region_origins.get(&base).cloned();
    let base_stale = env.stale_handles.contains(&base);
    let base_aligned = env.base_aligned64.contains(&base);
    let base_disjoint: Vec<VReg> = if legacy_prover || (env.get_flag(base) & FLAG_DISJOINT) != 0 {
        env.disjoint_pairs.iter()
            .filter(|&&(a, _)| a == base)
            .map(|&(_, b)| b)
            .collect()
    } else {
        Vec::new()
    };
    let parent_len = env.slice_lens.get(&base).copied();
    let lo_iv = env.intervals.get(&lo).copied().unwrap_or(Interval::TOP);
    let raw_hi_iv = env.intervals.get(&hi).copied().unwrap_or(Interval::TOP);
    // v0.9 (#20): When `hi` equals (or is >=) `parent_len` (open-ended tail `s[6..]`),
    // consult `parent_len`'s lower bound so constant-start tail sub-slices prove statically!
    let mut hi_iv = raw_hi_iv;
    if let Some(pl) = parent_len {
        if env.proves_diff_mode(pl, hi, 0, legacy_prover) {
            if let Some(piv) = env.intervals.get(&pl) {
                hi_iv.lo = hi_iv.lo.max(piv.lo);
            }
        }
        if env.proves_diff_mode(hi, pl, 0, legacy_prover) {
            if let Some(piv) = env.intervals.get(&pl) {
                hi_iv.hi = hi_iv.hi.min(piv.hi);
            }
        }
    }
    let lo_stride = env.iv_stride.get(&lo).copied();

    let eb = elem.byte_size().max(1) as i128;
    let lo_nonneg = lo_iv.lo >= 0;
    let lo_le_hi = env.proves_diff_mode(lo, hi, 0, legacy_prover) || (lo_iv.hi <= hi_iv.lo);
    let hi_le_parent = parent_len.is_some_and(|pl| {
        env.proves_diff_mode(hi, pl, 0, legacy_prover)
            || env.intervals.get(&pl).is_some_and(|piv| hi_iv.hi <= piv.lo)
    }) || env.slice_len_intervals.get(&base).is_some_and(|piv| hi_iv.hi <= piv.lo);
    let no_wrap = hi_le_parent || (lo_iv.hi <= (u64::MAX as i128) / eb);
    let proven_ok = lo_nonneg && lo_le_hi && hi_le_parent && no_wrap;

    let aligned_ok = base_aligned && (
        (lo_iv.lo == lo_iv.hi && lo_iv.lo >= 0 && (lo_iv.lo * eb) % 64 == 0)
        || lo_stride.is_some_and(|(st, step)| st >= 0 && (st * eb) % 64 == 0 && (step * eb) % 64 == 0)
    );

    env.kill_vreg_mode(dst, legacy_prover);
    env.kill_vreg_mode(len_dst, legacy_prover);
    // F-01: SubSlice inherits EXACT root provenance (NEVER mints fresh Owned ID!)
    env.insert_prov(dst, root_prov);
    if let Some(os) = base_origins {
        env.set_region_origins(dst, os);
    }
    if base_stale {
        env.insert_stale(dst);
    }
    if aligned_ok {
        env.insert_aligned64(dst);
    }
    for other in base_disjoint {
        env.insert_disjoint(dst, other);
    }

    // Exact view length `len_dst = hi - lo` (v0.10 P3 + v0.11 #29: also consult `parent_len` when `hi >= parent_len`!)
    env.insert_slice_len(dst, len_dst);
    let mut sub_lo = lo_iv.hi.checked_neg().and_then(|nl| hi_iv.lo.checked_add(nl)).unwrap_or(0).max(0);
    if let Some(&d_lh) = env.diffs.get(&(lo, hi)) {
        if d_lh <= 0 {
            if let Some(min_len) = d_lh.checked_neg() {
                sub_lo = sub_lo.max(min_len);
            }
        }
    }
    if let Some(pl) = parent_len {
        if env.proves_diff_mode(pl, hi, 0, legacy_prover) {
            if let Some(&d_lp) = env.diffs.get(&(lo, pl)) {
                if d_lp <= 0 {
                    if let Some(min_len) = d_lp.checked_neg() {
                        sub_lo = sub_lo.max(min_len);
                    }
                }
            }
        }
    }
    let mut sub_hi = lo_iv.lo.checked_neg().and_then(|nl| hi_iv.hi.checked_add(nl))
        .unwrap_or(MAX_CANONICAL_LEN as i128)
        .clamp(sub_lo, MAX_CANONICAL_LEN as i128);
    if let Some(&d_hl) = env.diffs.get(&(hi, lo)) {
        if d_hl >= 0 {
            sub_hi = sub_hi.min(d_hl).max(sub_lo);
        }
    }
    env.insert_interval(len_dst, Interval { lo: sub_lo, hi: sub_hi });
    if sub_lo > 0 { env.insert_nonzero(len_dst); }
    env.set_diff(len_dst, hi, 0);
    if lo_iv.lo == lo_iv.hi && lo_iv.lo >= 0 {
        env.set_diff(len_dst, hi, -lo_iv.lo);
        env.set_diff(hi, len_dst, lo_iv.lo);
    }
    if let Some(pl) = parent_len {
        env.set_diff(len_dst, pl, 0);
    }
    // v0.11 (#29 comment): Preserve length ordering between two sub-slices cut at the same runtime offset `lo`!
    let existing_subs: Vec<(VReg, VReg, VReg)> = env.subslice_defs.iter()
        .filter(|&(&olv, _)| olv != len_dst)
        .map(|(&olv, &(olo, ohi))| (olv, olo, ohi))
        .collect();
    for (olv, olo, ohi) in existing_subs {
        let same_lo = olo == lo
            || (env.proves_diff_mode(lo, olo, 0, legacy_prover) && env.proves_diff_mode(olo, lo, 0, legacy_prover));
        if same_lo {
            if env.proves_diff_mode(hi, ohi, 0, legacy_prover) {
                env.set_diff(len_dst, olv, 0);
            }
            if env.proves_diff_mode(ohi, hi, 0, legacy_prover) {
                env.set_diff(olv, len_dst, 0);
            }
        }
    }
    env.insert_subslice_def(len_dst, lo, hi);
    (proven_ok, aligned_ok, root_prov)
}

fn transfer_block_readonly(
    bi: usize,
    bb: &MirBlock,
    vreg_types: &[MirType],
    tables: &InterprocTables,
    call_ret_lens: &FastMap<VReg, VReg>,
    call_ret_struct_fields: &FastMap<(VReg, u32), (VReg, Option<VReg>)>,
    call_inout_struct_fields: &FastMap<(usize, usize, usize, u32), (VReg, Option<VReg>)>,
    live_out_bi: &FastSet<VReg>,
    keep_roots: &FastSet<VReg>,
    regions: &mut RegionInterner,
    legacy_prover: bool,
    env: &mut ProofEnv,
) {
    let mut block_live_after: Option<Vec<FastSet<VReg>>> = None;
    for (ii, inst) in bb.insts.iter().enumerate() {
        let prune_here = matches!(
            inst,
            MirInst::Call { .. } | MirInst::AggregateGet { .. } | MirInst::Copy { .. } | MirInst::Binary { .. }
        );
        match inst {
            MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
                apply_binary_transfer(env, *dst, *op, *lhs, *rhs, *ty, legacy_prover);
            }
            MirInst::Load { dst, elem, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                if let Some((plo, phi)) = prim_bounds(*elem) {
                    env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                }
            }
            MirInst::SimdLoad { dst, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
            }
            MirInst::ByteLoadLe { dst, width, .. } | MirInst::ByteLoadBe { dst, width, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                let hi = match *width {
                    2 => 65535i128,
                    4 => u32::MAX as i128,
                    _ => u64::MAX as i128,
                };
                env.insert_interval(*dst, Interval { lo: 0, hi });
            }
            MirInst::ByteStoreLe { .. } | MirInst::ByteStoreBe { .. } => {}
            MirInst::MemCopy { dst, .. }
            | MirInst::Sha256Compress { dst, .. }
            | MirInst::ChaCha20Xor { dst, .. }
            | MirInst::Poly1305Blocks { dst, .. }
            | MirInst::AeadChaCha20Poly1305 { dst, .. }
            | MirInst::AesEnc { dst, .. }
            | MirInst::AesEncLast { dst, .. }
            | MirInst::AesKeyGen { dst, .. }
            | MirInst::VaesEnc4 { dst, .. }
            | MirInst::GhashMul { dst, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
            }
            MirInst::Crc32Slice { dst, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                env.insert_interval(*dst, Interval { lo: 0, hi: u32::MAX as i128 });
            }
            MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, .. } => {
                apply_subslice_transfer(env, *dst, *len_dst, *base, *lo, *hi, *elem, legacy_prover);
            }
            MirInst::OsCall { dst, .. } | MirInst::Atomic { dst, .. } => {
                if let Some(d) = dst {
                    env.kill_vreg_mode(*d, legacy_prover);
                    if let Some(MirType::Prim(pt)) = vreg_types.get(*d as usize) {
                        if let Some((lo, hi)) = prim_bounds(*pt) {
                            env.insert_interval(*d, Interval { lo, hi });
                        }
                    }
                }
            }
            MirInst::AggregateMake { dst, fields, .. } => {
                let mut merged = RegionSet::default();
                let flist: Vec<VReg> = fields.clone();
                for &fv in fields {
                    if let Some(os) = env.region_origins.get(&fv) {
                        merged.union_in_place(os);
                    }
                }
                env.kill_vreg_mode(*dst, legacy_prover);
                for (idx, fv) in flist.into_iter().enumerate() {
                    env.insert_agg_field(*dst, idx as u32, fv);
                }
                if !merged.is_empty() {
                    env.set_region_origins(*dst, merged);
                }
            }
            MirInst::ArenaReset { arena, region_name, .. } | MirInst::ArenaDestroy { arena, region_name, .. } => {
                let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                let rn_set = regions.intern(region_name);
                targets.union_in_place(&rn_set);
                env.invalidate_region_set(&targets, Some(*arena));
            }
            MirInst::ArenaFreeze { arena, region_name, .. } => {
                let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                let rn_set = regions.intern(region_name);
                targets.union_in_place(&rn_set);
                env.frozen_regions.union_in_place(&targets);
            }
            MirInst::ExtentPoolDestroy { pool, region_name, .. } => {
                let mut targets = env.region_origins.get(pool).cloned().unwrap_or_default();
                let rn_set = regions.intern(region_name);
                targets.union_in_place(&rn_set);
                env.invalidate_region_set(&targets, Some(*pool));
            }
            MirInst::ExtentUnmap { dst, pool, region_name, .. } => {
                let mut targets = env.region_origins.get(pool).cloned().unwrap_or_default();
                let rn_set = regions.intern(region_name);
                targets.union_in_place(&rn_set);
                env.invalidate_region_set(&targets, Some(*pool));
                env.kill_vreg_mode(*dst, legacy_prover);
                env.insert_interval(*dst, Interval { lo: i64::MIN as i128, hi: 0 });
            }
            MirInst::ExtentMapRo { dst, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                env.insert_interval(*dst, Interval { lo: i64::MIN as i128, hi: 0 });
            }
            MirInst::ArrayInit { dst, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
            }
            MirInst::ArrayLoad { dst, elem, .. } | MirInst::TableArrayLoad { dst, elem, .. } => {
                env.kill_vreg_mode(*dst, legacy_prover);
                if let Some((plo, phi)) = prim_bounds(*elem) {
                    env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                }
            }
            MirInst::ArrayStore { .. } | MirInst::TableArrayStore { .. } => {}
            MirInst::LeaseEnter { targets, .. } => {
                for &t in targets {
                    env.lease_stack.push(t);
                    env.active_leases.insert(t);
                    if let Some(rs) = env.region_origins.get(&t).cloned() {
                        env.leased_regions.union_in_place(&rs);
                    }
                }
            }
            MirInst::LeaseExit { targets, .. } => {
                for &t in targets.iter().rev() {
                    if env.lease_stack.last() == Some(&t) {
                        env.lease_stack.pop();
                        if !env.lease_stack.contains(&t) {
                            env.active_leases.remove(&t);
                        }
                        env.leased_regions.clear();
                        for &lt in &env.lease_stack {
                            if let Some(rs) = env.region_origins.get(&lt) {
                                env.leased_regions.union_in_place(rs);
                            }
                        }
                    }
                }
            }
            MirInst::InoutWriteBack { param, val, .. } => {
                env.inout_final.insert(*param, *val);
                env.mark_flag(*param, FLAG_OTHER);
                env.mark_flag(*val, FLAG_OTHER);
            }
            MirInst::Call { dst, callee, args, is_extern, .. } => {
                if !*is_extern {
                    if let Some(&cid) = tables.fn_id_map.get(callee) {
                        for &ri in &tables.fn_resets[cid] {
                            if let Some(&arg_v) = args.get(ri) {
                                if let Some(rs) = env.region_origins.get(&arg_v).cloned() {
                                    env.invalidate_region_set(&rs, Some(arg_v));
                                }
                            }
                        }
                        for &ri in &tables.fn_freezes[cid] {
                            if let Some(&arg_v) = args.get(ri) {
                                if let Some(rs) = env.region_origins.get(&arg_v).cloned() {
                                    env.frozen_regions.union_in_place(&rs);
                                }
                            }
                        }
                        let val_inouts = &tables.fn_value_inout_flags[cid];
                        let unchanged = &tables.fn_unchanged_struct_fields[cid];
                        for (i, &arg_v) in args.iter().enumerate() {
                            if val_inouts.get(i).copied().unwrap_or(false) {
                                let mut saved_fields: Vec<(u32, VReg)> = Vec::new();
                                let struct_name_opt = match vreg_types.get(arg_v as usize) {
                                    Some(MirType::Struct(sn)) => Some(sn.clone()),
                                    _ => None,
                                };
                                if let Some(ref sn) = struct_name_opt {
                                    if let Some(layout) = tables.struct_layouts.get(sn) {
                                        for fidx in 0..layout.fields.len() {
                                            if unchanged.contains(&(i, fidx as u32)) {
                                                if let Some(&old_fv) = env.agg_fields.get(&(arg_v, fidx as u32)) {
                                                    saved_fields.push((fidx as u32, old_fv));
                                                }
                                            }
                                        }
                                    }
                                }
                                env.kill_vreg_mode(arg_v, legacy_prover);
                                if let Some(MirType::Prim(pt)) = vreg_types.get(arg_v as usize) {
                                    if let Some((lo, hi)) = prim_bounds(*pt) {
                                        env.insert_interval(arg_v, Interval { lo, hi });
                                    }
                                } else if let Some(ref sn) = struct_name_opt {
                                    if let Some(layout) = tables.struct_layouts.get(sn) {
                                        for (fidx, (_, fty)) in layout.fields.iter().enumerate() {
                                            let fidx_u = fidx as u32;
                                            if let Some(&(_, old_fv)) = saved_fields.iter().find(|&&(k, _)| k == fidx_u) {
                                                env.insert_agg_field(arg_v, fidx_u, old_fv);
                                            } else if let Some(&(sf, sfl_opt)) = call_inout_struct_fields.get(&(bi, ii, i, fidx_u)) {
                                                env.kill_vreg_mode(sf, legacy_prover);
                                                env.insert_agg_field(arg_v, fidx_u, sf);
                                                if let MirType::Prim(pt) = fty {
                                                    if let Some((lo, hi)) = prim_bounds(*pt) {
                                                        env.insert_interval(sf, Interval { lo, hi });
                                                    }
                                                } else if let Some(sfl) = sfl_opt {
                                                    env.kill_vreg_mode(sfl, legacy_prover);
                                                    env.insert_slice_len(sf, sfl);
                                                    env.insert_interval(sfl, Interval::U64_CANON);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else {
                    if let Some(ext_val_io) = tables.extern_value_inout_flags.get(callee) {
                        for (i, &arg_v) in args.iter().enumerate() {
                            if ext_val_io.get(i).copied().unwrap_or(false) {
                                env.kill_vreg_mode(arg_v, legacy_prover);
                                if let Some(MirType::Prim(pt)) = vreg_types.get(arg_v as usize) {
                                    if let Some((lo, hi)) = prim_bounds(*pt) {
                                        env.insert_interval(arg_v, Interval { lo, hi });
                                    }
                                }
                            }
                        }
                    }
                    for &arg_v in args {
                        if matches!(vreg_types.get(arg_v as usize), Some(MirType::Arena(_))) {
                            if let Some(rs) = env.region_origins.get(&arg_v).cloned() {
                                env.invalidate_region_set(&rs, Some(arg_v));
                            }
                        }
                    }
                }
                if let Some(d) = dst {
                    let mut inherited_origins = RegionSet::default();
                    if matches!(
                        vreg_types[*d as usize],
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } | MirType::Arena(_) | MirType::Struct(_) | MirType::Enum(_)
                    ) {
                        for &a in args {
                            if let Some(os) = env.region_origins.get(&a) {
                                inherited_origins.union_in_place(os);
                            }
                        }
                    }
                    let mut inherited_prov: Option<Provenance> = None;
                    let mut inherited_disjoint: Vec<VReg> = Vec::new();
                    if !*is_extern {
                        if let Some(&cid) = tables.fn_id_map.get(callee) {
                            match tables.fn_ret_prov[cid] {
                                RetSliceProv::FreshOrStatic => {
                                    inherited_prov = Some(Provenance::Owned(*d + 2000));
                                }
                                RetSliceProv::FromParams(mask) if mask.count_ones() == 1 => {
                                    let pi = mask.trailing_zeros() as usize;
                                    if let Some(&src_arg) = args.get(pi) {
                                        inherited_prov = env.provs.get(&src_arg).copied();
                                        if legacy_prover || (env.get_flag(src_arg) & FLAG_DISJOINT) != 0 {
                                            inherited_disjoint = env.disjoint_pairs.iter()
                                                .filter(|&&(a, _)| a == src_arg)
                                                .map(|&(_, b)| b)
                                                .collect();
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    env.kill_vreg_mode(*d, legacy_prover);
                    if let Some(MirType::Prim(pt)) = vreg_types.get(*d as usize) {
                        if let Some((lo, hi)) = prim_bounds(*pt) {
                            env.insert_interval(*d, Interval { lo, hi });
                        }
                    }
                    if *is_extern {
                        if let Some(&pr) = tables.extern_rets.get(callee) {
                            env.insert_prov(*d, pr);
                        }
                    } else if let Some(pr) = inherited_prov {
                        env.insert_prov(*d, pr);
                        for other in inherited_disjoint {
                            if other != *d {
                                env.insert_disjoint(*d, other);
                            }
                        }
                    }
                    if !inherited_origins.is_empty() {
                        env.set_region_origins(*d, inherited_origins);
                    }
                    if let Some(&ret_lv) = call_ret_lens.get(d) {
                        env.insert_slice_len(*d, ret_lv);
                        env.insert_interval(ret_lv, Interval::U64_CANON);
                    }
                    if let Some(MirType::Struct(ref sn)) = vreg_types.get(*d as usize) {
                        if let Some(layout) = tables.struct_layouts.get(sn) {
                            for (fidx, (_, fty)) in layout.fields.iter().enumerate() {
                                if let Some(&(sf, sfl_opt)) = call_ret_struct_fields.get(&(*d, fidx as u32)) {
                                    env.kill_vreg_mode(sf, legacy_prover);
                                    env.insert_agg_field(*d, fidx as u32, sf);
                                    if let MirType::Prim(pt) = fty {
                                        if let Some((lo, hi)) = prim_bounds(*pt) {
                                            env.insert_interval(sf, Interval { lo, hi });
                                        }
                                    } else if let Some(sfl) = sfl_opt {
                                        env.kill_vreg_mode(sfl, legacy_prover);
                                        env.insert_slice_len(sf, sfl);
                                        env.insert_interval(sfl, Interval::U64_CANON);
                                    }
                                }
                            }
                        }
                    }
                }
                if !*is_extern {
                    if let Some(&cid) = tables.fn_id_map.get(callee) {
                        if !tables.fn_ensures[cid].is_empty() {
                            let ret_lv = dst.and_then(|d| call_ret_lens.get(&d).copied());
                            let (e_vars, e_lens) = build_call_contract_maps(cid, args, *dst, ret_lv, tables, env, true);
                            ingest_contracts_fixpoint(&tables.fn_ensures[cid], &e_vars, &e_lens, env);
                        }
                    }
                }
            }
            other => transfer_single_inst_non_diag(other, vreg_types, regions, legacy_prover, env),
        }
        if !legacy_prover && prune_here && env.diffs.len() >= 24 {
            let la = block_live_after.get_or_insert_with(|| compute_block_live_after(bb, live_out_bi));
            env.prune_dead_dbm_nodes(&la[ii], keep_roots);
        }
    }
    if !legacy_prover && !env.diffs.is_empty() {
        let mut end_live = live_out_bi.clone();
        let mut term_uses = Vec::with_capacity(2);
        collect_term_uses(&bb.term, &mut term_uses);
        for u in term_uses { end_live.insert(u); }
        env.prune_dead_dbm_nodes(&end_live, keep_roots);
    }
}

fn transfer_single_inst_non_diag(
    inst: &MirInst,
    vreg_types: &[MirType],
    regions: &mut RegionInterner,
    legacy_prover: bool,
    env: &mut ProofEnv,
) {
    match inst {
        MirInst::ConstInt { dst, val, ty } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            let v = match ty {
                PrimType::U8 => (*val & 0xFF) as i128,
                PrimType::U32 => (*val & 0xFFFF_FFFF) as i128,
                PrimType::I32 => (*val as i32) as i128,
                PrimType::I64 => (*val as i64) as i128,
                _ => *val as i128,
            };
            env.insert_interval(*dst, Interval::exact(v));
            if v != 0 { env.insert_nonzero(*dst); }
        }
        MirInst::ConstBool { dst, val } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            let iv = Interval::exact(if *val { 1 } else { 0 });
            env.insert_interval(*dst, iv);
            if *val { env.insert_nonzero(*dst); }
        }
        MirInst::Unary { dst, op: UnaryOp::Not, src, .. } => {
            let src_cmp = env.cmp_defs.get(src).copied();
            let src_iv = env.intervals.get(src).copied();
            env.kill_vreg_mode(*dst, legacy_prover);
            if let Some(cd) = src_cmp {
                // Wave-26 (`#58`): NEVER invert float `CmpDef` under `!` because `!(x >= 0.0)` includes `NaN`!
                if !cd.is_float && cd.lhs != *dst && cd.rhs != *dst {
                    let inv_op = match cd.op {
                        BinOp::Lt => BinOp::Ge,
                        BinOp::Le => BinOp::Gt,
                        BinOp::Gt => BinOp::Le,
                        BinOp::Ge => BinOp::Lt,
                        BinOp::Eq => BinOp::Ne,
                        BinOp::Ne => BinOp::Eq,
                        other => other,
                    };
                    env.insert_cmp_def(*dst, CmpDef { op: inv_op, lhs: cd.lhs, rhs: cd.rhs, is_float: false });
                }
            }
            if let Some(siv) = src_iv {
                if siv.lo == siv.hi {
                    let nv = if siv.lo == 0 { 1 } else { 0 };
                    env.insert_interval(*dst, Interval::exact(nv));
                    if nv != 0 { env.insert_nonzero(*dst); }
                }
            }
        }
        MirInst::Unary { dst, op: UnaryOp::Neg, src, ty, .. } => {
            let src_iv = env.intervals.get(src).copied();
            let src_fp = env.fp_intervals.get(src).copied();
            env.kill_vreg_mode(*dst, legacy_prover);
            if ty.is_float() {
                let fp = src_fp.unwrap_or_else(|| FpInterval::top(*ty == PrimType::F32)).neg();
                env.insert_fp_interval(*dst, fp);
            } else if let Some((plo, phi)) = prim_bounds(*ty) {
                if let Some(siv) = src_iv {
                    let nlo = siv.hi.checked_neg().unwrap_or(Interval::TOP.lo);
                    let nhi = siv.lo.checked_neg().unwrap_or(Interval::TOP.hi);
                    if (!ty.is_signed() || siv.lo > plo) && nlo >= plo && nhi <= phi {
                        env.insert_interval(*dst, Interval { lo: nlo, hi: nhi });
                        if nlo > 0 || nhi < 0 { env.insert_nonzero(*dst); }
                        return;
                    }
                }
                env.insert_interval(*dst, Interval { lo: plo, hi: phi });
            }
        }
        MirInst::BitCtz64 { dst, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_interval(*dst, Interval { lo: 0, hi: 64 });
        }
        MirInst::BitCast { dst, to, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            if let Some((plo, phi)) = prim_bounds(*to) {
                env.insert_interval(*dst, Interval { lo: plo, hi: phi });
            }
        }
        MirInst::SimdEqMaskU8 { dst, .. } | MirInst::CpuCaps { dst } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_interval(*dst, Interval { lo: 0, hi: u64::MAX as i128 });
        }
        MirInst::Prefetch { .. } => {}
        MirInst::ConstFloat { dst, ty, bits } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_fp_interval(*dst, FpInterval::exact_bits(*ty, *bits));
        }
        MirInst::Unary { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. } | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
        }
        MirInst::Cast { dst, src, from, to, .. } => {
            let src_iv = env.intervals.get(src).copied();
            let src_fp = env.fp_intervals.get(src).copied();
            // v0.11 (#27): Reuse prior identical cast `(src, to) -> prev_dst` so repeated casts stay linked!
            let prev_cast = env.cast_defs.get(&(*src, *to)).copied().filter(|&p| p != *dst);
            let prev_iv = prev_cast.and_then(|p| env.intervals.get(&p).copied());
            let prev_nz = prev_cast.is_some_and(|p| env.nonzero.contains(&p));
            env.kill_vreg_mode(*dst, legacy_prover);
            if to.is_float() {
                let dst_f32 = *to == PrimType::F32;
                let res_fp = if from.is_int() {
                    if let Some(siv) = src_iv {
                        if siv.lo <= siv.hi {
                            if dst_f32 {
                                let lo = (siv.lo as f32) as f64;
                                let hi = (siv.hi as f32) as f64;
                                FpInterval { lo: if lo == 0.0 { 0.0 } else { lo }, hi: if hi == 0.0 { 0.0 } else { hi }, can_be_nan: false, can_be_neg_zero: false, is_f32: true }
                            } else {
                                // Exact for `|x| <= 2^53` (incl. `uniform01`: `[0, 2^53 - 1]` -> `[0.0, 9007199254740991.0]`)
                                // and monotone IEEE-754 roundTiesToEven for all i64/u64 endpoints!
                                let lo = siv.lo as f64;
                                let hi = siv.hi as f64;
                                FpInterval { lo: if lo == 0.0 { 0.0 } else { lo }, hi: if hi == 0.0 { 0.0 } else { hi }, can_be_nan: false, can_be_neg_zero: false, is_f32: false }
                            }
                        } else {
                            FpInterval::top(dst_f32)
                        }
                    } else {
                        FpInterval::top(dst_f32)
                    }
                } else if from.is_float() {
                    let sf = src_fp.unwrap_or_else(|| FpInterval::top(*from == PrimType::F32));
                    if !sf.has_non_nan_range() {
                        FpInterval { is_f32: dst_f32, ..sf }
                    } else if dst_f32 {
                        let lo = (sf.lo as f32) as f64;
                        let hi = (sf.hi as f32) as f64;
                        FpInterval { lo: if lo == 0.0 { 0.0 } else { lo }, hi: if hi == 0.0 { 0.0 } else { hi }, can_be_nan: sf.can_be_nan, can_be_neg_zero: sf.can_be_neg_zero || (sf.lo < 0.0 && lo == 0.0), is_f32: true }
                    } else {
                        FpInterval { is_f32: false, ..sf }
                    }
                } else {
                    FpInterval::top(dst_f32)
                };
                env.insert_fp_interval(*dst, res_fp);
            } else if to.is_int() {
                if let Some((plo, phi)) = prim_bounds(*to) {
                    let mut final_iv = Interval { lo: plo, hi: phi };
                    let mut value_preserving = false;
                    if from.is_int() {
                        if let Some(siv) = src_iv {
                            if siv.lo >= plo && siv.hi <= phi {
                                final_iv = siv;
                                value_preserving = true;
                            }
                        }
                    }
                    if let Some(piv) = prev_iv {
                        let ilo = final_iv.lo.max(piv.lo);
                        let ihi = final_iv.hi.min(piv.hi);
                        if ilo <= ihi {
                            final_iv = Interval { lo: ilo, hi: ihi };
                        }
                    }
                    env.insert_interval(*dst, final_iv);
                    if final_iv.lo > 0 || final_iv.hi < 0 || prev_nz {
                        env.insert_nonzero(*dst);
                    }
                    if value_preserving && *src != *dst {
                        env.set_diff(*dst, *src, 0);
                        env.set_diff(*src, *dst, 0);
                    }
                    if let Some(p) = prev_cast {
                        env.set_diff(*dst, p, 0);
                        env.set_diff(p, *dst, 0);
                    }
                }
            }
            if *src != *dst {
                env.insert_cast_def(*src, *to, *dst);
            }
        }
        MirInst::BitRot { dst, is_u64, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            let hi = if *is_u64 { u64::MAX as i128 } else { u32::MAX as i128 };
            env.insert_interval(*dst, Interval { lo: 0, hi });
        }
        MirInst::MulHiU64 { dst, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_interval(*dst, Interval { lo: 0, hi: u64::MAX as i128 });
        }
        MirInst::Copy { dst, src, ty } => {
            if *dst == *src { return; }
            let iv = env.intervals.get(src).copied();
            let nz = env.nonzero.contains(src);
            let lv = env.slice_lens.get(src).copied();
            let sli = env.slice_len_intervals.get(src).copied();
            let ro = env.region_origins.get(src).cloned();
            let stale = env.stale_handles.contains(src);
            let pr = env.provs.get(src).copied();
            let al = env.base_aligned64.contains(src);
            let st = env.iv_stride.get(src).copied();
            let fp_iv = env.fp_intervals.get(src).copied();
            let fp_le_out: Vec<(VReg, bool)> = env.fp_le.iter()
                .filter(|&&(a, b, _)| a == *src && b != *dst)
                .map(|&(_, b, s)| (b, s))
                .collect();
            let fp_le_in: Vec<(VReg, bool)> = env.fp_le.iter()
                .filter(|&&(a, b, _)| b == *src && a != *dst)
                .map(|&(a, _, s)| (a, s))
                .collect();
            let copied_fields: Vec<(u32, VReg)> = if matches!(ty, MirType::Struct(_)) {
                env.agg_fields.iter()
                    .filter(|&(&(ag, _), _)| ag == *src)
                    .map(|(&(_, fidx), &fv)| (fidx, fv))
                    .collect()
            } else {
                Vec::new()
            };
            let is_num = is_numeric_mir_type(ty);
            // R3-2/F01.a + v0.9 (#16) + Wave-21 (#52): Copy diffs ONLY for numeric/bool types (never structs/slices!).
            let diffs_out: Vec<(VReg, i128)> = if is_num && (legacy_prover || (env.get_flag(*src) & FLAG_DIFF) != 0) {
                env.diffs.iter()
                    .filter(|((a, b), _)| a == src && b != dst)
                    .map(|((_, b), &c)| (*b, c))
                    .collect()
            } else {
                Vec::new()
            };
            let diffs_in: Vec<(VReg, i128)> = if is_num && (legacy_prover || (env.get_flag(*src) & FLAG_DIFF) != 0) {
                env.diffs.iter()
                    .filter(|((a, b), _)| b == src && a != dst)
                    .map(|((a, _), &c)| (*a, c))
                    .collect()
            } else {
                Vec::new()
            };
            env.kill_vreg_mode(*dst, legacy_prover);
            if let Some(v) = iv { env.insert_interval(*dst, v); }
            if nz { env.insert_nonzero(*dst); }
            if let Some(v) = lv { env.insert_slice_len(*dst, v); }
            if let Some(v) = sli { env.insert_slice_len_interval(*dst, v); }
            if let Some(v) = ro { env.set_region_origins(*dst, v); }
            if stale { env.insert_stale(*dst); }
            if let Some(v) = pr { env.insert_prov(*dst, v); }
            if al { env.insert_aligned64(*dst); }
            if let Some(v) = st { env.insert_iv_stride(*dst, v); }
            if let Some(fv) = fp_iv {
                env.insert_fp_interval(*dst, fv);
                for (b, s) in fp_le_out { env.insert_fp_le(*dst, b, s); }
                for (a, s) in fp_le_in { env.insert_fp_le(a, *dst, s); }
                if !fv.can_be_nan {
                    env.insert_fp_le(*dst, *src, false);
                    env.insert_fp_le(*src, *dst, false);
                }
            }
            for (fidx, fv) in copied_fields { env.insert_agg_field(*dst, fidx, fv); }
            if is_num {
                for (b, c) in diffs_out { env.set_diff(*dst, b, c); }
                for (a, c) in diffs_in { env.set_diff(a, *dst, c); }
                env.set_diff(*dst, *src, 0);
                env.set_diff(*src, *dst, 0);
            }
        }
        MirInst::SliceLen { dst, slice } => {
            let existing = env.slice_lens.get(slice).copied();
            let existing_iv = env.effective_slice_len_interval(*slice);
            let existing_nz = existing.is_some_and(|lv| env.nonzero.contains(&lv));
            env.kill_vreg_mode(*dst, legacy_prover);
            let iv = match existing_iv {
                Some(eiv) => {
                    let lo = eiv.lo.max(Interval::U64_CANON.lo);
                    let hi = eiv.hi.min(Interval::U64_CANON.hi);
                    if lo <= hi { Interval { lo, hi } } else { Interval::U64_CANON }
                }
                None => Interval::U64_CANON,
            };
            if let Some(lv) = existing {
                env.set_diff(*dst, lv, 0);
                env.set_diff(lv, *dst, 0);
            } else {
                env.insert_slice_len(*slice, *dst);
            }
            env.insert_interval(*dst, iv);
            if existing_nz || iv.lo > 0 {
                env.insert_nonzero(*dst);
            }
        }
        MirInst::ArenaInit { dst, region_name, .. } | MirInst::ExtentPoolInit { dst, region_name, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            let rs = regions.intern(region_name);
            env.insert_region_origin(*dst, &rs);
        }
        MirInst::ExtentSlice { dst, len_dst, pool, len, region_name, .. } => {
            let mut origins = env.region_origins.get(pool).cloned().unwrap_or_default();
            let rn_set = regions.intern(region_name);
            origins.union_in_place(&rn_set);
            let len_v = *len;
            let len_iv = env.intervals.get(&len_v).copied().unwrap_or(Interval::U64_CANON);
            let clamped = Interval {
                lo: len_iv.lo.max(0),
                hi: len_iv.hi.min(MAX_CANONICAL_LEN as i128),
            };
            env.kill_vreg_mode(*dst, legacy_prover);
            env.kill_vreg_mode(*len_dst, legacy_prover);
            env.insert_slice_len(*dst, *len_dst);
            env.insert_interval(*len_dst, clamped);
            if clamped.lo > 0 { env.insert_nonzero(*len_dst); }
            env.set_diff(*len_dst, len_v, 0);
            env.set_diff(len_v, *len_dst, 0);
            env.set_region_origins(*dst, origins);
            env.insert_prov(*dst, Provenance::Owned(*dst + 1000));
        }
        MirInst::ArenaAllocSlice { dst, arena, len, region_name, .. }
        | MirInst::ArenaAllocTable { dst, arena, len, region_name, .. } => {
            let len_v = *len;
            let mut origins = env.region_origins.get(arena).cloned().unwrap_or_default();
            let rn_set = regions.intern(region_name);
            origins.union_in_place(&rn_set);
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_slice_len(*dst, len_v);
            env.set_region_origins(*dst, origins);
            env.insert_prov(*dst, Provenance::Owned(*dst + 1000));
            env.insert_aligned64(*dst);
        }
        MirInst::DisjointCheck { a, b, .. } => {
            env.insert_disjoint(*a, *b);
        }
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.kill_vreg_mode(*len_dst, legacy_prover);
            env.insert_prov(*dst, Provenance::Owned(0x8000_0000 | *rodata_id));
            env.insert_slice_len(*dst, *len_dst);
            env.insert_interval(*len_dst, Interval::exact(*len as i128));
            if *len > 0 { env.insert_nonzero(*len_dst); }
            // v0.12 (#39): Every `.rodata` blob is 64-byte aligned in ELF64 ET_EXEC & ET_REL.
            env.insert_aligned64(*dst);
        }
        MirInst::AggregateGet { dst, agg, field_idx, ty } => {
            let agg_origins = env.region_origins.get(agg).cloned();
            let agg_stale = env.stale_handles.contains(agg);
            // v0.9 (#21) + v0.11 (#23) + Wave-21 (#52/#49): Inherit exact abstract facts from `env.agg_fields[(agg, field_idx)]`,
            // propagate `slice_len_intervals`, and emit DBM `diffs` ONLY for numeric/bool fields!
            let src_fv = env.agg_fields.get(&(*agg, *field_idx)).copied();
            if src_fv == Some(*dst) && !agg_stale {
                return;
            }
            let is_num = is_numeric_mir_type(ty);
            let src_iv = src_fv.and_then(|fv| env.intervals.get(&fv).copied());
            let src_nz = src_fv.is_some_and(|fv| env.nonzero.contains(&fv));
            let src_lv = src_fv.and_then(|fv| env.slice_lens.get(&fv).copied());
            let src_sli = src_fv.and_then(|fv| env.slice_len_intervals.get(&fv).copied());
            let src_prov = src_fv.and_then(|fv| env.provs.get(&fv).copied());
            let src_aligned = src_fv.is_some_and(|fv| env.base_aligned64.contains(&fv));
            let src_diffs_out: Vec<(VReg, i128)> = if is_num {
                if let Some(fv) = src_fv {
                    if legacy_prover || (env.get_flag(fv) & FLAG_DIFF) != 0 {
                        env.diffs.iter()
                            .filter(|((a, b), _)| *a == fv && *b != *dst)
                            .map(|((_, b), &c)| (*b, c))
                            .collect()
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                }
            } else {
                Vec::new()
            };
            let src_diffs_in: Vec<(VReg, i128)> = if is_num {
                if let Some(fv) = src_fv {
                    if legacy_prover || (env.get_flag(fv) & FLAG_DIFF) != 0 {
                        env.diffs.iter()
                            .filter(|((a, b), _)| *b == fv && *a != *dst)
                            .map(|((a, _), &c)| (*a, c))
                            .collect()
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                }
            } else {
                Vec::new()
            };
            env.kill_vreg_mode(*dst, legacy_prover);
            if let Some(os) = agg_origins {
                env.set_region_origins(*dst, os);
            }
            if agg_stale {
                env.insert_stale(*dst);
            }
            if let Some(fv) = src_fv {
                if let Some(iv) = src_iv { env.insert_interval(*dst, iv); }
                if src_nz { env.insert_nonzero(*dst); }
                if let Some(lv) = src_lv { env.insert_slice_len(*dst, lv); }
                if let Some(sli) = src_sli { env.insert_slice_len_interval(*dst, sli); }
                if let Some(pr) = src_prov { env.insert_prov(*dst, pr); }
                if src_aligned { env.insert_aligned64(*dst); }
                if is_num {
                    for (b, c) in src_diffs_out { env.set_diff(*dst, b, c); }
                    for (a, c) in src_diffs_in { env.set_diff(a, *dst, c); }
                    if fv != *dst {
                        env.set_diff(*dst, fv, 0);
                        env.set_diff(fv, *dst, 0);
                    }
                }
            } else {
                if let Some(MirType::Prim(pt)) = vreg_types.get(*dst as usize) {
                    if let Some((lo, hi)) = prim_bounds(*pt) {
                        env.insert_interval(*dst, Interval { lo, hi });
                    }
                }
                // Wave-21 (#52): Lazily cache unconstrained field extraction without adding any DBM edges!
                if *agg != *dst {
                    env.insert_agg_field(*agg, *field_idx, *dst);
                }
            }
        }
        _ => {}
    }
}

fn build_call_contract_maps(
    cid: usize,
    args: &[VReg],
    ret_dst: Option<VReg>,
    ret_len: Option<VReg>,
    tables: &InterprocTables,
    env: &ProofEnv,
    skip_inout: bool,
) -> (FastMap<String, VReg>, FastMap<String, VReg>) {
    let pnames = &tables.fn_param_names[cid];
    let ptys = &tables.fn_param_tys[cid];
    let p_inouts = &tables.fn_param_is_inout[cid];
    let mut c_vars: FastMap<String, VReg> = fast_map_with_cap(pnames.len() * 2 + 2);
    let mut c_lens: FastMap<String, VReg> = fast_map_with_cap(pnames.len() * 2 + 2);
    // v0.10 (S2) + v0.11 (#23/#42): Collect ALL mutated VRegs at this call site (`inout` args + `ret_dst` + `ret_len`).
    let mut mutated: Vec<VReg> = Vec::new();
    if skip_inout {
        for (idx, &arg_v) in args.iter().enumerate() {
            if p_inouts.get(idx).copied().unwrap_or(false) {
                mutated.push(arg_v);
                if let Some(&lv) = env.slice_lens.get(&arg_v) { mutated.push(lv); }
            }
        }
        if let Some(rd) = ret_dst { mutated.push(rd); }
        if let Some(rlv) = ret_len { mutated.push(rlv); }
    }
    for (idx, ((pname, pty), &arg_v)) in pnames.iter().zip(ptys.iter()).zip(args.iter()).enumerate() {
        let is_io = p_inouts.get(idx).copied().unwrap_or(false);
        if skip_inout {
            if is_io {
                if ret_dst == Some(arg_v) || ret_len == Some(arg_v) {
                    continue;
                }
            } else if mutated.contains(&arg_v) {
                continue;
            }
        }
        c_vars.insert(pname.clone(), arg_v);
        if let Some(&lv) = env.slice_lens.get(&arg_v) {
            if !(skip_inout && !is_io && mutated.contains(&lv)) {
                c_lens.insert(pname.clone(), lv);
            }
        }
        if let MirType::Struct(sn) = pty {
            if let Some(layout) = tables.struct_layouts.get(sn) {
                for (fidx, (fname, _)) in layout.fields.iter().enumerate() {
                    if let Some(&fvr) = env.agg_fields.get(&(arg_v, fidx as u32)) {
                        if skip_inout && !is_io && mutated.contains(&fvr) { continue; }
                        let key = format!("{}.{}", pname, fname);
                        c_vars.insert(key.clone(), fvr);
                        if let Some(&flv) = env.slice_lens.get(&fvr) {
                            if !(skip_inout && !is_io && mutated.contains(&flv)) {
                                c_lens.insert(key, flv);
                            }
                        }
                    }
                }
            }
        }
    }
    if let Some(rd) = ret_dst {
        c_vars.insert("result".into(), rd);
        c_vars.insert("ret".into(), rd);
        if let Some(rlv) = ret_len {
            c_lens.insert("result".into(), rlv);
            c_lens.insert("ret".into(), rlv);
        }
        if let MirType::Struct(ref sn) = tables.fn_ret_tys[cid] {
            if let Some(layout) = tables.struct_layouts.get(sn) {
                for (fidx, (fname, _)) in layout.fields.iter().enumerate() {
                    if let Some(&fvr) = env.agg_fields.get(&(rd, fidx as u32)) {
                        let k1 = format!("result.{}", fname);
                        let k2 = format!("ret.{}", fname);
                        c_vars.insert(k1.clone(), fvr);
                        c_vars.insert(k2.clone(), fvr);
                        if let Some(&flv) = env.slice_lens.get(&fvr) {
                            c_lens.insert(k1, flv);
                            c_lens.insert(k2, flv);
                        }
                    }
                }
            }
        }
    }
    (c_vars, c_lens)
}

fn flip_cmp_op(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn contract_const_int(c: &ContractExpr) -> Option<i128> {
    match c {
        ContractExpr::Int(k) => Some(*k),
        ContractExpr::Bool(b) => Some(if *b { 1 } else { 0 }),
        _ => None,
    }
}

fn contract_const_float(c: &ContractExpr) -> Option<(bool /* is_f32 */, f64)> {
    match c {
        ContractExpr::Float { ty, bits } => {
            if *ty == PrimType::F32 {
                Some((true, f32::from_bits(*bits as u32) as f64))
            } else {
                Some((false, f64::from_bits(*bits)))
            }
        }
        _ => None,
    }
}

/// Wave-26 (`#59`): Prove mathematical `a + b <= c` (`strict=false`) or `a + b < c` (`strict=true`)
/// at call sites or return postconditions using `a == 0` / `b == 0`, existing `SubRel`, or interval hull!
fn check_sum_bound_entailed(
    a: VReg,
    b: VReg,
    c: VReg,
    strict: bool,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    let req_slack: i128 = if strict { -1 } else { 0 };
    if let Some(ia) = env.intervals.get(&a).copied() {
        if ia.lo == 0 && ia.hi == 0 && env.proves_diff_mode(b, c, req_slack, legacy_prover) {
            return true;
        }
    }
    if let Some(ib) = env.intervals.get(&b).copied() {
        if ib.lo == 0 && ib.hi == 0 && env.proves_diff_mode(a, c, req_slack, legacy_prover) {
            return true;
        }
    }
    if env.prove_sub_rel_sum_bounds(a, b, legacy_prover)
        .iter()
        .any(|&(bc, sl)| bc == c && sl <= req_slack)
    {
        return true;
    }
    if let Some(ia) = env.intervals.get(&a).copied() {
        if ia.lo == ia.hi && ia.lo >= 0 {
            if let Some(rhs_d) = req_slack.checked_sub(ia.lo) {
                if env.proves_diff_mode(b, c, rhs_d, legacy_prover) {
                    return true;
                }
            }
        }
    }
    if let Some(ib) = env.intervals.get(&b).copied() {
        if ib.lo == ib.hi && ib.lo >= 0 {
            if let Some(rhs_d) = req_slack.checked_sub(ib.lo) {
                if env.proves_diff_mode(a, c, rhs_d, legacy_prover) {
                    return true;
                }
            }
        }
    }
    matches!(
        (env.intervals.get(&a), env.intervals.get(&b), env.intervals.get(&c)),
        (Some(ia), Some(ib), Some(ic)) if ia.hi.checked_add(ib.hi).is_some_and(|s| if strict { s < ic.lo } else { s <= ic.lo })
    )
}

fn extract_var_plus_const(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> Option<(VReg, i128)> {
    if let ContractExpr::Bin(BinOp::Add, x, y) = c {
        if let (Some(nv), Some(k)) = (resolve_contract_vreg(x, vars, lens), contract_const_int(y)) {
            return Some((nv, k));
        }
        if let (Some(k), Some(nv)) = (contract_const_int(x), resolve_contract_vreg(y, vars, lens)) {
            return Some((nv, k));
        }
    }
    if let ContractExpr::Bin(BinOp::Sub, x, y) = c {
        if let (Some(nv), Some(k)) = (resolve_contract_vreg(x, vars, lens), contract_const_int(y)) {
            if let Some(nk) = k.checked_neg() {
                return Some((nv, nk));
            }
        }
    }
    None
}

fn extract_var_mul_var(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> Option<(VReg, VReg)> {
    if let ContractExpr::Bin(BinOp::Mul, x, y) = c {
        if let (Some(a), Some(b)) = (resolve_contract_vreg(x, vars, lens), resolve_contract_vreg(y, vars, lens)) {
            return Some((a, b));
        }
    }
    None
}

fn extract_var_plus_var(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> Option<(VReg, VReg)> {
    if let ContractExpr::Bin(BinOp::Add, x, y) = c {
        if let (Some(a), Some(b)) = (resolve_contract_vreg(x, vars, lens), resolve_contract_vreg(y, vars, lens)) {
            return Some((a, b));
        }
    }
    None
}

fn extract_var_mul_const(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> Option<(VReg, i128)> {
    if let ContractExpr::Bin(BinOp::Mul, x, y) = c {
        if let (Some(a), Some(k)) = (resolve_contract_vreg(x, vars, lens), contract_const_int(y)) {
            if k > 0 { return Some((a, k)); }
        }
        if let (Some(k), Some(a)) = (contract_const_int(x), resolve_contract_vreg(y, vars, lens)) {
            if k > 0 { return Some((a, k)); }
        }
    }
    None
}

/// v0.9 (#11) + v0.11 (#41): Explicitly validate that a contract clause is in the prover's supported fragment.
fn is_contract_supported(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> bool {
    match c {
        ContractExpr::Bool(_) => true,
        ContractExpr::Bin(BinOp::And | BinOp::Or, l, r) => {
            is_contract_supported(l, vars, lens) && is_contract_supported(r, vars, lens)
        }
        ContractExpr::Bin(op, l, r) if matches!(op, BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt | BinOp::Eq | BinOp::Ne) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            if lv.is_some() && rv.is_some() { return true; }
            if lv.is_some() && (contract_const_int(r).is_some() || contract_const_float(r).is_some()) { return true; }
            if (contract_const_int(l).is_some() || contract_const_float(l).is_some()) && rv.is_some() { return true; }
            if matches!(op, BinOp::Le | BinOp::Lt) && extract_var_plus_var(l, vars, lens).is_some() && (contract_const_int(r).is_some() || rv.is_some()) {
                return true;
            }
            if matches!(op, BinOp::Ge | BinOp::Gt) && (contract_const_int(l).is_some() || lv.is_some()) && extract_var_plus_var(r, vars, lens).is_some() {
                return true;
            }
            if matches!(op, BinOp::Ge | BinOp::Gt) && lv.is_some()
                && (extract_var_plus_const(r, vars, lens).is_some()
                    || extract_var_mul_var(r, vars, lens).is_some()
                    || extract_var_mul_const(r, vars, lens).is_some())
            {
                return true;
            }
            if matches!(op, BinOp::Le | BinOp::Lt) && rv.is_some()
                && (extract_var_plus_const(l, vars, lens).is_some()
                    || extract_var_mul_var(l, vars, lens).is_some()
                    || extract_var_mul_const(l, vars, lens).is_some())
            {
                return true;
            }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Eq) && lv.is_some() && extract_var_mul_var(r, vars, lens).is_some() {
                return true;
            }
            if matches!(op, BinOp::Gt | BinOp::Ge | BinOp::Eq) && rv.is_some() && extract_var_mul_var(l, vars, lens).is_some() {
                return true;
            }
            false
        }
        _ => false,
    }
}

/// R3-1/F05.b + v0.9 (#11, #12, #16, #21) + v0.11 (#41): Verify a callee `requires` or return `ensures` contract.
fn check_contract_entailed(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    match c {
        ContractExpr::Bool(b) => *b,
        ContractExpr::Bin(BinOp::And, l, r) => {
            check_contract_entailed(l, vars, lens, env, legacy_prover) && check_contract_entailed(r, vars, lens, env, legacy_prover)
        }
        ContractExpr::Bin(BinOp::Or, l, r) => {
            check_contract_entailed(l, vars, lens, env, legacy_prover) || check_contract_entailed(r, vars, lens, env, legacy_prover)
        }
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            if lv.is_none() && rv.is_some() {
                if let Some(k) = contract_const_int(l) {
                    let a = rv.unwrap();
                    return check_var_cmp_const(flip_cmp_op(*op), a, k, env);
                }
                if let Some((_, cf)) = contract_const_float(l) {
                    let a = rv.unwrap();
                    return env.fp_intervals.get(&a).is_some_and(|fp| fp.proves_cmp_const(flip_cmp_op(*op), cf));
                }
            }
            if lv.is_some() && rv.is_none() {
                if let Some(k) = contract_const_int(r) {
                    return check_var_cmp_const(*op, lv.unwrap(), k, env);
                }
                if let Some((_, cf)) = contract_const_float(r) {
                    return env.fp_intervals.get(&lv.unwrap()).is_some_and(|fp| fp.proves_cmp_const(*op, cf));
                }
            }
            // Wave-21 (#49): Fallback to finite-height `slice_len_intervals` when a slice length VReg
            // was met across CFG branches (`sa.keys.len >= 16u64`)!
            if lv.is_none() {
                if let Some(l_iv) = resolve_contract_len_interval(l, vars, env) {
                    if let Some(k) = contract_const_int(r) {
                        return check_interval_cmp_const(*op, l_iv, k);
                    }
                    if let Some(r_v) = rv {
                        if let Some(r_iv) = env.intervals.get(&r_v).copied() {
                            return check_interval_cmp_interval(*op, l_iv, r_iv);
                        }
                    }
                    if let Some(r_iv) = resolve_contract_len_interval(r, vars, env) {
                        return check_interval_cmp_interval(*op, l_iv, r_iv);
                    }
                    if matches!(op, BinOp::Ge | BinOp::Gt) {
                        if let Some((a, b)) = extract_var_plus_var(r, vars, lens) {
                            if let (Some(ia), Some(ib)) = (env.intervals.get(&a), env.intervals.get(&b)) {
                                if let Some(s) = ia.hi.checked_add(ib.hi) {
                                    return if *op == BinOp::Ge { s <= l_iv.lo } else { s < l_iv.lo };
                                }
                            }
                        }
                        if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                            if let Some(inv) = env.intervals.get(&nv) {
                                if let Some(s) = inv.hi.checked_add(k) {
                                    return if *op == BinOp::Ge { s <= l_iv.lo } else { s < l_iv.lo };
                                }
                            }
                        }
                    }
                }
            }
            if rv.is_none() {
                if let Some(r_iv) = resolve_contract_len_interval(r, vars, env) {
                    if let Some(k) = contract_const_int(l) {
                        return check_interval_cmp_const(flip_cmp_op(*op), r_iv, k);
                    }
                    if let Some(l_v) = lv {
                        if let Some(l_iv) = env.intervals.get(&l_v).copied() {
                            return check_interval_cmp_interval(*op, l_iv, r_iv);
                        }
                    }
                    if matches!(op, BinOp::Le | BinOp::Lt) {
                        if let Some((a, b)) = extract_var_plus_var(l, vars, lens) {
                            if let (Some(ia), Some(ib)) = (env.intervals.get(&a), env.intervals.get(&b)) {
                                if let Some(s) = ia.hi.checked_add(ib.hi) {
                                    return if *op == BinOp::Le { s <= r_iv.lo } else { s < r_iv.lo };
                                }
                            }
                        }
                        if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                            if let Some(inv) = env.intervals.get(&nv) {
                                if let Some(s) = inv.hi.checked_add(k) {
                                    return if *op == BinOp::Le { s <= r_iv.lo } else { s < r_iv.lo };
                                }
                            }
                        }
                    }
                }
            }
            if matches!(op, BinOp::Le | BinOp::Lt) {
                if let (Some((a, b)), Some(k)) = (extract_var_plus_var(l, vars, lens), contract_const_int(r)) {
                    if let (Some(ia), Some(ib)) = (env.intervals.get(&a), env.intervals.get(&b)) {
                        if let Some(sum_hi) = ia.hi.checked_add(ib.hi) {
                            return if *op == BinOp::Le { sum_hi <= k } else { sum_hi < k };
                        }
                    }
                    return false;
                }
            }
            if matches!(op, BinOp::Ge | BinOp::Gt) {
                if let (Some(k), Some((a, b))) = (contract_const_int(l), extract_var_plus_var(r, vars, lens)) {
                    if let (Some(ia), Some(ib)) = (env.intervals.get(&a), env.intervals.get(&b)) {
                        if let Some(sum_hi) = ia.hi.checked_add(ib.hi) {
                            return if *op == BinOp::Ge { sum_hi <= k } else { sum_hi < k };
                        }
                    }
                    return false;
                }
            }
            match (op, lv, rv) {
                (BinOp::Ge, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(b, a, false)
                    } else {
                        env.proves_diff_mode(b, a, 0, legacy_prover)
                    }
                }
                (BinOp::Gt, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(b, a, true)
                    } else {
                        env.proves_diff_mode(b, a, -1, legacy_prover)
                    }
                }
                (BinOp::Le, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(a, b, false)
                    } else {
                        env.proves_diff_mode(a, b, 0, legacy_prover)
                    }
                }
                (BinOp::Lt, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(a, b, true)
                    } else {
                        env.proves_diff_mode(a, b, -1, legacy_prover)
                    }
                }
                (BinOp::Eq, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(a, b, false) && env.proves_fp_le(b, a, false)
                    } else {
                        (env.proves_diff_mode(a, b, 0, legacy_prover) && env.proves_diff_mode(b, a, 0, legacy_prover))
                            || matches!((env.intervals.get(&a), env.intervals.get(&b)), (Some(ia), Some(ib)) if ia.lo == ia.hi && ib.lo == ib.hi && ia.lo == ib.lo)
                    }
                }
                (BinOp::Ne, Some(a), Some(b)) => {
                    if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                        env.proves_fp_le(a, b, true) || env.proves_fp_le(b, a, true)
                    } else {
                        env.proves_diff_mode(a, b, -1, legacy_prover) || env.proves_diff_mode(b, a, -1, legacy_prover)
                    }
                }
                (BinOp::Ge, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        env.proves_diff_mode(nv, len_r, -k, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        check_product_bound_entailed(xa, xb, len_r, env, legacy_prover)
                    } else if let Some((w, k)) = extract_var_mul_const(r, vars, lens) {
                        check_scaled_bound_entailed(w, k, len_r, false, env, legacy_prover)
                    } else if let Some((a, b)) = extract_var_plus_var(r, vars, lens) {
                        check_sum_bound_entailed(a, b, len_r, false, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Gt, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        k.checked_add(1).is_some_and(|kp1| env.proves_diff_mode(nv, len_r, -kp1, legacy_prover))
                    } else if let Some((w, k)) = extract_var_mul_const(r, vars, lens) {
                        check_scaled_bound_entailed(w, k, len_r, true, env, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        matches!((env.intervals.get(&xa), env.intervals.get(&xb), env.intervals.get(&len_r)),
                            (Some(ia), Some(ib), Some(il)) if ia.lo >= 0 && ib.lo >= 0 && ia.hi.checked_mul(ib.hi).is_some_and(|p| p < il.lo))
                    } else if let Some((a, b)) = extract_var_plus_var(r, vars, lens) {
                        check_sum_bound_entailed(a, b, len_r, true, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Le, None, Some(len_r)) => {
                    if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                        env.proves_diff_mode(nv, len_r, -k, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        check_product_bound_entailed(xa, xb, len_r, env, legacy_prover)
                    } else if let Some((w, k)) = extract_var_mul_const(l, vars, lens) {
                        check_scaled_bound_entailed(w, k, len_r, false, env, legacy_prover)
                    } else if let Some((a, b)) = extract_var_plus_var(l, vars, lens) {
                        check_sum_bound_entailed(a, b, len_r, false, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Lt, None, Some(len_r)) => {
                    if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                        k.checked_add(1).is_some_and(|kp1| env.proves_diff_mode(nv, len_r, -kp1, legacy_prover))
                    } else if let Some((w, k)) = extract_var_mul_const(l, vars, lens) {
                        check_scaled_bound_entailed(w, k, len_r, true, env, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        matches!((env.intervals.get(&xa), env.intervals.get(&xb), env.intervals.get(&len_r)),
                            (Some(ia), Some(ib), Some(il)) if ia.lo >= 0 && ib.lo >= 0 && ia.hi.checked_mul(ib.hi).is_some_and(|p| p < il.lo))
                    } else if let Some((a, b)) = extract_var_plus_var(l, vars, lens) {
                        check_sum_bound_entailed(a, b, len_r, true, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Lt, Some(iv_r), None) => {
                    if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        check_var_lt_product_entailed(iv_r, xa, xb, true, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Le, Some(iv_r), None) => {
                    if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        check_var_lt_product_entailed(iv_r, xa, xb, false, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Gt, None, Some(iv_r)) => {
                    if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        check_var_lt_product_entailed(iv_r, xa, xb, true, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Ge, None, Some(iv_r)) => {
                    if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        check_var_lt_product_entailed(iv_r, xa, xb, false, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Eq, Some(res_v), None) => {
                    if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        check_var_eq_product_entailed(res_v, xa, xb, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Eq, None, Some(res_v)) => {
                    if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        check_var_eq_product_entailed(res_v, xa, xb, env, legacy_prover)
                    } else {
                        false
                    }
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_scaled_bound_entailed(
    w: VReg,
    k: i128,
    len_r: VReg,
    strict: bool,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    let Some(iw) = env.intervals.get(&w) else { return false; };
    if iw.lo < 0 || k <= 0 { return false; }
    if let Some(prod_hi) = iw.hi.checked_mul(k) {
        if let Some(il) = env.intervals.get(&len_r) {
            if if strict { prod_hi < il.lo } else { prod_hi <= il.lo } {
                return true;
            }
        }
    }
    if k == 1 {
        return env.proves_diff_mode(w, len_r, if strict { -1 } else { 0 }, legacy_prover);
    }
    let req_d = if strict { -1 } else { 0 };
    // Check established constant-stride product bounds (`pw * pk <= pbv <= len_r`).
    for &(pw, pk, pbv) in &env.const_product_bounds {
        if k <= pk
            && env.proves_diff_mode(w, pw, 0, legacy_prover)
            && env.proves_diff_mode(pbv, len_r, req_d, legacy_prover)
        {
            return true;
        }
    }
    // Check non-wrapping `mv = ma * mb` (recorded in `product_bounds`) where `w <= ma && k <= mb && mv <= len_r`!
    for &(ma, mb, mv) in &env.product_bounds {
        if !env.proves_diff_mode(mv, len_r, req_d, legacy_prover) {
            continue;
        }
        let fwd = env.proves_diff_mode(w, ma, 0, legacy_prover)
            && env.intervals.get(&mb).is_some_and(|ib| ib.lo >= k);
        let rev = env.proves_diff_mode(w, mb, 0, legacy_prover)
            && env.intervals.get(&ma).is_some_and(|ia| ia.lo >= k);
        if fwd || rev {
            return true;
        }
    }
    false
}

fn check_var_lt_product_entailed(
    v: VReg,
    a: VReg,
    b: VReg,
    strict: bool,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    if let (Some(iv), Some(ia), Some(ib)) = (env.intervals.get(&v), env.intervals.get(&a), env.intervals.get(&b)) {
        if ia.lo >= 0 && ib.lo >= 0 {
            if let Some(prod_lo) = ia.lo.checked_mul(ib.lo) {
                if if strict { iv.hi < prod_lo } else { iv.hi <= prod_lo } {
                    return true;
                }
            }
        }
    }
    for (&mv, &(ma, mb)) in &env.mul_defs {
        let same_factors = (env.proves_diff_mode(a, ma, 0, legacy_prover) && env.proves_diff_mode(ma, a, 0, legacy_prover)
            && env.proves_diff_mode(b, mb, 0, legacy_prover) && env.proves_diff_mode(mb, b, 0, legacy_prover))
            || (env.proves_diff_mode(a, mb, 0, legacy_prover) && env.proves_diff_mode(mb, a, 0, legacy_prover)
            && env.proves_diff_mode(b, ma, 0, legacy_prover) && env.proves_diff_mode(ma, b, 0, legacy_prover));
        if same_factors && env.proves_diff_mode(v, mv, if strict { -1 } else { 0 }, legacy_prover) {
            return true;
        }
    }
    false
}

fn check_var_eq_product_entailed(
    res_v: VReg,
    a: VReg,
    b: VReg,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    if let (Some(ir), Some(ia), Some(ib)) = (env.intervals.get(&res_v), env.intervals.get(&a), env.intervals.get(&b)) {
        if ir.lo == ir.hi && ia.lo == ia.hi && ib.lo == ib.hi {
            if ia.lo.checked_mul(ib.lo) == Some(ir.lo) {
                return true;
            }
        }
    }
    for (&mv, &(ma, mb)) in &env.mul_defs {
        let res_eq_m = mv == res_v
            || (env.proves_diff_mode(res_v, mv, 0, legacy_prover) && env.proves_diff_mode(mv, res_v, 0, legacy_prover));
        if !res_eq_m { continue; }
        let same = (env.proves_diff_mode(a, ma, 0, legacy_prover) && env.proves_diff_mode(ma, a, 0, legacy_prover)
            && env.proves_diff_mode(b, mb, 0, legacy_prover) && env.proves_diff_mode(mb, b, 0, legacy_prover))
            || (env.proves_diff_mode(a, mb, 0, legacy_prover) && env.proves_diff_mode(mb, a, 0, legacy_prover)
            && env.proves_diff_mode(b, ma, 0, legacy_prover) && env.proves_diff_mode(ma, b, 0, legacy_prover));
        if same {
            return true;
        }
    }
    false
}

fn check_var_cmp_const(op: BinOp, a: VReg, k: i128, env: &ProofEnv) -> bool {
    match op {
        BinOp::Gt => env.intervals.get(&a).is_some_and(|iv| iv.lo > k),
        BinOp::Ge => env.intervals.get(&a).is_some_and(|iv| iv.lo >= k),
        BinOp::Le => env.intervals.get(&a).is_some_and(|iv| iv.hi <= k),
        BinOp::Lt => env.intervals.get(&a).is_some_and(|iv| iv.hi < k),
        BinOp::Eq => env.intervals.get(&a).is_some_and(|iv| iv.lo == k && iv.hi == k),
        BinOp::Ne => {
            (k == 0 && env.nonzero.contains(&a))
                || env.intervals.get(&a).is_some_and(|iv| iv.hi < k || iv.lo > k)
        }
        _ => false,
    }
}

/// Carbon P0-TRAP #4: Sound call-site verification of mathematical `a * b <= len_r`
/// (accepts ONLY established non-wrapping `ProductBound` or checked `i128::checked_mul` interval proof!).
fn check_product_bound_entailed(
    a: VReg,
    b: VReg,
    len_r: VReg,
    env: &ProofEnv,
    legacy_prover: bool,
) -> bool {
    let Some(ia) = env.intervals.get(&a) else { return false; };
    let Some(ib) = env.intervals.get(&b) else { return false; };
    if ia.lo < 0 || ib.lo < 0 {
        return false;
    }
    // 1. Direct checked interval upper-bound product (`i128::checked_mul`, never overflows!)
    if let Some(prod_hi) = ia.hi.checked_mul(ib.hi) {
        if env.intervals.get(&len_r).is_some_and(|liv| prod_hi <= liv.lo) {
            return true;
        }
    }
    // 2. Established non-wrapping ProductBound `(pa, pb, pv)` with `a <= pa, b <= pb, pv <= len_r`!
    for &(pa, pb, pv) in &env.product_bounds {
        if !env.proves_diff_mode(pv, len_r, 0, legacy_prover) {
            continue;
        }
        let fwd = env.proves_diff_mode(a, pa, 0, legacy_prover) && env.proves_diff_mode(b, pb, 0, legacy_prover);
        let rev = env.proves_diff_mode(a, pb, 0, legacy_prover) && env.proves_diff_mode(b, pa, 0, legacy_prover);
        if fwd || rev {
            return true;
        }
    }
    false
}

fn effect_rank(e: EffectKind) -> u8 {
    match e { EffectKind::Pure => 0, EffectKind::Mem => 1, EffectKind::Io => 2 }
}

fn ingest_var_cmp_const(op: BinOp, a: VReg, k: i128, env: &mut ProofEnv) {
    match op {
        BinOp::Gt => {
            if let Some(lo) = k.checked_add(1) {
                env.intersect_interval(a, Interval { lo, hi: Interval::TOP.hi });
            }
            if k >= 0 { env.insert_nonzero(a); }
        }
        BinOp::Ge => {
            env.intersect_interval(a, Interval { lo: k, hi: Interval::TOP.hi });
            if k > 0 { env.insert_nonzero(a); }
        }
        BinOp::Le => {
            env.intersect_interval(a, Interval { lo: Interval::TOP.lo, hi: k });
            if k < 0 { env.insert_nonzero(a); }
        }
        BinOp::Lt => {
            if let Some(hi) = k.checked_sub(1) {
                env.intersect_interval(a, Interval { lo: Interval::TOP.lo, hi });
            }
            if k <= 0 { env.insert_nonzero(a); }
        }
        BinOp::Eq => {
            env.intersect_interval(a, Interval::exact(k));
            if k != 0 { env.insert_nonzero(a); }
        }
        BinOp::Ne => {
            if k == 0 {
                env.insert_nonzero(a);
            }
            if let Some(cur) = env.intervals.get(&a).copied() {
                if cur.lo == k {
                    if let Some(nlo) = k.checked_add(1) {
                        env.intersect_interval(a, Interval { lo: nlo, hi: Interval::TOP.hi });
                    }
                } else if cur.hi == k {
                    if let Some(nhi) = k.checked_sub(1) {
                        env.intersect_interval(a, Interval { lo: Interval::TOP.lo, hi: nhi });
                    }
                }
            }
        }
        _ => {}
    }
}

/// Wave-21 (#50/#56): Propagate tightened lower/upper bounds across established `diffs` edges
/// so multi-clause `requires(...)` / `ensures(...)` converge identically under all permutations!
fn propagate_intervals_along_diffs(env: &mut ProofEnv) {
    if env.diffs.is_empty() { return; }
    let edges: Vec<(VReg, VReg, i128)> = env.diffs.iter().map(|(&(u, w), &c)| (u, w, c)).collect();
    let max_rounds = edges.len().clamp(1, 16);
    for _ in 0..max_rounds {
        let mut changed = false;
        for &(u, w, c) in &edges {
            if let Some(iu) = env.intervals.get(&u).copied() {
                if iu.lo <= iu.hi && iu.lo > Interval::TOP.lo {
                    if let Some(cand_lo) = iu.lo.checked_sub(c) {
                        if in_dbm_range(cand_lo) {
                            let iw = env.intervals.get(&w).copied().unwrap_or(Interval::TOP);
                            if iw.lo <= iw.hi && cand_lo > iw.lo {
                                env.insert_interval(w, Interval { lo: cand_lo, hi: iw.hi });
                                if cand_lo > 0 { env.insert_nonzero(w); }
                                changed = true;
                            }
                        }
                    }
                }
            }
            if let Some(iw) = env.intervals.get(&w).copied() {
                if iw.lo <= iw.hi && iw.hi < Interval::TOP.hi {
                    if let Some(cand_hi) = iw.hi.checked_add(c) {
                        if in_dbm_range(cand_hi) {
                            let iu = env.intervals.get(&u).copied().unwrap_or(Interval::TOP);
                            if iu.lo <= iu.hi && cand_hi < iu.hi {
                                env.insert_interval(u, Interval { lo: iu.lo, hi: cand_hi });
                                if cand_hi < 0 { env.insert_nonzero(u); }
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed { break; }
    }
}

/// Wave-21 (#56): Run `ingest_contract` to a short bounded fixpoint (`<= contracts.len() + 1` passes,
/// stopping immediately when `env` stops changing) so ALL permutations of `requires`/`ensures` are invariant!
fn ingest_contracts_fixpoint(
    contracts: &[ContractExpr],
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
    env: &mut ProofEnv,
) {
    if contracts.is_empty() { return; }
    let max_passes = (contracts.len() + 1).clamp(2, 16);
    for _ in 0..max_passes {
        let before = env.clone();
        for c in contracts {
            ingest_contract(c, vars, lens, env);
        }
        propagate_intervals_along_diffs(env);
        if *env == before {
            break;
        }
    }
}

fn ingest_contract(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
    env: &mut ProofEnv,
) {
    match c {
        ContractExpr::Bin(BinOp::And, l, r) => {
            ingest_contract(l, vars, lens, env);
            ingest_contract(r, vars, lens, env);
        }
        ContractExpr::Bin(BinOp::Or, l, r) => {
            let mut env_l = env.clone();
            let mut env_r = env.clone();
            ingest_contract(l, vars, lens, &mut env_l);
            ingest_contract(r, vars, lens, &mut env_r);
            // Wave-26 (`#57`): Prune provably infeasible disjuncts!
            if env_l.is_bottom() {
                *env = env_r;
            } else if env_r.is_bottom() {
                *env = env_l;
            } else {
                env_l.meet_in_place(&env_r);
                *env = env_l;
            }
        }
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            if lv.is_none() && rv.is_some() {
                if let Some(k) = contract_const_int(l) {
                    ingest_var_cmp_const(flip_cmp_op(*op), rv.unwrap(), k, env);
                    return;
                }
                if let Some((is_f32, cf)) = contract_const_float(l) {
                    let v = rv.unwrap();
                    let cur = env.fp_intervals.get(&v).copied().unwrap_or_else(|| FpInterval::top(is_f32));
                    env.insert_fp_interval(v, cur.narrow_cmp_const(flip_cmp_op(*op), cf));
                    return;
                }
            }
            if lv.is_some() && rv.is_none() {
                if let Some(k) = contract_const_int(r) {
                    ingest_var_cmp_const(*op, lv.unwrap(), k, env);
                    return;
                }
                if let Some((is_f32, cf)) = contract_const_float(r) {
                    let v = lv.unwrap();
                    let cur = env.fp_intervals.get(&v).copied().unwrap_or_else(|| FpInterval::top(is_f32));
                    env.insert_fp_interval(v, cur.narrow_cmp_const(*op, cf));
                    return;
                }
            }
            if matches!(op, BinOp::Le | BinOp::Lt) {
                if let (Some((a, b)), Some(k)) = (extract_var_plus_var(l, vars, lens), contract_const_int(r)) {
                    let lim = if *op == BinOp::Lt { k.saturating_sub(1) } else { k };
                    if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                        if ia.lo >= 0 && ib.lo >= 0 {
                            if let Some(ah) = lim.checked_sub(ib.lo) {
                                env.insert_interval(a, Interval { lo: ia.lo, hi: ia.hi.min(ah) });
                            }
                            if let Some(bh) = lim.checked_sub(ia.lo) {
                                env.insert_interval(b, Interval { lo: ib.lo, hi: ib.hi.min(bh) });
                            }
                        }
                    }
                    return;
                }
            }
            if matches!(op, BinOp::Ge | BinOp::Gt) {
                if let (Some(k), Some((a, b))) = (contract_const_int(l), extract_var_plus_var(r, vars, lens)) {
                    let lim = if *op == BinOp::Gt { k.saturating_sub(1) } else { k };
                    if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                        if ia.lo >= 0 && ib.lo >= 0 {
                            if let Some(ah) = lim.checked_sub(ib.lo) {
                                env.insert_interval(a, Interval { lo: ia.lo, hi: ia.hi.min(ah) });
                            }
                            if let Some(bh) = lim.checked_sub(ia.lo) {
                                env.insert_interval(b, Interval { lo: ib.lo, hi: ib.hi.min(bh) });
                            }
                        }
                    }
                    return;
                }
            }
            if let (Some(a), Some(b)) = (lv, rv) {
                if env.fp_intervals.contains_key(&a) || env.fp_intervals.contains_key(&b) {
                    refine_edge_guard(env, CmpDef { op: *op, lhs: a, rhs: b, is_float: true }, true, false);
                    return;
                }
            }
            match (op, lv, rv) {
                (BinOp::Ge, Some(a), Some(b)) => {
                    env.set_diff(b, a, 0);
                    if let Some(ia) = env.intervals.get(&a).copied() {
                        if ia.hi < Interval::TOP.hi {
                            let cur = env.intervals.get(&b).copied().unwrap_or(Interval::TOP);
                            env.insert_interval(b, Interval { lo: cur.lo, hi: cur.hi.min(ia.hi) });
                        }
                    }
                    if let Some(ib) = env.intervals.get(&b).copied() {
                        if ib.lo > Interval::TOP.lo {
                            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                            env.insert_interval(a, Interval { lo: cur.lo.max(ib.lo), hi: cur.hi });
                            if ib.lo > 0 { env.insert_nonzero(a); }
                        }
                    }
                }
                (BinOp::Gt, Some(a), Some(b)) => {
                    env.set_diff(b, a, -1);
                    if let Some(ia) = env.intervals.get(&a).copied() {
                        if ia.hi < Interval::TOP.hi {
                            let cur = env.intervals.get(&b).copied().unwrap_or(Interval::TOP);
                            if let Some(hi) = ia.hi.checked_sub(1) {
                                env.insert_interval(b, Interval { lo: cur.lo, hi: cur.hi.min(hi) });
                            }
                        }
                    }
                    if let Some(ib) = env.intervals.get(&b).copied() {
                        if ib.lo > Interval::TOP.lo {
                            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                            if let Some(lo) = ib.lo.checked_add(1) {
                                env.insert_interval(a, Interval { lo: cur.lo.max(lo), hi: cur.hi });
                                if lo > 0 { env.insert_nonzero(a); }
                            }
                        }
                    }
                }
                (BinOp::Le, Some(a), Some(b)) => {
                    env.set_diff(a, b, 0);
                    if let Some(ib) = env.intervals.get(&b).copied() {
                        if ib.hi < Interval::TOP.hi {
                            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                            env.insert_interval(a, Interval { lo: cur.lo, hi: cur.hi.min(ib.hi) });
                        }
                    }
                    if let Some(ia) = env.intervals.get(&a).copied() {
                        if ia.lo > Interval::TOP.lo {
                            let cur = env.intervals.get(&b).copied().unwrap_or(Interval::TOP);
                            env.insert_interval(b, Interval { lo: cur.lo.max(ia.lo), hi: cur.hi });
                            if ia.lo > 0 { env.insert_nonzero(b); }
                        }
                    }
                }
                (BinOp::Lt, Some(a), Some(b)) => {
                    env.set_diff(a, b, -1);
                    if let Some(ib) = env.intervals.get(&b).copied() {
                        if ib.hi < Interval::TOP.hi {
                            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
                            if let Some(hi) = ib.hi.checked_sub(1) {
                                env.insert_interval(a, Interval { lo: cur.lo, hi: cur.hi.min(hi) });
                            }
                        }
                    }
                    if let Some(ia) = env.intervals.get(&a).copied() {
                        if ia.lo > Interval::TOP.lo {
                            let cur = env.intervals.get(&b).copied().unwrap_or(Interval::TOP);
                            if let Some(lo) = ia.lo.checked_add(1) {
                                env.insert_interval(b, Interval { lo: cur.lo.max(lo), hi: cur.hi });
                                if lo > 0 { env.insert_nonzero(b); }
                            }
                        }
                    }
                }
                (BinOp::Eq, Some(a), Some(b)) => {
                    env.set_diff(a, b, 0);
                    env.set_diff(b, a, 0);
                    if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                        let lo = ia.lo.max(ib.lo);
                        let hi = ia.hi.min(ib.hi);
                        env.insert_interval(a, Interval { lo, hi });
                        env.insert_interval(b, Interval { lo, hi });
                        if lo > 0 || hi < 0 {
                            env.insert_nonzero(a);
                            env.insert_nonzero(b);
                        }
                    }
                }
                (BinOp::Ne, Some(a), Some(b)) => {
                    if a != b {
                        if env.proves_diff_fast(a, b, 0) {
                            env.set_diff(a, b, -1);
                        }
                        if env.proves_diff_fast(b, a, 0) {
                            env.set_diff(b, a, -1);
                        }
                    }
                }
                (BinOp::Ge, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        env.set_diff(nv, len_r, -k);
                        if let Some(liv) = env.intervals.get(&len_r).copied() {
                            if liv.hi < Interval::TOP.hi {
                                if let Some(nv_hi) = liv.hi.checked_sub(k) {
                                    let cur = env.intervals.get(&nv).copied().unwrap_or(Interval::TOP);
                                    env.insert_interval(nv, Interval { lo: cur.lo, hi: cur.hi.min(nv_hi) });
                                }
                            }
                        }
                    } else if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, len_r);
                        }
                    } else if let Some((w, k)) = extract_var_mul_const(r, vars, lens) {
                        if let Some(iw) = env.intervals.get(&w).copied() {
                            if iw.lo >= 0 && k >= 1 {
                                env.insert_const_product_bound(w, k, len_r);
                                env.set_diff(w, len_r, 0);
                                if let Some(liv) = env.intervals.get(&len_r).copied() {
                                    if liv.hi < Interval::TOP.hi {
                                        let wh = liv.hi / k;
                                        env.insert_interval(w, Interval { lo: iw.lo, hi: iw.hi.min(wh) });
                                    }
                                    if let Some(llo) = iw.lo.checked_mul(k) {
                                        env.insert_interval(len_r, Interval { lo: liv.lo.max(llo), hi: liv.hi });
                                        if llo > 0 { env.insert_nonzero(len_r); }
                                    }
                                }
                            }
                        }
                    } else if let Some((a, b)) = extract_var_plus_var(r, vars, lens) {
                        if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                            if ia.lo >= 0 && ib.lo >= 0 {
                                env.set_diff(a, len_r, 0);
                                env.set_diff(b, len_r, 0);
                                env.insert_sub_rel(a, b, len_r, 0);
                            }
                        }
                    }
                }
                (BinOp::Gt, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        if let Some(kp1) = k.checked_add(1) {
                            env.set_diff(nv, len_r, -kp1);
                            if let Some(liv) = env.intervals.get(&len_r).copied() {
                                if liv.hi < Interval::TOP.hi {
                                    if let Some(nv_hi) = liv.hi.checked_sub(kp1) {
                                        let cur = env.intervals.get(&nv).copied().unwrap_or(Interval::TOP);
                                        env.insert_interval(nv, Interval { lo: cur.lo, hi: cur.hi.min(nv_hi) });
                                    }
                                }
                            }
                        }
                    } else if let Some((w, k)) = extract_var_mul_const(r, vars, lens) {
                        if let Some(iw) = env.intervals.get(&w).copied() {
                            if iw.lo >= 0 && k >= 1 {
                                env.insert_const_product_bound(w, k, len_r);
                                env.set_diff(w, len_r, -1);
                            }
                        }
                    } else if let Some((a, b)) = extract_var_plus_var(r, vars, lens) {
                        if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                            if ia.lo >= 0 && ib.lo >= 0 {
                                env.set_diff(a, len_r, -1);
                                env.set_diff(b, len_r, -1);
                                env.insert_sub_rel(a, b, len_r, -1);
                            }
                        }
                    }
                }
                (BinOp::Le, None, Some(len_r)) => {
                    if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                        env.set_diff(nv, len_r, -k);
                        if let Some(liv) = env.intervals.get(&len_r).copied() {
                            if liv.hi < Interval::TOP.hi {
                                if let Some(nv_hi) = liv.hi.checked_sub(k) {
                                    let cur = env.intervals.get(&nv).copied().unwrap_or(Interval::TOP);
                                    env.insert_interval(nv, Interval { lo: cur.lo, hi: cur.hi.min(nv_hi) });
                                }
                            }
                        }
                    } else if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, len_r);
                        }
                    } else if let Some((w, k)) = extract_var_mul_const(l, vars, lens) {
                        if let Some(iw) = env.intervals.get(&w).copied() {
                            if iw.lo >= 0 && k >= 1 {
                                env.insert_const_product_bound(w, k, len_r);
                                env.set_diff(w, len_r, 0);
                                if let Some(liv) = env.intervals.get(&len_r).copied() {
                                    if liv.hi < Interval::TOP.hi {
                                        let wh = liv.hi / k;
                                        env.insert_interval(w, Interval { lo: iw.lo, hi: iw.hi.min(wh) });
                                    }
                                    if let Some(llo) = iw.lo.checked_mul(k) {
                                        env.insert_interval(len_r, Interval { lo: liv.lo.max(llo), hi: liv.hi });
                                        if llo > 0 { env.insert_nonzero(len_r); }
                                    }
                                }
                            }
                        }
                    } else if let Some((a, b)) = extract_var_plus_var(l, vars, lens) {
                        if let (Some(ia), Some(ib)) = (env.intervals.get(&a).copied(), env.intervals.get(&b).copied()) {
                            if ia.lo >= 0 && ib.lo >= 0 {
                                env.set_diff(a, len_r, 0);
                                env.set_diff(b, len_r, 0);
                                env.insert_sub_rel(a, b, len_r, 0);
                            }
                        }
                    }
                }
                (BinOp::Lt, Some(iv_r), None) | (BinOp::Le, Some(iv_r), None) => {
                    if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        let strict = *op == BinOp::Lt;
                        let matched_bounds: Vec<VReg> = env.product_bounds.iter()
                            .filter(|&&(pa, pb, _)| {
                                (env.proves_diff_fast(xa, pa, 0) && env.proves_diff_fast(xb, pb, 0))
                                    || (env.proves_diff_fast(xa, pb, 0) && env.proves_diff_fast(xb, pa, 0))
                            })
                            .map(|&(_, _, bv)| bv)
                            .collect();
                        for bv in matched_bounds {
                            env.set_diff(iv_r, bv, if strict { -1 } else { 0 });
                            if let Some(biv) = env.intervals.get(&bv).copied() {
                                if biv.hi < Interval::TOP.hi {
                                    let lim = if strict { biv.hi.saturating_sub(1) } else { biv.hi };
                                    let cur = env.intervals.get(&iv_r).copied().unwrap_or(Interval::TOP);
                                    env.insert_interval(iv_r, Interval { lo: cur.lo, hi: cur.hi.min(lim) });
                                }
                            }
                        }
                    }
                }
                (BinOp::Gt, None, Some(iv_r)) | (BinOp::Ge, None, Some(iv_r)) => {
                    if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        let strict = *op == BinOp::Gt;
                        let matched_bounds: Vec<VReg> = env.product_bounds.iter()
                            .filter(|&&(pa, pb, _)| {
                                (env.proves_diff_fast(xa, pa, 0) && env.proves_diff_fast(xb, pb, 0))
                                    || (env.proves_diff_fast(xa, pb, 0) && env.proves_diff_fast(xb, pa, 0))
                            })
                            .map(|&(_, _, bv)| bv)
                            .collect();
                        for bv in matched_bounds {
                            env.set_diff(iv_r, bv, if strict { -1 } else { 0 });
                            if let Some(biv) = env.intervals.get(&bv).copied() {
                                if biv.hi < Interval::TOP.hi {
                                    let lim = if strict { biv.hi.saturating_sub(1) } else { biv.hi };
                                    let cur = env.intervals.get(&iv_r).copied().unwrap_or(Interval::TOP);
                                    env.insert_interval(iv_r, Interval { lo: cur.lo, hi: cur.hi.min(lim) });
                                }
                            }
                        }
                    }
                }
                (BinOp::Eq, Some(res_v), None) => {
                    if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        env.insert_mul_def(res_v, xa, xb);
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, res_v);
                            let matched_bounds: Vec<VReg> = env.product_bounds.iter()
                                .filter(|&&(pa, pb, bv)| {
                                    bv != res_v && (
                                        (env.proves_diff_fast(xa, pa, 0) && env.proves_diff_fast(xb, pb, 0))
                                            || (env.proves_diff_fast(xa, pb, 0) && env.proves_diff_fast(xb, pa, 0))
                                    )
                                })
                                .map(|&(_, _, bv)| bv)
                                .collect();
                            for bv in matched_bounds {
                                env.set_diff(res_v, bv, 0);
                            }
                        }
                    }
                }
                (BinOp::Eq, None, Some(res_v)) => {
                    if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        env.insert_mul_def(res_v, xa, xb);
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, res_v);
                            let matched_bounds: Vec<VReg> = env.product_bounds.iter()
                                .filter(|&&(pa, pb, bv)| {
                                    bv != res_v && (
                                        (env.proves_diff_fast(xa, pa, 0) && env.proves_diff_fast(xb, pb, 0))
                                            || (env.proves_diff_fast(xa, pb, 0) && env.proves_diff_fast(xb, pa, 0))
                                    )
                                })
                                .map(|&(_, _, bv)| bv)
                                .collect();
                            for bv in matched_bounds {
                                env.set_diff(res_v, bv, 0);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn resolve_contract_vreg(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> Option<VReg> {
    match c {
        ContractExpr::Var(s) => vars.get(s).copied(),
        ContractExpr::Len(s) => lens.get(s).copied(),
        ContractExpr::Field(p, f) => vars.get(&format!("{}.{}", p, f)).copied(),
        ContractExpr::FieldLen(p, f) => lens.get(&format!("{}.{}", p, f)).copied(),
        _ => None,
    }
}

fn resolve_contract_len_interval(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    env: &ProofEnv,
) -> Option<Interval> {
    match c {
        ContractExpr::Len(s) => vars.get(s).and_then(|&v| env.effective_slice_len_interval(v)),
        ContractExpr::FieldLen(p, f) => vars.get(&format!("{}.{}", p, f)).and_then(|&v| env.effective_slice_len_interval(v)),
        _ => None,
    }
}

fn check_interval_cmp_const(op: BinOp, iv: Interval, k: i128) -> bool {
    match op {
        BinOp::Gt => iv.lo > k,
        BinOp::Ge => iv.lo >= k,
        BinOp::Le => iv.hi <= k,
        BinOp::Lt => iv.hi < k,
        BinOp::Eq => iv.lo == k && iv.hi == k,
        BinOp::Ne => iv.hi < k || iv.lo > k,
        _ => false,
    }
}

fn check_interval_cmp_interval(op: BinOp, a: Interval, b: Interval) -> bool {
    match op {
        BinOp::Gt => a.lo > b.hi,
        BinOp::Ge => a.lo >= b.hi,
        BinOp::Le => a.hi <= b.lo,
        BinOp::Lt => a.hi < b.lo,
        BinOp::Eq => a.lo == a.hi && b.lo == b.hi && a.lo == b.lo,
        BinOp::Ne => a.hi < b.lo || a.lo > b.hi,
        _ => false,
    }
}

#[cfg(test)]
mod wave21_prover_tests {
    use super::*;

    fn must_prove(name: &str, src: &str) {
        let mut mir = compile_to_mir(src).unwrap_or_else(|e| panic!("{} compile err: {:?}", name, e));
        if let Err(es) = prove_module(&mut mir) {
            panic!("{} expected proof OK, got: {:?}", name, es);
        }
    }

    fn must_fail(name: &str, src: &str, code: &str) {
        let mut mir = compile_to_mir(src).unwrap_or_else(|e| panic!("{} compile err: {:?}", name, e));
        match prove_module(&mut mir) {
            Ok(_) => panic!("{} expected error {}, but proved OK!", name, code),
            Err(es) => {
                assert!(
                    es.iter().any(|d| d.code == code),
                    "{} expected {}, got {:?}",
                    name, code, es
                );
            }
        }
    }

    #[test]
    fn wave21_issue52_dbm_32_four_field_structs_and_fm_pivot_splice() {
        // Direct unit test of 1-pivot Fourier-Motzkin elimination preserving transitive bounds
        let mut env = ProofEnv::with_vreg_cap(16);
        env.set_diff(0, 1, 2);
        env.set_diff(1, 2, -5);
        assert!(env.eliminate_dead_dbm_node(1));
        assert!(!env.diffs.keys().any(|&(a, b)| a == 1 || b == 1));
        assert_eq!(env.diffs.get(&(0, 2)), Some(&-3));
        assert!(env.proves_diff_fast(0, 2, -3));

        // 36 consecutive 4-field struct bindings (both unconstrained AND ensures-constrained!)
        let mut src = String::from(r#"
module i52;
struct Msg { a: u64, b: u64, c: u64, d: u64 }
fn pmsg(buf: Slice<u8>, len: u64) -> Msg effect(pure)
    requires(buf.len >= len)
    ensures(result.a <= len)
{
    return Msg { a: len, b: 1u64, c: 2u64, d: 3u64 };
}
fn check_buf(buf: Slice<u8>, len: u64) -> u64 effect(pure)
    requires(buf.len >= len)
{
    return len;
}
fn run(buf: Slice<u8>, len: u64) -> u64 effect(pure)
    requires(buf.len >= len)
{
    let mut acc: u64 = 0u64;
"#);
        for i in 0..36 {
            src.push_str(&format!(
                "    let m{}: Msg = pmsg(buf, len);\n    acc = acc +% m{}.a +% m{}.b +% m{}.c +% m{}.d;\n",
                i, i, i, i, i
            ));
        }
        src.push_str("    return acc +% check_buf(buf, len);\n}\n");
        must_prove("i52_36_four_field_structs", &src);
    }

    #[test]
    fn wave21_issue49_inout_struct_conditional_call_and_postcond_diag() {
        must_prove("i49_pos", r#"
module i49_pos;
struct State { keys: MutSlice<u8>, seq: u64 }
fn seal(sa: inout State) -> void effect(pure)
    requires(sa.keys.len >= 16u64)
    ensures(sa.keys.len >= 16u64)
{
    sa.keys[0u64] = 1u8;
    sa.seq = sa.seq +% 1u64;
    sa.keys = sa.keys[0u64..16u64];
}
fn take(sa: inout State, flag: bool) -> void effect(pure)
    requires(sa.keys.len >= 16u64)
    ensures(sa.keys.len >= 16u64)
{
    if flag {
        seal(sa);
    }
}
fn caller_a(sa: inout State, flag: bool) -> u8 effect(pure)
    requires(sa.keys.len >= 16u64)
    ensures(sa.keys.len >= 16u64)
{
    take(sa, flag);
    return sa.keys[15u64];
}
"#);
        // Negative twin: unproven postcondition MUST report E_POSTCONDITION_UNPROVEN (NOT E_CONTRACT_UNSUPPORTED!)
        must_fail("i49_neg_unproven_not_unsupported", r#"
module i49_neg;
struct State { keys: MutSlice<u8>, seq: u64 }
fn shrink(sa: inout State) -> void effect(pure)
    requires(sa.keys.len >= 16u64)
    ensures(sa.keys.len >= 8u64)
{
    sa.keys = sa.keys[0u64..8u64];
}
fn take_bad(sa: inout State, flag: bool) -> void effect(pure)
    requires(sa.keys.len >= 16u64)
    ensures(sa.keys.len >= 16u64)
{
    if flag {
        shrink(sa);
    }
}
"#, "E_POSTCONDITION_UNPROVEN");
    }

    #[test]
    fn wave21_issue50_guard_lower_bound_propagates_to_diffs() {
        must_prove("i50_pos", r#"
module i50_pos;
fn need_end(doc: Slice<u8>, end: u64, len: u64) -> u8 effect(pure)
    requires(doc.len >= len)
    requires(end <= len)
    requires(end > 0u64)
{
    return doc[end - 1u64];
}
fn first_byte(wire: Slice<u8>, len: u64) -> u8 effect(pure)
    requires(wire.len >= len)
{
    if len == 0u64 { return 0u8; }
    return wire[0u64];
}
fn eighth_byte(doc: Slice<u8>, len: u64) -> u8 effect(pure)
    requires(doc.len >= len)
{
    if len < 12u64 { return 0u8; }
    let a: u8 = doc[7u64];
    let b: u8 = need_end(doc, 7u64, len);
    return a ^ b;
}
"#);
        must_fail("i50_neg", r#"
module i50_neg;
fn oob(doc: Slice<u8>, len: u64) -> u8 effect(pure)
    requires(doc.len >= len)
{
    if len < 7u64 { return 0u8; }
    return doc[7u64];
}
"#, "E_BOUNDS_UNPROVEN");
    }

    #[test]
    fn wave21_issue51_shift_transfer_soundness_and_negatives() {
        must_prove("i51_pos", r#"
module i51_pos;
fn lookup_shr(lut: Slice<u8>, v: u64) -> u8 effect(pure)
    requires(lut.len >= 16u64)
    requires(v < 256u64)
{
    let idx: u64 = v >> 4u64;
    return lut[idx];
}
fn lookup_shl(lut: Slice<u8>, v: u64) -> u8 effect(pure)
    requires(lut.len >= 64u64)
    requires(v < 16u64)
{
    let idx: u64 = v << 2u64;
    return lut[idx];
}
"#);
        // Negative 1: shift count k = 64 MUST stay conservative (x86 masks count % 64 == 0!)
        must_fail("i51_neg_shift64", r#"
module i51_neg64;
fn bad_shr64(lut: Slice<u8>, v: u64) -> u8 effect(pure)
    requires(lut.len >= 16u64)
    requires(v < 256u64)
{
    let idx: u64 = v >> 64u64;
    return lut[idx];
}
"#, "E_BOUNDS_UNPROVEN");
        // Negative 2: signed negative shift MUST stay conservative!
        must_fail("i51_neg_signed", r#"
module i51_negs;
fn bad_signed(x: i64) -> i64 effect(pure)
    requires(x < 256i64)
    ensures(result >= 0i64)
{
    return x >> 4i64;
}
"#, "E_POSTCONDITION_UNPROVEN");
    }

    #[test]
    fn wave21_issue53_var_ne_refines_le_to_lt() {
        must_prove("i53_pos", r#"
module i53_pos;
fn read_at_eq(doc: Slice<u8>, at: u64) -> u8 effect(pure)
    requires(at <= doc.len)
{
    if at == doc.len { return 0u8; }
    return doc[at];
}
fn read_at_ne(doc: Slice<u8>, at: u64) -> u8 effect(pure)
    requires(at <= doc.len)
{
    if at != doc.len {
        return doc[at];
    }
    return 0u8;
}
fn read_at_sym(doc: Slice<u8>, at: u64) -> u8 effect(pure)
    requires(at <= doc.len)
{
    if doc.len == at { return 0u8; }
    return doc[at];
}
"#);
        must_fail("i53_neg", r#"
module i53_neg;
fn read_bad(doc: Slice<u8>, at: u64) -> u8 effect(pure)
    requires(at <= doc.len)
{
    return doc[at];
}
"#, "E_BOUNDS_UNPROVEN");
    }

    #[test]
    fn wave21_issue56_all_six_requires_permutations_invariant() {
        let clauses = [
            "requires(doc.len >= len)",
            "requires(at <= end)",
            "requires(end <= len)",
        ];
        let perms = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let clauses4 = [
            "requires(doc.len >= len)",
            "requires(at + 4u64 <= end)",
            "requires(end <= len)",
        ];
        for (pi, p) in perms.iter().enumerate() {
            let src = format!(
                r#"
module i56_p{pi};
fn sum_span(doc: Slice<u8>, len: u64, at: u64, end: u64) -> u64 effect(pure)
    {c0}
    {c1}
    {c2}
{{
    let mut s: u64 = 0u64;
    let n: u64 = end - at;
    for i in 0..n {{
        let idx: u64 = at + i;
        if idx < end {{
            s = s +% (doc[idx] as u64);
        }}
    }}
    return s;
}}
fn sum4(doc: Slice<u8>, len: u64, at: u64, end: u64) -> u64 effect(pure)
    {d0}
    {d1}
    {d2}
{{
    let mut s: u64 = 0u64;
    for i in 0..4u64 {{
        s = s +% (doc[at + i] as u64);
    }}
    return s;
}}
"#,
                pi = pi,
                c0 = clauses[p[0]],
                c1 = clauses[p[1]],
                c2 = clauses[p[2]],
                d0 = clauses4[p[0]],
                d1 = clauses4[p[1]],
                d2 = clauses4[p[2]],
            );
            must_prove(&format!("i56_perm_{}", pi), &src);
        }
    }
}
