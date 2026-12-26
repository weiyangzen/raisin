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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DbmCacheState {
    Dirty,
    Consistent { node_count: usize, safe_phase2: bool },
    Inconsistent,
    Overflow,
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
    /// v0.9 (#12): Path-sensitive product definitions `dst -> (lhs, rhs)` invalidated on redef.
    pub mul_defs: FastMap<VReg, (VReg, VReg)>,
    /// v0.9 (#21): Aggregate field bindings `(agg_vreg, field_idx) -> field_vreg` for struct-field contracts.
    pub agg_fields: FastMap<(VReg, u32), VReg>,
    /// F02: Strict LIFO lease stack on this path
    pub lease_stack: Vec<VReg>,
    /// R3-3/F02: Active leased VRegs + backing regions (UNION at CFG join!)
    pub active_leases: FastSet<VReg>,
    pub leased_regions: RegionSet,
    /// R3-3/F02: Set true if incoming CFG paths disagree on `lease_stack`!
    pub lease_mismatch: bool,
    /// Opt-3: Dense per-VReg bitmask tracking which abstract maps mention `v` (sound over-approximation -> O(1) kill_vreg!).
    vreg_flags: Vec<u8>,
    /// Opt-3: Cached global DBM consistency verdict for current `diffs` state (invalidated on any `diffs` mutation).
    dbm_cache: Cell<DbmCacheState>,
    dbm_cached_len: Cell<usize>,
}

impl PartialEq for ProofEnv {
    fn eq(&self, other: &Self) -> bool {
        self.lease_mismatch == other.lease_mismatch
            && self.lease_stack == other.lease_stack
            && self.intervals == other.intervals
            && self.nonzero == other.nonzero
            && self.diffs == other.diffs
            && self.slice_lens == other.slice_lens
            && self.region_origins == other.region_origins
            && self.stale_handles == other.stale_handles
            && self.provs == other.provs
            && self.disjoint_pairs == other.disjoint_pairs
            && self.iv_stride == other.iv_stride
            && self.base_aligned64 == other.base_aligned64
            && self.cmp_defs == other.cmp_defs
            && self.product_bounds == other.product_bounds
            && self.mul_defs == other.mul_defs
            && self.agg_fields == other.agg_fields
            && self.active_leases == other.active_leases
            && self.leased_regions == other.leased_regions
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

    /// v0.9 (#12): Prove monotone row-major index `0 <= y * w + x < bound_v <= u64::MAX`
    /// from an established non-wrapping mathematical `ProductBound(rows, cols, bound_v)`.
    fn prove_row_major_bound(&self, y: VReg, w: VReg, x: VReg, legacy_prover: bool) -> Option<VReg> {
        if self.product_bounds.is_empty() {
            return None;
        }
        let y_nonneg = self.intervals.get(&y).is_some_and(|iv| iv.lo >= 0);
        let x_nonneg = self.intervals.get(&x).is_some_and(|iv| iv.lo >= 0);
        if !y_nonneg || !x_nonneg {
            return None;
        }
        // `0 <= x < w` automatically implies `w >= 1` (`w > 0`)!
        if !self.proves_diff_mode(x, w, -1, legacy_prover) {
            return None;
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
                    return Some(bound_v);
                }
            }
        }
        None
    }

    /// v0.9 (#12): Prove `a * b <= bound_v <= u64::MAX` (non-wrapping multiplication overflow safety).
    fn prove_product_le_bound(&self, a: VReg, b: VReg, legacy_prover: bool) -> Option<(VReg, bool)> {
        if self.product_bounds.is_empty() {
            return None;
        }
        let a_nonneg = self.intervals.get(&a).is_some_and(|iv| iv.lo >= 0);
        let b_nonneg = self.intervals.get(&b).is_some_and(|iv| iv.lo >= 0);
        if !a_nonneg || !b_nonneg {
            return None;
        }
        for &(r_lim, c_lim, bound_v) in &self.product_bounds {
            let bound_fits_u64 = self.intervals.get(&bound_v).is_some_and(|iv| iv.hi <= u64::MAX as i128);
            if !bound_fits_u64 {
                continue;
            }
            for (rows, cols) in [(r_lim, c_lim), (c_lim, r_lim)] {
                if self.proves_diff_mode(a, rows, 0, legacy_prover)
                    && self.proves_diff_mode(b, cols, 0, legacy_prover)
                {
                    let strictly_less = self.proves_diff_mode(a, rows, -1, legacy_prover)
                        && self.intervals.get(&b).is_some_and(|iv| iv.lo >= 1);
                    return Some((bound_v, strictly_less));
                }
            }
        }
        None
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
            self.region_origins.remove(&dst);
            self.stale_handles.remove(&dst);
            self.provs.remove(&dst);
            self.disjoint_pairs.retain(|&(a, b)| a != dst && b != dst);
            self.iv_stride.remove(&dst);
            self.base_aligned64.remove(&dst);
            self.cmp_defs.retain(|&c, cd| c != dst && cd.lhs != dst && cd.rhs != dst);
            self.product_bounds.retain(|&(a, b, bv)| a != dst && b != dst && bv != dst);
            self.mul_defs.retain(|&m, &mut (a, b)| m != dst && a != dst && b != dst);
            self.agg_fields.retain(|&(ag, _), &mut fv| ag != dst && fv != dst);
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
        if (fl & FLAG_SLICE_LEN) != 0 && !self.slice_lens.is_empty() {
            self.slice_lens.retain(|&s, l| s != dst && *l != dst);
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
            if !self.mul_defs.is_empty() {
                self.mul_defs.retain(|&m, &mut (a, b)| m != dst && a != dst && b != dst);
            }
            if !self.agg_fields.is_empty() {
                self.agg_fields.retain(|&(ag, _), &mut fv| ag != dst && fv != dst);
            }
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

    /// Opt-3: In-place finite-height lattice meet returning `true` iff `self` changed (zero allocations on steady state!).
    fn meet_in_place(&mut self, other: &Self) -> bool {
        let mut changed = false;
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
        self.diffs.retain(|e, c1| {
            if let Some(&c2) = other.diffs.get(e) {
                let m = (*c1).max(c2);
                if m != *c1 {
                    *c1 = m;
                    diffs_changed = true;
                }
                true
            } else {
                diffs_changed = true;
                false
            }
        });
        if diffs_changed {
            self.invalidate_dbm_cache();
            changed = true;
        }

        let before_sl = self.slice_lens.len();
        self.slice_lens.retain(|s, l1| other.slice_lens.get(s) == Some(l1));
        if self.slice_lens.len() != before_sl { changed = true; }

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

        let before_md = self.mul_defs.len();
        self.mul_defs.retain(|m, md1| other.mul_defs.get(m) == Some(md1));
        if self.mul_defs.len() != before_md { changed = true; }

        let before_af = self.agg_fields.len();
        self.agg_fields.retain(|k, f1| other.agg_fields.get(k) == Some(f1));
        if self.agg_fields.len() != before_af { changed = true; }

        for &v in &other.active_leases {
            if self.active_leases.insert(v) { changed = true; }
        }
        if self.leased_regions.union_in_place(&other.leased_regions) {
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

    /// Opt-3: In-place monotone widening returning `true` iff `self` changed.
    fn widen_in_place(&mut self, next: &Self) -> bool {
        let mut changed = false;
        self.intervals.retain(|&k, iv_old| {
            if let Some(&iv_new) = next.intervals.get(&k) {
                let lo = if iv_new.lo < iv_old.lo { Interval::TOP.lo } else { iv_old.lo };
                let hi = if iv_new.hi > iv_old.hi { Interval::TOP.hi } else { iv_old.hi };
                let widened = Interval { lo, hi };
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

        // Drop any diff edge missing in `next` or that grew looser (`next_c > old_c`)
        let before_df = self.diffs.len();
        self.diffs.retain(|e, old_c| next.diffs.get(e).is_some_and(|&c2| c2 <= *old_c));
        if self.diffs.len() != before_df {
            self.invalidate_dbm_cache();
            changed = true;
        }

        let before_sl = self.slice_lens.len();
        self.slice_lens.retain(|s, l1| next.slice_lens.get(s) == Some(l1));
        if self.slice_lens.len() != before_sl { changed = true; }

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

        let before_md = self.mul_defs.len();
        self.mul_defs.retain(|m, md1| next.mul_defs.get(m) == Some(md1));
        if self.mul_defs.len() != before_md { changed = true; }

        let before_af = self.agg_fields.len();
        self.agg_fields.retain(|k, f1| next.agg_fields.get(k) == Some(f1));
        if self.agg_fields.len() != before_af { changed = true; }

        for &v in &next.active_leases {
            if self.active_leases.insert(v) { changed = true; }
        }
        if self.leased_regions.union_in_place(&next.leased_regions) {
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

    /// Opt-3: In-place hard top-widen returning `true` iff `self` changed.
    fn widen_to_top_in_place(&mut self, next: &Self) -> bool {
        let mut changed = self.meet_in_place(next);
        for iv in self.intervals.values_mut() {
            if *iv != Interval::TOP {
                *iv = Interval::TOP;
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
            let mut overflow = false;
            for (&(u, v), &w) in &self.diffs {
                if !in_dbm_range(w) {
                    overflow = true;
                    break;
                }
                let aw = w.abs();
                if aw > max_abs_w { max_abs_w = aw; }
                if w < 0 { has_neg = true; }
                let ui = *node_idx.entry(u).or_insert_with(|| { let i = nodes.len(); nodes.push(u); i });
                let vi = *node_idx.entry(v).or_insert_with(|| { let i = nodes.len(); nodes.push(v); i });
                if nodes.len() > 128 {
                    overflow = true;
                    break;
                }
                edges.push((ui, vi, w));
            }
            if overflow {
                DbmCacheState::Overflow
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

    /// Opt-3: Cached-consistency + 1-hop + direct-interval fast path for boolean DBM entailment.
    pub fn proves_diff_fast(&self, a: VReg, b: VReg, limit: i128) -> bool {
        if !in_dbm_range(limit) {
            return false;
        }
        match self.ensure_dbm_consistent() {
            DbmCacheState::Inconsistent | DbmCacheState::Overflow | DbmCacheState::Dirty => false,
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
        let Some(&len_v) = self.slice_lens.get(&base) else { return false; };
        let non_neg = self.intervals.get(&idx).map(|iv| iv.lo >= 0).unwrap_or(false);
        if !non_neg { return false; }
        self.proves_diff_mode(idx, len_v, -width, legacy_prover)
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
    struct_layouts: std::collections::BTreeMap<String, MirStructLayout>,
    fn_resets: Vec<Vec<usize>>,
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
    let mut has_any_arena = false;

    for (fi, f) in module.funcs.iter().enumerate() {
        fn_id_map.insert(f.name.clone(), fi);
        fn_effects.push(f.effect);
        let mut io_flags = Vec::with_capacity(f.params.len());
        let mut val_io_flags = Vec::with_capacity(f.params.len());
        let mut p_inouts = Vec::with_capacity(f.params.len());
        for p in &f.params {
            if matches!(p.ty, MirType::Arena(_)) { has_any_arena = true; }
            io_flags.push(p.is_inout && (p.ty.is_slice_like() || matches!(p.ty, MirType::Table { .. } | MirType::Arena(_))));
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

    // Dense Vec-indexed transitive arena-reset summary (skipped completely with 0 allocations when no Arenas exist!)
    let mut fn_resets: Vec<Vec<usize>> = vec![Vec::new(); nfuncs];
    if has_any_arena {
        let mut fn_resets_sets: Vec<HashSet<usize>> = vec![HashSet::new(); nfuncs];
        let mut fn_arena_aliases: Vec<HashMap<VReg, HashSet<usize>>> = Vec::with_capacity(nfuncs);
        for (fi, f) in module.funcs.iter().enumerate() {
            let mut amap: HashMap<VReg, HashSet<usize>> = HashMap::new();
            for (pi, p) in f.params.iter().enumerate() {
                if matches!(p.ty, MirType::Arena(_)) {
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
                                    if matches!(f.vreg_types[*d as usize], MirType::Arena(_)) =>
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
                for bb in &f.blocks {
                    for inst in &bb.insts {
                        match inst {
                            MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } => {
                                if let Some(pis) = amap.get(arena) {
                                    rset.extend(pis.iter().copied());
                                }
                            }
                            MirInst::Call { callee, args, is_extern, .. } if *is_extern || !fn_id_map.contains_key(callee) => {
                                for &arg_v in args {
                                    if let Some(pis) = amap.get(&arg_v) {
                                        rset.extend(pis.iter().copied());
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
                            }
                        }
                    }
                }
                for pi in newly_reset {
                    if fn_resets_sets[fi].insert(pi) { changed_r = true; }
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
        struct_layouts: module.struct_layouts.clone(),
        fn_resets,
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
            | MirInst::BitCtz64 { .. } | MirInst::SimdEqMaskU8 { .. } | MirInst::Prefetch { .. }
            | MirInst::Unary { op: UnaryOp::Neg, .. }
            | MirInst::MemCopy { .. }
            | MirInst::Sha256Compress { .. }
            | MirInst::ChaCha20Xor { .. }
            | MirInst::Poly1305Blocks { .. }
            | MirInst::Crc32Slice { .. }
            | MirInst::AeadChaCha20Poly1305 { .. }
            | MirInst::Call { .. } | MirInst::ArenaInit { .. } | MirInst::ArenaAllocSlice { .. }
            | MirInst::ArenaAllocTable { .. } | MirInst::ArenaReset { .. } | MirInst::ArenaDestroy { .. } | MirInst::LeaseEnter { .. }
            | MirInst::LeaseExit { .. } | MirInst::SliceLen { .. } | MirInst::DisjointCheck { .. }
            | MirInst::RodataSlice { .. } | MirInst::SubSlice { .. } | MirInst::OsCall { .. }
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
        if legacy_prover || (env.get_flag(v) & FLAG_DIFF) != 0 {
            let aliases: Vec<VReg> = env.diffs.iter()
                .filter(|&(&(a, b), &c)| a == v && c == 0 && env.diffs.get(&(b, v)) == Some(&0))
                .map(|(&(_, b), _)| b)
                .collect();
            for al in aliases {
                let acur = env.intervals.get(&al).copied().unwrap_or(Interval::TOP);
                let alo = new_lo.map_or(acur.lo, |l| acur.lo.max(l));
                let ahi = new_hi.map_or(acur.hi, |h| acur.hi.min(h));
                env.insert_interval(al, Interval { lo: alo, hi: ahi });
                if alo > 0 || ahi < 0 { env.insert_nonzero(al); }
            }
        }
    };
    let li = env.intervals.get(&cmp.lhs).copied();
    let ri = env.intervals.get(&cmp.rhs).copied();
    match eff_op {
        BinOp::Lt => {
            env.set_diff(cmp.lhs, cmp.rhs, -1);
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
            env.set_diff(cmp.lhs, cmp.rhs, 0);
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
            env.set_diff(cmp.rhs, cmp.lhs, -1);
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
            env.set_diff(cmp.rhs, cmp.lhs, 0);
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
            env.set_diff(cmp.lhs, cmp.rhs, 0);
            env.set_diff(cmp.rhs, cmp.lhs, 0);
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
            if ri.map_or(false, |r| r.lo == 0 && r.hi == 0) {
                env.insert_nonzero(cmp.lhs);
            }
            if li.map_or(false, |l| l.lo == 0 && l.hi == 0) {
                env.insert_nonzero(cmp.rhs);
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
        && ri.lo == ri.hi
        && match op {
            BinOp::Add | BinOp::AddWrap => true,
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
    let lhs_stride = if matches!(op, BinOp::Mul | BinOp::MulWrap) {
        env.iv_stride.get(&lhs).copied()
    } else {
        None
    };
    // v0.9 (#12): Snapshot row-major / monotone product proofs BEFORE killing `dst` (in case `dst` aliases an operand!).
    let row_major_bound = if matches!(op, BinOp::Add | BinOp::AddWrap) && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8) {
        let try_pair = |mul_v: VReg, add_v: VReg| -> Option<VReg> {
            let (ma, mb) = env.mul_defs.get(&mul_v).copied()?;
            env.prove_row_major_bound(ma, mb, add_v, legacy_prover)
                .or_else(|| env.prove_row_major_bound(mb, ma, add_v, legacy_prover))
        };
        try_pair(lhs, rhs).or_else(|| try_pair(rhs, lhs))
    } else {
        None
    };
    let mul_le_bound = if matches!(op, BinOp::Mul | BinOp::MulWrap) && matches!(ty, PrimType::U64 | PrimType::U32 | PrimType::U8) {
        env.prove_product_le_bound(lhs, rhs, legacy_prover)
            .or_else(|| env.prove_product_le_bound(rhs, lhs, legacy_prover))
    } else {
        None
    };
    let nonneg_operands = li.lo >= 0 && ri.lo >= 0;
    // Kill stale facts on dst BEFORE storing new ones (F01.a)!
    env.kill_vreg_mode(dst, legacy_prover);

    if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) && lhs != dst && rhs != dst {
        env.insert_cmp_def(dst, CmpDef { op, lhs, rhs });
    }

    match op {
        BinOp::Add | BinOp::AddWrap => {
            if let Some(bound_v) = row_major_bound {
                if let Some((plo, phi)) = prim_bounds(ty) {
                    // v0.10 (S3): Strictly require `bound_iv.hi <= phi` (NO tautological `.min(phi)`/`unwrap_or(phi)`!).
                    if let Some(b_iv) = env.intervals.get(&bound_v).copied() {
                        if b_iv.hi <= phi {
                            let res_hi = b_iv.hi.saturating_sub(1).max(0);
                            let res_iv = Interval { lo: plo.max(0), hi: res_hi };
                            env.insert_interval(dst, res_iv);
                            env.set_diff(dst, bound_v, -1);
                            return (Some(res_iv), true);
                        }
                    }
                }
            }
            let lo = li.lo.checked_add(ri.lo).unwrap_or(Interval::TOP.lo);
            let hi = li.hi.checked_add(ri.hi).unwrap_or(Interval::TOP.hi);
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
                        for (k, d) in lhs_diffs {
                            if let Some(d2) = d.checked_add(c) { env.set_diff(dst, k, d2); }
                        }
                    }
                    return (Some(Interval { lo, hi }), true);
                } else {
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
            if lo < 0 && env.proves_diff_mode(rhs, lhs, 0, legacy_prover) {
                lo = 0;
            }
            if let Some((plo, phi)) = prim_bounds(ty) {
                let fits = lo >= plo && hi <= phi;
                if fits {
                    env.insert_interval(dst, Interval { lo, hi });
                    if lo > 0 || hi < 0 { env.insert_nonzero(dst); }
                    if ri.lo == ri.hi && ri.lo >= 0 {
                        if lhs != dst {
                            env.set_diff(dst, lhs, -ri.lo);
                            env.set_diff(lhs, dst, ri.lo);
                        }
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
            if let Some((bound_v, strictly_less)) = mul_le_bound {
                if let Some((plo, phi)) = prim_bounds(ty) {
                    // v0.10 (S3): Strictly require `bound_iv.hi <= phi` (NO `.min(phi)`/`unwrap_or(phi)`!).
                    if let Some(b_iv) = env.intervals.get(&bound_v).copied() {
                        if b_iv.hi <= phi {
                            let res_hi = if strictly_less { b_iv.hi.saturating_sub(1).max(0) } else { b_iv.hi };
                            let res_iv = Interval { lo: plo.max(0), hi: res_hi };
                            env.insert_interval(dst, res_iv);
                            env.set_diff(dst, bound_v, if strictly_less { -1 } else { 0 });
                            if op == BinOp::Mul && nonneg_operands && lhs != dst && rhs != dst {
                                env.insert_product_bound(lhs, rhs, dst);
                            }
                            return (Some(res_iv), true);
                        }
                    }
                }
            }
            let mi = interval_mul_checked(li, ri);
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

fn prove_fn(
    f: &mut MirFn,
    tables: &InterprocTables,
    legacy_prover: bool,
    summary: &mut ProofSummary,
    errs: &mut Vec<Diagnostic>,
) {
    if f.blocks.is_empty() { return; }

    // v0.9 (#16, #21): Pre-assign dense deterministic synthetic VRegs for struct parameter fields
    // and slice-returning call lengths so fixpoint convergence is strictly monotone and O(1) in `vreg_flags`.
    let mut next_synth = f.vreg_types.len() as VReg;
    let mut call_ret_lens: FastMap<VReg, VReg> = FastMap::default();
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::Call { dst: Some(d), ret_ty, .. } = inst {
                if ret_ty.is_slice_like() || matches!(ret_ty, MirType::Table { .. }) {
                    call_ret_lens.entry(*d).or_insert_with(|| {
                        let lv = next_synth;
                        next_synth += 1;
                        lv
                    });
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

    // v0.9 (#11): Reject untranslatable contract shapes explicitly instead of silently dropping them,
    // and run 2 ingestion passes so transitive bounds (`t.len >= n` then `n >= 64`) propagate regardless of order (#12).
    for req in &f.requires {
        if !is_contract_supported(req, &name_to_vreg, &name_to_len) {
            errs.push(Diagnostic::err(
                "E_CONTRACT_UNSUPPORTED",
                format!("unsupported requires contract shape in function '{}'", f.name),
                f.span,
            ));
        }
    }
    for _ in 0..2 {
        for req in &f.requires {
            ingest_contract(req, &name_to_vreg, &name_to_len, &mut entry_env);
        }
    }

    let mut local_arenas = RegionSet::default();
    let mut loop_iv_bounds: FastMap<BlockId, (VReg, VReg, VReg, i64, bool)> = FastMap::default();
    for b in &f.blocks {
        for inst in &b.insts {
            match inst {
                MirInst::ArenaInit { region_name, .. } => {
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

        transfer_block_readonly(&f.blocks[bi], &f.vreg_types, tables, &call_ret_lens, &mut regions, legacy_prover, &mut env);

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
                if let Some(&ti) = id_to_idx.get(&then_bb) { succs.push((ti, then_env)); }
                if let Some(&ei) = id_to_idx.get(&else_bb) { succs.push((ei, else_env)); }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }

        for (si, edge_env) in succs {
            let is_header = loop_header_ids.contains(&f.blocks[si].id) || si <= bi;
            if legacy_prover {
                let merged = match &in_states[si] {
                    None => edge_env,
                    Some(prev) => {
                        if visit_count[si] >= 64 {
                            prev.widen_to_top(&edge_env)
                        } else if is_header && visit_count[si] >= 2 {
                            prev.widen(&edge_env)
                        } else {
                            prev.meet(&edge_env)
                        }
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
                            prev.widen_to_top_in_place(&edge_env)
                        } else if is_header && visit_count[si] >= 2 {
                            prev.widen_in_place(&edge_env)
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
        let Some(mut env) = (if legacy_prover { in_states[bi].clone() } else { in_states[bi].take() }) else { continue; };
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
        for ii in 0..inst_count {
            let inst = &mut f.blocks[bi].insts[ii];
            match inst {
                MirInst::Unary { dst, op: UnaryOp::Neg, src, ty } => {
                    // v0.10 (S5): Unary `-x` has two's-complement semantics (no separate unary `-%` syntax),
                    // so soundly widen to `[plo, phi]` whenever `INT_MIN` is possible (`siv.lo <= plo`) and
                    // propagate exact negated `[-hi, -lo]` only when proven strictly above `INT_MIN`!
                    let src_iv = env.intervals.get(src).copied();
                    env.kill_vreg_mode(*dst, legacy_prover);
                    if let Some((plo, phi)) = prim_bounds(*ty) {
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
                MirInst::Binary { dst, op, lhs, rhs, ty, no_overflow_proven } => {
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
                                errs.push(Diagnostic::err(
                                    "E_ARITH_OVERFLOW",
                                    format!("non-wrapping {:?} op [{}, {}] not proven within [{}, {}] in @verify(strict)", ty, iv.lo, iv.hi, plo, phi),
                                    f.span,
                                ).with_hint("Use `+%`, `-%`, `*%` for wrapping arithmetic or add `requires(...)` bounds."));
                            }
                        }
                        BinOp::Div | BinOp::Rem => {
                            let mut div_safe = true;
                            if ty.is_int() {
                                let may_be_zero = ri.contains_zero() && !rhs_nz;
                                if may_be_zero {
                                    div_safe = false;
                                    if f.verify_mode == VerifyMode::Strict {
                                        errs.push(Diagnostic::err(
                                            "E_DIV_BY_ZERO_POSSIBLE",
                                            "divisor not statically proven non-zero in @verify(strict)",
                                            f.span,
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
                                                    f.span,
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
                MirInst::ArenaReset { arena, region_name, span } | MirInst::ArenaDestroy { arena, region_name, span } => {
                    // F02: Resolve ALL dynamic region origins from `env.region_origins[arena]`, NOT just static region_name!
                    let mut targets = env.region_origins.get(arena).cloned().unwrap_or_default();
                    let rn_set = regions.intern(region_name);
                    targets.union_in_place(&rn_set);
                    let lease_hit = env.active_leases.contains(arena)
                        || env.lease_stack.contains(arena)
                        || targets.intersects(&env.leased_regions);
                    if lease_hit {
                        errs.push(Diagnostic::err("E_LEASE_RESET", format!("cannot reset leased arena '{}'", region_name), *span));
                    }
                    // R3-2/F01/F02: Finite freshness invalidation across ALL aliased regions!
                    env.invalidate_region_set(&targets, Some(*arena));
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
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            "memory access index not statically proven in bounds [0, len) in @verify(strict)",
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
                        errs.push(Diagnostic::err(
                            "E_BOUNDS_UNPROVEN",
                            "memory store index not statically proven in bounds [0, len) in @verify(strict)",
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
                MirInst::AeadChaCha20Poly1305 { dst, key, nonce, aad, inp, out, tag, span, .. } => {
                    for (label, vr) in [("key", *key), ("nonce", *nonce), ("aad", *aad), ("inp", *inp), ("out", *out), ("tag", *tag)] {
                        if let Some(rn) = env.is_handle_reset(vr, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("crypto::aead_chacha20_poly1305 {} @{} handle used after arena.reset()", label, rn),
                                *span,
                            ));
                        }
                    }
                    env.kill_vreg_mode(*dst, legacy_prover);
                    env.insert_interval(*dst, Interval { lo: -22, hi: i64::MAX as i128 });
                }
                MirInst::OsCall { dst, args, span, .. } => {
                    if effect_rank(EffectKind::Io) > effect_rank(f.effect) {
                        errs.push(Diagnostic::err(
                            "E_EFFECT_VIOLATION",
                            format!("function '{}' ({:?}) cannot invoke os syscall requiring effect(io)", f.name, f.effect),
                            *span,
                        ));
                    }
                    for &a in args.iter() {
                        if let Some(rn) = env.is_handle_reset(a, &regions) {
                            errs.push(Diagnostic::err(
                                "E_ARENA_USE_AFTER_RESET",
                                format!("stale @{} handle passed to os syscall after arena.reset()", rn),
                                *span,
                            ));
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
                MirInst::InoutWriteBack { val, .. } => {
                    if let Some(rn) = env.is_handle_reset(*val, &regions) {
                        errs.push(Diagnostic::err(
                            "E_ARENA_USE_AFTER_RESET",
                            format!("stale @{} handle written back through inout struct", rn),
                            f.span,
                        ));
                    }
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
                                    if !check_contract_entailed(req, &c_vars, &c_lens, &env, legacy_prover) {
                                        errs.push(Diagnostic::err(
                                            "E_PRECONDITION_UNPROVEN",
                                            format!("caller '{}' failed to prove precondition of '{}'", f.name, callee),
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
                                            errs.push(Diagnostic::err("E_LEASE_RESET", format!("callee '{}' resets leased arena '{}'", callee, regions.first_name(&reset_rs)), *span));
                                        }
                                        env.invalidate_region_set(&reset_rs, Some(arg_v));
                                    }
                                }
                            }
                            let inouts = &tables.fn_inout_flags[cid];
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
                                            format!("aliasing Arena passed to multiple arena params of '{}' with inout exclusivity", callee),
                                            *span,
                                        ));
                                    }
                                }
                            }
                            // v0.4 (Issue #2): Kill caller DBM/interval/nonzero facts for every value-inout arg!
                            // Callee can arbitrarily mutate `x: inout u64` / `enum` / `struct`, so prior
                            // facts like `x == 0` MUST NOT survive across the call.
                            let val_inouts = &tables.fn_value_inout_flags[cid];
                            for (i, &arg_v) in args.iter().enumerate() {
                                if val_inouts.get(i).copied().unwrap_or(false) {
                                    env.kill_vreg_mode(arg_v, legacy_prover);
                                    if let Some(MirType::Prim(pt)) = f.vreg_types.get(arg_v as usize) {
                                        if let Some((lo, hi)) = prim_bounds(*pt) {
                                            env.insert_interval(arg_v, Interval { lo, hi });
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
                        }
                        if !inherited_origins.is_empty() {
                            env.set_region_origins(*d, inherited_origins);
                        }
                        if let Some(&ret_lv) = call_ret_lens.get(d) {
                            env.insert_slice_len(*d, ret_lv);
                            env.insert_interval(ret_lv, Interval::U64_CANON);
                        }
                    }
                    // v0.9 (#16): Inject verified callee `ensures(...)` into caller `ProofEnv`!
                    if !*is_extern {
                        if let Some(cid) = callee_id {
                            if !tables.fn_ensures[cid].is_empty() {
                                let ret_lv = dst.and_then(|d| call_ret_lens.get(&d).copied());
                                let (e_vars, e_lens) = build_call_contract_maps(cid, args, *dst, ret_lv, tables, &env, true);
                                for _ in 0..2 {
                                    for ens in &tables.fn_ensures[cid] {
                                        ingest_contract(ens, &e_vars, &e_lens, &mut env);
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {
                    transfer_single_inst_non_diag(inst, &f.vreg_types, &mut regions, legacy_prover, &mut env);
                }
            }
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
                // v0.10 (S2-ext2): Exclude inout parameters and their struct-field bindings from callee-side
                // entry `name_to_vreg` so postconditions cannot verify against stale pre-mutation fields!
                let mut e_vars = name_to_vreg.clone();
                let mut e_lens = name_to_len.clone();
                for p in &f.params {
                    if p.is_inout {
                        e_vars.remove(&p.name);
                        e_lens.remove(&p.name);
                        if let MirType::Struct(ref sn) = p.ty {
                            if let Some(layout) = tables.struct_layouts.get(sn) {
                                for (fname, _) in &layout.fields {
                                    let key = format!("{}.{}", p.name, fname);
                                    e_vars.remove(&key);
                                    e_lens.remove(&key);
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
                }
                for ens in &f.ensures {
                    if !is_contract_supported(ens, &e_vars, &e_lens) {
                        errs.push(Diagnostic::err(
                            "E_CONTRACT_UNSUPPORTED",
                            format!("unsupported ensures contract shape in function '{}'", f.name),
                            f.span,
                        ));
                    } else if !check_contract_entailed(ens, &e_vars, &e_lens, &env, legacy_prover) {
                        errs.push(Diagnostic::err(
                            "E_POSTCONDITION_UNPROVEN",
                            format!("function '{}' failed to prove declared postcondition at return", f.name),
                            f.span,
                        ));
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
    });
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

    // Exact view length `len_dst = hi - lo` (v0.10 P3: also consult direct/1-hop DBM edge `lo - hi <= -k`!)
    env.insert_slice_len(dst, len_dst);
    let mut sub_lo = lo_iv.hi.checked_neg().and_then(|nl| hi_iv.lo.checked_add(nl)).unwrap_or(0).max(0);
    if let Some(&d_lh) = env.diffs.get(&(lo, hi)) {
        if d_lh <= 0 {
            if let Some(min_len) = d_lh.checked_neg() {
                sub_lo = sub_lo.max(min_len);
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
    (proven_ok, aligned_ok, root_prov)
}

fn transfer_block_readonly(
    bb: &MirBlock,
    vreg_types: &[MirType],
    tables: &InterprocTables,
    call_ret_lens: &FastMap<VReg, VReg>,
    regions: &mut RegionInterner,
    legacy_prover: bool,
    env: &mut ProofEnv,
) {
    for inst in &bb.insts {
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
            | MirInst::AeadChaCha20Poly1305 { dst, .. } => {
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
            MirInst::OsCall { dst, .. } => {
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
                        let val_inouts = &tables.fn_value_inout_flags[cid];
                        for (i, &arg_v) in args.iter().enumerate() {
                            if val_inouts.get(i).copied().unwrap_or(false) {
                                env.kill_vreg_mode(arg_v, legacy_prover);
                                if let Some(MirType::Prim(pt)) = vreg_types.get(arg_v as usize) {
                                    if let Some((lo, hi)) = prim_bounds(*pt) {
                                        env.insert_interval(arg_v, Interval { lo, hi });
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
                    }
                    if !inherited_origins.is_empty() {
                        env.set_region_origins(*d, inherited_origins);
                    }
                    if let Some(&ret_lv) = call_ret_lens.get(d) {
                        env.insert_slice_len(*d, ret_lv);
                        env.insert_interval(ret_lv, Interval::U64_CANON);
                    }
                }
                if !*is_extern {
                    if let Some(&cid) = tables.fn_id_map.get(callee) {
                        if !tables.fn_ensures[cid].is_empty() {
                            let ret_lv = dst.and_then(|d| call_ret_lens.get(&d).copied());
                            let (e_vars, e_lens) = build_call_contract_maps(cid, args, *dst, ret_lv, tables, env, true);
                            for _ in 0..2 {
                                for ens in &tables.fn_ensures[cid] {
                                    ingest_contract(ens, &e_vars, &e_lens, env);
                                }
                            }
                        }
                    }
                }
            }
            other => transfer_single_inst_non_diag(other, vreg_types, regions, legacy_prover, env),
        }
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
                if cd.lhs != *dst && cd.rhs != *dst {
                    let inv_op = match cd.op {
                        BinOp::Lt => BinOp::Ge,
                        BinOp::Le => BinOp::Gt,
                        BinOp::Gt => BinOp::Le,
                        BinOp::Ge => BinOp::Lt,
                        BinOp::Eq => BinOp::Ne,
                        BinOp::Ne => BinOp::Eq,
                        other => other,
                    };
                    env.insert_cmp_def(*dst, CmpDef { op: inv_op, lhs: cd.lhs, rhs: cd.rhs });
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
        MirInst::Unary { dst, op: UnaryOp::Neg, src, ty } => {
            let src_iv = env.intervals.get(src).copied();
            env.kill_vreg_mode(*dst, legacy_prover);
            if let Some((plo, phi)) = prim_bounds(*ty) {
                if let Some(siv) = src_iv {
                    let nlo = siv.hi.checked_neg().unwrap_or(Interval::TOP.lo);
                    let nhi = siv.lo.checked_neg().unwrap_or(Interval::TOP.hi);
                    if nlo >= plo && nhi <= phi {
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
        MirInst::SimdEqMaskU8 { dst, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            env.insert_interval(*dst, Interval { lo: 0, hi: u64::MAX as i128 });
        }
        MirInst::Prefetch { .. } => {}
        MirInst::ConstFloat { dst, .. }
        | MirInst::Unary { dst, .. }
        | MirInst::SimdBroadcast { dst, .. } | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. } | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. } | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
        }
        MirInst::Cast { dst, src, from, to } => {
            let src_iv = env.intervals.get(src).copied();
            env.kill_vreg_mode(*dst, legacy_prover);
            if from.is_int() && to.is_int() {
                if let Some((plo, phi)) = prim_bounds(*to) {
                    if let Some(siv) = src_iv {
                        if siv.lo >= plo && siv.hi <= phi {
                            env.insert_interval(*dst, siv);
                            if siv.lo > 0 || siv.hi < 0 { env.insert_nonzero(*dst); }
                            return;
                        }
                    }
                    env.insert_interval(*dst, Interval { lo: plo, hi: phi });
                }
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
        MirInst::Copy { dst, src, .. } => {
            if *dst == *src { return; }
            let iv = env.intervals.get(src).copied();
            let nz = env.nonzero.contains(src);
            let lv = env.slice_lens.get(src).copied();
            let ro = env.region_origins.get(src).cloned();
            let stale = env.stale_handles.contains(src);
            let pr = env.provs.get(src).copied();
            let al = env.base_aligned64.contains(src);
            let st = env.iv_stride.get(src).copied();
            // R3-2/F01.a + v0.9 (#16): Copy BOTH outgoing `(src, b)` and incoming `(a, src)` diffs
            // (excluding self-edges with `dst`) so two-way equalities like `orig == n == n_entry` survive `kill_vreg(n)`!
            let diffs_out: Vec<(VReg, i128)> = if legacy_prover || (env.get_flag(*src) & FLAG_DIFF) != 0 {
                env.diffs.iter()
                    .filter(|((a, b), _)| a == src && b != dst)
                    .map(|((_, b), &c)| (*b, c))
                    .collect()
            } else {
                Vec::new()
            };
            let diffs_in: Vec<(VReg, i128)> = if legacy_prover || (env.get_flag(*src) & FLAG_DIFF) != 0 {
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
            if let Some(v) = ro { env.set_region_origins(*dst, v); }
            if stale { env.insert_stale(*dst); }
            if let Some(v) = pr { env.insert_prov(*dst, v); }
            if al { env.insert_aligned64(*dst); }
            if let Some(v) = st { env.insert_iv_stride(*dst, v); }
            for (b, c) in diffs_out { env.set_diff(*dst, b, c); }
            for (a, c) in diffs_in { env.set_diff(a, *dst, c); }
            env.set_diff(*dst, *src, 0);
            env.set_diff(*src, *dst, 0);
        }
        MirInst::SliceLen { dst, slice } => {
            let existing = env.slice_lens.get(slice).copied();
            let existing_iv = existing.and_then(|lv| env.intervals.get(&lv).copied());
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
        MirInst::ArenaInit { dst, region_name, .. } => {
            env.kill_vreg_mode(*dst, legacy_prover);
            let rs = regions.intern(region_name);
            env.insert_region_origin(*dst, &rs);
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
        }
        MirInst::AggregateGet { dst, agg, field_idx, .. } => {
            let agg_origins = env.region_origins.get(agg).cloned();
            let agg_stale = env.stale_handles.contains(agg);
            // v0.9 (#21): Inherit exact abstract facts from `env.agg_fields[(agg, field_idx)]`
            // (populated for struct params at entry and by `AggregateMake`)!
            let src_fv = env.agg_fields.get(&(*agg, *field_idx)).copied();
            let src_iv = src_fv.and_then(|fv| env.intervals.get(&fv).copied());
            let src_nz = src_fv.is_some_and(|fv| env.nonzero.contains(&fv));
            let src_lv = src_fv.and_then(|fv| env.slice_lens.get(&fv).copied());
            let src_diffs: Vec<(VReg, i128)> = if let Some(fv) = src_fv {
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
                for (b, c) in src_diffs { env.set_diff(*dst, b, c); }
                if fv != *dst {
                    env.set_diff(*dst, fv, 0);
                    env.set_diff(fv, *dst, 0);
                }
            } else if let Some(MirType::Prim(pt)) = vreg_types.get(*dst as usize) {
                if let Some((lo, hi)) = prim_bounds(*pt) {
                    env.insert_interval(*dst, Interval { lo, hi });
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
    // v0.10 (S2): Collect ALL mutated VRegs at this call site (`inout` args + `ret_dst` + `ret_len`)
    // so aliasing `sneak(x, x)` or `x = f(x)` NEVER binds a by-value param in `ensures(...)` to post-call `x`!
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
        if skip_inout && (p_inouts.get(idx).copied().unwrap_or(false) || mutated.contains(&arg_v)) {
            continue;
        }
        c_vars.insert(pname.clone(), arg_v);
        if let Some(&lv) = env.slice_lens.get(&arg_v) {
            if !(skip_inout && mutated.contains(&lv)) {
                c_lens.insert(pname.clone(), lv);
            }
        }
        if let MirType::Struct(sn) = pty {
            if let Some(layout) = tables.struct_layouts.get(sn) {
                for (fidx, (fname, _)) in layout.fields.iter().enumerate() {
                    if let Some(&fvr) = env.agg_fields.get(&(arg_v, fidx as u32)) {
                        if skip_inout && mutated.contains(&fvr) { continue; }
                        let key = format!("{}.{}", pname, fname);
                        c_vars.insert(key.clone(), fvr);
                        if let Some(&flv) = env.slice_lens.get(&fvr) {
                            if !(skip_inout && mutated.contains(&flv)) {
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

/// v0.9 (#11): Explicitly validate that a contract clause is in the prover's supported fragment
/// so unsupported shapes emit `E_CONTRACT_UNSUPPORTED` rather than being silently dropped.
fn is_contract_supported(
    c: &ContractExpr,
    vars: &FastMap<String, VReg>,
    lens: &FastMap<String, VReg>,
) -> bool {
    match c {
        ContractExpr::Bool(_) => true,
        ContractExpr::Bin(BinOp::And, l, r) => {
            is_contract_supported(l, vars, lens) && is_contract_supported(r, vars, lens)
        }
        ContractExpr::Bin(op, l, r) if matches!(op, BinOp::Ge | BinOp::Gt | BinOp::Le | BinOp::Lt | BinOp::Eq | BinOp::Ne) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            if lv.is_some() && rv.is_some() { return true; }
            if lv.is_some() && contract_const_int(r).is_some() { return true; }
            if contract_const_int(l).is_some() && rv.is_some() { return true; }
            if *op == BinOp::Ge && lv.is_some() && (extract_var_plus_const(r, vars, lens).is_some() || extract_var_mul_var(r, vars, lens).is_some()) {
                return true;
            }
            if *op == BinOp::Le && rv.is_some() && (extract_var_plus_const(l, vars, lens).is_some() || extract_var_mul_var(l, vars, lens).is_some()) {
                return true;
            }
            false
        }
        _ => false,
    }
}

/// R3-1/F05.b + v0.9 (#11, #12, #16, #21): Verify a callee `requires` or return `ensures` contract against caller/return `ProofEnv`.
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
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            // Normalize `k op a` -> `a flip(op) k`
            if lv.is_none() && rv.is_some() {
                if let Some(k) = contract_const_int(l) {
                    let a = rv.unwrap();
                    return check_var_cmp_const(flip_cmp_op(*op), a, k, env);
                }
            }
            if lv.is_some() && rv.is_none() {
                if let Some(k) = contract_const_int(r) {
                    return check_var_cmp_const(*op, lv.unwrap(), k, env);
                }
            }
            match (op, lv, rv) {
                (BinOp::Ge, Some(a), Some(b)) => env.proves_diff_mode(b, a, 0, legacy_prover),
                (BinOp::Gt, Some(a), Some(b)) => env.proves_diff_mode(b, a, -1, legacy_prover),
                (BinOp::Le, Some(a), Some(b)) => env.proves_diff_mode(a, b, 0, legacy_prover),
                (BinOp::Lt, Some(a), Some(b)) => env.proves_diff_mode(a, b, -1, legacy_prover),
                (BinOp::Eq, Some(a), Some(b)) => {
                    (env.proves_diff_mode(a, b, 0, legacy_prover) && env.proves_diff_mode(b, a, 0, legacy_prover))
                        || matches!((env.intervals.get(&a), env.intervals.get(&b)), (Some(ia), Some(ib)) if ia.lo == ia.hi && ib.lo == ib.hi && ia.lo == ib.lo)
                }
                (BinOp::Ne, Some(a), Some(b)) => {
                    env.proves_diff_mode(a, b, -1, legacy_prover) || env.proves_diff_mode(b, a, -1, legacy_prover)
                }
                (BinOp::Ge, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        env.proves_diff_mode(nv, len_r, -k, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        check_product_bound_entailed(xa, xb, len_r, env, legacy_prover)
                    } else {
                        false
                    }
                }
                (BinOp::Le, None, Some(len_r)) => {
                    if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                        env.proves_diff_mode(nv, len_r, -k, legacy_prover)
                    } else if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        check_product_bound_entailed(xa, xb, len_r, env, legacy_prover)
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
            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
            if let Some(lo) = k.checked_add(1) {
                env.insert_interval(a, Interval { lo: cur.lo.max(lo), hi: cur.hi });
            }
            if k >= 0 { env.insert_nonzero(a); }
        }
        BinOp::Ge => {
            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
            env.insert_interval(a, Interval { lo: cur.lo.max(k), hi: cur.hi });
            if k > 0 { env.insert_nonzero(a); }
        }
        BinOp::Le => {
            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
            env.insert_interval(a, Interval { lo: cur.lo, hi: cur.hi.min(k) });
            if k < 0 { env.insert_nonzero(a); }
        }
        BinOp::Lt => {
            let cur = env.intervals.get(&a).copied().unwrap_or(Interval::TOP);
            if let Some(hi) = k.checked_sub(1) {
                env.insert_interval(a, Interval { lo: cur.lo, hi: cur.hi.min(hi) });
            }
            if k <= 0 { env.insert_nonzero(a); }
        }
        BinOp::Eq => {
            env.insert_interval(a, Interval::exact(k));
            if k != 0 { env.insert_nonzero(a); }
        }
        BinOp::Ne => {
            if k == 0 {
                env.insert_nonzero(a);
            }
        }
        _ => {}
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
        ContractExpr::Bin(op, l, r) => {
            let lv = resolve_contract_vreg(l, vars, lens);
            let rv = resolve_contract_vreg(r, vars, lens);
            if lv.is_none() && rv.is_some() {
                if let Some(k) = contract_const_int(l) {
                    ingest_var_cmp_const(flip_cmp_op(*op), rv.unwrap(), k, env);
                    return;
                }
            }
            if lv.is_some() && rv.is_none() {
                if let Some(k) = contract_const_int(r) {
                    ingest_var_cmp_const(*op, lv.unwrap(), k, env);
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
                        if lo <= hi {
                            env.insert_interval(a, Interval { lo, hi });
                            env.insert_interval(b, Interval { lo, hi });
                            if lo > 0 || hi < 0 {
                                env.insert_nonzero(a);
                                env.insert_nonzero(b);
                            }
                        }
                    }
                }
                (BinOp::Ge, Some(len_r), None) => {
                    if let Some((nv, k)) = extract_var_plus_const(r, vars, lens) {
                        env.set_diff(nv, len_r, -k);
                    } else if let Some((xa, xb)) = extract_var_mul_var(r, vars, lens) {
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, len_r);
                        }
                    }
                }
                (BinOp::Le, None, Some(len_r)) => {
                    if let Some((nv, k)) = extract_var_plus_const(l, vars, lens) {
                        env.set_diff(nv, len_r, -k);
                    } else if let Some((xa, xb)) = extract_var_mul_var(l, vars, lens) {
                        if env.intervals.get(&xa).is_some_and(|i| i.lo >= 0)
                            && env.intervals.get(&xb).is_some_and(|i| i.lo >= 0)
                        {
                            env.insert_product_bound(xa, xb, len_r);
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
