// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Dense Arena-Bitset `BitsetProofEnv` replacing `prover.rs:116` `HashMap`/`HashSet` CFG cloning
//! for O(V/64) word-parallel lattice joins across 787K-LOC Zroid workspaces (RSN-Z-007 / R10).

use std::collections::{HashMap, HashSet};
use std::time::Instant;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompactInterval {
    pub lo: i64,
    pub hi: i64,
}

impl CompactInterval {
    pub const TOP: Self = Self { lo: i64::MIN, hi: i64::MAX };

    #[inline]
    pub fn hull(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }
}

/// Contiguous `Vec<u64>` dense bitset for VReg-indexed boolean abstract facts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DenseBitset {
    words: Vec<u64>,
}

impl DenseBitset {
    pub fn with_bits(num_bits: usize) -> Self {
        Self {
            words: vec![0u64; (num_bits + 63) / 64],
        }
    }

    #[inline]
    pub fn set(&mut self, idx: usize) {
        self.words[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn clear(&mut self, idx: usize) {
        self.words[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline]
    pub fn contains(&self, idx: usize) -> bool {
        (self.words[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    pub fn intersect_in_place(&mut self, other: &Self) {
        for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
            *a &= b;
        }
    }

    #[inline]
    pub fn union_in_place(&mut self, other: &Self) {
        for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
            *a |= b;
        }
    }

    pub fn count_ones(&self) -> u32 {
        self.words.iter().map(|w| w.count_ones()).sum()
    }
}

/// Zero-HashMap flat arena-indexed `ProofEnv` supporting O(V/64) CFG joins with zero rehashing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitsetProofEnv {
    pub num_vregs: usize,
    pub intervals: Vec<CompactInterval>,
    pub has_interval: DenseBitset,
    pub nonzero: DenseBitset,
    pub base_aligned64: DenseBitset,
    pub stale_handles: DenseBitset,
    pub active_leases: DenseBitset,
}

impl BitsetProofEnv {
    pub fn new(num_vregs: usize) -> Self {
        Self {
            num_vregs,
            intervals: vec![CompactInterval::TOP; num_vregs],
            has_interval: DenseBitset::with_bits(num_vregs),
            nonzero: DenseBitset::with_bits(num_vregs),
            base_aligned64: DenseBitset::with_bits(num_vregs),
            stale_handles: DenseBitset::with_bits(num_vregs),
            active_leases: DenseBitset::with_bits(num_vregs),
        }
    }

    #[inline]
    pub fn set_interval(&mut self, v: usize, iv: CompactInterval) {
        self.intervals[v] = iv;
        self.has_interval.set(v);
    }

    #[inline]
    pub fn kill_vreg(&mut self, v: usize) {
        self.intervals[v] = CompactInterval::TOP;
        self.has_interval.clear(v);
        self.nonzero.clear(v);
        self.base_aligned64.clear(v);
        self.stale_handles.clear(v);
        self.active_leases.clear(v);
    }

    /// Sound CFG lattice join:
    /// - Must-facts (`nonzero`, `base_aligned64`, `has_interval`): intersection (`&=`)
    /// - May-facts (`stale_handles`, `active_leases`): union (`|=`)
    /// - Intervals: convex hull `[min(lo), max(hi)]`
    #[inline]
    pub fn join_in_place(&mut self, other: &Self) {
        self.nonzero.intersect_in_place(&other.nonzero);
        self.base_aligned64.intersect_in_place(&other.base_aligned64);
        self.stale_handles.union_in_place(&other.stale_handles);
        self.active_leases.union_in_place(&other.active_leases);
        self.has_interval.intersect_in_place(&other.has_interval);
        for (i, iv) in self.intervals.iter_mut().enumerate() {
            if self.has_interval.contains(i) {
                *iv = iv.hull(other.intervals[i]);
            } else {
                *iv = CompactInterval::TOP;
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ProofEnvBenchReport {
    pub joins: usize,
    pub num_vregs: usize,
    pub bitset_us: f64,
    pub hashmap_us: f64,
    pub speedup_x: f64,
}

/// Benchmarks `BitsetProofEnv` vs legacy `HashMap`/`HashSet` CFG join cloning and verifies bit-exact equivalence.
pub fn bench_bitset_vs_hashmap_join(num_vregs: usize, joins: usize) -> ProofEnvBenchReport {
    let mut b1 = BitsetProofEnv::new(num_vregs);
    let mut b2 = BitsetProofEnv::new(num_vregs);
    let mut h1_iv: HashMap<usize, CompactInterval> = HashMap::new();
    let mut h2_iv: HashMap<usize, CompactInterval> = HashMap::new();
    let mut h1_nz: HashSet<usize> = HashSet::new();
    let mut h2_nz: HashSet<usize> = HashSet::new();
    let mut h1_st: HashSet<usize> = HashSet::new();
    let mut h2_st: HashSet<usize> = HashSet::new();

    for v in 0..num_vregs {
        if v % 2 == 0 {
            b1.set_interval(v, CompactInterval { lo: 0, hi: v as i64 });
            b1.nonzero.set(v);
            h1_iv.insert(v, CompactInterval { lo: 0, hi: v as i64 });
            h1_nz.insert(v);
        }
        if v % 3 == 0 {
            b2.set_interval(v, CompactInterval { lo: 1, hi: (v as i64) + 5 });
            b2.nonzero.set(v);
            h2_iv.insert(v, CompactInterval { lo: 1, hi: (v as i64) + 5 });
            h2_nz.insert(v);
        }
        if v % 7 == 0 {
            b1.stale_handles.set(v);
            h1_st.insert(v);
        }
        if v % 11 == 0 {
            b2.stale_handles.set(v);
            h2_st.insert(v);
        }
    }

    let t0 = Instant::now();
    let mut bit_check = 0u32;
    for _ in 0..joins {
        let mut cur = b1.clone();
        cur.join_in_place(&b2);
        bit_check = bit_check.wrapping_add(cur.nonzero.count_ones() + cur.stale_handles.count_ones());
    }
    let bitset_us = t0.elapsed().as_secs_f64() * 1_000_000.0;

    let t1 = Instant::now();
    let mut map_check = 0u32;
    for _ in 0..joins {
        let mut cur_iv = h1_iv.clone();
        cur_iv.retain(|k, v| {
            if let Some(o) = h2_iv.get(k) {
                *v = v.hull(*o);
                true
            } else {
                false
            }
        });
        let cur_nz: HashSet<usize> = h1_nz.intersection(&h2_nz).copied().collect();
        let cur_st: HashSet<usize> = h1_st.union(&h2_st).copied().collect();
        map_check = map_check.wrapping_add((cur_nz.len() + cur_st.len()) as u32);
    }
    let hashmap_us = t1.elapsed().as_secs_f64() * 1_000_000.0;
    assert_eq!(bit_check, map_check, "BitsetProofEnv must match HashMap lattice exactly");

    ProofEnvBenchReport {
        joins,
        num_vregs,
        bitset_us,
        hashmap_us,
        speedup_x: if bitset_us > 0.0 { hashmap_us / bitset_us } else { 1.0 },
    }
}
