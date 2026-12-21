// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RISC-V 64 LP64D psABI + RVV 1.0 Linear-Scan Register Allocator.
//! - 22 allocatable GPRs: `s1, s2..s11` (11 callee-saved) + `a0..a7, t4..t6` (11 caller-saved).
//!   Reserved: `zero`, `ra`, `sp`, `gp`, `tp`, `s0/fp`, `t0..t3` (4 scratch/spill temps).
//! - 28 allocatable FP regs: `fs0..fs11` (12 callee-saved) + `fa0..fa7, ft0..ft7` (16 caller-saved).
//! - 28 allocatable RVV 1.0 vector regs: `v1..v28` (`v0` mask, `v29..v31` scratch).
//! Gracefully spills to aligned stack slots with zero bailout under high register pressure.

use std::collections::BTreeMap;
use raisin_core::{MirFn, MirInst, MirTerm, MirType, PrimType, VReg};

pub const RV_GPR_POOL: [u8; 22] = [
    9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, // 11 callee-saved (s1, s2..s11)
    10, 11, 12, 13, 14, 15, 16, 17, 29, 30, 31, // 11 caller-saved (a0..a7, t4..t6)
];

pub const RV_FP_POOL: [u8; 28] = [
    8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, // 12 callee-saved (fs0..fs11)
    10, 11, 12, 13, 14, 15, 16, 17,                // 8 args (fa0..fa7)
    0, 1, 2, 3, 4, 5, 6, 7,                        // 8 temps (ft0..ft7)
];

pub const RV_VEC_POOL: [u8; 28] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RvRegClass {
    Gpr,
    Fp,
    Vec,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RvLoc {
    Gpr(u8),
    Fp(u8),
    Vec(u8),
    Spill(i32), // positive offset from SP
}

#[derive(Debug, Clone)]
pub struct Rv64RegAlloc {
    pub locs: BTreeMap<VReg, RvLoc>,
    pub used_callee_gprs: Vec<u8>,
    pub spill_bytes: u32,
    pub spilled_count: usize,
}

#[derive(Debug, Clone)]
struct LiveIv {
    vreg: VReg,
    class: RvRegClass,
    start: usize,
    end: usize,
    crosses_call: bool,
}

pub fn mir_rv_class(ty: &MirType) -> RvRegClass {
    match ty {
        MirType::Prim(PrimType::F32 | PrimType::F64) => RvRegClass::Fp,
        MirType::Simd(_) => RvRegClass::Vec,
        _ => RvRegClass::Gpr,
    }
}

fn is_callee_gpr(r: u8) -> bool {
    r == 9 || (18..=27).contains(&r)
}

fn is_callee_fp(r: u8) -> bool {
    r == 8 || r == 9 || (18..=27).contains(&r)
}

fn visit_defs(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::RodataSlice { dst, len_dst, .. } | MirInst::SubSlice { dst, len_dst, .. } => {
            f(*dst);
            f(*len_dst);
        }
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. }
        | MirInst::Copy { dst, .. }
        | MirInst::Unary { dst, .. }
        | MirInst::Binary { dst, .. }
        | MirInst::Cast { dst, .. }
        | MirInst::SliceLen { dst, .. }
        | MirInst::Load { dst, .. }
        | MirInst::SimdBroadcast { dst, .. }
        | MirInst::SimdLoad { dst, .. }
        | MirInst::SimdBin { dst, .. }
        | MirInst::SimdFma { dst, .. }
        | MirInst::SimdUnary { dst, .. }
        | MirInst::SimdReduce { dst, .. }
        | MirInst::SimdSelect { dst, .. }
        | MirInst::Crc32c { dst, .. }
        | MirInst::ArenaInit { dst, .. }
        | MirInst::ArenaAllocSlice { dst, .. }
        | MirInst::ArenaAllocTable { dst, .. }
        | MirInst::AggregateMake { dst, .. }
        | MirInst::AggregateGet { dst, .. } => f(*dst),
        MirInst::Call { dst, .. } | MirInst::OsCall { dst, .. } => {
            if let Some(d) = *dst {
                f(d);
            }
        }
        _ => {}
    }
}

fn visit_uses(inst: &MirInst, mut f: impl FnMut(VReg)) {
    match inst {
        MirInst::Copy { src, .. }
        | MirInst::Unary { src, .. }
        | MirInst::Cast { src, .. }
        | MirInst::SliceLen { slice: src, .. }
        | MirInst::SimdBroadcast { scalar: src, .. }
        | MirInst::SimdUnary { src, .. }
        | MirInst::SimdReduce { src, .. }
        | MirInst::ArenaInit { cap_bytes: src, .. }
        | MirInst::ArenaReset { arena: src, .. }
        | MirInst::AggregateGet { agg: src, .. } => f(*src),
        MirInst::Binary { lhs, rhs, .. }
        | MirInst::Load { base: lhs, index: rhs, .. }
        | MirInst::SimdLoad { base: lhs, index: rhs, .. }
        | MirInst::SimdBin { lhs, rhs, .. }
        | MirInst::Crc32c { acc: lhs, val: rhs, .. }
        | MirInst::ArenaAllocSlice { arena: lhs, len: rhs, .. }
        | MirInst::ArenaAllocTable { arena: lhs, len: rhs, .. }
        | MirInst::InoutWriteBack { param: lhs, val: rhs, .. } => {
            f(*lhs);
            f(*rhs);
        }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MirInst::SubSlice { base, lo, hi, .. } => {
            f(*base);
            f(*lo);
            f(*hi);
        }
        MirInst::SimdFma { a, b, c, .. } => {
            f(*a);
            f(*b);
            f(*c);
        }
        MirInst::SimdSelect { mask, a, b, .. } => {
            f(*mask);
            f(*a);
            f(*b);
        }
        MirInst::Call { args, .. } | MirInst::OsCall { args, .. } => {
            for &a in args {
                f(a);
            }
        }
        MirInst::AggregateMake { fields, .. } => {
            for &fld in fields {
                f(fld);
            }
        }
        _ => {}
    }
}

pub fn allocate_rv64_regs(f: &MirFn) -> Rv64RegAlloc {
    let mut ivs: BTreeMap<VReg, LiveIv> = BTreeMap::new();
    let mut calls = Vec::new();
    let mut bb_starts: BTreeMap<u32, usize> = BTreeMap::new();
    let mut back_edges = Vec::new();
    let mut pos = 0usize;

    let class_of = |v: VReg| -> RvRegClass {
        f.vreg_types
            .get(v as usize)
            .map(mir_rv_class)
            .unwrap_or(RvRegClass::Gpr)
    };

    for p in &f.params {
        ivs.insert(p.vreg, LiveIv { vreg: p.vreg, class: mir_rv_class(&p.ty), start: 0, end: 0, crosses_call: false });
        if let Some(lv) = p.len_vreg {
            ivs.insert(lv, LiveIv { vreg: lv, class: RvRegClass::Gpr, start: 0, end: 0, crosses_call: false });
        }
    }

    for b in &f.blocks {
        bb_starts.insert(b.id, pos);
        for inst in &b.insts {
            pos += 1;
            if matches!(inst, MirInst::Call { .. } | MirInst::OsCall { .. }) {
                calls.push(pos);
            }
            visit_uses(inst, |v| {
                let e = ivs.entry(v).or_insert(LiveIv { vreg: v, class: class_of(v), start: pos, end: pos, crosses_call: false });
                e.end = e.end.max(pos);
            });
            visit_defs(inst, |v| {
                let e = ivs.entry(v).or_insert(LiveIv { vreg: v, class: class_of(v), start: pos, end: pos, crosses_call: false });
                e.start = e.start.min(pos);
                e.end = e.end.max(pos);
            });
        }
        pos += 1;
        match &b.term {
            MirTerm::Goto(t) => {
                if let Some(&h) = bb_starts.get(t) {
                    if h <= pos {
                        back_edges.push((h, pos));
                    }
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                if let Some(e) = ivs.get_mut(cond) {
                    e.end = e.end.max(pos);
                }
                for t in [*then_bb, *else_bb] {
                    if let Some(&h) = bb_starts.get(&t) {
                        if h <= pos {
                            back_edges.push((h, pos));
                        }
                    }
                }
            }
            MirTerm::Return(Some(v)) => {
                if let Some(e) = ivs.get_mut(v) {
                    e.end = e.end.max(pos);
                }
            }
            _ => {}
        }
    }

    for iv in ivs.values_mut() {
        for &(h, l) in &back_edges {
            if iv.start <= h && iv.end >= h {
                iv.end = iv.end.max(l);
            }
        }
        for &c in &calls {
            if iv.start < c && iv.end > c {
                iv.crosses_call = true;
                break;
            }
        }
    }

    let mut gpr_ivs = Vec::new();
    let mut fp_ivs = Vec::new();
    let mut vec_ivs = Vec::new();
    for iv in ivs.into_values() {
        match iv.class {
            RvRegClass::Gpr => gpr_ivs.push(iv),
            RvRegClass::Fp => fp_ivs.push(iv),
            RvRegClass::Vec => vec_ivs.push(iv),
        }
    }
    gpr_ivs.sort_by_key(|i| (i.start, i.end, i.vreg));
    fp_ivs.sort_by_key(|i| (i.start, i.end, i.vreg));
    vec_ivs.sort_by_key(|i| (i.start, i.end, i.vreg));

    let mut locs = BTreeMap::new();
    let mut used_callee_gprs = Vec::new();
    let mut next_spill = 0u32;
    let mut spilled_count = 0usize;

    let mut active: Vec<(usize, u8)> = Vec::new();
    let mut free: Vec<u8> = RV_GPR_POOL.to_vec();
    for iv in gpr_ivs {
        active.retain(|&(end, r)| {
            if end < iv.start {
                free.push(r);
                false
            } else {
                true
            }
        });
        let pick = if iv.crosses_call {
            free.iter().position(|&r| is_callee_gpr(r))
        } else {
            free.iter().position(|&r| !is_callee_gpr(r)).or_else(|| free.iter().position(|_| true))
        };
        if let Some(idx) = pick {
            let r = free.remove(idx);
            if is_callee_gpr(r) && !used_callee_gprs.contains(&r) {
                used_callee_gprs.push(r);
            }
            locs.insert(iv.vreg, RvLoc::Gpr(r));
            active.push((iv.end, r));
        } else {
            locs.insert(iv.vreg, RvLoc::Spill(next_spill as i32));
            next_spill += 8;
            spilled_count += 1;
        }
    }

    let mut active_fp: Vec<(usize, u8)> = Vec::new();
    let mut free_fp: Vec<u8> = RV_FP_POOL.to_vec();
    for iv in fp_ivs {
        active_fp.retain(|&(end, r)| {
            if end < iv.start {
                free_fp.push(r);
                false
            } else {
                true
            }
        });
        let pick = if iv.crosses_call {
            free_fp.iter().position(|&r| is_callee_fp(r))
        } else {
            free_fp.iter().position(|&r| !is_callee_fp(r)).or_else(|| free_fp.iter().position(|_| true))
        };
        if let Some(idx) = pick {
            let r = free_fp.remove(idx);
            locs.insert(iv.vreg, RvLoc::Fp(r));
            active_fp.push((iv.end, r));
        } else {
            locs.insert(iv.vreg, RvLoc::Spill(next_spill as i32));
            next_spill += 8;
            spilled_count += 1;
        }
    }

    next_spill = (next_spill + 15) & !15;
    let mut active_v: Vec<(usize, u8)> = Vec::new();
    let mut free_v: Vec<u8> = RV_VEC_POOL.to_vec();
    for iv in vec_ivs {
        active_v.retain(|&(end, r)| {
            if end < iv.start {
                free_v.push(r);
                false
            } else {
                true
            }
        });
        if let Some(r) = free_v.pop() {
            locs.insert(iv.vreg, RvLoc::Vec(r));
            active_v.push((iv.end, r));
        } else {
            locs.insert(iv.vreg, RvLoc::Spill(next_spill as i32));
            next_spill += 16;
            spilled_count += 1;
        }
    }

    used_callee_gprs.sort_unstable();
    let spill_bytes = (next_spill + 15) & !15;
    Rv64RegAlloc { locs, used_callee_gprs, spill_bytes, spilled_count }
}
