// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! 24-GPR / 28-NEON Linear-Scan Register Allocator for AAPCS64 (AArch64).
//! - 24 allocatable GPRs: `x0..x15` (caller-saved) + `x19..x26` (callee-saved).
//!   Reserved: `x16/x17` (IP0/IP1), `x18` (platform), `x27/x28` (spill scratch), `x29` (FP), `x30` (LR), `sp`.
//! - 28 allocatable NEON/FP regs: `v0..v27` (`v28..v31` reserved as vector scratch/reload temps).
//! Never bails out on register pressure: gracefully assigns 8B/16B aligned stack spill slots.

use std::collections::BTreeMap;
use raisin_core::VReg;
use crate::mach_ir::{mach_inst_defs, mach_inst_uses, MachFn, MachTerm, RegClass};

/// 24 allocatable AAPCS64 GPRs: callee-saved first for call-crossing live ranges, caller-saved for leaf ranges.
pub const GPR_ALLOC_POOL: [u8; 24] = [
    19, 20, 21, 22, 23, 24, 25, 26, // 8 callee-saved
    0, 1, 2, 3, 4, 5, 6, 7,         // 8 arg/caller-saved
    8, 9, 10, 11, 12, 13, 14, 15,   // 8 caller-saved
];

/// 28 allocatable AAPCS64 NEON / FP registers (`v0..v27`).
pub const VEC_ALLOC_POOL: [u8; 28] = [
    8, 9, 10, 11, 12, 13, 14, 15,   // 8 callee-saved (low 64b)
    0, 1, 2, 3, 4, 5, 6, 7,         // 8 arg/caller-saved
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, // 12 caller-saved
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum A64Loc {
    Gpr(u8),
    Vec(u8),
    Spill(i32), // positive offset from SP (in local spill area)
}

#[derive(Debug, Clone)]
struct LiveInterval {
    vreg: VReg,
    class: RegClass,
    start: usize,
    end: usize,
    crosses_call: bool,
}

#[derive(Debug, Clone)]
pub struct A64RegAlloc {
    pub locs: BTreeMap<VReg, A64Loc>,
    pub used_callee_gprs: Vec<u8>,
    pub spill_bytes: u32,
    pub spilled_count: usize,
}

pub fn allocate_a64_regs(f: &MachFn) -> A64RegAlloc {
    let mut intervals: BTreeMap<VReg, LiveInterval> = BTreeMap::new();
    let mut call_positions: Vec<usize> = Vec::new();
    let mut block_starts: BTreeMap<u32, usize> = BTreeMap::new();
    let mut pos: usize = 0;

    // Parameters are live at entry position 0
    for &(vreg, class, len_opt) in &f.params {
        intervals.insert(
            vreg,
            LiveInterval { vreg, class, start: 0, end: 0, crosses_call: false },
        );
        if let Some(lv) = len_opt {
            intervals.insert(
                lv,
                LiveInterval { vreg: lv, class: RegClass::Gpr, start: 0, end: 0, crosses_call: false },
            );
        }
    }

    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    for b in &f.blocks {
        block_starts.insert(b.id, pos);
        for inst in &b.insts {
            pos += 1;
            if matches!(inst, crate::mach_ir::MachInst::Call { .. } | crate::mach_ir::MachInst::OsCall { .. }) {
                call_positions.push(pos);
            }
            mach_inst_uses(inst, |v| {
                let cls = f.vreg_classes.get(v as usize).copied().unwrap_or(RegClass::Gpr);
                let e = intervals.entry(v).or_insert(LiveInterval {
                    vreg: v,
                    class: cls,
                    start: pos,
                    end: pos,
                    crosses_call: false,
                });
                e.end = e.end.max(pos);
            });
            mach_inst_defs(inst, |v| {
                let cls = f.vreg_classes.get(v as usize).copied().unwrap_or(RegClass::Gpr);
                let e = intervals.entry(v).or_insert(LiveInterval {
                    vreg: v,
                    class: cls,
                    start: pos,
                    end: pos,
                    crosses_call: false,
                });
                e.start = e.start.min(pos);
                e.end = e.end.max(pos);
            });
        }
        pos += 1;
        match &b.term {
            MachTerm::Goto(t) => {
                if let Some(&hdr) = block_starts.get(t) {
                    if hdr <= pos {
                        back_edges.push((hdr, pos));
                    }
                }
            }
            MachTerm::Branch { cond, then_bb, else_bb } => {
                if let Some(e) = intervals.get_mut(cond) {
                    e.end = e.end.max(pos);
                }
                for t in [*then_bb, *else_bb] {
                    if let Some(&hdr) = block_starts.get(&t) {
                        if hdr <= pos {
                            back_edges.push((hdr, pos));
                        }
                    }
                }
            }
            MachTerm::Return(Some((v, _))) => {
                if let Some(e) = intervals.get_mut(v) {
                    e.end = e.end.max(pos);
                }
            }
            MachTerm::Return(None) | MachTerm::Trap(_) => {}
        }
    }

    // Extend live ranges across loops (back edges) and mark call-crossing ranges
    for iv in intervals.values_mut() {
        for &(hdr, latch) in &back_edges {
            if iv.start <= hdr && iv.end >= hdr {
                iv.end = iv.end.max(latch);
            }
        }
        for &cp in &call_positions {
            if iv.start < cp && iv.end > cp {
                iv.crosses_call = true;
                break;
            }
        }
    }

    let mut gpr_ivs: Vec<LiveInterval> = Vec::new();
    let mut vec_ivs: Vec<LiveInterval> = Vec::new();
    for iv in intervals.into_values() {
        if iv.class == RegClass::Gpr {
            gpr_ivs.push(iv);
        } else {
            vec_ivs.push(iv);
        }
    }
    gpr_ivs.sort_by_key(|i| (i.start, i.end, i.vreg));
    vec_ivs.sort_by_key(|i| (i.start, i.end, i.vreg));

    let mut locs: BTreeMap<VReg, A64Loc> = BTreeMap::new();
    let mut next_spill_off: u32 = 0;
    let mut spilled_count: usize = 0;
    let mut used_callee_gprs: Vec<u8> = Vec::new();

    // Linear scan for 24 GPRs
    let mut active_gpr: Vec<(usize, u8, VReg)> = Vec::new(); // (end, reg, vreg)
    let mut free_gpr: Vec<u8> = GPR_ALLOC_POOL.to_vec();
    for iv in gpr_ivs {
        active_gpr.retain(|&(end, reg, _)| {
            if end < iv.start {
                free_gpr.push(reg);
                false
            } else {
                true
            }
        });
        // Prefer callee-saved for call-crossing ranges, caller-saved otherwise
        let pick_idx = if iv.crosses_call {
            free_gpr.iter().position(|&r| (19..=26).contains(&r))
        } else {
            free_gpr
                .iter()
                .position(|&r| r <= 15)
                .or_else(|| free_gpr.iter().position(|_| true))
        };

        if let Some(idx) = pick_idx {
            let reg = free_gpr.remove(idx);
            if (19..=26).contains(&reg) && !used_callee_gprs.contains(&reg) {
                used_callee_gprs.push(reg);
            }
            locs.insert(iv.vreg, A64Loc::Gpr(reg));
            active_gpr.push((iv.end, reg, iv.vreg));
        } else {
            // Spill cleanly to stack
            let off = next_spill_off as i32;
            next_spill_off += 8;
            spilled_count += 1;
            locs.insert(iv.vreg, A64Loc::Spill(off));
        }
    }

    // Align spill area to 16 bytes before 128-bit vector spills
    next_spill_off = (next_spill_off + 15) & !15;

    // Linear scan for 28 NEON/FP registers
    let mut active_vec: Vec<(usize, u8, VReg)> = Vec::new();
    let mut free_vec: Vec<u8> = VEC_ALLOC_POOL.to_vec();
    for iv in vec_ivs {
        active_vec.retain(|&(end, reg, _)| {
            if end < iv.start {
                free_vec.push(reg);
                false
            } else {
                true
            }
        });
        let pick_idx = if iv.crosses_call {
            free_vec.iter().position(|&r| (8..=15).contains(&r))
        } else {
            free_vec
                .iter()
                .position(|&r| r < 8 || r >= 16)
                .or_else(|| free_vec.iter().position(|_| true))
        };

        if let Some(idx) = pick_idx {
            let reg = free_vec.remove(idx);
            locs.insert(iv.vreg, A64Loc::Vec(reg));
            active_vec.push((iv.end, reg, iv.vreg));
        } else {
            let off = next_spill_off as i32;
            next_spill_off += 16;
            spilled_count += 1;
            locs.insert(iv.vreg, A64Loc::Spill(off));
        }
    }

    used_callee_gprs.sort_unstable();
    let spill_bytes = (next_spill_off + 15) & !15;

    A64RegAlloc {
        locs,
        used_callee_gprs,
        spill_bytes,
        spilled_count,
    }
}
