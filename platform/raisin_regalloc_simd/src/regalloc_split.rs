// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Full Live-Range Splitting & Clobber-Hole Linear-Scan Register Allocator across x86-64,
//! AArch64, and RV64 — eliminates the `regalloc.rs:255` 100%-spill bailout on specialized loops (RSN-Z-008).

use raisin_core::abi_layout::TargetAbi;
use raisin_core::mir::{BlockId, MirFn, MirInst, MirTerm, VReg};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhysReg {
    pub id: u8,
    pub callee_saved: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocLoc {
    Reg(PhysReg),
    StackSlot(i32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveInterval {
    pub vreg: VReg,
    pub start: u32,
    pub end: u32,
    pub weight: u64,
}

/// Program-point range where a specialized SIMD/CRC loop or call clobbers caller-saved scratch regs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClobberHole {
    pub start: u32,
    pub end: u32,
    pub is_specialized_loop: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SplitSegment {
    pub vreg: VReg,
    pub start: u32,
    pub end: u32,
    pub loc: AllocLoc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SplitMove {
    pub pos: u32,
    pub vreg: VReg,
    pub from: AllocLoc,
    pub to: AllocLoc,
}

#[derive(Debug, Clone)]
pub struct SplitRegAllocResult {
    pub target: TargetAbi,
    pub segments: Vec<SplitSegment>,
    pub split_moves: Vec<SplitMove>,
    pub stack_slots_used: u32,
    pub total_vregs: usize,
    pub spilled_vregs: usize,
    pub legacy_bailout_spilled: usize,
}

impl SplitRegAllocResult {
    /// Soundness verifier: proves zero register interference and zero caller-saved overlap across clobber holes.
    pub fn verify_soundness(&self, holes: &[ClobberHole]) -> Result<(), String> {
        for i in 0..self.segments.len() {
            let a = &self.segments[i];
            if let AllocLoc::Reg(ra) = a.loc {
                if !ra.callee_saved {
                    for h in holes {
                        if a.start <= h.end && h.start <= a.end {
                            return Err(format!(
                                "SOUNDNESS VIOLATION: caller-saved reg {:?} for v{} [{},{}] overlaps clobber hole [{},{}]",
                                ra, a.vreg, a.start, a.end, h.start, h.end
                            ));
                        }
                    }
                }
                for b in &self.segments[i + 1..] {
                    if a.vreg == b.vreg {
                        continue;
                    }
                    if let AllocLoc::Reg(rb) = b.loc {
                        if ra == rb && a.start <= b.end && b.start <= a.end {
                            return Err(format!(
                                "INTERFERENCE VIOLATION: v{} [{},{}] and v{} [{},{}] share {:?}",
                                a.vreg, a.start, a.end, b.vreg, b.start, b.end, ra
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

pub fn target_gpr_pool(target: TargetAbi) -> Vec<PhysReg> {
    let mut regs = Vec::new();
    match target {
        TargetAbi::X86_64SysV => {
            // 5 callee-saved (rbx, r12..r15) + 5 caller-saved allocatable (rcx, rdx, rsi, rdi, r8..r9 subset)
            for id in [3u8, 12, 13, 14, 15] {
                regs.push(PhysReg { id, callee_saved: true });
            }
            for id in [1u8, 2, 6, 7, 8, 9] {
                regs.push(PhysReg { id, callee_saved: false });
            }
        }
        TargetAbi::AArch64Aapcs64 => {
            // 10 callee-saved (x19..x28) + 12 caller-saved (x2..x13)
            for id in 19u8..=28 {
                regs.push(PhysReg { id, callee_saved: true });
            }
            for id in 2u8..=13 {
                regs.push(PhysReg { id, callee_saved: false });
            }
        }
        TargetAbi::RiscV64PsAbi => {
            // 11 callee-saved (s1..s11 = x9, x18..x27) + 12 caller-saved (a2..a7, t1..t6)
            for id in [9u8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] {
                regs.push(PhysReg { id, callee_saved: true });
            }
            for id in [6u8, 7, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31] {
                regs.push(PhysReg { id, callee_saved: false });
            }
        }
    }
    regs
}

/// Computes live intervals and clobber holes directly from a `MirFn` (including specialized SIMD/CRC loops!).
pub fn build_intervals_from_mir(
    func: &MirFn,
    specialized_loop_blocks: &BTreeSet<BlockId>,
) -> (Vec<LiveInterval>, Vec<ClobberHole>) {
    let mut first_pos: BTreeMap<VReg, u32> = BTreeMap::new();
    let mut last_pos: BTreeMap<VReg, u32> = BTreeMap::new();
    let mut weights: BTreeMap<VReg, u64> = BTreeMap::new();
    let mut holes = Vec::new();
    let mut pos = 0u32;

    for p in &func.params {
        first_pos.insert(p.vreg, 0);
        last_pos.insert(p.vreg, 0);
        weights.insert(p.vreg, 4);
    }

    for blk in &func.blocks {
        let in_spec = specialized_loop_blocks.contains(&blk.id);
        let blk_start = pos;
        let w = if in_spec { 64u64 } else { 1u64 };
        for inst in &blk.insts {
            pos += 2;
            let mut touch = |v: VReg| {
                first_pos.entry(v).or_insert(pos);
                let e = last_pos.entry(v).or_insert(pos);
                if pos > *e {
                    *e = pos;
                }
                *weights.entry(v).or_insert(0) += w;
            };
            visit_inst_vregs(inst, &mut touch);
            if matches!(inst, MirInst::Call { .. } | MirInst::OsCall { .. } | MirInst::Crc32c { .. }) {
                holes.push(ClobberHole {
                    start: pos,
                    end: pos,
                    is_specialized_loop: false,
                });
            }
        }
        pos += 2;
        match blk.term {
            MirTerm::Branch { cond, .. } => {
                first_pos.entry(cond).or_insert(pos);
                last_pos.insert(cond, pos);
            }
            MirTerm::Return(Some(v)) => {
                first_pos.entry(v).or_insert(pos);
                last_pos.insert(v, pos);
            }
            _ => {}
        }
        if in_spec {
            holes.push(ClobberHole {
                start: blk_start.saturating_add(1),
                end: pos,
                is_specialized_loop: true,
            });
        }
    }

    let mut intervals = Vec::new();
    for (&vreg, &start) in &first_pos {
        let end = *last_pos.get(&vreg).unwrap_or(&start);
        let weight = *weights.get(&vreg).unwrap_or(&1);
        intervals.push(LiveInterval {
            vreg,
            start,
            end,
            weight,
        });
    }
    intervals.sort_by_key(|iv| (iv.start, iv.end, iv.vreg));
    (intervals, holes)
}

fn visit_inst_vregs(inst: &MirInst, f: &mut impl FnMut(VReg)) {
    match inst {
        MirInst::ConstInt { dst, .. }
        | MirInst::ConstFloat { dst, .. }
        | MirInst::ConstBool { dst, .. } => f(*dst),
        MirInst::Copy { dst, src, .. }
        | MirInst::Unary { dst, src, .. }
        | MirInst::Cast { dst, src, .. } => {
            f(*dst);
            f(*src);
        }
        MirInst::Binary { dst, lhs, rhs, .. } => {
            f(*dst);
            f(*lhs);
            f(*rhs);
        }
        MirInst::SliceLen { dst, slice } => {
            f(*dst);
            f(*slice);
        }
        MirInst::Load { dst, base, index, .. } | MirInst::SimdLoad { dst, base, index, .. } => {
            f(*dst);
            f(*base);
            f(*index);
        }
        MirInst::Store { base, index, val, .. } | MirInst::SimdStore { base, index, val, .. } => {
            f(*base);
            f(*index);
            f(*val);
        }
        MirInst::Crc32c { dst, acc, val, .. } => {
            f(*dst);
            f(*acc);
            f(*val);
        }
        MirInst::Call { dst, args, .. } => {
            if let Some(d) = dst {
                f(*d);
            }
            for &a in args {
                f(a);
            }
        }
        MirInst::DisjointCheck { a, b, .. } => {
            f(*a);
            f(*b);
        }
        _ => {}
    }
}

/// Runs full live-range splitting register allocation WITHOUT bailing out on `has_specialized_loop`!
pub fn allocate_with_live_range_splitting(
    target: TargetAbi,
    intervals: &[LiveInterval],
    holes: &[ClobberHole],
) -> SplitRegAllocResult {
    let pool = target_gpr_pool(target);
    let has_spec_loop = holes.iter().any(|h| h.is_specialized_loop);
    let legacy_bailout_spilled = if has_spec_loop { intervals.len() } else { 0 };

    let mut sorted = intervals.to_vec();
    sorted.sort_by_key(|iv| (iv.start, std::cmp::Reverse(iv.weight), iv.vreg));

    // Active register assignments: `(end_pos, PhysReg, vreg, weight, seg_idx)`
    let mut active: Vec<(u32, PhysReg, VReg, u64, usize)> = Vec::new();
    let mut segments: Vec<SplitSegment> = Vec::new();
    let mut split_moves: Vec<SplitMove> = Vec::new();
    let mut next_slot = -8i32;
    let mut stack_slots_used = 0u32;
    let mut spilled_set = BTreeSet::new();

    for iv in &sorted {
        // Expire finished intervals
        active.retain(|a| a.0 >= iv.start);

        let crosses_hole = holes
            .iter()
            .any(|h| iv.start <= h.end && h.start <= iv.end);

        // Find free physical registers; prefer callee-saved if interval crosses a ClobberHole
        let used_regs: BTreeSet<PhysReg> = active.iter().map(|a| a.1).collect();
        let candidate = if crosses_hole {
            pool.iter()
                .copied()
                .find(|r| r.callee_saved && !used_regs.contains(r))
        } else {
            pool.iter()
                .copied()
                .find(|r| !r.callee_saved && !used_regs.contains(r))
                .or_else(|| pool.iter().copied().find(|r| r.callee_saved && !used_regs.contains(r)))
        };

        if let Some(reg) = candidate {
            let seg_idx = segments.len();
            segments.push(SplitSegment {
                vreg: iv.vreg,
                start: iv.start,
                end: iv.end,
                loc: AllocLoc::Reg(reg),
            });
            active.push((iv.end, reg, iv.vreg, iv.weight, seg_idx));
            continue;
        }

        // If interval crosses a clobber hole and all callee-saved regs are full, split around the hole!
        if crosses_hole {
            if let Some(hole) = holes
                .iter()
                .find(|h| iv.start < h.start && iv.end > h.end)
            {
                let slot = AllocLoc::StackSlot(next_slot);
                next_slot -= 8;
                stack_slots_used += 1;
                spilled_set.insert(iv.vreg);

                let pre_reg = pool
                    .iter()
                    .copied()
                    .find(|r| !r.callee_saved && !used_regs.contains(r));
                let pre_loc = pre_reg.map(AllocLoc::Reg).unwrap_or(slot);
                segments.push(SplitSegment {
                    vreg: iv.vreg,
                    start: iv.start,
                    end: hole.start - 1,
                    loc: pre_loc,
                });
                if pre_loc != slot {
                    split_moves.push(SplitMove {
                        pos: hole.start - 1,
                        vreg: iv.vreg,
                        from: pre_loc,
                        to: slot,
                    });
                }
                segments.push(SplitSegment {
                    vreg: iv.vreg,
                    start: hole.start,
                    end: hole.end,
                    loc: slot,
                });
                if let Some(r) = pre_reg {
                    split_moves.push(SplitMove {
                        pos: hole.end + 1,
                        vreg: iv.vreg,
                        from: slot,
                        to: AllocLoc::Reg(r),
                    });
                    let idx = segments.len();
                    segments.push(SplitSegment {
                        vreg: iv.vreg,
                        start: hole.end + 1,
                        end: iv.end,
                        loc: AllocLoc::Reg(r),
                    });
                    active.push((iv.end, r, iv.vreg, iv.weight, idx));
                } else {
                    segments.push(SplitSegment {
                        vreg: iv.vreg,
                        start: hole.end + 1,
                        end: iv.end,
                        loc: slot,
                    });
                }
                continue;
            }
        }

        // Weight-aware spill: evict lowest-weight active interval ONLY if strictly colder than `iv`.
        let evict_idx = active
            .iter()
            .enumerate()
            .filter(|(_, a)| (!crosses_hole || a.1.callee_saved) && a.3 < iv.weight)
            .min_by_key(|(_, a)| a.3)
            .map(|(idx, _)| idx);

        if let Some(idx) = evict_idx {
            let victim = active.remove(idx);
            let slot = AllocLoc::StackSlot(next_slot);
            next_slot -= 8;
            stack_slots_used += 1;
            spilled_set.insert(victim.2);
            segments[victim.4].loc = slot;

            let seg_idx = segments.len();
            segments.push(SplitSegment {
                vreg: iv.vreg,
                start: iv.start,
                end: iv.end,
                loc: AllocLoc::Reg(victim.1),
            });
            active.push((iv.end, victim.1, iv.vreg, iv.weight, seg_idx));
        } else {
            let slot = AllocLoc::StackSlot(next_slot);
            next_slot -= 8;
            stack_slots_used += 1;
            spilled_set.insert(iv.vreg);
            segments.push(SplitSegment {
                vreg: iv.vreg,
                start: iv.start,
                end: iv.end,
                loc: slot,
            });
        }
    }

    SplitRegAllocResult {
        target,
        segments,
        split_moves,
        stack_slots_used,
        total_vregs: intervals.len(),
        spilled_vregs: spilled_set.len(),
        legacy_bailout_spilled,
    }
}
