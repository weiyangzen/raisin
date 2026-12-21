// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Lexical `ArenaScope` region-escape analysis, deterministic LIFO `SYS_munmap` epilogue
//! planning over `MirFn`, and zero-syscall `StaticArena<N>` for `@realtime` code (RSN-Z-005).

use crate::abi_layout::target_abi::TargetAbi;
use crate::diag::{Diagnostic, Span};
use crate::mir::{BlockId, MirFn, MirInst, MirTerm, VReg};
use std::collections::{BTreeMap, BTreeSet};

/// Canonical 32-byte stack header layout for a lexical `ArenaScope` (extends `lower_x86.rs` 24B header).
/// - `+0`:  `base: u64` (returned by `SYS_mmap`; zeroed after `SYS_munmap` to prevent double-unmap)
/// - `+8`:  `cursor: u64` (bump offset within `[0, cap]`)
/// - `+16`: `cap: u64` (exact logical capacity requested by user)
/// - `+24`: `mapped_len: u64` (exact page-rounded `mmap` length passed to `SYS_munmap`, `>= page_size`)
pub const ARENA_HDR_BYTES: u32 = 32;
pub const ARENA_HDR_OFF_BASE: i32 = 0;
pub const ARENA_HDR_OFF_CURSOR: i32 = 8;
pub const ARENA_HDR_OFF_CAP: i32 = 16;
pub const ARENA_HDR_OFF_MAPPED_LEN: i32 = 24;

/// Computes exact page-rounded mapping length passed to BOTH `SYS_mmap` and `SYS_munmap`.
/// Ensures `cap_bytes == 0` still maps & unmaps 1 full page (`page_size`) with zero VMA leak.
pub const fn arena_mapped_len(cap_bytes: u64, page_size: u64) -> u64 {
    let ps = if page_size == 0 { 4096 } else { page_size };
    if cap_bytes == 0 {
        return ps;
    }
    let rem = cap_bytes % ps;
    if rem == 0 {
        cap_bytes
    } else {
        cap_bytes.saturating_add(ps - rem)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrackedArena {
    pub vreg: VReg,
    pub cap_vreg: VReg,
    pub region_name: String,
    pub init_block: BlockId,
    pub init_inst_idx: usize,
    pub hdr_slot_offset: i32,
    pub is_loop_local: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DropPointKind {
    FunctionReturn,
    LoopBackEdge { target_header: BlockId },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaDropOp {
    pub arena_vreg: VReg,
    pub region_name: String,
    pub hdr_slot_offset: i32,
    pub target_abi: TargetAbi,
    pub sys_munmap_nr: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaDropSite {
    pub block: BlockId,
    pub kind: DropPointKind,
    /// Ordered strictly LIFO (innermost lexical arena dropped first).
    pub drops: Vec<ArenaDropOp>,
}

/// Complete deterministic `SYS_munmap` drop plan emitted for one `MirFn`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaDropPlan {
    pub fn_name: String,
    pub target_abi: TargetAbi,
    pub arenas: Vec<TrackedArena>,
    pub drop_sites: Vec<ArenaDropSite>,
}

impl ArenaDropPlan {
    pub fn total_drop_ops(&self) -> usize {
        self.drop_sites.iter().map(|s| s.drops.len()).sum()
    }

    /// Verifies every tracked arena is covered by at least one deterministic `SYS_munmap` drop site.
    pub fn verify_complete_coverage(&self) -> Result<(), String> {
        let mut covered = BTreeSet::new();
        for site in &self.drop_sites {
            for op in &site.drops {
                if op.sys_munmap_nr != self.target_abi.sys_munmap_nr() {
                    return Err(format!(
                        "wrong SYS_munmap nr {} for {}",
                        op.sys_munmap_nr,
                        self.target_abi.name()
                    ));
                }
                covered.insert(op.arena_vreg);
            }
        }
        for a in &self.arenas {
            if !covered.contains(&a.vreg) {
                return Err(format!(
                    "VMA_LEAK: arena v{} ('{}') in '{}' has no deterministic SYS_munmap drop site",
                    a.vreg, a.region_name, self.fn_name
                ));
            }
        }
        Ok(())
    }
}

/// Analyzes a `MirFn` to:
/// 1. Reject any escaping `Slice`/`MutSlice`/`Table` derived from a local `ArenaScope` (`E_ARENA_SCOPE_ESCAPE`).
/// 2. Detect loop-local arenas and emit pre-backedge `SYS_munmap` drops (preventing loop VMA leaks).
/// 3. Emit deterministic LIFO `SYS_munmap` epilogue drops at every `MirTerm::Ret`.
pub fn plan_arena_drops(func: &MirFn, target_abi: TargetAbi) -> Result<ArenaDropPlan, Vec<Diagnostic>> {
    let mut errs = Vec::new();
    let mut arenas = Vec::new();
    let mut local_regions: BTreeMap<String, VReg> = BTreeMap::new();
    let mut vreg_origin_region: BTreeMap<VReg, String> = BTreeMap::new();
    let mut loop_headers = BTreeSet::new();

    for blk in &func.blocks {
        for inst in &blk.insts {
            if let MirInst::LoopHint { header, .. } = inst {
                loop_headers.insert(*header);
            }
        }
    }

    // Identify back-edge blocks (blocks branching back to a header with id <= block.id).
    let mut back_edge_targets: BTreeMap<BlockId, Vec<BlockId>> = BTreeMap::new();
    for blk in &func.blocks {
        let succs = term_successors(&blk.term);
        for succ in succs {
            if succ <= blk.id || loop_headers.contains(&succ) && succ <= blk.id {
                back_edge_targets.entry(blk.id).or_default().push(succ);
            }
        }
    }

    let mut next_hdr_off = -(ARENA_HDR_BYTES as i32);
    for blk in &func.blocks {
        for (idx, inst) in blk.insts.iter().enumerate() {
            match inst {
                MirInst::ArenaInit {
                    dst,
                    cap_bytes,
                    region_name,
                } => {
                    let is_loop_local = is_block_in_any_loop(blk.id, &back_edge_targets);
                    arenas.push(TrackedArena {
                        vreg: *dst,
                        cap_vreg: *cap_bytes,
                        region_name: region_name.clone(),
                        init_block: blk.id,
                        init_inst_idx: idx,
                        hdr_slot_offset: next_hdr_off,
                        is_loop_local,
                    });
                    next_hdr_off -= ARENA_HDR_BYTES as i32;
                    local_regions.insert(region_name.clone(), *dst);
                    vreg_origin_region.insert(*dst, region_name.clone());
                }
                MirInst::ArenaAllocSlice {
                    dst, region_name, ..
                }
                | MirInst::ArenaAllocTable {
                    dst, region_name, ..
                } => {
                    if local_regions.contains_key(region_name) {
                        vreg_origin_region.insert(*dst, region_name.clone());
                    }
                }
                MirInst::Copy { dst, src, ty } => {
                    if let Some(r) = vreg_origin_region.get(src).cloned() {
                        vreg_origin_region.insert(*dst, r);
                    } else if let Some(rn) = ty.region_name() {
                        if local_regions.contains_key(rn) {
                            vreg_origin_region.insert(*dst, rn.to_string());
                        }
                    }
                }
                MirInst::SubSlice { dst, base, .. } => {
                    if let Some(r) = vreg_origin_region.get(base).cloned() {
                        vreg_origin_region.insert(*dst, r);
                    }
                }
                _ => {}
            }
        }
    }

    // Check every Ret terminator for escaping local arena handles or slices/tables.
    for blk in &func.blocks {
        if let MirTerm::Return(Some(ret_v)) = blk.term {
            let escaped_region = vreg_origin_region.get(&ret_v).cloned().or_else(|| {
                func.vreg_types
                    .get(ret_v as usize)
                    .and_then(|ty| ty.region_name())
                    .filter(|rn| local_regions.contains_key(*rn))
                    .map(|s| s.to_string())
            });
            if let Some(reg_name) = escaped_region {
                errs.push(Diagnostic::err(
                    "E_ARENA_SCOPE_ESCAPE",
                    format!(
                        "cannot return value v{} tied to local ArenaScope '{}' from '{}' (would dangle after deterministic SYS_munmap epilogue)",
                        ret_v, reg_name, func.name
                    ),
                    Span::default(),
                ));
            }
        }
    }

    if !errs.is_empty() {
        return Err(errs);
    }

    let mut drop_sites = Vec::new();
    let munmap_nr = target_abi.sys_munmap_nr();

    // Emit pre-backedge drops for loop-local arenas (LIFO order).
    for (&blk_id, headers) in &back_edge_targets {
        for &hdr in headers {
            let mut drops = Vec::new();
            for a in arenas.iter().rev() {
                if a.init_block >= hdr && a.init_block <= blk_id {
                    drops.push(ArenaDropOp {
                        arena_vreg: a.vreg,
                        region_name: a.region_name.clone(),
                        hdr_slot_offset: a.hdr_slot_offset,
                        target_abi,
                        sys_munmap_nr: munmap_nr,
                    });
                }
            }
            if !drops.is_empty() {
                drop_sites.push(ArenaDropSite {
                    block: blk_id,
                    kind: DropPointKind::LoopBackEdge { target_header: hdr },
                    drops,
                });
            }
        }
    }

    // Emit function-exit LIFO drops at every Return terminator.
    for blk in &func.blocks {
        if matches!(blk.term, MirTerm::Return(_)) && !arenas.is_empty() {
            let drops = arenas
                .iter()
                .rev()
                .map(|a| ArenaDropOp {
                    arena_vreg: a.vreg,
                    region_name: a.region_name.clone(),
                    hdr_slot_offset: a.hdr_slot_offset,
                    target_abi,
                    sys_munmap_nr: munmap_nr,
                })
                .collect();
            drop_sites.push(ArenaDropSite {
                block: blk.id,
                kind: DropPointKind::FunctionReturn,
                drops,
            });
        }
    }

    Ok(ArenaDropPlan {
        fn_name: func.name.clone(),
        target_abi,
        arenas,
        drop_sites,
    })
}

fn term_successors(t: &MirTerm) -> Vec<BlockId> {
    match *t {
        MirTerm::Goto(b) => vec![b],
        MirTerm::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb, else_bb],
        MirTerm::Return(_) | MirTerm::Trap(_) => Vec::new(),
    }
}

fn is_block_in_any_loop(blk: BlockId, back_edges: &BTreeMap<BlockId, Vec<BlockId>>) -> bool {
    for (&tail, headers) in back_edges {
        for &hdr in headers {
            if blk >= hdr && blk <= tail {
                return true;
            }
        }
    }
    false
}

/// Zero-syscall fixed-capacity stack/BSS bump arena for `@realtime` functions (0 `mmap`/`munmap`).
#[repr(C, align(64))]
pub struct StaticArena<const N: usize> {
    buf: [u8; N],
    cursor: usize,
}

impl<const N: usize> StaticArena<N> {
    pub const fn new() -> Self {
        Self {
            buf: [0u8; N],
            cursor: 0,
        }
    }

    pub const fn capacity(&self) -> usize {
        N
    }

    pub const fn used(&self) -> usize {
        self.cursor
    }

    pub fn reset(&mut self) {
        self.cursor = 0;
    }

    /// Allocates an aligned byte slice without any OS syscall. Returns `None` on overflow.
    pub fn alloc_aligned(&mut self, len: usize, align: usize) -> Option<&mut [u8]> {
        let a = align.max(1);
        if !a.is_power_of_two() {
            return None;
        }
        let aligned = (self.cursor + (a - 1)) & !(a - 1);
        let end = aligned.checked_add(len)?;
        if end > N {
            return None;
        }
        self.cursor = end;
        Some(&mut self.buf[aligned..end])
    }
}
