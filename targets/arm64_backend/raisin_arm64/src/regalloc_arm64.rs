// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! AAPCS64 Linear-Scan Register & Stack-Frame Allocator (`ARM-001` + Wave-26 `ARM-005`).
//!
//! Hard Formal Invariants (matching frozen `V24Arm64Contracts.lean` & `V26OccamContracts.lean`):
//! - Allocatable GPR pool = `x19..x28` (strictly callee-saved across `bl` and `svc #0`; NEVER `x18`!).
//! - Allocatable scalar FP pool = `d8..d15` (8 AAPCS64 callee-saved 64-bit FP regs; `q0..q3` strictly
//!   reserved as 128-bit NEON scratch so `d8..d15` are NEVER clobbered by calls or NEON helpers!).
//! - Scratch GPRs = `x9..x17` (caller-saved; NEVER `x18`!).
//! - Value-`inout` parameters AND value-`inout` call arguments are excluded from `vreg_reg`/`fp_reg`
//!   so their stack slots are ALWAYS strictly disjoint from `[16, locals_off)` (eliminating `P0-TRAP-05`!).
//! - 4-region 16B-aligned frame layout verified by `Arm64FpFrameAlignProp` + `codegen_common::check_alloc`.

use std::collections::{HashMap, HashSet};
use raisin_core::codegen_common::PhysRegAssignment;
use raisin_core::*;
use crate::asm_arm64::{A64Reg, Arm64Asm};

/// AAPCS64 argument registers (`x0..x7`).
pub const ARG_GPRS: [A64Reg; 8] = [
    A64Reg::X0, A64Reg::X1, A64Reg::X2, A64Reg::X3,
    A64Reg::X4, A64Reg::X5, A64Reg::X6, A64Reg::X7,
];

/// Callee-saved GPRs allocated to hot integer VRegs (`x19..x28`, 10 registers, NEVER `x18`!).
pub const ALLOC_CALLEE_GPRS: [A64Reg; 10] = [
    A64Reg::X19, A64Reg::X20, A64Reg::X21, A64Reg::X22, A64Reg::X23,
    A64Reg::X24, A64Reg::X25, A64Reg::X26, A64Reg::X27, A64Reg::X28,
];

/// AAPCS64 callee-saved scalar FP registers (`d8..d15`, 8 registers).
pub const ALLOC_CALLEE_FPS: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];

/// Per-function AAPCS64 frame & VReg layout (all frame offsets positive relative to `x29 = FP`).
#[derive(Debug, Clone)]
pub struct Arm64FnLayout {
    pub vreg_off: Vec<i32>,
    pub vreg_size: Vec<u32>,
    pub vreg_reg: Vec<Option<A64Reg>>,
    pub fp_reg: Vec<Option<u8>>,
    pub fp_is64: Vec<bool>,
    pub len_slot: HashMap<VReg, i32>,
    pub inout_ptr_slot: HashMap<VReg, i32>,
    pub struct_slots: HashMap<VReg, Vec<i32>>,
    pub struct_is_fat: HashMap<VReg, Vec<bool>>,
    pub stack_arena_base: HashMap<VReg, i32>,
    pub stack_arena_cap: HashMap<VReg, u64>,
    pub used_callee: Vec<A64Reg>,
    pub callee_save_off: i32,
    pub used_callee_fp: Vec<u8>,
    pub fp_save_off: i32,
    pub locals_off: i32,
    pub frame_bytes: u32,
}

/// Align byte size up to 16-byte multiple (matches `align16` in `V26OccamContracts.lean`).
#[inline]
pub const fn align_frame_16(bytes: u32) -> u32 {
    (bytes + 15) & !15
}

/// Packed byte size of a MIR type when stored in a stack slot.
pub fn mir_slot_bytes(ty: &MirType, module: &MirModule) -> u32 {
    match ty {
        MirType::Prim(_) => 8,
        MirType::Simd(st) => st.total_bytes().max(16),
        MirType::Array { elem, len } => {
            let raw = (*len as u64) * (elem.byte_size() as u64);
            ((raw + 7) & !7).max(8) as u32
        }
        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => 8,
        MirType::Arena(_) => 32,
        MirType::ExtentPool(_) => 1040,
        MirType::Struct(sn) => {
            let nf = module.struct_layouts.get(sn).map(|s| s.fields.len()).unwrap_or(1);
            (nf.max(1) as u32) * 16
        }
        MirType::Enum(en) => {
            let slots = module.enums.get(en).map(|e| e.max_payload_slots).unwrap_or(0);
            ((1 + slots) as u32) * 8
        }
    }
}

impl Arm64FnLayout {
    pub fn compute(
        f: &MirFn,
        module: &MirModule,
        frozen_arena_excl: &HashSet<VReg>,
    ) -> Self {
        let nv = f.vreg_types.len();
        let mut vreg_off = vec![-1i32; nv];
        let mut vreg_size = vec![8u32; nv];
        let mut vreg_reg = vec![None; nv];
        let mut fp_reg = vec![None; nv];
        let mut fp_is64 = vec![false; nv];
        let mut len_slot = HashMap::new();
        let mut inout_ptr_slot = HashMap::new();
        let mut struct_slots = HashMap::new();
        let mut struct_is_fat = HashMap::new();
        let mut stack_arena_base = HashMap::new();
        let mut stack_arena_cap = HashMap::new();

        // Precompute callee value-inout parameter masks (both internal fns and externs)
        let mut fn_inout_masks: HashMap<&str, Vec<bool>> = HashMap::with_capacity(module.funcs.len() + module.externs.len());
        for mf in &module.funcs {
            if mf.params.iter().any(|p| p.is_inout && is_value_inout_ty(&p.ty)) {
                fn_inout_masks.insert(
                    mf.name.as_str(),
                    mf.params.iter().map(|p| p.is_inout && is_value_inout_ty(&p.ty)).collect(),
                );
            }
        }
        for (ename, ext) in &module.externs {
            if ext.param_tys.iter().zip(ext.param_inouts.iter()).any(|(t, &io)| io && is_value_inout_ty(t)) {
                fn_inout_masks.insert(
                    ename.as_str(),
                    ext.param_tys.iter().zip(ext.param_inouts.iter()).map(|(t, &io)| io && is_value_inout_ty(t)).collect(),
                );
            }
        }

        // Compute VReg eligibility (int GPR pool vs scalar FP pool)
        let mut use_count = vec![0u32; nv];
        let mut gpr_eligible = vec![false; nv];
        let mut fp_eligible = vec![false; nv];
        for (v, ty) in f.vreg_types.iter().enumerate() {
            match ty {
                MirType::Prim(PrimType::Bool | PrimType::U8 | PrimType::I32 | PrimType::U32 | PrimType::I64 | PrimType::U64) => {
                    gpr_eligible[v] = true;
                }
                MirType::Prim(PrimType::F32) => {
                    fp_eligible[v] = true;
                    fp_is64[v] = false;
                }
                MirType::Prim(PrimType::F64) => {
                    fp_eligible[v] = true;
                    fp_is64[v] = true;
                }
                _ => {}
            }
        }
        // Exclude ALL inout parameters from register pools (must have a dedicated address-taken stack slot!)
        for p in &f.params {
            if p.is_inout {
                gpr_eligible[p.vreg as usize] = false;
                fp_eligible[p.vreg as usize] = false;
            }
        }

        // Exhaustive VReg frequency count via shared `for_each_mir_use`/`for_each_mir_def` + `MirTerm`,
        // and exclude ALL value-inout call arguments from `gpr_eligible`/`fp_eligible` (`P0-TRAP-05`)!
        for bb in &f.blocks {
            for inst in &bb.insts {
                for_each_mir_use(inst, |vr| {
                    if (vr as usize) < nv {
                        use_count[vr as usize] = use_count[vr as usize].saturating_add(1);
                    }
                });
                for_each_mir_def(inst, |vr| {
                    if (vr as usize) < nv {
                        use_count[vr as usize] = use_count[vr as usize].saturating_add(1);
                    }
                });
                if let MirInst::Call { callee, args, .. } = inst {
                    if let Some(mask) = fn_inout_masks.get(callee.as_str()) {
                        for (ai, &av) in args.iter().enumerate() {
                            if mask.get(ai).copied().unwrap_or(false) && (av as usize) < nv {
                                gpr_eligible[av as usize] = false;
                                fp_eligible[av as usize] = false;
                            }
                        }
                    }
                }
            }
            match bb.term {
                MirTerm::Branch { cond, .. } if (cond as usize) < nv => {
                    use_count[cond as usize] = use_count[cond as usize].saturating_add(1);
                }
                MirTerm::Return(Some(rv)) if (rv as usize) < nv => {
                    use_count[rv as usize] = use_count[rv as usize].saturating_add(1);
                }
                _ => {}
            }
        }

        // Assign up to 10 hottest integer VRegs to callee-saved x19..x28
        let mut gpr_cands: Vec<(u32, usize)> = (0..nv)
            .filter(|&v| gpr_eligible[v] && use_count[v] >= 3)
            .map(|v| (use_count[v], v))
            .collect();
        gpr_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut used_callee: Vec<A64Reg> = Vec::new();
        for (idx, &(_, v)) in gpr_cands.iter().take(ALLOC_CALLEE_GPRS.len()).enumerate() {
            let r = ALLOC_CALLEE_GPRS[idx];
            vreg_reg[v] = Some(r);
            used_callee.push(r);
        }

        // Assign up to 8 hottest scalar F32/F64 VRegs to callee-saved d8..d15 (`ARM-005`)
        let mut fp_cands: Vec<(u32, usize)> = (0..nv)
            .filter(|&v| fp_eligible[v] && use_count[v] >= 2)
            .map(|v| (use_count[v], v))
            .collect();
        fp_cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut used_callee_fp: Vec<u8> = Vec::new();
        for (idx, &(_, v)) in fp_cands.iter().take(ALLOC_CALLEE_FPS.len()).enumerate() {
            let d = ALLOC_CALLEE_FPS[idx];
            fp_reg[v] = Some(d);
            used_callee_fp.push(d);
        }

        // 4-Region 16B-Aligned Frame Layout matching `Arm64FpFrameAlignProp` (`V26OccamContracts.lean`):
        //   Region 0: `[x29 + 0 .. 16)`                   = saved (x29=FP, x30=LR)
        //   Region 1: `[x29 + gprOff .. gprEnd)`          = saved x19..x28 (`gprOff = 16`)
        //   Region 2: `[x29 + fpOff .. fpEnd)`            = saved d8..d15 (`fpOff = align16(gprEnd)`)
        //   Region 3: `[x29 + localsOff .. localsEnd)`    = local stack slots (`localsOff = align16(fpEnd)`)
        let mut cur: u32 = 16;
        let alloc_slot = |cur: &mut u32, bytes: u32, align: u32| -> i32 {
            let a = align.max(8);
            *cur = (*cur + a - 1) & !(a - 1);
            let off = *cur as i32;
            *cur += bytes;
            off
        };

        let gpr_save_bytes = (used_callee.len() as u32) * 8;
        let callee_save_off = if gpr_save_bytes > 0 {
            alloc_slot(&mut cur, gpr_save_bytes, 16)
        } else {
            16
        };
        cur = align_frame_16(cur);

        let fp_save_bytes = (used_callee_fp.len() as u32) * 8;
        let fp_save_off = if fp_save_bytes > 0 {
            alloc_slot(&mut cur, fp_save_bytes, 16)
        } else {
            cur as i32
        };
        cur = align_frame_16(cur);
        let locals_off = cur as i32;

        // Allocate stack slots for spilled/non-reg VRegs (strictly >= locals_off!)
        for v in 0..nv {
            let ty = &f.vreg_types[v];
            let sz = mir_slot_bytes(ty, module);
            let align = match ty {
                MirType::Simd(_) => 16,
                MirType::Array { .. } => 16,
                _ => 8,
            };
            vreg_size[v] = sz;
            if vreg_reg[v].is_none() && fp_reg[v].is_none() {
                vreg_off[v] = alloc_slot(&mut cur, sz, align);
            } else {
                vreg_off[v] = -1; // strictly unused when register-allocated
            }
            if matches!(ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. }) {
                let loff = alloc_slot(&mut cur, 8, 8);
                len_slot.insert(v as VReg, loff);
            }
            if let MirType::Struct(sn) = ty {
                if let Some(sl) = module.struct_layouts.get(sn) {
                    let mut slots = Vec::with_capacity(sl.fields.len());
                    let mut fats = Vec::with_capacity(sl.fields.len());
                    for (_fnm, fty) in &sl.fields {
                        let is_fat = matches!(fty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. });
                        let fsz = if is_fat { 16 } else { mir_slot_bytes(fty, module) };
                        slots.push(alloc_slot(&mut cur, fsz, 8));
                        fats.push(is_fat);
                    }
                    struct_slots.insert(v as VReg, slots);
                    struct_is_fat.insert(v as VReg, fats);
                }
            }
        }

        // Inout scalar / struct pointer slots
        for p in &f.params {
            if p.is_inout && (is_value_inout_ty(&p.ty) || matches!(p.ty, MirType::Struct(_) | MirType::Array { .. })) {
                let off = alloc_slot(&mut cur, 8, 8);
                inout_ptr_slot.insert(p.vreg, off);
            }
        }

        // Small lexical arenas (<= 4096B) promoted onto stack ONLY if NOT excluded by `compute_frozen_arena_exclusions`!
        let mut const_u64: HashMap<VReg, u64> = HashMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ConstInt { dst, val, .. } = inst {
                    const_u64.insert(*dst, *val);
                }
            }
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ArenaInit { dst, cap_bytes, .. } = inst {
                    if !frozen_arena_excl.contains(dst) {
                        if let Some(&cap) = const_u64.get(cap_bytes) {
                            if cap > 0 && cap <= 4096 {
                                let aligned = ((cap as u32) + 63) & !63;
                                let off = alloc_slot(&mut cur, aligned + 64, 16);
                                stack_arena_base.insert(*dst, off);
                                stack_arena_cap.insert(*dst, cap);
                            }
                        }
                    }
                }
            }
        }

        let frame_bytes = align_frame_16(cur);
        Self {
            vreg_off,
            vreg_size,
            vreg_reg,
            fp_reg,
            fp_is64,
            len_slot,
            inout_ptr_slot,
            struct_slots,
            struct_is_fat,
            stack_arena_base,
            stack_arena_cap,
            used_callee,
            callee_save_off,
            used_callee_fp,
            fp_save_off,
            locals_off,
            frame_bytes,
        }
    }

    /// Build Rule-of-Two `PhysRegAssignment` for `codegen_common::check_alloc` (`ARM-005`).
    pub fn to_phys_reg_assignment(&self) -> PhysRegAssignment {
        let mut used_gpr_mask = 0u32;
        for r in &self.used_callee {
            used_gpr_mask |= 1u32 << r.enc();
        }
        let mut used_fp_mask = 0u32;
        for &d in &self.used_callee_fp {
            used_fp_mask |= 1u32 << d;
        }
        let callee_gpr_mask: u32 = (19..=28).fold(0u32, |m, r| m | (1u32 << r));
        let callee_fp_mask: u32 = (8..=15).fold(0u32, |m, r| m | (1u32 << r));
        let stack_slot_off: Vec<Option<i32>> = self
            .vreg_off
            .iter()
            .map(|&off| if off >= 0 { Some(off) } else { None })
            .collect();
        let protected = if self.locals_off > 16 {
            Some((16, self.locals_off))
        } else {
            None
        };
        PhysRegAssignment {
            gpr_map: self.vreg_reg.iter().map(|o| o.map(|r| r.enc() as u8)).collect(),
            fp_map: self.fp_reg.clone(),
            used_callee_saved_gpr: used_gpr_mask,
            used_callee_saved_fp: used_fp_mask,
            callee_saved_gpr_mask: callee_gpr_mask,
            callee_saved_fp_mask: callee_fp_mask,
            forbidden_gpr_mask: (1u32 << 18) | (1u32 << 29) | (1u32 << 30) | (1u32 << 31),
            forbidden_fp_mask: 0,
            stack_slot_off,
            protected_save_range: protected,
            skip_verify: false,
        }
    }

    /// Load scalar FP VReg into `scratch` (if spilled) or return its allocated `d8..d15` register directly!
    pub fn load_fp(&self, asm: &mut Arm64Asm, vr: VReg, scratch: u8, is64: bool) -> u8 {
        if let Some(d) = self.fp_reg[vr as usize] {
            return d;
        }
        if let Some(r) = self.vreg_reg[vr as usize] {
            asm.fmov_gpr_to_fp(scratch, r, is64);
            return scratch;
        }
        asm.ldr_fp_off(scratch, A64Reg::X29, self.vreg_off[vr as usize], is64, A64Reg::X17);
        scratch
    }

    pub fn load_fp_into(&self, asm: &mut Arm64Asm, vr: VReg, dst: u8, is64: bool) {
        if let Some(d) = self.fp_reg[vr as usize] {
            if d != dst {
                asm.fmov_fp(dst, d, is64);
            }
        } else if let Some(r) = self.vreg_reg[vr as usize] {
            asm.fmov_gpr_to_fp(dst, r, is64);
        } else {
            asm.ldr_fp_off(dst, A64Reg::X29, self.vreg_off[vr as usize], is64, A64Reg::X17);
        }
    }

    pub fn store_fp(&self, asm: &mut Arm64Asm, vr: VReg, src: u8, is64: bool) {
        if let Some(d) = self.fp_reg[vr as usize] {
            if d != src {
                asm.fmov_fp(d, src, is64);
            }
        } else if let Some(r) = self.vreg_reg[vr as usize] {
            asm.fmov_fp_to_gpr(r, src, is64);
        } else {
            asm.str_fp_off(src, A64Reg::X29, self.vreg_off[vr as usize], is64, A64Reg::X17);
        }
    }

    pub fn load_gpr(&self, asm: &mut Arm64Asm, vr: VReg, dst: A64Reg) -> A64Reg {
        if let Some(r) = self.vreg_reg[vr as usize] {
            return r;
        }
        if let Some(d) = self.fp_reg[vr as usize] {
            asm.fmov_fp_to_gpr(dst, d, self.fp_is64[vr as usize]);
            return dst;
        }
        asm.ldr_off(dst, A64Reg::X29, self.vreg_off[vr as usize], 3, A64Reg::X17);
        dst
    }

    pub fn load_gpr_into(&self, asm: &mut Arm64Asm, vr: VReg, dst: A64Reg) {
        if let Some(r) = self.vreg_reg[vr as usize] {
            asm.mov_rr(dst, r);
        } else if let Some(d) = self.fp_reg[vr as usize] {
            asm.fmov_fp_to_gpr(dst, d, self.fp_is64[vr as usize]);
        } else {
            asm.ldr_off(dst, A64Reg::X29, self.vreg_off[vr as usize], 3, A64Reg::X17);
        }
    }

    pub fn store_gpr(&self, asm: &mut Arm64Asm, vr: VReg, src: A64Reg) {
        if let Some(r) = self.vreg_reg[vr as usize] {
            asm.mov_rr(r, src);
        } else if let Some(d) = self.fp_reg[vr as usize] {
            asm.fmov_gpr_to_fp(d, src, self.fp_is64[vr as usize]);
        } else {
            asm.str_off(src, A64Reg::X29, self.vreg_off[vr as usize], 3, A64Reg::X17);
        }
    }

    pub fn load_len(&self, asm: &mut Arm64Asm, vr: VReg, dst: A64Reg) {
        if let Some(&off) = self.len_slot.get(&vr) {
            asm.ldr_off(dst, A64Reg::X29, off, 3, A64Reg::X17);
        } else {
            asm.mov_imm64(dst, 0);
        }
    }

    pub fn store_len(&self, asm: &mut Arm64Asm, vr: VReg, src: A64Reg) {
        if let Some(&off) = self.len_slot.get(&vr) {
            asm.str_off(src, A64Reg::X29, off, 3, A64Reg::X17);
        }
    }

    pub fn slot_addr(&self, asm: &mut Arm64Asm, vr: VReg, dst: A64Reg) {
        let off = self.vreg_off[vr as usize];
        debug_assert!(off >= 16, "slot_addr called on register-allocated vreg {} (off={})", vr, off);
        if off >= 0 {
            asm.add_u64_const(dst, A64Reg::X29, off as u64, A64Reg::X17);
        } else {
            asm.sub_u64_const(dst, A64Reg::X29, (-off) as u64, A64Reg::X17);
        }
    }
}
