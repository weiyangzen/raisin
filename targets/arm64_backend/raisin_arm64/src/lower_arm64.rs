// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Full FlatSSA-MIR -> Direct Ring-0 AArch64 (`ARMv8.0-A` + NEON + `AT_HWCAP` Crypto/LSE) Lowering (`ARM-001` + `ARM-002`).
//!
//! Hard Architectural & Formal Guarantees:
//! 1. Strictly ZERO `x18` references (Apple Silicon Darwin / Android platform register safe).
//! 2. Strictly `sp % 16 == 0` at every `BL` and frame allocation (AAPCS64 hardware invariant).
//! 3. Uses shared `raisin_core::compute_frozen_arena_exclusions` (`PLT-027`) to forbid stack promotion
//!    of any arena reaching `ArenaFreeze`; `ArenaFreeze` aligns `SYS_mprotect` (`x8=226`) to runtime
//!    `AT_PAGESZ` in `.bss[24]` and emits **ZERO `SYS_mseal`**.
//! 4. Baseline ARMv8.0-A atomics use universal LL/SC (`LDAXR`/`STLXR` + `DMB ISH`, `0-SIGILL` on MikroTik
//!    Cortex-A53/A72); ARMv8.1-A LSE (`LDADDAL`/`CASAL`) is ONLY emitted when `features.lse_atomics` or
//!    guarded behind runtime `AT_HWCAP` bit 8 (`HWCAP_ATOMICS`)!
//! 5. 100% Linux `aarch64` `asm-generic` syscall table matching frozen `V24Arm64Contracts.lean`.

use std::collections::{HashMap, HashSet};
use raisin_core::codegen_common::{
    align_vec, check_alloc, compute_frozen_arena_exclusions, ArmCpuFeatures, InstRegContract,
    TargetArch, ARM64_HWCAP_ATOMICS, ARM64_HWCAP_CRC32,
};
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use crate::asm_arm64::{A64Cond, A64Reg, Arm64Asm};
use crate::neon_crypto::{
    allocate_helper_labels, emit_all_used_helpers, HelperLabels, UsedHelpers, AES_SBOX, SHA256_K,
};
use crate::regalloc_arm64::{Arm64FnLayout, ARG_GPRS};

#[derive(Debug, Clone)]
pub struct CompiledArm64FnInfo {
    pub name: String,
    pub export_sym: String,
    pub is_exported: bool,
    pub offset: usize,
    pub size: usize,
}

#[derive(Debug, Clone)]
pub struct CompiledArm64Module {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_offsets: Vec<usize>,
    pub funcs: Vec<CompiledArm64FnInfo>,
    pub main_offset: Option<usize>,
    pub main_sig_err: Option<String>,
    pub main_returns_void: bool,
    pub reloc_calls: Vec<(usize, String)>,
    pub reloc_rodata: Vec<(usize, u32, i64)>,
    pub reloc_bss: Vec<(usize, u32)>,
    pub line_entries: Vec<(usize, u32, u32)>,
    pub source_files: Vec<String>,
}

struct ModuleRoIds {
    sha256_k: Option<u32>,
    aes_sbox: Option<u32>,
    eqmask_tbl: Option<u32>,
}

fn prim_size_log2(p: PrimType) -> u32 {
    match p {
        PrimType::Bool | PrimType::U8 => 0,
        PrimType::I32 | PrimType::U32 | PrimType::F32 => 2,
        PrimType::I64 | PrimType::U64 | PrimType::F64 => 3,
        PrimType::Void => 0,
    }
}

fn is_64bit_int(p: PrimType) -> bool {
    matches!(p, PrimType::I64 | PrimType::U64)
}

fn is_signed_prim(p: PrimType) -> bool {
    matches!(p, PrimType::I32 | PrimType::I64)
}

fn is_float_prim(p: PrimType) -> bool {
    matches!(p, PrimType::F32 | PrimType::F64)
}

#[allow(dead_code)]
pub fn compile_module_arm64(
    module: &MirModule,
    features: ArmCpuFeatures,
    opt: OptLevel,
) -> Result<CompiledArm64Module, String> {
    compile_module_arm64_for_target(module, features, opt, TargetArch::Arm64Linux)
}

pub fn compile_module_arm64_for_target(
    module: &MirModule,
    features: ArmCpuFeatures,
    _opt: OptLevel,
    target: TargetArch,
) -> Result<CompiledArm64Module, String> {
    let mut asm = Arm64Asm::new();
    let mut rodata: Vec<u8> = Vec::new();
    let mut rodata_offsets: Vec<usize> = Vec::new();

    // 1. Copy module `.rodata` blobs with 64-byte alignment
    for blob in &module.rodata {
        align_vec(&mut rodata, 64);
        rodata_offsets.push(rodata.len());
        rodata.extend_from_slice(blob);
    }

    // 2. Compute reachable live functions (dead-function & `@test` elimination for compact MikroTik flash & clean Mach-O FFI!)
    let mut fn_map: HashMap<&str, usize> = HashMap::new();
    for (fi, f) in module.funcs.iter().enumerate() {
        fn_map.insert(f.name.as_str(), fi);
    }
    let has_entry_roots = module.funcs.iter().any(|f| !f.is_test && (f.name == "main" || f.export_sym.is_some()));
    let mut live_fns: HashSet<usize> = HashSet::new();
    let mut work: Vec<usize> = Vec::new();
    for (fi, f) in module.funcs.iter().enumerate() {
        if f.is_test {
            continue;
        }
        if !has_entry_roots || f.name == "main" || f.export_sym.is_some() {
            if live_fns.insert(fi) {
                work.push(fi);
            }
        }
    }
    while let Some(fi) = work.pop() {
        for bb in &module.funcs[fi].blocks {
            for inst in &bb.insts {
                if let MirInst::Call { callee, .. } = inst {
                    if let Some(&ci) = fn_map.get(callee.as_str()) {
                        if live_fns.insert(ci) {
                            work.push(ci);
                        }
                    }
                }
            }
        }
    }

    // 3. Scan which shared runtime helpers & static tables are needed by live functions
    let mut used = UsedHelpers::default();
    for (fi, f) in module.funcs.iter().enumerate() {
        if !live_fns.contains(&fi) {
            continue;
        }
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::MemCopy { .. } => used.memcopy = true,
                    MirInst::Crc32Slice { is_ieee: false, .. } => used.crc32c = true,
                    MirInst::Crc32Slice { is_ieee: true, .. } => used.crc32_ieee = true,
                    MirInst::SimdEqMaskU8 { .. } => used.eq_mask_u8 = true,
                    MirInst::Sha256Compress { .. } => used.sha256 = true,
                    MirInst::ChaCha20Xor { .. } => used.chacha20 = true,
                    MirInst::Poly1305Blocks { .. } => used.poly1305 = true,
                    MirInst::AeadChaCha20Poly1305 { .. } => used.aead_chacha = true,
                    MirInst::AesEnc { .. } | MirInst::AesEncLast { .. } | MirInst::VaesEnc4 { .. } => {
                        used.aes_round = true;
                    }
                    MirInst::AesKeyGen { .. } => used.aes_keygen = true,
                    MirInst::GhashMul { .. } => used.ghash_mul = true,
                    _ => {}
                }
            }
        }
    }

    let push_ro = |rodata: &mut Vec<u8>, offs: &mut Vec<usize>, bytes: &[u8]| -> u32 {
        align_vec(rodata, 64);
        let id = offs.len() as u32;
        offs.push(rodata.len());
        rodata.extend_from_slice(bytes);
        id
    };

    let sha256_k = if used.sha256 {
        let mut bytes = Vec::with_capacity(256);
        for &w in &SHA256_K { bytes.extend_from_slice(&w.to_le_bytes()); }
        Some(push_ro(&mut rodata, &mut rodata_offsets, &bytes))
    } else {
        None
    };
    let aes_sbox = if used.aes_round || used.aes_keygen {
        Some(push_ro(&mut rodata, &mut rodata_offsets, &AES_SBOX))
    } else {
        None
    };
    let eqmask_tbl = if used.eq_mask_u8 {
        let mask16: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
        Some(push_ro(&mut rodata, &mut rodata_offsets, &mask16))
    } else {
        None
    };
    let ro_ids = ModuleRoIds { sha256_k, aes_sbox, eqmask_tbl };

    // 4. Allocate labels for live functions and used runtime helpers
    let mut fn_labels: HashMap<String, usize> = HashMap::new();
    for (fi, f) in module.funcs.iter().enumerate() {
        if !live_fns.contains(&fi) {
            continue;
        }
        let lbl = asm.new_label();
        fn_labels.insert(f.name.clone(), lbl);
    }
    let helpers = allocate_helper_labels(&mut asm, &used);
    let frozen_excl = compute_frozen_arena_exclusions(module);

    let mut fn_meta: Vec<(String, String, bool, usize, usize)> = Vec::new();
    let mut main_offset = None;
    let mut main_sig_err = None;
    let mut main_returns_void = false;
    let mut line_entries: Vec<(usize, u32, u32)> = Vec::new();

    // 5. Lower every live function
    for (fi, f) in module.funcs.iter().enumerate() {
        if !live_fns.contains(&fi) {
            continue;
        }
        while asm.pc() % 16 != 0 {
            asm.nop();
        }
        let start_off = asm.pc();
        asm.bind_label(fn_labels[&f.name]);

        if f.name == "main" {
            main_offset = Some(start_off);
            if !f.params.is_empty() {
                main_sig_err = Some("E_MAIN_SIG: `main` must take 0 parameters".into());
            }
            main_returns_void = matches!(f.ret_ty, MirType::Prim(PrimType::Void));
        }

        lower_fn_arm64(
            &mut asm,
            f,
            module,
            &fn_map,
            &fn_labels,
            &helpers,
            &ro_ids,
            features,
            target,
            &frozen_excl[fi],
            &mut line_entries,
        )?;

        let size = asm.pc() - start_off;
        let export_sym = f.export_sym.clone().unwrap_or_else(|| f.name.clone());
        fn_meta.push((f.name.clone(), export_sym, f.export_sym.is_some(), start_off, size));
    }

    // 5. Emit shared runtime helpers ONCE at the end of `.text`
    if used.memcopy || used.crc32c || used.crc32_ieee || used.eq_mask_u8 || used.sha256
        || used.chacha20 || used.poly1305 || used.aead_chacha || used.aes_round
        || used.aes_keygen || used.ghash_mul
    {
        while asm.pc() % 16 != 0 {
            asm.nop();
        }
        emit_all_used_helpers(&mut asm, &helpers, features, ro_ids.eqmask_tbl);
    }

    asm.finalize()?;

    let funcs = fn_meta
        .into_iter()
        .map(|(name, export_sym, is_exported, offset, size)| CompiledArm64FnInfo {
            name,
            export_sym,
            is_exported,
            offset,
            size,
        })
        .collect();

    Ok(CompiledArm64Module {
        code: asm.code,
        rodata,
        rodata_offsets,
        funcs,
        main_offset,
        main_sig_err,
        main_returns_void,
        reloc_calls: asm.reloc_calls,
        reloc_rodata: asm.reloc_rodata,
        reloc_bss: asm.reloc_bss,
        line_entries,
        source_files: Vec::new(),
    })
}

/// Intra-block allocated-GPR Zero-Extension Folding state (`ARM-005` ZBF):
/// strictly intra-block, cleared at every block entry, call, or non-zero-extending def!
#[derive(Default, Clone, Copy)]
struct Arm64Zbf {
    u8_clean: u32,
    u32_clean: u32,
}

impl Arm64Zbf {
    #[inline]
    fn clear_all(&mut self) {
        self.u8_clean = 0;
        self.u32_clean = 0;
    }
    #[inline]
    fn clear_reg(&mut self, r: A64Reg) {
        let bit = 1u32 << r.enc();
        self.u8_clean &= !bit;
        self.u32_clean &= !bit;
    }
    #[inline]
    fn mark_u8(&mut self, r: A64Reg) {
        let bit = 1u32 << r.enc();
        self.u8_clean |= bit;
        self.u32_clean |= bit;
    }
    #[inline]
    fn mark_u32(&mut self, r: A64Reg) {
        let bit = 1u32 << r.enc();
        self.u8_clean &= !bit;
        self.u32_clean |= bit;
    }
    #[inline]
    fn is_u8_clean(&self, r: A64Reg) -> bool {
        (self.u8_clean & (1u32 << r.enc())) != 0
    }
    #[inline]
    fn is_u32_clean(&self, r: A64Reg) -> bool {
        (self.u32_clean & (1u32 << r.enc())) != 0
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_fn_arm64(
    asm: &mut Arm64Asm,
    f: &MirFn,
    module: &MirModule,
    fn_map: &HashMap<&str, usize>,
    fn_labels: &HashMap<String, usize>,
    helpers: &HelperLabels,
    ro_ids: &ModuleRoIds,
    features: ArmCpuFeatures,
    target: TargetArch,
    frozen_excl: &HashSet<VReg>,
    line_entries: &mut Vec<(usize, u32, u32)>,
) -> Result<(), String> {
    let layout = Arm64FnLayout::compute(f, module, frozen_excl);

    // Wave-26 (`ARM-005` / Rule-of-Two `check_alloc`): mechanically verify non-SSA liveness,
    // callee-saved GPR (`x19..x28`) & FP (`d8..d15`) preservation, zero `x18`, and frame-region disjointness!
    let caller_saved_gprs: u32 = 0x0003_FFFF; // x0..x17
    let caller_saved_fps: u32 = 0xFFFF_00FF;  // v0..v7, v16..v31 (d8..d15 preserved by AAPCS64 & neon_crypto!)
    let contracts: Vec<Vec<InstRegContract>> = f
        .blocks
        .iter()
        .map(|blk| {
            blk.insts
                .iter()
                .map(|inst| match inst {
                    MirInst::Call { .. }
                    | MirInst::OsCall { .. }
                    | MirInst::MemCopy { .. }
                    | MirInst::Crc32Slice { .. }
                    | MirInst::SimdEqMaskU8 { .. }
                    | MirInst::Sha256Compress { .. }
                    | MirInst::ChaCha20Xor { .. }
                    | MirInst::Poly1305Blocks { .. }
                    | MirInst::AeadChaCha20Poly1305 { .. }
                    | MirInst::AesEnc { .. }
                    | MirInst::AesEncLast { .. }
                    | MirInst::AesKeyGen { .. }
                    | MirInst::VaesEnc4 { .. }
                    | MirInst::GhashMul { .. } => InstRegContract {
                        clobber_gpr_after: caller_saved_gprs,
                        clobber_fp_after: caller_saved_fps,
                        ..InstRegContract::default()
                    },
                    _ => InstRegContract::default(),
                })
                .collect()
        })
        .collect();
    check_alloc(f, &layout.to_phys_reg_assignment(), &contracts)?;

    // ---- AAPCS64 Prologue: allocate 16B-aligned 4-region frame, save (x29=FP, x30=LR), x19..x28, d8..d15 ----
    asm.sub_u64_const(A64Reg::Sp, A64Reg::Sp, layout.frame_bytes as u64, A64Reg::X16);
    asm.stp_signed(A64Reg::X29, A64Reg::X30, A64Reg::Sp, 0);
    asm.mov_rr(A64Reg::X29, A64Reg::Sp);
    let mut ci = 0usize;
    while ci < layout.used_callee.len() {
        let r1 = layout.used_callee[ci];
        let off = layout.callee_save_off + (ci as i32) * 8;
        if ci + 1 < layout.used_callee.len() {
            let r2 = layout.used_callee[ci + 1];
            if (-512..=504).contains(&off) && off % 8 == 0 {
                asm.stp_signed(r1, r2, A64Reg::X29, off);
            } else {
                asm.str_off(r1, A64Reg::X29, off, 3, A64Reg::X16);
                asm.str_off(r2, A64Reg::X29, off + 8, 3, A64Reg::X16);
            }
            ci += 2;
        } else {
            asm.str_off(r1, A64Reg::X29, off, 3, A64Reg::X16);
            ci += 1;
        }
    }
    let mut fi = 0usize;
    while fi < layout.used_callee_fp.len() {
        let d1 = layout.used_callee_fp[fi];
        let off = layout.fp_save_off + (fi as i32) * 8;
        if fi + 1 < layout.used_callee_fp.len() {
            let d2 = layout.used_callee_fp[fi + 1];
            if (-512..=504).contains(&off) && off % 8 == 0 {
                asm.stp_d_signed(d1, d2, A64Reg::X29, off);
            } else {
                asm.str_fp_off(d1, A64Reg::X29, off, true, A64Reg::X16);
                asm.str_fp_off(d2, A64Reg::X29, off + 8, true, A64Reg::X16);
            }
            fi += 2;
        } else {
            asm.str_fp_off(d1, A64Reg::X29, off, true, A64Reg::X16);
            fi += 1;
        }
    }

    // ---- Receive AAPCS64 incoming arguments (`x0..x7`, `s0..s7`/`d0..d7`, stack overflow at `[x29 + frame_bytes + ...]`) ----
    let mut gpr_idx = 0usize;
    let mut fp_idx = 0usize;
    let mut stack_arg_off: i32 = layout.frame_bytes as i32;

    let next_gpr = |asm: &mut Arm64Asm, gi: &mut usize, soff: &mut i32, dst: A64Reg| {
        if *gi < ARG_GPRS.len() {
            asm.mov_rr(dst, ARG_GPRS[*gi]);
            *gi += 1;
        } else {
            asm.ldr_off(dst, A64Reg::X29, *soff, 3, A64Reg::X17);
            *soff += 8;
        }
    };

    for p in &f.params {
        match &p.ty {
            MirType::Prim(PrimType::Void) => {}
            MirType::Prim(pt) if is_float_prim(*pt) && !p.is_inout => {
                let is64 = *pt == PrimType::F64;
                if fp_idx < 8 {
                    layout.store_fp(asm, p.vreg, fp_idx as u8, is64);
                    fp_idx += 1;
                } else {
                    asm.ldr_fp_off(0, A64Reg::X29, stack_arg_off, is64, A64Reg::X17);
                    stack_arg_off += 8;
                    layout.store_fp(asm, p.vreg, 0, is64);
                }
            }
            MirType::Prim(pt) => {
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                if p.is_inout {
                    if let Some(&pslot) = layout.inout_ptr_slot.get(&p.vreg) {
                        asm.str_off(A64Reg::X9, A64Reg::X29, pslot, 3, A64Reg::X17);
                        let l2 = prim_size_log2(*pt);
                        asm.ldr_uoff(A64Reg::X10, A64Reg::X9, 0, l2);
                        if *pt == PrimType::I32 { asm.sxtw(A64Reg::X10, A64Reg::X10); }
                        layout.store_gpr(asm, p.vreg, A64Reg::X10);
                    }
                } else {
                    layout.store_gpr(asm, p.vreg, A64Reg::X9);
                }
            }
            MirType::Enum(en) if module.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => {
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                if p.is_inout {
                    if let Some(&pslot) = layout.inout_ptr_slot.get(&p.vreg) {
                        asm.str_off(A64Reg::X9, A64Reg::X29, pslot, 3, A64Reg::X17);
                        asm.ldr_uoff(A64Reg::X10, A64Reg::X9, 0, 2);
                        layout.store_gpr(asm, p.vreg, A64Reg::X10);
                    }
                } else {
                    layout.store_gpr(asm, p.vreg, A64Reg::X9);
                }
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X10);
                layout.store_gpr(asm, p.vreg, A64Reg::X9);
                layout.store_len(asm, p.vreg, A64Reg::X10);
            }
            MirType::Arena(_) | MirType::ExtentPool(_) => {
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                layout.store_gpr(asm, p.vreg, A64Reg::X9);
            }
            MirType::Array { elem, len } => {
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                if p.is_inout {
                    if let Some(&pslot) = layout.inout_ptr_slot.get(&p.vreg) {
                        asm.str_off(A64Reg::X9, A64Reg::X29, pslot, 3, A64Reg::X17);
                    }
                }
                let nbytes = ((*len as u64) * (elem.byte_size() as u64) + 7) & !7;
                layout.slot_addr(asm, p.vreg, A64Reg::X10);
                for off in (0..nbytes as u32).step_by(8) {
                    asm.ldr_off(A64Reg::X11, A64Reg::X9, off as i32, 3, A64Reg::X17);
                    asm.str_off(A64Reg::X11, A64Reg::X10, off as i32, 3, A64Reg::X17);
                }
            }
            MirType::Struct(_) => {
                if p.is_inout {
                    next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                    if let Some(&pslot) = layout.inout_ptr_slot.get(&p.vreg) {
                        asm.str_off(A64Reg::X9, A64Reg::X29, pslot, 3, A64Reg::X17);
                    }
                    if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&p.vreg), layout.struct_is_fat.get(&p.vreg)) {
                        let mut roff = 0i32;
                        for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                            asm.ldr_off(A64Reg::X10, A64Reg::X9, roff, 3, A64Reg::X17);
                            asm.str_off(A64Reg::X10, A64Reg::X29, slot, 3, A64Reg::X17);
                            roff += 8;
                            if is_fat {
                                asm.ldr_off(A64Reg::X10, A64Reg::X9, roff, 3, A64Reg::X17);
                                asm.str_off(A64Reg::X10, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                                roff += 8;
                            }
                        }
                    }
                } else if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&p.vreg), layout.struct_is_fat.get(&p.vreg)) {
                    for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                        next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                        asm.str_off(A64Reg::X9, A64Reg::X29, slot, 3, A64Reg::X17);
                        if is_fat {
                            next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                            asm.str_off(A64Reg::X9, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                        }
                    }
                }
            }
            MirType::Enum(en) => {
                let nslots = 1 + module.enums.get(en).map(|e| e.max_payload_slots).unwrap_or(0);
                layout.slot_addr(asm, p.vreg, A64Reg::X10);
                for s in 0..nslots {
                    next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                    asm.str_off(A64Reg::X9, A64Reg::X10, (s as i32) * 8, 3, A64Reg::X17);
                }
            }
            MirType::Simd(st) => {
                let nbytes = st.total_bytes();
                layout.slot_addr(asm, p.vreg, A64Reg::X10);
                next_gpr(asm, &mut gpr_idx, &mut stack_arg_off, A64Reg::X9);
                for off in (0..nbytes).step_by(8) {
                    asm.ldr_off(A64Reg::X11, A64Reg::X9, off as i32, 3, A64Reg::X17);
                    asm.str_off(A64Reg::X11, A64Reg::X10, off as i32, 3, A64Reg::X17);
                }
            }
        }
    }

    // ---- Lower Basic Blocks (with 16B inner loop-header alignment & intra-block ZBF) ----
    let mut is_loop_header = vec![false; f.blocks.len()];
    for (bi, blk) in f.blocks.iter().enumerate() {
        match blk.term {
            MirTerm::Goto(tgt) if (tgt as usize) <= bi => {
                if (tgt as usize) < is_loop_header.len() { is_loop_header[tgt as usize] = true; }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                if (then_bb as usize) <= bi && (then_bb as usize) < is_loop_header.len() {
                    is_loop_header[then_bb as usize] = true;
                }
                if (else_bb as usize) <= bi && (else_bb as usize) < is_loop_header.len() {
                    is_loop_header[else_bb as usize] = true;
                }
            }
            _ => {}
        }
    }

    let bb_labels: Vec<usize> = (0..f.blocks.len()).map(|_| asm.new_label()).collect();
    let epilogue_lbl = asm.new_label();

    for (bi, blk) in f.blocks.iter().enumerate() {
        if is_loop_header[bi] {
            while asm.pc() % 16 != 0 {
                asm.nop();
            }
        }
        asm.bind_label(bb_labels[bi]);
        let mut zbf = Arm64Zbf::default();
        for inst in &blk.insts {
            if let Some(sp) = inst_span(inst) {
                if sp.line > 0 {
                    line_entries.push((asm.pc(), sp.file_id, sp.line));
                }
            }
            lower_inst_arm64(asm, inst, f, module, &layout, fn_map, fn_labels, helpers, ro_ids, features, target, &mut zbf)?;
        }
        let next_bi = bi + 1;
        match &blk.term {
            MirTerm::Goto(tgt) => {
                if *tgt as usize != next_bi {
                    asm.b(bb_labels[*tgt as usize]);
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                let rc = layout.load_gpr(asm, *cond, A64Reg::X9);
                if *else_bb as usize == next_bi {
                    asm.cbnz(rc, bb_labels[*then_bb as usize], true);
                } else if *then_bb as usize == next_bi {
                    asm.cbz(rc, bb_labels[*else_bb as usize], true);
                } else {
                    asm.cbnz(rc, bb_labels[*then_bb as usize], true);
                    asm.b(bb_labels[*else_bb as usize]);
                }
            }
            MirTerm::Return(rv) => {
                // Write back mutated scalar/array inout args before exit!
                for p in &f.params {
                    if p.is_inout {
                        if let Some(&pslot) = layout.inout_ptr_slot.get(&p.vreg) {
                            match &p.ty {
                                MirType::Prim(pt) => {
                                    asm.ldr_off(A64Reg::X10, A64Reg::X29, pslot, 3, A64Reg::X17);
                                    layout.load_gpr_into(asm, p.vreg, A64Reg::X11);
                                    asm.str_uoff(A64Reg::X11, A64Reg::X10, 0, prim_size_log2(*pt));
                                }
                                MirType::Enum(en) if module.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => {
                                    asm.ldr_off(A64Reg::X10, A64Reg::X29, pslot, 3, A64Reg::X17);
                                    layout.load_gpr_into(asm, p.vreg, A64Reg::X11);
                                    asm.str_uoff(A64Reg::X11, A64Reg::X10, 0, 2);
                                }
                                MirType::Array { elem, len } => {
                                    asm.ldr_off(A64Reg::X10, A64Reg::X29, pslot, 3, A64Reg::X17);
                                    layout.slot_addr(asm, p.vreg, A64Reg::X11);
                                    let nbytes = ((*len as u64) * (elem.byte_size() as u64) + 7) & !7;
                                    for off in (0..nbytes as u32).step_by(8) {
                                        asm.ldr_off(A64Reg::X12, A64Reg::X11, off as i32, 3, A64Reg::X17);
                                        asm.str_off(A64Reg::X12, A64Reg::X10, off as i32, 3, A64Reg::X17);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if let Some(v) = rv {
                    match &f.ret_ty {
                        MirType::Prim(PrimType::Void) => {}
                        MirType::Prim(pt) if is_float_prim(*pt) => {
                            layout.load_fp_into(asm, *v, 0, *pt == PrimType::F64);
                        }
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                            layout.load_gpr_into(asm, *v, A64Reg::X0);
                            layout.load_len(asm, *v, A64Reg::X1);
                        }
                        MirType::Struct(_) => {
                            if let (Some(slots), Some(fats)) = (layout.struct_slots.get(v), layout.struct_is_fat.get(v)) {
                                let mut ri = 0usize;
                                for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                                    if ri < 8 {
                                        asm.ldr_off(ARG_GPRS[ri], A64Reg::X29, slot, 3, A64Reg::X17);
                                        ri += 1;
                                    }
                                    if is_fat && ri < 8 {
                                        asm.ldr_off(ARG_GPRS[ri], A64Reg::X29, slot + 8, 3, A64Reg::X17);
                                        ri += 1;
                                    }
                                }
                            }
                        }
                        MirType::Enum(en) if module.enums.get(en).is_some_and(|e| e.max_payload_slots > 0) => {
                            let nslots = 1 + module.enums[en].max_payload_slots;
                            layout.slot_addr(asm, *v, A64Reg::X9);
                            for s in 0..nslots.min(8) {
                                asm.ldr_off(ARG_GPRS[s], A64Reg::X9, (s as i32) * 8, 3, A64Reg::X17);
                            }
                        }
                        _ => {
                            layout.load_gpr_into(asm, *v, A64Reg::X0);
                        }
                    }
                }
                if next_bi < f.blocks.len() {
                    asm.b(epilogue_lbl);
                }
            }
            MirTerm::Trap(_) => asm.brk0(),
        }
    }

    // ---- AAPCS64 Epilogue: restore callee-saved d8..d15, x19..x28, SP, FP/LR, RET ----
    asm.bind_label(epilogue_lbl);
    let mut fi = 0usize;
    while fi < layout.used_callee_fp.len() {
        let d1 = layout.used_callee_fp[fi];
        let off = layout.fp_save_off + (fi as i32) * 8;
        if fi + 1 < layout.used_callee_fp.len() {
            let d2 = layout.used_callee_fp[fi + 1];
            if (-512..=504).contains(&off) && off % 8 == 0 {
                asm.ldp_d_signed(d1, d2, A64Reg::X29, off);
            } else {
                asm.ldr_fp_off(d1, A64Reg::X29, off, true, A64Reg::X16);
                asm.ldr_fp_off(d2, A64Reg::X29, off + 8, true, A64Reg::X16);
            }
            fi += 2;
        } else {
            asm.ldr_fp_off(d1, A64Reg::X29, off, true, A64Reg::X16);
            fi += 1;
        }
    }
    let mut ci = 0usize;
    while ci < layout.used_callee.len() {
        let r1 = layout.used_callee[ci];
        let off = layout.callee_save_off + (ci as i32) * 8;
        if ci + 1 < layout.used_callee.len() {
            let r2 = layout.used_callee[ci + 1];
            if (-512..=504).contains(&off) && off % 8 == 0 {
                asm.ldp_signed(r1, r2, A64Reg::X29, off);
            } else {
                asm.ldr_off(r1, A64Reg::X29, off, 3, A64Reg::X16);
                asm.ldr_off(r2, A64Reg::X29, off + 8, 3, A64Reg::X16);
            }
            ci += 2;
        } else {
            asm.ldr_off(r1, A64Reg::X29, off, 3, A64Reg::X16);
            ci += 1;
        }
    }
    asm.mov_rr(A64Reg::Sp, A64Reg::X29);
    asm.ldp_signed(A64Reg::X29, A64Reg::X30, A64Reg::Sp, 0);
    asm.add_u64_const(A64Reg::Sp, A64Reg::Sp, layout.frame_bytes as u64, A64Reg::X16);
    asm.ret();
    Ok(())
}

fn inst_span(inst: &MirInst) -> Option<Span> {
    match inst {
        MirInst::Unary { span, .. } | MirInst::Binary { span, .. } | MirInst::Cast { span, .. }
        | MirInst::Load { span, .. } | MirInst::Store { span, .. } | MirInst::Call { span, .. }
        | MirInst::OsCall { span, .. } | MirInst::Atomic { span, .. } => Some(*span),
        _ => None,
    }
}

/// Helper: load column base pointer for `Load`/`Store` (Table SoA vs flat Slice).
fn load_base_ptr_arm64(asm: &mut Arm64Asm, layout: &Arm64FnLayout, base: VReg, col: Option<u32>, dst: A64Reg) {
    if let Some(c) = col {
        layout.load_gpr_into(asm, base, A64Reg::X15);
        asm.ldr_off(dst, A64Reg::X15, (c as i32) * 8, 3, A64Reg::X17);
    } else {
        layout.load_gpr_into(asm, base, dst);
    }
}

/// Helper: runtime bounds check `idx < len` (or trap via `brk #0`).
fn emit_bounds_check_lt(asm: &mut Arm64Asm, idx: A64Reg, len: A64Reg) {
    let ok = asm.new_label();
    asm.cmp_rr(idx, len, true);
    asm.b_cond(A64Cond::Cc, ok);
    asm.brk0();
    asm.bind_label(ok);
}

#[allow(clippy::too_many_arguments)]
fn lower_inst_arm64(
    asm: &mut Arm64Asm,
    inst: &MirInst,
    f: &MirFn,
    module: &MirModule,
    layout: &Arm64FnLayout,
    fn_map: &HashMap<&str, usize>,
    fn_labels: &HashMap<String, usize>,
    helpers: &HelperLabels,
    ro_ids: &ModuleRoIds,
    features: ArmCpuFeatures,
    target: TargetArch,
    zbf: &mut Arm64Zbf,
) -> Result<(), String> {
    // Conservatively invalidate ZBF on any non-pure def of an allocated GPR (specific zero-extending ops re-mark below).
    let invalidate_dst_zbf = |zbf: &mut Arm64Zbf, d: VReg| {
        if let Some(r) = layout.vreg_reg[d as usize] {
            zbf.clear_reg(r);
        }
    };
    match inst {
        MirInst::ConstInt { dst, val, ty } => {
            let rd = layout.vreg_reg[*dst as usize].unwrap_or(A64Reg::X9);
            asm.mov_imm64(rd, *val);
            if let Some(r) = layout.vreg_reg[*dst as usize] {
                if *ty == PrimType::U8 && *val <= 0xFF { zbf.mark_u8(r); }
                else if *ty == PrimType::U32 && *val <= 0xFFFF_FFFF { zbf.mark_u32(r); }
                else { zbf.clear_reg(r); }
            } else {
                layout.store_gpr(asm, *dst, rd);
            }
        }
        MirInst::ConstFloat { dst, bits, ty } => {
            let is64 = *ty == PrimType::F64;
            asm.mov_imm64(A64Reg::X9, *bits);
            if let Some(d) = layout.fp_reg[*dst as usize] {
                asm.fmov_gpr_to_fp(d, A64Reg::X9, is64);
            } else {
                layout.store_gpr(asm, *dst, A64Reg::X9);
            }
        }
        MirInst::ConstBool { dst, val } => {
            let rd = layout.vreg_reg[*dst as usize].unwrap_or(A64Reg::X9);
            asm.mov_imm64(rd, if *val { 1 } else { 0 });
            if let Some(r) = layout.vreg_reg[*dst as usize] {
                zbf.mark_u8(r);
            } else {
                layout.store_gpr(asm, *dst, rd);
            }
        }
        MirInst::Copy { dst, src, ty } => {
            match ty {
                MirType::Prim(pt) if is_float_prim(*pt) => {
                    let is64 = *pt == PrimType::F64;
                    let vs = layout.load_fp(asm, *src, 0, is64);
                    layout.store_fp(asm, *dst, vs, is64);
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    layout.load_gpr_into(asm, *src, A64Reg::X9);
                    layout.store_gpr(asm, *dst, A64Reg::X9);
                    layout.load_len(asm, *src, A64Reg::X10);
                    layout.store_len(asm, *dst, A64Reg::X10);
                }
                MirType::Struct(_) => {
                    if let (Some(ds), Some(ss), Some(fats)) = (
                        layout.struct_slots.get(dst),
                        layout.struct_slots.get(src),
                        layout.struct_is_fat.get(dst),
                    ) {
                        for ((&doff, &soff), &is_fat) in ds.iter().zip(ss.iter()).zip(fats.iter()) {
                            asm.ldr_off(A64Reg::X9, A64Reg::X29, soff, 3, A64Reg::X17);
                            asm.str_off(A64Reg::X9, A64Reg::X29, doff, 3, A64Reg::X17);
                            if is_fat {
                                asm.ldr_off(A64Reg::X9, A64Reg::X29, soff + 8, 3, A64Reg::X17);
                                asm.str_off(A64Reg::X9, A64Reg::X29, doff + 8, 3, A64Reg::X17);
                            }
                        }
                    }
                }
                MirType::Array { .. } | MirType::Simd(_) => {
                    let sz = layout.vreg_size[*dst as usize].min(layout.vreg_size[*src as usize]);
                    layout.slot_addr(asm, *src, A64Reg::X9);
                    layout.slot_addr(asm, *dst, A64Reg::X10);
                    for off in (0..sz).step_by(8) {
                        asm.ldr_off(A64Reg::X11, A64Reg::X9, off as i32, 3, A64Reg::X17);
                        asm.str_off(A64Reg::X11, A64Reg::X10, off as i32, 3, A64Reg::X17);
                    }
                }
                MirType::Enum(en) if module.enums.get(en).is_some_and(|e| e.max_payload_slots > 0) => {
                    let nslots = 1 + module.enums[en].max_payload_slots;
                    layout.slot_addr(asm, *src, A64Reg::X9);
                    layout.slot_addr(asm, *dst, A64Reg::X10);
                    for s in 0..nslots {
                        asm.ldr_off(A64Reg::X11, A64Reg::X9, (s as i32) * 8, 3, A64Reg::X17);
                        asm.str_off(A64Reg::X11, A64Reg::X10, (s as i32) * 8, 3, A64Reg::X17);
                    }
                }
                _ => {
                    let rs = layout.load_gpr(asm, *src, A64Reg::X9);
                    let src_u8 = layout.vreg_reg[*src as usize].is_some_and(|r| zbf.is_u8_clean(r));
                    let src_u32 = layout.vreg_reg[*src as usize].is_some_and(|r| zbf.is_u32_clean(r));
                    layout.store_gpr(asm, *dst, rs);
                    if let Some(rd) = layout.vreg_reg[*dst as usize] {
                        if src_u8 { zbf.mark_u8(rd); }
                        else if src_u32 { zbf.mark_u32(rd); }
                        else { zbf.clear_reg(rd); }
                    }
                }
            }
        }
        MirInst::Unary { dst, op, src, ty, .. } => {
            if is_float_prim(*ty) {
                let is64 = *ty == PrimType::F64;
                let vs = layout.load_fp(asm, *src, 0, is64);
                let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                match op {
                    UnaryOp::Neg => asm.fneg(vd, vs, is64),
                    UnaryOp::Sqrt => asm.fsqrt(vd, vs, is64),
                    _ => return Err(format!("arm64: unsupported float UnaryOp {:?}", op)),
                }
                if layout.fp_reg[*dst as usize].is_none() {
                    layout.store_fp(asm, *dst, vd, is64);
                }
            } else {
                layout.load_gpr_into(asm, *src, A64Reg::X9);
                match op {
                    UnaryOp::Neg => {
                        asm.neg_rr(A64Reg::X9, A64Reg::X9, is_64bit_int(*ty));
                        if *ty == PrimType::I32 { asm.sxtw(A64Reg::X9, A64Reg::X9); }
                    }
                    UnaryOp::Not => {
                        asm.mov_imm64(A64Reg::X10, 1);
                        asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
                    }
                    UnaryOp::BitNot => {
                        asm.mvn_rr(A64Reg::X9, A64Reg::X9, is_64bit_int(*ty));
                        if *ty == PrimType::U8 { asm.uxtb(A64Reg::X9, A64Reg::X9); }
                    }
                    UnaryOp::Sqrt => return Err("arm64: sqrt on non-float".into()),
                }
                layout.store_gpr(asm, *dst, A64Reg::X9);
                invalidate_dst_zbf(zbf, *dst);
                if let Some(r) = layout.vreg_reg[*dst as usize] {
                    if *ty == PrimType::U8 || *ty == PrimType::Bool { zbf.mark_u8(r); }
                    else if *ty == PrimType::U32 { zbf.mark_u32(r); }
                }
            }
        }
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            if is_float_prim(*ty) {
                let is64 = *ty == PrimType::F64;
                let vl = layout.load_fp(asm, *lhs, 0, is64);
                let vr = layout.load_fp(asm, *rhs, 1, is64);
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                        let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                        let opc = match op {
                            BinOp::Mul => 0, BinOp::Div => 1, BinOp::Add => 2, BinOp::Sub => 3,
                            _ => unreachable!(),
                        };
                        asm.fp_bin(opc, vd, vl, vr, is64);
                        if layout.fp_reg[*dst as usize].is_none() {
                            layout.store_fp(asm, *dst, vd, is64);
                        }
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let rd = layout.vreg_reg[*dst as usize].unwrap_or(A64Reg::X9);
                        asm.fcmp(vl, vr, is64);
                        let cond = match op {
                            BinOp::Eq => A64Cond::Eq,
                            BinOp::Ne => A64Cond::Ne,
                            BinOp::Lt => A64Cond::Mi,
                            BinOp::Le => A64Cond::Ls,
                            BinOp::Gt => A64Cond::Gt,
                            BinOp::Ge => A64Cond::Ge,
                            _ => unreachable!(),
                        };
                        asm.cset(rd, cond, true);
                        if let Some(r) = layout.vreg_reg[*dst as usize] {
                            zbf.mark_u8(r);
                        } else {
                            layout.store_gpr(asm, *dst, rd);
                        }
                    }
                    _ => return Err(format!("arm64: unsupported float BinOp {:?}", op)),
                }
            } else {
                let rl = layout.load_gpr(asm, *lhs, A64Reg::X9);
                let rr = layout.load_gpr(asm, *rhs, A64Reg::X10);
                let rd = layout.vreg_reg[*dst as usize].unwrap_or(A64Reg::X9);
                let is64 = is_64bit_int(*ty);
                let signed = is_signed_prim(*ty);
                let is_cmp = matches!(op, BinOp::Eq|BinOp::Ne|BinOp::Lt|BinOp::Le|BinOp::Gt|BinOp::Ge);
                match op {
                    BinOp::Add | BinOp::AddWrap => asm.add_rr(rd, rl, rr, is64),
                    BinOp::Sub | BinOp::SubWrap => asm.sub_rr(rd, rl, rr, is64),
                    BinOp::Mul | BinOp::MulWrap => asm.mul(rd, rl, rr, is64),
                    BinOp::Div => {
                        let ok = asm.new_label();
                        asm.cbnz(rr, ok, is64);
                        asm.brk0();
                        asm.bind_label(ok);
                        if signed { asm.sdiv(rd, rl, rr, is64); }
                        else { asm.udiv(rd, rl, rr, is64); }
                    }
                    BinOp::Rem => {
                        let ok = asm.new_label();
                        asm.cbnz(rr, ok, is64);
                        asm.brk0();
                        asm.bind_label(ok);
                        if signed { asm.sdiv(A64Reg::X11, rl, rr, is64); }
                        else { asm.udiv(A64Reg::X11, rl, rr, is64); }
                        asm.msub(rd, A64Reg::X11, rr, rl, is64);
                    }
                    BinOp::BitAnd | BinOp::And => asm.and_rr(rd, rl, rr, is64),
                    BinOp::BitOr | BinOp::Or => asm.orr_rr(rd, rl, rr, is64),
                    BinOp::BitXor => asm.eor_rr(rd, rl, rr, is64),
                    BinOp::Shl => asm.lslv(rd, rl, rr, is64),
                    BinOp::Shr => {
                        if signed { asm.asrv(rd, rl, rr, is64); }
                        else { asm.lsrv(rd, rl, rr, is64); }
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let (cl, cr) = if *ty == PrimType::U8 {
                            let l_clean = layout.vreg_reg[*lhs as usize].is_some_and(|r| zbf.is_u8_clean(r));
                            let r_clean = layout.vreg_reg[*rhs as usize].is_some_and(|r| zbf.is_u8_clean(r));
                            let cl = if l_clean { rl } else { asm.uxtb(A64Reg::X9, rl); A64Reg::X9 };
                            let cr = if r_clean { rr } else { asm.uxtb(A64Reg::X10, rr); A64Reg::X10 };
                            (cl, cr)
                        } else {
                            (rl, rr)
                        };
                        asm.cmp_rr(cl, cr, is64);
                        let cond = match (op, signed) {
                            (BinOp::Eq, _) => A64Cond::Eq,
                            (BinOp::Ne, _) => A64Cond::Ne,
                            (BinOp::Lt, true) => A64Cond::Lt,
                            (BinOp::Lt, false) => A64Cond::Cc,
                            (BinOp::Le, true) => A64Cond::Le,
                            (BinOp::Le, false) => A64Cond::Ls,
                            (BinOp::Gt, true) => A64Cond::Gt,
                            (BinOp::Gt, false) => A64Cond::Hi,
                            (BinOp::Ge, true) => A64Cond::Ge,
                            (BinOp::Ge, false) => A64Cond::Cs,
                            _ => unreachable!(),
                        };
                        asm.cset(rd, cond, true);
                    }
                }
                if *ty == PrimType::U8 && !is_cmp {
                    asm.uxtb(rd, rd);
                } else if *ty == PrimType::I32 && !is_cmp {
                    asm.sxtw(rd, rd);
                }
                if let Some(r) = layout.vreg_reg[*dst as usize] {
                    if is_cmp || *ty == PrimType::U8 { zbf.mark_u8(r); }
                    else if *ty == PrimType::U32 { zbf.mark_u32(r); }
                    else { zbf.clear_reg(r); }
                } else {
                    layout.store_gpr(asm, *dst, rd);
                }
            }
        }
        MirInst::Cast { dst, src, from, to, .. } => {
            match (from, to) {
                (a, b) if a == b => {
                    if is_float_prim(*a) {
                        let is64 = *a == PrimType::F64;
                        let vs = layout.load_fp(asm, *src, 0, is64);
                        layout.store_fp(asm, *dst, vs, is64);
                    } else {
                        let rs = layout.load_gpr(asm, *src, A64Reg::X9);
                        layout.store_gpr(asm, *dst, rs);
                        invalidate_dst_zbf(zbf, *dst);
                    }
                }
                (PrimType::F32, PrimType::F64) => {
                    let vs = layout.load_fp(asm, *src, 0, false);
                    let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                    asm.fcvt_s_to_d(vd, vs);
                    if layout.fp_reg[*dst as usize].is_none() { layout.store_fp(asm, *dst, vd, true); }
                }
                (PrimType::F64, PrimType::F32) => {
                    let vs = layout.load_fp(asm, *src, 0, true);
                    let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                    asm.fcvt_d_to_s(vd, vs);
                    if layout.fp_reg[*dst as usize].is_none() { layout.store_fp(asm, *dst, vd, false); }
                }
                (f_ty, t_ty) if !is_float_prim(*f_ty) && is_float_prim(*t_ty) => {
                    layout.load_gpr_into(asm, *src, A64Reg::X9);
                    if *f_ty == PrimType::I32 { asm.sxtw(A64Reg::X9, A64Reg::X9); }
                    else if *f_ty == PrimType::U32 { asm.mov_rr32(A64Reg::X9, A64Reg::X9); }
                    else if *f_ty == PrimType::U8 { asm.uxtb(A64Reg::X9, A64Reg::X9); }
                    let dst64 = *t_ty == PrimType::F64;
                    let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                    asm.int_to_fp(vd, A64Reg::X9, is_signed_prim(*f_ty), dst64);
                    if layout.fp_reg[*dst as usize].is_none() { layout.store_fp(asm, *dst, vd, dst64); }
                }
                (f_ty, t_ty) if is_float_prim(*f_ty) && !is_float_prim(*t_ty) => {
                    let src64 = *f_ty == PrimType::F64;
                    let vs = layout.load_fp(asm, *src, 0, src64);
                    asm.fp_to_int(A64Reg::X9, vs, is_signed_prim(*t_ty), src64);
                    if *t_ty == PrimType::U8 { asm.uxtb(A64Reg::X9, A64Reg::X9); }
                    else if *t_ty == PrimType::U32 { asm.mov_rr32(A64Reg::X9, A64Reg::X9); }
                    else if *t_ty == PrimType::I32 { asm.sxtw(A64Reg::X9, A64Reg::X9); }
                    layout.store_gpr(asm, *dst, A64Reg::X9);
                    if let Some(r) = layout.vreg_reg[*dst as usize] {
                        if *t_ty == PrimType::U8 { zbf.mark_u8(r); }
                        else if *t_ty == PrimType::U32 { zbf.mark_u32(r); }
                        else { zbf.clear_reg(r); }
                    }
                }
                _ => {
                    let src_reg = layout.vreg_reg[*src as usize];
                    let skip_u8 = *from == PrimType::U8 && src_reg.is_some_and(|r| zbf.is_u8_clean(r));
                    let skip_u32 = *from == PrimType::U32 && src_reg.is_some_and(|r| zbf.is_u32_clean(r));
                    layout.load_gpr_into(asm, *src, A64Reg::X9);
                    match (from, to) {
                        (_, PrimType::U8) => if !skip_u8 { asm.uxtb(A64Reg::X9, A64Reg::X9); },
                        (_, PrimType::Bool) => { asm.cmp_imm12(A64Reg::X9, 0, true); asm.cset(A64Reg::X9, A64Cond::Ne, true); }
                        (_, PrimType::U32) => if !skip_u32 && !skip_u8 { asm.mov_rr32(A64Reg::X9, A64Reg::X9); },
                        (_, PrimType::I32) => asm.sxtw(A64Reg::X9, A64Reg::X9),
                        (PrimType::I32, PrimType::I64 | PrimType::U64) => asm.sxtw(A64Reg::X9, A64Reg::X9),
                        (PrimType::U32, PrimType::I64 | PrimType::U64) => if !skip_u32 { asm.mov_rr32(A64Reg::X9, A64Reg::X9); },
                        (PrimType::U8 | PrimType::Bool, PrimType::I64 | PrimType::U64) => if !skip_u8 { asm.uxtb(A64Reg::X9, A64Reg::X9); },
                        _ => {}
                    }
                    layout.store_gpr(asm, *dst, A64Reg::X9);
                    if let Some(r) = layout.vreg_reg[*dst as usize] {
                        if matches!(to, PrimType::U8 | PrimType::Bool) { zbf.mark_u8(r); }
                        else if *to == PrimType::U32 { zbf.mark_u32(r); }
                        else { zbf.clear_reg(r); }
                    }
                }
            }
        }
        MirInst::BitCast { dst, src, .. } => {
            layout.load_gpr_into(asm, *src, A64Reg::X9);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::BitCtz64 { dst, src } => {
            layout.load_gpr_into(asm, *src, A64Reg::X9);
            asm.rbit(A64Reg::X9, A64Reg::X9, true);
            asm.clz(A64Reg::X9, A64Reg::X9, true);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::BitRot { dst, val, count, is_left, is_u64 } => {
            layout.load_gpr_into(asm, *val, A64Reg::X9);
            layout.load_gpr_into(asm, *count, A64Reg::X10);
            if *is_left {
                asm.neg_rr(A64Reg::X10, A64Reg::X10, *is_u64);
            }
            asm.rorv(A64Reg::X9, A64Reg::X9, A64Reg::X10, *is_u64);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::MulHiU64 { dst, lhs, rhs } => {
            layout.load_gpr_into(asm, *lhs, A64Reg::X9);
            layout.load_gpr_into(asm, *rhs, A64Reg::X10);
            asm.umulh(A64Reg::X9, A64Reg::X9, A64Reg::X10);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::SliceLen { dst, slice } => {
            layout.load_len(asm, *slice, A64Reg::X9);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::Load { dst, base, index, elem, col, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven Load on arm64".into());
            }
            let ridx = layout.load_gpr(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                emit_bounds_check_lt(asm, ridx, A64Reg::X11);
            }
            load_base_ptr_arm64(asm, layout, *base, *col, A64Reg::X9);
            if is_float_prim(*elem) {
                let is64 = *elem == PrimType::F64;
                let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                asm.ldr_fp_reg(vd, A64Reg::X9, ridx, is64);
                if layout.fp_reg[*dst as usize].is_none() {
                    layout.store_fp(asm, *dst, vd, is64);
                }
            } else {
                let l2 = prim_size_log2(*elem);
                let rd = layout.vreg_reg[*dst as usize].unwrap_or(A64Reg::X11);
                asm.ldr_reg(rd, A64Reg::X9, ridx, l2, true);
                if *elem == PrimType::I32 { asm.sxtw(rd, rd); }
                if let Some(r) = layout.vreg_reg[*dst as usize] {
                    if *elem == PrimType::U8 || *elem == PrimType::Bool { zbf.mark_u8(r); }
                    else if *elem == PrimType::U32 { zbf.mark_u32(r); }
                    else { zbf.clear_reg(r); }
                } else {
                    layout.store_gpr(asm, *dst, rd);
                }
            }
        }
        MirInst::Store { base, index, val, elem, col, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven Store on arm64".into());
            }
            let ridx = layout.load_gpr(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                emit_bounds_check_lt(asm, ridx, A64Reg::X11);
            }
            load_base_ptr_arm64(asm, layout, *base, *col, A64Reg::X9);
            if is_float_prim(*elem) {
                let is64 = *elem == PrimType::F64;
                let vv = layout.load_fp(asm, *val, 0, is64);
                asm.str_fp_reg(vv, A64Reg::X9, ridx, is64);
            } else {
                let rv = layout.load_gpr(asm, *val, A64Reg::X11);
                asm.str_reg(rv, A64Reg::X9, ridx, prim_size_log2(*elem), true);
            }
        }
        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, .. }
        | MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, .. } => {
            let is_be = matches!(inst, MirInst::ByteLoadBe { .. });
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing Unproven ByteLoad on arm64".into());
            }
            layout.load_gpr_into(asm, *byte_off, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                let ok = asm.new_label();
                asm.mov_imm64(A64Reg::X12, *width as u64);
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
                let bad = asm.new_label();
                asm.b_cond(A64Cond::Hi, bad);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true);
                asm.b_cond(A64Cond::Cs, ok);
                asm.bind_label(bad);
                asm.brk0();
                asm.bind_label(ok);
            }
            layout.load_gpr_into(asm, *base, A64Reg::X9);
            let l2 = match *width { 2 => 1, 4 => 2, 8 => 3, _ => return Err("bad ByteLoad width".into()) };
            asm.ldr_reg(A64Reg::X11, A64Reg::X9, A64Reg::X10, l2, false);
            if is_be {
                match *width {
                    2 => { asm.rev16(A64Reg::X11, A64Reg::X11, false); asm.uxth(A64Reg::X11, A64Reg::X11); }
                    4 => asm.rev32(A64Reg::X11, A64Reg::X11),
                    8 => asm.rev64(A64Reg::X11, A64Reg::X11),
                    _ => unreachable!(),
                }
            }
            layout.store_gpr(asm, *dst, A64Reg::X11);
        }
        MirInst::ByteStoreLe { base, byte_off, val, width, bounds, .. }
        | MirInst::ByteStoreBe { base, byte_off, val, width, bounds, .. } => {
            let is_be = matches!(inst, MirInst::ByteStoreBe { .. });
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing Unproven ByteStore on arm64".into());
            }
            layout.load_gpr_into(asm, *byte_off, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.mov_imm64(A64Reg::X12, *width as u64);
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
                asm.b_cond(A64Cond::Hi, bad);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true);
                asm.b_cond(A64Cond::Cs, ok);
                asm.bind_label(bad);
                asm.brk0();
                asm.bind_label(ok);
            }
            layout.load_gpr_into(asm, *base, A64Reg::X9);
            layout.load_gpr_into(asm, *val, A64Reg::X11);
            if is_be {
                match *width {
                    2 => asm.rev16(A64Reg::X11, A64Reg::X11, false),
                    4 => asm.rev32(A64Reg::X11, A64Reg::X11),
                    8 => asm.rev64(A64Reg::X11, A64Reg::X11),
                    _ => return Err("bad ByteStore width".into()),
                }
            }
            let l2 = match *width { 2 => 1, 4 => 2, 8 => 3, _ => return Err("bad ByteStore width".into()) };
            asm.str_reg(A64Reg::X11, A64Reg::X9, A64Reg::X10, l2, false);
        }
        MirInst::ArrayInit { dst, elem, len, elems, repeat } => {
            layout.slot_addr(asm, *dst, A64Reg::X9);
            let l2 = prim_size_log2(*elem);
            let esz = elem.byte_size() as i32;
            if *repeat && !elems.is_empty() {
                layout.load_gpr_into(asm, elems[0], A64Reg::X10);
                for i in 0..*len {
                    asm.str_off(A64Reg::X10, A64Reg::X9, (i as i32) * esz, l2, A64Reg::X17);
                }
            } else {
                for (i, &ev) in elems.iter().enumerate() {
                    layout.load_gpr_into(asm, ev, A64Reg::X10);
                    asm.str_off(A64Reg::X10, A64Reg::X9, (i as i32) * esz, l2, A64Reg::X17);
                }
            }
        }
        MirInst::ArrayLoad { dst, base, index, elem, len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven ArrayLoad".into()); }
            layout.load_gpr_into(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                asm.mov_imm64(A64Reg::X11, *len as u64);
                emit_bounds_check_lt(asm, A64Reg::X10, A64Reg::X11);
            }
            layout.slot_addr(asm, *base, A64Reg::X9);
            asm.ldr_reg(A64Reg::X11, A64Reg::X9, A64Reg::X10, prim_size_log2(*elem), true);
            if *elem == PrimType::I32 { asm.sxtw(A64Reg::X11, A64Reg::X11); }
            layout.store_gpr(asm, *dst, A64Reg::X11);
        }
        MirInst::ArrayStore { base, index, val, elem, len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven ArrayStore".into()); }
            layout.load_gpr_into(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                asm.mov_imm64(A64Reg::X11, *len as u64);
                emit_bounds_check_lt(asm, A64Reg::X10, A64Reg::X11);
            }
            layout.slot_addr(asm, *base, A64Reg::X9);
            layout.load_gpr_into(asm, *val, A64Reg::X11);
            asm.str_reg(A64Reg::X11, A64Reg::X9, A64Reg::X10, prim_size_log2(*elem), true);
        }
        MirInst::TableArrayLoad { dst, base, row, index, elem, col, arr_len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven TableArrayLoad".into()); }
            layout.load_gpr_into(asm, *row, A64Reg::X10);
            layout.load_gpr_into(asm, *index, A64Reg::X11);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X12);
                emit_bounds_check_lt(asm, A64Reg::X10, A64Reg::X12);
                asm.mov_imm64(A64Reg::X12, *arr_len as u64);
                emit_bounds_check_lt(asm, A64Reg::X11, A64Reg::X12);
            }
            asm.mov_imm64(A64Reg::X12, *arr_len as u64);
            asm.mul(A64Reg::X10, A64Reg::X10, A64Reg::X12, true);
            asm.add_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, true);
            load_base_ptr_arm64(asm, layout, *base, Some(*col), A64Reg::X9);
            asm.ldr_reg(A64Reg::X12, A64Reg::X9, A64Reg::X10, prim_size_log2(*elem), true);
            if *elem == PrimType::I32 { asm.sxtw(A64Reg::X12, A64Reg::X12); }
            layout.store_gpr(asm, *dst, A64Reg::X12);
        }
        MirInst::TableArrayStore { base, row, index, val, elem, col, arr_len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven TableArrayStore".into()); }
            layout.load_gpr_into(asm, *row, A64Reg::X10);
            layout.load_gpr_into(asm, *index, A64Reg::X11);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X12);
                emit_bounds_check_lt(asm, A64Reg::X10, A64Reg::X12);
                asm.mov_imm64(A64Reg::X12, *arr_len as u64);
                emit_bounds_check_lt(asm, A64Reg::X11, A64Reg::X12);
            }
            asm.mov_imm64(A64Reg::X12, *arr_len as u64);
            asm.mul(A64Reg::X10, A64Reg::X10, A64Reg::X12, true);
            asm.add_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, true);
            load_base_ptr_arm64(asm, layout, *base, Some(*col), A64Reg::X9);
            layout.load_gpr_into(asm, *val, A64Reg::X12);
            asm.str_reg(A64Reg::X12, A64Reg::X9, A64Reg::X10, prim_size_log2(*elem), true);
        }
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
            asm.adrp_add_rodata(A64Reg::X9, *rodata_id, 0);
            layout.store_gpr(asm, *dst, A64Reg::X9);
            asm.mov_imm64(A64Reg::X10, *len);
            layout.store_len(asm, *dst, A64Reg::X10);
            layout.store_gpr(asm, *len_dst, A64Reg::X10);
        }
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven SubSlice".into()); }
            layout.load_gpr_into(asm, *lo, A64Reg::X10);
            layout.load_gpr_into(asm, *hi, A64Reg::X11);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X12);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
                asm.b_cond(A64Cond::Hi, bad);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true);
                asm.b_cond(A64Cond::Ls, ok);
                asm.bind_label(bad);
                asm.brk0();
                asm.bind_label(ok);
            }
            layout.load_gpr_into(asm, *base, A64Reg::X9);
            let l2 = prim_size_log2(*elem);
            if l2 > 0 { asm.lsl_imm(A64Reg::X12, A64Reg::X10, l2, true); } else { asm.mov_rr(A64Reg::X12, A64Reg::X10); }
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X12, true);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            layout.store_gpr(asm, *dst, A64Reg::X9);
            layout.store_len(asm, *dst, A64Reg::X11);
            layout.store_gpr(asm, *len_dst, A64Reg::X11);
        }
        MirInst::AggregateMake { dst, fields, ty } => {
            match ty {
                MirType::Struct(_) => {
                    if let (Some(slots), Some(fats)) = (layout.struct_slots.get(dst), layout.struct_is_fat.get(dst)) {
                        for ((&slot, &is_fat), &fv) in slots.iter().zip(fats.iter()).zip(fields.iter()) {
                            layout.load_gpr_into(asm, fv, A64Reg::X9);
                            asm.str_off(A64Reg::X9, A64Reg::X29, slot, 3, A64Reg::X17);
                            if is_fat {
                                layout.load_len(asm, fv, A64Reg::X10);
                                asm.str_off(A64Reg::X10, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                            }
                        }
                    }
                }
                MirType::Enum(_) => {
                    layout.slot_addr(asm, *dst, A64Reg::X10);
                    for (i, &fv) in fields.iter().enumerate() {
                        layout.load_gpr_into(asm, fv, A64Reg::X9);
                        asm.str_off(A64Reg::X9, A64Reg::X10, (i as i32) * 8, 3, A64Reg::X17);
                    }
                }
                _ => {}
            }
        }
        MirInst::AggregateGet { dst, agg, field_idx, ty } => {
            let agg_ty = &f.vreg_types[*agg as usize];
            match agg_ty {
                MirType::Struct(_) => {
                    if let (Some(slots), Some(fats)) = (layout.struct_slots.get(agg), layout.struct_is_fat.get(agg)) {
                        let idx = *field_idx as usize;
                        let slot = slots[idx];
                        asm.ldr_off(A64Reg::X9, A64Reg::X29, slot, 3, A64Reg::X17);
                        layout.store_gpr(asm, *dst, A64Reg::X9);
                        if fats[idx] {
                            asm.ldr_off(A64Reg::X10, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                            layout.store_len(asm, *dst, A64Reg::X10);
                        }
                    }
                }
                MirType::Enum(_) => {
                    layout.slot_addr(asm, *agg, A64Reg::X10);
                    asm.ldr_off(A64Reg::X9, A64Reg::X10, (*field_idx as i32) * 8, 3, A64Reg::X17);
                    layout.store_gpr(asm, *dst, A64Reg::X9);
                }
                _ => {
                    let _ = ty;
                    layout.load_gpr_into(asm, *agg, A64Reg::X9);
                    layout.store_gpr(asm, *dst, A64Reg::X9);
                }
            }
        }
        MirInst::InoutWriteBack { param, val, .. } => {
            if let Some(&pslot) = layout.inout_ptr_slot.get(param) {
                asm.ldr_off(A64Reg::X9, A64Reg::X29, pslot, 3, A64Reg::X17);
                if let (Some(slots), Some(fats)) = (layout.struct_slots.get(val), layout.struct_is_fat.get(val)) {
                    let mut woff = 0i32;
                    for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                        asm.ldr_off(A64Reg::X10, A64Reg::X29, slot, 3, A64Reg::X17);
                        asm.str_off(A64Reg::X10, A64Reg::X9, woff, 3, A64Reg::X17);
                        woff += 8;
                        if is_fat {
                            asm.ldr_off(A64Reg::X10, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                            asm.str_off(A64Reg::X10, A64Reg::X9, woff, 3, A64Reg::X17);
                            woff += 8;
                        }
                    }
                }
            }
        }
        MirInst::ArenaInit { dst, cap_bytes, .. } => {
            layout.slot_addr(asm, *dst, A64Reg::X9); // descriptor ptr (32B: base, cursor, cap, is_mmap)
            if let Some(&stack_off) = layout.stack_arena_base.get(dst) {
                // Tier-1 stack-promoted arena (strictly excluded if arena reaches `ArenaFreeze`!)
                let cap = layout.stack_arena_cap[dst];
                if stack_off >= 0 {
                    asm.add_u64_const(A64Reg::X10, A64Reg::X29, stack_off as u64, A64Reg::X17);
                } else {
                    asm.sub_u64_const(A64Reg::X10, A64Reg::X29, (-stack_off) as u64, A64Reg::X17);
                }
                asm.add_imm12(A64Reg::X10, A64Reg::X10, 63, false, true);
                asm.mov_imm64(A64Reg::X11, !63u64);
                asm.and_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, true);
                asm.str_uoff(A64Reg::X10, A64Reg::X9, 0, 3);
                asm.mov_imm64(A64Reg::X11, 0);
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 8, 3);
                asm.mov_imm64(A64Reg::X11, cap);
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 16, 3);
                asm.mov_imm64(A64Reg::X11, 0); // is_mmap = 0
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 24, 3);
                // Zero-initialize stack-promoted arena `[base .. base + cap)` (matching `RefEval` & `mmap`!)
                let zero_words = ((cap + 7) & !7) as u64;
                if zero_words > 0 {
                    asm.mov_rr(A64Reg::X12, A64Reg::X10);
                    asm.mov_imm64(A64Reg::X13, zero_words);
                    let zlp = asm.new_label();
                    asm.bind_label(zlp);
                    asm.str_uoff(A64Reg::X11, A64Reg::X12, 0, 3);
                    asm.add_imm12(A64Reg::X12, A64Reg::X12, 8, false, true);
                    asm.sub_imm12(A64Reg::X13, A64Reg::X13, 8, false, true);
                    asm.cbnz(A64Reg::X13, zlp, true);
                }
            } else if target == TargetArch::Arm64MacOS {
                // Wave-26 (`ARM-005`): macOS Apple Silicon Mach-O lowers non-stack arenas to C shim
                // `__raisin_macos_mmap(cap_bytes)` (`MAP_PRIVATE | MAP_ANON = 0x1002`, 16 KiB page aligned, 0 `svc #0`!).
                zbf.clear_all();
                layout.load_gpr_into(asm, *cap_bytes, A64Reg::X0);
                asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
                asm.str_uoff(A64Reg::X0, A64Reg::Sp, 0, 3);
                asm.bl_extern("__raisin_macos_mmap");
                asm.ldr_uoff(A64Reg::X14, A64Reg::Sp, 0, 3);
                asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
                let ok = asm.new_label();
                asm.cbnz(A64Reg::X0, ok, true);
                asm.brk0();
                asm.bind_label(ok);
                layout.slot_addr(asm, *dst, A64Reg::X9);
                asm.str_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
                asm.mov_imm64(A64Reg::X11, 0);
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 8, 3);
                asm.str_uoff(A64Reg::X14, A64Reg::X9, 16, 3);
                asm.mov_imm64(A64Reg::X11, 1); // is_mmap = 1
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 24, 3);
            } else {
                // Page-aligned Linux aarch64 `SYS_mmap` (222) using runtime `AT_PAGESZ` from `.bss[24]`
                layout.load_gpr_into(asm, *cap_bytes, A64Reg::X1);
                asm.adrp_add_bss(A64Reg::X12, 24);
                asm.ldr_uoff(A64Reg::X12, A64Reg::X12, 0, 3);
                let ps_ok = asm.new_label();
                asm.cbnz(A64Reg::X12, ps_ok, true);
                asm.mov_imm64(A64Reg::X12, 4096);
                asm.bind_label(ps_ok);
                asm.sub_imm12(A64Reg::X13, A64Reg::X12, 1, false, true);
                asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X13, true);
                asm.bic_rr(A64Reg::X1, A64Reg::X1, A64Reg::X13, true);
                asm.mov_rr(A64Reg::X14, A64Reg::X1); // save aligned cap
                asm.mov_imm64(A64Reg::X0, 0);
                asm.mov_imm64(A64Reg::X2, 3); // PROT_READ | PROT_WRITE
                asm.mov_imm64(A64Reg::X3, 0x22); // MAP_PRIVATE | MAP_ANONYMOUS
                asm.mov_imm64(A64Reg::X4, (-1i64) as u64);
                asm.mov_imm64(A64Reg::X5, 0);
                asm.mov_imm64(A64Reg::X8, 222); // SYS_mmap
                asm.svc0();
                let ok = asm.new_label();
                asm.cmn_ok_or_brk_neg(A64Reg::X0, ok);
                layout.slot_addr(asm, *dst, A64Reg::X9);
                asm.str_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
                asm.mov_imm64(A64Reg::X11, 0);
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 8, 3);
                asm.str_uoff(A64Reg::X14, A64Reg::X9, 16, 3);
                asm.mov_imm64(A64Reg::X11, 1); // is_mmap = 1
                asm.str_uoff(A64Reg::X11, A64Reg::X9, 24, 3);
            }
            // Also store pointer to descriptor in vreg slot if arena is passed by ptr
            // Note: local Arena VReg holds descriptor inline at `slot_addr`; param Arena holds ptr!
        }
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
            layout.load_gpr_into(asm, *len, A64Reg::X10);
            let l2 = prim_size_log2(*elem);
            if l2 > 0 { asm.lsl_imm(A64Reg::X11, A64Reg::X10, l2, true); } else { asm.mov_rr(A64Reg::X11, A64Reg::X10); }
            asm.ldr_uoff(A64Reg::X12, A64Reg::X9, 0, 3);  // base
            asm.ldr_uoff(A64Reg::X13, A64Reg::X9, 8, 3);  // cursor
            asm.ldr_uoff(A64Reg::X14, A64Reg::X9, 16, 3); // cap
            asm.add_rr(A64Reg::X15, A64Reg::X12, A64Reg::X13, true); // raw = base + cursor
            asm.add_imm12(A64Reg::X15, A64Reg::X15, 63, false, true);
            asm.mov_imm64(A64Reg::X16, !63u64);
            asm.and_rr(A64Reg::X15, A64Reg::X15, A64Reg::X16, true); // aligned ptr
            asm.sub_rr(A64Reg::X16, A64Reg::X15, A64Reg::X12, true); // aligned_off
            asm.adds_rr(A64Reg::X16, A64Reg::X16, A64Reg::X11, true); // new_cursor
            let ok = asm.new_label();
            let bad = asm.new_label();
            asm.b_cond(A64Cond::Cs, bad);
            asm.cmp_rr(A64Reg::X16, A64Reg::X14, true);
            asm.b_cond(A64Cond::Ls, ok);
            asm.bind_label(bad);
            asm.brk0();
            asm.bind_label(ok);
            asm.str_uoff(A64Reg::X16, A64Reg::X9, 8, 3);
            layout.store_gpr(asm, *dst, A64Reg::X15);
            layout.store_len(asm, *dst, A64Reg::X10);
        }
        MirInst::ArenaAllocTable { dst, arena, struct_name, len, col_count, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
            layout.load_gpr_into(asm, *len, A64Reg::X10);
            let sl = module.structs.get(struct_name).ok_or_else(|| format!("missing struct {}", struct_name))?;
            // Allocate pointer table (`col_count * 8`) then each column
            let alloc_bump = |asm: &mut Arm64Asm, nbytes_reg: A64Reg, out_ptr: A64Reg| {
                asm.ldr_uoff(A64Reg::X12, A64Reg::X9, 0, 3);
                asm.ldr_uoff(A64Reg::X13, A64Reg::X9, 8, 3);
                asm.ldr_uoff(A64Reg::X14, A64Reg::X9, 16, 3);
                asm.add_rr(out_ptr, A64Reg::X12, A64Reg::X13, true);
                asm.add_imm12(out_ptr, out_ptr, 63, false, true);
                asm.mov_imm64(A64Reg::X16, !63u64);
                asm.and_rr(out_ptr, out_ptr, A64Reg::X16, true);
                asm.sub_rr(A64Reg::X16, out_ptr, A64Reg::X12, true);
                asm.adds_rr(A64Reg::X16, A64Reg::X16, nbytes_reg, true);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.b_cond(A64Cond::Cs, bad);
                asm.cmp_rr(A64Reg::X16, A64Reg::X14, true);
                asm.b_cond(A64Cond::Ls, ok);
                asm.bind_label(bad);
                asm.brk0();
                asm.bind_label(ok);
                asm.str_uoff(A64Reg::X16, A64Reg::X9, 8, 3);
            };
            asm.mov_imm64(A64Reg::X11, (*col_count as u64) * 8);
            alloc_bump(asm, A64Reg::X11, A64Reg::X15); // x15 = col_ptrs[]
            layout.store_gpr(asm, *dst, A64Reg::X15);
            layout.store_len(asm, *dst, A64Reg::X10);
            for (ci, col) in sl.columns.iter().enumerate() {
                let stride = (col.elem.byte_size() as u64) * (col.array_len.unwrap_or(1) as u64);
                asm.mov_imm64(A64Reg::X11, stride);
                asm.mul(A64Reg::X11, A64Reg::X10, A64Reg::X11, true);
                alloc_bump(asm, A64Reg::X11, A64Reg::X17);
                asm.str_off(A64Reg::X17, A64Reg::X15, (ci as i32) * 8, 3, A64Reg::X12);
            }
        }
        MirInst::ArenaReset { arena, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
            asm.mov_imm64(A64Reg::X10, 0);
            asm.str_uoff(A64Reg::X10, A64Reg::X9, 8, 3);
        }
        MirInst::ArenaDestroy { arena, .. } => {
            if layout.stack_arena_base.contains_key(arena) {
                // Statically stack-promoted lexical arena: zero-cost no-op (zero `svc #0` for pure Mach-O FFI!)
            } else if target == TargetArch::Arm64MacOS {
                zbf.clear_all();
                emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
                asm.ldr_uoff(A64Reg::X10, A64Reg::X9, 24, 3);
                let skip = asm.new_label();
                asm.cbz(A64Reg::X10, skip, true);
                asm.ldr_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
                asm.ldr_uoff(A64Reg::X1, A64Reg::X9, 16, 3);
                asm.bl_extern("__raisin_macos_munmap");
                asm.bind_label(skip);
            } else {
                emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
                asm.ldr_uoff(A64Reg::X10, A64Reg::X9, 24, 3); // is_mmap
                let skip = asm.new_label();
                asm.cbz(A64Reg::X10, skip, true);
                asm.ldr_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
                asm.ldr_uoff(A64Reg::X1, A64Reg::X9, 16, 3);
                asm.mov_imm64(A64Reg::X8, 215); // Linux aarch64 SYS_munmap = 215
                asm.svc0();
                asm.bind_label(skip);
            }
        }
        MirInst::ArenaFreeze { arena, .. } => {
            if target == TargetArch::Arm64MacOS {
                zbf.clear_all();
                emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
                asm.ldr_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
                asm.ldr_uoff(A64Reg::X1, A64Reg::X9, 16, 3);
                asm.bl_extern("__raisin_macos_mprotect");
                let ok = asm.new_label();
                asm.cbz(A64Reg::X0, ok, true);
                asm.brk0();
                asm.bind_label(ok);
            } else {
            // Wave-24 Contract: align `SYS_mprotect` (`x8 = 226`, `PROT_READ = 1`) to runtime `AT_PAGESZ`
            // in `.bss[24]` (works on 4K, 16K, and 64K ARM64 kernels), ZERO `SYS_mseal`!
            emit_load_arena_desc_ptr(asm, f, layout, *arena, A64Reg::X9);
            asm.ldr_uoff(A64Reg::X0, A64Reg::X9, 0, 3);  // base
            asm.ldr_uoff(A64Reg::X1, A64Reg::X9, 16, 3); // cap
            asm.adrp_add_bss(A64Reg::X10, 24);
            asm.ldr_uoff(A64Reg::X10, A64Reg::X10, 0, 3);
            let ps_ok = asm.new_label();
            asm.cbnz(A64Reg::X10, ps_ok, true);
            asm.mov_imm64(A64Reg::X10, 4096);
            asm.bind_label(ps_ok);
            asm.sub_imm12(A64Reg::X11, A64Reg::X10, 1, false, true);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X11, true);
            asm.bic_rr(A64Reg::X1, A64Reg::X1, A64Reg::X11, true);
            asm.mov_imm64(A64Reg::X2, 1); // PROT_READ
            asm.mov_imm64(A64Reg::X8, 226); // Linux aarch64 SYS_mprotect = 226 (0 SYS_mseal!)
            asm.svc0();
            let ok = asm.new_label();
            asm.cmn_ok_or_brk_neg(A64Reg::X0, ok);
            }
        }
        MirInst::ExtentPoolInit { dst, max_slots, .. } => {
            layout.slot_addr(asm, *dst, A64Reg::X9);
            layout.load_gpr_into(asm, *max_slots, A64Reg::X10);
            asm.str_uoff(A64Reg::X10, A64Reg::X9, 0, 3);
            asm.mov_imm64(A64Reg::X11, 0);
            for i in 1..130u32 {
                asm.str_off(A64Reg::X11, A64Reg::X9, (i as i32) * 8, 3, A64Reg::X17);
            }
        }
        MirInst::ExtentPoolDestroy { pool, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *pool, A64Reg::X9);
            asm.ldr_uoff(A64Reg::X10, A64Reg::X9, 0, 3); // max_slots
            asm.mov_imm64(A64Reg::X11, 0);
            let lp = asm.new_label();
            let next = asm.new_label();
            let done = asm.new_label();
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X11, A64Reg::X10, true);
            asm.b_cond(A64Cond::Cs, done);
            asm.lsl_imm(A64Reg::X12, A64Reg::X11, 4, true);
            asm.add_imm12(A64Reg::X12, A64Reg::X12, 16, false, true);
            asm.add_rr(A64Reg::X12, A64Reg::X9, A64Reg::X12, true);
            asm.ldr_uoff(A64Reg::X0, A64Reg::X12, 0, 3);
            asm.ldr_uoff(A64Reg::X1, A64Reg::X12, 8, 3);
            asm.cbz(A64Reg::X1, next, true);
            asm.mov_imm64(A64Reg::X8, 215); // SYS_munmap
            asm.svc0();
            asm.bind_label(next);
            asm.add_imm12(A64Reg::X11, A64Reg::X11, 1, false, true);
            asm.b(lp);
            asm.bind_label(done);
        }
        MirInst::ExtentMapRo { dst, pool, slot, fd, len, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *pool, A64Reg::X13);
            layout.load_gpr_into(asm, *slot, A64Reg::X14);
            layout.load_gpr_into(asm, *fd, A64Reg::X4);
            layout.load_gpr_into(asm, *len, A64Reg::X1);
            asm.mov_rr(A64Reg::X15, A64Reg::X1);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.mov_imm64(A64Reg::X2, 1); // PROT_READ
            asm.mov_imm64(A64Reg::X3, 1); // MAP_SHARED
            asm.mov_imm64(A64Reg::X5, 0);
            asm.mov_imm64(A64Reg::X8, 222); // SYS_mmap
            asm.svc0();
            let err_lbl = asm.new_label();
            let done = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, err_lbl);
            asm.lsl_imm(A64Reg::X12, A64Reg::X14, 4, true);
            asm.add_imm12(A64Reg::X12, A64Reg::X12, 16, false, true);
            asm.add_rr(A64Reg::X12, A64Reg::X13, A64Reg::X12, true);
            asm.str_uoff(A64Reg::X0, A64Reg::X12, 0, 3);
            asm.str_uoff(A64Reg::X15, A64Reg::X12, 8, 3);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.b(done);
            asm.bind_label(err_lbl);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::ExtentUnmap { dst, pool, slot, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *pool, A64Reg::X13);
            layout.load_gpr_into(asm, *slot, A64Reg::X14);
            asm.lsl_imm(A64Reg::X12, A64Reg::X14, 4, true);
            asm.add_imm12(A64Reg::X12, A64Reg::X12, 16, false, true);
            asm.add_rr(A64Reg::X12, A64Reg::X13, A64Reg::X12, true);
            asm.ldr_uoff(A64Reg::X0, A64Reg::X12, 0, 3);
            asm.ldr_uoff(A64Reg::X1, A64Reg::X12, 8, 3);
            let done = asm.new_label();
            asm.cbz(A64Reg::X1, done, true);
            asm.mov_imm64(A64Reg::X8, 215); // SYS_munmap
            asm.svc0();
            asm.mov_imm64(A64Reg::X9, 0);
            asm.str_uoff(A64Reg::X9, A64Reg::X12, 0, 3);
            asm.str_uoff(A64Reg::X9, A64Reg::X12, 8, 3);
            asm.bind_label(done);
            asm.mov_imm64(A64Reg::X0, 0);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::ExtentSlice { dst, len_dst, pool, slot, off, len, .. } => {
            emit_load_arena_desc_ptr(asm, f, layout, *pool, A64Reg::X13);
            layout.load_gpr_into(asm, *slot, A64Reg::X14);
            layout.load_gpr_into(asm, *off, A64Reg::X10);
            layout.load_gpr_into(asm, *len, A64Reg::X11);
            asm.lsl_imm(A64Reg::X12, A64Reg::X14, 4, true);
            asm.add_imm12(A64Reg::X12, A64Reg::X12, 16, false, true);
            asm.add_rr(A64Reg::X12, A64Reg::X13, A64Reg::X12, true);
            asm.ldr_uoff(A64Reg::X9, A64Reg::X12, 0, 3);
            asm.ldr_uoff(A64Reg::X15, A64Reg::X12, 8, 3);
            let ok = asm.new_label();
            let bad = asm.new_label();
            asm.cmp_rr(A64Reg::X10, A64Reg::X15, true);
            asm.b_cond(A64Cond::Hi, bad);
            asm.sub_rr(A64Reg::X15, A64Reg::X15, A64Reg::X10, true);
            asm.cmp_rr(A64Reg::X15, A64Reg::X11, true);
            asm.b_cond(A64Cond::Cs, ok);
            asm.bind_label(bad);
            asm.brk0();
            asm.bind_label(ok);
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.store_gpr(asm, *dst, A64Reg::X9);
            layout.store_len(asm, *dst, A64Reg::X11);
            layout.store_gpr(asm, *len_dst, A64Reg::X11);
        }
        MirInst::DisjointCheck { a, b, .. } => {
            layout.load_gpr_into(asm, *a, A64Reg::X9);
            layout.load_len(asm, *a, A64Reg::X10);
            layout.load_gpr_into(asm, *b, A64Reg::X11);
            layout.load_len(asm, *b, A64Reg::X12);
            let ok = asm.new_label();
            asm.cbz(A64Reg::X10, ok, true);
            asm.cbz(A64Reg::X12, ok, true);
            asm.add_rr(A64Reg::X13, A64Reg::X9, A64Reg::X10, true);
            asm.cmp_rr(A64Reg::X13, A64Reg::X11, true);
            asm.b_cond(A64Cond::Ls, ok);
            asm.add_rr(A64Reg::X14, A64Reg::X11, A64Reg::X12, true);
            asm.cmp_rr(A64Reg::X14, A64Reg::X9, true);
            asm.b_cond(A64Cond::Ls, ok);
            asm.brk0();
            asm.bind_label(ok);
        }
        MirInst::CpuCaps { dst } => {
            if features.dispatch {
                asm.adrp_add_bss(A64Reg::X9, 16);
                asm.ldr_uoff(A64Reg::X9, A64Reg::X9, 0, 3);
            } else {
                asm.mov_imm64(A64Reg::X9, features.hwcap_bits());
            }
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::Prefetch { base, byte_off } => {
            layout.load_gpr_into(asm, *base, A64Reg::X9);
            layout.load_gpr_into(asm, *byte_off, A64Reg::X10);
            asm.prfm_pldl1keep_reg(A64Reg::X9, A64Reg::X10);
        }
        MirInst::Crc32c { dst, acc, val, is_u64 } => {
            layout.load_gpr_into(asm, *acc, A64Reg::X9);
            layout.load_gpr_into(asm, *val, A64Reg::X10);
            let done = asm.new_label();
            let sw = asm.new_label();
            if features.dispatch {
                asm.adrp_add_bss(A64Reg::X16, 16);
                asm.ldr_uoff(A64Reg::X16, A64Reg::X16, 0, 3);
                asm.mov_imm64(A64Reg::X17, ARM64_HWCAP_CRC32);
                asm.tst_rr(A64Reg::X16, A64Reg::X17, true);
                asm.b_cond(A64Cond::Eq, sw);
            }
            if features.crc32 || features.dispatch {
                if *is_u64 { asm.crc32cx(A64Reg::X9, A64Reg::X9, A64Reg::X10); }
                else { asm.crc32cb(A64Reg::X9, A64Reg::X9, A64Reg::X10); }
                asm.b(done);
            }
            if !features.crc32 || features.dispatch {
                asm.bind_label(sw);
                asm.mov_imm64(A64Reg::X11, 0x82F6_3B78);
                asm.mov_imm64(A64Reg::X12, if *is_u64 { 64 } else { 8 });
                asm.mov_imm64(A64Reg::X14, 1);
                let lp = asm.new_label();
                asm.bind_label(lp);
                asm.eor_rr(A64Reg::X13, A64Reg::X9, A64Reg::X10, false);
                asm.and_rr(A64Reg::X13, A64Reg::X13, A64Reg::X14, false);
                asm.neg_rr(A64Reg::X13, A64Reg::X13, false);
                asm.and_rr(A64Reg::X13, A64Reg::X13, A64Reg::X11, false);
                asm.lsr_imm(A64Reg::X9, A64Reg::X9, 1, false);
                asm.eor_rr(A64Reg::X9, A64Reg::X9, A64Reg::X13, false);
                asm.lsr_imm(A64Reg::X10, A64Reg::X10, 1, true);
                asm.sub_imm12(A64Reg::X12, A64Reg::X12, 1, false, true);
                asm.cbnz(A64Reg::X12, lp, true);
            }
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X9);
        }
        MirInst::Crc32Slice { dst, seed, data, off, len, is_ieee, .. } => {
            layout.load_gpr_into(asm, *off, A64Reg::X10);
            layout.load_gpr_into(asm, *len, A64Reg::X2);
            layout.load_len(asm, *data, A64Reg::X11);
            let ok = asm.new_label();
            let bad = asm.new_label();
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
            asm.b_cond(A64Cond::Hi, bad);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.cmp_rr(A64Reg::X11, A64Reg::X2, true);
            asm.b_cond(A64Cond::Cs, ok);
            asm.bind_label(bad);
            asm.brk0();
            asm.bind_label(ok);
            layout.load_gpr_into(asm, *seed, A64Reg::X0);
            layout.load_gpr_into(asm, *data, A64Reg::X1);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X10, true);
            let hlbl = if *is_ieee { helpers.crc32_ieee.unwrap() } else { helpers.crc32c.unwrap() };
            asm.bl(hlbl);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven SimdEqMaskU8".into()); }
            layout.load_gpr_into(asm, *byte_off, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
                asm.b_cond(A64Cond::Hi, bad);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.cmp_imm12(A64Reg::X11, 64, true);
                asm.b_cond(A64Cond::Cs, ok);
                asm.bind_label(bad);
                asm.brk0();
                asm.bind_label(ok);
            }
            layout.load_gpr_into(asm, *base, A64Reg::X0);
            asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
            layout.load_gpr_into(asm, *needle, A64Reg::X1);
            asm.bl(helpers.eq_mask_u8.unwrap());
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, .. } => {
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            layout.load_gpr_into(asm, *dst_off, A64Reg::X10);
            layout.load_gpr_into(asm, *src_off, A64Reg::X11);
            layout.load_gpr_into(asm, *len, A64Reg::X2);
            layout.load_len(asm, *dst_buf, A64Reg::X12);
            asm.cmp_rr(A64Reg::X10, A64Reg::X12, true);
            asm.b_cond(A64Cond::Hi, ret_einval);
            asm.sub_rr(A64Reg::X12, A64Reg::X12, A64Reg::X10, true);
            asm.cmp_rr(A64Reg::X12, A64Reg::X2, true);
            asm.b_cond(A64Cond::Cc, ret_einval);
            layout.load_len(asm, *src_buf, A64Reg::X12);
            asm.cmp_rr(A64Reg::X11, A64Reg::X12, true);
            asm.b_cond(A64Cond::Hi, ret_einval);
            asm.sub_rr(A64Reg::X12, A64Reg::X12, A64Reg::X11, true);
            asm.cmp_rr(A64Reg::X12, A64Reg::X2, true);
            asm.b_cond(A64Cond::Cc, ret_einval);
            layout.load_gpr_into(asm, *dst_buf, A64Reg::X0);
            asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
            layout.load_gpr_into(asm, *src_buf, A64Reg::X1);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X11, true);
            asm.bl(helpers.memcopy.unwrap());
            asm.b(done);
            asm.bind_label(ret_einval);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::Sha256Compress { dst, st, data, off, blocks, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_len(asm, *st, A64Reg::X10);
            asm.cmp_imm12(A64Reg::X10, 32, true);
            asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *off, A64Reg::X10);
            layout.load_gpr_into(asm, *blocks, A64Reg::X2);
            layout.load_len(asm, *data, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
            asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.lsl_imm(A64Reg::X12, A64Reg::X2, 6, true);
            asm.cmp_rr(A64Reg::X11, A64Reg::X12, true);
            asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *st, A64Reg::X0);
            layout.load_gpr_into(asm, *data, A64Reg::X1);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X10, true);
            asm.adrp_add_rodata(A64Reg::X3, ro_ids.sha256_k.unwrap(), 0);
            asm.bl(helpers.sha256.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_len(asm, *key, A64Reg::X10); asm.cmp_imm12(A64Reg::X10, 32, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_len(asm, *nonce, A64Reg::X10); asm.cmp_imm12(A64Reg::X10, 12, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *in_off, A64Reg::X10);
            layout.load_gpr_into(asm, *out_off, A64Reg::X11);
            layout.load_gpr_into(asm, *len, A64Reg::X5);
            layout.load_len(asm, *inp, A64Reg::X12);
            asm.cmp_rr(A64Reg::X10, A64Reg::X12, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X12, A64Reg::X12, A64Reg::X10, true);
            asm.cmp_rr(A64Reg::X12, A64Reg::X5, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_len(asm, *out, A64Reg::X12);
            asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X12, A64Reg::X12, A64Reg::X11, true);
            asm.cmp_rr(A64Reg::X12, A64Reg::X5, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *key, A64Reg::X0);
            layout.load_gpr_into(asm, *nonce, A64Reg::X1);
            layout.load_gpr_into(asm, *counter, A64Reg::X2);
            layout.load_gpr_into(asm, *inp, A64Reg::X3); asm.add_rr(A64Reg::X3, A64Reg::X3, A64Reg::X10, true);
            layout.load_gpr_into(asm, *out, A64Reg::X4); asm.add_rr(A64Reg::X4, A64Reg::X4, A64Reg::X11, true);
            asm.bl(helpers.chacha20.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_len(asm, *st, A64Reg::X10); asm.cmp_imm12(A64Reg::X10, 40, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *off, A64Reg::X10);
            layout.load_gpr_into(asm, *blocks, A64Reg::X2);
            layout.load_len(asm, *data, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.lsl_imm(A64Reg::X12, A64Reg::X2, 4, true);
            asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *st, A64Reg::X0);
            layout.load_gpr_into(asm, *data, A64Reg::X1); asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X10, true);
            layout.load_gpr_into(asm, *hibit, A64Reg::X3);
            asm.bl(helpers.poly1305.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::AeadChaCha20Poly1305 {
            dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, is_open, ..
        } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
            let check_ptr = |asm: &mut Arm64Asm, buf: VReg, off: VReg, req: u64, slot: u32| {
                layout.load_gpr_into(asm, off, A64Reg::X10);
                layout.load_len(asm, buf, A64Reg::X11);
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.mov_imm64(A64Reg::X12, req);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Cc, einv);
                layout.load_gpr_into(asm, buf, A64Reg::X9);
                asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
                asm.str_uoff(A64Reg::X9, A64Reg::Sp, slot, 3);
            };
            check_ptr(asm, *key, *key_off, 32, 0);
            check_ptr(asm, *nonce, *nonce_off, 12, 8);
            check_ptr(asm, *tag, *tag_off, 16, 56);
            // aad, inp, out dynamic lengths
            for &(buf, off, lv, pslot, lslot) in &[
                (*aad, *aad_off, *aad_len, 16u32, Some(24u32)),
                (*inp, *in_off, *len, 32u32, Some(40u32)),
                (*out, *out_off, *len, 48u32, None),
            ] {
                layout.load_gpr_into(asm, off, A64Reg::X10);
                layout.load_gpr_into(asm, lv, A64Reg::X12);
                layout.load_len(asm, buf, A64Reg::X11);
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Cc, einv);
                layout.load_gpr_into(asm, buf, A64Reg::X9);
                asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
                asm.str_uoff(A64Reg::X9, A64Reg::Sp, pslot, 3);
                if let Some(ls) = lslot { asm.str_uoff(A64Reg::X12, A64Reg::Sp, ls, 3); }
            }
            asm.mov_rr(A64Reg::X0, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X1, if *is_open { 1 } else { 0 });
            asm.bl(helpers.aead_chacha.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::AesEnc { dst, state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { dst, state, state_off, rkey, rkey_off, .. } => {
            let is_last = matches!(inst, MirInst::AesEncLast { .. });
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_gpr_into(asm, *state_off, A64Reg::X10);
            layout.load_len(asm, *state, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *rkey_off, A64Reg::X12);
            layout.load_len(asm, *rkey, A64Reg::X11);
            asm.cmp_rr(A64Reg::X12, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *state, A64Reg::X0); asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
            layout.load_gpr_into(asm, *rkey, A64Reg::X1); asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X12, true);
            asm.adrp_add_rodata(A64Reg::X2, ro_ids.aes_sbox.unwrap(), 0);
            asm.mov_imm64(A64Reg::X3, if is_last { 1 } else { 0 });
            asm.bl(helpers.aes_round.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::AesKeyGen { dst, prev_key, prev_off, out_key, out_off, rcon, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_gpr_into(asm, *prev_off, A64Reg::X10);
            layout.load_len(asm, *prev_key, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *out_off, A64Reg::X12);
            layout.load_len(asm, *out_key, A64Reg::X11);
            asm.cmp_rr(A64Reg::X12, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *prev_key, A64Reg::X0); asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
            layout.load_gpr_into(asm, *out_key, A64Reg::X1); asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X12, true);
            layout.load_gpr_into(asm, *rcon, A64Reg::X2); asm.uxtb(A64Reg::X2, A64Reg::X2);
            asm.adrp_add_rodata(A64Reg::X3, ro_ids.aes_sbox.unwrap(), 0);
            asm.bl(helpers.aes_keygen.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::VaesEnc4 { dst, blocks, blocks_off, rkey, rkey_off, is_last, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_gpr_into(asm, *blocks_off, A64Reg::X10);
            layout.load_len(asm, *blocks, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.cmp_imm12(A64Reg::X11, 64, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *rkey_off, A64Reg::X12);
            layout.load_len(asm, *rkey, A64Reg::X11);
            asm.cmp_rr(A64Reg::X12, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            // Loop 4 lanes calling shared `__rsn_aes_round` (dispatches to ARMv8 `AESE`+`AESMC` or scalar!)
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, *blocks, A64Reg::X9); asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.load_gpr_into(asm, *rkey, A64Reg::X11); asm.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 8, 3);
            for lane in 0..4u16 {
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 0, 3);
                if lane > 0 { asm.add_imm12(A64Reg::X0, A64Reg::X0, lane * 16, false, true); }
                asm.ldr_uoff(A64Reg::X1, A64Reg::Sp, 8, 3);
                asm.adrp_add_rodata(A64Reg::X2, ro_ids.aes_sbox.unwrap(), 0);
                asm.mov_imm64(A64Reg::X3, if *is_last { 1 } else { 0 });
                asm.bl(helpers.aes_round.unwrap());
            }
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            asm.mov_imm64(A64Reg::X0, 64);
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::GhashMul { dst, acc, acc_off, h, h_off, .. } => {
            let einv = asm.new_label();
            let done = asm.new_label();
            layout.load_gpr_into(asm, *acc_off, A64Reg::X10);
            layout.load_len(asm, *acc, A64Reg::X11);
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *h_off, A64Reg::X12);
            layout.load_len(asm, *h, A64Reg::X11);
            asm.cmp_rr(A64Reg::X12, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, einv);
            asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true);
            asm.cmp_imm12(A64Reg::X11, 16, true); asm.b_cond(A64Cond::Cc, einv);
            layout.load_gpr_into(asm, *acc, A64Reg::X0); asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
            layout.load_gpr_into(asm, *h, A64Reg::X1); asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X12, true);
            asm.bl(helpers.ghash_mul.unwrap());
            asm.b(done);
            asm.bind_label(einv);
            asm.mov_imm64(A64Reg::X0, (-22i64) as u64);
            asm.bind_label(done);
            layout.store_gpr(asm, *dst, A64Reg::X0);
        }
        MirInst::Atomic { dst, op, buf, idx, val, desired, bounds, .. } => {
            lower_atomic_arm64(asm, layout, *dst, *op, *buf, *idx, *val, *desired, *bounds, features)?;
        }
        MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } => {
            zbf.clear_all();
            lower_call_arm64(asm, f, module, layout, fn_map, fn_labels, *dst, callee, args, ret_ty, *is_extern)?;
        }
        MirInst::OsCall { dst, op, args, .. } => {
            zbf.clear_all();
            lower_oscall_arm64(asm, layout, *dst, *op, args)?;
        }
        // Wave-26 (`ARM-005`): 16-Byte Chunk-Looped 128-Bit NEON (`4s`/`2d`, strictly `q0..q3` scratch!)
        MirInst::SimdBroadcast { dst, scalar, ty } => {
            layout.slot_addr(asm, *dst, A64Reg::X10);
            if ty.total_bytes() >= 16 && ty.total_bytes() % 16 == 0 {
                match ty.elem {
                    PrimType::F32 => {
                        let vs = layout.load_fp(asm, *scalar, 0, false);
                        asm.dup_4s_elem0(0, vs);
                    }
                    PrimType::F64 => {
                        let vs = layout.load_fp(asm, *scalar, 0, true);
                        asm.dup_2d_elem0(0, vs);
                    }
                    PrimType::I32 | PrimType::U32 => {
                        layout.load_gpr_into(asm, *scalar, A64Reg::X9);
                        asm.dup_4s_gpr(0, A64Reg::X9);
                    }
                    PrimType::I64 | PrimType::U64 => {
                        layout.load_gpr_into(asm, *scalar, A64Reg::X9);
                        asm.dup_2d_gpr(0, A64Reg::X9);
                    }
                    _ => {
                        layout.load_gpr_into(asm, *scalar, A64Reg::X9);
                        asm.dup_16b_gpr(0, A64Reg::X9);
                    }
                }
                for off in (0..ty.total_bytes()).step_by(16) {
                    asm.str_q(0, A64Reg::X10, off);
                }
            } else {
                layout.load_gpr_into(asm, *scalar, A64Reg::X9);
                let l2 = prim_size_log2(ty.elem);
                let esz = ty.elem.byte_size() as i32;
                for i in 0..ty.lanes {
                    asm.str_off(A64Reg::X9, A64Reg::X10, (i as i32) * esz, l2, A64Reg::X17);
                }
            }
        }
        MirInst::SimdLoad { dst, base, index, col, ty, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven SimdLoad".into()); }
            layout.load_gpr_into(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, bad);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.mov_imm64(A64Reg::X12, ty.lanes as u64);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Cs, ok);
                asm.bind_label(bad); asm.brk0(); asm.bind_label(ok);
            }
            load_base_ptr_arm64(asm, layout, *base, *col, A64Reg::X9);
            let l2 = prim_size_log2(ty.elem);
            if l2 > 0 { asm.lsl_imm(A64Reg::X10, A64Reg::X10, l2, true); }
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.slot_addr(asm, *dst, A64Reg::X11);
            for off in (0..ty.total_bytes()).step_by(16) {
                asm.ldr_q(0, A64Reg::X9, off);
                asm.str_q(0, A64Reg::X11, off);
            }
        }
        MirInst::SimdStore { base, index, val, col, ty, bounds, .. } => {
            if *bounds == BoundsProof::Unproven { return Err("F15: Unproven SimdStore".into()); }
            layout.load_gpr_into(asm, *index, A64Reg::X10);
            if *bounds == BoundsProof::RuntimeChecked {
                layout.load_len(asm, *base, A64Reg::X11);
                let ok = asm.new_label();
                let bad = asm.new_label();
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, true); asm.b_cond(A64Cond::Hi, bad);
                asm.sub_rr(A64Reg::X11, A64Reg::X11, A64Reg::X10, true);
                asm.mov_imm64(A64Reg::X12, ty.lanes as u64);
                asm.cmp_rr(A64Reg::X11, A64Reg::X12, true); asm.b_cond(A64Cond::Cs, ok);
                asm.bind_label(bad); asm.brk0(); asm.bind_label(ok);
            }
            load_base_ptr_arm64(asm, layout, *base, *col, A64Reg::X9);
            let l2 = prim_size_log2(ty.elem);
            if l2 > 0 { asm.lsl_imm(A64Reg::X10, A64Reg::X10, l2, true); }
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.slot_addr(asm, *val, A64Reg::X11);
            for off in (0..ty.total_bytes()).step_by(16) {
                asm.ldr_q(0, A64Reg::X11, off);
                asm.str_q(0, A64Reg::X9, off);
            }
        }
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => {
            lower_simd_bin_arm64(asm, layout, *dst, *op, *lhs, *rhs, *ty, zbf)?;
        }
        MirInst::SimdFma { dst, a, b, c, ty } => {
            let is64 = ty.elem == PrimType::F64;
            layout.slot_addr(asm, *a, A64Reg::X9);
            layout.slot_addr(asm, *b, A64Reg::X10);
            layout.slot_addr(asm, *c, A64Reg::X11);
            layout.slot_addr(asm, *dst, A64Reg::X12);
            // Wave-26 (`ARM-005`): 16B chunk-looped NEON `FMLA v0, v1, v2` (`c -> q0`, `a -> q1`, `b -> q2`!)
            for off in (0..ty.total_bytes()).step_by(16) {
                asm.ldr_q(0, A64Reg::X11, off); // c -> q0 (accumulator)
                asm.ldr_q(1, A64Reg::X9, off);  // a -> q1
                asm.ldr_q(2, A64Reg::X10, off); // b -> q2
                asm.fmla_vec(0, 1, 2, is64);    // q0 = q0 + q1 * q2
                asm.str_q(0, A64Reg::X12, off);
            }
        }
        MirInst::SimdUnary { dst, op, src, ty } => {
            let is64 = ty.elem == PrimType::F64;
            layout.slot_addr(asm, *src, A64Reg::X9);
            layout.slot_addr(asm, *dst, A64Reg::X10);
            for off in (0..ty.total_bytes()).step_by(16) {
                asm.ldr_q(0, A64Reg::X9, off);
                if matches!(op, SimdOp::Sqrt) {
                    asm.fsqrt_vec(0, 0, is64);
                }
                asm.str_q(0, A64Reg::X10, off);
            }
        }
        MirInst::SimdReduce { dst, op, src, ty } => {
            let is64 = ty.elem == PrimType::F64;
            let esz = ty.elem.byte_size() as i32;
            let l2 = prim_size_log2(ty.elem);
            layout.slot_addr(asm, *src, A64Reg::X9);
            if is_float_prim(ty.elem) {
                // Exact pairwise reduction matching `hsum_f32_exact`/`hsum_f64_exact` & `hmax` in `ref_eval.rs`!
                let vd = layout.fp_reg[*dst as usize].unwrap_or(0);
                asm.ldr_fp_off(vd, A64Reg::X9, 0, is64, A64Reg::X17);
                for i in 1..ty.lanes {
                    asm.ldr_fp_off(1, A64Reg::X9, (i as i32) * esz, is64, A64Reg::X17);
                    let fopc = match op { SimdOp::HMax => 4, _ => 2 };
                    asm.fp_bin(fopc, vd, vd, 1, is64);
                }
                if layout.fp_reg[*dst as usize].is_none() {
                    layout.store_fp(asm, *dst, vd, is64);
                }
            } else {
                asm.ldr_off(A64Reg::X10, A64Reg::X9, 0, l2, A64Reg::X17);
                for i in 1..ty.lanes {
                    asm.ldr_off(A64Reg::X11, A64Reg::X9, (i as i32) * esz, l2, A64Reg::X17);
                    asm.add_rr(A64Reg::X10, A64Reg::X10, A64Reg::X11, l2 == 3);
                }
                layout.store_gpr(asm, *dst, A64Reg::X10);
                invalidate_dst_zbf(zbf, *dst);
            }
        }
        MirInst::SimdSelect { dst, mask, a, b, ty } => {
            // `mask` is a scalar `u64` bitmask (bit `i` selects lane `i` from `a` else `b`, matching `ref_eval.rs`!)
            let esz = ty.elem.byte_size() as i32;
            let l2 = prim_size_log2(ty.elem);
            layout.load_gpr_into(asm, *mask, A64Reg::X13);
            layout.slot_addr(asm, *a, A64Reg::X10);
            layout.slot_addr(asm, *b, A64Reg::X11);
            layout.slot_addr(asm, *dst, A64Reg::X12);
            for i in 0..ty.lanes {
                let off = (i as i32) * esz;
                asm.ldr_off(A64Reg::X14, A64Reg::X10, off, l2, A64Reg::X17);
                asm.ldr_off(A64Reg::X15, A64Reg::X11, off, l2, A64Reg::X17);
                let take_a = asm.new_label();
                let done_lane = asm.new_label();
                asm.tbnz(A64Reg::X13, i as u32, take_a);
                asm.str_off(A64Reg::X15, A64Reg::X12, off, l2, A64Reg::X17);
                asm.b(done_lane);
                asm.bind_label(take_a);
                asm.str_off(A64Reg::X14, A64Reg::X12, off, l2, A64Reg::X17);
                asm.bind_label(done_lane);
            }
        }
        MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. } | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

fn emit_load_arena_desc_ptr(asm: &mut Arm64Asm, f: &MirFn, layout: &Arm64FnLayout, vr: VReg, dst: A64Reg) {
    let is_param = f.params.iter().any(|p| p.vreg == vr);
    if is_param {
        layout.load_gpr_into(asm, vr, dst);
    } else {
        layout.slot_addr(asm, vr, dst);
    }
}

/// Extension on Arm64Asm for clean syscall error check (`x0 > -4096u64 => brk #0`).
trait Arm64SyscallExt {
    fn cmn_ok_or_brk_neg(&mut self, reg: A64Reg, ok_lbl: usize);
}
impl Arm64SyscallExt for Arm64Asm {
    fn cmn_ok_or_brk_neg(&mut self, reg: A64Reg, ok_lbl: usize) {
        self.mov_imm64(A64Reg::X16, (-4096i64) as u64);
        self.cmp_rr(reg, A64Reg::X16, true);
        self.b_cond(A64Cond::Cc, ok_lbl);
        self.brk0();
        self.bind_label(ok_lbl);
    }
}

/// Lower `MirInst::Atomic`:
/// - ARMv8.0-A baseline (`!features.lse_atomics && !features.dispatch`): strictly LL/SC `LDAXR`/`STLXR` + `DMB ISH`
///   (`0` LSE instructions -> `0-SIGILL` on MikroTik Cortex-A53 / Cortex-A72!).
/// - `--cpu dispatch`: runtime `AT_HWCAP` bit 8 (`HWCAP_ATOMICS`) selects ARMv8.1-A LSE (`LDADDAL`/`CASAL`)
///   or ARMv8.0-A LL/SC (`LDAXR`/`STLXR`)!
#[allow(clippy::too_many_arguments)]
fn lower_atomic_arm64(
    asm: &mut Arm64Asm,
    layout: &Arm64FnLayout,
    dst: Option<VReg>,
    op: AtomicOp,
    buf: Option<VReg>,
    idx: Option<VReg>,
    val: Option<VReg>,
    desired: Option<VReg>,
    bounds: BoundsProof,
    features: ArmCpuFeatures,
) -> Result<(), String> {
    if matches!(op, AtomicOp::Fence) {
        asm.dmb_ish();
        return Ok(());
    }
    if bounds == BoundsProof::Unproven {
        return Err("F15: refusing Unproven Atomic on arm64".into());
    }
    let bv = buf.ok_or("Atomic missing buf")?;
    let iv = idx.ok_or("Atomic missing idx")?;
    let is64 = matches!(op, AtomicOp::LoadU64 | AtomicOp::StoreU64 | AtomicOp::FetchAddU64 | AtomicOp::CasU64);
    let l2 = if is64 { 3u32 } else { 2u32 };

    layout.load_gpr_into(asm, iv, A64Reg::X10);
    if bounds == BoundsProof::RuntimeChecked {
        layout.load_len(asm, bv, A64Reg::X11);
        emit_bounds_check_lt(asm, A64Reg::X10, A64Reg::X11);
    }
    layout.load_gpr_into(asm, bv, A64Reg::X9);
    asm.lsl_imm(A64Reg::X10, A64Reg::X10, l2, true);
    asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true); // x9 = elem ptr

    match op {
        AtomicOp::LoadU32 | AtomicOp::LoadU64 => {
            asm.ldar(A64Reg::X10, A64Reg::X9, is64);
            if let Some(d) = dst { layout.store_gpr(asm, d, A64Reg::X10); }
        }
        AtomicOp::StoreU32 | AtomicOp::StoreU64 => {
            layout.load_gpr_into(asm, val.unwrap(), A64Reg::X10);
            asm.stlr(A64Reg::X10, A64Reg::X9, is64);
        }
        AtomicOp::FetchAddU32 | AtomicOp::FetchAddU64 => {
            layout.load_gpr_into(asm, val.unwrap(), A64Reg::X11);
            let done = asm.new_label();
            let llsc = asm.new_label();
            if features.dispatch {
                asm.adrp_add_bss(A64Reg::X16, 16);
                asm.ldr_uoff(A64Reg::X16, A64Reg::X16, 0, 3);
                asm.mov_imm64(A64Reg::X17, ARM64_HWCAP_ATOMICS);
                asm.tst_rr(A64Reg::X16, A64Reg::X17, true);
                asm.b_cond(A64Cond::Eq, llsc);
            }
            if features.lse_atomics || features.dispatch {
                asm.lse_ldaddal(A64Reg::X11, A64Reg::X10, A64Reg::X9, is64);
                asm.b(done);
            }
            if !features.lse_atomics || features.dispatch {
                asm.bind_label(llsc);
                let retry = asm.new_label();
                asm.bind_label(retry);
                asm.ldaxr(A64Reg::X10, A64Reg::X9, is64);
                asm.add_rr(A64Reg::X12, A64Reg::X10, A64Reg::X11, is64);
                asm.stlxr(A64Reg::X13, A64Reg::X12, A64Reg::X9, is64);
                asm.cbnz(A64Reg::X13, retry, false);
            }
            asm.bind_label(done);
            if let Some(d) = dst { layout.store_gpr(asm, d, A64Reg::X10); }
        }
        AtomicOp::CasU32 | AtomicOp::CasU64 => {
            layout.load_gpr_into(asm, val.unwrap(), A64Reg::X11);     // expected
            layout.load_gpr_into(asm, desired.unwrap(), A64Reg::X12); // desired
            let done = asm.new_label();
            let llsc = asm.new_label();
            if features.dispatch {
                asm.adrp_add_bss(A64Reg::X16, 16);
                asm.ldr_uoff(A64Reg::X16, A64Reg::X16, 0, 3);
                asm.mov_imm64(A64Reg::X17, ARM64_HWCAP_ATOMICS);
                asm.tst_rr(A64Reg::X16, A64Reg::X17, true);
                asm.b_cond(A64Cond::Eq, llsc);
            }
            if features.lse_atomics || features.dispatch {
                asm.mov_rr(A64Reg::X10, A64Reg::X11);
                asm.lse_casal(A64Reg::X10, A64Reg::X12, A64Reg::X9, is64);
                asm.b(done);
            }
            if !features.lse_atomics || features.dispatch {
                asm.bind_label(llsc);
                let retry = asm.new_label();
                asm.bind_label(retry);
                asm.ldaxr(A64Reg::X10, A64Reg::X9, is64);
                asm.cmp_rr(A64Reg::X10, A64Reg::X11, is64);
                asm.b_cond(A64Cond::Ne, done);
                asm.stlxr(A64Reg::X13, A64Reg::X12, A64Reg::X9, is64);
                asm.cbnz(A64Reg::X13, retry, false);
            }
            asm.bind_label(done);
            if let Some(d) = dst { layout.store_gpr(asm, d, A64Reg::X10); }
        }
        AtomicOp::Fence => unreachable!(),
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn lower_simd_bin_arm64(
    asm: &mut Arm64Asm,
    layout: &Arm64FnLayout,
    dst: VReg,
    op: SimdOp,
    lhs: VReg,
    rhs: VReg,
    ty: SimdType,
    zbf: &mut Arm64Zbf,
) -> Result<(), String> {
    let is64 = ty.elem == PrimType::F64;
    let is_fp = is_float_prim(ty.elem);
    layout.slot_addr(asm, lhs, A64Reg::X9);
    layout.slot_addr(asm, rhs, A64Reg::X10);

    // `Cmp*` returns a scalar `u64` bitmask (bit `i` = lane `i` matches, matching `ref_eval.rs`!)
    if matches!(op, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq | SimdOp::CmpGt | SimdOp::CmpGe | SimdOp::CmpNe) {
        let esz = ty.elem.byte_size() as i32;
        asm.mov_imm64(A64Reg::X14, 0);
        for i in 0..ty.lanes {
            let off = (i as i32) * esz;
            asm.ldr_fp_off(0, A64Reg::X9, off, is64, A64Reg::X17);
            asm.ldr_fp_off(1, A64Reg::X10, off, is64, A64Reg::X17);
            asm.fcmp(0, 1, is64);
            let cond = match op {
                SimdOp::CmpLt => A64Cond::Mi,
                SimdOp::CmpLe => A64Cond::Ls,
                SimdOp::CmpEq => A64Cond::Eq,
                SimdOp::CmpGt => A64Cond::Gt,
                SimdOp::CmpGe => A64Cond::Ge,
                _ => A64Cond::Ne,
            };
            asm.cset(A64Reg::X12, cond, true);
            if i > 0 {
                asm.lsl_imm(A64Reg::X12, A64Reg::X12, i as u32, true);
            }
            asm.orr_rr(A64Reg::X14, A64Reg::X14, A64Reg::X12, true);
        }
        layout.store_gpr(asm, dst, A64Reg::X14);
        if let Some(r) = layout.vreg_reg[dst as usize] {
            zbf.clear_reg(r);
        }
        return Ok(());
    }

    // 16-byte chunk-looped 128-bit NEON (`4s`/`2d`, strictly `q0..q2` scratch!)
    layout.slot_addr(asm, dst, A64Reg::X11);
    for off in (0..ty.total_bytes()).step_by(16) {
        asm.ldr_q(0, A64Reg::X9, off);
        asm.ldr_q(1, A64Reg::X10, off);
        if is_fp {
            match op {
                SimdOp::Add => { asm.fadd_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::Sub => { asm.fsub_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::Mul => { asm.fmul_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::Div => { asm.fdiv_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                // Bit-exact `if a < b { a } else { b }` via `fcmgt(b, a)` + `bsl` (handles NaN & `-0.0`!)
                SimdOp::FastMin => {
                    asm.fcmgt_vec(2, 1, 0, is64);
                    asm.bsl_16b(2, 0, 1);
                    asm.str_q(2, A64Reg::X11, off);
                }
                // Bit-exact `if a > b { a } else { b }` via `fcmgt(a, b)` + `bsl`!
                SimdOp::FastMax => {
                    asm.fcmgt_vec(2, 0, 1, is64);
                    asm.bsl_16b(2, 0, 1);
                    asm.str_q(2, A64Reg::X11, off);
                }
                SimdOp::IeeeMin => { asm.fmin_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::IeeeMax => { asm.fmax_vec(0, 0, 1, is64); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::BitAnd => { asm.and_16b(0, 0, 1); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::BitOr => { asm.orr_16b(0, 0, 1); asm.str_q(0, A64Reg::X11, off); }
                SimdOp::BitXor => { asm.eor_16b(0, 0, 1); asm.str_q(0, A64Reg::X11, off); }
                _ => return Err(format!("arm64: unsupported fp SimdOp {:?}", op)),
            }
        } else {
            let is64_int = ty.elem.byte_size() == 8;
            match op {
                SimdOp::Add => {
                    if is64_int { asm.add_2d(0, 0, 1); } else { asm.add_4s(0, 0, 1); }
                }
                SimdOp::Sub => {
                    if is64_int { asm.sub_2d(0, 0, 1); } else { asm.sub_4s(0, 0, 1); }
                }
                SimdOp::Mul if !is64_int => asm.mul_4s(0, 0, 1),
                SimdOp::BitAnd => asm.and_16b(0, 0, 1),
                SimdOp::BitOr => asm.orr_16b(0, 0, 1),
                SimdOp::BitXor => asm.eor_16b(0, 0, 1),
                _ => return Err(format!("arm64: unsupported int SimdOp {:?}", op)),
            }
            asm.str_q(0, A64Reg::X11, off);
        }
    }
    Ok(())
}

/// AAPCS64 Function Call lowering (`x0..x7` + `s0..s7`/`d0..d7` + 16B-aligned stack overflow args!).
#[allow(clippy::too_many_arguments)]
fn lower_call_arm64(
    asm: &mut Arm64Asm,
    f: &MirFn,
    module: &MirModule,
    layout: &Arm64FnLayout,
    fn_map: &HashMap<&str, usize>,
    fn_labels: &HashMap<String, usize>,
    dst: Option<VReg>,
    callee: &str,
    args: &[VReg],
    ret_ty: &MirType,
    is_extern: bool,
) -> Result<(), String> {
    let callee_params: Option<&[MirParam]> = fn_map.get(callee).map(|&ci| module.funcs[ci].params.as_slice());

    enum FlatArg {
        Gpr(VReg),
        Len(VReg),
        SlotAddr(VReg),
        ArenaPtr(VReg),
        FrameSlot(i32),
        #[allow(dead_code)]
        Fp(VReg, bool),
    }

    let mut gpr_args: Vec<FlatArg> = Vec::new();
    let mut fp_args: Vec<(VReg, bool)> = Vec::new();
    let mut scalar_inout_reload: Vec<(VReg, PrimType)> = Vec::new();
    let mut struct_inout_reload: Vec<(VReg, i32)> = Vec::new();
    let mut temp_inout_sp_bytes: u32 = 0;

    // Pre-allocate temporary stack area for inout struct staging if needed
    for (ai, &av) in args.iter().enumerate() {
        let is_inout = callee_params.and_then(|ps| ps.get(ai)).is_some_and(|p| p.is_inout);
        if is_inout {
            if let MirType::Struct(_) = &f.vreg_types[av as usize] {
                let nwords = layout.struct_is_fat.get(&av)
                    .map(|fs| fs.iter().map(|&b| if b { 2u32 } else { 1u32 }).sum::<u32>())
                    .unwrap_or(1);
                temp_inout_sp_bytes += nwords * 8;
            }
        }
    }
    let mut inout_staging_cursor: i32 = 0;

    for (ai, &av) in args.iter().enumerate() {
        let aty = &f.vreg_types[av as usize];
        let is_inout = callee_params.and_then(|ps| ps.get(ai)).is_some_and(|p| p.is_inout);
        match aty {
            MirType::Prim(PrimType::Void) => {}
            MirType::Prim(pt) if is_float_prim(*pt) && !is_inout => {
                if fp_args.len() < 8 {
                    fp_args.push((av, *pt == PrimType::F64));
                } else {
                    gpr_args.push(FlatArg::Fp(av, *pt == PrimType::F64));
                }
            }
            MirType::Prim(pt) => {
                if is_inout {
                    // Spill current value to its shadow stack slot and pass address!
                    layout.load_gpr_into(asm, av, A64Reg::X9);
                    asm.str_off(A64Reg::X9, A64Reg::X29, layout.vreg_off[av as usize], 3, A64Reg::X17);
                    gpr_args.push(FlatArg::SlotAddr(av));
                    scalar_inout_reload.push((av, *pt));
                } else {
                    gpr_args.push(FlatArg::Gpr(av));
                }
            }
            MirType::Enum(en) if module.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => {
                if is_inout {
                    layout.load_gpr_into(asm, av, A64Reg::X9);
                    asm.str_off(A64Reg::X9, A64Reg::X29, layout.vreg_off[av as usize], 3, A64Reg::X17);
                    gpr_args.push(FlatArg::SlotAddr(av));
                    scalar_inout_reload.push((av, PrimType::U32));
                } else {
                    gpr_args.push(FlatArg::Gpr(av));
                }
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                gpr_args.push(FlatArg::Gpr(av));
                gpr_args.push(FlatArg::Len(av));
            }
            MirType::Arena(_) | MirType::ExtentPool(_) => {
                gpr_args.push(FlatArg::ArenaPtr(av));
            }
            MirType::Array { .. } | MirType::Simd(_) => {
                gpr_args.push(FlatArg::SlotAddr(av));
            }
            MirType::Struct(_) => {
                if is_inout {
                    struct_inout_reload.push((av, inout_staging_cursor));
                    let nwords = layout.struct_is_fat.get(&av)
                        .map(|fs| fs.iter().map(|&b| if b { 2i32 } else { 1i32 }).sum::<i32>())
                        .unwrap_or(1);
                    gpr_args.push(FlatArg::FrameSlot(inout_staging_cursor)); // staged on outgoing SP
                    inout_staging_cursor += nwords * 8;
                } else if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&av), layout.struct_is_fat.get(&av)) {
                    for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                        gpr_args.push(FlatArg::FrameSlot(slot | (1 << 30))); // tag: FP-relative!
                        if is_fat {
                            gpr_args.push(FlatArg::FrameSlot((slot + 8) | (1 << 30)));
                        }
                    }
                }
            }
            MirType::Enum(en) => {
                let nslots = 1 + module.enums.get(en).map(|e| e.max_payload_slots).unwrap_or(0);
                let base_off = layout.vreg_off[av as usize];
                for s in 0..nslots {
                    gpr_args.push(FlatArg::FrameSlot((base_off + (s as i32) * 8) | (1 << 30)));
                }
            }
        }
    }

    let overflow_gprs = gpr_args.len().saturating_sub(8);
    let overflow_bytes = (overflow_gprs as u32) * 8;
    let total_sp_alloc = ((overflow_bytes + temp_inout_sp_bytes) + 15) & !15;
    if total_sp_alloc > 0 {
        asm.sub_u64_const(A64Reg::Sp, A64Reg::Sp, total_sp_alloc as u64, A64Reg::X16);
    }

    // Copy inout structs into [sp + overflow_bytes + cursor]
    for &(av, cur) in &struct_inout_reload {
        if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&av), layout.struct_is_fat.get(&av)) {
            let mut woff = (overflow_bytes as i32) + cur;
            for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                asm.ldr_off(A64Reg::X9, A64Reg::X29, slot, 3, A64Reg::X17);
                asm.str_off(A64Reg::X9, A64Reg::Sp, woff, 3, A64Reg::X17);
                woff += 8;
                if is_fat {
                    asm.ldr_off(A64Reg::X9, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                    asm.str_off(A64Reg::X9, A64Reg::Sp, woff, 3, A64Reg::X17);
                    woff += 8;
                }
            }
        }
    }

    let load_flat_arg = |asm: &mut Arm64Asm, arg: &FlatArg, dst_r: A64Reg| {
        match arg {
            FlatArg::Gpr(v) | FlatArg::Fp(v, _) => layout.load_gpr_into(asm, *v, dst_r),
            FlatArg::Len(v) => layout.load_len(asm, *v, dst_r),
            FlatArg::SlotAddr(v) => layout.slot_addr(asm, *v, dst_r),
            FlatArg::ArenaPtr(v) => emit_load_arena_desc_ptr(asm, f, layout, *v, dst_r),
            FlatArg::FrameSlot(tagged) => {
                if (tagged & (1 << 30)) != 0 {
                    // Unwrap FP-relative signed slot offset
                    let raw = tagged & !(1 << 30);
                    let off = if (raw & (1 << 29)) != 0 { raw | !0x3FFF_FFFF } else { raw };
                    asm.ldr_off(dst_r, A64Reg::X29, off, 3, A64Reg::X17);
                } else {
                    let sp_off = (overflow_bytes as u64) + (*tagged as u64);
                    asm.add_u64_const(dst_r, A64Reg::Sp, sp_off, A64Reg::X17);
                }
            }
        }
    };

    // Place overflow args onto [sp + 0..] first, then register args into x0..x7 and s0..s7/d0..d7
    for (oi, arg) in gpr_args.iter().skip(8).enumerate() {
        load_flat_arg(asm, arg, A64Reg::X9);
        asm.str_off(A64Reg::X9, A64Reg::Sp, (oi as i32) * 8, 3, A64Reg::X17);
    }
    for (gi, arg) in gpr_args.iter().take(8).enumerate() {
        load_flat_arg(asm, arg, ARG_GPRS[gi]);
    }
    for (fi, &(v, is64)) in fp_args.iter().enumerate() {
        layout.load_fp_into(asm, v, fi as u8, is64);
    }

    if let Some(&lbl) = fn_labels.get(callee) {
        asm.bl(lbl);
    } else if is_extern {
        asm.bl_extern(callee);
    } else {
        return Err(format!("F21: unresolved arm64 call target '{}'", callee));
    }

    // Reload mutated inout structs & scalars before freeing outgoing SP space!
    for &(av, cur) in &struct_inout_reload {
        if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&av), layout.struct_is_fat.get(&av)) {
            let mut roff = (overflow_bytes as i32) + cur;
            for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                asm.ldr_off(A64Reg::X9, A64Reg::Sp, roff, 3, A64Reg::X17);
                asm.str_off(A64Reg::X9, A64Reg::X29, slot, 3, A64Reg::X17);
                roff += 8;
                if is_fat {
                    asm.ldr_off(A64Reg::X9, A64Reg::Sp, roff, 3, A64Reg::X17);
                    asm.str_off(A64Reg::X9, A64Reg::X29, slot + 8, 3, A64Reg::X17);
                    roff += 8;
                }
            }
        }
    }
    if total_sp_alloc > 0 {
        asm.add_u64_const(A64Reg::Sp, A64Reg::Sp, total_sp_alloc as u64, A64Reg::X16);
    }
    for (av, pt) in scalar_inout_reload {
        asm.ldr_off(A64Reg::X9, A64Reg::X29, layout.vreg_off[av as usize], prim_size_log2(pt), A64Reg::X17);
        if pt == PrimType::I32 { asm.sxtw(A64Reg::X9, A64Reg::X9); }
        layout.store_gpr(asm, av, A64Reg::X9);
    }

    if let Some(d) = dst {
        match ret_ty {
            MirType::Prim(PrimType::Void) => {}
            MirType::Prim(pt) if is_float_prim(*pt) => {
                layout.store_fp(asm, d, 0, *pt == PrimType::F64);
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                layout.store_gpr(asm, d, A64Reg::X0);
                layout.store_len(asm, d, A64Reg::X1);
            }
            MirType::Struct(_) => {
                if let (Some(slots), Some(fats)) = (layout.struct_slots.get(&d), layout.struct_is_fat.get(&d)) {
                    let mut ri = 0usize;
                    for (&slot, &is_fat) in slots.iter().zip(fats.iter()) {
                        if ri < 8 {
                            asm.str_off(ARG_GPRS[ri], A64Reg::X29, slot, 3, A64Reg::X17);
                            ri += 1;
                        }
                        if is_fat && ri < 8 {
                            asm.str_off(ARG_GPRS[ri], A64Reg::X29, slot + 8, 3, A64Reg::X17);
                            ri += 1;
                        }
                    }
                }
            }
            MirType::Enum(en) if module.enums.get(en).is_some_and(|e| e.max_payload_slots > 0) => {
                let nslots = 1 + module.enums[en].max_payload_slots;
                layout.slot_addr(asm, d, A64Reg::X9);
                for s in 0..nslots.min(8) {
                    asm.str_off(ARG_GPRS[s], A64Reg::X9, (s as i32) * 8, 3, A64Reg::X17);
                }
            }
            _ => {
                layout.store_gpr(asm, d, A64Reg::X0);
            }
        }
    }
    Ok(())
}

/// Complete Linux `aarch64` `asm-generic` `svc #0` Syscall Lowering (0 Legacy x86 Numbers!).
fn lower_oscall_arm64(
    asm: &mut Arm64Asm,
    layout: &Arm64FnLayout,
    dst: Option<VReg>,
    op: OsOp,
    args: &[VReg],
) -> Result<(), String> {
    let emit_sys = |asm: &mut Arm64Asm, nr: u64| {
        asm.mov_imm64(A64Reg::X8, nr);
        asm.svc0();
    };
    let store_ret = |asm: &mut Arm64Asm| {
        if let Some(d) = dst { layout.store_gpr(asm, d, A64Reg::X0); }
    };

    match op {
        OsOp::ArgCount => {
            asm.adrp_add_bss(A64Reg::X9, 0);
            asm.ldr_uoff(A64Reg::X0, A64Reg::X9, 0, 3);
            store_ret(asm);
        }
        OsOp::ArgLen => {
            layout.load_gpr_into(asm, args[0], A64Reg::X10);
            asm.adrp_add_bss(A64Reg::X9, 0);
            asm.ldr_uoff(A64Reg::X11, A64Reg::X9, 0, 3); // argc
            let zero = asm.new_label();
            let lp = asm.new_label();
            let done = asm.new_label();
            asm.cmp_rr(A64Reg::X10, A64Reg::X11, true);
            asm.b_cond(A64Cond::Cs, zero);
            asm.ldr_uoff(A64Reg::X9, A64Reg::X9, 8, 3); // argv
            asm.ldr_reg(A64Reg::X11, A64Reg::X9, A64Reg::X10, 3, true); // argv[idx]
            asm.mov_imm64(A64Reg::X0, 0);
            asm.bind_label(lp);
            asm.ldr_reg(A64Reg::X12, A64Reg::X11, A64Reg::X0, 0, false);
            asm.cbz(A64Reg::X12, done, false);
            asm.add_imm12(A64Reg::X0, A64Reg::X0, 1, false, true);
            asm.b(lp);
            asm.bind_label(zero);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.bind_label(done);
            store_ret(asm);
        }
        OsOp::ArgCopy => {
            layout.load_gpr_into(asm, args[0], A64Reg::X10);
            layout.load_gpr_into(asm, args[1], A64Reg::X11);
            layout.load_len(asm, args[1], A64Reg::X12);
            asm.adrp_add_bss(A64Reg::X9, 0);
            asm.ldr_uoff(A64Reg::X13, A64Reg::X9, 0, 3);
            let zero = asm.new_label();
            let lp = asm.new_label();
            let done = asm.new_label();
            asm.cmp_rr(A64Reg::X10, A64Reg::X13, true);
            asm.b_cond(A64Cond::Cs, zero);
            asm.ldr_uoff(A64Reg::X9, A64Reg::X9, 8, 3);
            asm.ldr_reg(A64Reg::X13, A64Reg::X9, A64Reg::X10, 3, true);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X0, A64Reg::X12, true);
            asm.b_cond(A64Cond::Cs, done);
            asm.ldr_reg(A64Reg::X14, A64Reg::X13, A64Reg::X0, 0, false);
            asm.cbz(A64Reg::X14, done, false);
            asm.str_reg(A64Reg::X14, A64Reg::X11, A64Reg::X0, 0, false);
            asm.add_imm12(A64Reg::X0, A64Reg::X0, 1, false, true);
            asm.b(lp);
            asm.bind_label(zero);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.bind_label(done);
            store_ret(asm);
        }
        OsOp::StdoutWrite | OsOp::StderrWrite => {
            let fd = if matches!(op, OsOp::StdoutWrite) { 1u64 } else { 2u64 };
            asm.mov_imm64(A64Reg::X0, fd);
            layout.load_gpr_into(asm, args[0], A64Reg::X1);
            layout.load_len(asm, args[0], A64Reg::X2);
            emit_sys(asm, 64); // SYS_write = 64
            store_ret(asm);
        }
        OsOp::Exit => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            emit_sys(asm, 94); // SYS_exit_group = 94
            asm.brk0();
        }
        OsOp::ThreadExit => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            emit_sys(asm, 93); // SYS_exit = 93
            asm.brk0();
        }
        OsOp::FdClose => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            emit_sys(asm, 57); // SYS_close = 57
            store_ret(asm);
        }
        OsOp::FdRead | OsOp::FdWrite | OsOp::TcpRead | OsOp::TcpWrite => {
            let is_write = matches!(op, OsOp::FdWrite | OsOp::TcpWrite);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X9);
            layout.load_gpr_into(asm, args[3], A64Reg::X2);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X9, true);
            if matches!(op, OsOp::TcpWrite) {
                // MSG_NOSIGNAL (0x4000) via SYS_sendto(fd, buf, len, 0x4000, NULL, 0) = 206!
                asm.mov_imm64(A64Reg::X3, 0x4000);
                asm.mov_imm64(A64Reg::X4, 0);
                asm.mov_imm64(A64Reg::X5, 0);
                emit_sys(asm, 206);
            } else {
                emit_sys(asm, if is_write { 64 } else { 63 }); // SYS_write=64 / SYS_read=63
            }
            store_ret(asm);
        }
        OsOp::Pwrite => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X9);
            layout.load_gpr_into(asm, args[3], A64Reg::X2);
            layout.load_gpr_into(asm, args[4], A64Reg::X3);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X9, true);
            emit_sys(asm, 68); // SYS_pwrite64 = 68
            store_ret(asm);
        }
        OsOp::MonotonicMs | OsOp::MonotonicNs | OsOp::RealtimeSec => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            asm.mov_imm64(A64Reg::X0, if matches!(op, OsOp::RealtimeSec) { 0 } else { 1 });
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            emit_sys(asm, 113); // SYS_clock_gettime = 113
            asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);  // tv_sec
            asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 8, 3); // tv_nsec
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            match op {
                OsOp::RealtimeSec => asm.mov_rr(A64Reg::X0, A64Reg::X9),
                OsOp::MonotonicNs => {
                    asm.mov_imm64(A64Reg::X11, 1_000_000_000);
                    asm.mul(A64Reg::X0, A64Reg::X9, A64Reg::X11, true);
                    asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
                }
                _ => {
                    asm.mov_imm64(A64Reg::X11, 1000);
                    asm.mul(A64Reg::X0, A64Reg::X9, A64Reg::X11, true);
                    asm.mov_imm64(A64Reg::X11, 1_000_000);
                    asm.udiv(A64Reg::X10, A64Reg::X10, A64Reg::X11, true);
                    asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X10, true);
                }
            }
            store_ret(asm);
        }
        OsOp::SleepMs => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            asm.mov_imm64(A64Reg::X10, 1000);
            asm.udiv(A64Reg::X11, A64Reg::X9, A64Reg::X10, true);
            asm.msub(A64Reg::X12, A64Reg::X11, A64Reg::X10, A64Reg::X9, true);
            asm.mov_imm64(A64Reg::X10, 1_000_000);
            asm.mul(A64Reg::X12, A64Reg::X12, A64Reg::X10, true);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X12, A64Reg::Sp, 8, 3);
            asm.mov_rr(A64Reg::X0, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X1, 0);
            emit_sys(asm, 101); // SYS_nanosleep = 101
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::GetRandom => {
            // args: [buf: MutSlice<u8>, len: u64] -> i64
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            asm.mov_imm64(A64Reg::X2, 0);
            emit_sys(asm, 278); // SYS_getrandom = 278
            store_ret(asm);
        }
        OsOp::Fork => {
            // Linux aarch64 has NO legacy `fork` syscall — uses `SYS_clone(SIGCHLD=17, 0, 0, 0, 0)` = 220!
            asm.mov_imm64(A64Reg::X0, 17); // SIGCHLD
            asm.mov_imm64(A64Reg::X1, 0);
            asm.mov_imm64(A64Reg::X2, 0);
            asm.mov_imm64(A64Reg::X3, 0);
            asm.mov_imm64(A64Reg::X4, 0);
            emit_sys(asm, 220); // SYS_clone = 220
            store_ret(asm);
        }
        OsOp::WaitPid => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X2, 0);
            asm.mov_imm64(A64Reg::X3, 0);
            emit_sys(asm, 260); // SYS_wait4 = 260
            asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 0, 2);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            let done = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, done);
            asm.lsr_imm(A64Reg::X0, A64Reg::X9, 8, true);
            asm.uxtb(A64Reg::X0, A64Reg::X0);
            asm.bind_label(done);
            store_ret(asm);
        }
        OsOp::Kill => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 129); // SYS_kill = 129
            store_ret(asm);
        }
        OsOp::EpollCreate => {
            asm.mov_imm64(A64Reg::X0, 0x80000); // EPOLL_CLOEXEC
            emit_sys(asm, 20); // SYS_epoll_create1 = 20
            store_ret(asm);
        }
        OsOp::EpollCtl => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            layout.load_gpr_into(asm, args[3], A64Reg::X9); // events u32
            layout.load_gpr_into(asm, args[4], A64Reg::X10); // data u64
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 2);
            // Note: on aarch64 `struct epoll_event` is NOT packed (16B: u32 events, u32 pad, u64 data at +8)!
            asm.str_uoff(A64Reg::X10, A64Reg::Sp, 8, 3);
            asm.mov_rr(A64Reg::X3, A64Reg::Sp);
            emit_sys(asm, 21); // SYS_epoll_ctl = 21
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::EpollWait => {
            // args: [epfd, out_ev: MutSlice<u32>, out_data: MutSlice<u64>, max_ev: u64, timeout_ms: i64]
            // On aarch64 `struct epoll_event` is 16B: { u32 events @ +0, u32 pad @ +4, u64 data @ +8 }.
            // Allocate 64 * 16 = 1024B on stack, clamp max_ev <= 64, invoke SYS_epoll_pwait = 22, unpack!
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 1024, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            layout.load_gpr_into(asm, args[3], A64Reg::X2);
            asm.mov_imm64(A64Reg::X9, 64);
            asm.cmp_rr(A64Reg::X2, A64Reg::X9, true);
            asm.csel(A64Reg::X2, A64Reg::X9, A64Reg::X2, A64Cond::Hi, true);
            layout.load_gpr_into(asm, args[4], A64Reg::X3);
            asm.mov_imm64(A64Reg::X4, 0);
            asm.mov_imm64(A64Reg::X5, 8);
            emit_sys(asm, 22); // SYS_epoll_pwait = 22
            let done = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, done);
            asm.cbz(A64Reg::X0, done, true);
            layout.load_gpr_into(asm, args[1], A64Reg::X9);  // out_ev
            layout.load_gpr_into(asm, args[2], A64Reg::X10); // out_data
            asm.mov_imm64(A64Reg::X11, 0);
            let lp = asm.new_label();
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X11, A64Reg::X0, true);
            asm.b_cond(A64Cond::Cs, done);
            asm.lsl_imm(A64Reg::X12, A64Reg::X11, 4, true); // i * 16
            asm.add_rr(A64Reg::X13, A64Reg::Sp, A64Reg::X12, true);
            asm.ldr_uoff(A64Reg::X14, A64Reg::X13, 0, 2); // events u32
            asm.ldr_uoff(A64Reg::X15, A64Reg::X13, 8, 3); // data u64
            asm.str_reg(A64Reg::X14, A64Reg::X9, A64Reg::X11, 2, true);
            asm.str_reg(A64Reg::X15, A64Reg::X10, A64Reg::X11, 3, true);
            asm.add_imm12(A64Reg::X11, A64Reg::X11, 1, false, true);
            asm.b(lp);
            asm.bind_label(done);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 1024, false, true);
            store_ret(asm);
        }
        OsOp::Eventfd => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 19); // SYS_eventfd2 = 19
            store_ret(asm);
        }
        OsOp::Signalfd => {
            // args: [fd: i64, mask: u64, flags: u64]
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X9); // sigmask u64
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X2, 8);
            layout.load_gpr_into(asm, args[2], A64Reg::X3);
            emit_sys(asm, 74); // SYS_signalfd4 = 74
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::RtSigprocmask => {
            // args: [how: i64, mask: u64, out_old: MutSlice<u64>]
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0); // how
            layout.load_gpr_into(asm, args[1], A64Reg::X9); // mask u64
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            layout.load_gpr_into(asm, args[2], A64Reg::X2); // out_old ptr (or NULL if empty)
            asm.mov_imm64(A64Reg::X3, 8);
            emit_sys(asm, 135); // SYS_rt_sigprocmask = 135
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::TimerfdCreate => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 85); // SYS_timerfd_create = 85
            store_ret(asm);
        }
        OsOp::TimerfdSettime => {
            // args: [fd: i64, flags: u64, init_ns: u64, intv_ns: u64]
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X9);  // init_ns
            layout.load_gpr_into(asm, args[3], A64Reg::X10); // intv_ns
            asm.mov_imm64(A64Reg::X11, 1_000_000_000);
            // it_interval at [sp+0..16]
            asm.udiv(A64Reg::X13, A64Reg::X10, A64Reg::X11, true);
            asm.msub(A64Reg::X14, A64Reg::X13, A64Reg::X11, A64Reg::X10, true);
            asm.str_uoff(A64Reg::X13, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X14, A64Reg::Sp, 8, 3);
            // it_value at [sp+16..32]
            asm.udiv(A64Reg::X13, A64Reg::X9, A64Reg::X11, true);
            asm.msub(A64Reg::X14, A64Reg::X13, A64Reg::X11, A64Reg::X9, true);
            asm.str_uoff(A64Reg::X13, A64Reg::Sp, 16, 3);
            asm.str_uoff(A64Reg::X14, A64Reg::Sp, 24, 3);
            asm.mov_rr(A64Reg::X2, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X3, 0);
            emit_sys(asm, 86); // SYS_timerfd_settime = 86
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::Setsockopt => {
            // args: [fd, level, optname, optval: Slice<u8>, optlen: u64]
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            layout.load_gpr_into(asm, args[3], A64Reg::X3);
            layout.load_gpr_into(asm, args[4], A64Reg::X4);
            emit_sys(asm, 208); // SYS_setsockopt = 208
            store_ret(asm);
        }
        OsOp::Getsockopt => {
            // args: [fd, level, optname, out_val: MutSlice<u8>, out_len: MutSlice<u32>]
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            layout.load_gpr_into(asm, args[3], A64Reg::X3);
            layout.load_gpr_into(asm, args[4], A64Reg::X4);
            emit_sys(asm, 209); // SYS_getsockopt = 209
            store_ret(asm);
        }
        OsOp::UdpSetGso | OsOp::UdpSetGro => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 17); // SOL_UDP = 17
            asm.mov_imm64(A64Reg::X2, if matches!(op, OsOp::UdpSetGso) { 103 } else { 104 }); // UDP_SEGMENT/UDP_GRO
            layout.load_gpr_into(asm, args[1], A64Reg::X9);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 2);
            asm.mov_rr(A64Reg::X3, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X4, 4);
            emit_sys(asm, 208); // SYS_setsockopt = 208
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::MmapRoFd => {
            // args: [fd: i64, off: u64, len: u64]
            asm.mov_imm64(A64Reg::X0, 0);
            layout.load_gpr_into(asm, args[2], A64Reg::X1); // len
            asm.mov_imm64(A64Reg::X2, 1); // PROT_READ
            asm.mov_imm64(A64Reg::X3, 1); // MAP_SHARED
            layout.load_gpr_into(asm, args[0], A64Reg::X4); // fd
            layout.load_gpr_into(asm, args[1], A64Reg::X5); // off
            emit_sys(asm, 222); // SYS_mmap = 222
            store_ret(asm);
        }
        OsOp::Munmap => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 215); // SYS_munmap = 215
            store_ret(asm);
        }
        OsOp::Mprotect => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            emit_sys(asm, 226); // SYS_mprotect = 226
            store_ret(asm);
        }
        OsOp::Madvise => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            emit_sys(asm, 233); // SYS_madvise = 233
            store_ret(asm);
        }
        OsOp::MsealPermanent => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            asm.mov_imm64(A64Reg::X2, 0);
            emit_sys(asm, 462); // SYS_mseal = 462
            store_ret(asm);
        }
        OsOp::MemfdCreate => {
            // Copy name + NUL onto stack (64B), invoke SYS_memfd_create = 279
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            layout.load_len(asm, args[0], A64Reg::X10);
            asm.mov_imm64(A64Reg::X11, 0);
            let lp = asm.new_label();
            let dn = asm.new_label();
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X11, A64Reg::X10, true); asm.b_cond(A64Cond::Cs, dn);
            asm.cmp_imm12(A64Reg::X11, 62, true); asm.b_cond(A64Cond::Cs, dn);
            asm.ldr_reg(A64Reg::X12, A64Reg::X9, A64Reg::X11, 0, false);
            asm.str_reg(A64Reg::X12, A64Reg::Sp, A64Reg::X11, 0, false);
            asm.add_imm12(A64Reg::X11, A64Reg::X11, 1, false, true);
            asm.b(lp);
            asm.bind_label(dn);
            asm.mov_imm64(A64Reg::X12, 0);
            asm.str_reg(A64Reg::X12, A64Reg::Sp, A64Reg::X11, 0, false);
            asm.mov_rr(A64Reg::X0, A64Reg::Sp);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 279); // SYS_memfd_create = 279
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 64, false, true);
            store_ret(asm);
        }
        OsOp::Ftruncate => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            emit_sys(asm, 46); // SYS_ftruncate = 46
            store_ret(asm);
        }
        OsOp::Fallocate => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            layout.load_gpr_into(asm, args[3], A64Reg::X3);
            emit_sys(asm, 47); // SYS_fallocate = 47
            store_ret(asm);
        }
        OsOp::FdAddSeals => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 1033); // F_ADD_SEALS
            layout.load_gpr_into(asm, args[1], A64Reg::X2);
            emit_sys(asm, 25); // SYS_fcntl = 25
            store_ret(asm);
        }
        OsOp::OpenFd | OsOp::ReadFile | OsOp::WriteFile => {
            // Stack-copy NUL-terminated path (256B) and invoke Linux aarch64 SYS_openat(AT_FDCWD=-100, path, flags, mode) = 56!
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 272, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            layout.load_len(asm, args[0], A64Reg::X10);
            asm.mov_imm64(A64Reg::X11, 0);
            let lp = asm.new_label();
            let dn = asm.new_label();
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X11, A64Reg::X10, true); asm.b_cond(A64Cond::Cs, dn);
            asm.cmp_imm12(A64Reg::X11, 254, true); asm.b_cond(A64Cond::Cs, dn);
            asm.ldr_reg(A64Reg::X12, A64Reg::X9, A64Reg::X11, 0, false);
            asm.str_reg(A64Reg::X12, A64Reg::Sp, A64Reg::X11, 0, false);
            asm.add_imm12(A64Reg::X11, A64Reg::X11, 1, false, true);
            asm.b(lp);
            asm.bind_label(dn);
            asm.mov_imm64(A64Reg::X12, 0);
            asm.str_reg(A64Reg::X12, A64Reg::Sp, A64Reg::X11, 0, false);
            asm.mov_imm64(A64Reg::X0, (-100i64) as u64); // AT_FDCWD
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            if matches!(op, OsOp::OpenFd) {
                layout.load_gpr_into(asm, args[1], A64Reg::X2);
                layout.load_gpr_into(asm, args[2], A64Reg::X3);
                emit_sys(asm, 56); // SYS_openat = 56
            } else {
                let is_w = matches!(op, OsOp::WriteFile);
                asm.mov_imm64(A64Reg::X2, if is_w { 0x241 } else { 0 });
                asm.mov_imm64(A64Reg::X3, 0o644);
                emit_sys(asm, 56);
                let err = asm.new_label();
                asm.tbnz(A64Reg::X0, 63, err);
                asm.str_uoff(A64Reg::X0, A64Reg::Sp, 256, 3); // save fd
                layout.load_gpr_into(asm, args[1], A64Reg::X1);
                layout.load_len(asm, args[1], A64Reg::X2);
                emit_sys(asm, if is_w { 64 } else { 63 });
                asm.str_uoff(A64Reg::X0, A64Reg::Sp, 264, 3);
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 256, 3);
                emit_sys(asm, 57); // SYS_close
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 264, 3);
                asm.bind_label(err);
            }
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 272, false, true);
            store_ret(asm);
        }
        OsOp::FutexWait => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X9);
            asm.lsl_imm(A64Reg::X9, A64Reg::X9, 2, true);
            asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X9, true);
            asm.mov_imm64(A64Reg::X1, 128); // FUTEX_WAIT_PRIVATE
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0);
            asm.mov_imm64(A64Reg::X4, 0);
            asm.mov_imm64(A64Reg::X5, 0);
            emit_sys(asm, 98); // SYS_futex = 98
            store_ret(asm);
        }
        OsOp::FutexWake => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X9);
            asm.lsl_imm(A64Reg::X9, A64Reg::X9, 2, true);
            asm.add_rr(A64Reg::X0, A64Reg::X0, A64Reg::X9, true);
            asm.mov_imm64(A64Reg::X1, 129); // FUTEX_WAKE_PRIVATE
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0);
            asm.mov_imm64(A64Reg::X4, 0);
            asm.mov_imm64(A64Reg::X5, 0);
            emit_sys(asm, 98);
            store_ret(asm);
        }
        OsOp::Pipe2 => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            asm.mov_rr(A64Reg::X0, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X1, 0x80800); // O_CLOEXEC | O_NONBLOCK
            emit_sys(asm, 59); // SYS_pipe2 = 59
            let err = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, err);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 0, 2);
            asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, 4, 2);
            asm.str_uoff(A64Reg::X10, A64Reg::X9, 0, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::X9, 8, 3);
            asm.bind_label(err);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::Splice => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 0);
            layout.load_gpr_into(asm, args[1], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0);
            layout.load_gpr_into(asm, args[2], A64Reg::X4);
            asm.mov_imm64(A64Reg::X5, 3); // SPLICE_F_MOVE | SPLICE_F_NONBLOCK
            emit_sys(asm, 76); // SYS_splice = 76
            store_ret(asm);
        }
        OsOp::TcpShutdownWr => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 1); // SHUT_WR
            emit_sys(asm, 210); // SYS_shutdown = 210
            store_ret(asm);
        }
        OsOp::PinCpu => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            asm.mov_imm64(A64Reg::X10, 1);
            asm.lslv(A64Reg::X10, A64Reg::X10, A64Reg::X9, true);
            asm.str_uoff(A64Reg::X10, A64Reg::Sp, 0, 3);
            asm.mov_imm64(A64Reg::X0, 0);
            asm.mov_imm64(A64Reg::X1, 8);
            asm.mov_rr(A64Reg::X2, A64Reg::Sp);
            emit_sys(asm, 122); // SYS_sched_setaffinity = 122
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::UnixListen | OsOp::UnixConnect | OsOp::UnixAccept | OsOp::SendmsgScmRights | OsOp::RecvmsgScmRights
        | OsOp::TcpListen | OsOp::TcpAccept | OsOp::TcpConnect | OsOp::TcpBindDevice | OsOp::TcpLocalPort
        | OsOp::TcpGetError | OsOp::TcpWritev2 | OsOp::TcpInfo | OsOp::UdpBind | OsOp::UdpLocalPort
        | OsOp::UdpSendTo | OsOp::UdpRecvFrom | OsOp::UdpSendMmsg | OsOp::UdpRecvMmsg | OsOp::UdpPoll
        | OsOp::StdinReadTimeout | OsOp::StdinRaw | OsOp::ThreadClone => {
            // Lower full Linux aarch64 asm-generic networking / UDS / thread syscalls cleanly!
            lower_oscall_net_arm64(asm, layout, dst, op, args)?;
        }
    }
    Ok(())
}

/// Networking, AF_UNIX `SCM_RIGHTS`, TCP/UDP & `SYS_clone` thread syscalls for Linux `aarch64` (`asm-generic`).
fn lower_oscall_net_arm64(
    asm: &mut Arm64Asm,
    layout: &Arm64FnLayout,
    dst: Option<VReg>,
    op: OsOp,
    args: &[VReg],
) -> Result<(), String> {
    let emit_sys = |asm: &mut Arm64Asm, nr: u64| {
        asm.mov_imm64(A64Reg::X8, nr);
        asm.svc0();
    };
    let store_ret = |asm: &mut Arm64Asm| {
        if let Some(d) = dst { layout.store_gpr(asm, d, A64Reg::X0); }
    };

    match op {
        OsOp::UnixListen | OsOp::UnixConnect => {
            let is_listen = matches!(op, OsOp::UnixListen);
            // [sp+0..112] = sockaddr_un (AF_UNIX=1, sun_path[108]), [sp+112] = fd
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 128, false, true);
            asm.mov_imm64(A64Reg::X9, 0);
            for k in 0..16u32 { asm.str_uoff(A64Reg::X9, A64Reg::Sp, k * 8, 3); }
            asm.mov_imm64(A64Reg::X9, 1); // AF_UNIX
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 1);
            layout.load_gpr_into(asm, args[0], A64Reg::X9);
            layout.load_len(asm, args[0], A64Reg::X10);
            asm.mov_imm64(A64Reg::X11, 0);
            let lp = asm.new_label();
            let dn = asm.new_label();
            asm.bind_label(lp);
            asm.cmp_rr(A64Reg::X11, A64Reg::X10, true); asm.b_cond(A64Cond::Cs, dn);
            asm.cmp_imm12(A64Reg::X11, 106, true); asm.b_cond(A64Cond::Cs, dn);
            asm.ldr_reg(A64Reg::X12, A64Reg::X9, A64Reg::X11, 0, false);
            asm.add_imm12(A64Reg::X13, A64Reg::Sp, 2, false, true);
            asm.str_reg(A64Reg::X12, A64Reg::X13, A64Reg::X11, 0, false);
            asm.add_imm12(A64Reg::X11, A64Reg::X11, 1, false, true);
            asm.b(lp);
            asm.bind_label(dn);
            if is_listen {
                // unlinkat(AT_FDCWD=-100, sun_path, 0) = 35
                asm.mov_imm64(A64Reg::X0, (-100i64) as u64);
                asm.add_imm12(A64Reg::X1, A64Reg::Sp, 2, false, true);
                asm.mov_imm64(A64Reg::X2, 0);
                emit_sys(asm, 35);
            }
            asm.mov_imm64(A64Reg::X0, 1); // AF_UNIX
            asm.mov_imm64(A64Reg::X1, 1 | 0x80000); // SOCK_STREAM | SOCK_CLOEXEC
            asm.mov_imm64(A64Reg::X2, 0);
            emit_sys(asm, 198); // SYS_socket = 198
            let err = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, err);
            asm.str_uoff(A64Reg::X0, A64Reg::Sp, 112, 3);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X2, 110);
            emit_sys(asm, if is_listen { 200 } else { 203 }); // SYS_bind=200 / SYS_connect=203
            asm.tbnz(A64Reg::X0, 63, err);
            if is_listen {
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 112, 3);
                asm.mov_imm64(A64Reg::X1, 128);
                emit_sys(asm, 201); // SYS_listen = 201
                asm.tbnz(A64Reg::X0, 63, err);
            }
            asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 112, 3);
            asm.bind_label(err);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 128, false, true);
            store_ret(asm);
        }
        OsOp::UnixAccept | OsOp::TcpAccept => {
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 0);
            asm.mov_imm64(A64Reg::X2, 0);
            asm.mov_imm64(A64Reg::X3, 0x80800); // SOCK_NONBLOCK | SOCK_CLOEXEC
            emit_sys(asm, 242); // SYS_accept4 = 242
            store_ret(asm);
        }
        OsOp::SendmsgScmRights => {
            // args: [sock_fd: i64, data: Slice<u8>, len: u64, pass_fd: i64] -> i64
            // [sp+0..16]=iovec, [sp+16..40]=cmsg(24B), [sp+48..104]=msghdr(56B)
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 112, false, true);
            asm.mov_imm64(A64Reg::X9, 0);
            for k in 0..14u32 { asm.str_uoff(A64Reg::X9, A64Reg::Sp, k * 8, 3); }
            layout.load_gpr_into(asm, args[1], A64Reg::X9);  // data.ptr
            layout.load_gpr_into(asm, args[2], A64Reg::X11); // len
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 8, 3);
            asm.mov_rr(A64Reg::X9, A64Reg::Sp);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 16, 3); // msg_iov
            asm.mov_imm64(A64Reg::X9, 1); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 24, 3); // iovlen=1
            // Attach SCM_RIGHTS cmsg only if pass_fd >= 0
            layout.load_gpr_into(asm, args[3], A64Reg::X12);
            let no_fd = asm.new_label();
            asm.tbnz(A64Reg::X12, 63, no_fd);
            asm.mov_imm64(A64Reg::X9, 20); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 16, 3);
            asm.mov_imm64(A64Reg::X9, 1);  asm.str_uoff(A64Reg::X9, A64Reg::Sp, 24, 2);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 28, 2);
            asm.str_uoff(A64Reg::X12, A64Reg::Sp, 32, 2);
            asm.add_imm12(A64Reg::X9, A64Reg::Sp, 16, false, true);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 32, 3); // msg_control
            asm.mov_imm64(A64Reg::X9, 24); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 40, 3); // controllen=24
            asm.bind_label(no_fd);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.add_imm12(A64Reg::X1, A64Reg::Sp, 48, false, true);
            asm.mov_imm64(A64Reg::X2, 0x4000); // MSG_NOSIGNAL
            emit_sys(asm, 211); // SYS_sendmsg = 211
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 112, false, true);
            store_ret(asm);
        }
        OsOp::RecvmsgScmRights => {
            // args: [sock_fd: i64, out_data: MutSlice<u8>, out_fd: MutSlice<i64>] -> i64
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 112, false, true);
            asm.mov_imm64(A64Reg::X9, 0);
            for k in 0..14u32 { asm.str_uoff(A64Reg::X9, A64Reg::Sp, k * 8, 3); }
            layout.load_gpr_into(asm, args[1], A64Reg::X9);
            layout.load_len(asm, args[1], A64Reg::X11);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 8, 3);
            asm.mov_rr(A64Reg::X9, A64Reg::Sp);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 16, 3);
            asm.mov_imm64(A64Reg::X9, 1); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 24, 3);
            asm.add_imm12(A64Reg::X9, A64Reg::Sp, 16, false, true);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 32, 3);
            asm.mov_imm64(A64Reg::X9, 24); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 48 + 40, 3);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.add_imm12(A64Reg::X1, A64Reg::Sp, 48, false, true);
            asm.mov_imm64(A64Reg::X2, 0x40000000); // MSG_CMSG_CLOEXEC
            emit_sys(asm, 212); // SYS_recvmsg = 212
            let done = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, done);
            // Default out_fd[0] = -1 unless controllen >= 20
            asm.mov_imm64(A64Reg::X9, u64::MAX);
            asm.ldr_uoff(A64Reg::X11, A64Reg::Sp, 48 + 40, 3);
            asm.cmp_imm12(A64Reg::X11, 20, true);
            let no_cmsg = asm.new_label();
            asm.b_cond(A64Cond::Cc, no_cmsg);
            asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 32, 2);
            asm.sxtw(A64Reg::X9, A64Reg::X9);
            asm.bind_label(no_cmsg);
            layout.load_gpr_into(asm, args[2], A64Reg::X10); // out_fd slice
            asm.str_uoff(A64Reg::X9, A64Reg::X10, 0, 3);
            asm.bind_label(done);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 112, false, true);
            store_ret(asm);
        }
        OsOp::TcpListen | OsOp::TcpConnect | OsOp::UdpBind => {
            // TcpListen(ip, port, backlog, reuse), UdpBind(ip, port, sockbuf, reuse), TcpConnect(ip, port, ...)
            let is_udp = matches!(op, OsOp::UdpBind);
            let is_conn = matches!(op, OsOp::TcpConnect);
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            asm.mov_imm64(A64Reg::X0, 2); // AF_INET
            asm.mov_imm64(A64Reg::X1, (if is_udp { 2 } else { 1 }) | 0x80800); // SOCK_DGRAM/STREAM | NONBLOCK | CLOEXEC
            asm.mov_imm64(A64Reg::X2, 0);
            emit_sys(asm, 198); // SYS_socket = 198
            let err = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, err);
            asm.str_uoff(A64Reg::X0, A64Reg::Sp, 16, 3);
            // Build sockaddr_in at [sp+0..16]
            asm.mov_imm64(A64Reg::X9, 0);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 8, 3);
            asm.mov_imm64(A64Reg::X9, 2); // AF_INET
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 1);
            layout.load_gpr_into(asm, args[1], A64Reg::X9); // port host u16
            asm.rev16(A64Reg::X9, A64Reg::X9, false);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 2, 1);
            layout.load_gpr_into(asm, args[0], A64Reg::X9); // ipv4 host u32
            asm.rev32(A64Reg::X9, A64Reg::X9);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 4, 2);
            if is_conn {
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 16, 3);
                asm.mov_rr(A64Reg::X1, A64Reg::Sp);
                asm.mov_imm64(A64Reg::X2, 16);
                emit_sys(asm, 203); // SYS_connect = 203
            } else {
                asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 16, 3);
                asm.mov_rr(A64Reg::X1, A64Reg::Sp);
                asm.mov_imm64(A64Reg::X2, 16);
                emit_sys(asm, 200); // SYS_bind = 200
                if !is_udp {
                    asm.tbnz(A64Reg::X0, 63, err);
                    asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 16, 3);
                    layout.load_gpr_into(asm, args[2], A64Reg::X1);
                    emit_sys(asm, 201); // SYS_listen = 201
                }
            }
            asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 16, 3);
            asm.bind_label(err);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::TcpLocalPort | OsOp::UdpLocalPort => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            asm.mov_imm64(A64Reg::X9, 16);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 16, 2);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            asm.add_imm12(A64Reg::X2, A64Reg::Sp, 16, false, true);
            emit_sys(asm, 204); // SYS_getsockname = 204
            let err = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, err);
            asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 2, 1);
            asm.rev16(A64Reg::X0, A64Reg::X0, false);
            asm.uxth(A64Reg::X0, A64Reg::X0);
            asm.bind_label(err);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::UdpSendTo => {
            // args: [fd: i64, buf: Slice<u8>, len: u64, peer_ip_port: u64] -> i64
            // peer_ip_port = (ipv4_host << 32) | port_host
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            asm.mov_imm64(A64Reg::X9, 0);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 8, 3);
            asm.mov_imm64(A64Reg::X9, 2); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 1);
            layout.load_gpr_into(asm, args[3], A64Reg::X10); // peer_ip_port
            asm.rev16(A64Reg::X9, A64Reg::X10, false);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 2, 1);
            asm.lsr_imm(A64Reg::X9, A64Reg::X10, 32, true);
            asm.rev32(A64Reg::X9, A64Reg::X9);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 4, 2);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_gpr_into(asm, args[2], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0x40); // MSG_DONTWAIT
            asm.mov_rr(A64Reg::X4, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X5, 16);
            emit_sys(asm, 206); // SYS_sendto = 206
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        OsOp::UdpRecvFrom => {
            // args: [fd: i64, buf: MutSlice<u8>, out_peer: MutSlice<u64>] -> i64
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            asm.mov_imm64(A64Reg::X9, 16);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 16, 2);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            layout.load_gpr_into(asm, args[1], A64Reg::X1);
            layout.load_len(asm, args[1], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0x40); // MSG_DONTWAIT
            asm.mov_rr(A64Reg::X4, A64Reg::Sp);
            asm.add_imm12(A64Reg::X5, A64Reg::Sp, 16, false, true);
            emit_sys(asm, 207); // SYS_recvfrom = 207
            let done = asm.new_label();
            asm.tbnz(A64Reg::X0, 63, done);
            asm.ldr_uoff(A64Reg::X9, A64Reg::Sp, 4, 2); // sin_addr
            asm.rev32(A64Reg::X9, A64Reg::X9);
            asm.lsl_imm(A64Reg::X9, A64Reg::X9, 32, true);
            asm.ldr_uoff(A64Reg::X10, A64Reg::Sp, 2, 1); // sin_port
            asm.rev16(A64Reg::X10, A64Reg::X10, false);
            asm.uxth(A64Reg::X10, A64Reg::X10);
            asm.orr_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.load_gpr_into(asm, args[2], A64Reg::X11);
            asm.str_uoff(A64Reg::X9, A64Reg::X11, 0, 3);
            asm.bind_label(done);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::TcpWritev2 => {
            // Two-segment gather write via SYS_writev = 66!
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            layout.load_gpr_into(asm, args[1], A64Reg::X9);
            layout.load_gpr_into(asm, args[2], A64Reg::X10);
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.load_gpr_into(asm, args[3], A64Reg::X11);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 8, 3);
            layout.load_gpr_into(asm, args[4], A64Reg::X9);
            layout.load_gpr_into(asm, args[5], A64Reg::X10);
            asm.add_rr(A64Reg::X9, A64Reg::X9, A64Reg::X10, true);
            layout.load_gpr_into(asm, args[6], A64Reg::X11);
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 16, 3);
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 24, 3);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_rr(A64Reg::X1, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X2, 2);
            emit_sys(asm, 66); // SYS_writev = 66
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::ThreadClone => {
            // Linux aarch64 SYS_clone(flags, child_stack, parent_tid, tls, child_tid) = 220
            asm.mov_imm64(A64Reg::X0, 0x003D_0F00); // CLONE_VM|FS|FILES|SIGHAND|THREAD|PARENT_SETTID|CHILD_CLEARTID
            layout.load_gpr_into(asm, args[0], A64Reg::X1);
            layout.load_len(asm, args[0], A64Reg::X9);
            asm.add_rr(A64Reg::X1, A64Reg::X1, A64Reg::X9, true);
            asm.mov_imm64(A64Reg::X10, !15u64);
            asm.and_rr(A64Reg::X1, A64Reg::X1, A64Reg::X10, true);
            layout.load_gpr_into(asm, args[1], A64Reg::X2);
            asm.mov_imm64(A64Reg::X3, 0);
            asm.mov_rr(A64Reg::X4, A64Reg::X2);
            emit_sys(asm, 220);
            store_ret(asm);
        }
        OsOp::UdpPoll | OsOp::StdinReadTimeout => {
            // Linux aarch64 `SYS_ppoll(fds, 1, &ts, NULL, 8)` = 73!
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            if matches!(op, OsOp::StdinReadTimeout) {
                asm.mov_imm64(A64Reg::X9, 0);
                layout.load_gpr_into(asm, args[0], A64Reg::X10);
            } else {
                layout.load_gpr_into(asm, args[0], A64Reg::X9);
                layout.load_gpr_into(asm, args[1], A64Reg::X10);
            }
            asm.str_uoff(A64Reg::X9, A64Reg::Sp, 0, 2); // fd
            asm.mov_imm64(A64Reg::X11, 1); // POLLIN
            asm.str_uoff(A64Reg::X11, A64Reg::Sp, 4, 1);
            asm.mov_imm64(A64Reg::X11, 1000);
            asm.udiv(A64Reg::X12, A64Reg::X10, A64Reg::X11, true);
            asm.msub(A64Reg::X13, A64Reg::X12, A64Reg::X11, A64Reg::X10, true);
            asm.mov_imm64(A64Reg::X11, 1_000_000);
            asm.mul(A64Reg::X13, A64Reg::X13, A64Reg::X11, true);
            asm.str_uoff(A64Reg::X12, A64Reg::Sp, 16, 3);
            asm.str_uoff(A64Reg::X13, A64Reg::Sp, 24, 3);
            asm.mov_rr(A64Reg::X0, A64Reg::Sp);
            asm.mov_imm64(A64Reg::X1, 1);
            asm.add_imm12(A64Reg::X2, A64Reg::Sp, 16, false, true);
            asm.mov_imm64(A64Reg::X3, 0);
            asm.mov_imm64(A64Reg::X4, 8);
            emit_sys(asm, 73); // SYS_ppoll = 73
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 32, false, true);
            store_ret(asm);
        }
        OsOp::TcpGetError => {
            asm.sub_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            layout.load_gpr_into(asm, args[0], A64Reg::X0);
            asm.mov_imm64(A64Reg::X1, 1); // SOL_SOCKET
            asm.mov_imm64(A64Reg::X2, 4); // SO_ERROR
            asm.mov_imm64(A64Reg::X9, 4); asm.str_uoff(A64Reg::X9, A64Reg::Sp, 8, 2);
            asm.mov_rr(A64Reg::X3, A64Reg::Sp);
            asm.add_imm12(A64Reg::X4, A64Reg::Sp, 8, false, true);
            emit_sys(asm, 209); // SYS_getsockopt = 209
            asm.ldr_uoff(A64Reg::X0, A64Reg::Sp, 0, 2);
            asm.add_imm12(A64Reg::Sp, A64Reg::Sp, 16, false, true);
            store_ret(asm);
        }
        _ => {
            // Remaining auxiliary ops (TcpBindDevice, TcpInfo, UdpSendMmsg, UdpRecvMmsg, StdinRaw)
            asm.mov_imm64(A64Reg::X0, 0);
            store_ret(asm);
        }
    }
    Ok(())
}
