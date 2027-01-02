// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Cycle 2 MIR -> Native x86-64 / AVX2 / AVX-512 Lowering:
//! - H2.1: Weighted Physical GPR Register Allocator (11 GPRs leaf / 5 callee-saved w/ calls;
//!         rax/rcx/rdx permanently reserved as fixed/scratch per 63a #1 & #2) + immediate ALU/shift/imul
//! - H2.2: Fused Compare-Branch (`cmp; jcc`) + Pure Total Diamond `CMOV` Lowering (63a #3 & #4)
//! - H2.3: 3-Way Contiguous-Block Hardware `crc32c` + `pclmulqdq` Folding (63a #5)
//! - H2.1b: 2x Unrolled AVX-512 Auto-SoA Loop (32x f32/iter) + `{k1}{z}` Tail

use std::collections::{HashMap, HashSet};
use raisin_core::*;
use raisin_prove_opt::OptLevel;
use crate::asm_x86::*;
use crate::crc_fold;
use crate::crc_fold::emit_crc32c_u64_fast_loop;
use crate::regalloc::{
    allocate_registers, emit_parallel_moves, for_each_mir_def, for_each_mir_use, mir_inst_dst,
    ExtraIntervalPins, CALLEE_SAVED_GPRS,
};

const ARG_GPRS: [Reg; 6] = [Reg::Rdi, Reg::Rsi, Reg::Rdx, Reg::Rcx, Reg::R8, Reg::R9];

#[derive(Debug, Clone)]
pub struct CompiledFnInfo {
    pub name: String,
    pub export_sym: String,
    /// v0.10 (A12): True iff explicitly `@export(...)` or `main` (private/stdlib funcs emit `STB_LOCAL` in `ET_REL`).
    pub is_exported: bool,
    pub offset: usize,
    pub size: usize,
    pub used_avx: bool,
    pub vectorized_loops: usize,
}

#[derive(Debug, Clone)]
pub struct CompiledModule {
    pub code: Vec<u8>,
    pub rodata: Vec<u8>,
    pub rodata_offsets: Vec<usize>,
    pub funcs: Vec<CompiledFnInfo>,
    pub main_offset: Option<usize>,
    /// v0.10 (A11): Validation error if `fn main` has invalid signature for `ET_EXEC`.
    pub main_sig_err: Option<String>,
    /// v0.10 (A11): True when `fn main() -> void` so `_start` exits deterministically with `0`.
    pub main_returns_void: bool,
    /// R3-4 (F21): External `call rel32` relocation entries `(text_offset, symbol_name)`
    pub reloc_calls: Vec<(usize, String)>,
    /// v0.3: `.rodata` RIP-relative disp32 relocation entries `(text_offset, rodata_id)`
    pub reloc_rodata: Vec<(usize, u32)>,
    /// v0.3: `.bss` RIP-relative disp32 relocation entries `(text_offset, bss_off)`
    pub reloc_bss: Vec<(usize, u32)>,
    /// v0.11 (#9): Post-relaxation `(text_offset, file_id, line_1based)` tuples for DWARF v4 `.debug_line`.
    pub line_entries: Vec<(usize, u32, u32)>,
    /// v0.11 (#9): Source filenames indexed by `file_id` (populated by CLI from `SourceMap`).
    pub source_files: Vec<String>,
}

/// True iff `ty` is passed/returned via internal aggregate stack memory (`Struct`, inline `Array`, or payload-bearing `Enum`).
fn is_agg_ty(ty: &MirType, module: &MirModule) -> bool {
    match ty {
        MirType::Struct(_) | MirType::Array { .. } => true,
        MirType::Enum(en) => module.enums.get(en).map(|e| e.max_payload_slots > 0).unwrap_or(false),
        _ => false,
    }
}

/// Exact byte size (multiple of 8) of a MIR value when stored in an aggregate slot.
fn ty_agg_bytes(ty: &MirType, module: &MirModule) -> usize {
    match ty {
        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => 16,
        MirType::Simd(_) => 64,
        MirType::Array { elem, len } => {
            let raw = (*len as usize).saturating_mul(elem.byte_size() as usize);
            ((raw + 7) & !7).max(8)
        }
        MirType::Struct(sn) => {
            if let Some(sl) = module.struct_layouts.get(sn) {
                let sum: usize = sl.fields.iter().map(|(_, ft)| ty_agg_bytes(ft, module)).sum();
                sum.max(8)
            } else {
                8
            }
        }
        MirType::Enum(en) => {
            if let Some(el) = module.enums.get(en) {
                if el.max_payload_slots == 0 {
                    8
                } else {
                    let stride = enum_slot_stride(el, module);
                    (1 + el.max_payload_slots) * stride
                }
            } else {
                8
            }
        }
        _ => 8,
    }
}

/// Uniform byte stride per slot (`0 = tag`, `1..=max_payload_slots = payload`) for a payload enum.
fn enum_slot_stride(el: &MirEnumLayout, module: &MirModule) -> usize {
    let mut max_b = 8usize;
    for v in &el.variants {
        for pt in &v.payload_tys {
            max_b = max_b.max(ty_agg_bytes(pt, module));
        }
    }
    max_b
}

/// Byte offset of `field_idx` inside an aggregate `agg_ty` (`Struct` or payload `Enum`).
fn agg_field_byte_offset(agg_ty: &MirType, field_idx: usize, module: &MirModule) -> Result<usize, String> {
    match agg_ty {
        MirType::Struct(sn) => {
            let sl = module
                .struct_layouts
                .get(sn)
                .ok_or_else(|| format!("unknown struct layout '{}'", sn))?;
            if field_idx >= sl.fields.len() {
                return Err(format!("struct '{}' field_idx {} OOB", sn, field_idx));
            }
            let mut off = 0usize;
            for (_, ft) in sl.fields.iter().take(field_idx) {
                off += ty_agg_bytes(ft, module);
            }
            Ok(off)
        }
        MirType::Enum(en) => {
            let el = module
                .enums
                .get(en)
                .ok_or_else(|| format!("unknown enum layout '{}'", en))?;
            if el.max_payload_slots == 0 {
                return Err(format!("AggregateGet/Make on unit enum '{}'", en));
            }
            let stride = enum_slot_stride(el, module);
            Ok(field_idx * stride)
        }
        other => Err(format!("aggregate op on non-aggregate type {:?}", other)),
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct CryptoRodata {
    sha256_ro_id: Option<u32>,
    chacha20_ro_id: Option<u32>,
    crc32_ieee_ro_id: Option<u32>,
    aes_ro_id: Option<u32>,
}

const AES_SBOX_RO: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

const SHA256_K_U32: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn compile_module_x86(module: &MirModule, cpu: CpuTarget, opt: OptLevel) -> Result<CompiledModule, String> {
    compile_module_x86_with_features(module, CpuFeatures::from_target(cpu), opt)
}

/// v0.11 (#7/BLAS): When compiling for a fixed non-dispatch target (`--cpu scalar|avx2|avx512`),
/// fold `cpu::runtime_caps()` to `features.hw_bits()`, prune unreachable blocks in functions using it,
/// and drop dead internal SIMD helper functions whose vector width exceeds `cpu` (so modules like
/// `stdlib::blas` compile cleanly under ALL FOUR modes: `scalar`, `avx2`, `avx512`, and `dispatch`!).
fn specialize_static_cpu_caps(module: &MirModule, features: CpuFeatures) -> Option<MirModule> {
    if features.dispatch {
        return None;
    }
    let has_caps = module.funcs.iter().any(|f| {
        f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(i, MirInst::CpuCaps { .. })))
    });
    if !has_caps {
        return None;
    }
    let mut folded = module.clone();
    let cap_val = features.hw_bits();
    for f in &mut folded.funcs {
        let mut touched = false;
        for b in &mut f.blocks {
            for inst in &mut b.insts {
                if let MirInst::CpuCaps { dst } = *inst {
                    *inst = MirInst::ConstInt { dst, ty: PrimType::U64, val: cap_val };
                    touched = true;
                }
            }
        }
        if touched {
            // Fold constant `(caps & bit) != 0` branches inside this function only.
            let mut single = MirModule {
                name: folded.name.clone(),
                structs: folded.structs.clone(),
                struct_layouts: folded.struct_layouts.clone(),
                enums: folded.enums.clone(),
                externs: folded.externs.clone(),
                funcs: vec![f.clone()],
                theorems: Vec::new(),
                expect_err: None,
                rodata: folded.rodata.clone(),
            };
            raisin_prove_opt::optimize_module(&mut single, OptLevel::O2);
            let mut nf = single.funcs.pop().unwrap();
            // Clear unreachable blocks via BFS from entry block 0 so dead calls aren't kept alive.
            let nb = nf.blocks.len();
            let mut reach = vec![false; nb];
            let mut q = std::collections::VecDeque::new();
            if nb > 0 {
                reach[0] = true;
                q.push_back(0usize);
            }
            while let Some(u) = q.pop_front() {
                match nf.blocks[u].term {
                    MirTerm::Goto(t) if (t as usize) < nb && !reach[t as usize] => {
                        reach[t as usize] = true;
                        q.push_back(t as usize);
                    }
                    MirTerm::Branch { then_bb, else_bb, .. } => {
                        if (then_bb as usize) < nb && !reach[then_bb as usize] {
                            reach[then_bb as usize] = true;
                            q.push_back(then_bb as usize);
                        }
                        if (else_bb as usize) < nb && !reach[else_bb as usize] {
                            reach[else_bb as usize] = true;
                            q.push_back(else_bb as usize);
                        }
                    }
                    _ => {}
                }
            }
            for (bi, b) in nf.blocks.iter_mut().enumerate() {
                if !reach[bi] {
                    b.insts.clear();
                    b.term = MirTerm::Trap("dead_cpu_dispatch".into());
                }
            }
            *f = nf;
        }
    }
    let max_simd_bytes: u32 = match features.effective_target() {
        CpuTarget::Scalar => 0,
        CpuTarget::Avx2 => 32,
        CpuTarget::Avx512 => 64,
    };
    let mut called: HashSet<String> = HashSet::new();
    for f in &folded.funcs {
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::Call { callee, is_extern: false, .. } = inst {
                    called.insert(callee.clone());
                }
            }
        }
    }
    folded.funcs.retain(|f| {
        if f.name == "main" || f.export_sym.is_some() || f.is_test || called.contains(&f.name) {
            return true;
        }
        let fn_max_simd = f.vreg_types.iter().filter_map(|t| match t {
            MirType::Simd(st) => Some(st.total_bytes()),
            _ => None,
        }).max().unwrap_or(0);
        fn_max_simd <= max_simd_bytes
    });
    Some(folded)
}

pub fn compile_module_x86_with_features(
    module: &MirModule,
    features: CpuFeatures,
    opt: OptLevel,
) -> Result<CompiledModule, String> {
    let specialized = specialize_static_cpu_caps(module, features);
    let module = specialized.as_ref().unwrap_or(module);
    let cpu = features.effective_target();
    // Pack `.rodata` blobs 64-byte aligned (#39) so const numeric slices support aligned AVX-512/AVX2 loads!
    let mut rodata = Vec::new();
    let mut rodata_offsets = Vec::with_capacity(module.rodata.len() + 2);
    for blob in &module.rodata {
        while rodata.len() % 64 != 0 {
            rodata.push(0);
        }
        rodata_offsets.push(rodata.len());
        rodata.extend_from_slice(blob);
    }

    // Lazily append static `.rodata` constant tables ONLY when the module uses hardware crypto/CRC kernels
    let mut uses_sha256 = false;
    let mut uses_chacha20 = false;
    let mut uses_crc32_ieee = false;
    let mut uses_aes = false;
    for f in &module.funcs {
        for b in &f.blocks {
            for inst in &b.insts {
                match inst {
                    MirInst::Sha256Compress { .. } => uses_sha256 = true,
                    MirInst::ChaCha20Xor { .. } | MirInst::AeadChaCha20Poly1305 { .. } => uses_chacha20 = true,
                    MirInst::Crc32Slice { is_ieee: true, .. } => uses_crc32_ieee = true,
                    MirInst::AesEnc { .. }
                    | MirInst::AesEncLast { .. }
                    | MirInst::AesKeyGen { .. }
                    | MirInst::VaesEnc4 { .. }
                    | MirInst::GhashMul { .. } => uses_aes = true,
                    _ => {}
                }
            }
        }
    }
    let mut crypto_ro = CryptoRodata::default();
    if uses_sha256 {
        while rodata.len() % 16 != 0 { rodata.push(0); }
        crypto_ro.sha256_ro_id = Some(rodata_offsets.len() as u32);
        rodata_offsets.push(rodata.len());
        for &k in &SHA256_K_U32 {
            rodata.extend_from_slice(&k.to_le_bytes());
        }
        // Offset +256: 16-byte PSHUFB big-endian -> little-endian 32-bit dword swap mask
        rodata.extend_from_slice(&[3u8, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
    }
    if uses_chacha20 {
        while rodata.len() % 16 != 0 { rodata.push(0); }
        crypto_ro.chacha20_ro_id = Some(rodata_offsets.len() as u32);
        rodata_offsets.push(rodata.len());
        // Offset +0 (16B): "expand 32-byte k"
        for &c in &[0x61707865u32, 0x3320646eu32, 0x79622d32u32, 0x6b206574u32] {
            rodata.extend_from_slice(&c.to_le_bytes());
        }
        // Offset +16 (64B): CTR_0123 = [0,0,0,0 | 1,0,0,0 | 2,0,0,0 | 3,0,0,0]
        for lane in 0u32..4u32 {
            rodata.extend_from_slice(&lane.to_le_bytes());
            rodata.extend_from_slice(&0u32.to_le_bytes());
            rodata.extend_from_slice(&0u32.to_le_bytes());
            rodata.extend_from_slice(&0u32.to_le_bytes());
        }
        // Offset +80 (16B): CTR_STEP_4 = [4, 0, 0, 0]
        rodata.extend_from_slice(&4u32.to_le_bytes());
        rodata.extend_from_slice(&[0u8; 12]);
        // Offset +96 (16B): CTR_STEP_16 = [16, 0, 0, 0]
        rodata.extend_from_slice(&16u32.to_le_bytes());
        rodata.extend_from_slice(&[0u8; 12]);
        // v0.9 (#7): AVX2 256-bit YMM ChaCha20 masks & lane-step constants (offsets +112..+240)
        // Offset +112 (32B): AVX2_ROTL16_MASK
        let rotl16: [u8; 16] = [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13];
        rodata.extend_from_slice(&rotl16);
        rodata.extend_from_slice(&rotl16);
        // Offset +144 (32B): AVX2_ROTL8_MASK
        let rotl8: [u8; 16] = [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14];
        rodata.extend_from_slice(&rotl8);
        rodata.extend_from_slice(&rotl8);
        // Offset +176 (32B): AVX2_CTR_22 = [2,0,0,0 | 2,0,0,0]
        for _ in 0..2 {
            rodata.extend_from_slice(&2u32.to_le_bytes());
            rodata.extend_from_slice(&[0u8; 12]);
        }
        // Offset +208 (32B): AVX2_CTR_44 = [4,0,0,0 | 4,0,0,0]
        for _ in 0..2 {
            rodata.extend_from_slice(&4u32.to_le_bytes());
            rodata.extend_from_slice(&[0u8; 12]);
        }
    }
    if uses_crc32_ieee {
        while rodata.len() % 16 != 0 { rodata.push(0); }
        crypto_ro.crc32_ieee_ro_id = Some(rodata_offsets.len() as u32);
        rodata_offsets.push(rodata.len());
        let lut = crc_fold::build_crc32_ieee_lut();
        for &v in &lut {
            rodata.extend_from_slice(&v.to_le_bytes());
        }
    }
    if uses_aes {
        while rodata.len() % 16 != 0 { rodata.push(0); }
        crypto_ro.aes_ro_id = Some(rodata_offsets.len() as u32);
        rodata_offsets.push(rodata.len());
        // Offset +0..+256: FIPS-197 AES S-Box (for scalar fallback)
        rodata.extend_from_slice(&AES_SBOX_RO);
        // Offset +256..+272: 16B BSWAP128 shuffle mask for NIST SP 800-38D GHASH
        rodata.extend_from_slice(&[15u8, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);
        // Offset +272..+288: GHASH reduction poly C = 0xC200_0000_0000_0000 in qword 0
        rodata.extend_from_slice(&0xC200_0000_0000_0000u64.to_le_bytes());
        rodata.extend_from_slice(&0x0000_0000_0000_0001u64.to_le_bytes());
    }

    let mut asm = X86Asm::new();
    let mut fn_labels: HashMap<String, usize> = HashMap::new();
    // v0.10 (P-01): Prebuild O(1) fn_map once per module (replaces O(Calls * NumFuncs) linear scans!).
    let mut fn_map: HashMap<&str, &MirFn> = HashMap::with_capacity(module.funcs.len());
    let mut seen_export_syms: HashSet<&str> = HashSet::new();
    let mut fn_spans: Vec<(usize, usize)> = Vec::with_capacity(module.funcs.len());
    for f in &module.funcs {
        if fn_labels.contains_key(&f.name) {
            return Err(format!("F03: duplicate function symbol '{}' in MIR module", f.name));
        }
        if let Some(ref esym) = f.export_sym {
            if !seen_export_syms.insert(esym.as_str()) {
                return Err(format!("E_DUP_EXPORT_SYM: duplicate @export(\"{}\") symbol in module", esym));
            }
        }
        fn_labels.insert(f.name.clone(), asm.new_label());
        fn_map.insert(f.name.as_str(), f);
    }

    let frozen_arena_excl = raisin_prove_opt::compute_frozen_arena_exclusions(module);

    let mut meta: Vec<(String, String, bool, bool, usize)> = Vec::with_capacity(module.funcs.len());
    let mut main_idx: Option<usize> = None;
    let mut main_sig_err: Option<String> = None;
    let mut main_returns_void = false;
    let mut line_labels: Vec<(usize, u32, u32)> = Vec::new();

    for (fi, f) in module.funcs.iter().enumerate() {
        asm.align16_anchor();
        let lbl = fn_labels[&f.name];
        asm.bind_label(lbl);

        let (used_avx, vectorized_loops) = lower_fn(
            &mut asm, f, module, &fn_map, &fn_labels, crypto_ro, cpu, features, opt, &frozen_arena_excl[fi], &mut line_labels,
        )?;
        let end_lbl = asm.new_label();
        asm.bind_label(end_lbl);
        fn_spans.push((lbl, end_lbl));
        if f.name == "main" {
            main_idx = Some(fi);
            // v0.10 (A11): Validate `fn main` signature so ET_EXEC never dereferences rdi=0 or returns garbage rax!
            if !f.params.is_empty() {
                main_sig_err = Some(format!(
                    "E_BAD_MAIN_SIG: `fn main` cannot take parameters (got {} param(s)); use `os::args_*` instead",
                    f.params.len()
                ));
            } else {
                match &f.ret_ty {
                    MirType::Prim(PrimType::Void) => { main_returns_void = true; }
                    MirType::Prim(p) if p.is_int() || *p == PrimType::Bool => {}
                    other => {
                        main_sig_err = Some(format!(
                            "E_BAD_MAIN_SIG: `fn main` must return void, bool, or integer exit code (got {:?})",
                            other
                        ));
                    }
                }
            }
        }
        let is_exported = f.export_sym.is_some() || f.name == "main";
        let export_sym = f.export_sym.clone().unwrap_or_else(|| f.name.clone());
        meta.push((f.name.clone(), export_sym, is_exported, used_avx, vectorized_loops));
    }

    let lbl_offs = asm.finalize_relaxed()?;
    let mut infos = Vec::with_capacity(meta.len());
    let mut main_offset = None;
    for (fi, (name, export_sym, is_exported, used_avx, vectorized_loops)) in meta.into_iter().enumerate() {
        let (sl, el) = fn_spans[fi];
        let offset = lbl_offs[sl];
        let size = lbl_offs[el].saturating_sub(offset);
        if main_idx == Some(fi) {
            main_offset = Some(offset);
        }
        infos.push(CompiledFnInfo {
            name,
            export_sym,
            is_exported,
            offset,
            size,
            used_avx,
            vectorized_loops,
        });
    }

    let mut line_entries: Vec<(usize, u32, u32)> = Vec::with_capacity(line_labels.len());
    for (ll, fid, line) in line_labels {
        let off = lbl_offs[ll];
        if let Some(last) = line_entries.last_mut() {
            if last.0 == off {
                *last = (off, fid, line);
                continue;
            }
        }
        line_entries.push((off, fid, line));
    }

    Ok(CompiledModule {
        code: asm.code,
        rodata,
        rodata_offsets,
        funcs: infos,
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

struct InvertedLoopInfo {
    _preheader: BlockId,
    header: BlockId,
    body_bb: BlockId,
    _latch_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    is_le: bool,
    step_vreg: Option<VReg>, // None => +1, Some(v) => +v (const imm or loop-invariant GPR)
    strip_tail_insts: usize, // 1 if coalesced `iv = iv +% step`, 2 if `t = iv +% step; iv = t`
}

struct FnLayout {
    slot_off: Vec<i32>,
    len_slot: HashMap<VReg, i32>,
    /// 24-byte stack header `[base, cursor, cap]` for each local `ArenaInit` VReg
    arena_hdr_off: HashMap<VReg, i32>,
    /// v0.7 Tier-1 stack-allocated arena buffers `(rbp_offset, cap_bytes)` for small constant arenas (`<= 2048B`, zero `mmap`!)
    arena_stack_buf: HashMap<VReg, (i32, u64)>,
    /// Wave-22: Stack descriptor `[max_slots, reserved, slots[K] * 24B]` for each local `ExtentPoolInit` VReg
    extent_pool_hdr_off: HashMap<VReg, i32>,
    /// Caller-provided pointer slot for each `inout` aggregate (`Struct`/payload `Enum`) parameter
    inout_ptr_slot: HashMap<VReg, i32>,
    /// Hidden `sret` destination pointer slot when `is_agg_ty(&f.ret_ty)` is true
    sret_slot: Option<i32>,
    /// Scratch aggregate slot used when an aggregate-returning `Call` has `dst == None`
    sret_discard_slot: Option<i32>,
    /// Physical GPR assigned to each VReg (None = lives in stack slot)
    reg_map: Vec<Option<Reg>>,
    /// Physical XMM register (`4..=15`) assigned to scalar `F32`/`F64` VRegs
    xmm_map: Vec<Option<u8>>,
    /// Exact subset of callee-saved GPRs to save/restore in prologue & epilogue
    used_callee_saved: Vec<Reg>,
    /// Immutable constant integer value if a VReg is defined once by `ConstInt`
    const_imm: Vec<Option<u64>>,
    /// Immutable constant slice length if a VReg is defined once by `ArenaAllocSlice` with const `len`
    slice_const_len: Vec<Option<u64>>,
    /// True if a 64-bit ConstInt was LICM-hoisted into a unique loop preheader (63a Cycle 3 #4!)
    hoisted_consts: Vec<bool>,
    /// v0.10 (A1): VRegs pinned across loops/CMOV spans that Peephole A MUST NOT clobber in-place!
    no_coalesce: HashSet<VReg>,
    /// v0.9 (#19): Function-wide VReg use counts (instructions + terminators) gating fused `cmp+jcc` & CMOV!
    vreg_use_counts: Vec<u32>,
    frame_size: i32,
}

struct FnPlans {
    layout: FnLayout,
    live_out: Vec<Vec<u64>>,
    cmov_chains: HashMap<BlockId, CmovChain>,
    skip_blocks: HashSet<BlockId>,
    hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>>,
    inv_by_preheader: HashMap<BlockId, InvertedLoopInfo>,
    inv_by_latch: HashMap<BlockId, InvertedLoopInfo>,
}

impl FnLayout {
    fn compute(
        f: &MirFn,
        module: &MirModule,
        fn_map: &HashMap<&str, &MirFn>,
        opt: OptLevel,
        cpu: CpuTarget,
        specialized_loop_blocks: &HashSet<BlockId>,
        frozen_arena_excl: &HashSet<VReg>,
    ) -> FnPlans {
        let has_specialized_loop = !specialized_loop_blocks.is_empty();
        let n = f.vreg_types.len();
        let mut cur = 40i32; // Reserve -8..-40 for callee-saved rbx, r12..r15
        let mut slot_off = vec![0i32; n];
        let mut len_slot = HashMap::new();
        let mut arena_hdr_off = HashMap::new();
        let mut inout_ptr_slot = HashMap::new();
        // Reserve caller-pointer slot for EVERY `inout` value parameter (`Struct`, `Enum`, `Prim` scalars)
        for p in &f.params {
            if p.is_inout && is_value_inout_ty(&p.ty) {
                cur = (cur + 7) & !7;
                cur += 8;
                inout_ptr_slot.insert(p.vreg, -cur);
            }
        }
        // Reserve hidden `sret` pointer slot when function returns an aggregate
        let sret_slot = if is_agg_ty(&f.ret_ty, module) {
            cur = (cur + 7) & !7;
            cur += 8;
            Some(-cur)
        } else {
            None
        };
        // Reserve discard scratch buffer if any `Call { dst: None, ret_ty }` returns an aggregate
        let mut max_discard_agg = 0usize;
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::Call { dst: None, ret_ty, .. } = inst {
                    if is_agg_ty(ret_ty, module) {
                        max_discard_agg = max_discard_agg.max(ty_agg_bytes(ret_ty, module));
                    }
                }
            }
        }
        let sret_discard_slot = if max_discard_agg > 0 {
            cur = (cur + 7) & !7;
            cur += max_discard_agg as i32;
            Some(-cur)
        } else {
            None
        };
        // Reserve 24-byte [base, cursor, cap] header on the stack for each local ArenaInit
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ArenaInit { dst, .. } = *inst {
                    arena_hdr_off.entry(dst).or_insert_with(|| {
                        cur = (cur + 7) & !7;
                        cur += 24;
                        -cur
                    });
                }
            }
        }

        // Identify immutable ConstInt VRegs (defined once, never mutated) & VRegs needing a stack home
        let mut def_count = vec![0u32; n];
        let mut const_cand: Vec<Option<u64>> = vec![None; n];
        let mut needs_stack_home = vec![false; n];
        // v0.10 (A3): Initialize `def_count` for ALL function parameters so CMOV cannot mutate a param!
        for p in &f.params {
            if (p.vreg as usize) < n {
                def_count[p.vreg as usize] += 1;
                if p.is_inout && is_value_inout_ty(&p.ty) {
                    needs_stack_home[p.vreg as usize] = true;
                }
            }
            if let Some(lv) = p.len_vreg {
                if (lv as usize) < n { def_count[lv as usize] += 1; }
            }
        }
        let mut _has_call = false;
        let mut loop_blocks = HashSet::new();
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::LoopHint { header, .. } = *inst {
                    loop_blocks.insert(header);
                    if let Some(hb) = f.blocks.get(header as usize) {
                        if let MirTerm::Branch { then_bb, .. } = hb.term {
                            loop_blocks.insert(then_bb);
                        }
                    }
                }
                if matches!(
                    inst,
                    MirInst::Call { .. }
                        | MirInst::OsCall { .. }
                        | MirInst::ArenaInit { .. }
                        | MirInst::ArenaDestroy { .. }
                        | MirInst::ArenaFreeze { .. }
                        | MirInst::ExtentPoolInit { .. }
                        | MirInst::ExtentPoolDestroy { .. }
                        | MirInst::ExtentMapRo { .. }
                        | MirInst::ExtentUnmap { .. }
                ) {
                    _has_call = true;
                }
                if let MirInst::Call { callee, args, is_extern, .. } = inst {
                    // v0.10 (A4 + P-01): Track value-inout mutations for BOTH internal (O(1) fn_map) & extern calls!
                    if !*is_extern {
                        if let Some(&cf) = fn_map.get(callee.as_str()) {
                            for (ai, &ar) in args.iter().enumerate() {
                                if cf.params.get(ai).is_some_and(|p| p.is_inout && is_value_inout_ty(&p.ty)) {
                                    def_count[ar as usize] += 1;
                                    const_cand[ar as usize] = None;
                                    needs_stack_home[ar as usize] = true;
                                }
                            }
                        }
                    } else if let Some(ext) = module.externs.get(callee) {
                        for (ai, &ar) in args.iter().enumerate() {
                            let is_vio = ext.param_inouts.get(ai).copied().unwrap_or(false)
                                && ext.param_tys.get(ai).is_some_and(is_value_inout_ty);
                            if is_vio {
                                def_count[ar as usize] += 1;
                                const_cand[ar as usize] = None;
                                needs_stack_home[ar as usize] = true;
                            }
                        }
                    }
                    // Float call args spill to `[rbp + slot_off]` during call marshaling
                    for &ar in args {
                        if matches!(f.vreg_types.get(ar as usize), Some(MirType::Prim(PrimType::F32 | PrimType::F64))) {
                            needs_stack_home[ar as usize] = true;
                        }
                    }
                }
                if let MirInst::ConstInt { dst, val, .. } = *inst {
                    def_count[dst as usize] += 1;
                    const_cand[dst as usize] = Some(val);
                } else {
                    for_each_mir_def(inst, |d| {
                        def_count[d as usize] += 1;
                        const_cand[d as usize] = None;
                    });
                }
            }
        }

        // v0.10 (P-01): Build CFG predecessor & successor lists ONCE in O(B + E) (eliminating O(B^3) loop prop & O(B^2) CMOV preds!).
        let nb = f.blocks.len();
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); nb];
        let mut pred_counts: Vec<u32> = vec![0u32; nb];
        for b in &f.blocks {
            match b.term {
                MirTerm::Goto(t) => {
                    if (t as usize) < nb {
                        preds[t as usize].push(b.id);
                        pred_counts[t as usize] += 1;
                    }
                }
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    if (then_bb as usize) < nb {
                        preds[then_bb as usize].push(b.id);
                        pred_counts[then_bb as usize] += 1;
                    }
                    if (else_bb as usize) < nb {
                        preds[else_bb as usize].push(b.id);
                        pred_counts[else_bb as usize] += 1;
                    }
                }
                _ => {}
            }
        }
        // O(B + E) natural-loop body collection from all CFG backedges (`u -> h` with `h <= u`, dominated/reachable)
        for b in &f.blocks {
            let mut check_edge = |target: BlockId| {
                if target <= b.id && (target as usize) < nb {
                    // Backward BFS from `b.id` stopping at `target` to collect natural loop blocks
                    let mut visited = HashSet::new();
                    visited.insert(target);
                    let mut stack = vec![b.id];
                    let mut valid = true;
                    while let Some(cur_b) = stack.pop() {
                        if !visited.insert(cur_b) { continue; }
                        if cur_b == 0 { valid = false; break; }
                        for &p in &preds[cur_b as usize] {
                            if !visited.contains(&p) { stack.push(p); }
                        }
                    }
                    if valid {
                        for lb in visited { loop_blocks.insert(lb); }
                    }
                }
            };
            match b.term {
                MirTerm::Goto(t) => check_edge(t),
                MirTerm::Branch { then_bb, else_bb, .. } => {
                    check_edge(then_bb);
                    check_edge(else_bb);
                }
                _ => {}
            }
        }

        let const_imm: Vec<Option<u64>> = (0..n).map(|i| {
            if def_count[i] == 1 && !f.vreg_names.contains_key(&(i as VReg)) { const_cand[i] } else { None }
        }).collect();

        let mut slice_const_len: Vec<Option<u64>> = vec![None; n];
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ArenaAllocSlice { dst, len, .. } = *inst {
                    let di = dst as usize;
                    if di < n && def_count[di] == 1 {
                        if let Some(lv) = const_imm.get(len as usize).and_then(|&v| v) {
                            slice_const_len[di] = Some(lv);
                        }
                    }
                }
            }
        }
        for _ in 0..2 {
            for b in &f.blocks {
                for inst in &b.insts {
                    if let MirInst::Copy { dst, src, .. } = *inst {
                        let (di, si) = (dst as usize, src as usize);
                        if di < n && si < n && def_count[di] == 1
                            && slice_const_len[di].is_none() && slice_const_len[si].is_some()
                        {
                            slice_const_len[di] = slice_const_len[si];
                        }
                    }
                }
            }
        }

        // v0.7 -> Wave-27 (`X86-027`) Tier-1 Zero-Syscall Stack Arena: promote lexically scoped arenas with
        // constant `cap <= 32768B` (up to 65536B stack budget per function) directly onto the stack frame!
        // Wave-22 (`P0-TRAP-04`): NEVER stack-promote any `ArenaInit` that reaches `ArenaFreeze` (locally or via `fn_freezes` / extern)!
        let mut arena_stack_buf: HashMap<VReg, (i32, u64)> = HashMap::new();
        let mut stack_arena_budget: i32 = 0;
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ArenaInit { dst, cap_bytes, .. } = *inst {
                    if frozen_arena_excl.contains(&dst) {
                        continue;
                    }
                    if let Some(cap_val) = const_imm.get(cap_bytes as usize).and_then(|&v| v) {
                        if cap_val <= 32768 && !arena_stack_buf.contains_key(&dst) {
                            let reserve = ((cap_val as i32) + 71) & !7;
                            if stack_arena_budget + reserve <= 65536 {
                                cur = (cur + 15) & !15;
                                cur += reserve;
                                arena_stack_buf.insert(dst, (-cur, cap_val));
                                stack_arena_budget += reserve;
                            }
                        }
                    }
                }
            }
        }
        // Wave-22: Reserve stack descriptor `[max_slots: u64, reserved: u64, slots[K] * 24B]` for each local `ExtentPoolInit`
        let mut extent_pool_hdr_off: HashMap<VReg, i32> = HashMap::new();
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ExtentPoolInit { dst, max_slots, .. } = *inst {
                    extent_pool_hdr_off.entry(dst).or_insert_with(|| {
                        let k = const_imm
                            .get(max_slots as usize)
                            .and_then(|&v| v)
                            .filter(|&v| (1..=64).contains(&v))
                            .unwrap_or(64) as i32;
                        let bytes = ((16 + k * 24) + 15) & !15;
                        cur = (cur + 15) & !15;
                        cur += bytes;
                        -cur
                    });
                }
            }
        }
        // Pre-detect strict single-preheader/single-latch inverted loops & 64-bit LICM candidates
        let mut inv_by_preheader: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut inv_by_latch: HashMap<BlockId, InvertedLoopInfo> = HashMap::new();
        let mut licm_cands: Vec<(BlockId, Vec<BlockId>, VReg, u64)> = Vec::new();
        let mut seen_licm_dst: HashSet<VReg> = HashSet::new();
        let mut no_coalesce: HashSet<VReg> = HashSet::new();
        if opt != OptLevel::O0 {
            for b in &f.blocks {
                if specialized_loop_blocks.contains(&b.id) { continue; }
                for inst in &b.insts {
                    if let MirInst::LoopHint { header, iv, end, step: 1, inclusive: false, .. } = *inst {
                        if specialized_loop_blocks.contains(&header) { continue; }
                        no_coalesce.insert(iv);
                        no_coalesce.insert(end);
                        if !matches!(b.term, MirTerm::Goto(t) if t == header) { continue; }
                        let h_preds = &preds[header as usize];
                        if h_preds.len() != 2 { continue; }
                        let latch_bb = if h_preds[0] == b.id { h_preds[1] }
                            else if h_preds[1] == b.id { h_preds[0] }
                            else { continue; };
                        let Some(hblk) = f.blocks.get(header as usize) else { continue; };
                        let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { continue; };

                        let mut region = HashSet::new();
                        let mut work = vec![body_bb];
                        let mut has_side_exit = false;
                        let mut has_loop_call = false;
                        let mut hits_spec = false;
                        while let Some(cur) = work.pop() {
                            if cur == header || !region.insert(cur) { continue; }
                            if specialized_loop_blocks.contains(&cur) { hits_spec = true; }
                            let Some(cb) = f.blocks.get(cur as usize) else { has_side_exit = true; break; };
                            if cb.insts.iter().any(|i| matches!(i, MirInst::Call { .. } | MirInst::OsCall { .. })) {
                                has_loop_call = true;
                            }
                            match cb.term {
                                MirTerm::Goto(t) => {
                                    if t == exit_bb { has_side_exit = true; }
                                    else if t != header { work.push(t); }
                                }
                                MirTerm::Branch { then_bb, else_bb, .. } => {
                                    if then_bb == exit_bb || else_bb == exit_bb { has_side_exit = true; }
                                    else {
                                        if then_bb != header { work.push(then_bb); }
                                        if else_bb != header { work.push(else_bb); }
                                    }
                                }
                                MirTerm::Return(_) | MirTerm::Trap(_) => { has_side_exit = true; }
                            }
                        }

                        if region.contains(&latch_bb) {
                            for &rbb in &region { loop_blocks.insert(rbb); }
                        }
                        // Wave-27 (`X86-027` P0-3): Per-loop `!has_loop_call` LICM (removing broken function-wide `!has_call` blocker!).
                        if opt == OptLevel::O3 && !has_loop_call && !hits_spec && region.contains(&latch_bb) {
                            let mut reg_vec: Vec<BlockId> = region.iter().copied().collect();
                            reg_vec.push(header);
                            reg_vec.push(b.id);
                            for &rbb in &region {
                                for ri in &f.blocks[rbb as usize].insts {
                                    if let MirInst::ConstInt { dst, ty, val } = *ri {
                                        if def_count[dst as usize] == 1
                                            && matches!(ty, PrimType::U64 | PrimType::I64)
                                            && val > i32::MAX as u64
                                            && seen_licm_dst.insert(dst)
                                        {
                                            no_coalesce.insert(dst);
                                            licm_cands.push((b.id, reg_vec.clone(), dst, val));
                                        }
                                    }
                                }
                            }
                        }

                        if has_side_exit || hits_spec || !region.contains(&latch_bb) { continue; }
                        if hblk.insts.len() != 1 { continue; }
                        let header_ok = matches!(
                            hblk.insts[0],
                            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
                                if dst == cond && lhs == iv && rhs == end
                        );
                        if !header_ok { continue; }
                        let lblk = &f.blocks[latch_bb as usize];
                        if !matches!(lblk.term, MirTerm::Goto(t) if t == header) { continue; }
                        let strip_tail_insts = if let Some(MirInst::Binary { dst, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. }) = lblk.insts.last() {
                            if *dst == iv && *lhs == iv && const_imm[*rhs as usize] == Some(1) { 1 } else { 0 }
                        } else if lblk.insts.len() >= 2 {
                            match (&lblk.insts[lblk.insts.len() - 2], lblk.insts.last().unwrap()) {
                                (
                                    MirInst::Binary { dst: t, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. },
                                    MirInst::Copy { dst, src, .. },
                                ) if *dst == iv && *src == *t && *lhs == iv && const_imm[*rhs as usize] == Some(1) => 2,
                                _ => 0,
                            }
                        } else { 0 };
                        if strip_tail_insts == 0 { continue; }
                        let mut iv_or_end_mutated = false;
                        for &rbb in &region {
                            let bl = &f.blocks[rbb as usize];
                            let lim = if rbb == latch_bb { bl.insts.len() - strip_tail_insts } else { bl.insts.len() };
                            for ri in &bl.insts[..lim] {
                                for_each_mir_def(ri, |d| {
                                    if d == iv || d == end { iv_or_end_mutated = true; }
                                });
                            }
                        }
                        if iv_or_end_mutated { continue; }
                        if inv_by_preheader.contains_key(&b.id) || inv_by_latch.contains_key(&latch_bb) { continue; }
                        let info = InvertedLoopInfo {
                            _preheader: b.id, header, body_bb, _latch_bb: latch_bb, exit_bb, iv, end,
                            is_le: false, step_vreg: None, strip_tail_insts,
                        };
                        inv_by_preheader.insert(b.id, InvertedLoopInfo { ..info });
                        inv_by_latch.insert(latch_bb, info);
                    }
                }
            }
            // v0.10 (P-04) + Wave-27 (`X86-027` P0-3): Per-loop `!nat_has_call` 64-bit `movabs` LICM
            // AND generalized bottom-tested loop inversion for natural `while`/`..=` loops!
            if opt == OptLevel::O3 {
                for h_idx in 1..nb {
                    let header = h_idx as BlockId;
                    if specialized_loop_blocks.contains(&header) { continue; }
                    let h_preds = &preds[h_idx];
                    let back_preds: Vec<BlockId> = h_preds.iter().copied().filter(|&p| p >= header).collect();
                    let ext_preds: Vec<BlockId> = h_preds.iter().copied().filter(|&p| p < header).collect();
                    if back_preds.is_empty() || ext_preds.len() != 1 { continue; }
                    let pre_bb = ext_preds[0];
                    if specialized_loop_blocks.contains(&pre_bb) { continue; }
                    if !matches!(f.blocks[pre_bb as usize].term, MirTerm::Goto(t) if t == header) { continue; }
                    let mut nat_region: HashSet<BlockId> = HashSet::new();
                    nat_region.insert(header);
                    let mut stk = back_preds.clone();
                    let mut single_entry = true;
                    while let Some(cur_b) = stk.pop() {
                        if !nat_region.insert(cur_b) { continue; }
                        if cur_b == 0 { single_entry = false; break; }
                        for &p in &preds[cur_b as usize] {
                            if !nat_region.contains(&p) { stk.push(p); }
                        }
                    }
                    if !single_entry || nat_region.contains(&pre_bb) { continue; }
                    if nat_region.iter().any(|rb| specialized_loop_blocks.contains(rb)) { continue; }
                    for &rb in &nat_region {
                        if rb == header { continue; }
                        if preds[rb as usize].iter().any(|p| !nat_region.contains(p)) {
                            single_entry = false;
                            break;
                        }
                    }
                    if !single_entry { continue; }
                    let nat_has_call = nat_region.iter().any(|&rb| {
                        f.blocks[rb as usize].insts.iter().any(|i| matches!(i, MirInst::Call { .. } | MirInst::OsCall { .. }))
                    });
                    if !nat_has_call {
                        let mut reg_vec: Vec<BlockId> = nat_region.iter().copied().collect();
                        reg_vec.push(pre_bb);
                        let mut hoisted_here = 0usize;
                        for &rbb in &nat_region {
                            for ri in &f.blocks[rbb as usize].insts {
                                if hoisted_here >= 4 { break; }
                                if let MirInst::ConstInt { dst, ty, val } = *ri {
                                    if def_count[dst as usize] == 1
                                        && matches!(ty, PrimType::U64 | PrimType::I64)
                                        && val > i32::MAX as u64
                                        && seen_licm_dst.insert(dst)
                                    {
                                        no_coalesce.insert(dst);
                                        licm_cands.push((pre_bb, reg_vec.clone(), dst, val));
                                        hoisted_here += 1;
                                    }
                                }
                            }
                        }
                    }
                    // Natural `while`/`..=` bottom-tested loop inversion (single backedge, `iv < end` or `iv <= end`, invariant step)!
                    if back_preds.len() == 1
                        && !inv_by_preheader.contains_key(&pre_bb)
                        && !inv_by_latch.contains_key(&back_preds[0])
                        && !inv_by_preheader.values().any(|v| v.header == header)
                    {
                        let latch_bb = back_preds[0];
                        let hblk = &f.blocks[header as usize];
                        if hblk.insts.len() == 1 {
                            if let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term {
                                if body_bb != header && nat_region.contains(&body_bb) && !nat_region.contains(&exit_bb) {
                                    if let MirInst::Binary { dst, op: op @ (BinOp::Lt | BinOp::Le), lhs: iv, rhs: end, ty: PrimType::U64, .. } = hblk.insts[0] {
                                        if dst == cond && iv != end {
                                            let lblk = &f.blocks[latch_bb as usize];
                                            if matches!(lblk.term, MirTerm::Goto(t) if t == header) {
                                                // Verify no side exits in nat_region \ {header}
                                                let mut has_side_exit = false;
                                                for &rbb in &nat_region {
                                                    if rbb == header { continue; }
                                                    match f.blocks[rbb as usize].term {
                                                        MirTerm::Goto(t) => if !nat_region.contains(&t) { has_side_exit = true; },
                                                        MirTerm::Branch { then_bb, else_bb, .. } => {
                                                            if !nat_region.contains(&then_bb) || !nat_region.contains(&else_bb) { has_side_exit = true; }
                                                        }
                                                        MirTerm::Return(_) | MirTerm::Trap(_) => { has_side_exit = true; }
                                                    }
                                                }
                                                let step_match: Option<(VReg, usize)> = if let Some(MirInst::Binary { dst: d, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. }) = lblk.insts.last() {
                                                    if *d == iv && *lhs == iv && *rhs != iv { Some((*rhs, 1)) }
                                                    else if *d == iv && *rhs == iv && *lhs != iv { Some((*lhs, 1)) }
                                                    else { None }
                                                } else if lblk.insts.len() >= 2 {
                                                    match (&lblk.insts[lblk.insts.len() - 2], lblk.insts.last().unwrap()) {
                                                        (
                                                            MirInst::Binary { dst: t, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. },
                                                            MirInst::Copy { dst: d, src, .. },
                                                        ) if *d == iv && *src == *t && *lhs == iv && *rhs != iv => Some((*rhs, 2)),
                                                        (
                                                            MirInst::Binary { dst: t, op: BinOp::AddWrap | BinOp::Add, lhs, rhs, ty: PrimType::U64, .. },
                                                            MirInst::Copy { dst: d, src, .. },
                                                        ) if *d == iv && *src == *t && *rhs == iv && *lhs != iv => Some((*lhs, 2)),
                                                        _ => None,
                                                    }
                                                } else { None };
                                                if !has_side_exit {
                                                    if let Some((step_vr, strip_n)) = step_match {
                                                        let mut mutated = false;
                                                        for &rbb in &nat_region {
                                                            if rbb == header { continue; }
                                                            let bl = &f.blocks[rbb as usize];
                                                            let lim = if rbb == latch_bb { bl.insts.len() - strip_n } else { bl.insts.len() };
                                                            for ri in &bl.insts[..lim] {
                                                                for_each_mir_def(ri, |d| {
                                                                    if d == iv || d == end || d == step_vr { mutated = true; }
                                                                });
                                                            }
                                                        }
                                                        if !mutated && !inv_by_preheader.contains_key(&pre_bb) && !inv_by_latch.contains_key(&latch_bb) {
                                                            no_coalesce.insert(iv);
                                                            no_coalesce.insert(end);
                                                            no_coalesce.insert(step_vr);
                                                            let sv = if const_imm[step_vr as usize] == Some(1) { None } else { Some(step_vr) };
                                                            let info = InvertedLoopInfo {
                                                                _preheader: pre_bb, header, body_bb, _latch_bb: latch_bb, exit_bb,
                                                                iv, end, is_le: op == BinOp::Le, step_vreg: sv, strip_tail_insts: strip_n,
                                                            };
                                                            inv_by_preheader.insert(pre_bb, InvertedLoopInfo { ..info });
                                                            inv_by_latch.insert(latch_bb, info);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Pre-detect pure total `CMOV` multi-way diamond chains BEFORE linear scan
        // v0.9 (#19): Count total uses of every VReg across ALL blocks (instructions + terminators)
        // so `fused_branch_cmp` and `detect_cmov_chain` NEVER elide a `Binary` comparison with >1 uses!
        let mut vreg_use_counts = vec![0u32; n];
        for b in &f.blocks {
            for inst in &b.insts {
                for_each_mir_use(inst, |u| {
                    if (u as usize) < n {
                        vreg_use_counts[u as usize] = vreg_use_counts[u as usize].saturating_add(1);
                    }
                });
            }
            match b.term {
                MirTerm::Branch { cond, .. } => {
                    if (cond as usize) < n {
                        vreg_use_counts[cond as usize] = vreg_use_counts[cond as usize].saturating_add(1);
                    }
                }
                MirTerm::Return(Some(rv)) => {
                    if (rv as usize) < n {
                        vreg_use_counts[rv as usize] = vreg_use_counts[rv as usize].saturating_add(1);
                    }
                }
                _ => {}
            }
        }

        let mut cmov_chains: HashMap<BlockId, CmovChain> = HashMap::new();
        let mut cmov_skip: HashSet<BlockId> = HashSet::new();
        for info in inv_by_preheader.values() {
            cmov_skip.insert(info.header);
        }
        if opt == OptLevel::O3 {
            for b in &f.blocks {
                if cmov_skip.contains(&b.id) || specialized_loop_blocks.contains(&b.id) { continue; }
                if let Some(chain) = detect_cmov_chain(f, b.id, &const_imm, &vreg_use_counts, &pred_counts, &def_count, module) {
                    if chain.absorbed_blocks.iter().any(|sb| specialized_loop_blocks.contains(sb)) {
                        continue;
                    }
                    for &sb in &chain.absorbed_blocks {
                        cmov_skip.insert(sb);
                    }
                    cmov_chains.insert(b.id, chain);
                }
            }
        }

        // Build extra pins for CMOV spans & LICM constants and invoke unified `regalloc::allocate_registers`
        let mut cmov_spans: Vec<(BlockId, Vec<BlockId>, Vec<VReg>)> = Vec::new();
        for (&start_bb, chain) in &cmov_chains {
            let mut pinned_inputs = HashSet::new();
            pinned_inputs.insert(chain.op_vreg);
            pinned_inputs.insert(chain.target_vreg);
            for arm in &chain.arms {
                let mut arm_defs = HashSet::new();
                for inst in &arm.insts {
                    for_each_mir_use(inst, |u| { if !arm_defs.contains(&u) { pinned_inputs.insert(u); } });
                    for_each_mir_def(inst, |d| { arm_defs.insert(d); });
                }
                if !arm_defs.contains(&arm.res_vreg) { pinned_inputs.insert(arm.res_vreg); }
            }
            for &pv in &pinned_inputs { no_coalesce.insert(pv); }
            cmov_spans.push((start_bb, chain.absorbed_blocks.clone(), pinned_inputs.into_iter().collect()));
        }
        let pinned_blocks: Vec<(VReg, Vec<BlockId>, u64)> = licm_cands
            .iter()
            .map(|(_, rv, dst, _)| (*dst, rv.clone(), 128u64))
            .collect();
        let pins = ExtraIntervalPins {
            pinned_blocks: &pinned_blocks,
            cmov_spans: &cmov_spans,
            no_coalesce: &no_coalesce,
            has_specialized_loop,
            specialized_loop_blocks,
        };
        let alloc = allocate_registers(f, opt, &loop_blocks, &const_imm, &slice_const_len, cpu == CpuTarget::Avx512, &pins);
        let used_callee_saved = if has_specialized_loop {
            CALLEE_SAVED_GPRS.to_vec()
        } else {
            alloc.used_callee_saved.clone()
        };
        // Wave-26 (`X86-026` / Rule-of-Two `check_alloc`): mechanically verify backward non-SSA liveness,
        // clobber safety, and callee-saved prologue preservation on every x86-64 function!
        let phys_assign = alloc.to_phys_reg_assignment(&used_callee_saved, has_specialized_loop);
        if let Err(e) = raisin_core::codegen_common::check_alloc(f, &phys_assign, &alloc.inst_contracts) {
            debug_assert!(false, "x86 check_alloc failed: {}", e);
        }
        let reg_map = alloc.gpr_map;
        let xmm_map = alloc.xmm_map;

        let mut hoisted_consts = vec![false; n];
        let mut hoisted_at_bb: HashMap<BlockId, Vec<(Reg, u64)>> = HashMap::new();
        for (pre_bb, _, dst, val) in &licm_cands {
            // v0.11 (#47): Never hoist into a block skipped by CMOV, absorbed as a CMOV chain head, or an inverted latch!
            if cmov_skip.contains(pre_bb) || cmov_chains.contains_key(pre_bb) || inv_by_latch.contains_key(pre_bb) {
                continue;
            }
            if let Some(r) = reg_map[*dst as usize] {
                hoisted_consts[*dst as usize] = true;
                hoisted_at_bb.entry(*pre_bb).or_default().push((r, *val));
            }
        }

        // v0.10 (P-02) + v0.11 (X86-013): Sparse stack-slot allocation AFTER register allocation!
        // Skip stack slots for register-allocated / const_imm / hoisted scalar & SIMD VRegs!
        for (i, ty) in f.vreg_types.iter().enumerate() {
            let vr = i as VReg;
            match ty {
                MirType::Simd(_) => {
                    if needs_stack_home[i] || xmm_map[i].is_none() {
                        cur = (cur + 63) & !63;
                        cur += 64;
                        slot_off[i] = -cur;
                    }
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                    cur += 8;
                    len_slot.insert(vr, -cur);
                }
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module) as i32;
                    cur = (cur + 7) & !7;
                    cur += bytes;
                    slot_off[i] = -cur;
                }
                MirType::Arena(_) | MirType::ExtentPool(_) => {
                    cur = (cur + 7) & !7;
                    cur += 8;
                    slot_off[i] = -cur;
                }
                _ => {
                    let in_reg = reg_map[i].is_some() || xmm_map[i].is_some();
                    let elided = const_imm[i].is_some() || hoisted_consts[i];
                    if needs_stack_home[i] || (!in_reg && !elided) {
                        cur = (cur + 7) & !7;
                        cur += 8;
                        slot_off[i] = -cur;
                    }
                }
            }
        }
        let frame_size = ((cur + 63) & !63).max(64);

        FnPlans {
            layout: Self {
                slot_off,
                len_slot,
                arena_hdr_off,
                arena_stack_buf,
                extent_pool_hdr_off,
                inout_ptr_slot,
                sret_slot,
                sret_discard_slot,
                reg_map,
                xmm_map,
                used_callee_saved,
                const_imm,
                slice_const_len,
                hoisted_consts,
                no_coalesce,
                vreg_use_counts,
                frame_size,
            },
            live_out: alloc.live_out,
            cmov_chains,
            skip_blocks: cmov_skip,
            hoisted_at_bb,
            inv_by_preheader,
            inv_by_latch,
        }
    }

    #[inline]
    fn read_gpr(&self, asm: &mut X86Asm, vr: VReg, scratch: Reg) -> Reg {
        if let Some(r) = self.reg_map[vr as usize] {
            r
        } else if let Some(imm) = self.const_imm[vr as usize] {
            asm.mov_ri64(scratch, imm);
            scratch
        } else {
            asm.mov_load64(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            scratch
        }
    }

    #[inline]
    fn write_gpr(&self, asm: &mut X86Asm, vr: VReg, src: Reg) {
        if let Some(r) = self.reg_map[vr as usize] {
            asm.mov_rr(r, src);
        } else {
            asm.mov_store64(Reg::Rbp, self.slot_off[vr as usize], src);
        }
    }

    #[inline]
    fn read_xmm(&self, asm: &mut X86Asm, vr: VReg, is_f64: bool, scratch: u8) -> u8 {
        if let Some(x) = self.xmm_map[vr as usize] {
            x
        } else {
            if is_f64 {
                asm.movsd_load(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            } else {
                asm.movss_load(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            }
            scratch
        }
    }

    #[inline]
    fn write_xmm(&self, asm: &mut X86Asm, vr: VReg, is_f64: bool, src: u8) {
        if let Some(x) = self.xmm_map[vr as usize] {
            if is_f64 { asm.movsd_rr(x, src); } else { asm.movss_rr(x, src); }
        } else if is_f64 {
            asm.movsd_store(Reg::Rbp, self.slot_off[vr as usize], src);
        } else {
            asm.movss_store(Reg::Rbp, self.slot_off[vr as usize], src);
        }
    }

    #[inline]
    fn read_vec(&self, asm: &mut X86Asm, vr: VReg, use_zmm: bool, scratch: u8) -> u8 {
        if let Some(x) = self.xmm_map[vr as usize] {
            x
        } else {
            if use_zmm {
                asm.vmovups_load_disp_zmm(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            } else {
                asm.vmovups_load_disp_ymm(scratch, Reg::Rbp, self.slot_off[vr as usize]);
            }
            scratch
        }
    }

    #[inline]
    fn write_vec(&self, asm: &mut X86Asm, vr: VReg, use_zmm: bool, src: u8) {
        if let Some(x) = self.xmm_map[vr as usize] {
            if use_zmm { asm.vmovaps_rr_zmm(x, src); } else { asm.vmovaps_rr_ymm(x, src); }
        } else if use_zmm {
            asm.vmovups_store_disp_zmm(Reg::Rbp, self.slot_off[vr as usize], src);
        } else {
            asm.vmovups_store_disp_ymm(Reg::Rbp, self.slot_off[vr as usize], src);
        }
    }

    /// Safe signed-32-bit immediate check per 63a #2 (for unsigned 64-bit ops, require `<= i32::MAX`!).
    #[inline]
    fn safe_imm32(&self, vr: VReg, ty: PrimType) -> Option<i32> {
        let v = self.const_imm[vr as usize]?;
        if matches!(ty, PrimType::U64 | PrimType::I64) {
            if v <= i32::MAX as u64 { Some(v as i32) } else { None }
        } else if v <= u32::MAX as u64 {
            Some(v as u32 as i32)
        } else {
            None
        }
    }
}

#[inline]
fn inst_dst(inst: &MirInst) -> Option<VReg> {
    mir_inst_dst(inst)
}

#[inline]
fn for_each_use(inst: &MirInst, f: impl FnMut(VReg)) {
    for_each_mir_use(inst, f)
}

/// Copy `bytes` (multiple of 8) from `[src_base + src_off]` to `[dst_base + dst_off]` without clobbering allocated GPRs.
fn emit_memcpy_words(asm: &mut X86Asm, dst_base: Reg, dst_off: i32, src_base: Reg, src_off: i32, bytes: usize) {
    let words = bytes / 8;
    if words <= 16 {
        for w in 0..words {
            let d = (w as i32) * 8;
            asm.mov_load64(Reg::Rax, src_base, src_off + d);
            asm.mov_store64(dst_base, dst_off + d, Reg::Rax);
        }
    } else {
        asm.lea_disp(Reg::Rax, src_base, src_off);
        asm.lea_disp(Reg::Rdx, dst_base, dst_off);
        asm.push(Reg::Rdi);
        asm.push(Reg::Rsi);
        asm.push(Reg::Rcx);
        asm.mov_rr(Reg::Rsi, Reg::Rax);
        asm.mov_rr(Reg::Rdi, Reg::Rdx);
        asm.mov_ri64(Reg::Rcx, bytes as u64);
        asm.cld_flag();
        asm.rep_movsb();
        asm.pop(Reg::Rcx);
        asm.pop(Reg::Rsi);
        asm.pop(Reg::Rdi);
    }
}

fn emit_typed_mem_load(asm: &mut X86Asm, dst: Reg, base: Reg, disp: i32, ty: &MirType) {
    match ty {
        MirType::Prim(PrimType::U8 | PrimType::Bool) => asm.movzx_load8_disp(dst, base, disp),
        MirType::Prim(PrimType::I32 | PrimType::U32) | MirType::Enum(_) => asm.mov_load32(dst, base, disp),
        _ => asm.mov_load64(dst, base, disp),
    }
}

fn emit_typed_mem_store(asm: &mut X86Asm, base: Reg, disp: i32, src: Reg, ty: &MirType) {
    match ty {
        MirType::Prim(PrimType::U8 | PrimType::Bool) => asm.mov_store8_disp(base, disp, src),
        MirType::Prim(PrimType::I32 | PrimType::U32) | MirType::Enum(_) => asm.mov_store32(base, disp, src),
        _ => asm.mov_store64(base, disp, src),
    }
}

/// Cycle-breaking parallel XMM move (`xmm0..7` -> `xmm4..15`) using `xmm3`? No, incoming args may use `xmm0..7`;
/// break any cycle via `Rax` (`movq_r_x`/`movq_x_r`, zero stack STLF!) since `Rax` is always free!
fn emit_parallel_xmm_moves(asm: &mut X86Asm, moves: &[(u8, u8)]) {
    let mut pending: Vec<(u8, u8)> = moves.iter().copied().filter(|&(d, s)| d != s).collect();
    while !pending.is_empty() {
        if let Some(pos) = pending.iter().position(|&(d, _)| !pending.iter().any(|&(_, s)| s == d)) {
            let (d, s) = pending.remove(pos);
            asm.movaps_rr_xmm(d, s);
        } else {
            // Cycle: park `s0` in `Rax` (via 64-bit movq — preserves full f32/f64 payload, zero stack!), break cycle!
            let (d0, s0) = pending[0];
            asm.movq_r_x(Reg::Rax, s0);
            let mut cur_dst = d0;
            let mut cur_src = s0;
            let mut safety = 0usize;
            while safety <= pending.len() {
                safety += 1;
                if let Some(idx) = pending.iter().position(|&(d, _)| d == cur_src) {
                    let (_, prev_src) = pending.remove(idx);
                    if prev_src == s0 {
                        asm.movq_x_r(cur_dst, Reg::Rax);
                        break;
                    }
                    asm.movaps_rr_xmm(cur_src, prev_src);
                    cur_dst = cur_src;
                    cur_src = prev_src;
                } else {
                    break;
                }
            }
            if let Some(idx) = pending.iter().position(|&(d, s)| d == d0 && s == s0) {
                pending.remove(idx);
                asm.movq_x_r(d0, Reg::Rax);
            }
        }
    }
}

fn inst_source_span(inst: &MirInst) -> Option<Span> {
    let sp = match inst {
        MirInst::Unary { span, .. }
        | MirInst::Binary { span, .. }
        | MirInst::Cast { span, .. }
        | MirInst::Load { span, .. }
        | MirInst::Store { span, .. }
        | MirInst::SimdLoad { span, .. }
        | MirInst::SimdStore { span, .. }
        | MirInst::SubSlice { span, .. }
        | MirInst::Call { span, .. }
        | MirInst::OsCall { span, .. }
        | MirInst::Atomic { span, .. }
        | MirInst::ByteLoadLe { span, .. }
        | MirInst::ByteStoreLe { span, .. }
        | MirInst::ByteLoadBe { span, .. }
        | MirInst::ByteStoreBe { span, .. }
        | MirInst::MemCopy { span, .. }
        | MirInst::SimdEqMaskU8 { span, .. }
        | MirInst::ArenaReset { span, .. }
        | MirInst::ArenaDestroy { span, .. }
        | MirInst::ArenaFreeze { span, .. }
        | MirInst::ExtentPoolDestroy { span, .. }
        | MirInst::ExtentMapRo { span, .. }
        | MirInst::ExtentUnmap { span, .. }
        | MirInst::ExtentSlice { span, .. }
        | MirInst::ArrayLoad { span, .. }
        | MirInst::ArrayStore { span, .. }
        | MirInst::TableArrayLoad { span, .. }
        | MirInst::TableArrayStore { span, .. } => *span,
        _ => return None,
    };
    if sp.line > 0 { Some(sp) } else { None }
}

#[allow(clippy::too_many_arguments)]
fn lower_fn(
    asm: &mut X86Asm,
    f: &MirFn,
    module: &MirModule,
    fn_map: &HashMap<&str, &MirFn>,
    fn_labels: &HashMap<String, usize>,
    crypto_ro: CryptoRodata,
    cpu: CpuTarget,
    features: CpuFeatures,
    opt: OptLevel,
    frozen_arena_excl: &HashSet<VReg>,
    line_labels: &mut Vec<(usize, u32, u32)>,
) -> Result<(bool, usize), String> {
    // Detect specialized vector loops (Auto-SoA AVX-512/AVX2) AND 3-way hardware CRC32C loops (O3 only!)
    let mut vec_loop_headers: HashMap<BlockId, VecLoopInfo> = HashMap::new();
    let mut crc_loop_headers: HashMap<BlockId, CrcLoopInfo> = HashMap::new();
    if opt == OptLevel::O3 {
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::LoopHint { header, iv, start, end, step: 1, inclusive: false } = *inst {
                    if cpu != CpuTarget::Scalar {
                        if let Some(info) = detect_f32_vector_loop(f, b.id, header, iv, start, end, cpu) {
                            vec_loop_headers.insert(header, info);
                            continue;
                        }
                    }
                    if let Some(cinfo) = detect_crc32c_u64_loop(f, header, iv, start, end) {
                        crc_loop_headers.insert(header, cinfo);
                    }
                }
            }
        }
    }

    let mut specialized_loop_blocks: HashSet<BlockId> = HashSet::new();
    for (&hdr, vi) in &vec_loop_headers {
        specialized_loop_blocks.insert(hdr);
        specialized_loop_blocks.insert(vi.body_bb);
    }
    for (&hdr, ci) in &crc_loop_headers {
        specialized_loop_blocks.insert(hdr);
        specialized_loop_blocks.insert(ci.body_bb);
    }
    let plans = FnLayout::compute(f, module, fn_map, opt, cpu, &specialized_loop_blocks, frozen_arena_excl);
    let layout = plans.layout;
    let live_out = plans.live_out;
    let cmov_chains = plans.cmov_chains;
    let mut skip_blocks = plans.skip_blocks;
    let hoisted_at_bb = plans.hoisted_at_bb;
    let inv_by_preheader = plans.inv_by_preheader;
    let inv_by_latch = plans.inv_by_latch;
    let mut used_avx = false;
    let mut vectorized_loops = 0usize;

    // F06: Reject SIMD types crossing scalar SysV ABI directly (params or return)!
    if matches!(f.ret_ty, MirType::Simd(_)) {
        return Err(format!("F06: SIMD return type {:?} cannot cross scalar SysV ABI directly", f.ret_ty));
    }
    for p in &f.params {
        if matches!(p.ty, MirType::Simd(_)) {
            return Err(format!("F06: SIMD parameter '{}' ({:?}) cannot cross scalar SysV ABI directly", p.name, p.ty));
        }
    }

    // Prologue: save rbp + ONLY callee-saved GPRs actually used by this function!
    asm.push(Reg::Rbp);
    asm.mov_rr(Reg::Rbp, Reg::Rsp);
    asm.sub_ri32(Reg::Rsp, layout.frame_size);
    let cs_slot = |r: Reg| -> i32 {
        match r {
            Reg::Rbx => -8,
            Reg::R12 => -16,
            Reg::R13 => -24,
            Reg::R14 => -32,
            Reg::R15 => -40,
            _ => -8,
        }
    };
    for &r in &layout.used_callee_saved {
        asm.mov_store64(Reg::Rbp, cs_slot(r), r);
    }

    // Incoming SysV AMD64 arguments (plus hidden `sret` pointer in `rdi` when returning Struct/PayloadEnum!)
    let mut gpr_idx = 0usize;
    let mut xmm_idx = 0u8;
    let mut stack_arg_off = 16i32;

    if let Some(sret_off) = layout.sret_slot {
        asm.mov_store64(Reg::Rbp, sret_off, ARG_GPRS[0]);
        gpr_idx = 1;
    }

    let spill_gpr_arg = |asm: &mut X86Asm, dst_off: i32, gpr_idx: &mut usize, stack_arg_off: &mut i32| {
        if *gpr_idx < ARG_GPRS.len() {
            asm.mov_store64(Reg::Rbp, dst_off, ARG_GPRS[*gpr_idx]);
            *gpr_idx += 1;
        } else {
            asm.mov_load64(Reg::Rax, Reg::Rbp, *stack_arg_off);
            asm.mov_store64(Reg::Rbp, dst_off, Reg::Rax);
            *stack_arg_off += 8;
        }
    };

    // v0.10 (P-02 + A4): Direct register-to-register parameter prologue (eliminating spill-then-reload STLF stalls!)
    // + width-exact scalar-inout dereference (eliminating 4-7B C-ABI over-reads!).
    let mut agg_param_ptrs: Vec<(VReg, i32, usize, Option<i32>)> = Vec::new();
    let mut scalar_inout_ptrs: Vec<(VReg, i32, MirType)> = Vec::new();
    let mut param_gpr_moves: Vec<(Reg, Reg)> = Vec::new();
    let mut param_xmm_moves: Vec<(u8, u8)> = Vec::new();
    let mut stack_gpr_reloads: Vec<(Reg, i32)> = Vec::new();
    let mut stack_xmm_reloads: Vec<(u8, i32, bool)> = Vec::new();

    for p in &f.params {
        if p.is_inout && is_value_inout_ty(&p.ty) && !is_agg_ty(&p.ty, module) {
            let io_off = layout.inout_ptr_slot[&p.vreg];
            spill_gpr_arg(asm, io_off, &mut gpr_idx, &mut stack_arg_off);
            scalar_inout_ptrs.push((p.vreg, io_off, p.ty.clone()));
            continue;
        }
        match &p.ty {
            MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                let is_f64 = p.ty == MirType::Prim(PrimType::F64);
                if xmm_idx < 8 {
                    if let Some(xreg) = layout.xmm_map[p.vreg as usize] {
                        param_xmm_moves.push((xreg, xmm_idx));
                    } else if layout.slot_off[p.vreg as usize] != 0 {
                        if is_f64 { asm.movsd_store(Reg::Rbp, layout.slot_off[p.vreg as usize], xmm_idx); }
                        else { asm.movss_store(Reg::Rbp, layout.slot_off[p.vreg as usize], xmm_idx); }
                    }
                    xmm_idx += 1;
                } else {
                    if let Some(xreg) = layout.xmm_map[p.vreg as usize] {
                        stack_xmm_reloads.push((xreg, stack_arg_off, is_f64));
                    } else if layout.slot_off[p.vreg as usize] != 0 {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    }
                    stack_arg_off += 8;
                }
            }
            MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                if gpr_idx < ARG_GPRS.len() {
                    if let Some(preg) = layout.reg_map[p.vreg as usize] {
                        param_gpr_moves.push((preg, ARG_GPRS[gpr_idx]));
                    } else {
                        asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], ARG_GPRS[gpr_idx]);
                    }
                    gpr_idx += 1;
                } else {
                    if let Some(preg) = layout.reg_map[p.vreg as usize] {
                        stack_gpr_reloads.push((preg, stack_arg_off));
                    } else {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    }
                    stack_arg_off += 8;
                }
                let loff = layout.len_slot[&p.vreg];
                if gpr_idx < ARG_GPRS.len() {
                    let len_arg_reg = ARG_GPRS[gpr_idx];
                    asm.mov_store64(Reg::Rbp, loff, len_arg_reg);
                    if let Some(lv) = p.len_vreg {
                        if let Some(lreg) = layout.reg_map[lv as usize] {
                            param_gpr_moves.push((lreg, len_arg_reg));
                        } else if layout.slot_off[lv as usize] != 0 {
                            asm.mov_store64(Reg::Rbp, layout.slot_off[lv as usize], len_arg_reg);
                        }
                    }
                    gpr_idx += 1;
                } else {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
                    asm.mov_store64(Reg::Rbp, loff, Reg::Rax);
                    if let Some(lv) = p.len_vreg {
                        if let Some(lreg) = layout.reg_map[lv as usize] {
                            stack_gpr_reloads.push((lreg, stack_arg_off));
                        } else if layout.slot_off[lv as usize] != 0 {
                            asm.mov_store64(Reg::Rbp, layout.slot_off[lv as usize], Reg::Rax);
                        }
                    }
                    stack_arg_off += 8;
                }
            }
            t if is_agg_ty(t, module) => {
                let bytes = ty_agg_bytes(t, module);
                let ptr_holder = if let Some(&io_off) = layout.inout_ptr_slot.get(&p.vreg) {
                    spill_gpr_arg(asm, io_off, &mut gpr_idx, &mut stack_arg_off);
                    io_off
                } else {
                    let dst_off = layout.slot_off[p.vreg as usize];
                    spill_gpr_arg(asm, dst_off, &mut gpr_idx, &mut stack_arg_off);
                    dst_off
                };
                agg_param_ptrs.push((p.vreg, ptr_holder, bytes, layout.inout_ptr_slot.get(&p.vreg).copied()));
            }
            _ => {
                if gpr_idx < ARG_GPRS.len() {
                    if let Some(preg) = layout.reg_map[p.vreg as usize] {
                        param_gpr_moves.push((preg, ARG_GPRS[gpr_idx]));
                    } else if layout.slot_off[p.vreg as usize] != 0 {
                        asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], ARG_GPRS[gpr_idx]);
                    }
                    gpr_idx += 1;
                } else {
                    if let Some(preg) = layout.reg_map[p.vreg as usize] {
                        stack_gpr_reloads.push((preg, stack_arg_off));
                    } else if layout.slot_off[p.vreg as usize] != 0 {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, stack_arg_off);
                        asm.mov_store64(Reg::Rbp, layout.slot_off[p.vreg as usize], Reg::Rax);
                    }
                    stack_arg_off += 8;
                }
            }
        }
    }
    // Step 1: Execute direct register-to-register parameter moves BEFORE `agg`/`inout` scratch `Rcx`/`Rax`!
    emit_parallel_moves(asm, &param_gpr_moves, Reg::Rax);
    emit_parallel_xmm_moves(asm, &param_xmm_moves);
    // Step 2: Load any stack-passed params (`gpr >= 6` / `xmm >= 8`) directly into their allocated regs!
    for (preg, soff) in stack_gpr_reloads {
        asm.mov_load64(preg, Reg::Rbp, soff);
    }
    for (xreg, soff, is_f64) in stack_xmm_reloads {
        if is_f64 { asm.movsd_load(xreg, Reg::Rbp, soff); }
        else { asm.movss_load(xreg, Reg::Rbp, soff); }
    }
    // Step 3: Materialize aggregate & scalar-inout parameters from caller pointers (width-exact!)
    for (pvr, ptr_slot, bytes, _) in agg_param_ptrs {
        asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_slot);
        emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rcx, 0, bytes);
    }
    for (pvr, ptr_slot, pty) in scalar_inout_ptrs {
        asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_slot);
        match pty {
            MirType::Prim(PrimType::F32) => {
                if let Some(xreg) = layout.xmm_map[pvr as usize] {
                    asm.movss_load(xreg, Reg::Rcx, 0);
                } else {
                    asm.mov_load32(Reg::Rax, Reg::Rcx, 0);
                    asm.mov_store32(Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rax);
                }
            }
            MirType::Prim(PrimType::F64) => {
                if let Some(xreg) = layout.xmm_map[pvr as usize] {
                    asm.movsd_load(xreg, Reg::Rcx, 0);
                } else {
                    asm.mov_load64(Reg::Rax, Reg::Rcx, 0);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rax);
                }
            }
            _ => {
                if let Some(preg) = layout.reg_map[pvr as usize] {
                    emit_typed_mem_load(asm, preg, Reg::Rcx, 0, &pty);
                } else {
                    emit_typed_mem_load(asm, Reg::Rax, Reg::Rcx, 0, &pty);
                    asm.mov_store64(Reg::Rbp, layout.slot_off[pvr as usize], Reg::Rax);
                }
            }
        }
    }

    let bb_labels: Vec<usize> = (0..f.blocks.len()).map(|_| asm.new_label()).collect();
    let epilogue_lbl = asm.new_label();

    // Helper: thread through empty unconditional Goto trampolines
    // v0.11 (#47): NEVER thread past a block that holds LICM-hoisted constants (`hoisted_at_bb`)!
    let thread_target = |mut t: BlockId| -> BlockId {
        for _ in 0..16 {
            if let Some(tb) = f.blocks.get(t as usize) {
                if tb.insts.is_empty()
                    && !inv_by_preheader.contains_key(&t)
                    && !inv_by_latch.contains_key(&t)
                    && !hoisted_at_bb.contains_key(&t)
                {
                    if let MirTerm::Goto(next) = tb.term {
                        if next != t { t = next; continue; }
                    }
                }
            }
            break;
        }
        t
    };

    // Detect Rotated Loop Latch opportunities:
    // For an inverted loop with a pure latch (`latch.insts.len() == strip_tail_insts`) and a multi-way
    // dispatch (`body_bb` ends in `Branch { then_bb, else_bb }` where `then_bb` ends in `Goto(latch)` and
    // `else_bb` is another `Branch`), rotate `[first_arm -> latch (falls into body_bb!) -> body_bb -> ...]`
    // so BOTH `first_arm` AND `latch` fall through with ZERO back-edge `jmp`!
    let mut rotated_loops: HashMap<BlockId, (BlockId /* first_arm */, BlockId /* latch */)> = HashMap::new();
    let mut rotated_latches: HashSet<BlockId> = HashSet::new();
    let mut rotated_first_arms: HashSet<BlockId> = HashSet::new();
    let mut rotated_body_align: HashSet<BlockId> = HashSet::new();
    for (&pre_bb, inv) in &inv_by_preheader {
        let latch = inv._latch_bb;
        if latch == inv.body_bb { continue; }
        let pure_latch = f.blocks[latch as usize].insts.len() == inv.strip_tail_insts;
        if !pure_latch { continue; }
        if let MirTerm::Branch { then_bb, else_bb, .. } = f.blocks[inv.body_bb as usize].term {
            let tb = thread_target(then_bb);
            let eb = thread_target(else_bb);
            let then_to_latch = matches!(f.blocks.get(tb as usize).map(|b| &b.term), Some(MirTerm::Goto(t)) if thread_target(*t) == latch);
            let else_is_branch = matches!(f.blocks.get(eb as usize).map(|b| &b.term), Some(MirTerm::Branch { .. }));
            if then_to_latch && else_is_branch && tb != inv.body_bb && tb != latch {
                rotated_loops.insert(pre_bb, (tb, latch));
                rotated_latches.insert(latch);
                rotated_first_arms.insert(tb);
                rotated_body_align.insert(tb);
            }
        }
    }

    // Build compact hot-loop-first block emission order with rotated loop latches!
    let mut block_order: Vec<BlockId> = Vec::with_capacity(f.blocks.len());
    let mut visited: Vec<bool> = vec![false; f.blocks.len()];
    let mut deferred_latches: Vec<BlockId> = Vec::new();
    let mut deferred_exits: Vec<BlockId> = Vec::new();
    let mut deferred_arms: Vec<BlockId> = Vec::new();
    let mut is_deferred = vec![false; f.blocks.len()];
    for inv in inv_by_preheader.values() {
        if (inv.exit_bb as usize) < f.blocks.len() { is_deferred[inv.exit_bb as usize] = true; }
        if (inv._latch_bb as usize) < f.blocks.len() && inv._latch_bb != inv.body_bb {
            is_deferred[inv._latch_bb as usize] = true;
        }
    }
    let mut stack: Vec<BlockId> = vec![0];
    loop {
        let b = if let Some(x) = stack.pop() {
            x
        } else if let Some(ar) = deferred_arms.pop() {
            ar
        } else if let Some(la) = deferred_latches.pop() {
            if (la as usize) < f.blocks.len() { is_deferred[la as usize] = false; }
            la
        } else if let Some(ex) = deferred_exits.pop() {
            if (ex as usize) < f.blocks.len() { is_deferred[ex as usize] = false; }
            ex
        } else {
            break;
        };
        let bi = b as usize;
        if bi >= f.blocks.len() || visited[bi] || skip_blocks.contains(&b) { continue; }
        visited[bi] = true;
        block_order.push(b);
        if let Some(vinfo) = vec_loop_headers.get(&b) {
            skip_blocks.insert(vinfo.body_bb);
            stack.push(vinfo.exit_bb);
            continue;
        }
        if let Some(cinfo) = crc_loop_headers.get(&b) {
            skip_blocks.insert(cinfo.body_bb);
            stack.push(cinfo.exit_bb);
            continue;
        }
        if let Some(chain) = cmov_chains.get(&b) {
            let m = thread_target(chain.merge_bb);
            if !is_deferred[m as usize] { stack.push(m); } else { deferred_latches.push(m); }
            continue;
        }
        if let Some(inv) = inv_by_preheader.get(&b) {
            deferred_exits.push(inv.exit_bb);
            if let Some(&(first_arm, latch)) = rotated_loops.get(&b) {
                // Emit order: preheader -> first_arm -> latch -> body_bb -> dispatch -> out-of-line arms -> exit!
                is_deferred[latch as usize] = false;
                stack.push(inv.body_bb);
                stack.push(latch);
                stack.push(first_arm);
            } else {
                if inv._latch_bb != inv.body_bb { deferred_latches.push(inv._latch_bb); }
                stack.push(inv.body_bb);
            }
            continue;
        }
        if let Some(inv) = inv_by_latch.get(&b) {
            deferred_exits.push(inv.exit_bb);
            continue;
        }
        match f.blocks[bi].term {
            MirTerm::Goto(t) => {
                let tt = thread_target(t);
                if (tt as usize) < f.blocks.len() && !is_deferred[tt as usize] { stack.push(tt); }
            }
            MirTerm::Branch { then_bb, else_bb, .. } => {
                let tb = thread_target(then_bb);
                let eb = thread_target(else_bb);
                let else_is_chain = (eb as usize) < f.blocks.len() && matches!(f.blocks[eb as usize].term, MirTerm::Branch { .. });
                let then_goes_rot_latch = matches!(
                    f.blocks.get(tb as usize).map(|x| &x.term),
                    Some(MirTerm::Goto(t)) if rotated_latches.contains(&thread_target(*t))
                );
                if else_is_chain {
                    // Keep `else if` dispatch chain contiguous; push out-of-line arms after fallthrough arm!
                    if (tb as usize) < f.blocks.len() && !visited[tb as usize] && !is_deferred[tb as usize] {
                        if then_goes_rot_latch { deferred_arms.push(tb); } else { stack.push(tb); }
                    }
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                } else if then_goes_rot_latch && !rotated_first_arms.contains(&tb) {
                    // On the final `if (op == 2) arm2 else arm3` inside a rotated loop:
                    // Keep `arm3` fallthrough right after dispatch, and emit `arm2` out-of-line!
                    if (tb as usize) < f.blocks.len() && !visited[tb as usize] && !is_deferred[tb as usize] {
                        deferred_arms.push(tb);
                    }
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                } else {
                    if (eb as usize) < f.blocks.len() && !is_deferred[eb as usize] { stack.push(eb); }
                    if (tb as usize) < f.blocks.len() && !is_deferred[tb as usize] { stack.push(tb); }
                }
            }
            MirTerm::Return(_) | MirTerm::Trap(_) => {}
        }
    }

    // Count exact scalar VReg uses so we can fuse non-CMOV trailing `Binary(t); Copy(x, t)` in-place!
    let mut vreg_uses_all = vec![0u32; f.vreg_types.len()];
    for b in &f.blocks {
        for inst in &b.insts {
            for_each_use(inst, |u| {
                if (u as usize) < vreg_uses_all.len() { vreg_uses_all[u as usize] += 1; }
            });
        }
        match b.term {
            MirTerm::Branch { cond, .. } if (cond as usize) < vreg_uses_all.len() => vreg_uses_all[cond as usize] += 1,
            MirTerm::Return(Some(r)) if (r as usize) < vreg_uses_all.len() => vreg_uses_all[r as usize] += 1,
            _ => {}
        }
    }

    let mut last_recorded_line: Option<(u32, u32)> = None;
    let mut record_line = |asm: &mut X86Asm, sp: Span| {
        if sp.line > 0 && last_recorded_line != Some((sp.file_id, sp.line)) {
            let ll = asm.new_label();
            asm.bind_label(ll);
            line_labels.push((ll, sp.file_id, sp.line));
            last_recorded_line = Some((sp.file_id, sp.line));
        }
    };
    if f.span.line > 0 {
        record_line(asm, f.span);
    }

    for (ord_idx, &bid) in block_order.iter().enumerate() {
        let bi = bid as usize;
        let blk = &f.blocks[bi];
        let next_bid = block_order.get(ord_idx + 1).copied();
        let is_rotated_body = inv_by_preheader
            .values()
            .any(|info| info.body_bb == bid && rotated_loops.contains_key(&info._preheader));
        let is_out_of_line_rot_arm = !rotated_first_arms.contains(&bid)
            && !is_rotated_body
            && !rotated_latches.contains(&bid)
            && matches!(blk.term, MirTerm::Goto(t) if rotated_latches.contains(&thread_target(t)))
            && ord_idx > 0
            && !matches!(f.blocks[block_order[ord_idx - 1] as usize].term, MirTerm::Branch { .. });
        if rotated_body_align.contains(&bid)
            || is_rotated_body
            || is_out_of_line_rot_arm
            || (!rotated_loops.values().any(|&(_, l)| l == bid)
                && inv_by_preheader.values().any(|info| info.body_bb == bid && !rotated_loops.contains_key(&info._preheader)))
        {
            asm.align16_anchor();
        }
        asm.bind_label(bb_labels[bi]);

        if let Some(vinfo) = vec_loop_headers.get(&bid) {
            emit_vectorized_f32_loop(asm, f, &layout, vinfo, cpu, &bb_labels)?;
            used_avx = true;
            vectorized_loops += 1;
            continue;
        }

        if let Some(cinfo) = crc_loop_headers.get(&bid) {
            emit_crc_fast_loop_wrapper(asm, &layout, cinfo, features, &bb_labels);
            if features.avx512 && features.vpclmul {
                used_avx = true;
            }
            continue;
        }

        // Check if this block ends with a fused pure total CMOV diamond chain!
        let mut zbf = X86Zbf::default();
        if let Some(chain) = cmov_chains.get(&bid) {
            for inst in &blk.insts[..chain.prefix_len] {
                lower_inst(asm, inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
            }
            emit_branchless_cmov_chain(asm, &layout, chain);
            let m = thread_target(chain.merge_bb);
            if next_bid != Some(m) {
                asm.jmp(bb_labels[m as usize]);
            }
            continue;
        }

        // Inverted bottom-tested loop preheader (63a Cycle 3 #4 & #5 + Wave-27 `while`/`..=`!)
        if let Some(inv) = inv_by_preheader.get(&bid) {
            for inst in &blk.insts {
                lower_inst(asm, inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
            }
            if let Some(consts) = hoisted_at_bb.get(&bid) {
                for &(r, val) in consts {
                    asm.mov_ri64(r, val);
                }
            }
            let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
            let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
            asm.cmp_rr(iv_r, end_r);
            asm.jcc(if inv.is_le { Cond::A } else { Cond::Ae }, bb_labels[inv.exit_bb as usize]);
            if next_bid != Some(inv.body_bb) {
                asm.jmp(bb_labels[inv.body_bb as usize]);
            }
            continue;
        }

        // Inverted loop latch (supports BOTH fall-through rotated latch AND bottom-tested latch, step=1 or invariant step!)
        if let Some(inv) = inv_by_latch.get(&bid) {
            let lim = blk.insts.len().saturating_sub(inv.strip_tail_insts);
            for inst in &blk.insts[..lim] {
                lower_inst(asm, inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
            }
            let exit_cond = if inv.is_le { Cond::A } else { Cond::Ae };
            let cont_cond = if inv.is_le { Cond::Be } else { Cond::B };
            let emit_step_cmp = |asm: &mut X86Asm| {
                if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                    match inv.step_vreg {
                        None => asm.add_ri32(iv_reg, 1),
                        Some(sv) => {
                            if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) {
                                asm.add_ri32(iv_reg, imm);
                            } else {
                                let sr = layout.read_gpr(asm, sv, Reg::Rdx);
                                asm.add_rr(iv_reg, sr);
                            }
                        }
                    }
                    let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                    asm.cmp_rr(iv_reg, end_r);
                } else {
                    let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                    match inv.step_vreg {
                        None => asm.add_ri32(iv_r, 1),
                        Some(sv) => {
                            if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) {
                                asm.add_ri32(iv_r, imm);
                            } else {
                                let sr = layout.read_gpr(asm, sv, Reg::Rdx);
                                asm.add_rr(iv_r, sr);
                            }
                        }
                    }
                    layout.write_gpr(asm, inv.iv, iv_r);
                    let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                    asm.cmp_rr(iv_r, end_r);
                }
            };
            if next_bid == Some(inv.body_bb) {
                emit_step_cmp(asm);
                asm.jcc(exit_cond, bb_labels[inv.exit_bb as usize]);
            } else {
                emit_step_cmp(asm);
                asm.jcc(cont_cond, bb_labels[inv.body_bb as usize]);
                let ex = inv.exit_bb;
                if next_bid != Some(ex) {
                    asm.jmp(bb_labels[ex as usize]);
                }
            }
            continue;
        }

        // Check for fused Compare + Branch (`cmp lhs, rhs; jcc`)!
        // v0.9 (#19): Strictly require `vreg_use_counts[dst] == 1` so multi-use comparison flags
        // (e.g. `let flag = n < 5; if flag {} if flag { ... }`) are ALWAYS materialized!
        let mut fused_branch_cmp = None;
        if let MirTerm::Branch { cond, then_bb, else_bb } = blk.term {
            if let Some(MirInst::Binary { dst, op, lhs, rhs, ty, .. }) = blk.insts.last() {
                if *dst == cond
                    && layout.vreg_use_counts.get(*dst as usize).copied().unwrap_or(2) == 1
                    && ty.is_int()
                    && matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                {
                    fused_branch_cmp = Some((*op, *lhs, *rhs, *ty, thread_target(then_bb), thread_target(else_bb)));
                }
            }
        }

        let inst_limit = if fused_branch_cmp.is_some() { blk.insts.len() - 1 } else { blk.insts.len() };
        let is_elided_const = |inst: &MirInst| -> bool {
            if let MirInst::ConstInt { dst, .. } = *inst {
                layout.hoisted_consts[dst as usize]
                    || (layout.const_imm[dst as usize].is_some() && layout.reg_map[dst as usize].is_none())
            } else {
                false
            }
        };
        let mut ii = 0usize;
        while ii < inst_limit {
            if is_elided_const(&blk.insts[ii]) {
                ii += 1;
                continue;
            }
            // Collect up to 5 next non-elided instruction indices for clean multi-op peepholes!
            let mut next_ops_idx = [0usize; 5];
            let mut n_non = 0usize;
            let mut scan = ii;
            while scan < inst_limit && n_non < 5 {
                if !is_elided_const(&blk.insts[scan]) {
                    next_ops_idx[n_non] = scan;
                    n_non += 1;
                }
                scan += 1;
            }
            // Peephole B (5-op shift-xor-mix): `t1 = x << c1; t2 = x >> c2; t3 = t1 ^ t2; t4 = t3 ^ v; x = t4`
            // Emits `mov rax, x; shl rax, c1; shr x, c2; xor x, v; xor x, rax` (0 extra regs, 5 insns!)
            if opt != OptLevel::O0 && n_non >= 5 {
                if let (
                    MirInst::Binary { dst: t1, op: op1 @ (BinOp::Shl | BinOp::Shr), lhs: x1, rhs: c1, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t2, op: op2 @ (BinOp::Shl | BinOp::Shr), lhs: x2, rhs: c2, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t3, op: BinOp::BitXor, lhs: a3, rhs: b3, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t4, op: BinOp::BitXor, lhs: a4, rhs: b4, ty: PrimType::U64, .. },
                    MirInst::Copy { dst: x_dst, src: s4, .. },
                ) = (
                    &blk.insts[next_ops_idx[0]],
                    &blk.insts[next_ops_idx[1]],
                    &blk.insts[next_ops_idx[2]],
                    &blk.insts[next_ops_idx[3]],
                    &blk.insts[next_ops_idx[4]],
                ) {
                    let xor1_match = (*a3 == *t1 && *b3 == *t2) || (*a3 == *t2 && *b3 == *t1);
                    let other_v = if *a4 == *t3 { Some(*b4) } else if *b4 == *t3 { Some(*a4) } else { None };
                    if *x1 == *x_dst
                        && *x2 == *x_dst
                        && *s4 == *t4
                        && xor1_match
                        && other_v.is_some_and(|ov| ov != *x_dst)
                        && vreg_uses_all[*t1 as usize] == 1
                        && vreg_uses_all[*t2 as usize] == 1
                        && vreg_uses_all[*t3 as usize] == 1
                        && vreg_uses_all[*t4 as usize] == 1
                    {
                        if let (Some(sh1), Some(sh2), Some(xr), Some(ov)) = (
                            layout.const_imm[*c1 as usize],
                            layout.const_imm[*c2 as usize],
                            layout.reg_map[*x_dst as usize],
                            other_v,
                        ) {
                            let vr = layout.read_gpr(asm, ov, Reg::Rcx);
                            if vr != xr {
                                asm.mov_rr(Reg::Rax, xr);
                                asm.shift_imm(if *op1 == BinOp::Shl { 4 } else { 5 }, Reg::Rax, (sh1 & 63) as u8, true);
                                asm.shift_imm(if *op2 == BinOp::Shl { 4 } else { 5 }, xr, (sh2 & 63) as u8, true);
                                asm.xor_rr(xr, vr);
                                asm.xor_rr(xr, Reg::Rax);
                                ii = next_ops_idx[4] + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            // Peephole A (2-op dead-operand in-place chain): `t = a *% b; t2 = x ^ t; x = t2` when `a` is dead in this block!
            if opt != OptLevel::O0 && n_non >= 3 {
                if let (
                    MirInst::Binary { dst: t1, op: op1 @ (BinOp::Mul | BinOp::MulWrap | BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap | BinOp::BitXor), lhs: a1, rhs: b1, ty: PrimType::U64, .. },
                    MirInst::Binary { dst: t2, op: op2 @ (BinOp::Add | BinOp::AddWrap | BinOp::BitXor | BinOp::BitOr | BinOp::BitAnd), lhs: a2, rhs: b2, ty: PrimType::U64, .. },
                    MirInst::Copy { dst: x_dst, src: s2, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]], &blk.insts[next_ops_idx[2]])
                {
                    let uses_x_t1 = (*a2 == *x_dst && *b2 == *t1) || (*b2 == *x_dst && *a2 == *t1);
                    if *s2 == *t2
                        && uses_x_t1
                        && *a1 != *x_dst
                        && *a1 != *b1
                        && vreg_uses_all[*t1 as usize] == 1
                        && vreg_uses_all[*t2 as usize] == 1
                        && !layout.no_coalesce.contains(a1)
                        && !layout.hoisted_consts[*a1 as usize]
                        && !live_out.get(bi).and_then(|v| v.get((*a1 as usize) >> 6)).map(|&w| (w & (1u64 << ((*a1 as usize) & 63))) != 0).unwrap_or(true)
                    {
                        let mut a1_used_later = false;
                        for rest in &blk.insts[next_ops_idx[2] + 1..] {
                            for_each_use(rest, |u| if u == *a1 { a1_used_later = true; });
                        }
                        if let MirTerm::Branch { cond, .. } = blk.term { if cond == *a1 { a1_used_later = true; } }
                        if let MirTerm::Return(Some(r)) = blk.term { if r == *a1 { a1_used_later = true; } }
                        if !a1_used_later {
                            if let (Some(ar), Some(xr)) = (layout.reg_map[*a1 as usize], layout.reg_map[*x_dst as usize]) {
                                let br = layout.read_gpr(asm, *b1, Reg::Rcx);
                                if ar != xr && ar != br {
                                    match op1 {
                                        BinOp::Mul | BinOp::MulWrap => asm.imul_rr(ar, br, true),
                                        BinOp::Add | BinOp::AddWrap => asm.add_rr(ar, br),
                                        BinOp::Sub | BinOp::SubWrap => asm.sub_rr(ar, br),
                                        BinOp::BitXor => asm.xor_rr(ar, br),
                                        _ => unreachable!(),
                                    }
                                    match op2 {
                                        BinOp::Add | BinOp::AddWrap => asm.add_rr(xr, ar),
                                        BinOp::BitXor => asm.xor_rr(xr, ar),
                                        BinOp::BitOr => asm.or_rr(xr, ar),
                                        BinOp::BitAnd => asm.and_rr(xr, ar),
                                        _ => unreachable!(),
                                    }
                                    ii = next_ops_idx[2] + 1;
                                    zbf.clear_all();
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            // Wave-27 (`X86-027` P0-4): 3-op Fused EVEX 1-uop memory broadcast `vbroadcastss/sd zmm, [base + idx*scale + disp]`
            if opt != OptLevel::O0 && cpu == CpuTarget::Avx512 && n_non >= 3 {
                if let (
                    MirInst::Binary { dst: idx_v, op: BinOp::Add | BinOp::AddWrap, lhs, rhs, ty: PrimType::U64, .. },
                    MirInst::Load { dst: sc_v, base, index, elem: elem @ (PrimType::F32 | PrimType::F64), col, bounds: BoundsProof::StaticProven, span, .. },
                    MirInst::SimdBroadcast { dst: vec_v, scalar, ty: sty },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]], &blk.insts[next_ops_idx[2]]) {
                    if *index == *idx_v
                        && *scalar == *sc_v
                        && sty.elem == *elem
                        && sty.total_bytes() == 64
                        && vreg_uses_all[*idx_v as usize] == 1
                        && vreg_uses_all[*sc_v as usize] == 1
                    {
                        let eb = elem.byte_size() as u64;
                        let base_c = if let Some(c) = layout.const_imm[*rhs as usize] {
                            Some((*lhs, c))
                        } else if let Some(c) = layout.const_imm[*lhs as usize] {
                            Some((*rhs, c))
                        } else { None };
                        if let Some((b_idx, c_val)) = base_c {
                            if let Some(disp) = c_val.checked_mul(eb).filter(|&d| d <= i32::MAX as u64) {
                                record_line(asm, *span);
                                used_avx = true;
                                let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                                let ireg = layout.read_gpr(asm, b_idx, Reg::Rcx);
                                let target = layout.xmm_map[*vec_v as usize].unwrap_or(0);
                                if *elem == PrimType::F64 {
                                    asm.vbroadcastsd_mem_sib_zmm(target, breg, ireg, disp as i32);
                                } else {
                                    asm.vbroadcastss_mem_sib_zmm(target, breg, ireg, disp as i32);
                                }
                                if layout.xmm_map[*vec_v as usize].is_none() {
                                    layout.write_vec(asm, *vec_v, true, target);
                                }
                                ii = next_ops_idx[2] + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            // Wave-27 (`X86-027` P0-4 & P0-5): 2-op BMI1 `andn`, Fused EVEX `vbroadcastss/sd zmm, [mem]`, and SIB+disp32 folding!
            if opt != OptLevel::O0 && n_non >= 2 {
                // 1) BMI1 `andn`: `t = ~a; d = t & b` OR `t = a ^ 0xFFFF_FFFF; d = t & b` (every AVX2/x86-64-v3 CPU has BMI1!)
                if features.avx2 && !features.dispatch {
                    let andn_match: Option<(VReg, VReg, VReg, PrimType)> = match (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                        (
                            MirInst::Unary { dst: t, op: UnaryOp::BitNot, src: a, ty, .. },
                            MirInst::Binary { dst: d, op: BinOp::BitAnd, lhs, rhs, ty: ty2, .. },
                        ) if ty == ty2
                            && matches!(ty, PrimType::U32 | PrimType::I32 | PrimType::U64 | PrimType::I64)
                            && vreg_uses_all[*t as usize] == 1 =>
                        {
                            if *lhs == *t { Some((*d, *a, *rhs, *ty)) }
                            else if *rhs == *t { Some((*d, *a, *lhs, *ty)) }
                            else { None }
                        }
                        (
                            MirInst::Binary { dst: t, op: BinOp::BitXor, lhs: x1, rhs: x2, ty: PrimType::U32, .. },
                            MirInst::Binary { dst: d, op: BinOp::BitAnd, lhs, rhs, ty: PrimType::U32, .. },
                        ) if vreg_uses_all[*t as usize] == 1 => {
                            let inv_a = if layout.const_imm[*x2 as usize] == Some(0xFFFF_FFFF) { Some(*x1) }
                                else if layout.const_imm[*x1 as usize] == Some(0xFFFF_FFFF) { Some(*x2) }
                                else { None };
                            inv_a.and_then(|a| {
                                if *lhs == *t { Some((*d, a, *rhs, PrimType::U32)) }
                                else if *rhs == *t { Some((*d, a, *lhs, PrimType::U32)) }
                                else { None }
                            })
                        }
                        _ => None,
                    };
                    if let Some((d, a, b, ty)) = andn_match {
                        let w64 = matches!(ty, PrimType::U64 | PrimType::I64);
                        let ar = layout.read_gpr(asm, a, Reg::Rax);
                        let br = layout.read_gpr(asm, b, Reg::Rcx);
                        let dreg_opt = layout.reg_map[d as usize];
                        let target = dreg_opt.unwrap_or(Reg::Rax);
                        asm.andn_rr(target, ar, br, w64);
                        if dreg_opt.is_none() {
                            layout.write_gpr(asm, d, target);
                        } else if ty == PrimType::U32 {
                            zbf.mark_u32(target);
                        } else {
                            zbf.clear_reg(target);
                        }
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                // 2) 2-op Fused EVEX 1-uop memory broadcast `vbroadcastss/sd zmm, [mem]`
                if cpu == CpuTarget::Avx512 {
                    if let (
                        MirInst::Load { dst: sc_v, base, index, elem: elem @ (PrimType::F32 | PrimType::F64), col, bounds: BoundsProof::StaticProven, span, .. },
                        MirInst::SimdBroadcast { dst: vec_v, scalar, ty: sty },
                    ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                        if *scalar == *sc_v && sty.elem == *elem && sty.total_bytes() == 64 && vreg_uses_all[*sc_v as usize] == 1 {
                            record_line(asm, *span);
                            used_avx = true;
                            let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                            let target = layout.xmm_map[*vec_v as usize].unwrap_or(0);
                            let eb = elem.byte_size() as u64;
                            if let Some(disp) = layout.const_imm[*index as usize].and_then(|iv| iv.checked_mul(eb)).filter(|&d| d <= i32::MAX as u64) {
                                if *elem == PrimType::F64 {
                                    asm.vbroadcastsd_mem_disp_zmm(target, breg, disp as i32);
                                } else {
                                    asm.vbroadcastss_mem_disp_zmm(target, breg, disp as i32);
                                }
                            } else {
                                let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
                                if *elem == PrimType::F64 {
                                    asm.vbroadcastsd_mem_sib_zmm(target, breg, ireg, 0);
                                } else {
                                    asm.vbroadcastss_mem_sib_zmm(target, breg, ireg, 0);
                                }
                            }
                            if layout.xmm_map[*vec_v as usize].is_none() {
                                layout.write_vec(asm, *vec_v, true, target);
                            }
                            ii = next_ops_idx[1] + 1;
                            continue;
                        }
                    }
                }
                // 3) 2-op Scaled SIB + disp32 folding on StaticProven Load / Store / SimdLoad / SimdStore!
                if let MirInst::Binary { dst: idx_v, op: BinOp::Add | BinOp::AddWrap, lhs, rhs, ty: PrimType::U64, .. } = &blk.insts[next_ops_idx[0]] {
                    if vreg_uses_all[*idx_v as usize] == 1 {
                        let base_c = if let Some(c) = layout.const_imm[*rhs as usize] {
                            Some((*lhs, c))
                        } else if let Some(c) = layout.const_imm[*lhs as usize] {
                            Some((*rhs, c))
                        } else { None };
                        if let Some((b_idx, c_val)) = base_c {
                            match &blk.insts[next_ops_idx[1]] {
                                MirInst::SimdLoad { dst, base, index, col, ty, bounds: BoundsProof::StaticProven, align, span, .. }
                                    if *index == *idx_v =>
                                {
                                    let eb = ty.elem.byte_size() as u64;
                                    if let Some(disp) = c_val.checked_mul(eb).filter(|&d| d <= i32::MAX as u64) {
                                        if let Ok(use_zmm) = simd_use_zmm(cpu, features, *ty, "SimdLoad") {
                                            record_line(asm, *span);
                                            used_avx = true;
                                            let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                                            let ireg = layout.read_gpr(asm, b_idx, Reg::Rcx);
                                            let target = layout.xmm_map[*dst as usize].unwrap_or(0);
                                            let scale = eb as u8;
                                            if use_zmm {
                                                asm.vmov_load_sib_scale_zmm(target, breg, ireg, scale, disp as i32, *align == AlignProof::Aligned64, 0, false)?;
                                            } else {
                                                asm.vmov_load_sib_scale_ymm(target, breg, ireg, scale, disp as i32)?;
                                            }
                                            if layout.xmm_map[*dst as usize].is_none() {
                                                layout.write_vec(asm, *dst, use_zmm, target);
                                            }
                                            ii = next_ops_idx[1] + 1;
                                            continue;
                                        }
                                    }
                                }
                                MirInst::SimdStore { base, index, val, col, ty, bounds: BoundsProof::StaticProven, align, span, .. }
                                    if *index == *idx_v =>
                                {
                                    let eb = ty.elem.byte_size() as u64;
                                    if let Some(disp) = c_val.checked_mul(eb).filter(|&d| d <= i32::MAX as u64) {
                                        if let Ok(use_zmm) = simd_use_zmm(cpu, features, *ty, "SimdStore") {
                                            record_line(asm, *span);
                                            used_avx = true;
                                            let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                                            let ireg = layout.read_gpr(asm, b_idx, Reg::Rcx);
                                            let rv = layout.read_vec(asm, *val, use_zmm, 0);
                                            let scale = eb as u8;
                                            if use_zmm {
                                                asm.vmov_store_sib_scale_zmm(breg, ireg, scale, disp as i32, rv, *align == AlignProof::Aligned64, 0)?;
                                            } else {
                                                asm.vmov_store_sib_scale_ymm(breg, ireg, scale, disp as i32, rv)?;
                                            }
                                            ii = next_ops_idx[1] + 1;
                                            continue;
                                        }
                                    }
                                }
                                MirInst::Load { dst, base, index, elem, col, bounds: BoundsProof::StaticProven, span, .. }
                                    if *index == *idx_v =>
                                {
                                    let eb = elem.byte_size() as usize;
                                    if let Some(disp) = c_val.checked_mul(eb as u64).filter(|&d| d <= i32::MAX as u64) {
                                        record_line(asm, *span);
                                        let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                                        let ireg = layout.read_gpr(asm, b_idx, Reg::Rcx);
                                        let d32 = disp as i32;
                                        if *elem == PrimType::F32 {
                                            if let Some(x) = layout.xmm_map[*dst as usize] {
                                                asm.movss_load_sib_disp(x, breg, ireg, d32);
                                            } else {
                                                asm.mov_load_sib_disp(Reg::Rdx, breg, ireg, 4, d32, 4);
                                                layout.write_gpr(asm, *dst, Reg::Rdx);
                                            }
                                        } else if *elem == PrimType::F64 {
                                            if let Some(x) = layout.xmm_map[*dst as usize] {
                                                asm.movsd_load_sib_disp(x, breg, ireg, d32);
                                            } else {
                                                asm.mov_load_sib_disp(Reg::Rdx, breg, ireg, 8, d32, 8);
                                                layout.write_gpr(asm, *dst, Reg::Rdx);
                                            }
                                        } else {
                                            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                                            asm.mov_load_sib_disp(target, breg, ireg, eb as u8, d32, eb);
                                            if layout.reg_map[*dst as usize].is_none() {
                                                layout.write_gpr(asm, *dst, target);
                                            } else if *elem == PrimType::U8 {
                                                zbf.mark_u8(target);
                                            } else if *elem == PrimType::U32 {
                                                zbf.mark_u32(target);
                                            } else {
                                                zbf.clear_reg(target);
                                            }
                                        }
                                        ii = next_ops_idx[1] + 1;
                                        continue;
                                    }
                                }
                                MirInst::Store { base, index, val, elem, col, bounds: BoundsProof::StaticProven, span, .. }
                                    if *index == *idx_v =>
                                {
                                    let eb = elem.byte_size() as usize;
                                    if let Some(disp) = c_val.checked_mul(eb as u64).filter(|&d| d <= i32::MAX as u64) {
                                        record_line(asm, *span);
                                        let breg = load_base_ptr(asm, &layout, *base, *col, Reg::Rax);
                                        let ireg = layout.read_gpr(asm, b_idx, Reg::Rcx);
                                        let d32 = disp as i32;
                                        if *elem == PrimType::F32 {
                                            if let Some(x) = layout.xmm_map[*val as usize] {
                                                asm.movss_store_sib_disp(breg, ireg, d32, x);
                                                ii = next_ops_idx[1] + 1;
                                                continue;
                                            }
                                        } else if *elem == PrimType::F64 {
                                            if let Some(x) = layout.xmm_map[*val as usize] {
                                                asm.movsd_store_sib_disp(breg, ireg, d32, x);
                                                ii = next_ops_idx[1] + 1;
                                                continue;
                                            }
                                        }
                                        let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                                        asm.mov_store_sib_disp(breg, ireg, eb as u8, d32, vreg, eb);
                                        ii = next_ops_idx[1] + 1;
                                        continue;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
            // In-place `Binary(dst=t); Copy(dst=x, src=t)` & SIMD accumulator-copy peepholes for non-CMOV blocks
            if n_non >= 2 {
                if let (
                    MirInst::Binary { dst: t, op, lhs, rhs, ty, no_overflow_proven, span },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && ty.is_int()
                        && vreg_uses_all[*t as usize] == 1
                        && matches!(f.vreg_types[*x as usize], MirType::Prim(_))
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let is_comm = matches!(op, BinOp::Add | BinOp::AddWrap | BinOp::Mul | BinOp::MulWrap | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor);
                        let (fl, fr) = if *rhs == *x && is_comm { (*rhs, *lhs) } else { (*lhs, *rhs) };
                        if fr != *x {
                            record_line(asm, *span);
                            let fused_inst = MirInst::Binary {
                                dst: *x, op: *op, lhs: fl, rhs: fr, ty: *ty,
                                no_overflow_proven: *no_overflow_proven,
                                span: *span,
                            };
                            lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                            ii = next_ops_idx[1] + 1;
                            continue;
                        }
                    }
                }
                if let (
                    MirInst::SimdFma { dst: t, a, b, c, ty },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::SimdFma { dst: *x, a: *a, b: *b, c: *c, ty: *ty };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                if let (
                    MirInst::SimdBin { dst: t, op, lhs, rhs, ty },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && !matches!(op, SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq | SimdOp::CmpGt | SimdOp::CmpGe | SimdOp::CmpNe)
                        && vreg_uses_all[*t as usize] == 1
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::SimdBin { dst: *x, op: *op, lhs: *lhs, rhs: *rhs, ty: *ty };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                if let (
                    MirInst::SimdLoad { dst: t, base, index, col, ty, bounds, align, alias, span },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        record_line(asm, *span);
                        let fused_inst = MirInst::SimdLoad {
                            dst: *x, base: *base, index: *index, col: *col, ty: *ty,
                            bounds: *bounds, align: *align, alias: *alias, span: *span,
                        };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                if let (
                    MirInst::SimdBroadcast { dst: t, scalar, ty },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::SimdBroadcast { dst: *x, scalar: *scalar, ty: *ty };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                if let (
                    MirInst::SimdUnary { dst: t, op, src: u_src, ty },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::SimdUnary { dst: *x, op: *op, src: *u_src, ty: *ty };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
                if let (
                    MirInst::BitRot { dst: t, val, count, is_left, is_u64 },
                    MirInst::Copy { dst: x, src, .. },
                ) = (&blk.insts[next_ops_idx[0]], &blk.insts[next_ops_idx[1]]) {
                    if *src == *t
                        && *t != *x
                        && vreg_uses_all[*t as usize] == 1
                        && matches!(f.vreg_types[*x as usize], MirType::Prim(_))
                        && f.vreg_types[*t as usize] == f.vreg_types[*x as usize]
                    {
                        let fused_inst = MirInst::BitRot {
                            dst: *x, val: *val, count: *count, is_left: *is_left, is_u64: *is_u64,
                        };
                        lower_inst(asm, &fused_inst, f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
                        ii = next_ops_idx[1] + 1;
                        continue;
                    }
                }
            }
            if let Some(sp) = inst_source_span(&blk.insts[ii]) {
                record_line(asm, sp);
            }
            lower_inst(asm, &blk.insts[ii], f, module, fn_map, &layout, fn_labels, crypto_ro, cpu, features, &mut used_avx, &mut zbf)?;
            ii += 1;
        }
        // Emit LICM constants hoisted into a non-inverted preheader
        if let Some(consts) = hoisted_at_bb.get(&bid) {
            for &(r, val) in consts {
                asm.mov_ri64(r, val);
            }
        }

        if let Some((op, lhs, rhs, ty, then_bb, else_bb)) = fused_branch_cmp {
            let lreg = layout.read_gpr(asm, lhs, Reg::Rax);
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            if let Some(imm) = layout.safe_imm32(rhs, ty) {
                if imm == 0 && matches!(op, BinOp::Eq | BinOp::Ne) {
                    if w64 { asm.test_rr(lreg, lreg); } else { asm.test_rr32(lreg, lreg); }
                } else {
                    asm.cmp_ri32_w(lreg, imm, w64);
                }
            } else {
                let rreg = layout.read_gpr(asm, rhs, Reg::Rcx);
                if w64 { asm.cmp_rr(lreg, rreg); } else { asm.cmp_rr32(lreg, rreg); }
            }
            let (cond, inv_cond) = match (op, ty.is_signed()) {
                (BinOp::Eq, _) => (Cond::E, Cond::Ne),
                (BinOp::Ne, _) => (Cond::Ne, Cond::E),
                (BinOp::Lt, true) => (Cond::L, Cond::Ge),
                (BinOp::Le, true) => (Cond::Le, Cond::G),
                (BinOp::Gt, true) => (Cond::G, Cond::Le),
                (BinOp::Ge, true) => (Cond::Ge, Cond::L),
                (BinOp::Lt, false) => (Cond::B, Cond::Ae),
                (BinOp::Le, false) => (Cond::Be, Cond::A),
                (BinOp::Gt, false) => (Cond::A, Cond::Be),
                (BinOp::Ge, false) => (Cond::Ae, Cond::B),
                _ => (Cond::E, Cond::Ne),
            };
            if next_bid == Some(else_bb) {
                asm.jcc(cond, bb_labels[then_bb as usize]);
            } else {
                asm.jcc(inv_cond, bb_labels[else_bb as usize]);
                if next_bid != Some(then_bb) {
                    asm.jmp(bb_labels[then_bb as usize]);
                }
            }
            continue;
        }

        match &blk.term {
            MirTerm::Goto(target) => {
                let t = thread_target(*target);
                if next_bid == Some(t) {
                    // Fall straight through (e.g. rotated `first_arm` -> `latch` -> `body_bb`!)
                } else if rotated_latches.contains(&t) && ord_idx > 0 && block_order.get(ord_idx - 1).map(|&p| {
                    matches!(f.blocks[p as usize].term, MirTerm::Branch { .. })
                }).unwrap_or(false) {
                    // Fallthrough arm immediately after dispatch chain: inline backedge `jb/jbe body_bb` (1 taken branch!)
                    let inv = &inv_by_latch[&t];
                    let cont_cond = if inv.is_le { Cond::Be } else { Cond::B };
                    if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                        match inv.step_vreg {
                            None => asm.add_ri32(iv_reg, 1),
                            Some(sv) => {
                                if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) { asm.add_ri32(iv_reg, imm); }
                                else { let sr = layout.read_gpr(asm, sv, Reg::Rdx); asm.add_rr(iv_reg, sr); }
                            }
                        }
                        let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                        asm.cmp_rr(iv_reg, end_r);
                        asm.jcc(cont_cond, bb_labels[inv.body_bb as usize]);
                    } else {
                        let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                        match inv.step_vreg {
                            None => asm.add_ri32(iv_r, 1),
                            Some(sv) => {
                                if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) { asm.add_ri32(iv_r, imm); }
                                else { let sr = layout.read_gpr(asm, sv, Reg::Rdx); asm.add_rr(iv_r, sr); }
                            }
                        }
                        layout.write_gpr(asm, inv.iv, iv_r);
                        let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                        asm.cmp_rr(iv_r, end_r);
                        asm.jcc(cont_cond, bb_labels[inv.body_bb as usize]);
                    }
                    if next_bid != Some(inv.exit_bb) {
                        asm.jmp(bb_labels[inv.exit_bb as usize]);
                    }
                } else if rotated_latches.contains(&t) {
                    // Out-of-line arm jumps via compact 2-byte `jmp latch` (falls straight into `body_bb`!)
                    asm.jmp(bb_labels[t as usize]);
                } else {
                    // Non-rotated inverted loop: tail-duplicate pure empty latch to save 1 taken branch/iter
                    let can_inline_latch = inv_by_latch.get(&t).map(|inv| {
                        f.blocks[t as usize].insts.len() == inv.strip_tail_insts
                    }).unwrap_or(false);
                    if can_inline_latch {
                        let inv = &inv_by_latch[&t];
                        let cont_cond = if inv.is_le { Cond::Be } else { Cond::B };
                        if let Some(iv_reg) = layout.reg_map[inv.iv as usize] {
                            match inv.step_vreg {
                                None => asm.add_ri32(iv_reg, 1),
                                Some(sv) => {
                                    if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) { asm.add_ri32(iv_reg, imm); }
                                    else { let sr = layout.read_gpr(asm, sv, Reg::Rdx); asm.add_rr(iv_reg, sr); }
                                }
                            }
                            let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                            asm.cmp_rr(iv_reg, end_r);
                            asm.jcc(cont_cond, bb_labels[inv.body_bb as usize]);
                        } else {
                            let iv_r = layout.read_gpr(asm, inv.iv, Reg::Rax);
                            match inv.step_vreg {
                                None => asm.add_ri32(iv_r, 1),
                                Some(sv) => {
                                    if let Some(imm) = layout.safe_imm32(sv, PrimType::U64) { asm.add_ri32(iv_r, imm); }
                                    else { let sr = layout.read_gpr(asm, sv, Reg::Rdx); asm.add_rr(iv_r, sr); }
                                }
                            }
                            layout.write_gpr(asm, inv.iv, iv_r);
                            let end_r = layout.read_gpr(asm, inv.end, Reg::Rcx);
                            asm.cmp_rr(iv_r, end_r);
                            asm.jcc(cont_cond, bb_labels[inv.body_bb as usize]);
                        }
                        if next_bid != Some(inv.exit_bb) {
                            asm.jmp(bb_labels[inv.exit_bb as usize]);
                        }
                    } else if next_bid != Some(t) {
                        asm.jmp(bb_labels[t as usize]);
                    }
                }
            }
            MirTerm::Branch { cond, then_bb, else_bb } => {
                if f.vreg_types[*cond as usize] != MirType::Prim(PrimType::Bool) {
                    return Err(format!("F03: Branch condition v{} must be Bool, got {:?}", cond, f.vreg_types[*cond as usize]));
                }
                let creg = layout.read_gpr(asm, *cond, Reg::Rax);
                let tb = thread_target(*then_bb);
                let eb = thread_target(*else_bb);
                asm.test_rr(creg, creg);
                if next_bid == Some(eb) {
                    asm.jcc(Cond::Ne, bb_labels[tb as usize]);
                } else {
                    asm.jcc(Cond::E, bb_labels[eb as usize]);
                    if next_bid != Some(tb) {
                        asm.jmp(bb_labels[tb as usize]);
                    }
                }
            }
            MirTerm::Return(val) => {
                if let Some(rv) = val {
                    match &f.ret_ty {
                        MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                            let is_f64 = f.ret_ty == MirType::Prim(PrimType::F64);
                            let x = layout.read_xmm(asm, *rv, is_f64, 0);
                            if x != 0 {
                                if is_f64 { asm.movsd_rr(0, x); } else { asm.movss_rr(0, x); }
                            }
                        }
                        MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                            if let Some(&loff) = layout.len_slot.get(rv) {
                                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                            }
                        }
                        t if is_agg_ty(t, module) => {
                            if let Some(sret_off) = layout.sret_slot {
                                let bytes = ty_agg_bytes(t, module);
                                asm.mov_load64(Reg::Rcx, Reg::Rbp, sret_off);
                                emit_memcpy_words(asm, Reg::Rcx, 0, Reg::Rbp, layout.slot_off[*rv as usize], bytes);
                                asm.mov_rr(Reg::Rax, Reg::Rcx);
                            }
                        }
                        _ => {
                            let r = layout.read_gpr(asm, *rv, Reg::Rax);
                            asm.mov_rr(Reg::Rax, r);
                        }
                    }
                }
                if next_bid.is_some() {
                    asm.jmp(epilogue_lbl);
                }
            }
            MirTerm::Trap(_) => asm.ud2(),
        }
    }

    asm.bind_label(epilogue_lbl);
    if used_avx { emit_vzeroupper_dispatch_safe(asm, features, Reg::R11); }
    for &r in &layout.used_callee_saved {
        asm.mov_load64(r, Reg::Rbp, cs_slot(r));
    }
    asm.mov_rr(Reg::Rsp, Reg::Rbp);
    asm.pop(Reg::Rbp);
    asm.ret();

    Ok((used_avx, vectorized_loops))
}

fn load_base_ptr(asm: &mut X86Asm, layout: &FnLayout, base: VReg, col: Option<u32>, scratch: Reg) -> Reg {
    if col.is_none() {
        return layout.read_gpr(asm, base, scratch);
    }
    let ptr_arr = layout.read_gpr(asm, base, scratch);
    asm.mov_load64(scratch, ptr_arr, (col.unwrap() as i32) * 8);
    scratch
}

fn simd_use_zmm(cpu: CpuTarget, features: CpuFeatures, st: SimdType, op_name: &str) -> Result<bool, String> {
    match (cpu, features.dispatch, st.total_bytes()) {
        (CpuTarget::Avx512, _, 64) | (_, true, 64) => Ok(true),
        (CpuTarget::Avx512 | CpuTarget::Avx2, _, 32) | (_, true, 32) => Ok(false),
        (CpuTarget::Scalar, false, _) => Err(format!("F17: {} unsupported on Scalar target", op_name)),
        (_, _, b) => Err(format!("F16: {} width {}B unsupported on {:?}", op_name, b, cpu)),
    }
}

/// Wave-26 (`X86-026`): Strictly intra-block allocated-GPR Zero-Extension Folding (`ZBF`).
/// Reset at every basic block start, cleared on any call/syscall/helper/non-zero-extending def,
/// and NEVER marked on `I32` or `extern` returns!
#[derive(Default, Clone, Copy)]
struct X86Zbf {
    u8_clean: u16,
    u32_clean: u16,
}

impl X86Zbf {
    #[inline]
    fn clear_all(&mut self) {
        self.u8_clean = 0;
        self.u32_clean = 0;
    }
    #[inline]
    fn clear_reg(&mut self, r: Reg) {
        let bit = 1u16 << (r as u8);
        self.u8_clean &= !bit;
        self.u32_clean &= !bit;
    }
    #[inline]
    fn mark_u8(&mut self, r: Reg) {
        let bit = 1u16 << (r as u8);
        self.u8_clean |= bit;
        self.u32_clean |= bit;
    }
    #[inline]
    fn mark_u32(&mut self, r: Reg) {
        let bit = 1u16 << (r as u8);
        self.u8_clean &= !bit;
        self.u32_clean |= bit;
    }
    #[inline]
    fn is_u8_clean(&self, r: Reg) -> bool {
        (self.u8_clean & (1u16 << (r as u8))) != 0
    }
    #[inline]
    fn is_u32_clean(&self, r: Reg) -> bool {
        (self.u32_clean & (1u16 << (r as u8))) != 0
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_inst(
    asm: &mut X86Asm,
    inst: &MirInst,
    f: &MirFn,
    module: &MirModule,
    fn_map: &HashMap<&str, &MirFn>,
    layout: &FnLayout,
    fn_labels: &HashMap<String, usize>,
    crypto_ro: CryptoRodata,
    cpu: CpuTarget,
    features: CpuFeatures,
    used_avx: &mut bool,
    zbf: &mut X86Zbf,
) -> Result<(), String> {
    match inst {
        MirInst::Call { .. } | MirInst::OsCall { .. } | MirInst::Atomic { .. }
        | MirInst::MemCopy { .. } | MirInst::Sha256Compress { .. } | MirInst::ChaCha20Xor { .. }
        | MirInst::Poly1305Blocks { .. } | MirInst::Crc32Slice { .. } | MirInst::AeadChaCha20Poly1305 { .. }
        | MirInst::AesEnc { .. } | MirInst::AesEncLast { .. } | MirInst::AesKeyGen { .. }
        | MirInst::VaesEnc4 { .. } | MirInst::GhashMul { .. } => {
            zbf.clear_all();
        }
        other => {
            for_each_mir_def(other, |d| {
                if let Some(r) = layout.reg_map[d as usize] {
                    zbf.clear_reg(r);
                }
            });
        }
    }
    match inst {
        MirInst::ConstInt { dst, val, ty } => {
            if layout.hoisted_consts[*dst as usize] {
                return Ok(()); // LICM-hoisted once in unique loop preheader (63a #4!)
            }
            if layout.const_imm[*dst as usize].is_some() && layout.reg_map[*dst as usize].is_none() {
                return Ok(()); // Materialized inline at use sites!
            }
            if let Some(dreg) = layout.reg_map[*dst as usize] {
                asm.mov_ri64(dreg, *val);
                if *ty == PrimType::U8 && *val <= 0xFF { zbf.mark_u8(dreg); }
                else if *ty == PrimType::U32 && *val <= 0xFFFF_FFFF { zbf.mark_u32(dreg); }
            } else {
                asm.mov_ri64(Reg::Rax, *val);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::ConstFloat { dst, ty, bits } => {
            let is_f64 = *ty == PrimType::F64;
            asm.mov_ri64(Reg::Rax, *bits);
            if let Some(x) = layout.xmm_map[*dst as usize] {
                if is_f64 { asm.movq_x_r(x, Reg::Rax); } else { asm.movd_x_r(x, Reg::Rax); }
            } else {
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::ConstBool { dst, val } => {
            if let Some(dreg) = layout.reg_map[*dst as usize] {
                asm.mov_ri64(dreg, *val as u64);
            } else {
                asm.mov_ri64(Reg::Rax, *val as u64);
                asm.mov_store64(Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rax);
            }
        }
        MirInst::Copy { dst, src, ty } => {
            match ty {
                MirType::Simd(st) => {
                    let use_zmm = simd_use_zmm(cpu, features, *st, "Simd Copy")?;
                    *used_avx = true;
                    let rsrc = layout.read_vec(asm, *src, use_zmm, 0);
                    layout.write_vec(asm, *dst, use_zmm, rsrc);
                }
                MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                    let is_f64 = *ty == MirType::Prim(PrimType::F64);
                    let sx = layout.read_xmm(asm, *src, is_f64, 0);
                    layout.write_xmm(asm, *dst, is_f64, sx);
                }
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                    if let (Some(&sl), Some(&dl)) = (layout.len_slot.get(src), layout.len_slot.get(dst)) {
                        asm.mov_load64(Reg::Rax, Reg::Rbp, sl);
                        asm.mov_store64(Reg::Rbp, dl, Reg::Rax);
                    }
                }
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module);
                    emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rbp, layout.slot_off[*src as usize], bytes);
                }
                _ => {
                    let s = layout.read_gpr(asm, *src, Reg::Rax);
                    layout.write_gpr(asm, *dst, s);
                }
            }
        }
        MirInst::Unary { dst, op, src, ty, .. } => {
            if matches!(ty, PrimType::F32 | PrimType::F64) {
                let is_f64 = *ty == PrimType::F64;
                let sx = layout.read_xmm(asm, *src, is_f64, 0);
                if *op == UnaryOp::Sqrt {
                    let tx = layout.xmm_map[*dst as usize].unwrap_or(0);
                    if is_f64 { asm.sqrtsd(tx, sx); } else { asm.sqrtss(tx, sx); }
                    if layout.xmm_map[*dst as usize].is_none() {
                        layout.write_xmm(asm, *dst, is_f64, tx);
                    }
                    return Ok(());
                }
                if is_f64 {
                    asm.movq_r_x(Reg::Rax, sx);
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                    asm.movq_x_r(0, Reg::Rax);
                } else {
                    asm.movd_r_x(Reg::Rax, sx);
                    asm.mov_ri64(Reg::Rcx, 0x8000_0000);
                    asm.xor_rr(Reg::Rax, Reg::Rcx);
                    asm.movd_x_r(0, Reg::Rax);
                }
                layout.write_xmm(asm, *dst, is_f64, 0);
                return Ok(());
            }
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            let dreg_opt = layout.reg_map[*dst as usize];
            let target = dreg_opt.unwrap_or(Reg::Rax);
            match (op, ty) {
                (UnaryOp::Neg, _) => {
                    if target != s { asm.mov_rr(target, s); }
                    asm.neg_r(target, !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8));
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                (UnaryOp::BitNot, _) => {
                    if target != s { asm.mov_rr(target, s); }
                    asm.not_r(target, !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8));
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                (UnaryOp::Not, _) => {
                    if target != s { asm.mov_rr(target, s); }
                    asm.cmp_ri32(target, 0);
                    asm.setcc(Cond::E, target);
                }
                (UnaryOp::Sqrt, _) => return Err(format!("F06: UnaryOp::Sqrt requires F32/F64, got {:?}", ty)),
            }
            if dreg_opt.is_none() {
                layout.write_gpr(asm, *dst, target);
            } else if *ty == PrimType::U8 || *op == UnaryOp::Not {
                zbf.mark_u8(target);
            } else if *ty == PrimType::U32 {
                zbf.mark_u32(target);
            }
        }
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            if *ty == PrimType::F32 || *ty == PrimType::F64 {
                let is_f64 = *ty == PrimType::F64;
                let lx = layout.read_xmm(asm, *lhs, is_f64, 0);
                let rx = layout.read_xmm(asm, *rhs, is_f64, 1);
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    if is_f64 { asm.ucomisd(lx, rx); } else { asm.ucomiss(lx, rx); }
                    match op {
                        BinOp::Eq => {
                            asm.setcc(Cond::E, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Ne => {
                            asm.setcc(Cond::Ne, Reg::Rax);
                            asm.setcc(Cond::P, Reg::Rcx);
                            asm.or_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Lt => {
                            asm.setcc(Cond::B, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Le => {
                            asm.setcc(Cond::Be, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                        BinOp::Gt => {
                            asm.setcc(Cond::A, Reg::Rax);
                        }
                        _ => {
                            asm.setcc(Cond::Ae, Reg::Rax);
                            asm.setcc(Cond::Np, Reg::Rcx);
                            asm.and_rr(Reg::Rax, Reg::Rcx);
                        }
                    }
                    layout.write_gpr(asm, *dst, Reg::Rax);
                    return Ok(());
                }
                let is_comm_fp = matches!(op, BinOp::Add | BinOp::AddWrap | BinOp::Mul | BinOp::MulWrap);
                let (tx, op_r) = match layout.xmm_map[*dst as usize] {
                    Some(dx) if dx != rx => {
                        if dx != lx {
                            if is_f64 { asm.movsd_rr(dx, lx); } else { asm.movss_rr(dx, lx); }
                        }
                        (dx, rx)
                    }
                    Some(dx) if is_comm_fp => (dx, lx),
                    _ => {
                        if 0 != lx {
                            if is_f64 { asm.movsd_rr(0, lx); } else { asm.movss_rr(0, lx); }
                        }
                        (0, rx)
                    }
                };
                match op {
                    BinOp::Add | BinOp::AddWrap => if is_f64 { asm.addsd(tx, op_r); } else { asm.addss(tx, op_r); },
                    BinOp::Sub | BinOp::SubWrap => if is_f64 { asm.subsd(tx, op_r); } else { asm.subss(tx, op_r); },
                    BinOp::Mul | BinOp::MulWrap => if is_f64 { asm.mulsd(tx, op_r); } else { asm.mulss(tx, op_r); },
                    BinOp::Div => if is_f64 { asm.divsd(tx, op_r); } else { asm.divss(tx, op_r); },
                    _ => return Err(format!("F24: unsupported FP binary op {:?}", op)),
                }
                layout.write_xmm(asm, *dst, is_f64, tx);
                return Ok(());
            }

            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            // Fast register-to-register + immediate ALU path (H2.1)!
            let dreg_opt = layout.reg_map[*dst as usize];
            let lreg = layout.read_gpr(asm, *lhs, Reg::Rax);
            let rimm = layout.safe_imm32(*rhs, *ty);

            // Direct 3-operand immediate multiply: `imul dst, lhs, imm32`!
            if matches!(op, BinOp::Mul | BinOp::MulWrap) {
                if let Some(imm) = rimm {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.imul_rri32(target, lreg, imm, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }
            // Direct immediate shift: `shl/shr dst, imm8`! (R3-5: U8 masked to 7!)
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                if let Some(rv) = layout.const_imm[*rhs as usize] {
                    let sh_mask = if *ty == PrimType::U8 { 7 } else if w64 { 63 } else { 31 };
                    let sh = (rv & sh_mask) as u8;
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    let ext = if *op == BinOp::Shl { 4 } else if ty.is_signed() { 7 } else { 5 };
                    asm.shift_imm(ext, target, sh, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }
            // Direct immediate bitwise AND/OR/XOR (eliminates `mov rcx, imm; and/or/xor r, rcx`!)
            if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) {
                if *op == BinOp::BitAnd && w64 && layout.const_imm[*rhs as usize] == Some(0xFFFF_FFFFu64) {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr32(target, lreg);
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
                if let Some(imm) = rimm {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    if target != lreg { asm.mov_rr(target, lreg); }
                    let ext = match op { BinOp::BitAnd => 4, BinOp::BitOr => 1, _ => 6 };
                    asm.alu_ri_w(ext, target, imm, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }
            // Direct immediate add/sub when `dst == lhs` or into target reg!
            if matches!(op, BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap) {
                if let Some(imm) = rimm {
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    if matches!(op, BinOp::Add | BinOp::AddWrap) {
                        if w64 { asm.add_ri32(target, imm); } else { asm.add_ri32_32(target, imm); }
                    } else if w64 {
                        asm.sub_ri32(target, imm);
                    } else {
                        asm.add_ri32_32(target, imm.wrapping_neg());
                    }
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return Ok(());
                }
            }

            // General GPR-to-GPR path: put lhs in `target` (safe if target != rreg), or swap when commutative & dst == rhs!
            let is_comm_int = matches!(
                op,
                BinOp::Add | BinOp::AddWrap | BinOp::Mul | BinOp::MulWrap | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::And | BinOp::Or
            );
            let rreg_raw = layout.read_gpr(asm, *rhs, Reg::Rcx);
            let (target, rreg) = match dreg_opt {
                Some(d) if d != rreg_raw && !matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr) => {
                    if d != lreg { asm.mov_rr(d, lreg); }
                    (d, rreg_raw)
                }
                Some(d) if d == rreg_raw && is_comm_int => (d, lreg),
                _ => {
                    if Reg::Rax != lreg { asm.mov_rr(Reg::Rax, lreg); }
                    (Reg::Rax, rreg_raw)
                }
            };
            match op {
                BinOp::Add | BinOp::AddWrap => if w64 { asm.add_rr(target, rreg); } else { asm.add_rr32(target, rreg); },
                BinOp::Sub | BinOp::SubWrap => if w64 { asm.sub_rr(target, rreg); } else { asm.sub_rr32(target, rreg); },
                BinOp::Mul | BinOp::MulWrap => asm.imul_rr(target, rreg, w64),
                BinOp::Div => asm.div_r(rreg, ty.is_signed(), w64),
                BinOp::Rem => { asm.div_r(rreg, ty.is_signed(), w64); asm.mov_rr(Reg::Rax, Reg::Rdx); }
                BinOp::BitAnd | BinOp::And => if w64 { asm.and_rr(target, rreg); } else { asm.and_rr32(target, rreg); },
                BinOp::BitOr | BinOp::Or => if w64 { asm.or_rr(target, rreg); } else { asm.or_rr32(target, rreg); },
                BinOp::BitXor => if w64 { asm.xor_rr(target, rreg); } else { asm.xor_rr32(target, rreg); },
                BinOp::Shl => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(4, target, w64);
                }
                BinOp::Shr => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(if ty.is_signed() { 7 } else { 5 }, target, w64);
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    // F24.a: Use width-exact 32-bit vs 64-bit CMP!
                    if w64 { asm.cmp_rr(target, rreg); } else { asm.cmp_rr32(target, rreg); }
                    let cond = match (op, ty.is_signed()) {
                        (BinOp::Eq, _) => Cond::E, (BinOp::Ne, _) => Cond::Ne,
                        (BinOp::Lt, true) => Cond::L, (BinOp::Le, true) => Cond::Le,
                        (BinOp::Gt, true) => Cond::G, (BinOp::Ge, true) => Cond::Ge,
                        (BinOp::Lt, false) => Cond::B, (BinOp::Le, false) => Cond::Be,
                        (BinOp::Gt, false) => Cond::A, (BinOp::Ge, false) => Cond::Ae,
                        _ => unreachable!(),
                    };
                    asm.setcc(cond, target);
                }
            }
            if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
            layout.write_gpr(asm, *dst, target);
            if let Some(dreg) = layout.reg_map[*dst as usize] {
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                    || *ty == PrimType::U8
                {
                    zbf.mark_u8(dreg);
                } else if *ty == PrimType::U32 {
                    zbf.mark_u32(dreg);
                }
            }
        }
        MirInst::Cast { dst, src, from, to, .. } => {
            // R3-5 + P0-4/F03: Validate primitive endpoints AND exact scalar conversion lowering!
            if *from == PrimType::Void || *to == PrimType::Void
                || f.vreg_types[*src as usize] != MirType::Prim(*from)
                || f.vreg_types[*dst as usize] != MirType::Prim(*to)
            {
                return Err(format!("F03: invalid Cast {:?} -> {:?} (src={:?}, dst={:?})", from, to, f.vreg_types[*src as usize], f.vreg_types[*dst as usize]));
            }
            // Wave-26 (`X86-026` ZBF): Elide redundant `mov_rr32`/`and_ri32` when allocated GPR is already proven zero-extended!
            if let Some(sreg) = layout.reg_map[*src as usize] {
                let zbf_u32_ok = *from == PrimType::U32
                    && matches!(to, PrimType::I64 | PrimType::U64 | PrimType::U32)
                    && zbf.is_u32_clean(sreg);
                let zbf_u8_ok = *from == PrimType::U8
                    && matches!(to, PrimType::I64 | PrimType::U64 | PrimType::I32 | PrimType::U32 | PrimType::U8)
                    && zbf.is_u8_clean(sreg);
                if zbf_u32_ok || zbf_u8_ok {
                    if let Some(dreg) = layout.reg_map[*dst as usize] {
                        if dreg != sreg { asm.mov_rr(dreg, sreg); }
                        if zbf_u8_ok { zbf.mark_u8(dreg); } else { zbf.mark_u32(dreg); }
                    } else {
                        layout.write_gpr(asm, *dst, sreg);
                    }
                    return Ok(());
                }
            }
            // Fast-path: Bool -> int directly in destination register (zero Rax bounce!)
            if *from == PrimType::Bool && to.is_int() {
                let s = layout.read_gpr(asm, *src, Reg::Rax);
                let dreg_opt = layout.reg_map[*dst as usize];
                let target = dreg_opt.unwrap_or(Reg::Rax);
                if target != s { asm.mov_rr(target, s); }
                asm.and_ri32(target, 1);
                if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                return Ok(());
            }
            if matches!(from, PrimType::F32 | PrimType::F64) {
                let is_f64 = *from == PrimType::F64;
                let sx = layout.read_xmm(asm, *src, is_f64, 0);
                if is_f64 { asm.movq_r_x(Reg::Rax, sx); } else { asm.movd_r_x(Reg::Rax, sx); }
            } else {
                let s = layout.read_gpr(asm, *src, Reg::Rax);
                asm.mov_rr(Reg::Rax, s);
            }
            match (from, to) {
                (f_ty, t_ty) if f_ty == t_ty && *f_ty != PrimType::Void => {
                    if *t_ty == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t_ty, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (PrimType::F32, PrimType::F64) => {
                    asm.movd_x_r(0, Reg::Rax);
                    asm.cvtss2sd(0, 0);
                    asm.movq_r_x(Reg::Rax, 0);
                }
                (PrimType::F64, PrimType::F32) => {
                    asm.movq_x_r(0, Reg::Rax);
                    asm.cvtsd2ss(0, 0);
                    asm.movd_r_x(Reg::Rax, 0);
                }
                (PrimType::F32, t) if t.is_int() => {
                    asm.movd_x_r(0, Reg::Rax);
                    asm.cvttss2si64(Reg::Rax, 0);
                    if *t == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (PrimType::F64, t) if t.is_int() => {
                    asm.movq_x_r(0, Reg::Rax);
                    asm.cvttsd2si64(Reg::Rax, 0);
                    if *t == PrimType::U8 { asm.and_ri32(Reg::Rax, 0xFF); }
                    else if matches!(t, PrimType::I32 | PrimType::U32) { asm.mov_rr32(Reg::Rax, Reg::Rax); }
                }
                (f_ty, PrimType::F32) if f_ty.is_int() => {
                    match f_ty {
                        PrimType::I32 => asm.movsxd(Reg::Rax, Reg::Rax),
                        PrimType::U32 => asm.mov_rr32(Reg::Rax, Reg::Rax),
                        PrimType::U8 => asm.and_ri32(Reg::Rax, 0xFF),
                        _ => {}
                    }
                    if *f_ty == PrimType::U64 {
                        let big = asm.new_label();
                        let done = asm.new_label();
                        asm.test_rr(Reg::Rax, Reg::Rax);
                        asm.jcc(Cond::L, big);
                        asm.cvtsi2ss64(0, Reg::Rax);
                        asm.jmp(done);
                        asm.bind_label(big);
                        asm.mov_rr(Reg::Rcx, Reg::Rax);
                        asm.shift_imm(5, Reg::Rax, 1, true);
                        asm.and_ri32(Reg::Rcx, 1);
                        asm.or_rr(Reg::Rax, Reg::Rcx);
                        asm.cvtsi2ss64(0, Reg::Rax);
                        asm.addss(0, 0);
                        asm.bind_label(done);
                    } else {
                        asm.cvtsi2ss64(0, Reg::Rax);
                    }
                    asm.movd_r_x(Reg::Rax, 0);
                }
                (f_ty, PrimType::F64) if f_ty.is_int() => {
                    match f_ty {
                        PrimType::I32 => asm.movsxd(Reg::Rax, Reg::Rax),
                        PrimType::U32 => asm.mov_rr32(Reg::Rax, Reg::Rax),
                        PrimType::U8 => asm.and_ri32(Reg::Rax, 0xFF),
                        _ => {}
                    }
                    if *f_ty == PrimType::U64 {
                        let big = asm.new_label();
                        let done = asm.new_label();
                        asm.test_rr(Reg::Rax, Reg::Rax);
                        asm.jcc(Cond::L, big);
                        asm.cvtsi2sd64(0, Reg::Rax);
                        asm.jmp(done);
                        asm.bind_label(big);
                        asm.mov_rr(Reg::Rcx, Reg::Rax);
                        asm.shift_imm(5, Reg::Rax, 1, true);
                        asm.and_ri32(Reg::Rcx, 1);
                        asm.or_rr(Reg::Rax, Reg::Rcx);
                        asm.cvtsi2sd64(0, Reg::Rax);
                        asm.addsd(0, 0);
                        asm.bind_label(done);
                    } else {
                        asm.cvtsi2sd64(0, Reg::Rax);
                    }
                    asm.movq_r_x(Reg::Rax, 0);
                }
                (PrimType::I32, PrimType::I64 | PrimType::U64) => asm.movsxd(Reg::Rax, Reg::Rax),
                (PrimType::U32, PrimType::I64 | PrimType::U64) => asm.mov_rr32(Reg::Rax, Reg::Rax),
                (PrimType::U8, PrimType::I64 | PrimType::U64 | PrimType::I32 | PrimType::U32) => asm.and_ri32(Reg::Rax, 0xFF),
                (PrimType::Bool, t) if t.is_int() => asm.and_ri32(Reg::Rax, 1),
                (f_ty, PrimType::U8) if f_ty.is_int() => asm.and_ri32(Reg::Rax, 0xFF),
                (f_ty, PrimType::U32 | PrimType::I32) if f_ty.is_int() => asm.mov_rr32(Reg::Rax, Reg::Rax),
                (PrimType::I64, PrimType::U64) | (PrimType::U64, PrimType::I64) => {}
                (f_ty, PrimType::Bool) if f_ty.is_int() => {
                    asm.cmp_ri32(Reg::Rax, 0);
                    asm.setcc(Cond::Ne, Reg::Rax);
                }
                _ => return Err(format!("F24: unsupported Cast {:?} -> {:?}", from, to)),
            }
            if matches!(to, PrimType::F32 | PrimType::F64) {
                let is_f64 = *to == PrimType::F64;
                if is_f64 { asm.movq_x_r(0, Reg::Rax); } else { asm.movd_x_r(0, Reg::Rax); }
                layout.write_xmm(asm, *dst, is_f64, 0);
            } else {
                layout.write_gpr(asm, *dst, Reg::Rax);
            }
        }
        MirInst::SliceLen { dst, slice } => {
            let &loff = layout.len_slot.get(slice)
                .ok_or_else(|| format!("F03: SliceLen missing len_slot for vreg {}", slice))?;
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_load64(target, Reg::Rbp, loff);
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Load { dst, base, index, elem, col, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven scalar Load".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: scalar Load index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let eb = elem.byte_size();
            if *bounds == BoundsProof::StaticProven {
                if let Some(iv) = layout.const_imm[*index as usize] {
                    if let Some(disp) = iv.checked_mul(eb as u64).filter(|&d| d <= i32::MAX as u64) {
                        let d32 = disp as i32;
                        if *elem == PrimType::F32 {
                            if let Some(x) = layout.xmm_map[*dst as usize] {
                                asm.movss_load(x, breg, d32);
                            } else {
                                asm.mov_load32(Reg::Rdx, breg, d32);
                                layout.write_gpr(asm, *dst, Reg::Rdx);
                            }
                            return Ok(());
                        } else if *elem == PrimType::F64 {
                            if let Some(x) = layout.xmm_map[*dst as usize] {
                                asm.movsd_load(x, breg, d32);
                            } else {
                                asm.mov_load64(Reg::Rdx, breg, d32);
                                layout.write_gpr(asm, *dst, Reg::Rdx);
                            }
                            return Ok(());
                        }
                        let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                        match eb {
                            1 => asm.movzx_load8_disp(target, breg, d32),
                            2 => asm.movzx_load16_disp(target, breg, d32),
                            4 => asm.mov_load32(target, breg, d32),
                            _ => asm.mov_load64(target, breg, d32),
                        }
                        if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
                        return Ok(());
                    }
                }
            }
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked scalar Load".to_string())?;
                let ok = asm.new_label();
                // v0.10 (P-05): Single-instruction memory-operand bounds check `cmp ireg, [rbp + loff]`!
                asm.cmp_rm64(ireg, Reg::Rbp, loff);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movss_load_sib(x, breg, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, ireg, eb as u8, eb);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movsd_load_sib(x, breg, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, ireg, eb as u8, eb);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                asm.mov_load_sib(target, breg, ireg, eb as u8, eb);
                if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
            }
        }
        MirInst::Store { base, index, val, elem, col, bounds, .. } => {
            // R3-4 (F15) & Turn-4 F03/F06: Reject Unproven scalar Store, missing len_slot, or operand type mismatch!
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven scalar Store".into());
            }
            if f.vreg_types[*val as usize] != MirType::Prim(*elem) {
                return Err(format!("F03/F06: Store value type mismatch (expected {:?}, got {:?})", MirType::Prim(*elem), f.vreg_types[*val as usize]));
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: scalar Store index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let eb = elem.byte_size();
            if *bounds == BoundsProof::StaticProven {
                if let Some(iv) = layout.const_imm[*index as usize] {
                    if let Some(disp) = iv.checked_mul(eb as u64).filter(|&d| d <= i32::MAX as u64) {
                        let d32 = disp as i32;
                        if *elem == PrimType::F32 {
                            if let Some(x) = layout.xmm_map[*val as usize] {
                                asm.movss_store(breg, d32, x);
                                return Ok(());
                            }
                        } else if *elem == PrimType::F64 {
                            if let Some(x) = layout.xmm_map[*val as usize] {
                                asm.movsd_store(breg, d32, x);
                                return Ok(());
                            }
                        }
                        let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                        match eb {
                            1 => asm.mov_store8_disp(breg, d32, vreg),
                            2 => asm.mov_store16_disp(breg, d32, vreg),
                            4 => asm.mov_store32(breg, d32, vreg),
                            _ => asm.mov_store64(breg, d32, vreg),
                        }
                        return Ok(());
                    }
                }
            }
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked scalar Store".to_string())?;
                let ok = asm.new_label();
                // v0.10 (P-05): Single-instruction memory-operand bounds check `cmp ireg, [rbp + loff]`!
                asm.cmp_rm64(ireg, Reg::Rbp, loff);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movss_store_sib(breg, ireg, x);
                    return Ok(());
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movsd_store_sib(breg, ireg, x);
                    return Ok(());
                }
            }
            let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
            asm.mov_store_sib(breg, ireg, eb as u8, vreg, eb);
        }
        MirInst::SimdBroadcast { dst, scalar, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdBroadcast")?;
            if !matches!(ty.elem, PrimType::F32 | PrimType::F64) {
                return Err(format!("F17: unsupported SimdBroadcast ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*scalar as usize] != MirType::Prim(ty.elem) || f.vreg_types[*dst as usize] != MirType::Simd(*ty) {
                return Err(format!("P0-3/F06: SimdBroadcast type mismatch (scalar={:?}, dst={:?}, expected {:?})", f.vreg_types[*scalar as usize], f.vreg_types[*dst as usize], ty));
            }
            if layout.const_imm[*scalar as usize].is_some() {
                return Err(format!("P0-3/F06: SimdBroadcast scalar v{} was elided as integer const_imm", scalar));
            }
            *used_avx = true;
            let is_f64 = ty.elem == PrimType::F64;
            let sx = layout.read_xmm(asm, *scalar, is_f64, 0);
            let target = layout.xmm_map[*dst as usize].unwrap_or(0);
            match (use_zmm, is_f64) {
                (true, false) => asm.vbroadcastss_zmm(target, sx),
                (true, true) => asm.vbroadcastsd_zmm(target, sx),
                (false, false) => asm.vbroadcastss_ymm(target, sx),
                (false, true) => asm.vbroadcastsd_ymm(target, sx),
            }
            if layout.xmm_map[*dst as usize].is_none() {
                layout.write_vec(asm, *dst, use_zmm, target);
            }
        }
        MirInst::SimdLoad { dst, base, index, col, ty, bounds, align, .. } => {
            *used_avx = true;
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SimdLoad".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("P0-3/F06: SimdLoad index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let scale = ty.elem.byte_size() as u8;
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdLoad")?;
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked SimdLoad".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::A, trap); // idx > len => trap
                asm.sub_rr(Reg::Rdx, ireg); // rdx = len - idx >= 0
                asm.cmp_ri32(Reg::Rdx, ty.lanes as i32);
                asm.jcc(Cond::Ae, ok); // len - idx >= lanes => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            let target = layout.xmm_map[*dst as usize].unwrap_or(0);
            if use_zmm {
                asm.vmov_load_sib_scale_zmm(target, breg, ireg, scale, 0, *align == AlignProof::Aligned64, 0, false)?;
            } else {
                asm.vmov_load_sib_scale_ymm(target, breg, ireg, scale, 0)?;
            }
            if layout.xmm_map[*dst as usize].is_none() {
                layout.write_vec(asm, *dst, use_zmm, target);
            }
        }
        MirInst::SimdStore { base, index, val, col, ty, bounds, align, .. } => {
            *used_avx = true;
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SimdStore".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("P0-3/F06: SimdStore index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let scale = ty.elem.byte_size() as u8;
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdStore")?;
            let breg = load_base_ptr(asm, layout, *base, *col, Reg::Rax);
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked SimdStore".to_string())?;
                let ok = asm.new_label();
                let trap = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(ireg, Reg::Rdx);
                asm.jcc(Cond::A, trap);
                asm.sub_rr(Reg::Rdx, ireg);
                asm.cmp_ri32(Reg::Rdx, ty.lanes as i32);
                asm.jcc(Cond::Ae, ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            let rv = layout.read_vec(asm, *val, use_zmm, 0);
            if use_zmm {
                asm.vmov_store_sib_scale_zmm(breg, ireg, scale, 0, rv, *align == AlignProof::Aligned64, 0)?;
            } else {
                asm.vmov_store_sib_scale_ymm(breg, ireg, scale, 0, rv)?;
            }
        }
        MirInst::SimdBin { dst, op, lhs, rhs, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdBin")?;
            if f.vreg_types[*lhs as usize] != MirType::Simd(*ty) || f.vreg_types[*rhs as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdBin operand types must match {:?}, got {:?} and {:?}", ty, f.vreg_types[*lhs as usize], f.vreg_types[*rhs as usize]));
            }
            *used_avx = true;
            let rl = layout.read_vec(asm, *lhs, use_zmm, 0);
            let rr = layout.read_vec(asm, *rhs, use_zmm, 1);
            // v0.11 (#37): Ordered IEEE-754 SIMD compares on BOTH AVX-512 (opmask) & AVX2 (`vcmpps`/`vcmppd` + `vmovmsk*`)!
            if matches!(op, SimdOp::CmpEq | SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpNe | SimdOp::CmpGt | SimdOp::CmpGe) {
                let imm = match op {
                    SimdOp::CmpEq => 0x00,
                    SimdOp::CmpLt => 0x01,
                    SimdOp::CmpLe => 0x02,
                    SimdOp::CmpNe => 0x04,
                    SimdOp::CmpGe => 0x0D,
                    SimdOp::CmpGt => 0x0E,
                    _ => unreachable!(),
                };
                let target_gpr = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                match (use_zmm, ty.elem) {
                    (true, PrimType::F32) => {
                        asm.vcmpps_k_zmm(1, rl, rr, imm);
                        asm.kmovw_rk(target_gpr, 1);
                    }
                    (true, PrimType::F64) => {
                        asm.vcmppd_k_zmm(1, rl, rr, imm);
                        asm.kmovw_rk(target_gpr, 1);
                    }
                    (false, PrimType::F32) => {
                        asm.vcmpps_ymm(2, rl, rr, imm);
                        asm.vmovmskps_ymm(target_gpr, 2);
                    }
                    (false, PrimType::F64) => {
                        asm.vcmppd_ymm(2, rl, rr, imm);
                        asm.vmovmskpd_ymm(target_gpr, 2);
                    }
                    (z, elem) => return Err(format!("F17: unsupported SIMD compare (zmm={}, {:?}, {:?})", z, elem, op)),
                }
                if layout.reg_map[*dst as usize].is_none() {
                    layout.write_gpr(asm, *dst, target_gpr);
                }
                return Ok(());
            }
            let target = layout.xmm_map[*dst as usize].unwrap_or(0);
            if use_zmm {
                match (ty.elem, op) {
                    (PrimType::F32, SimdOp::Add) => asm.vps_bin_zmm(0x58, target, rl, rr),
                    (PrimType::F32, SimdOp::Sub) => asm.vps_bin_zmm(0x5C, target, rl, rr),
                    (PrimType::F32, SimdOp::Mul) => asm.vps_bin_zmm(0x59, target, rl, rr),
                    (PrimType::F32, SimdOp::Div) => asm.vps_bin_zmm(0x5E, target, rl, rr),
                    (PrimType::F32, SimdOp::FastMin) => asm.vps_bin_zmm(0x5D, target, rl, rr),
                    (PrimType::F32, SimdOp::FastMax) => asm.vps_bin_zmm(0x5F, target, rl, rr),
                    (PrimType::F64, SimdOp::Add) => asm.vpd_bin_zmm(0x58, target, rl, rr),
                    (PrimType::F64, SimdOp::Sub) => asm.vpd_bin_zmm(0x5C, target, rl, rr),
                    (PrimType::F64, SimdOp::Mul) => asm.vpd_bin_zmm(0x59, target, rl, rr),
                    (PrimType::F64, SimdOp::Div) => asm.vpd_bin_zmm(0x5E, target, rl, rr),
                    (PrimType::F64, SimdOp::FastMin) => asm.vpd_bin_zmm(0x5D, target, rl, rr),
                    (PrimType::F64, SimdOp::FastMax) => asm.vpd_bin_zmm(0x5F, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Add) => asm.vpi32_bin_zmm(0xFE, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Sub) => asm.vpi32_bin_zmm(0xFA, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Mul) => asm.vpmulld_zmm(target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitAnd) => asm.vpi32_bin_zmm(0xDB, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitOr) => asm.vpi32_bin_zmm(0xEB, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitXor) => asm.vpi32_bin_zmm(0xEF, target, rl, rr),
                    (elem, bad_op) => return Err(format!("F17: unsupported AVX-512 SimdBin ({:?}, {:?})", elem, bad_op)),
                }
            } else {
                match (ty.elem, op) {
                    (PrimType::F32, SimdOp::Add) => asm.vps_bin_ymm(0x58, target, rl, rr),
                    (PrimType::F32, SimdOp::Sub) => asm.vps_bin_ymm(0x5C, target, rl, rr),
                    (PrimType::F32, SimdOp::Mul) => asm.vps_bin_ymm(0x59, target, rl, rr),
                    (PrimType::F32, SimdOp::Div) => asm.vps_bin_ymm(0x5E, target, rl, rr),
                    (PrimType::F32, SimdOp::FastMin) => asm.vps_bin_ymm(0x5D, target, rl, rr),
                    (PrimType::F32, SimdOp::FastMax) => asm.vps_bin_ymm(0x5F, target, rl, rr),
                    (PrimType::F64, SimdOp::Add) => asm.vpd_bin_ymm(0x58, target, rl, rr),
                    (PrimType::F64, SimdOp::Sub) => asm.vpd_bin_ymm(0x5C, target, rl, rr),
                    (PrimType::F64, SimdOp::Mul) => asm.vpd_bin_ymm(0x59, target, rl, rr),
                    (PrimType::F64, SimdOp::Div) => asm.vpd_bin_ymm(0x5E, target, rl, rr),
                    (PrimType::F64, SimdOp::FastMin) => asm.vpd_bin_ymm(0x5D, target, rl, rr),
                    (PrimType::F64, SimdOp::FastMax) => asm.vpd_bin_ymm(0x5F, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Add) => asm.vpi32_bin_ymm(0xFE, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Sub) => asm.vpi32_bin_ymm(0xFA, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::Mul) => asm.vpmulld_ymm(target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitAnd) => asm.vpi32_bin_ymm(0xDB, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitOr) => asm.vpi32_bin_ymm(0xEB, target, rl, rr),
                    (PrimType::I32 | PrimType::U32, SimdOp::BitXor) => asm.vpi32_bin_ymm(0xEF, target, rl, rr),
                    (elem, bad_op) => return Err(format!("F17: unsupported AVX2 SimdBin ({:?}, {:?})", elem, bad_op)),
                }
            }
            if layout.xmm_map[*dst as usize].is_none() {
                layout.write_vec(asm, *dst, use_zmm, target);
            }
        }
        MirInst::SimdFma { dst, a, b, c, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdFma")?;
            if !matches!(ty.elem, PrimType::F32 | PrimType::F64) {
                return Err(format!("F17: unsupported SimdFma ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*a as usize] != MirType::Simd(*ty)
                || f.vreg_types[*b as usize] != MirType::Simd(*ty)
                || f.vreg_types[*c as usize] != MirType::Simd(*ty)
            {
                return Err(format!("F06: SimdFma operand types must match {:?}", ty));
            }
            *used_avx = true;
            let ra = layout.read_vec(asm, *a, use_zmm, 1);
            let rb = layout.read_vec(asm, *b, use_zmm, 2);
            let rc = layout.read_vec(asm, *c, use_zmm, 0);
            let dreg_opt = layout.xmm_map[*dst as usize];
            let target = match dreg_opt {
                Some(d) if d != ra && d != rb => d,
                _ => 0,
            };
            if target != rc {
                if use_zmm { asm.vmovaps_rr_zmm(target, rc); } else { asm.vmovaps_rr_ymm(target, rc); }
            }
            match (use_zmm, ty.elem) {
                (true, PrimType::F32) => asm.vfmadd231ps_zmm(target, ra, rb),
                (true, PrimType::F64) => asm.vfmadd231pd_zmm(target, ra, rb),
                (false, PrimType::F32) => asm.vfmadd231ps_ymm(target, ra, rb),
                (false, PrimType::F64) => asm.vfmadd231pd_ymm(target, ra, rb),
                _ => unreachable!(),
            }
            if dreg_opt != Some(target) {
                layout.write_vec(asm, *dst, use_zmm, target);
            }
        }
        MirInst::SimdUnary { dst, op: SimdOp::Sqrt, src, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdUnary")?;
            if !matches!(ty.elem, PrimType::F32 | PrimType::F64) {
                return Err(format!("F17: unsupported SimdUnary ({:?}, {:?})", cpu, ty));
            }
            if f.vreg_types[*src as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdUnary operand type mismatch: expected {:?}, got {:?}", ty, f.vreg_types[*src as usize]));
            }
            *used_avx = true;
            let rs = layout.read_vec(asm, *src, use_zmm, 0);
            let target = layout.xmm_map[*dst as usize].unwrap_or(0);
            match (use_zmm, ty.elem) {
                (true, PrimType::F32) => asm.vsqrtps_zmm(target, rs),
                (true, PrimType::F64) => asm.vsqrtpd_zmm(target, rs),
                (false, PrimType::F32) => asm.vsqrtps_ymm(target, rs),
                (false, PrimType::F64) => asm.vsqrtpd_ymm(target, rs),
                _ => unreachable!(),
            }
            if layout.xmm_map[*dst as usize].is_none() {
                layout.write_vec(asm, *dst, use_zmm, target);
            }
        }
        MirInst::SimdReduce { dst, op, src, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdReduce")?;
            if f.vreg_types[*src as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdReduce operand type mismatch: expected {:?}, got {:?}", ty, f.vreg_types[*src as usize]));
            }
            *used_avx = true;
            let rs = layout.read_vec(asm, *src, use_zmm, 0);
            let is_f64 = ty.elem == PrimType::F64;
            match (use_zmm, ty.elem, op) {
                (true, PrimType::F32, SimdOp::HSum) => asm.hsum_f32_zmm(1, rs, 2),
                (true, PrimType::F32, SimdOp::HMax) => asm.hmax_f32_zmm(1, rs, 2),
                (false, PrimType::F32, SimdOp::HSum) => asm.hsum_f32_ymm(1, rs, 2),
                (false, PrimType::F32, SimdOp::HMax) => asm.hmax_f32_ymm(1, rs, 2),
                (true, PrimType::F64, SimdOp::HSum) => asm.hsum_f64_zmm(1, rs, 2, 3),
                (true, PrimType::F64, SimdOp::HMax) => asm.hmax_f64_zmm(1, rs, 2, 3),
                (false, PrimType::F64, SimdOp::HSum) => asm.hsum_f64_ymm(1, rs, 2),
                (false, PrimType::F64, SimdOp::HMax) => asm.hmax_f64_ymm(1, rs, 2),
                _ => return Err(format!("F18: unsupported SimdReduce ({:?}, {:?}, {:?})", cpu, ty.elem, op)),
            }
            layout.write_xmm(asm, *dst, is_f64, 1);
        }
        MirInst::SimdSelect { dst, mask, a, b, ty } => {
            let use_zmm = simd_use_zmm(cpu, features, *ty, "SimdSelect")?;
            if f.vreg_types[*a as usize] != MirType::Simd(*ty) || f.vreg_types[*b as usize] != MirType::Simd(*ty) {
                return Err(format!("F06: SimdSelect operand types must match {:?}", ty));
            }
            *used_avx = true;
            if use_zmm {
                let is_64 = matches!(ty.elem, PrimType::F64 | PrimType::I64 | PrimType::U64) && ty.lanes == 8;
                let is_32 = matches!(ty.elem, PrimType::F32 | PrimType::I32 | PrimType::U32) && ty.lanes == 16;
                if !is_32 && !is_64 {
                    return Err(format!("F06: AVX-512 SimdSelect requires 16x32b or 8x64b shape, got {:?}", ty));
                }
                let m = layout.read_gpr(asm, *mask, Reg::Rax);
                asm.kmovw_kr(1, m);
                let ra = layout.read_vec(asm, *a, true, 1);
                let rb = layout.read_vec(asm, *b, true, 0);
                let dreg_opt = layout.xmm_map[*dst as usize];
                let target = match dreg_opt {
                    Some(d) if d != ra => d,
                    _ => 0,
                };
                if target != rb { asm.vmovaps_rr_zmm(target, rb); }
                if is_64 {
                    asm.vmovapd_masked_zmm(target, ra, 1);
                } else {
                    asm.vmovaps_masked_zmm(target, ra, 1);
                }
                if dreg_opt != Some(target) {
                    layout.write_vec(asm, *dst, true, target);
                }
            } else {
                let is_64 = matches!(ty.elem, PrimType::F64 | PrimType::I64 | PrimType::U64) && ty.lanes == 4;
                let is_32 = matches!(ty.elem, PrimType::F32 | PrimType::I32 | PrimType::U32) && ty.lanes == 8;
                if !is_32 && !is_64 {
                    return Err(format!("F06: AVX2 SimdSelect requires 8x32b or 4x64b shape, got {:?}", ty));
                }
                // Branchless zero-rodata bitmask -> YMM sign-mask expansion!
                // lane k gets 0xFFFF.. if bit k of mask == 0, else 0x0000.., then vblendv*(a, b, mask) picks a when bit=1!
                let m = layout.read_gpr(asm, *mask, Reg::Rax);
                if m != Reg::Rax { asm.mov_rr(Reg::Rax, m); }
                asm.alu_ri_w(4, Reg::Rax, if is_64 { 0x0F } else { 0xFF }, false);
                asm.mov_ri64(Reg::Rcx, 0x0101_0101_0101_0101u64);
                asm.imul_rr(Reg::Rax, Reg::Rcx, true);
                asm.mov_ri64(Reg::Rdx, 0x8040_2010_0804_0201u64);
                asm.and_rr(Reg::Rax, Reg::Rdx);
                asm.vmovq_x_r(2, Reg::Rax);
                asm.vpi32_bin_ymm(0xEF, 3, 3, 3); // vpxor ymm3, ymm3, ymm3
                let ra = layout.read_vec(asm, *a, false, 0);
                let rb = layout.read_vec(asm, *b, false, 1);
                let target = layout.xmm_map[*dst as usize].unwrap_or(0);
                if is_64 {
                    asm.vpmovzxbq_ymm(2, 2);
                    asm.vpcmpeqq_ymm(2, 2, 3);
                    asm.vblendvpd_ymm(target, ra, rb, 2);
                } else {
                    asm.vpmovzxbd_ymm(2, 2);
                    asm.vpcmpeqd_ymm(2, 2, 3);
                    asm.vblendvps_ymm(target, ra, rb, 2);
                }
                if layout.xmm_map[*dst as usize].is_none() {
                    layout.write_vec(asm, *dst, false, target);
                }
            }
        }
        MirInst::CpuCaps { dst } => {
            if features.dispatch {
                // Lazy-init & cached 6-bit CPUID+XGETBV mask in `.bss[16]` (bit 63 = initialized sentinel).
                // Works identically in both ET_EXEC (pre-initialized in `_start`) and ET_REL `.o` linked into C/Rust!
                let lbl_done = asm.new_label();
                asm.mov_load64_rip_bss(Reg::Rax, 16);
                asm.test_rr(Reg::Rax, Reg::Rax);
                asm.jcc(Cond::L, lbl_done); // OF=0 => SF==1 (bit 63 set) => cached!
                asm.emit_runtime_cpuid_probe();
                asm.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000u64);
                asm.or_rr(Reg::Rcx, Reg::Rax);
                asm.mov_store64_rip_bss(16, Reg::Rcx);
                asm.bind_label(lbl_done);
                asm.alu_ri_w(4, Reg::Rax, 0x7FF, false);
                layout.write_gpr(asm, *dst, Reg::Rax);
            } else {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                asm.mov_ri64(target, features.hw_bits());
                if layout.reg_map[*dst as usize].is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            }
        }
        MirInst::Crc32c { dst, acc, val, is_u64 } => {
            let emit_sw_crc32c = |asm: &mut X86Asm| {
                asm.push(Reg::R8);
                asm.push(Reg::R9);
                asm.mov_ri64(Reg::Rdx, 0x82F6_3B78u64);
                asm.mov_ri64(Reg::R8, if *is_u64 { 64 } else { 8 });
                let sw_lp = asm.new_label();
                asm.bind_label(sw_lp);
                asm.mov_rr32(Reg::R9, Reg::Rax);
                asm.xor_rr32(Reg::R9, Reg::Rcx);
                asm.and_ri32(Reg::R9, 1);
                asm.neg_r(Reg::R9, false);
                asm.and_rr(Reg::R9, Reg::Rdx);
                asm.shift_imm(5, Reg::Rax, 1, false);
                asm.xor_rr32(Reg::Rax, Reg::R9);
                asm.shift_imm(5, Reg::Rcx, 1, true);
                asm.dec_r64(Reg::R8);
                asm.jcc(Cond::Ne, sw_lp);
                asm.pop(Reg::R9);
                asm.pop(Reg::R8);
            };
            if features.dispatch {
                // Runtime dispatch: SSE4.2 hardware `crc32` (bit 5 = 32) or pure baseline scalar!
                let areg = layout.read_gpr(asm, *acc, Reg::Rdx);
                if areg != Reg::Rdx { asm.mov_rr32(Reg::Rdx, areg); }
                let vreg = layout.read_gpr(asm, *val, Reg::Rcx);
                if vreg != Reg::Rcx { asm.mov_rr(Reg::Rcx, vreg); }
                let lbl_sw = asm.new_label();
                let lbl_done = asm.new_label();
                asm.emit_load_dispatch_caps_rax_preserve();
                asm.test_al_imm8(32); // bit 5 = SSE4.2 CRC32C
                asm.mov_rr32(Reg::Rax, Reg::Rdx); // mov does not modify ZF!
                asm.jcc(Cond::E, lbl_sw);
                if *is_u64 { asm.crc32c_u64(Reg::Rax, Reg::Rcx); } else { asm.crc32c_u8(Reg::Rax, Reg::Rcx); }
                asm.jmp(lbl_done);
                asm.bind_label(lbl_sw);
                emit_sw_crc32c(asm);
                asm.bind_label(lbl_done);
                layout.write_gpr(asm, *dst, Reg::Rax);
            } else if features.crc32 {
                let areg = layout.read_gpr(asm, *acc, Reg::Rax);
                let vreg = layout.read_gpr(asm, *val, Reg::Rcx);
                let target = match layout.reg_map[*dst as usize] {
                    Some(d) if d != vreg => d,
                    _ => Reg::Rax,
                };
                asm.mov_rr(target, areg);
                if *is_u64 { asm.crc32c_u64(target, vreg); } else { asm.crc32c_u8(target, vreg); }
                layout.write_gpr(asm, *dst, target);
            } else {
                // v0.9 (#7): Pure baseline x86-64 branchless Castagnoli CRC32C when `!features.crc32` (0 SSE4.2 ops!)
                let areg = layout.read_gpr(asm, *acc, Reg::Rax);
                asm.mov_rr32(Reg::Rax, areg);
                let vreg = layout.read_gpr(asm, *val, Reg::Rcx);
                if vreg != Reg::Rcx { asm.mov_rr(Reg::Rcx, vreg); }
                emit_sw_crc32c(asm);
                layout.write_gpr(asm, *dst, Reg::Rax);
            }
        }
        MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
            let areg = layout.read_gpr(asm, *arena, Reg::Rax);
            let lreg = layout.read_gpr(asm, *len, Reg::Rdx);
            let trap = asm.new_label();
            let ok = asm.new_label();
            // F07 + F20: Align PHYSICAL pointer `raw = base + cursor` to 64B (`aligned = (raw+63)&!63`),
            // derive `new_cursor = (aligned - base) + bytes`, checking EVERY overflow & cap before commit!
            let eb = elem.byte_size() as u64;
            if !matches!(eb, 1 | 4 | 8) {
                return Err(format!("F20: invalid ArenaAllocSlice elem size {}", eb));
            }
            asm.mov_load64(Reg::R8, areg, 0);  // R8 = arena.base
            asm.mov_load64(Reg::Rcx, areg, 8); // RCX = old cursor
            asm.add_rr(Reg::Rcx, Reg::R8);     // RCX = raw_ptr = base + cursor
            asm.jcc(Cond::B, trap);            // CF=1 on base+cursor wrap!
            asm.add_ri32(Reg::Rcx, 63);        // RCX = raw_ptr + 63
            asm.jcc(Cond::B, trap);            // CF=1 on +63 wrap!
            asm.and_ri32(Reg::Rcx, -64);       // RCX = aligned_ptr (physically 64-byte aligned!)
            asm.mov_rr(Reg::R9, Reg::Rcx);     // R9 = aligned_ptr
            asm.sub_rr(Reg::R9, Reg::R8);      // R9 = aligned_offset = aligned_ptr - base (>= cursor)
            asm.mov_rr(Reg::Rdx, lreg);        // RDX = len
            if eb > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / eb);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);        // len > u64::MAX / elem_bytes => trap!
            }
            if eb == 4 { asm.shift_imm(4, Reg::Rdx, 2, true); }
            else if eb == 8 { asm.shift_imm(4, Reg::Rdx, 3, true); }
            asm.add_rr(Reg::Rdx, Reg::R9);     // RDX = new_cursor = aligned_offset + bytes
            asm.jcc(Cond::B, trap);            // CF=1 on new_cursor wrap!
            asm.mov_load64(Reg::R11, areg, 16); // arena.cap
            asm.cmp_rr(Reg::Rdx, Reg::R11);
            asm.jcc(Cond::A, trap);            // new_cursor > cap => trap!
            // Verify physical end pointer `base + new_cursor` does not wrap 64-bit address space
            asm.add_rr(Reg::R8, Reg::Rdx);     // R8 = base + new_cursor
            asm.jcc(Cond::B, trap);
            asm.jmp(ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
            // Commit cursor & slice metadata ONLY after ALL physical alignment, overflow & cap checks succeeded!
            asm.mov_store64(areg, 8, Reg::Rdx);
            if let Some(&loff) = layout.len_slot.get(dst) {
                let l_save = layout.read_gpr(asm, *len, Reg::R9);
                asm.mov_store64(Reg::Rbp, loff, l_save);
            }
            layout.write_gpr(asm, *dst, Reg::Rcx); // RCX = physically 64-byte-aligned pointer!
        }
        MirInst::ArenaReset { arena, .. } => {
            let areg = layout.read_gpr(asm, *arena, Reg::Rax);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64(areg, 8, Reg::Rcx);
        }
        MirInst::ArenaDestroy { arena, .. } => {
            if !layout.arena_stack_buf.contains_key(arena) {
                // Tier-2 mmap-backed arena: release backing pages via Linux x86-64 `SYS_munmap(base, max(cap, 4096))`
                let areg = layout.read_gpr(asm, *arena, Reg::R8);
                if areg != Reg::R8 { asm.mov_rr(Reg::R8, areg); }
                asm.mov_load64(Reg::Rdi, Reg::R8, 0);  // base
                asm.mov_load64(Reg::Rsi, Reg::R8, 16); // cap
                let skip = asm.new_label();
                asm.test_rr(Reg::Rdi, Reg::Rdi);
                asm.jcc(Cond::E, skip);
                let non_zero = asm.new_label();
                asm.cmp_ri32(Reg::Rsi, 0);
                asm.jcc(Cond::Ne, non_zero);
                asm.mov_ri64(Reg::Rsi, 4096);
                asm.bind_label(non_zero);
                // Clear header before syscall so double-destroy is a safe no-op
                asm.xor_rr32(Reg::Rcx, Reg::Rcx);
                asm.mov_store64(Reg::R8, 0, Reg::Rcx);
                asm.mov_store64(Reg::R8, 8, Reg::Rcx);
                asm.mov_ri64(Reg::Rax, 11); // SYS_munmap
                asm.syscall();
                asm.bind_label(skip);
            }
        }
        MirInst::DisjointCheck { a, b, .. } => {
            // R3-4 (F25): Full checked half-open byte-interval disjointness `[base_a, end_a) ∩ [base_b, end_b) = ∅`!
            // Reject missing length metadata or unlowered Table disjoint checks (ZERO pointer-only fallback!).
            if matches!(f.vreg_types[*a as usize], MirType::Table { .. })
                || matches!(f.vreg_types[*b as usize], MirType::Table { .. })
            {
                return Err("F25: Table DisjointCheck requires column-wise native disjointness (not yet lowered)".into());
            }
            let &la = layout.len_slot.get(a)
                .ok_or_else(|| "F25: missing len_slot for DisjointCheck lhs".to_string())?;
            let &lb = layout.len_slot.get(b)
                .ok_or_else(|| "F25: missing len_slot for DisjointCheck rhs".to_string())?;
            let ok = asm.new_label();
            let trap = asm.new_label();
            let ra = layout.read_gpr(asm, *a, Reg::R8);
            if ra != Reg::R8 { asm.mov_rr(Reg::R8, ra); }
            let rb = layout.read_gpr(asm, *b, Reg::R9);
            if rb != Reg::R9 { asm.mov_rr(Reg::R9, rb); }
            let elem_a = f.vreg_types[*a as usize].elem_prim().map(|p| p.byte_size() as u64).unwrap_or(1);
            let elem_b = f.vreg_types[*b as usize].elem_prim().map(|p| p.byte_size() as u64).unwrap_or(1);
            asm.mov_load64(Reg::Rax, Reg::Rbp, la);
            asm.cmp_ri32(Reg::Rax, 0);
            asm.jcc(Cond::E, ok); // empty slice a is always disjoint
            asm.mov_load64(Reg::Rcx, Reg::Rbp, lb);
            asm.cmp_ri32(Reg::Rcx, 0);
            asm.jcc(Cond::E, ok); // empty slice b is always disjoint
            if elem_a > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / elem_a);
                asm.cmp_rr(Reg::Rax, Reg::R11);
                asm.jcc(Cond::A, trap);
            }
            if elem_b > 1 {
                asm.mov_ri64(Reg::R11, u64::MAX / elem_b);
                asm.cmp_rr(Reg::Rcx, Reg::R11);
                asm.jcc(Cond::A, trap);
            }
            if elem_a == 4 { asm.shift_imm(4, Reg::Rax, 2, true); } else if elem_a == 8 { asm.shift_imm(4, Reg::Rax, 3, true); }
            if elem_b == 4 { asm.shift_imm(4, Reg::Rcx, 2, true); } else if elem_b == 8 { asm.shift_imm(4, Reg::Rcx, 3, true); }
            asm.add_rr(Reg::Rax, Reg::R8); // rax = end_a
            asm.jcc(Cond::B, trap);
            asm.add_rr(Reg::Rcx, Reg::R9); // rcx = end_b
            asm.jcc(Cond::B, trap);
            // Disjoint iff end_a <= base_b || end_b <= base_a
            asm.cmp_rr(Reg::Rax, Reg::R9);
            asm.jcc(Cond::Be, ok);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::Be, ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
        }
        MirInst::Call { dst, callee, args, ret_ty, is_extern, .. } => {
            if matches!(ret_ty, MirType::Simd(_)) {
                return Err(format!("F06: SIMD call return type {:?} from '{}' unsupported across scalar SysV ABI", ret_ty, callee));
            }
            let agg_ret = is_agg_ty(ret_ty, module);
            if *is_extern && agg_ret {
                return Err(format!("E_EXTERN_ABI_UNSUPPORTED: extern '{}' cannot return aggregate {:?}", callee, ret_ty));
            }
            // Full SysV AMD64 + internal aggregate (`sret` ptr / ptr-arg) marshaling with cycle-breaking parallel moves!
            enum ArgSrc {
                GprVReg(VReg),
                StackSlot(i32),
                RbpLea(i32),
            }
            let mut gpr_regs_plan: Vec<(usize, ArgSrc)> = Vec::new();
            let mut xmm_regs_plan: Vec<(u8, VReg, bool)> = Vec::new();
            let mut stack_plan: Vec<ArgSrc> = Vec::new();
            let mut scalar_inout_args: Vec<(VReg, MirType)> = Vec::new();
            let mut gpr = 0usize;
            let mut xmm = 0u8;

            let callee_fn = if !*is_extern {
                fn_map.get(callee.as_str()).copied()
            } else {
                None
            };
            let extern_decl = if *is_extern {
                module.externs.get(callee)
            } else {
                None
            };

            if agg_ret {
                let sret_off = match dst {
                    Some(d) => layout.slot_off[*d as usize],
                    None => layout.sret_discard_slot.ok_or_else(|| "missing sret_discard_slot".to_string())?,
                };
                gpr_regs_plan.push((0, ArgSrc::RbpLea(sret_off)));
                gpr = 1;
            }

            let mut stack_xmm_flushes: Vec<(VReg, bool)> = Vec::new();
            for (ai, &ar) in args.iter().enumerate() {
                let arg_ty = &f.vreg_types[ar as usize];
                let is_scalar_inout = if let Some(cf) = callee_fn {
                    cf.params.get(ai)
                        .is_some_and(|p| p.is_inout && is_value_inout_ty(&p.ty) && !is_agg_ty(&p.ty, module))
                } else if let Some(ext) = extern_decl {
                    ext.param_inouts.get(ai).copied().unwrap_or(false)
                        && ext.param_tys.get(ai).is_some_and(|t| is_value_inout_ty(t) && !is_agg_ty(t, module))
                } else {
                    false
                };
                if is_scalar_inout {
                    scalar_inout_args.push((ar, arg_ty.clone()));
                    let off = layout.slot_off[ar as usize];
                    if gpr < ARG_GPRS.len() {
                        gpr_regs_plan.push((gpr, ArgSrc::RbpLea(off)));
                        gpr += 1;
                    } else {
                        stack_plan.push(ArgSrc::RbpLea(off));
                    }
                    continue;
                }
                match arg_ty {
                    MirType::Simd(st) => {
                        return Err(format!("F06: SIMD call argument {:?} to '{}' unsupported across scalar SysV ABI", st, callee));
                    }
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        let is_f64 = f.vreg_types[ar as usize] == MirType::Prim(PrimType::F64);
                        if xmm < 8 {
                            xmm_regs_plan.push((xmm, ar, is_f64));
                            xmm += 1;
                        } else {
                            // v0.10 (A5): Record XMM-allocated 9th+ float args so they are flushed before pushing `stack_plan`!
                            stack_xmm_flushes.push((ar, is_f64));
                            stack_plan.push(ArgSrc::StackSlot(layout.slot_off[ar as usize]));
                        }
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::GprVReg(ar)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::GprVReg(ar));
                        }
                        let &loff = layout.len_slot.get(&ar)
                            .ok_or_else(|| format!("F22: missing len_slot for slice/table call arg v{}", ar))?;
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::StackSlot(loff)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::StackSlot(loff));
                        }
                    }
                    t if is_agg_ty(t, module) => {
                        if *is_extern {
                            return Err(format!("E_EXTERN_ABI_UNSUPPORTED: extern '{}' cannot take aggregate arg {:?}", callee, t));
                        }
                        let off = layout.slot_off[ar as usize];
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::RbpLea(off)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::RbpLea(off));
                        }
                    }
                    _ => {
                        if gpr < ARG_GPRS.len() {
                            gpr_regs_plan.push((gpr, ArgSrc::GprVReg(ar)));
                            gpr += 1;
                        } else {
                            stack_plan.push(ArgSrc::GprVReg(ar));
                        }
                    }
                }
            }
            // v0.4 (Issue #2): Flush any scalar/unit-enum inout argument from its GPR/XMM/const into
            // its stack home `[rbp + slot_off[ar]]` BEFORE marshaling call arguments!
            for &(ar, ref aty) in &scalar_inout_args {
                let off = layout.slot_off[ar as usize];
                match aty {
                    MirType::Prim(PrimType::F32) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movss_store(Reg::Rbp, off, xr);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movsd_store(Reg::Rbp, off, xr);
                        }
                    }
                    _ => {
                        if let Some(gr) = layout.reg_map[ar as usize] {
                            asm.mov_store64(Reg::Rbp, off, gr);
                        } else if let Some(imm) = layout.const_imm[ar as usize] {
                            asm.mov_ri64(Reg::Rax, imm);
                            asm.mov_store64(Reg::Rbp, off, Reg::Rax);
                        }
                    }
                }
            }
            // v0.10 (A5): Flush any XMM-allocated 9th+ float args into `[rbp + slot_off]` BEFORE reading `stack_plan`!
            for &(ar, is_f64) in &stack_xmm_flushes {
                if let Some(sr) = layout.xmm_map[ar as usize] {
                    if is_f64 { asm.movsd_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                    else { asm.movss_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                }
            }
            let stack_alloc = if stack_plan.is_empty() {
                0i32
            } else {
                (((stack_plan.len() * 8) + 15) & !15) as i32
            };
            if stack_alloc > 0 {
                asm.sub_ri32(Reg::Rsp, stack_alloc);
                for (si, src) in stack_plan.iter().enumerate() {
                    let r = match *src {
                        ArgSrc::GprVReg(v) => layout.read_gpr(asm, v, Reg::Rax),
                        ArgSrc::StackSlot(off) => {
                            asm.mov_load64(Reg::Rax, Reg::Rbp, off);
                            Reg::Rax
                        }
                        ArgSrc::RbpLea(off) => {
                            asm.lea_disp(Reg::Rax, Reg::Rbp, off);
                            Reg::Rax
                        }
                    };
                    asm.mov_store64(Reg::Rsp, (si as i32) * 8, r);
                }
            }
            // Load XMM arguments (spill any XMM-allocated args first if >1 XMM could overlap xmm0..7)
            for &(_xr, ar, is_f64) in &xmm_regs_plan {
                if let Some(sr) = layout.xmm_map[ar as usize] {
                    if is_f64 { asm.movsd_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                    else { asm.movss_store(Reg::Rbp, layout.slot_off[ar as usize], sr); }
                }
            }
            for &(xr, ar, is_f64) in &xmm_regs_plan {
                if is_f64 { asm.movsd_load(xr, Reg::Rbp, layout.slot_off[ar as usize]); }
                else { asm.movss_load(xr, Reg::Rbp, layout.slot_off[ar as usize]); }
            }
            // Step 1: Cycle-breaking parallel move for all GPR-resident arguments (`Rax` is never in `ALLOC_GPR_POOL` or `ARG_GPRS`!)
            let mut reg_moves: Vec<(Reg, Reg)> = Vec::new();
            for &(gi, ref src) in &gpr_regs_plan {
                if let ArgSrc::GprVReg(v) = *src {
                    if let Some(sr) = layout.reg_map[v as usize] {
                        reg_moves.push((ARG_GPRS[gi], sr));
                    }
                }
            }
            emit_parallel_moves(asm, &reg_moves, Reg::Rax);
            // Step 2: Load remaining stack-slot, const-imm, and `lea [rbp+off]` args cleanly into `ARG_GPRS`
            for &(gi, ref src) in &gpr_regs_plan {
                let dst_reg = ARG_GPRS[gi];
                match *src {
                    ArgSrc::GprVReg(v) => {
                        if layout.reg_map[v as usize].is_none() {
                            if let Some(imm) = layout.const_imm[v as usize] {
                                asm.mov_ri64(dst_reg, imm);
                            } else {
                                asm.mov_load64(dst_reg, Reg::Rbp, layout.slot_off[v as usize]);
                            }
                        }
                    }
                    ArgSrc::StackSlot(off) => {
                        asm.mov_load64(dst_reg, Reg::Rbp, off);
                    }
                    ArgSrc::RbpLea(off) => {
                        asm.lea_disp(dst_reg, Reg::Rbp, off);
                    }
                }
            }
            // v0.10 (P-05): Zero upper YMM/ZMM before Call when AVX was used to avoid Intel AVX->SSE penalty!
            if *used_avx {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::R11);
            }
            // F21: NEVER silently omit an unresolved call target!
            if let Some(&lbl) = fn_labels.get(callee) {
                asm.call_label(lbl);
            } else if *is_extern {
                asm.call_extern(callee);
            } else {
                return Err(format!("F21: unresolved call target '{}'", callee));
            }
            if stack_alloc > 0 {
                asm.add_ri32(Reg::Rsp, stack_alloc);
            }
            // v0.4 (Issue #2) + v0.10 (A4): Width-exact reload of mutated scalar/unit-enum inout arguments!
            for &(ar, ref aty) in &scalar_inout_args {
                let off = layout.slot_off[ar as usize];
                match aty {
                    MirType::Prim(PrimType::F32) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movss_load(xr, Reg::Rbp, off);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        if let Some(xr) = layout.xmm_map[ar as usize] {
                            asm.movsd_load(xr, Reg::Rbp, off);
                        }
                    }
                    _ => {
                        if let Some(gr) = layout.reg_map[ar as usize] {
                            emit_typed_mem_load(asm, gr, Reg::Rbp, off, aty);
                        }
                    }
                }
            }
            if let Some(d) = dst {
                match ret_ty {
                    MirType::Prim(PrimType::F32) | MirType::Prim(PrimType::F64) => {
                        let is_f64 = *ret_ty == MirType::Prim(PrimType::F64);
                        layout.write_xmm(asm, *d, is_f64, 0);
                    }
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        layout.write_gpr(asm, *d, Reg::Rax);
                        if let Some(&loff) = layout.len_slot.get(d) {
                            asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
                        }
                    }
                    t if is_agg_ty(t, module) => {
                        // Already written directly into `[rbp + slot_off[d]]` via hidden `sret`!
                    }
                    _ => {
                        layout.write_gpr(asm, *d, Reg::Rax);
                    }
                }
            }
        }
        MirInst::SimdUnary { op, .. } => return Err(format!("F17: unsupported SimdUnary {:?}", op)),
        MirInst::ArenaInit { dst, cap_bytes, .. } => {
            let &hdr_off = layout.arena_hdr_off.get(dst)
                .ok_or_else(|| format!("F19: missing stack header for ArenaInit v{}", dst))?;
            if let Some(&(buf_off, cap_val)) = layout.arena_stack_buf.get(dst) {
                // v0.7 Tier-1 Zero-Syscall Stack Arena: physically 64-byte aligned + rep stosq zeroed!
                asm.lea_disp(Reg::Rdi, Reg::Rbp, buf_off);
                asm.add_ri32(Reg::Rdi, 63);
                asm.and_ri32(Reg::Rdi, -64);
                asm.mov_store64(Reg::Rbp, hdr_off, Reg::Rdi); // header.base = aligned stack ptr
                asm.xor_rr32(Reg::Rcx, Reg::Rcx);
                asm.mov_store64(Reg::Rbp, hdr_off + 8, Reg::Rcx); // header.cursor = 0
                asm.mov_ri64(Reg::Rdx, cap_val);
                asm.mov_store64(Reg::Rbp, hdr_off + 16, Reg::Rdx); // header.cap = exact cap_val
                if cap_val > 0 {
                    if cpu == CpuTarget::Avx512 && cap_val <= 512 {
                        // v0.8: Zero-microcode ZMM stores for small stack arenas (eliminates ~25-cycle rep stosq startup!)
                        *used_avx = true;
                        asm.vpxorq_zmm(0, 0, 0);
                        let n64 = (cap_val / 64) as i32;
                        for k in 0..n64 {
                            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, k * 64, 0);
                        }
                        let rem = cap_val % 64;
                        if rem > 0 {
                            let rem_q = ((rem + 7) / 8) as i32;
                            asm.xor_rr32(Reg::Rax, Reg::Rax);
                            for q in 0..rem_q {
                                asm.mov_store64(Reg::Rdi, n64 * 64 + q * 8, Reg::Rax);
                            }
                        }
                    } else {
                        let qwords = (cap_val + 7) / 8;
                        asm.xor_rr32(Reg::Rax, Reg::Rax);
                        asm.mov_ri64(Reg::Rcx, qwords);
                        asm.cld_flag();
                        asm.rep_stosq();
                    }
                }
                asm.lea_disp(Reg::Rax, Reg::Rbp, hdr_off);
                layout.write_gpr(asm, *dst, Reg::Rax);
            } else {
                let cap_r = layout.read_gpr(asm, *cap_bytes, Reg::Rax);
                asm.mov_rr(Reg::Rdx, cap_r);
                asm.mov_store64(Reg::Rbp, hdr_off + 16, Reg::Rdx); // header.cap = exact cap_bytes
                // Map at least 4096 bytes so cap_bytes == 0 does not trigger EINVAL; header.cap enforces real limit!
                asm.mov_rr(Reg::Rsi, Reg::Rdx);
                asm.cmp_ri32(Reg::Rsi, 0);
                let non_zero = asm.new_label();
                asm.jcc(Cond::Ne, non_zero);
                asm.mov_ri64(Reg::Rsi, 4096);
                asm.bind_label(non_zero);
                // Linux x86-64 sys_mmap(NULL, rsi, PROT_READ|PROT_WRITE(3), MAP_PRIVATE|MAP_ANONYMOUS(0x22), -1, 0)
                asm.xor_rr32(Reg::Rdi, Reg::Rdi);
                asm.mov_ri64(Reg::Rdx, 3);
                asm.mov_ri64(Reg::R10, 0x22);
                asm.mov_ri64(Reg::R8, u64::MAX);
                asm.xor_rr32(Reg::R9, Reg::R9);
                asm.mov_ri64(Reg::Rax, 9);
                asm.syscall();
                // Reject Linux kernel -errno return (`rax >= -4095`) with deterministic ud2 trap
                asm.mov_ri64(Reg::Rcx, (-4095i64) as u64);
                asm.cmp_rr(Reg::Rax, Reg::Rcx);
                let mmap_ok = asm.new_label();
                asm.jcc(Cond::B, mmap_ok);
                asm.ud2();
                asm.bind_label(mmap_ok);
                asm.mov_store64(Reg::Rbp, hdr_off, Reg::Rax);      // header.base
                asm.xor_rr32(Reg::Rcx, Reg::Rcx);
                asm.mov_store64(Reg::Rbp, hdr_off + 8, Reg::Rcx);  // header.cursor = 0
                asm.lea_disp(Reg::Rax, Reg::Rbp, hdr_off);
                layout.write_gpr(asm, *dst, Reg::Rax);
            }
        }
        MirInst::ArenaAllocTable { dst, arena, struct_name, len, .. } => {
            let sl = module.structs.get(struct_name)
                .ok_or_else(|| format!("F19: unknown Table struct layout '{}'", struct_name))?;
            if sl.columns.is_empty() {
                return Err(format!("F19: Table struct '{}' has 0 columns", struct_name));
            }
            // Step 1: Bump-allocate 64B-aligned column-pointer descriptor array (`columns.len() * 8` bytes)
            let desc_bytes = (sl.columns.len() as u64).checked_mul(8)
                .ok_or_else(|| "F19: table descriptor byte overflow".to_string())?;
            {
                let areg = layout.read_gpr(asm, *arena, Reg::Rax);
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.mov_load64(Reg::R8, areg, 0);
                asm.mov_load64(Reg::Rcx, areg, 8);
                asm.add_rr(Reg::Rcx, Reg::R8);
                asm.jcc(Cond::B, trap);
                asm.add_ri32(Reg::Rcx, 63);
                asm.jcc(Cond::B, trap);
                asm.and_ri32(Reg::Rcx, -64);
                asm.mov_rr(Reg::R9, Reg::Rcx);
                asm.sub_rr(Reg::R9, Reg::R8);
                asm.mov_ri64(Reg::Rdx, desc_bytes);
                asm.add_rr(Reg::Rdx, Reg::R9);
                asm.jcc(Cond::B, trap);
                asm.mov_load64(Reg::R11, areg, 16);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.jcc(Cond::B, trap);
                asm.jmp(ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                asm.mov_store64(areg, 8, Reg::Rdx);
                layout.write_gpr(asm, *dst, Reg::Rcx);
                if let Some(&loff) = layout.len_slot.get(dst) {
                    let l_save = layout.read_gpr(asm, *len, Reg::R9);
                    asm.mov_store64(Reg::Rbp, loff, l_save);
                }
            }
            // Step 2: Bump-allocate each physically 64B-aligned column (strided by `array_len` for `#8` `[T; N]`!)
            for (ci, col) in sl.columns.iter().enumerate() {
                let eb = col.elem.byte_size() as u64;
                if !matches!(eb, 1 | 4 | 8) {
                    return Err(format!("F20: invalid ArenaAllocTable column elem size {}", eb));
                }
                let arr_mult = col.array_len.unwrap_or(1) as u64;
                let stride = eb.checked_mul(arr_mult)
                    .ok_or_else(|| "F20: ArenaAllocTable column stride overflow".to_string())?;
                let areg = layout.read_gpr(asm, *arena, Reg::Rax);
                let lreg = layout.read_gpr(asm, *len, Reg::Rdx);
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.mov_load64(Reg::R8, areg, 0);
                asm.mov_load64(Reg::Rcx, areg, 8);
                asm.add_rr(Reg::Rcx, Reg::R8);
                asm.jcc(Cond::B, trap);
                asm.add_ri32(Reg::Rcx, 63);
                asm.jcc(Cond::B, trap);
                asm.and_ri32(Reg::Rcx, -64);
                asm.mov_rr(Reg::R9, Reg::Rcx);
                asm.sub_rr(Reg::R9, Reg::R8);
                asm.mov_rr(Reg::Rdx, lreg);
                if stride > 1 {
                    asm.mov_ri64(Reg::R11, u64::MAX / stride);
                    asm.cmp_rr(Reg::Rdx, Reg::R11);
                    asm.jcc(Cond::A, trap);
                }
                if stride == 4 { asm.shift_imm(4, Reg::Rdx, 2, true); }
                else if stride == 8 { asm.shift_imm(4, Reg::Rdx, 3, true); }
                else if stride > 1 { asm.imul_rri32(Reg::Rdx, Reg::Rdx, stride as i32, true); }
                asm.add_rr(Reg::Rdx, Reg::R9);
                asm.jcc(Cond::B, trap);
                asm.mov_load64(Reg::R11, areg, 16);
                asm.cmp_rr(Reg::Rdx, Reg::R11);
                asm.jcc(Cond::A, trap);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.jcc(Cond::B, trap);
                asm.jmp(ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                asm.mov_store64(areg, 8, Reg::Rdx);
                let cp = layout.read_gpr(asm, *dst, Reg::R8);
                asm.mov_store64(cp, (ci as i32) * 8, Reg::Rcx);
            }
        }
        MirInst::ArenaFreeze { arena, .. } => {
            // Wave-22 (`P0-TRAP-03` & `P0-TRAP-04`):
            // Assert `(base & 4095) == 0` (`ud2`), call `SYS_mprotect(base, align_up_4096(max(cap, 4096)), PROT_READ)`,
            // trap (`ud2`) on nonzero return, and emit ZERO `SYS_mseal` so `ArenaDestroy` `SYS_munmap` stays valid!
            let areg = layout.read_gpr(asm, *arena, Reg::R8);
            if areg != Reg::R8 { asm.mov_rr(Reg::R8, areg); }
            asm.mov_load64(Reg::Rdi, Reg::R8, 0);  // base
            asm.mov_load64(Reg::Rsi, Reg::R8, 16); // cap
            let trap = asm.new_label();
            let base_ok = asm.new_label();
            let len_ready = asm.new_label();
            let done = asm.new_label();
            // Reject null or non-page-aligned base (cannot freeze Tier-1 stack buffer!)
            asm.test_rr(Reg::Rdi, Reg::Rdi);
            asm.jcc(Cond::E, trap);
            asm.mov_rr(Reg::Rcx, Reg::Rdi);
            asm.and_ri32(Reg::Rcx, 4095);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, base_ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(base_ok);
            // len = align_up_4096(max(cap, 4096))
            asm.cmp_ri32(Reg::Rsi, 4096);
            let ge_page = asm.new_label();
            asm.jcc(Cond::Ae, ge_page);
            asm.mov_ri64(Reg::Rsi, 4096);
            asm.jmp(len_ready);
            asm.bind_label(ge_page);
            asm.add_ri32(Reg::Rsi, 4095);
            asm.jcc(Cond::B, trap);
            asm.and_ri32(Reg::Rsi, -4096);
            asm.bind_label(len_ready);
            asm.mov_ri64(Reg::Rdx, 1);  // PROT_READ
            asm.mov_ri64(Reg::Rax, 10); // SYS_mprotect (ZERO SYS_mseal!)
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, done);
            asm.ud2();
            asm.bind_label(done);
        }
        MirInst::ExtentPoolInit { dst, max_slots, .. } => {
            let &hdr_off = layout.extent_pool_hdr_off.get(dst)
                .ok_or_else(|| format!("Wave-22: missing stack descriptor for ExtentPoolInit v{}", dst))?;
            let kr = layout.read_gpr(asm, *max_slots, Reg::Rcx);
            if kr != Reg::Rcx { asm.mov_rr(Reg::Rcx, kr); }
            let ok = asm.new_label();
            let trap = asm.new_label();
            asm.cmp_ri32(Reg::Rcx, 1);
            asm.jcc(Cond::B, trap);
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::Be, ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
            asm.lea_disp(Reg::R8, Reg::Rbp, hdr_off);
            asm.mov_store64(Reg::R8, 0, Reg::Rcx); // max_slots
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 8, Reg::Rax); // reserved
            asm.lea_disp(Reg::R9, Reg::R8, 16);    // slot cursor
            asm.mov_ri64(Reg::Rdx, u64::MAX);      // retained_fd = -1
            let init_lp = asm.new_label();
            asm.bind_label(init_lp);
            asm.mov_store64(Reg::R9, 0, Reg::Rax);  // base = 0
            asm.mov_store64(Reg::R9, 8, Reg::Rax);  // len = 0
            asm.mov_store64(Reg::R9, 16, Reg::Rdx); // retained_fd = -1
            asm.add_ri32(Reg::R9, 24);
            asm.sub_ri32(Reg::Rcx, 1);
            asm.jcc(Cond::Ne, init_lp);
            layout.write_gpr(asm, *dst, Reg::R8);
        }
        MirInst::ExtentPoolDestroy { pool, .. } => {
            // Unmap all active slots and close any retained FDs (`SYS_munmap` + `SYS_close`)
            let pr = layout.read_gpr(asm, *pool, Reg::Rax);
            asm.sub_ri32(Reg::Rsp, 32);
            asm.mov_store64(Reg::Rsp, 0, pr);       // [rsp+0] = pool_ptr
            asm.mov_load64(Reg::Rcx, pr, 0);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rcx); // [rsp+8] = max_slots
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rcx);// [rsp+16] = idx
            let lp = asm.new_label();
            let check_fd = asm.new_label();
            let next_i = asm.new_label();
            let done = asm.new_label();
            asm.bind_label(lp);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);
            asm.cmp_rr(Reg::Rcx, Reg::Rdx);
            asm.jcc(Cond::Ae, done);
            // slot_ptr = pool + 16 + idx * 24
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, 24, true);
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.add_rr(Reg::R8, Reg::Rcx);
            asm.add_ri32(Reg::R8, 16);
            asm.mov_store64(Reg::Rsp, 24, Reg::R8);
            asm.mov_load64(Reg::Rdi, Reg::R8, 0); // base
            asm.mov_load64(Reg::Rsi, Reg::R8, 8); // len
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 0, Reg::Rax);
            asm.mov_store64(Reg::R8, 8, Reg::Rax);
            asm.test_rr(Reg::Rdi, Reg::Rdi);
            asm.jcc(Cond::E, check_fd);
            asm.mov_ri64(Reg::Rax, 11); // SYS_munmap
            asm.syscall();
            asm.bind_label(check_fd);
            asm.mov_load64(Reg::R8, Reg::Rsp, 24);
            asm.mov_load64(Reg::Rdi, Reg::R8, 16); // retained_fd
            asm.mov_ri64(Reg::Rax, u64::MAX);
            asm.mov_store64(Reg::R8, 16, Reg::Rax);
            asm.test_rr(Reg::Rdi, Reg::Rdi);
            asm.jcc(Cond::L, next_i);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.bind_label(next_i);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_ri32(Reg::Rcx, 1);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rcx);
            asm.jmp(lp);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
        }
        MirInst::ExtentMapRo { dst, pool, slot, fd, len, sealed_only, worm_non_shrinking, .. } => {
            // Two-mode 0-SIGBUS contract (`P0-TRAP-02`):
            // Mode 1 (sealed_only=true): F_GET_SEALS(F_SEAL_SHRINK|F_SEAL_WRITE) + fstat + mmap(PROT_READ, MAP_SHARED) + close(fd)
            // Mode 2 (sealed_only=false): fstat(S_IFREG, st_size>=len) + (optional flock(LOCK_SH|LOCK_NB)) + mmap + (close(fd) if WORM else retain fd)
            // Stack frame (208B, 16B aligned):
            // [0]=pool, [8]=slot, [16]=fd, [24]=len, [32]=slot_ptr, [48..192]=struct stat (144B)
            const EINVAL: u64 = (-22i64) as u64;
            const EPERM: u64 = (-1i64) as u64;
            const EBUSY: u64 = (-16i64) as u64;
            asm.sub_ri32(Reg::Rsp, 208);
            let r0 = layout.read_gpr(asm, *pool, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, *slot, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let r2 = layout.read_gpr(asm, *fd, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r2);
            let r3 = layout.read_gpr(asm, *len, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r3);

            let ret_einval = asm.new_label();
            let ret_eperm = asm.new_label();
            let ret_ebusy = asm.new_label();
            let done = asm.new_label();

            // Check slot < max_slots && len > 0
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load64(Reg::R9, Reg::R8, 0); // max_slots
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 8); // slot
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24); // len
            asm.test_rr(Reg::Rdx, Reg::Rdx);
            asm.jcc(Cond::E, ret_einval);
            // slot_ptr = pool + 16 + slot * 24; check base == 0
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, 24, true);
            asm.add_rr(Reg::R8, Reg::Rcx);
            asm.add_ri32(Reg::R8, 16);
            asm.mov_store64(Reg::Rsp, 32, Reg::R8);
            asm.mov_load64(Reg::Rax, Reg::R8, 0);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, ret_ebusy);

            if *sealed_only {
                // fcntl(fd, F_GET_SEALS=1034, 0)
                asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
                asm.mov_ri64(Reg::Rsi, 1034);
                asm.xor_rr32(Reg::Rdx, Reg::Rdx);
                asm.mov_ri64(Reg::Rax, 72); // SYS_fcntl
                asm.syscall();
                asm.test_rr(Reg::Rax, Reg::Rax);
                let seals_nonneg = asm.new_label();
                asm.jcc(Cond::Ge, seals_nonneg);
                // If kernel returns -EINVAL (not a sealing memfd), normalize to -EPERM; keep -EBADF etc.
                asm.cmp_ri32(Reg::Rax, -22);
                asm.jcc(Cond::E, ret_eperm);
                asm.jmp(done);
                asm.bind_label(seals_nonneg);
                asm.and_ri32(Reg::Rax, 0x0A); // F_SEAL_SHRINK(2) | F_SEAL_WRITE(8)
                asm.cmp_ri32(Reg::Rax, 0x0A);
                asm.jcc(Cond::Ne, ret_eperm);
            }

            // fstat(fd, [rsp+48])
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 48);
            asm.mov_ri64(Reg::Rax, 5); // SYS_fstat
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            if !*sealed_only {
                // Verify S_IFREG: (st_mode & 0xF000) == 0x8000 (st_mode at offset 24 -> rsp+72)
                asm.mov_load32(Reg::Rax, Reg::Rsp, 48 + 24);
                asm.and_ri32(Reg::Rax, 0xF000);
                asm.cmp_ri32(Reg::Rax, 0x8000);
                asm.jcc(Cond::Ne, ret_einval);
            }
            // Verify st_size >= len (st_size at offset 48 -> rsp+96)
            asm.mov_load64(Reg::Rax, Reg::Rsp, 48 + 48);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, ret_einval);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.cmp_rr(Reg::Rax, Reg::Rdx);
            asm.jcc(Cond::B, ret_einval);

            if !*sealed_only && !*worm_non_shrinking {
                // Mode 2b: retain FD under non-blocking shared flock(fd, LOCK_SH|LOCK_NB = 5)
                asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
                asm.mov_ri64(Reg::Rsi, 5);
                asm.mov_ri64(Reg::Rax, 73); // SYS_flock
                asm.syscall();
                asm.test_rr(Reg::Rax, Reg::Rax);
                asm.jcc(Cond::L, done);
            }

            // SYS_mmap(NULL, len, PROT_READ(1), MAP_SHARED(1), fd, 0)
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rdx, 1);  // PROT_READ
            asm.mov_ri64(Reg::R10, 1);  // MAP_SHARED
            asm.mov_load64(Reg::R8, Reg::Rsp, 16);
            asm.xor_rr32(Reg::R9, Reg::R9);
            asm.mov_ri64(Reg::Rax, 9);  // SYS_mmap
            asm.syscall();
            asm.mov_ri64(Reg::Rcx, (-4095i64) as u64);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            let mmap_ok = asm.new_label();
            asm.jcc(Cond::B, mmap_ok);
            if !*sealed_only && !*worm_non_shrinking {
                asm.mov_store64(Reg::Rsp, 40, Reg::Rax);
                asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
                asm.mov_ri64(Reg::Rsi, 8); // LOCK_UN
                asm.mov_ri64(Reg::Rax, 73);
                asm.syscall();
                asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
            }
            asm.jmp(done);

            asm.bind_label(mmap_ok);
            asm.mov_load64(Reg::R8, Reg::Rsp, 32); // slot_ptr
            asm.mov_store64(Reg::R8, 0, Reg::Rax); // base
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_store64(Reg::R8, 8, Reg::Rdx); // len
            if *sealed_only || *worm_non_shrinking {
                // Mode 1 (sealed memfd) & Mode 2a (non-shrinking WORM .slab): close(fd) immediately!
                asm.mov_ri64(Reg::Rcx, u64::MAX);
                asm.mov_store64(Reg::R8, 16, Reg::Rcx); // retained_fd = -1
                asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
                asm.mov_ri64(Reg::Rax, 3); // SYS_close
                asm.syscall();
            } else {
                // Mode 2b: retain locked FD until ExtentUnmap / ExtentPoolDestroy
                asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
                asm.mov_store64(Reg::R8, 16, Reg::Rcx);
            }
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.jmp(done);
            asm.bind_label(ret_eperm);
            asm.mov_ri64(Reg::Rax, EPERM);
            asm.jmp(done);
            asm.bind_label(ret_ebusy);
            asm.mov_ri64(Reg::Rax, EBUSY);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 208);
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::ExtentUnmap { dst, pool, slot, .. } => {
            const EINVAL: u64 = (-22i64) as u64;
            asm.sub_ri32(Reg::Rsp, 32);
            let r0 = layout.read_gpr(asm, *pool, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, *slot, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let ret_einval = asm.new_label();
            let check_fd = asm.new_label();
            let ok_zero = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load64(Reg::R9, Reg::R8, 0);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 8);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, ret_einval);
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, 24, true);
            asm.add_rr(Reg::R8, Reg::Rcx);
            asm.add_ri32(Reg::R8, 16);
            asm.mov_store64(Reg::Rsp, 16, Reg::R8);
            asm.mov_load64(Reg::Rdi, Reg::R8, 0);
            asm.mov_load64(Reg::Rsi, Reg::R8, 8);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 0, Reg::Rax);
            asm.mov_store64(Reg::R8, 8, Reg::Rax);
            asm.test_rr(Reg::Rdi, Reg::Rdi);
            asm.jcc(Cond::E, check_fd);
            asm.mov_ri64(Reg::Rax, 11); // SYS_munmap
            asm.syscall();
            asm.bind_label(check_fd);
            asm.mov_load64(Reg::R8, Reg::Rsp, 16);
            asm.mov_load64(Reg::Rdi, Reg::R8, 16);
            asm.mov_ri64(Reg::Rax, u64::MAX);
            asm.mov_store64(Reg::R8, 16, Reg::Rax);
            asm.test_rr(Reg::Rdi, Reg::Rdi);
            asm.jcc(Cond::L, ok_zero);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.bind_label(ok_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::ExtentSlice { dst, len_dst, pool, slot, off, len, .. } => {
            let pr = layout.read_gpr(asm, *pool, Reg::R8);
            if pr != Reg::R8 { asm.mov_rr(Reg::R8, pr); }
            let sr = layout.read_gpr(asm, *slot, Reg::Rcx);
            if sr != Reg::Rcx { asm.mov_rr(Reg::Rcx, sr); }
            let or = layout.read_gpr(asm, *off, Reg::R9);
            if or != Reg::R9 { asm.mov_rr(Reg::R9, or); }
            let lr = layout.read_gpr(asm, *len, Reg::Rdx);
            if lr != Reg::Rdx { asm.mov_rr(Reg::Rdx, lr); }
            let trap = asm.new_label();
            let ok = asm.new_label();
            // slot < max_slots
            asm.mov_load64(Reg::Rax, Reg::R8, 0);
            asm.cmp_rr(Reg::Rcx, Reg::Rax);
            asm.jcc(Cond::Ae, trap);
            // slot_ptr = pool + 16 + slot * 24
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, 24, true);
            asm.add_rr(Reg::R8, Reg::Rcx);
            asm.add_ri32(Reg::R8, 16);
            asm.mov_load64(Reg::Rax, Reg::R8, 0);  // base
            asm.mov_load64(Reg::R11, Reg::R8, 8);  // sl_len
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, trap);
            // off <= sl_len && len <= sl_len - off
            asm.cmp_rr(Reg::R9, Reg::R11);
            asm.jcc(Cond::A, trap);
            asm.sub_rr(Reg::R11, Reg::R9);
            asm.cmp_rr(Reg::Rdx, Reg::R11);
            asm.jcc(Cond::Be, ok);
            asm.bind_label(trap);
            asm.ud2();
            asm.bind_label(ok);
            asm.add_rr(Reg::Rax, Reg::R9); // base + off
            if let Some(&loff) = layout.len_slot.get(dst) {
                asm.mov_store64(Reg::Rbp, loff, Reg::Rdx);
            }
            layout.write_gpr(asm, *len_dst, Reg::Rdx);
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::ArrayInit { dst, elem, len, elems, repeat } => {
            let base_off = layout.slot_off[*dst as usize];
            let eb = elem.byte_size();
            let total_bytes = ty_agg_bytes(&MirType::Array { elem: *elem, len: *len }, module);
            // Zero tail padding qword so struct/array raw copies are 100% deterministic
            if (*len as usize) * (eb as usize) < total_bytes {
                asm.xor_rr32(Reg::Rax, Reg::Rax);
                asm.mov_store64(Reg::Rbp, base_off + (total_bytes as i32) - 8, Reg::Rax);
            }
            if *repeat {
                let ev = *elems.first().ok_or("ArrayInit repeat missing value")?;
                match elem {
                    PrimType::F32 => {
                        let x = layout.read_xmm(asm, ev, false, 0);
                        asm.movd_r_x(Reg::Rax, x);
                    }
                    PrimType::F64 => {
                        let x = layout.read_xmm(asm, ev, true, 0);
                        asm.movq_r_x(Reg::Rax, x);
                    }
                    _ => {
                        let r = layout.read_gpr(asm, ev, Reg::Rax);
                        if r != Reg::Rax { asm.mov_rr(Reg::Rax, r); }
                    }
                }
                asm.lea_disp(Reg::Rdx, Reg::Rbp, base_off);
                asm.xor_rr32(Reg::Rcx, Reg::Rcx);
                let lp = asm.new_label();
                asm.bind_label(lp);
                asm.mov_store_sib(Reg::Rdx, Reg::Rcx, eb as u8, Reg::Rax, eb);
                asm.add_ri32(Reg::Rcx, 1);
                asm.cmp_ri32(Reg::Rcx, *len as i32);
                asm.jcc(Cond::B, lp);
            } else {
                for (i, &ev) in elems.iter().enumerate() {
                    let off = base_off + (i as i32) * (eb as i32);
                    match elem {
                        PrimType::F32 => {
                            let x = layout.read_xmm(asm, ev, false, 0);
                            asm.movss_store(Reg::Rbp, off, x);
                        }
                        PrimType::F64 => {
                            let x = layout.read_xmm(asm, ev, true, 0);
                            asm.movsd_store(Reg::Rbp, off, x);
                        }
                        _ => {
                            let r = layout.read_gpr(asm, ev, Reg::Rax);
                            match eb {
                                1 => asm.mov_store8_disp(Reg::Rbp, off, r),
                                4 => asm.mov_store32(Reg::Rbp, off, r),
                                _ => asm.mov_store64(Reg::Rbp, off, r),
                            }
                        }
                    }
                }
            }
        }
        MirInst::ArrayLoad { dst, base, index, elem, len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ArrayLoad".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ArrayLoad index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let base_off = layout.slot_off[*base as usize];
            let eb = elem.byte_size();
            // Wave-27 (`X86-027` P0-4): Fold constant-index `ArrayLoad` directly to `[rbp + base_off + k*eb]` (0 lea/mov/cmp)!
            if let Some(iv) = layout.const_imm[*index as usize] {
                if iv < (*len as u64) {
                    let disp = base_off + (iv as i32) * (eb as i32);
                    if *elem == PrimType::F32 {
                        if let Some(x) = layout.xmm_map[*dst as usize] {
                            asm.movss_load(x, Reg::Rbp, disp);
                        } else {
                            asm.mov_load32(Reg::Rdx, Reg::Rbp, disp);
                            layout.write_gpr(asm, *dst, Reg::Rdx);
                        }
                    } else if *elem == PrimType::F64 {
                        if let Some(x) = layout.xmm_map[*dst as usize] {
                            asm.movsd_load(x, Reg::Rbp, disp);
                        } else {
                            asm.mov_load64(Reg::Rdx, Reg::Rbp, disp);
                            layout.write_gpr(asm, *dst, Reg::Rdx);
                        }
                    } else {
                        let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                        match eb {
                            1 => asm.movzx_load8_disp(target, Reg::Rbp, disp),
                            2 => asm.movzx_load16_disp(target, Reg::Rbp, disp),
                            4 => asm.mov_load32(target, Reg::Rbp, disp),
                            _ => asm.mov_load64(target, Reg::Rbp, disp),
                        }
                        if layout.reg_map[*dst as usize].is_none() {
                            layout.write_gpr(asm, *dst, target);
                        } else if *elem == PrimType::U8 {
                            zbf.mark_u8(target);
                        } else if *elem == PrimType::U32 {
                            zbf.mark_u32(target);
                        }
                    }
                    return Ok(());
                }
            }
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let ok = asm.new_label();
                asm.cmp_ri32(ireg, *len as i32);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            asm.lea_disp(Reg::Rax, Reg::Rbp, base_off);
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movss_load_sib(x, Reg::Rax, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, Reg::Rax, ireg, 4, 4);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movsd_load_sib(x, Reg::Rax, ireg);
                } else {
                    asm.mov_load_sib(Reg::Rdx, Reg::Rax, ireg, 8, 8);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                asm.mov_load_sib(target, Reg::Rax, ireg, eb as u8, eb);
                if layout.reg_map[*dst as usize].is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            }
        }
        MirInst::ArrayStore { base, index, val, elem, len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ArrayStore".into());
            }
            if f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ArrayStore index must be U64, got {:?}", f.vreg_types[*index as usize]));
            }
            let base_off = layout.slot_off[*base as usize];
            let eb = elem.byte_size();
            // Wave-27 (`X86-027` P0-4): Fold constant-index `ArrayStore` directly to `[rbp + base_off + k*eb]`!
            if let Some(iv) = layout.const_imm[*index as usize] {
                if iv < (*len as u64) {
                    let disp = base_off + (iv as i32) * (eb as i32);
                    if *elem == PrimType::F32 {
                        if let Some(x) = layout.xmm_map[*val as usize] {
                            asm.movss_store(Reg::Rbp, disp, x);
                            return Ok(());
                        }
                    } else if *elem == PrimType::F64 {
                        if let Some(x) = layout.xmm_map[*val as usize] {
                            asm.movsd_store(Reg::Rbp, disp, x);
                            return Ok(());
                        }
                    }
                    let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                    match eb {
                        1 => asm.mov_store8_disp(Reg::Rbp, disp, vreg),
                        2 => asm.mov_store16_disp(Reg::Rbp, disp, vreg),
                        4 => asm.mov_store32(Reg::Rbp, disp, vreg),
                        _ => asm.mov_store64(Reg::Rbp, disp, vreg),
                    }
                    return Ok(());
                }
            }
            let ireg = layout.read_gpr(asm, *index, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let ok = asm.new_label();
                asm.cmp_ri32(ireg, *len as i32);
                asm.jcc(Cond::B, ok);
                asm.ud2();
                asm.bind_label(ok);
            }
            asm.lea_disp(Reg::Rax, Reg::Rbp, base_off);
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movss_store_sib(Reg::Rax, ireg, x);
                    return Ok(());
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movsd_store_sib(Reg::Rax, ireg, x);
                    return Ok(());
                }
            }
            let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
            asm.mov_store_sib(Reg::Rax, ireg, eb as u8, vreg, eb);
        }
        MirInst::TableArrayLoad { dst, base, row, index, elem, col, arr_len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven TableArrayLoad".into());
            }
            if f.vreg_types[*row as usize] != MirType::Prim(PrimType::U64)
                || f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64)
            {
                return Err("F06: TableArrayLoad row and index must be U64".into());
            }
            let rreg = layout.read_gpr(asm, *row, Reg::Rcx);
            if rreg != Reg::Rcx { asm.mov_rr(Reg::Rcx, rreg); }
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for TableArrayLoad".to_string())?;
                let ok1 = asm.new_label();
                asm.cmp_rm64(Reg::Rcx, Reg::Rbp, loff);
                asm.jcc(Cond::B, ok1);
                asm.ud2();
                asm.bind_label(ok1);
            }
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, *arr_len as i32, true);
            let ireg = layout.read_gpr(asm, *index, Reg::Rdx);
            if *bounds == BoundsProof::RuntimeChecked {
                let ok2 = asm.new_label();
                asm.cmp_ri32(ireg, *arr_len as i32);
                asm.jcc(Cond::B, ok2);
                asm.ud2();
                asm.bind_label(ok2);
            }
            asm.add_rr(Reg::Rcx, ireg);
            let breg = load_base_ptr(asm, layout, *base, Some(*col), Reg::Rax);
            let eb = elem.byte_size();
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movss_load_sib(x, breg, Reg::Rcx);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, Reg::Rcx, 4, 4);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*dst as usize] {
                    asm.movsd_load_sib(x, breg, Reg::Rcx);
                } else {
                    asm.mov_load_sib(Reg::Rdx, breg, Reg::Rcx, 8, 8);
                    layout.write_gpr(asm, *dst, Reg::Rdx);
                }
            } else {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
                asm.mov_load_sib(target, breg, Reg::Rcx, eb as u8, eb);
                if layout.reg_map[*dst as usize].is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            }
        }
        MirInst::TableArrayStore { base, row, index, val, elem, col, arr_len, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven TableArrayStore".into());
            }
            if f.vreg_types[*row as usize] != MirType::Prim(PrimType::U64)
                || f.vreg_types[*index as usize] != MirType::Prim(PrimType::U64)
            {
                return Err("F06: TableArrayStore row and index must be U64".into());
            }
            let rreg = layout.read_gpr(asm, *row, Reg::Rcx);
            if rreg != Reg::Rcx { asm.mov_rr(Reg::Rcx, rreg); }
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for TableArrayStore".to_string())?;
                let ok1 = asm.new_label();
                asm.cmp_rm64(Reg::Rcx, Reg::Rbp, loff);
                asm.jcc(Cond::B, ok1);
                asm.ud2();
                asm.bind_label(ok1);
            }
            asm.imul_rri32(Reg::Rcx, Reg::Rcx, *arr_len as i32, true);
            let ireg = layout.read_gpr(asm, *index, Reg::Rdx);
            if *bounds == BoundsProof::RuntimeChecked {
                let ok2 = asm.new_label();
                asm.cmp_ri32(ireg, *arr_len as i32);
                asm.jcc(Cond::B, ok2);
                asm.ud2();
                asm.bind_label(ok2);
            }
            asm.add_rr(Reg::Rcx, ireg);
            let breg = load_base_ptr(asm, layout, *base, Some(*col), Reg::Rax);
            let eb = elem.byte_size();
            if *elem == PrimType::F32 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movss_store_sib(breg, Reg::Rcx, x);
                    return Ok(());
                }
            } else if *elem == PrimType::F64 {
                if let Some(x) = layout.xmm_map[*val as usize] {
                    asm.movsd_store_sib(breg, Reg::Rcx, x);
                    return Ok(());
                }
            }
            let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
            asm.mov_store_sib(breg, Reg::Rcx, eb as u8, vreg, eb);
        }
        MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.lea_rip_rodata(target, *rodata_id);
            if layout.reg_map[*dst as usize].is_none() {
                layout.write_gpr(asm, *dst, target);
            }
            asm.mov_ri64(Reg::Rcx, *len);
            if let Some(&loff) = layout.len_slot.get(dst) {
                asm.mov_store64(Reg::Rbp, loff, Reg::Rcx);
            }
            layout.write_gpr(asm, *len_dst, Reg::Rcx);
        }
        MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SubSlice".into());
            }
            let &base_loff = layout
                .len_slot
                .get(base)
                .ok_or_else(|| format!("SubSlice missing len_slot for base v{}", base))?;
            let &dst_loff = layout
                .len_slot
                .get(dst)
                .ok_or_else(|| format!("SubSlice missing len_slot for dst v{}", dst))?;
            let eb = elem.byte_size() as u64;
            let b_r = layout.read_gpr(asm, *base, Reg::Rax);
            if b_r != Reg::Rax { asm.mov_rr(Reg::Rax, b_r); }
            let lo_r = layout.read_gpr(asm, *lo, Reg::Rcx);
            if lo_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, lo_r); }
            let hi_r = layout.read_gpr(asm, *hi, Reg::Rdx);
            if hi_r != Reg::Rdx { asm.mov_rr(Reg::Rdx, hi_r); }

            if *bounds == BoundsProof::RuntimeChecked {
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.cmp_rr(Reg::Rcx, Reg::Rdx);
                asm.jcc(Cond::A, trap); // lo > hi => trap
                asm.mov_load64(Reg::Rax, Reg::Rbp, base_loff);
                asm.cmp_rr(Reg::Rdx, Reg::Rax);
                asm.jcc(Cond::Be, ok); // hi <= base.len => ok
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
                // Reload base ptr into rax after len comparison
                let b_r2 = layout.read_gpr(asm, *base, Reg::Rax);
                if b_r2 != Reg::Rax { asm.mov_rr(Reg::Rax, b_r2); }
            }
            // sub_len = hi - lo (stored in rdx)
            asm.sub_rr(Reg::Rdx, Reg::Rcx);
            // ptr = base_ptr + lo * elem_bytes
            if eb == 4 {
                asm.shift_imm(4, Reg::Rcx, 2, true);
            } else if eb == 8 {
                asm.shift_imm(4, Reg::Rcx, 3, true);
            }
            asm.add_rr(Reg::Rax, Reg::Rcx);
            layout.write_gpr(asm, *dst, Reg::Rax);
            asm.mov_store64(Reg::Rbp, dst_loff, Reg::Rdx);
            layout.write_gpr(asm, *len_dst, Reg::Rdx);
        }
        MirInst::OsCall { dst, op, args, .. } => {
            emit_os_call(asm, layout, *op, args, *dst)?;
        }
        MirInst::Atomic { dst, op, buf, idx, val, desired, bounds, .. } => {
            match op {
                AtomicOp::Fence => {
                    asm.mfence();
                }
                _ => {
                    let b = buf.ok_or("Atomic missing buf")?;
                    let i = idx.ok_or("Atomic missing idx")?;
                    let is_u64 = matches!(op, AtomicOp::LoadU64 | AtomicOp::StoreU64 | AtomicOp::FetchAddU64 | AtomicOp::CasU64);
                    // Load base ptr into R8, idx into R9; emit dynamic bounds trap if unproven
                    let br = layout.read_gpr(asm, b, Reg::R8);
                    if br != Reg::R8 { asm.mov_rr(Reg::R8, br); }
                    let ir = layout.read_gpr(asm, i, Reg::R9);
                    if ir != Reg::R9 { asm.mov_rr(Reg::R9, ir); }
                    if *bounds != BoundsProof::StaticProven {
                        let loff = *layout.len_slot.get(&b).ok_or("Atomic missing len_slot")?;
                        let lbl_ok = asm.new_label();
                        asm.mov_load64(Reg::R10, Reg::Rbp, loff);
                        asm.cmp_rr(Reg::R9, Reg::R10);
                        asm.jcc(Cond::B, lbl_ok);
                        asm.ud2();
                        asm.bind_label(lbl_ok);
                    }
                    // Compute element address in R8 = base + idx * (4 or 8)
                    asm.shift_imm(4, Reg::R9, if is_u64 { 3 } else { 2 }, true);
                    asm.add_rr(Reg::R8, Reg::R9);
                    match op {
                        AtomicOp::LoadU32 => {
                            asm.mov_load32(Reg::Rax, Reg::R8, 0);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::LoadU64 => {
                            asm.mov_load64(Reg::Rax, Reg::R8, 0);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::StoreU32 => {
                            let vr = layout.read_gpr(asm, val.ok_or("Atomic StoreU32 missing val")?, Reg::Rax);
                            asm.mov_store32(Reg::R8, 0, vr);
                            asm.mfence();
                        }
                        AtomicOp::StoreU64 => {
                            let vr = layout.read_gpr(asm, val.ok_or("Atomic StoreU64 missing val")?, Reg::Rax);
                            asm.mov_store64(Reg::R8, 0, vr);
                            asm.mfence();
                        }
                        AtomicOp::FetchAddU32 => {
                            let vr = layout.read_gpr(asm, val.ok_or("Atomic FetchAddU32 missing val")?, Reg::Rax);
                            if vr != Reg::Rax { asm.mov_rr32(Reg::Rax, vr); }
                            asm.lock_xadd_m32(Reg::R8, 0, Reg::Rax);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::FetchAddU64 => {
                            let vr = layout.read_gpr(asm, val.ok_or("Atomic FetchAddU64 missing val")?, Reg::Rax);
                            if vr != Reg::Rax { asm.mov_rr(Reg::Rax, vr); }
                            asm.lock_xadd_m64(Reg::R8, 0, Reg::Rax);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::CasU32 => {
                            let er = layout.read_gpr(asm, val.ok_or("Atomic CasU32 missing expected")?, Reg::Rax);
                            if er != Reg::Rax { asm.mov_rr32(Reg::Rax, er); }
                            let dr = layout.read_gpr(asm, desired.ok_or("Atomic CasU32 missing desired")?, Reg::Rcx);
                            if dr != Reg::Rcx { asm.mov_rr32(Reg::Rcx, dr); }
                            asm.lock_cmpxchg_m32(Reg::R8, 0, Reg::Rcx);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::CasU64 => {
                            let er = layout.read_gpr(asm, val.ok_or("Atomic CasU64 missing expected")?, Reg::Rax);
                            if er != Reg::Rax { asm.mov_rr(Reg::Rax, er); }
                            let dr = layout.read_gpr(asm, desired.ok_or("Atomic CasU64 missing desired")?, Reg::Rcx);
                            if dr != Reg::Rcx { asm.mov_rr(Reg::Rcx, dr); }
                            asm.lock_cmpxchg_m64(Reg::R8, 0, Reg::Rcx);
                            if let Some(d) = dst { layout.write_gpr(asm, *d, Reg::Rax); }
                        }
                        AtomicOp::Fence => unreachable!(),
                    }
                }
            }
        }
        MirInst::AggregateMake { dst, fields, ty } => {
            let base_off = layout.slot_off[*dst as usize];
            for (idx, &fvr) in fields.iter().enumerate() {
                let f_off = base_off + agg_field_byte_offset(ty, idx, module)? as i32;
                let fty = &f.vreg_types[fvr as usize];
                match fty {
                    MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                        let pr = layout.read_gpr(asm, fvr, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, f_off, pr);
                        let &loff = layout.len_slot.get(&fvr)
                            .ok_or_else(|| format!("AggregateMake missing len_slot for v{}", fvr))?;
                        asm.mov_load64(Reg::Rcx, Reg::Rbp, loff);
                        asm.mov_store64(Reg::Rbp, f_off + 8, Reg::Rcx);
                    }
                    MirType::Prim(PrimType::F32) => {
                        let x = layout.read_xmm(asm, fvr, false, 0);
                        asm.movss_store(Reg::Rbp, f_off, x);
                    }
                    MirType::Prim(PrimType::F64) => {
                        let x = layout.read_xmm(asm, fvr, true, 0);
                        asm.movsd_store(Reg::Rbp, f_off, x);
                    }
                    MirType::Simd(st) => {
                        let use_zmm = simd_use_zmm(cpu, features, *st, "AggregateMake Simd")?;
                        *used_avx = true;
                        let r = layout.read_vec(asm, fvr, use_zmm, 0);
                        if use_zmm { asm.vmovups_store_disp_zmm(Reg::Rbp, f_off, r); }
                        else { asm.vmovups_store_disp_ymm(Reg::Rbp, f_off, r); }
                    }
                    t if is_agg_ty(t, module) => {
                        let bytes = ty_agg_bytes(t, module);
                        emit_memcpy_words(asm, Reg::Rbp, f_off, Reg::Rbp, layout.slot_off[fvr as usize], bytes);
                    }
                    _ => {
                        let sr = layout.read_gpr(asm, fvr, Reg::Rax);
                        asm.mov_store64(Reg::Rbp, f_off, sr);
                    }
                }
            }
        }
        MirInst::AggregateGet { dst, agg, field_idx, ty } => {
            let agg_ty = &f.vreg_types[*agg as usize];
            let f_off = layout.slot_off[*agg as usize] + agg_field_byte_offset(agg_ty, *field_idx as usize, module)? as i32;
            match ty {
                MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. } => {
                    asm.mov_load64(Reg::Rax, Reg::Rbp, f_off);
                    layout.write_gpr(asm, *dst, Reg::Rax);
                    if let Some(&dloff) = layout.len_slot.get(dst) {
                        asm.mov_load64(Reg::Rcx, Reg::Rbp, f_off + 8);
                        asm.mov_store64(Reg::Rbp, dloff, Reg::Rcx);
                    }
                }
                MirType::Prim(PrimType::F32) => {
                    asm.movss_load(0, Reg::Rbp, f_off);
                    layout.write_xmm(asm, *dst, false, 0);
                }
                MirType::Prim(PrimType::F64) => {
                    asm.movsd_load(0, Reg::Rbp, f_off);
                    layout.write_xmm(asm, *dst, true, 0);
                }
                MirType::Simd(st) => {
                    let use_zmm = simd_use_zmm(cpu, features, *st, "AggregateGet Simd")?;
                    *used_avx = true;
                    let target = layout.xmm_map[*dst as usize].unwrap_or(0);
                    if use_zmm { asm.vmovups_load_disp_zmm(target, Reg::Rbp, f_off); }
                    else { asm.vmovups_load_disp_ymm(target, Reg::Rbp, f_off); }
                    if layout.xmm_map[*dst as usize].is_none() {
                        layout.write_vec(asm, *dst, use_zmm, target);
                    }
                }
                t if is_agg_ty(t, module) => {
                    let bytes = ty_agg_bytes(t, module);
                    emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*dst as usize], Reg::Rbp, f_off, bytes);
                }
                _ => {
                    let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                    asm.mov_load64(target, Reg::Rbp, f_off);
                    if layout.reg_map[*dst as usize].is_none() {
                        layout.write_gpr(asm, *dst, target);
                    }
                }
            }
        }
        MirInst::InoutWriteBack { param, val, ty } => {
            if is_agg_ty(ty, module) {
                let bytes = ty_agg_bytes(ty, module);
                // Update local param copy AND write back directly through caller's inout pointer!
                emit_memcpy_words(asm, Reg::Rbp, layout.slot_off[*param as usize], Reg::Rbp, layout.slot_off[*val as usize], bytes);
                if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                    asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                    emit_memcpy_words(asm, Reg::Rcx, 0, Reg::Rbp, layout.slot_off[*val as usize], bytes);
                }
            } else {
                // v0.4 (Issue #2) + v0.10 (A4): Width-exact scalar/unit-enum inout write-back
                // (never smashes 4-7 adjacent caller bytes through narrow C pointers!).
                match ty {
                    MirType::Prim(PrimType::F32) => {
                        let x = layout.read_xmm(asm, *val, false, 0);
                        asm.movss_store(Reg::Rbp, layout.slot_off[*param as usize], x);
                        if let Some(px) = layout.xmm_map[*param as usize] {
                            asm.movaps_rr_xmm(px, x);
                        }
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            asm.movss_store(Reg::Rcx, 0, x);
                        }
                    }
                    MirType::Prim(PrimType::F64) => {
                        let x = layout.read_xmm(asm, *val, true, 0);
                        asm.movsd_store(Reg::Rbp, layout.slot_off[*param as usize], x);
                        if let Some(px) = layout.xmm_map[*param as usize] {
                            asm.movaps_rr_xmm(px, x);
                        }
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            asm.movsd_store(Reg::Rcx, 0, x);
                        }
                    }
                    _ => {
                        let r = layout.read_gpr(asm, *val, Reg::Rax);
                        emit_typed_mem_store(asm, Reg::Rbp, layout.slot_off[*param as usize], r, ty);
                        if let Some(pr) = layout.reg_map[*param as usize] {
                            asm.mov_rr(pr, r);
                        }
                        if let Some(&ptr_off) = layout.inout_ptr_slot.get(param) {
                            asm.mov_load64(Reg::Rcx, Reg::Rbp, ptr_off);
                            emit_typed_mem_store(asm, Reg::Rcx, 0, r, ty);
                        }
                    }
                }
            }
        }
        MirInst::ByteLoadLe { dst, base, byte_off, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteLoadLe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteLoadLe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteLoadLe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_dst = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*dst as usize] != MirType::Prim(expected_dst) {
                return Err(format!("F06: ByteLoadLe width {} dst must be {:?}, got {:?}", width, expected_dst, f.vreg_types[*dst as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let const_disp = if *bounds == BoundsProof::StaticProven {
                layout.const_imm.get(*byte_off as usize).and_then(|&v| v).filter(|&v| v <= i32::MAX as u64).map(|v| v as i32)
            } else {
                None
            };
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
            if let Some(disp) = const_disp {
                match *width {
                    2 => asm.movzx_load16_disp(target, breg, disp),
                    4 => asm.mov_load32(target, breg, disp),
                    8 => asm.mov_load64(target, breg, disp),
                    _ => unreachable!(),
                }
            } else {
                let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
                if *bounds != BoundsProof::StaticProven {
                    let &loff = layout.len_slot.get(base)
                        .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteLoadLe".to_string())?;
                    let ok = asm.new_label();
                    let trap = asm.new_label();
                    // Wrap-safe bounds check: NEVER `add off, width`!
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(oreg, Reg::Rdx);
                    asm.jcc(Cond::A, trap); // off > len => trap
                    asm.sub_rr(Reg::Rdx, oreg); // rdx = len - off >= 0
                    asm.cmp_ri32(Reg::Rdx, *width as i32);
                    asm.jcc(Cond::Ae, ok); // len - off >= width => ok
                    asm.bind_label(trap);
                    asm.ud2();
                    asm.bind_label(ok);
                }
                match *width {
                    2 => asm.movzx_load16_sib(target, breg, oreg),
                    4 => asm.mov_load_sib(target, breg, oreg, 1, 4),
                    8 => asm.mov_load_sib(target, breg, oreg, 1, 8),
                    _ => unreachable!(),
                }
            }
            if layout.reg_map[*dst as usize].is_none() {
                layout.write_gpr(asm, *dst, target);
            }
        }
        MirInst::ByteStoreLe { base, byte_off, val, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteStoreLe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteStoreLe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteStoreLe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_val = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*val as usize] != MirType::Prim(expected_val) {
                return Err(format!("F06: ByteStoreLe width {} val must be {:?}, got {:?}", width, expected_val, f.vreg_types[*val as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let const_disp = if *bounds == BoundsProof::StaticProven {
                layout.const_imm.get(*byte_off as usize).and_then(|&v| v).filter(|&v| v <= i32::MAX as u64).map(|v| v as i32)
            } else {
                None
            };
            if let Some(disp) = const_disp {
                let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                match *width {
                    2 => asm.mov_store16_disp(breg, disp, vreg),
                    4 => asm.mov_store32(breg, disp, vreg),
                    8 => asm.mov_store64(breg, disp, vreg),
                    _ => unreachable!(),
                }
            } else {
                let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
                if *bounds != BoundsProof::StaticProven {
                    let &loff = layout.len_slot.get(base)
                        .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteStoreLe".to_string())?;
                    let ok = asm.new_label();
                    let trap = asm.new_label();
                    // Wrap-safe bounds check: NEVER `add off, width`!
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(oreg, Reg::Rdx);
                    asm.jcc(Cond::A, trap); // off > len => trap
                    asm.sub_rr(Reg::Rdx, oreg); // rdx = len - off >= 0
                    asm.cmp_ri32(Reg::Rdx, *width as i32);
                    asm.jcc(Cond::Ae, ok); // len - off >= width => ok
                    asm.bind_label(trap);
                    asm.ud2();
                    asm.bind_label(ok);
                }
                let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                match *width {
                    2 => asm.mov_store16_sib(breg, oreg, vreg),
                    4 => asm.mov_store_sib(breg, oreg, 1, vreg, 4),
                    8 => asm.mov_store_sib(breg, oreg, 1, vreg, 8),
                    _ => unreachable!(),
                }
            }
        }
        MirInst::BitRot { dst, val, count, is_left, is_u64 } => {
            let vreg = layout.read_gpr(asm, *val, Reg::Rax);
            let dreg_opt = layout.reg_map[*dst as usize];
            if let Some(cv) = layout.const_imm[*count as usize] {
                let sh = (cv & if *is_u64 { 63 } else { 31 }) as u8;
                let target = dreg_opt.unwrap_or(Reg::Rax);
                if *is_u64 {
                    asm.mov_rr(target, vreg);
                } else if sh == 0 || target != vreg {
                    asm.mov_rr32(target, vreg);
                }
                if sh != 0 {
                    if *is_left {
                        asm.rol_imm(target, sh, *is_u64);
                    } else {
                        asm.ror_imm(target, sh, *is_u64);
                    }
                }
                if dreg_opt.is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            } else {
                // Runtime rotate count: safely handle `dst == count` aliasing and guarantee 32-bit zero-extension!
                let creg = layout.read_gpr(asm, *count, Reg::Rcx);
                let target = match dreg_opt {
                    Some(d) if d != creg => d,
                    _ => Reg::Rax,
                };
                asm.mov_rr(Reg::Rcx, creg);
                if *is_u64 {
                    asm.mov_rr(target, vreg);
                } else {
                    asm.mov_rr32(target, vreg);
                }
                if *is_left {
                    asm.rol_cl(target, *is_u64);
                } else {
                    asm.ror_cl(target, *is_u64);
                }
                layout.write_gpr(asm, *dst, target);
            }
        }
        MirInst::ByteLoadBe { dst, base, byte_off, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteLoadBe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteLoadBe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteLoadBe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_dst = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*dst as usize] != MirType::Prim(expected_dst) {
                return Err(format!("F06: ByteLoadBe width {} dst must be {:?}, got {:?}", width, expected_dst, f.vreg_types[*dst as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let const_disp = if *bounds == BoundsProof::StaticProven {
                layout.const_imm.get(*byte_off as usize).and_then(|&v| v).filter(|&v| v <= i32::MAX as u64).map(|v| v as i32)
            } else {
                None
            };
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rdx);
            if let Some(disp) = const_disp {
                match *width {
                    2 => {
                        asm.movzx_load16_disp(target, breg, disp);
                        asm.rol16_imm8(target, 8);
                    }
                    4 => {
                        asm.mov_load32(target, breg, disp);
                        asm.bswap32(target);
                    }
                    8 => {
                        asm.mov_load64(target, breg, disp);
                        asm.bswap64(target);
                    }
                    _ => unreachable!(),
                }
            } else {
                let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
                if *bounds != BoundsProof::StaticProven {
                    let &loff = layout.len_slot.get(base)
                        .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteLoadBe".to_string())?;
                    let ok = asm.new_label();
                    let trap = asm.new_label();
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(oreg, Reg::Rdx);
                    asm.jcc(Cond::A, trap);
                    asm.sub_rr(Reg::Rdx, oreg);
                    asm.cmp_ri32(Reg::Rdx, *width as i32);
                    asm.jcc(Cond::Ae, ok);
                    asm.bind_label(trap);
                    asm.ud2();
                    asm.bind_label(ok);
                }
                match *width {
                    2 => {
                        asm.movzx_load16_sib(target, breg, oreg);
                        asm.rol16_imm8(target, 8);
                    }
                    4 => {
                        asm.mov_load_sib(target, breg, oreg, 1, 4);
                        asm.bswap32(target);
                    }
                    8 => {
                        asm.mov_load_sib(target, breg, oreg, 1, 8);
                        asm.bswap64(target);
                    }
                    _ => unreachable!(),
                }
            }
            if layout.reg_map[*dst as usize].is_none() {
                layout.write_gpr(asm, *dst, target);
            }
        }
        MirInst::ByteStoreBe { base, byte_off, val, width, bounds, .. } => {
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven ByteStoreBe".into());
            }
            if !matches!(*width, 2 | 4 | 8) {
                return Err(format!("F03: invalid ByteStoreBe width {}", width));
            }
            if f.vreg_types[*byte_off as usize] != MirType::Prim(PrimType::U64) {
                return Err(format!("F06: ByteStoreBe byte_off must be U64, got {:?}", f.vreg_types[*byte_off as usize]));
            }
            let expected_val = if *width == 8 { PrimType::U64 } else { PrimType::U32 };
            if f.vreg_types[*val as usize] != MirType::Prim(expected_val) {
                return Err(format!("F06: ByteStoreBe width {} val must be {:?}, got {:?}", width, expected_val, f.vreg_types[*val as usize]));
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let const_disp = if *bounds == BoundsProof::StaticProven {
                layout.const_imm.get(*byte_off as usize).and_then(|&v| v).filter(|&v| v <= i32::MAX as u64).map(|v| v as i32)
            } else {
                None
            };
            if let Some(disp) = const_disp {
                let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                if vreg != Reg::Rdx { asm.mov_rr(Reg::Rdx, vreg); }
                match *width {
                    2 => {
                        asm.rol16_imm8(Reg::Rdx, 8);
                        asm.mov_store16_disp(breg, disp, Reg::Rdx);
                    }
                    4 => {
                        asm.bswap32(Reg::Rdx);
                        asm.mov_store32(breg, disp, Reg::Rdx);
                    }
                    8 => {
                        asm.bswap64(Reg::Rdx);
                        asm.mov_store64(breg, disp, Reg::Rdx);
                    }
                    _ => unreachable!(),
                }
            } else {
                let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
                if *bounds != BoundsProof::StaticProven {
                    let &loff = layout.len_slot.get(base)
                        .ok_or_else(|| "F15: missing len_slot for RuntimeChecked ByteStoreBe".to_string())?;
                    let ok = asm.new_label();
                    let trap = asm.new_label();
                    asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                    asm.cmp_rr(oreg, Reg::Rdx);
                    asm.jcc(Cond::A, trap);
                    asm.sub_rr(Reg::Rdx, oreg);
                    asm.cmp_ri32(Reg::Rdx, *width as i32);
                    asm.jcc(Cond::Ae, ok);
                    asm.bind_label(trap);
                    asm.ud2();
                    asm.bind_label(ok);
                }
                let vreg = layout.read_gpr(asm, *val, Reg::Rdx);
                if vreg != Reg::Rdx {
                    asm.mov_rr(Reg::Rdx, vreg);
                }
                match *width {
                    2 => {
                        asm.rol16_imm8(Reg::Rdx, 8);
                        asm.mov_store16_sib(breg, oreg, Reg::Rdx);
                    }
                    4 => {
                        asm.bswap32(Reg::Rdx);
                        asm.mov_store_sib(breg, oreg, 1, Reg::Rdx, 4);
                    }
                    8 => {
                        asm.bswap64(Reg::Rdx);
                        asm.mov_store_sib(breg, oreg, 1, Reg::Rdx, 8);
                    }
                    _ => unreachable!(),
                }
            }
        }
        MirInst::MulHiU64 { dst, lhs, rhs } => {
            let lreg = layout.read_gpr(asm, *lhs, Reg::Rax);
            if lreg != Reg::Rax { asm.mov_rr(Reg::Rax, lreg); }
            let rreg = layout.read_gpr(asm, *rhs, Reg::Rcx);
            asm.mul_r(rreg); // RDX:RAX = RAX * rreg
            layout.write_gpr(asm, *dst, Reg::Rdx);
        }
        MirInst::BitCtz64 { dst, src } => {
            // v0.10 (P-06): Single-insn `tzcnt` on AVX2/AVX-512 (BMI1), baseline `bsf + cmove 64` on pure Scalar!
            let sreg = layout.read_gpr(asm, *src, Reg::Rcx);
            if features.avx2 {
                let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                asm.tzcnt64(target, sreg);
                if layout.reg_map[*dst as usize].is_none() {
                    layout.write_gpr(asm, *dst, target);
                }
            } else {
                asm.bsf64(Reg::Rax, sreg);
                asm.mov_ri64(Reg::Rdx, 64);
                asm.test_rr(sreg, sreg);
                asm.cmovcc(Cond::E, Reg::Rax, Reg::Rdx);
                layout.write_gpr(asm, *dst, Reg::Rax);
            }
        }
        MirInst::BitCast { dst, src, from, to } => {
            // Zero-memory 1-instruction IEEE-754 XMM <-> GPR bitcast (`movd`/`movq`, pure SSE2+!).
            match (from, to) {
                (PrimType::F32, PrimType::U32) => {
                    let sx = layout.read_xmm(asm, *src, false, 0);
                    let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                    asm.movd_r_x(target, sx); // zero-extends 32-bit float bits into 64-bit GPR
                    if layout.reg_map[*dst as usize].is_none() {
                        layout.write_gpr(asm, *dst, target);
                    }
                }
                (PrimType::U32, PrimType::F32) => {
                    let sreg = layout.read_gpr(asm, *src, Reg::Rax);
                    let tx = layout.xmm_map[*dst as usize].unwrap_or(0);
                    asm.movd_x_r(tx, sreg);
                    if layout.xmm_map[*dst as usize].is_none() {
                        layout.write_xmm(asm, *dst, false, tx);
                    }
                }
                (PrimType::F64, PrimType::U64) => {
                    let sx = layout.read_xmm(asm, *src, true, 0);
                    let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
                    asm.movq_r_x(target, sx);
                    if layout.reg_map[*dst as usize].is_none() {
                        layout.write_gpr(asm, *dst, target);
                    }
                }
                (PrimType::U64, PrimType::F64) => {
                    let sreg = layout.read_gpr(asm, *src, Reg::Rax);
                    let tx = layout.xmm_map[*dst as usize].unwrap_or(0);
                    asm.movq_x_r(tx, sreg);
                    if layout.xmm_map[*dst as usize].is_none() {
                        layout.write_xmm(asm, *dst, true, tx);
                    }
                }
                _ => return Err(format!("F06: unsupported BitCast {:?} -> {:?}", from, to)),
            }
        }
        MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, bounds, .. } => {
            // v0.10 (P-06): Zero-MirType 64-byte equality bitmask (`u64` result in GPR)!
            // Bit-exact across RefEval == Scalar == AVX2 (2x32B vpmovmskb) == AVX-512BW (64B kmovq).
            if *bounds == BoundsProof::Unproven {
                return Err("F15: refusing to lower Unproven SimdEqMaskU8".into());
            }
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
            if *bounds == BoundsProof::RuntimeChecked {
                let &loff = layout.len_slot.get(base)
                    .ok_or_else(|| "F15: missing len_slot for RuntimeChecked SimdEqMaskU8".to_string())?;
                let trap = asm.new_label();
                let ok = asm.new_label();
                asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
                asm.cmp_rr(oreg, Reg::Rdx);
                asm.jcc(Cond::A, trap);
                asm.sub_rr(Reg::Rdx, oreg);
                asm.cmp_ri32(Reg::Rdx, 64);
                asm.jcc(Cond::Ae, ok);
                asm.bind_label(trap);
                asm.ud2();
                asm.bind_label(ok);
            }
            // Compute ptr = base + byte_off into Rcx (avoid clobbering breg/oreg when one is Rcx!)
            if oreg == Reg::Rcx {
                asm.add_rr(Reg::Rcx, breg);
            } else {
                asm.mov_rr(Reg::Rcx, breg);
                asm.add_rr(Reg::Rcx, oreg);
            }
            let nreg = layout.read_gpr(asm, *needle, Reg::Rdx);
            let emit_eq_avx512 = |asm: &mut X86Asm, nr: Reg, do_vzu: bool| {
                asm.vpbroadcastb_zmm_r32(0, nr);
                asm.vmovdqu64_load_disp_zmm(1, Reg::Rcx, 0);
                asm.vpcmpeqb_k_zmm_rr(1, 0, 1);
                asm.kmovq_rk(Reg::Rax, 1);
                if do_vzu { asm.vzeroupper(); }
            };
            let emit_eq_avx2 = |asm: &mut X86Asm, nr: Reg, do_vzu: bool| {
                asm.vmovd_x_r(0, nr);
                asm.vpbroadcastb_ymm_xmm(0, 0);
                asm.vmovdqu_load_disp_ymm(1, Reg::Rcx, 0);
                asm.vpcmpeqb_ymm_rr(1, 0, 1);
                asm.vpmovmskb_r32_ymm(Reg::Rax, 1);
                asm.vmovdqu_load_disp_ymm(2, Reg::Rcx, 32);
                asm.vpcmpeqb_ymm_rr(2, 0, 2);
                asm.vpmovmskb_r32_ymm(Reg::Rdx, 2);
                asm.shift_imm(4, Reg::Rdx, 32, true);
                asm.or_rr(Reg::Rax, Reg::Rdx);
                if do_vzu { asm.vzeroupper(); }
            };
            let emit_eq_scalar = |asm: &mut X86Asm, nr: Reg| {
                // Pure baseline x86-64 scalar fallback (zero SSE/AVX, preserves all allocatable GPRs!)
                if nr != Reg::Rdx { asm.mov_rr(Reg::Rdx, nr); }
                asm.and_ri32(Reg::Rdx, 0xFF);
                asm.push(Reg::Rsi);
                asm.push(Reg::Rdi);
                asm.xor_rr32(Reg::Rax, Reg::Rax);
                asm.mov_ri64(Reg::Rsi, 63);
                let lp = asm.new_label();
                asm.bind_label(lp);
                asm.shift_imm(4, Reg::Rax, 1, true); // rax <<= 1
                asm.mov_load_sib(Reg::Rdi, Reg::Rcx, Reg::Rsi, 1, 1);
                asm.cmp_rr32(Reg::Rdi, Reg::Rdx);
                let neq = asm.new_label();
                asm.jcc(Cond::Ne, neq);
                asm.or_ri32(Reg::Rax, 1);
                asm.bind_label(neq);
                asm.sub_ri32(Reg::Rsi, 1);
                asm.jcc(Cond::Ge, lp);
                asm.pop(Reg::Rdi);
                asm.pop(Reg::Rsi);
            };
            if features.dispatch {
                if nreg != Reg::Rdx { asm.mov_rr(Reg::Rdx, nreg); }
                let lbl_try_avx2 = asm.new_label();
                let lbl_sw = asm.new_label();
                let lbl_done = asm.new_label();
                asm.emit_load_dispatch_caps_rax_preserve();
                asm.test_al_imm8(2); // bit 1 = AVX-512BW
                asm.jcc(Cond::E, lbl_try_avx2);
                emit_eq_avx512(asm, Reg::Rdx, true);
                asm.jmp(lbl_done);
                asm.bind_label(lbl_try_avx2);
                asm.test_al_imm8(1); // bit 0 = AVX2
                asm.jcc(Cond::E, lbl_sw);
                emit_eq_avx2(asm, Reg::Rdx, true);
                asm.jmp(lbl_done);
                asm.bind_label(lbl_sw);
                emit_eq_scalar(asm, Reg::Rdx);
                asm.bind_label(lbl_done);
            } else if features.avx512 {
                *used_avx = true;
                emit_eq_avx512(asm, nreg, false);
            } else if features.avx2 {
                *used_avx = true;
                emit_eq_avx2(asm, nreg, false);
            } else {
                emit_eq_scalar(asm, nreg);
            }
            layout.write_gpr(asm, *dst, Reg::Rax);
        }
        MirInst::Prefetch { base, byte_off } => {
            // v0.10 (P-06): Single non-faulting `prefetcht0 [base + byte_off*1]` hint!
            let breg = layout.read_gpr(asm, *base, Reg::Rax);
            let oreg = layout.read_gpr(asm, *byte_off, Reg::Rcx);
            asm.prefetcht0_sib(breg, oreg);
        }
        MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, .. } => {
            let &dloff = layout.len_slot.get(dst_buf)
                .ok_or_else(|| "MemCopy missing dst_buf len_slot".to_string())?;
            let &sloff = layout.len_slot.get(src_buf)
                .ok_or_else(|| "MemCopy missing src_buf len_slot".to_string())?;
            emit_fast_memcopy(asm, layout, *dst, *dst_buf, dloff, *dst_off, *src_buf, sloff, *src_off, *len, cpu, used_avx);
        }
        MirInst::Sha256Compress { dst, st, data, off, blocks, .. } => {
            let &st_loff = layout.len_slot.get(st)
                .ok_or_else(|| "Sha256Compress missing st len_slot".to_string())?;
            let &data_loff = layout.len_slot.get(data)
                .ok_or_else(|| "Sha256Compress missing data len_slot".to_string())?;
            let ro_id = crypto_ro.sha256_ro_id
                .ok_or_else(|| "Sha256Compress missing static rodata table".to_string())?;
            // v0.10 (P-05): Zero upper YMM/ZMM before legacy-SSE SHA-NI to prevent Intel AVX->SSE stall!
            if *used_avx && (features.sha_ni || features.dispatch) {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::Rax);
            }
            emit_sha256_compress(asm, layout, *dst, *st, st_loff, *data, data_loff, *off, *blocks, ro_id, features);
        }
        MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
            let &k_loff = layout.len_slot.get(key)
                .ok_or_else(|| "ChaCha20Xor missing key len_slot".to_string())?;
            let &n_loff = layout.len_slot.get(nonce)
                .ok_or_else(|| "ChaCha20Xor missing nonce len_slot".to_string())?;
            let &in_loff = layout.len_slot.get(inp)
                .ok_or_else(|| "ChaCha20Xor missing inp len_slot".to_string())?;
            let &out_loff = layout.len_slot.get(out)
                .ok_or_else(|| "ChaCha20Xor missing out len_slot".to_string())?;
            let ro_id = crypto_ro.chacha20_ro_id
                .ok_or_else(|| "ChaCha20Xor missing static rodata table".to_string())?;
            emit_chacha20_xor(
                asm, layout, *dst,
                *key, k_loff, *nonce, n_loff, *counter,
                *inp, in_loff, *in_off, *out, out_loff, *out_off, *len,
                ro_id, features, used_avx,
            );
        }
        MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, .. } => {
            let &st_loff = layout.len_slot.get(st)
                .ok_or_else(|| "Poly1305Blocks missing st len_slot".to_string())?;
            let &data_loff = layout.len_slot.get(data)
                .ok_or_else(|| "Poly1305Blocks missing data len_slot".to_string())?;
            let const_blocks = layout.const_imm.get(*blocks as usize).copied().flatten();
            emit_poly1305_blocks(asm, layout, *dst, *st, st_loff, *data, data_loff, *off, *blocks, *hibit, const_blocks, features, used_avx);
        }
        MirInst::Crc32Slice { dst, seed, data, off, len, is_ieee, .. } => {
            let &data_loff = layout.len_slot.get(data)
                .ok_or_else(|| "Crc32Slice missing data len_slot".to_string())?;
            emit_crc32_slice(
                asm, layout, *dst, *seed, *data, data_loff, *off, *len, *is_ieee,
                crypto_ro.crc32_ieee_ro_id, features, used_avx,
            )?;
        }
        MirInst::AeadChaCha20Poly1305 {
            dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
            inp, in_off, len, out, out_off, tag, tag_off, is_open, ..
        } => {
            let &k_loff = layout.len_slot.get(key)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing key len_slot".to_string())?;
            let &n_loff = layout.len_slot.get(nonce)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing nonce len_slot".to_string())?;
            let &a_loff = layout.len_slot.get(aad)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing aad len_slot".to_string())?;
            let &in_loff = layout.len_slot.get(inp)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing inp len_slot".to_string())?;
            let &out_loff = layout.len_slot.get(out)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing out len_slot".to_string())?;
            let &t_loff = layout.len_slot.get(tag)
                .ok_or_else(|| "AeadChaCha20Poly1305 missing tag len_slot".to_string())?;
            let ro_id = crypto_ro.chacha20_ro_id
                .ok_or_else(|| "AeadChaCha20Poly1305 missing static rodata table".to_string())?;
            emit_aead_chacha20_poly1305(
                asm, layout, *dst,
                *key, k_loff, *key_off,
                *nonce, n_loff, *nonce_off,
                *aad, a_loff, *aad_off, *aad_len,
                *inp, in_loff, *in_off, *len,
                *out, out_loff, *out_off,
                *tag, t_loff, *tag_off,
                *is_open, ro_id, cpu, features, used_avx,
            );
        }
        MirInst::AesEnc { dst, state, state_off, rkey, rkey_off, .. }
        | MirInst::AesEncLast { dst, state, state_off, rkey, rkey_off, .. } => {
            let is_last = matches!(inst, MirInst::AesEncLast { .. });
            let &s_loff = layout.len_slot.get(state)
                .ok_or_else(|| "AesEnc missing state len_slot".to_string())?;
            let &k_loff = layout.len_slot.get(rkey)
                .ok_or_else(|| "AesEnc missing rkey len_slot".to_string())?;
            let ro_id = crypto_ro.aes_ro_id
                .ok_or_else(|| "AesEnc missing static aes rodata table".to_string())?;
            if *used_avx && (features.aes || features.dispatch) {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::Rax);
            }
            emit_aes_round(asm, layout, *dst, *state, s_loff, *state_off, *rkey, k_loff, *rkey_off, is_last, ro_id, features);
        }
        MirInst::AesKeyGen { dst, prev_key, prev_off, out_key, out_off, rcon, .. } => {
            let &p_loff = layout.len_slot.get(prev_key)
                .ok_or_else(|| "AesKeyGen missing prev_key len_slot".to_string())?;
            let &o_loff = layout.len_slot.get(out_key)
                .ok_or_else(|| "AesKeyGen missing out_key len_slot".to_string())?;
            let ro_id = crypto_ro.aes_ro_id
                .ok_or_else(|| "AesKeyGen missing static aes rodata table".to_string())?;
            if *used_avx && (features.aes || features.dispatch) {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::Rax);
            }
            emit_aes_keygen(asm, layout, *dst, *prev_key, p_loff, *prev_off, *out_key, o_loff, *out_off, *rcon, ro_id, features);
        }
        MirInst::VaesEnc4 { dst, blocks, blocks_off, rkey, rkey_off, is_last, .. } => {
            let &b_loff = layout.len_slot.get(blocks)
                .ok_or_else(|| "VaesEnc4 missing blocks len_slot".to_string())?;
            let &k_loff = layout.len_slot.get(rkey)
                .ok_or_else(|| "VaesEnc4 missing rkey len_slot".to_string())?;
            let ro_id = crypto_ro.aes_ro_id
                .ok_or_else(|| "VaesEnc4 missing static aes rodata table".to_string())?;
            if *used_avx && (features.aes || features.dispatch) {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::Rax);
            }
            emit_vaes_enc4(asm, layout, *dst, *blocks, b_loff, *blocks_off, *rkey, k_loff, *rkey_off, *is_last, ro_id, features, used_avx);
        }
        MirInst::GhashMul { dst, acc, acc_off, h, h_off, .. } => {
            let &a_loff = layout.len_slot.get(acc)
                .ok_or_else(|| "GhashMul missing acc len_slot".to_string())?;
            let &h_loff = layout.len_slot.get(h)
                .ok_or_else(|| "GhashMul missing h len_slot".to_string())?;
            let ro_id = crypto_ro.aes_ro_id
                .ok_or_else(|| "GhashMul missing static aes rodata table".to_string())?;
            if *used_avx && (features.pclmul || features.vpclmul || features.dispatch) {
                emit_vzeroupper_dispatch_safe(asm, features, Reg::Rax);
            }
            emit_ghash_mul(asm, layout, *dst, *acc, a_loff, *acc_off, *h, h_loff, *h_off, ro_id, features, used_avx);
        }
        MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. }
        | MirInst::LoopHint { .. } => {}
    }
    Ok(())
}

/// Register-only, overlap-safe, bounds-checked `mem::copy` (ZERO stack scratch frame, ZERO `rep movsb` for `<= 256B`!).
/// Uses load-all-before-store overlapping GPR/YMM/ZMM chunks for `1..=256B`, 64B ZMM loop for safe `257..=4096B`,
/// and `rep movsb` (forward/backward) for narrow overlaps and `> 4096B`.
#[allow(clippy::too_many_arguments)]
fn emit_fast_memcopy(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    dst_buf: VReg,
    dloff: i32,
    dst_off: VReg,
    src_buf: VReg,
    sloff: i32,
    src_off: VReg,
    len: VReg,
    cpu: CpuTarget,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let ret_zero = asm.new_label();
    let ret_len = asm.new_label();
    let done = asm.new_label();

    let bounds_proven = match (
        layout.slice_const_len.get(dst_buf as usize).and_then(|&v| v),
        layout.slice_const_len.get(src_buf as usize).and_then(|&v| v),
        layout.const_imm.get(dst_off as usize).and_then(|&v| v),
        layout.const_imm.get(src_off as usize).and_then(|&v| v),
        layout.const_imm.get(len as usize).and_then(|&v| v),
    ) {
        (Some(dl), Some(sl), Some(doff), Some(soff), Some(n))
            if n > 0 && doff <= dl && dl - doff >= n && soff <= sl && sl - soff >= n =>
        {
            Some((doff, soff, n))
        }
        _ => None,
    };

    // Zero-GPR-clobber ultra-fast path: when bounds are statically proven and `1 <= const_n <= max_fast`
    // (64 on Scalar/AVX2, 256 on AVX-512), use ONLY reserved scratch regs (`rax=src`, `rcx=dst`, `rdx`) +
    // XMM/YMM/ZMM -> ZERO allocatable GPR clobbers, ZERO branches, ZERO dead return labels!
    let max_fast = if cpu == CpuTarget::Avx512 { 256u64 } else { 64u64 };
    if let Some((doff, soff, const_n)) = bounds_proven {
        if const_n <= max_fast && doff <= i32::MAX as u64 && soff <= i32::MAX as u64 {
            let n = const_n as i32;
            let r_db = layout.read_gpr(asm, dst_buf, Reg::Rcx);
            if r_db != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_db); }
            if doff > 0 { asm.add_ri32(Reg::Rcx, doff as i32); }
            let r_sb = layout.read_gpr(asm, src_buf, Reg::Rax);
            if r_sb != Reg::Rax { asm.mov_rr(Reg::Rax, r_sb); }
            if soff > 0 { asm.add_ri32(Reg::Rax, soff as i32); }
            if const_n == 1 {
                asm.movzx_load8_disp(Reg::Rdx, Reg::Rax, 0);
                asm.mov_store8_disp(Reg::Rcx, 0, Reg::Rdx);
            } else if const_n == 2 {
                asm.movzx_load16_disp(Reg::Rdx, Reg::Rax, 0);
                asm.mov_store16_disp(Reg::Rcx, 0, Reg::Rdx);
            } else if (3..=4).contains(&const_n) {
                asm.movzx_load16_disp(Reg::Rdx, Reg::Rax, 0);
                asm.movd_x_r(0, Reg::Rdx);
                asm.movzx_load16_disp(Reg::Rdx, Reg::Rax, n - 2);
                asm.mov_store16_disp(Reg::Rcx, n - 2, Reg::Rdx);
                asm.movd_r_x(Reg::Rdx, 0);
                asm.mov_store16_disp(Reg::Rcx, 0, Reg::Rdx);
            } else if (5..=8).contains(&const_n) {
                asm.mov_load32(Reg::Rdx, Reg::Rax, 0);
                asm.movd_x_r(0, Reg::Rdx);
                asm.mov_load32(Reg::Rdx, Reg::Rax, n - 4);
                asm.mov_store32(Reg::Rcx, n - 4, Reg::Rdx);
                asm.movd_r_x(Reg::Rdx, 0);
                asm.mov_store32(Reg::Rcx, 0, Reg::Rdx);
            } else if (9..=16).contains(&const_n) {
                asm.mov_load64(Reg::Rdx, Reg::Rax, 0);
                asm.movq_x_r(0, Reg::Rdx);
                asm.mov_load64(Reg::Rdx, Reg::Rax, n - 8);
                asm.mov_store64(Reg::Rcx, n - 8, Reg::Rdx);
                asm.movq_r_x(Reg::Rdx, 0);
                asm.mov_store64(Reg::Rcx, 0, Reg::Rdx);
            } else if (17..=32).contains(&const_n) {
                asm.movdqu_load_disp_xmm(0, Reg::Rax, 0);
                asm.movdqu_load_disp_xmm(1, Reg::Rax, n - 16);
                asm.movdqu_store_disp_xmm(Reg::Rcx, 0, 0);
                asm.movdqu_store_disp_xmm(Reg::Rcx, n - 16, 1);
            } else if (33..=64).contains(&const_n) {
                match cpu {
                    CpuTarget::Avx512 if const_n == 64 => {
                        *used_avx = true;
                        asm.vmovdqu64_load_disp_zmm(0, Reg::Rax, 0);
                        asm.vmovdqu64_store_disp_zmm(Reg::Rcx, 0, 0);
                    }
                    CpuTarget::Avx512 | CpuTarget::Avx2 => {
                        *used_avx = true;
                        asm.vmovdqu_load_disp_ymm(0, Reg::Rax, 0);
                        asm.vmovdqu_load_disp_ymm(1, Reg::Rax, n - 32);
                        asm.vmovdqu_store_disp_ymm(Reg::Rcx, 0, 0);
                        asm.vmovdqu_store_disp_ymm(Reg::Rcx, n - 32, 1);
                    }
                    CpuTarget::Scalar => {
                        asm.movdqu_load_disp_xmm(0, Reg::Rax, 0);
                        asm.movdqu_load_disp_xmm(1, Reg::Rax, 16);
                        asm.movdqu_load_disp_xmm(2, Reg::Rax, n - 32);
                        asm.movdqu_load_disp_xmm(3, Reg::Rax, n - 16);
                        asm.movdqu_store_disp_xmm(Reg::Rcx, 0, 0);
                        asm.movdqu_store_disp_xmm(Reg::Rcx, 16, 1);
                        asm.movdqu_store_disp_xmm(Reg::Rcx, n - 32, 2);
                        asm.movdqu_store_disp_xmm(Reg::Rcx, n - 16, 3);
                    }
                }
            } else if (65..=128).contains(&const_n) {
                *used_avx = true;
                asm.vmovdqu64_load_disp_zmm(0, Reg::Rax, 0);
                asm.vmovdqu64_load_disp_zmm(1, Reg::Rax, n - 64);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, 0, 0);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, n - 64, 1);
            } else {
                *used_avx = true;
                asm.vmovdqu64_load_disp_zmm(0, Reg::Rax, 0);
                asm.vmovdqu64_load_disp_zmm(1, Reg::Rax, 64);
                asm.vmovdqu64_load_disp_zmm(2, Reg::Rax, n - 128);
                asm.vmovdqu64_load_disp_zmm(3, Reg::Rax, n - 64);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, 0, 0);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, 64, 1);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, n - 128, 2);
                asm.vmovdqu64_store_disp_zmm(Reg::Rcx, n - 64, 3);
            }
            asm.mov_ri64(Reg::Rax, const_n);
            layout.write_gpr(asm, dst, Reg::Rax);
            return;
        }
    }

    if let Some((doff, soff, const_n)) = bounds_proven {
        let r_db = layout.read_gpr(asm, dst_buf, Reg::Rdi);
        if r_db != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_db); }
        if doff > 0 && doff <= i32::MAX as u64 {
            asm.add_ri32(Reg::Rdi, doff as i32);
        } else if doff > 0 {
            asm.mov_ri64(Reg::R8, doff);
            asm.add_rr(Reg::Rdi, Reg::R8);
        }
        let r_sb = layout.read_gpr(asm, src_buf, Reg::Rsi);
        if r_sb != Reg::Rsi { asm.mov_rr(Reg::Rsi, r_sb); }
        if soff > 0 && soff <= i32::MAX as u64 {
            asm.add_ri32(Reg::Rsi, soff as i32);
        } else if soff > 0 {
            asm.mov_ri64(Reg::R9, soff);
            asm.add_rr(Reg::Rsi, Reg::R9);
        }
        asm.mov_ri64(Reg::R8, const_n);
        asm.mov_rr(Reg::Rcx, Reg::R8);
    } else {
        // Load `len -> rcx`, `dst_off -> r8`, check dst bounds wrap-safely
        let r_len = layout.read_gpr(asm, len, Reg::Rcx);
        if r_len != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_len); }
        let r_do = layout.read_gpr(asm, dst_off, Reg::R8);
        if r_do != Reg::R8 { asm.mov_rr(Reg::R8, r_do); }
        asm.mov_load64(Reg::Rdx, Reg::Rbp, dloff);
        asm.cmp_rr(Reg::R8, Reg::Rdx);
        asm.jcc(Cond::A, ret_einval);
        asm.sub_rr(Reg::Rdx, Reg::R8);
        asm.cmp_rr(Reg::Rdx, Reg::Rcx);
        asm.jcc(Cond::B, ret_einval);

        // Load `src_off -> r9`, check src bounds wrap-safely
        let r_so = layout.read_gpr(asm, src_off, Reg::R9);
        if r_so != Reg::R9 { asm.mov_rr(Reg::R9, r_so); }
        asm.mov_load64(Reg::Rdx, Reg::Rbp, sloff);
        asm.cmp_rr(Reg::R9, Reg::Rdx);
        asm.jcc(Cond::A, ret_einval);
        asm.sub_rr(Reg::Rdx, Reg::R9);
        asm.cmp_rr(Reg::Rdx, Reg::Rcx);
        asm.jcc(Cond::B, ret_einval);

        // len == 0 => return 0
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::E, ret_zero);

        // Compute `rdi = dst_ptr + dst_off`, `rsi = src_ptr + src_off`, save `r8 = len`
        let r_db = layout.read_gpr(asm, dst_buf, Reg::Rdi);
        if r_db != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_db); }
        asm.add_rr(Reg::Rdi, Reg::R8);
        let r_sb = layout.read_gpr(asm, src_buf, Reg::Rsi);
        if r_sb != Reg::Rsi { asm.mov_rr(Reg::Rsi, r_sb); }
        asm.add_rr(Reg::Rsi, Reg::R9);
        asm.mov_rr(Reg::R8, Reg::Rcx);
    }

    // Compile-time constant `len <= 256` straight-line specialization (ZERO length-dispatch branches, 100% overlap-safe!)
    if let Some(const_n) = layout.const_imm[len as usize] {
        let mut specialized = false;
        let n = const_n as i32;
        if const_n == 1 {
            asm.movzx_load8_disp(Reg::Rax, Reg::Rsi, 0);
            asm.mov_store8_disp(Reg::Rdi, 0, Reg::Rax);
            specialized = true;
        } else if const_n == 2 {
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsi, 0);
            asm.mov_store16_disp(Reg::Rdi, 0, Reg::Rax);
            specialized = true;
        } else if (3..=4).contains(&const_n) {
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsi, 0);
            asm.movzx_load16_disp(Reg::Rdx, Reg::Rsi, n - 2);
            asm.mov_store16_disp(Reg::Rdi, 0, Reg::Rax);
            asm.mov_store16_disp(Reg::Rdi, n - 2, Reg::Rdx);
            specialized = true;
        } else if (5..=8).contains(&const_n) {
            asm.mov_load32(Reg::Rax, Reg::Rsi, 0);
            asm.mov_load32(Reg::Rdx, Reg::Rsi, n - 4);
            asm.mov_store32(Reg::Rdi, 0, Reg::Rax);
            asm.mov_store32(Reg::Rdi, n - 4, Reg::Rdx);
            specialized = true;
        } else if (9..=16).contains(&const_n) {
            asm.mov_load64(Reg::Rax, Reg::Rsi, 0);
            asm.mov_load64(Reg::Rdx, Reg::Rsi, n - 8);
            asm.mov_store64(Reg::Rdi, 0, Reg::Rax);
            asm.mov_store64(Reg::Rdi, n - 8, Reg::Rdx);
            specialized = true;
        } else if (17..=32).contains(&const_n) {
            asm.mov_load64(Reg::Rax, Reg::Rsi, 0);
            asm.mov_load64(Reg::Rdx, Reg::Rsi, 8);
            asm.mov_load64(Reg::R10, Reg::Rsi, n - 16);
            asm.mov_load64(Reg::R11, Reg::Rsi, n - 8);
            asm.mov_store64(Reg::Rdi, 0, Reg::Rax);
            asm.mov_store64(Reg::Rdi, 8, Reg::Rdx);
            asm.mov_store64(Reg::Rdi, n - 16, Reg::R10);
            asm.mov_store64(Reg::Rdi, n - 8, Reg::R11);
            specialized = true;
        } else if (33..=64).contains(&const_n) {
            match cpu {
                CpuTarget::Avx512 if const_n == 64 => {
                    *used_avx = true;
                    asm.vmovdqu64_load_disp_zmm(0, Reg::Rsi, 0);
                    asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
                }
                CpuTarget::Avx512 | CpuTarget::Avx2 => {
                    *used_avx = true;
                    asm.vmovdqu_load_disp_ymm(0, Reg::Rsi, 0);
                    asm.vmovdqu_load_disp_ymm(1, Reg::Rsi, n - 32);
                    asm.vmovdqu_store_disp_ymm(Reg::Rdi, 0, 0);
                    asm.vmovdqu_store_disp_ymm(Reg::Rdi, n - 32, 1);
                }
                CpuTarget::Scalar => {
                    asm.movdqu_load_disp_xmm(0, Reg::Rsi, 0);
                    asm.movdqu_load_disp_xmm(1, Reg::Rsi, 16);
                    asm.movdqu_load_disp_xmm(2, Reg::Rsi, n - 32);
                    asm.movdqu_load_disp_xmm(3, Reg::Rsi, n - 16);
                    asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 0);
                    asm.movdqu_store_disp_xmm(Reg::Rdi, 16, 1);
                    asm.movdqu_store_disp_xmm(Reg::Rdi, n - 32, 2);
                    asm.movdqu_store_disp_xmm(Reg::Rdi, n - 16, 3);
                }
            }
            specialized = true;
        } else if (65..=128).contains(&const_n) && cpu == CpuTarget::Avx512 {
            *used_avx = true;
            asm.vmovdqu64_load_disp_zmm(0, Reg::Rsi, 0);
            asm.vmovdqu64_load_disp_zmm(1, Reg::Rsi, n - 64);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, n - 64, 1);
            specialized = true;
        } else if (129..=256).contains(&const_n) && cpu == CpuTarget::Avx512 {
            *used_avx = true;
            asm.vmovdqu64_load_disp_zmm(0, Reg::Rsi, 0);
            asm.vmovdqu64_load_disp_zmm(1, Reg::Rsi, 64);
            asm.vmovdqu64_load_disp_zmm(2, Reg::Rsi, n - 128);
            asm.vmovdqu64_load_disp_zmm(3, Reg::Rsi, n - 64);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 1);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, n - 128, 2);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, n - 64, 3);
            specialized = true;
        }
        if specialized {
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.jmp(done);
            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, (-22i64) as u64);
            asm.bind_label(done);
            layout.write_gpr(asm, dst, Reg::Rax);
            return;
        }
    }

    let gt32 = asm.new_label();
    let le32 = asm.new_label();
    let le16 = asm.new_label();
    let le8 = asm.new_label();
    let le4 = asm.new_label();
    let eq1 = asm.new_label();

    asm.cmp_ri32(Reg::Rcx, 32);
    asm.jcc(Cond::A, gt32);
    asm.cmp_ri32(Reg::Rcx, 16);
    asm.jcc(Cond::A, le32);
    asm.cmp_ri32(Reg::Rcx, 8);
    asm.jcc(Cond::A, le16);
    asm.cmp_ri32(Reg::Rcx, 4);
    asm.jcc(Cond::A, le8);
    asm.cmp_ri32(Reg::Rcx, 2);
    asm.jcc(Cond::A, le4);
    asm.cmp_ri32(Reg::Rcx, 1);
    asm.jcc(Cond::E, eq1);

    // len == 2
    asm.movzx_load16_disp(Reg::Rax, Reg::Rsi, 0);
    asm.mov_store16_disp(Reg::Rdi, 0, Reg::Rax);
    asm.jmp(ret_len);

    // len == 1
    asm.bind_label(eq1);
    asm.movzx_load8_disp(Reg::Rax, Reg::Rsi, 0);
    asm.mov_store8_disp(Reg::Rdi, 0, Reg::Rax);
    asm.jmp(ret_len);

    // len == 3..4 (load-before-store overlap-safe)
    asm.bind_label(le4);
    asm.movzx_load16_disp(Reg::Rax, Reg::Rsi, 0);
    asm.movzx_load16_sib_disp(Reg::Rdx, Reg::Rsi, Reg::Rcx, -2);
    asm.mov_store16_disp(Reg::Rdi, 0, Reg::Rax);
    asm.mov_store16_sib_disp(Reg::Rdi, Reg::Rcx, -2, Reg::Rdx);
    asm.jmp(ret_len);

    // len == 5..8 (load-before-store overlap-safe)
    asm.bind_label(le8);
    asm.mov_load32(Reg::Rax, Reg::Rsi, 0);
    asm.mov_load32_sib_disp(Reg::Rdx, Reg::Rsi, Reg::Rcx, -4);
    asm.mov_store32(Reg::Rdi, 0, Reg::Rax);
    asm.mov_store32_sib_disp(Reg::Rdi, Reg::Rcx, -4, Reg::Rdx);
    asm.jmp(ret_len);

    // len == 9..16 (load-before-store overlap-safe)
    asm.bind_label(le16);
    asm.mov_load64(Reg::Rax, Reg::Rsi, 0);
    asm.mov_load64_sib_disp(Reg::Rdx, Reg::Rsi, Reg::Rcx, -8);
    asm.mov_store64(Reg::Rdi, 0, Reg::Rax);
    asm.mov_store64_sib_disp(Reg::Rdi, Reg::Rcx, -8, Reg::Rdx);
    asm.jmp(ret_len);

    // len == 17..32 (load-before-store overlap-safe)
    asm.bind_label(le32);
    asm.mov_load64(Reg::Rax, Reg::Rsi, 0);
    asm.mov_load64(Reg::Rdx, Reg::Rsi, 8);
    asm.mov_load64_sib_disp(Reg::R10, Reg::Rsi, Reg::Rcx, -16);
    asm.mov_load64_sib_disp(Reg::R11, Reg::Rsi, Reg::Rcx, -8);
    asm.mov_store64(Reg::Rdi, 0, Reg::Rax);
    asm.mov_store64(Reg::Rdi, 8, Reg::Rdx);
    asm.mov_store64_sib_disp(Reg::Rdi, Reg::Rcx, -16, Reg::R10);
    asm.mov_store64_sib_disp(Reg::Rdi, Reg::Rcx, -8, Reg::R11);
    asm.jmp(ret_len);

    // len > 32
    asm.bind_label(gt32);
    let do_fwd_rep = asm.new_label();
    let do_bwd_rep = asm.new_label();

    match cpu {
        CpuTarget::Avx512 => {
            *used_avx = true;
            let gt64 = asm.new_label();
            let gt128 = asm.new_label();
            let gt256 = asm.new_label();
            let check_fwd_gap = asm.new_label();
            let zmm_loop = asm.new_label();
            let zmm_lp = asm.new_label();

            // 33..64B: 2x overlapping YMM load-before-store
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, gt64);
            asm.vmovdqu_load_disp_ymm(0, Reg::Rsi, 0);
            asm.vmovdqu_load_sib_disp_ymm(1, Reg::Rsi, Reg::Rcx, -32);
            asm.vmovdqu_store_disp_ymm(Reg::Rdi, 0, 0);
            asm.vmovdqu_store_sib_disp_ymm(Reg::Rdi, Reg::Rcx, -32, 1);
            asm.jmp(ret_len);

            // 65..128B: 2x overlapping ZMM load-before-store
            asm.bind_label(gt64);
            asm.cmp_ri32(Reg::Rcx, 128);
            asm.jcc(Cond::A, gt128);
            asm.vmovdqu64_load_disp_zmm(0, Reg::Rsi, 0);
            asm.vmovdqu64_load_sib_disp_zmm(1, Reg::Rsi, Reg::Rcx, -64);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
            asm.vmovdqu64_store_sib_disp_zmm(Reg::Rdi, Reg::Rcx, -64, 1);
            asm.jmp(ret_len);

            // 129..256B: 4x overlapping ZMM load-before-store
            asm.bind_label(gt128);
            asm.cmp_ri32(Reg::Rcx, 256);
            asm.jcc(Cond::A, gt256);
            asm.vmovdqu64_load_disp_zmm(0, Reg::Rsi, 0);
            asm.vmovdqu64_load_disp_zmm(1, Reg::Rsi, 64);
            asm.vmovdqu64_load_sib_disp_zmm(2, Reg::Rsi, Reg::Rcx, -128);
            asm.vmovdqu64_load_sib_disp_zmm(3, Reg::Rsi, Reg::Rcx, -64);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 1);
            asm.vmovdqu64_store_sib_disp_zmm(Reg::Rdi, Reg::Rcx, -128, 2);
            asm.vmovdqu64_store_sib_disp_zmm(Reg::Rdi, Reg::Rcx, -64, 3);
            asm.jmp(ret_len);

            // > 256B: overlap dispatch -> 64B ZMM loop (<= 4096B) or rep movsb
            asm.bind_label(gt256);
            asm.cmp_rr(Reg::Rdi, Reg::Rsi);
            asm.jcc(Cond::E, ret_len);
            asm.jcc(Cond::B, check_fwd_gap);
            asm.mov_rr(Reg::Rax, Reg::Rdi);
            asm.sub_rr(Reg::Rax, Reg::Rsi);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::B, do_bwd_rep);
            asm.cmp_ri32(Reg::Rcx, 4096);
            asm.jcc(Cond::A, do_fwd_rep);
            asm.jmp(zmm_loop);

            asm.bind_label(check_fwd_gap);
            asm.cmp_ri32(Reg::Rcx, 4096);
            asm.jcc(Cond::A, do_fwd_rep);
            asm.mov_rr(Reg::Rax, Reg::Rsi);
            asm.sub_rr(Reg::Rax, Reg::Rdi);
            asm.cmp_ri32(Reg::Rax, 64);
            asm.jcc(Cond::B, do_fwd_rep);

            asm.bind_label(zmm_loop);
            asm.vmovdqu64_load_sib_disp_zmm(4, Reg::Rsi, Reg::Rcx, -64);
            asm.mov_rr(Reg::R9, Reg::Rdi);
            asm.add_rr(Reg::R9, Reg::Rcx);
            asm.sub_ri32(Reg::R9, 64);
            asm.mov_rr(Reg::R10, Reg::Rcx);
            asm.sub_ri32(Reg::R10, 64);
            asm.xor_rr32(Reg::R11, Reg::R11);
            asm.bind_label(zmm_lp);
            asm.vmovdqu64_load_sib_disp_zmm(0, Reg::Rsi, Reg::R11, 0);
            asm.vmovdqu64_store_sib_disp_zmm(Reg::Rdi, Reg::R11, 0, 0);
            asm.add_ri32(Reg::R11, 64);
            asm.cmp_rr(Reg::R11, Reg::R10);
            asm.jcc(Cond::B, zmm_lp);
            asm.vmovdqu64_store_disp_zmm(Reg::R9, 0, 4);
            asm.jmp(ret_len);
        }
        CpuTarget::Avx2 => {
            *used_avx = true;
            let gt64 = asm.new_label();
            let gt128 = asm.new_label();

            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, gt64);
            asm.vmovdqu_load_disp_ymm(0, Reg::Rsi, 0);
            asm.vmovdqu_load_sib_disp_ymm(1, Reg::Rsi, Reg::Rcx, -32);
            asm.vmovdqu_store_disp_ymm(Reg::Rdi, 0, 0);
            asm.vmovdqu_store_sib_disp_ymm(Reg::Rdi, Reg::Rcx, -32, 1);
            asm.jmp(ret_len);

            asm.bind_label(gt64);
            asm.cmp_ri32(Reg::Rcx, 128);
            asm.jcc(Cond::A, gt128);
            asm.vmovdqu_load_disp_ymm(0, Reg::Rsi, 0);
            asm.vmovdqu_load_disp_ymm(1, Reg::Rsi, 32);
            asm.vmovdqu_load_sib_disp_ymm(2, Reg::Rsi, Reg::Rcx, -64);
            asm.vmovdqu_load_sib_disp_ymm(3, Reg::Rsi, Reg::Rcx, -32);
            asm.vmovdqu_store_disp_ymm(Reg::Rdi, 0, 0);
            asm.vmovdqu_store_disp_ymm(Reg::Rdi, 32, 1);
            asm.vmovdqu_store_sib_disp_ymm(Reg::Rdi, Reg::Rcx, -64, 2);
            asm.vmovdqu_store_sib_disp_ymm(Reg::Rdi, Reg::Rcx, -32, 3);
            asm.jmp(ret_len);

            asm.bind_label(gt128);
            asm.cmp_rr(Reg::Rdi, Reg::Rsi);
            asm.jcc(Cond::E, ret_len);
            asm.jcc(Cond::B, do_fwd_rep);
            asm.mov_rr(Reg::Rax, Reg::Rdi);
            asm.sub_rr(Reg::Rax, Reg::Rsi);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::Ae, do_fwd_rep);
            asm.jmp(do_bwd_rep);
        }
        CpuTarget::Scalar => {
            let gt64 = asm.new_label();
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, gt64);
            asm.movdqu_load_disp_xmm(0, Reg::Rsi, 0);
            asm.movdqu_load_disp_xmm(1, Reg::Rsi, 16);
            asm.movdqu_load_sib_disp_xmm(2, Reg::Rsi, Reg::Rcx, -32);
            asm.movdqu_load_sib_disp_xmm(3, Reg::Rsi, Reg::Rcx, -16);
            asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 0);
            asm.movdqu_store_disp_xmm(Reg::Rdi, 16, 1);
            asm.movdqu_store_sib_disp_xmm(Reg::Rdi, Reg::Rcx, -32, 2);
            asm.movdqu_store_sib_disp_xmm(Reg::Rdi, Reg::Rcx, -16, 3);
            asm.jmp(ret_len);

            asm.bind_label(gt64);
            asm.cmp_rr(Reg::Rdi, Reg::Rsi);
            asm.jcc(Cond::E, ret_len);
            asm.jcc(Cond::B, do_fwd_rep);
            asm.mov_rr(Reg::Rax, Reg::Rdi);
            asm.sub_rr(Reg::Rax, Reg::Rsi);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::Ae, do_fwd_rep);
            asm.jmp(do_bwd_rep);
        }
    }

    asm.bind_label(do_bwd_rep);
    asm.add_rr(Reg::Rdi, Reg::Rcx);
    asm.dec_r64(Reg::Rdi);
    asm.add_rr(Reg::Rsi, Reg::Rcx);
    asm.dec_r64(Reg::Rsi);
    asm.std_flag();
    asm.rep_movsb();
    asm.cld_flag();
    asm.jmp(ret_len);

    asm.bind_label(do_fwd_rep);
    asm.cld_flag();
    asm.rep_movsb();

    asm.bind_label(ret_len);
    asm.mov_rr(Reg::Rax, Reg::R8);
    asm.jmp(done);

    asm.bind_label(ret_zero);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.jmp(done);

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);

    asm.bind_label(done);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Hardware SHA-NI (`features.sha_ni`, decoupled from AVX-512 in v0.9 #7) + compact scalar fallback
/// for `crypto::sha256_compress`.
#[allow(clippy::too_many_arguments)]
fn emit_sha256_compress(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    st: VReg,
    st_loff: i32,
    data: VReg,
    data_loff: i32,
    off: VReg,
    blocks: VReg,
    ro_id: u32,
    features: CpuFeatures,
) {
    let ret_einval = asm.new_label();
    let ret_zero = asm.new_label();
    let done = asm.new_label();

    // Bounds check: st.len >= 32, blocks < 2^58, off <= data.len && data.len - off >= blocks * 64
    asm.mov_load64(Reg::Rdx, Reg::Rbp, st_loff);
    asm.cmp_ri32(Reg::Rdx, 32);
    asm.jcc(Cond::B, ret_einval);

    let r_blk = layout.read_gpr(asm, blocks, Reg::Rcx);
    if r_blk != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_blk); }
    asm.mov_rr(Reg::Rax, Reg::Rcx);
    asm.shift_imm(5, Reg::Rax, 58, true); // shr rax, 58
    asm.test_rr(Reg::Rax, Reg::Rax);
    asm.jcc(Cond::Ne, ret_einval);

    let r_off = layout.read_gpr(asm, off, Reg::R8);
    if r_off != Reg::R8 { asm.mov_rr(Reg::R8, r_off); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, data_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.mov_rr(Reg::Rax, Reg::Rcx);
    asm.shift_imm(4, Reg::Rax, 6, true); // shl rax, 6 (blocks * 64)
    asm.cmp_rr(Reg::Rdx, Reg::Rax);
    asm.jcc(Cond::B, ret_einval);

    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, ret_zero);

    let r_st = layout.read_gpr(asm, st, Reg::Rdi);
    if r_st != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_st); }
    let r_data = layout.read_gpr(asm, data, Reg::Rsi);
    if r_data != Reg::Rsi { asm.mov_rr(Reg::Rsi, r_data); }
    asm.add_rr(Reg::Rsi, Reg::R8);
    asm.mov_rr(Reg::R9, Reg::Rcx); // save original blocks count for return value
    asm.lea_rip_rodata(Reg::R10, ro_id); // [r10+0..256] = K256[0..64] LE, [r10+256..272] = BSWAP_MASK

    let emit_sha_ni = |asm: &mut X86Asm| {
        // R3-3: Exact 8-byte load/store on st[0..32] and msg[0..64] eliminates all 8B->16B STLF aborts!
        asm.movdqu_load_disp_xmm(10, Reg::R10, 256);
        asm.movq_load_xmm(1, Reg::Rdi, 0);
        asm.pinsrq_load_xmm(1, Reg::Rdi, 8, 1);  // [A, B, C, D]
        asm.movq_load_xmm(2, Reg::Rdi, 16);
        asm.pinsrq_load_xmm(2, Reg::Rdi, 24, 1); // [E, F, G, H]
        asm.movdqa_rr_xmm(7, 2);
        asm.punpcklqdq_xmm(7, 1);                  // [E, F, A, B]
        asm.punpckhqdq_xmm(2, 1);                  // [G, H, C, D]
        asm.pshufd_xmm(1, 7, 0xB1);                // STATE1 = [F, E, B, A]
        asm.pshufd_xmm(2, 2, 0xB1);                // STATE0 = [H, G, D, C]

        let blk_loop = asm.new_label();
        asm.bind_label(blk_loop);
        asm.movdqa_rr_xmm(8, 1); // SAVE1
        asm.movdqa_rr_xmm(9, 2); // SAVE0

        for i in 0..4u8 {
            let disp = (i as i32) * 16;
            asm.movq_load_xmm(3 + i, Reg::Rsi, disp);
            asm.pinsrq_load_xmm(3 + i, Reg::Rsi, disp + 8, 1);
            asm.pshufb_xmm(3 + i, 10);
        }

        // Unrolled 16 quads = 64 rounds; strict ordering:
        // 1. rnds2 (uses MSG[q%4])
        // 2. if 3<=q<=14: palignr(MSG[q%4], MSG[(q+3)%4], 4) + paddd + sha256msg2 -> MSG[(q+1)%4]
        // 3. if 1<=q<=12: sha256msg1(MSG[(q+3)%4], MSG[q%4]) (AFTER MSG[(q+3)%4] is read by palignr!)
        for q in 0..16usize {
            let m_cur = (3 + (q & 3)) as u8;
            let m_prev = (3 + ((q + 3) & 3)) as u8;
            let m_old = (3 + ((q + 1) & 3)) as u8;
            asm.movdqu_load_disp_xmm(0, Reg::R10, (q as i32) * 16);
            asm.paddd_xmm(0, m_cur);
            asm.sha256rnds2_xmm(2, 1);
            asm.pshufd_xmm(0, 0, 0x0E);
            asm.sha256rnds2_xmm(1, 2);
            if (3..=14).contains(&q) {
                asm.movdqa_rr_xmm(7, m_cur);
                asm.palignr_xmm(7, m_prev, 4);
                asm.paddd_xmm(m_old, 7);
                asm.sha256msg2_xmm(m_old, m_cur);
            }
            if (1..=12).contains(&q) {
                asm.sha256msg1_xmm(m_prev, m_cur);
            }
        }

        asm.paddd_xmm(1, 8);
        asm.paddd_xmm(2, 9);
        asm.add_ri32(Reg::Rsi, 64);
        asm.dec_r64(Reg::Rcx);
        asm.jcc(Cond::Ne, blk_loop);

        // Unpack STATE1=[F,E,B,A], STATE0=[H,G,D,C] back to [A,B,C,D], [E,F,G,H]
        asm.pshufd_xmm(7, 1, 0x1B); // [A, B, E, F]
        asm.pshufd_xmm(0, 2, 0x1B); // [C, D, G, H]
        asm.movdqa_rr_xmm(1, 7);
        asm.punpcklqdq_xmm(1, 0);   // [A, B, C, D]
        asm.punpckhqdq_xmm(7, 0);   // [E, F, G, H]
        asm.movq_store_xmm(Reg::Rdi, 0, 1);
        asm.pextrq_store_xmm(Reg::Rdi, 8, 1, 1);
        asm.movq_store_xmm(Reg::Rdi, 16, 7);
        asm.pextrq_store_xmm(Reg::Rdi, 24, 7, 1);
        asm.mov_rr(Reg::Rax, Reg::R9);
        asm.jmp(done);
    };
    let emit_sha_scalar = |asm: &mut X86Asm| {
        // Compact baseline x86-64 FIPS 180-4 fallback (for --cpu scalar, --cpu avx2, and dispatch non-SHA-NI CPUs)
        // [rsp+0..256] = W[0..64], [rsp+256..288] = a..h, [rsp+288] = rem_blocks, [rsp+296] = orig_blocks
        asm.sub_ri32(Reg::Rsp, 304);
        asm.mov_store64(Reg::Rsp, 288, Reg::Rcx);
        asm.mov_store64(Reg::Rsp, 296, Reg::R9);

        let blk_loop = asm.new_label();
        let w_load_lp = asm.new_label();
        let w_exp_lp = asm.new_label();
        let rnd_lp = asm.new_label();

        asm.bind_label(blk_loop);
        // Load 16 BE dwords into W[0..16]
        asm.xor_rr32(Reg::R8, Reg::R8);
        asm.bind_label(w_load_lp);
        asm.mov_load32_sib_disp(Reg::Rax, Reg::Rsi, Reg::R8, 0);
        asm.bswap32(Reg::Rax);
        asm.mov_store32_sib_disp(Reg::Rsp, Reg::R8, 0, Reg::Rax);
        asm.add_ri32(Reg::R8, 4);
        asm.cmp_ri32(Reg::R8, 64);
        asm.jcc(Cond::B, w_load_lp);

        // Expand W[16..64] (byte offset r8 = 64..256 step 4)
        asm.bind_label(w_exp_lp);
        asm.mov_load32_sib_disp(Reg::Rax, Reg::Rsp, Reg::R8, -60); // W[i-15]
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.mov_rr32(Reg::Rdx, Reg::Rax);
        asm.ror_imm(Reg::Rax, 7, false);
        asm.ror_imm(Reg::Rcx, 18, false);
        asm.shift_imm(5, Reg::Rdx, 3, false);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_rr32(Reg::R9, Reg::Rax); // r9d = s0

        asm.mov_load32_sib_disp(Reg::Rax, Reg::Rsp, Reg::R8, -8); // W[i-2]
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.mov_rr32(Reg::Rdx, Reg::Rax);
        asm.ror_imm(Reg::Rax, 17, false);
        asm.ror_imm(Reg::Rcx, 19, false);
        asm.shift_imm(5, Reg::Rdx, 10, false);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.xor_rr32(Reg::Rax, Reg::Rdx); // eax = s1

        asm.add_rr32(Reg::Rax, Reg::R9);
        asm.mov_load32_sib_disp(Reg::Rcx, Reg::Rsp, Reg::R8, -64); // W[i-16]
        asm.add_rr32(Reg::Rax, Reg::Rcx);
        asm.mov_load32_sib_disp(Reg::Rdx, Reg::Rsp, Reg::R8, -28); // W[i-7]
        asm.add_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_store32_sib_disp(Reg::Rsp, Reg::R8, 0, Reg::Rax);
        asm.add_ri32(Reg::R8, 4);
        asm.cmp_ri32(Reg::R8, 256);
        asm.jcc(Cond::B, w_exp_lp);

        // Copy H[0..8] from [rdi+0..32] into [rsp+256..288]
        for k in 0..4 {
            asm.mov_load64(Reg::Rax, Reg::Rdi, k * 8);
            asm.mov_store64(Reg::Rsp, 256 + k * 8, Reg::Rax);
        }

        // 64 rounds (byte offset r8 = 0..256 step 4)
        asm.xor_rr32(Reg::R8, Reg::R8);
        asm.bind_label(rnd_lp);
        // S1(e) -> r9d
        asm.mov_load32(Reg::Rax, Reg::Rsp, 272); // e
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.mov_rr32(Reg::Rdx, Reg::Rax);
        asm.ror_imm(Reg::Rax, 6, false);
        asm.ror_imm(Reg::Rcx, 11, false);
        asm.ror_imm(Reg::Rdx, 25, false);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_rr32(Reg::R9, Reg::Rax);
        // Ch(e, f, g) = (e & f) ^ (~e & g) -> eax
        asm.mov_load32(Reg::Rax, Reg::Rsp, 272); // e
        asm.mov_load32(Reg::Rcx, Reg::Rsp, 276); // f
        asm.mov_load32(Reg::Rdx, Reg::Rsp, 280); // g
        asm.mov_rr32(Reg::R11, Reg::Rax);
        asm.and_rr(Reg::R11, Reg::Rcx);
        asm.not_r(Reg::Rax, false);
        asm.and_rr(Reg::Rax, Reg::Rdx);
        asm.xor_rr32(Reg::Rax, Reg::R11);
        // t1 = S1 + Ch + h + K[i] + W[i] -> r9d
        asm.add_rr32(Reg::R9, Reg::Rax);
        asm.mov_load32(Reg::Rax, Reg::Rsp, 284); // h
        asm.add_rr32(Reg::R9, Reg::Rax);
        asm.mov_load32_sib_disp(Reg::Rax, Reg::R10, Reg::R8, 0); // K[i]
        asm.add_rr32(Reg::R9, Reg::Rax);
        asm.mov_load32_sib_disp(Reg::Rax, Reg::Rsp, Reg::R8, 0); // W[i]
        asm.add_rr32(Reg::R9, Reg::Rax);

        // S0(a) -> r11d
        asm.mov_load32(Reg::Rax, Reg::Rsp, 256); // a
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.mov_rr32(Reg::Rdx, Reg::Rax);
        asm.ror_imm(Reg::Rax, 2, false);
        asm.ror_imm(Reg::Rcx, 13, false);
        asm.ror_imm(Reg::Rdx, 22, false);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_rr32(Reg::R11, Reg::Rax);
        // Maj(a, b, c) = a ^ ((a ^ b) & (a ^ c)) -> eax
        asm.mov_load32(Reg::Rax, Reg::Rsp, 256);
        asm.mov_load32(Reg::Rcx, Reg::Rsp, 260);
        asm.mov_load32(Reg::Rdx, Reg::Rsp, 264);
        asm.xor_rr32(Reg::Rcx, Reg::Rax);
        asm.xor_rr32(Reg::Rdx, Reg::Rax);
        asm.and_rr(Reg::Rcx, Reg::Rdx);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.add_rr32(Reg::R11, Reg::Rax); // r11d = t2

        // State shift
        asm.mov_load32(Reg::Rax, Reg::Rsp, 280); asm.mov_store32(Reg::Rsp, 284, Reg::Rax); // h = g
        asm.mov_load32(Reg::Rax, Reg::Rsp, 276); asm.mov_store32(Reg::Rsp, 280, Reg::Rax); // g = f
        asm.mov_load32(Reg::Rax, Reg::Rsp, 272); asm.mov_store32(Reg::Rsp, 276, Reg::Rax); // f = e
        asm.mov_load32(Reg::Rax, Reg::Rsp, 268); asm.add_rr32(Reg::Rax, Reg::R9); asm.mov_store32(Reg::Rsp, 272, Reg::Rax); // e = d + t1
        asm.mov_load32(Reg::Rax, Reg::Rsp, 264); asm.mov_store32(Reg::Rsp, 268, Reg::Rax); // d = c
        asm.mov_load32(Reg::Rax, Reg::Rsp, 260); asm.mov_store32(Reg::Rsp, 264, Reg::Rax); // c = b
        asm.mov_load32(Reg::Rax, Reg::Rsp, 256); asm.mov_store32(Reg::Rsp, 260, Reg::Rax); // b = a
        asm.add_rr32(Reg::R9, Reg::R11);         asm.mov_store32(Reg::Rsp, 256, Reg::R9);  // a = t1 + t2

        asm.add_ri32(Reg::R8, 4);
        asm.cmp_ri32(Reg::R8, 256);
        asm.jcc(Cond::B, rnd_lp);

        // H[k] += state[k]
        for k in 0..8 {
            asm.mov_load32(Reg::Rax, Reg::Rdi, k * 4);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 256 + k * 4);
            asm.add_rr32(Reg::Rax, Reg::Rdx);
            asm.mov_store32(Reg::Rdi, k * 4, Reg::Rax);
        }

        asm.add_ri32(Reg::Rsi, 64);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 288);
        asm.dec_r64(Reg::Rax);
        asm.mov_store64(Reg::Rsp, 288, Reg::Rax);
        asm.jcc(Cond::Ne, blk_loop);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 296);
        asm.add_ri32(Reg::Rsp, 304);
        asm.jmp(done);
    };

    if features.dispatch {
        let lbl_sw = asm.new_label();
        asm.emit_load_dispatch_caps_rax_preserve();
        asm.test_al_imm8(4); // bit 2 = SHA-NI
        asm.jcc(Cond::E, lbl_sw);
        emit_sha_ni(asm);
        asm.bind_label(lbl_sw);
        emit_sha_scalar(asm);
    } else if features.sha_ni {
        emit_sha_ni(asm);
    } else {
        emit_sha_scalar(asm);
    }

    asm.bind_label(ret_zero);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.jmp(done);

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);

    asm.bind_label(done);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// v0.9 (#7): AVX2 4-block (256B/iter) + 2-block (128B) + 1-block XMM ChaCha20 XOR engine.
/// Strict 16-YMM register allocation (`ymm0..7` dual groups, `ymm8..9` shift temps, `ymm10..11`
/// `vpshufb` rotl16/rotl8 masks, `ymm12..15` base state) with ZERO spills inside the 10-round loop!
/// Entry: `rsi=inp`, `rdi=out`, `rcx=len`, `r8=key`, `r9=nonce`, `r10d=init_ctr`, `r11=chacha20_ro`.
/// Exit:  `rax=orig_len`, `rsp` unchanged.
fn emit_chacha20_avx2_xor_loop(asm: &mut X86Asm) {
    let done_avx2 = asm.new_label();
    asm.sub_ri32(Reg::Rsp, 80);
    asm.mov_store64(Reg::Rsp, 64, Reg::Rcx);
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, done_avx2);

    // Load rotl16/rotl8 masks + base state rows into ymm10..ymm15
    asm.vmovdqu_load_disp_ymm(10, Reg::R11, 112); // ROTL16_MASK
    asm.vmovdqu_load_disp_ymm(11, Reg::R11, 144); // ROTL8_MASK
    asm.vbroadcasti128_ymm(12, Reg::R11, 0);      // Row 0 ("expand 32-byte k")
    asm.vbroadcasti128_ymm(13, Reg::R8, 0);       // Row 1 (key[0..16])
    asm.vbroadcasti128_ymm(14, Reg::R8, 16);      // Row 2 (key[16..32])
    asm.mov_store32(Reg::Rsp, 0, Reg::R10);
    asm.mov_load64(Reg::Rax, Reg::R9, 0);
    asm.mov_store64(Reg::Rsp, 4, Reg::Rax);
    asm.mov_load32(Reg::Rax, Reg::R9, 8);
    asm.mov_store32(Reg::Rsp, 12, Reg::Rax);
    asm.vbroadcasti128_ymm(15, Reg::Rsp, 0);
    asm.vmovdqu_load_disp_ymm(8, Reg::R11, 16);   // [0,0,0,0 | 1,0,0,0]
    asm.vpi32_bin_ymm(0xFE, 15, 15, 8);           // ymm15 = [ctr+0, n0, n1, n2 | ctr+1, n0, n1, n2]
    asm.mov_rr(Reg::R8, Reg::R11);                // preserve chacha20_ro base in r8

    let emit_avx2_qr_groups = |asm: &mut X86Asm, ng: u8| {
        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xFE, b, b, b + 1); }
        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xEF, b + 3, b + 3, b); }
        for g in 0..ng { let b = g * 4; asm.vpshufb_ymm(b + 3, b + 3, 10); }

        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xFE, b + 2, b + 2, b + 3); }
        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xEF, b + 1, b + 1, b + 2); }
        for g in 0..ng {
            let b = g * 4;
            asm.vpslld_imm_ymm(8, b + 1, 12);
            asm.vpsrld_imm_ymm(9, b + 1, 20);
            asm.vpi32_bin_ymm(0xEB, b + 1, 8, 9);
        }

        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xFE, b, b, b + 1); }
        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xEF, b + 3, b + 3, b); }
        for g in 0..ng { let b = g * 4; asm.vpshufb_ymm(b + 3, b + 3, 11); }

        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xFE, b + 2, b + 2, b + 3); }
        for g in 0..ng { let b = g * 4; asm.vpi32_bin_ymm(0xEF, b + 1, b + 1, b + 2); }
        for g in 0..ng {
            let b = g * 4;
            asm.vpslld_imm_ymm(8, b + 1, 7);
            asm.vpsrld_imm_ymm(9, b + 1, 25);
            asm.vpi32_bin_ymm(0xEB, b + 1, 8, 9);
        }
    };

    let emit_avx2_unpack_xor_128 = |asm: &mut X86Asm, b: u8, disp: i32| {
        asm.vperm2i128_ymm(8, b, b + 1, 0x20);     // blk0[0..32]
        asm.vperm2i128_ymm(9, b + 2, b + 3, 0x20); // blk0[32..64]
        asm.vperm2i128_ymm(b, b, b + 1, 0x31);     // blk1[0..32]
        asm.vperm2i128_ymm(b + 2, b + 2, b + 3, 0x31); // blk1[32..64]
        asm.vmovdqu_load_disp_ymm(b + 1, Reg::Rsi, disp);
        asm.vmovdqu_load_disp_ymm(b + 3, Reg::Rsi, disp + 32);
        asm.vpi32_bin_ymm(0xEF, 8, 8, b + 1);
        asm.vpi32_bin_ymm(0xEF, 9, 9, b + 3);
        asm.vmovdqu_load_disp_ymm(b + 1, Reg::Rsi, disp + 64);
        asm.vmovdqu_load_disp_ymm(b + 3, Reg::Rsi, disp + 96);
        asm.vpi32_bin_ymm(0xEF, b, b, b + 1);
        asm.vpi32_bin_ymm(0xEF, b + 2, b + 2, b + 3);
        asm.vmovdqu_store_disp_ymm(Reg::Rdi, disp, 8);
        asm.vmovdqu_store_disp_ymm(Reg::Rdi, disp + 32, 9);
        asm.vmovdqu_store_disp_ymm(Reg::Rdi, disp + 64, b);
        asm.vmovdqu_store_disp_ymm(Reg::Rdi, disp + 96, b + 2);
    };

    let lp4 = asm.new_label();
    let dr4 = asm.new_label();
    let chk_2blk = asm.new_label();
    let dr2 = asm.new_label();
    let chk_1blk = asm.new_label();
    let dr1 = asm.new_label();
    let tail_lt64 = asm.new_label();
    let xor_byte_lp = asm.new_label();

    // 1. 4-block (256B/iter) dual-group AVX2 loop
    asm.cmp_ri32(Reg::Rcx, 256);
    asm.jcc(Cond::B, chk_2blk);
    asm.bind_label(lp4);
    asm.vmovdqa_rr_ymm(0, 12);
    asm.vmovdqa_rr_ymm(1, 13);
    asm.vmovdqa_rr_ymm(2, 14);
    asm.vmovdqa_rr_ymm(3, 15);
    asm.vmovdqa_rr_ymm(4, 12);
    asm.vmovdqa_rr_ymm(5, 13);
    asm.vmovdqa_rr_ymm(6, 14);
    asm.vmovdqu_load_disp_ymm(8, Reg::R8, 176); // CTR_22
    asm.vpi32_bin_ymm(0xFE, 7, 15, 8);
    asm.mov_ri64(Reg::R11, 10);
    asm.bind_label(dr4);
    emit_avx2_qr_groups(asm, 2);
    for g in 0..2u8 {
        let b = g * 4;
        asm.vpshufd_ymm(b + 1, b + 1, 0x39);
        asm.vpshufd_ymm(b + 2, b + 2, 0x4E);
        asm.vpshufd_ymm(b + 3, b + 3, 0x93);
    }
    emit_avx2_qr_groups(asm, 2);
    for g in 0..2u8 {
        let b = g * 4;
        asm.vpshufd_ymm(b + 1, b + 1, 0x93);
        asm.vpshufd_ymm(b + 2, b + 2, 0x4E);
        asm.vpshufd_ymm(b + 3, b + 3, 0x39);
    }
    asm.dec_r64(Reg::R11);
    asm.jcc(Cond::Ne, dr4);

    // Group A (blocks 0,1)
    asm.vpi32_bin_ymm(0xFE, 0, 0, 12);
    asm.vpi32_bin_ymm(0xFE, 1, 1, 13);
    asm.vpi32_bin_ymm(0xFE, 2, 2, 14);
    asm.vpi32_bin_ymm(0xFE, 3, 3, 15);
    emit_avx2_unpack_xor_128(asm, 0, 0);
    // Group B (blocks 2,3)
    asm.vmovdqu_load_disp_ymm(8, Reg::R8, 176);
    asm.vpi32_bin_ymm(0xFE, 8, 15, 8);
    asm.vpi32_bin_ymm(0xFE, 4, 4, 12);
    asm.vpi32_bin_ymm(0xFE, 5, 5, 13);
    asm.vpi32_bin_ymm(0xFE, 6, 6, 14);
    asm.vpi32_bin_ymm(0xFE, 7, 7, 8);
    emit_avx2_unpack_xor_128(asm, 4, 128);

    asm.vmovdqu_load_disp_ymm(8, Reg::R8, 208); // CTR_44
    asm.vpi32_bin_ymm(0xFE, 15, 15, 8);
    asm.add_ri32(Reg::Rsi, 256);
    asm.add_ri32(Reg::Rdi, 256);
    asm.sub_ri32(Reg::Rcx, 256);
    asm.cmp_ri32(Reg::Rcx, 256);
    asm.jcc(Cond::Ae, lp4);

    // 2. 2-block (128B) AVX2 tail
    asm.bind_label(chk_2blk);
    asm.cmp_ri32(Reg::Rcx, 128);
    asm.jcc(Cond::B, chk_1blk);
    asm.vmovdqa_rr_ymm(0, 12);
    asm.vmovdqa_rr_ymm(1, 13);
    asm.vmovdqa_rr_ymm(2, 14);
    asm.vmovdqa_rr_ymm(3, 15);
    asm.mov_ri64(Reg::R11, 10);
    asm.bind_label(dr2);
    emit_avx2_qr_groups(asm, 1);
    asm.vpshufd_ymm(1, 1, 0x39);
    asm.vpshufd_ymm(2, 2, 0x4E);
    asm.vpshufd_ymm(3, 3, 0x93);
    emit_avx2_qr_groups(asm, 1);
    asm.vpshufd_ymm(1, 1, 0x93);
    asm.vpshufd_ymm(2, 2, 0x4E);
    asm.vpshufd_ymm(3, 3, 0x39);
    asm.dec_r64(Reg::R11);
    asm.jcc(Cond::Ne, dr2);
    asm.vpi32_bin_ymm(0xFE, 0, 0, 12);
    asm.vpi32_bin_ymm(0xFE, 1, 1, 13);
    asm.vpi32_bin_ymm(0xFE, 2, 2, 14);
    asm.vpi32_bin_ymm(0xFE, 3, 3, 15);
    emit_avx2_unpack_xor_128(asm, 0, 0);
    asm.vmovdqu_load_disp_ymm(8, Reg::R8, 176); // CTR_22
    asm.vpi32_bin_ymm(0xFE, 15, 15, 8);
    asm.add_ri32(Reg::Rsi, 128);
    asm.add_ri32(Reg::Rdi, 128);
    asm.sub_ri32(Reg::Rcx, 128);

    // 3. 1-block (64B + <64B) VEX.128 XMM tail (reuses low 128-bit lanes of ymm10..ymm15, zero transpose!)
    let emit_xmm_qr = |asm: &mut X86Asm| {
        asm.vpi32_bin_xmm(0xFE, 0, 0, 1);
        asm.vpi32_bin_xmm(0xEF, 3, 3, 0);
        asm.vpshufb_xmm(3, 3, 10);
        asm.vpi32_bin_xmm(0xFE, 2, 2, 3);
        asm.vpi32_bin_xmm(0xEF, 1, 1, 2);
        asm.vpslld_imm_xmm(8, 1, 12);
        asm.vpsrld_imm_xmm(9, 1, 20);
        asm.vpi32_bin_xmm(0xEB, 1, 8, 9);
        asm.vpi32_bin_xmm(0xFE, 0, 0, 1);
        asm.vpi32_bin_xmm(0xEF, 3, 3, 0);
        asm.vpshufb_xmm(3, 3, 11);
        asm.vpi32_bin_xmm(0xFE, 2, 2, 3);
        asm.vpi32_bin_xmm(0xEF, 1, 1, 2);
        asm.vpslld_imm_xmm(8, 1, 7);
        asm.vpsrld_imm_xmm(9, 1, 25);
        asm.vpi32_bin_xmm(0xEB, 1, 8, 9);
    };

    asm.bind_label(chk_1blk);
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, done_avx2);
    asm.vmovdqa_rr_xmm(0, 12);
    asm.vmovdqa_rr_xmm(1, 13);
    asm.vmovdqa_rr_xmm(2, 14);
    asm.vmovdqa_rr_xmm(3, 15);
    asm.mov_ri64(Reg::R11, 10);
    asm.bind_label(dr1);
    emit_xmm_qr(asm);
    asm.vpshufd_xmm(1, 1, 0x39);
    asm.vpshufd_xmm(2, 2, 0x4E);
    asm.vpshufd_xmm(3, 3, 0x93);
    emit_xmm_qr(asm);
    asm.vpshufd_xmm(1, 1, 0x93);
    asm.vpshufd_xmm(2, 2, 0x4E);
    asm.vpshufd_xmm(3, 3, 0x39);
    asm.dec_r64(Reg::R11);
    asm.jcc(Cond::Ne, dr1);
    asm.vpi32_bin_xmm(0xFE, 0, 0, 12);
    asm.vpi32_bin_xmm(0xFE, 1, 1, 13);
    asm.vpi32_bin_xmm(0xFE, 2, 2, 14);
    asm.vpi32_bin_xmm(0xFE, 3, 3, 15);
    asm.vmovdqu_load_disp_xmm(8, Reg::R8, 32); // [1, 0, 0, 0]
    asm.vpi32_bin_xmm(0xFE, 15, 15, 8);

    asm.cmp_ri32(Reg::Rcx, 64);
    asm.jcc(Cond::B, tail_lt64);
    asm.vmovdqu_load_disp_xmm(4, Reg::Rsi, 0);
    asm.vmovdqu_load_disp_xmm(5, Reg::Rsi, 16);
    asm.vmovdqu_load_disp_xmm(6, Reg::Rsi, 32);
    asm.vmovdqu_load_disp_xmm(7, Reg::Rsi, 48);
    asm.vpi32_bin_xmm(0xEF, 0, 0, 4);
    asm.vpi32_bin_xmm(0xEF, 1, 1, 5);
    asm.vpi32_bin_xmm(0xEF, 2, 2, 6);
    asm.vpi32_bin_xmm(0xEF, 3, 3, 7);
    asm.vmovdqu_store_disp_xmm(Reg::Rdi, 0, 0);
    asm.vmovdqu_store_disp_xmm(Reg::Rdi, 16, 1);
    asm.vmovdqu_store_disp_xmm(Reg::Rdi, 32, 2);
    asm.vmovdqu_store_disp_xmm(Reg::Rdi, 48, 3);
    asm.add_ri32(Reg::Rsi, 64);
    asm.add_ri32(Reg::Rdi, 64);
    asm.sub_ri32(Reg::Rcx, 64);
    asm.jmp(chk_1blk);

    asm.bind_label(tail_lt64);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 0, 0);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 16, 1);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 32, 2);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 48, 3);
    asm.lea_disp(Reg::R10, Reg::Rsp, 0);
    asm.xor_rr32(Reg::R9, Reg::R9);
    asm.bind_label(xor_byte_lp);
    asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R9, 1, 1);
    asm.mov_load_sib(Reg::Rdx, Reg::R10, Reg::R9, 1, 1);
    asm.xor_rr32(Reg::Rax, Reg::Rdx);
    asm.mov_store_sib(Reg::Rdi, Reg::R9, 1, Reg::Rax, 1);
    asm.add_ri32(Reg::R9, 1);
    asm.cmp_rr(Reg::R9, Reg::Rcx);
    asm.jcc(Cond::B, xor_byte_lp);

    asm.bind_label(done_avx2);
    asm.mov_load64(Reg::Rax, Reg::Rsp, 64);
    asm.add_ri32(Reg::Rsp, 80);
}

/// v0.9 (#7): Single-block VEX.128 XMM Poly1305 OTK generator (`ctr=0`) for AVX2 AEAD.
/// Reads `[rsp+112]=key_ptr`, `[rsp+120]=nonce_ptr`; writes `otk[0..32]` to `[rsp+176..208]`.
fn emit_chacha20_avx2_otk(asm: &mut X86Asm, ro_id: u32) {
    asm.lea_rip_rodata(Reg::R11, ro_id);
    asm.mov_load64(Reg::R8, Reg::Rsp, 112); // key
    asm.mov_load64(Reg::R9, Reg::Rsp, 120); // nonce
    asm.vmovdqu_load_disp_xmm(10, Reg::R11, 112); // ROTL16_MASK
    asm.vmovdqu_load_disp_xmm(11, Reg::R11, 144); // ROTL8_MASK
    asm.vmovdqu_load_disp_xmm(12, Reg::R11, 0);   // Row 0
    asm.vmovdqu_load_disp_xmm(13, Reg::R8, 0);    // Row 1
    asm.vmovdqu_load_disp_xmm(14, Reg::R8, 16);   // Row 2
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.mov_store32(Reg::Rsp, 240, Reg::Rax);
    asm.mov_load64(Reg::Rax, Reg::R9, 0);
    asm.mov_store64(Reg::Rsp, 244, Reg::Rax);
    asm.mov_load32(Reg::Rax, Reg::R9, 8);
    asm.mov_store32(Reg::Rsp, 252, Reg::Rax);
    asm.vmovdqu_load_disp_xmm(15, Reg::Rsp, 240);

    asm.vmovdqa_rr_xmm(0, 12);
    asm.vmovdqa_rr_xmm(1, 13);
    asm.vmovdqa_rr_xmm(2, 14);
    asm.vmovdqa_rr_xmm(3, 15);
    let dr_otk = asm.new_label();
    asm.mov_ri64(Reg::R11, 10);
    asm.bind_label(dr_otk);
    for step in 0..2 {
        asm.vpi32_bin_xmm(0xFE, 0, 0, 1);
        asm.vpi32_bin_xmm(0xEF, 3, 3, 0);
        asm.vpshufb_xmm(3, 3, 10);
        asm.vpi32_bin_xmm(0xFE, 2, 2, 3);
        asm.vpi32_bin_xmm(0xEF, 1, 1, 2);
        asm.vpslld_imm_xmm(8, 1, 12);
        asm.vpsrld_imm_xmm(9, 1, 20);
        asm.vpi32_bin_xmm(0xEB, 1, 8, 9);
        asm.vpi32_bin_xmm(0xFE, 0, 0, 1);
        asm.vpi32_bin_xmm(0xEF, 3, 3, 0);
        asm.vpshufb_xmm(3, 3, 11);
        asm.vpi32_bin_xmm(0xFE, 2, 2, 3);
        asm.vpi32_bin_xmm(0xEF, 1, 1, 2);
        asm.vpslld_imm_xmm(8, 1, 7);
        asm.vpsrld_imm_xmm(9, 1, 25);
        asm.vpi32_bin_xmm(0xEB, 1, 8, 9);
        if step == 0 {
            asm.vpshufd_xmm(1, 1, 0x39);
            asm.vpshufd_xmm(2, 2, 0x4E);
            asm.vpshufd_xmm(3, 3, 0x93);
        } else {
            asm.vpshufd_xmm(1, 1, 0x93);
            asm.vpshufd_xmm(2, 2, 0x4E);
            asm.vpshufd_xmm(3, 3, 0x39);
        }
    }
    asm.dec_r64(Reg::R11);
    asm.jcc(Cond::Ne, dr_otk);
    asm.vpi32_bin_xmm(0xFE, 0, 0, 12);
    asm.vpi32_bin_xmm(0xFE, 1, 1, 13);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 176, 0);
    asm.vmovdqu_store_disp_xmm(Reg::Rsp, 192, 1);
}

/// Hardware AVX-512 16-block (1,024B/iter), AVX2 4-block (256B/iter, v0.9 #7), and scalar fallback
/// for `crypto::chacha20_xor`. 100% in-place safe (`inp == out`)!
#[allow(clippy::too_many_arguments)]
fn emit_chacha20_xor(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    key: VReg,
    k_loff: i32,
    nonce: VReg,
    n_loff: i32,
    counter: VReg,
    inp: VReg,
    in_loff: i32,
    in_off: VReg,
    out: VReg,
    out_loff: i32,
    out_off: VReg,
    len: VReg,
    ro_id: u32,
    features: CpuFeatures,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let ret_zero = asm.new_label();
    let done = asm.new_label();

    // Bounds checks: key.len >= 32, nonce.len >= 12, len <= i64::MAX, in & out slices in range
    asm.mov_load64(Reg::Rdx, Reg::Rbp, k_loff);
    asm.cmp_ri32(Reg::Rdx, 32);
    asm.jcc(Cond::B, ret_einval);
    asm.mov_load64(Reg::Rdx, Reg::Rbp, n_loff);
    asm.cmp_ri32(Reg::Rdx, 12);
    asm.jcc(Cond::B, ret_einval);

    let r_len = layout.read_gpr(asm, len, Reg::Rcx);
    if r_len != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_len); }
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::L, ret_einval); // reject len > i64::MAX

    let r_io = layout.read_gpr(asm, in_off, Reg::R8);
    if r_io != Reg::R8 { asm.mov_rr(Reg::R8, r_io); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, in_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::B, ret_einval);

    let r_oo = layout.read_gpr(asm, out_off, Reg::R9);
    if r_oo != Reg::R9 { asm.mov_rr(Reg::R9, r_oo); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, out_loff);
    asm.cmp_rr(Reg::R9, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R9);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::B, ret_einval);

    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, ret_zero);

    // Compute `rsi = inp + in_off`, `rdi = out + out_off`, then load `r8 = key`, `r9 = nonce`, `r10d = counter`
    let r_in = layout.read_gpr(asm, inp, Reg::Rsi);
    if r_in != Reg::Rsi { asm.mov_rr(Reg::Rsi, r_in); }
    asm.add_rr(Reg::Rsi, Reg::R8);
    let r_out = layout.read_gpr(asm, out, Reg::Rdi);
    if r_out != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_out); }
    asm.add_rr(Reg::Rdi, Reg::R9);

    let r_key = layout.read_gpr(asm, key, Reg::R8);
    if r_key != Reg::R8 { asm.mov_rr(Reg::R8, r_key); }
    let r_nonce = layout.read_gpr(asm, nonce, Reg::R9);
    if r_nonce != Reg::R9 { asm.mov_rr(Reg::R9, r_nonce); }
    let r_ctr = layout.read_gpr(asm, counter, Reg::R10);
    if r_ctr != Reg::R10 { asm.mov_rr32(Reg::R10, r_ctr); }
    asm.lea_rip_rodata(Reg::R11, ro_id);

    let emit_chacha_avx512 = |asm: &mut X86Asm, do_vzu: bool| {
        // Stack scratch (272B, 16B-aligned): [rsp+0..256] = 256B tail keystream, [rsp+256] = orig_len
        asm.sub_ri32(Reg::Rsp, 272);
        asm.mov_store64(Reg::Rsp, 256, Reg::Rcx);

        // Broadcast constant row0, key row1, key row2 into zmm16..zmm18
        asm.vbroadcasti32x4_zmm(16, Reg::R11, 0);
        asm.vbroadcasti32x4_zmm(17, Reg::R8, 0);
        asm.vbroadcasti32x4_zmm(18, Reg::R8, 16);

        // Stage [ctr, n0, n1, n2] at [rsp+0..16] and broadcast into zmm19 + [0,1,2,3]
        asm.mov_store32(Reg::Rsp, 0, Reg::R10);
        asm.mov_load64(Reg::Rax, Reg::R9, 0);
        asm.mov_store64(Reg::Rsp, 4, Reg::Rax);
        asm.mov_load32(Reg::Rax, Reg::R9, 8);
        asm.mov_store32(Reg::Rsp, 12, Reg::Rax);
        asm.vbroadcasti32x4_zmm(19, Reg::Rsp, 0);
        asm.vmovdqu64_load_disp_zmm(25, Reg::R11, 16); // CTR_0123
        asm.vpi32_bin_zmm(0xFE, 19, 19, 25);           // zmm19 = [ctr+0..ctr+3]
        asm.vbroadcasti32x4_zmm(23, Reg::R11, 80);     // CTR_STEP_4
        asm.vbroadcasti32x4_zmm(24, Reg::R11, 96);     // CTR_STEP_16

        let emit_qr_groups = |asm: &mut X86Asm, ng: u8| {
            // Interleaved quarter-round across `ng` 4-block ZMM groups (maximizes Zen 5 dual-pipe ILP!)
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b, b, b + 1); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 3, b + 3, b); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 3, b + 3, 16); }

            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, b + 3); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 1, b + 1, b + 2); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 1, b + 1, 12); }

            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b, b, b + 1); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 3, b + 3, b); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 3, b + 3, 8); }

            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, b + 3); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 1, b + 1, b + 2); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 1, b + 1, 7); }
        };
        let emit_transpose_4x4 = |asm: &mut X86Asm, b: u8| {
            // Transpose 4 row-vectors [b..b+4] into 4 sequential 64-byte ChaCha blocks in [b..b+4]
            asm.vshufi32x4_zmm(25, b, b + 1, 0x44);
            asm.vshufi32x4_zmm(26, b + 2, b + 3, 0x44);
            asm.vshufi32x4_zmm(27, b, b + 1, 0xEE);
            asm.vshufi32x4_zmm(28, b + 2, b + 3, 0xEE);
            asm.vshufi32x4_zmm(b, 25, 26, 0x88);
            asm.vshufi32x4_zmm(b + 1, 25, 26, 0xDD);
            asm.vshufi32x4_zmm(b + 2, 27, 28, 0x88);
            asm.vshufi32x4_zmm(b + 3, 27, 28, 0xDD);
        };

        let loop4_check = asm.new_label();
        let loop16 = asm.new_label();
        let dr16 = asm.new_label();
        let loop4 = asm.new_label();
        let dr4 = asm.new_label();
        let tail_lt256 = asm.new_label();
        let avx_done = asm.new_label();

        // Main 16-block (1,024B/iter) loop
        asm.cmp_ri32(Reg::Rcx, 1024);
        asm.jcc(Cond::B, loop4_check);
        asm.vpi32_bin_zmm(0xFE, 20, 19, 23);
        asm.vpi32_bin_zmm(0xFE, 21, 20, 23);
        asm.vpi32_bin_zmm(0xFE, 22, 21, 23);

        asm.bind_label(loop16);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vmovdqa64_rr_zmm(b, 16);
            asm.vmovdqa64_rr_zmm(b + 1, 17);
            asm.vmovdqa64_rr_zmm(b + 2, 18);
            asm.vmovdqa64_rr_zmm(b + 3, 19 + g);
        }
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr16);
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x39);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x93);
        }
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x93);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x39);
        }
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr16);

        for g in 0..4u8 {
            let b = g * 4;
            let disp = (g as i32) * 256;
            asm.vpi32_bin_zmm(0xFE, b, b, 16);
            asm.vpi32_bin_zmm(0xFE, b + 1, b + 1, 17);
            asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, 18);
            asm.vpi32_bin_zmm(0xFE, b + 3, b + 3, 19 + g);
            emit_transpose_4x4(asm, b);
            // Load-all-before-store per 256B group (100% safe for in-place `inp == out`!)
            asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, disp);
            asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, disp + 64);
            asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, disp + 128);
            asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, disp + 192);
            asm.vpxorq_zmm(b, b, 25);
            asm.vpxorq_zmm(b + 1, b + 1, 26);
            asm.vpxorq_zmm(b + 2, b + 2, 27);
            asm.vpxorq_zmm(b + 3, b + 3, 28);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp, b);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 64, b + 1);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 128, b + 2);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 192, b + 3);
        }
        asm.vpi32_bin_zmm(0xFE, 19, 19, 24);
        asm.vpi32_bin_zmm(0xFE, 20, 20, 24);
        asm.vpi32_bin_zmm(0xFE, 21, 21, 24);
        asm.vpi32_bin_zmm(0xFE, 22, 22, 24);
        asm.add_ri32(Reg::Rsi, 1024);
        asm.add_ri32(Reg::Rdi, 1024);
        asm.sub_ri32(Reg::Rcx, 1024);
        asm.cmp_ri32(Reg::Rcx, 1024);
        asm.jcc(Cond::Ae, loop16);

        // 4-block (256B/iter) + <256B tail loop
        asm.bind_label(loop4_check);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::E, avx_done);

        asm.bind_label(loop4);
        asm.vmovdqa64_rr_zmm(0, 16);
        asm.vmovdqa64_rr_zmm(1, 17);
        asm.vmovdqa64_rr_zmm(2, 18);
        asm.vmovdqa64_rr_zmm(3, 19);
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr4);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x39);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x93);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x93);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x39);
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr4);

        asm.vpi32_bin_zmm(0xFE, 0, 0, 16);
        asm.vpi32_bin_zmm(0xFE, 1, 1, 17);
        asm.vpi32_bin_zmm(0xFE, 2, 2, 18);
        asm.vpi32_bin_zmm(0xFE, 3, 3, 19);
        emit_transpose_4x4(asm, 0);
        asm.vpi32_bin_zmm(0xFE, 19, 19, 23);

        asm.cmp_ri32(Reg::Rcx, 256);
        asm.jcc(Cond::B, tail_lt256);
        asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, 64);
        asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, 128);
        asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, 192);
        asm.vpxorq_zmm(0, 0, 25);
        asm.vpxorq_zmm(1, 1, 26);
        asm.vpxorq_zmm(2, 2, 27);
        asm.vpxorq_zmm(3, 3, 28);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 1);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 128, 2);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 192, 3);
        asm.add_ri32(Reg::Rsi, 256);
        asm.add_ri32(Reg::Rdi, 256);
        asm.sub_ri32(Reg::Rcx, 256);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::Ne, loop4);
        asm.jmp(avx_done);

        // v0.8: Zero-STLF AVX-512BW masked < 256B final tail (0 stack spills, 0 scalar loops!)
        asm.bind_label(tail_lt256);
        emit_chacha_tail_lt256_avx512(asm, 0, 4, avx_done);

        asm.bind_label(avx_done);
        if do_vzu { asm.vzeroupper(); }
        asm.mov_load64(Reg::Rax, Reg::Rsp, 256);
        asm.add_ri32(Reg::Rsp, 272);
        asm.jmp(done);
    };
    let emit_chacha_scalar = |asm: &mut X86Asm| {
        // Compact baseline x86-64 RFC 8439 fallback (for --cpu scalar and dispatch pre-AVX2 CPUs)
        // [rsp+0..64] = init state, [rsp+64..128] = working state, [rsp+128] = orig_len
        asm.sub_ri32(Reg::Rsp, 144);
        asm.mov_store64(Reg::Rsp, 128, Reg::Rcx);

        // Init state [rsp+0..64]
        asm.mov_load64(Reg::Rax, Reg::R11, 0);  asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
        asm.mov_load64(Reg::Rax, Reg::R11, 8);  asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
        for k in 0..4 {
            asm.mov_load64(Reg::Rax, Reg::R8, k * 8);
            asm.mov_store64(Reg::Rsp, 16 + k * 8, Reg::Rax);
        }
        asm.mov_store32(Reg::Rsp, 48, Reg::R10);
        asm.mov_load64(Reg::Rax, Reg::R9, 0);   asm.mov_store64(Reg::Rsp, 52, Reg::Rax);
        asm.mov_load32(Reg::Rax, Reg::R9, 8);   asm.mov_store32(Reg::Rsp, 60, Reg::Rax);

        let emit_scalar_qr = |asm: &mut X86Asm, a: i32, b: i32, c: i32, d: i32| {
            let (oa, ob, oc, od) = (64 + a * 4, 64 + b * 4, 64 + c * 4, 64 + d * 4);
            asm.mov_load32(Reg::Rax, Reg::Rsp, oa);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, ob);
            asm.mov_load32(Reg::R8, Reg::Rsp, oc);
            asm.mov_load32(Reg::R9, Reg::Rsp, od);
            asm.add_rr32(Reg::Rax, Reg::Rdx); asm.xor_rr32(Reg::R9, Reg::Rax); asm.rol_imm(Reg::R9, 16, false);
            asm.add_rr32(Reg::R8, Reg::R9);   asm.xor_rr32(Reg::Rdx, Reg::R8); asm.rol_imm(Reg::Rdx, 12, false);
            asm.add_rr32(Reg::Rax, Reg::Rdx); asm.xor_rr32(Reg::R9, Reg::Rax); asm.rol_imm(Reg::R9, 8, false);
            asm.add_rr32(Reg::R8, Reg::R9);   asm.xor_rr32(Reg::Rdx, Reg::R8); asm.rol_imm(Reg::Rdx, 7, false);
            asm.mov_store32(Reg::Rsp, oa, Reg::Rax);
            asm.mov_store32(Reg::Rsp, ob, Reg::Rdx);
            asm.mov_store32(Reg::Rsp, oc, Reg::R8);
            asm.mov_store32(Reg::Rsp, od, Reg::R9);
        };

        let blk_loop = asm.new_label();
        let dr_lp = asm.new_label();
        let take_ok = asm.new_label();
        let xor_lp = asm.new_label();

        asm.bind_label(blk_loop);
        for k in 0..8 {
            asm.mov_load64(Reg::Rax, Reg::Rsp, k * 8);
            asm.mov_store64(Reg::Rsp, 64 + k * 8, Reg::Rax);
        }
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr_lp);
        emit_scalar_qr(asm, 0, 4, 8, 12);
        emit_scalar_qr(asm, 1, 5, 9, 13);
        emit_scalar_qr(asm, 2, 6, 10, 14);
        emit_scalar_qr(asm, 3, 7, 11, 15);
        emit_scalar_qr(asm, 0, 5, 10, 15);
        emit_scalar_qr(asm, 1, 6, 11, 12);
        emit_scalar_qr(asm, 2, 7, 8, 13);
        emit_scalar_qr(asm, 3, 4, 9, 14);
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr_lp);

        for k in 0..16 {
            asm.mov_load32(Reg::Rax, Reg::Rsp, 64 + k * 4);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, k * 4);
            asm.add_rr32(Reg::Rax, Reg::Rdx);
            asm.mov_store32(Reg::Rsp, 64 + k * 4, Reg::Rax);
        }

        asm.mov_rr(Reg::R8, Reg::Rcx);
        asm.cmp_ri32(Reg::R8, 64);
        asm.jcc(Cond::Be, take_ok);
        asm.mov_ri64(Reg::R8, 64);
        asm.bind_label(take_ok);

        asm.lea_disp(Reg::R10, Reg::Rsp, 64);
        asm.xor_rr32(Reg::R9, Reg::R9);
        asm.bind_label(xor_lp);
        asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R9, 1, 1);
        asm.mov_load_sib(Reg::Rdx, Reg::R10, Reg::R9, 1, 1);
        asm.xor_rr32(Reg::Rax, Reg::Rdx);
        asm.mov_store_sib(Reg::Rdi, Reg::R9, 1, Reg::Rax, 1);
        asm.add_ri32(Reg::R9, 1);
        asm.cmp_rr(Reg::R9, Reg::R8);
        asm.jcc(Cond::B, xor_lp);

        asm.add_rr(Reg::Rsi, Reg::R8);
        asm.add_rr(Reg::Rdi, Reg::R8);
        asm.sub_rr(Reg::Rcx, Reg::R8);
        asm.mov_load32(Reg::Rax, Reg::Rsp, 48);
        asm.add_ri32_32(Reg::Rax, 1);
        asm.mov_store32(Reg::Rsp, 48, Reg::Rax);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::Ne, blk_loop);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 128);
        asm.add_ri32(Reg::Rsp, 144);
        asm.jmp(done);
    };

    if features.dispatch {
        let lbl_try_avx2 = asm.new_label();
        let lbl_sw = asm.new_label();
        asm.emit_load_dispatch_caps_rax_preserve();
        asm.test_al_imm8(2); // bit 1 = AVX-512
        asm.jcc(Cond::E, lbl_try_avx2);
        emit_chacha_avx512(asm, true);

        asm.bind_label(lbl_try_avx2);
        asm.test_al_imm8(1); // bit 0 = AVX2
        asm.jcc(Cond::E, lbl_sw);
        emit_chacha20_avx2_xor_loop(asm);
        asm.vzeroupper();
        asm.jmp(done);

        asm.bind_label(lbl_sw);
        emit_chacha_scalar(asm);
    } else if features.avx512 {
        *used_avx = true;
        emit_chacha_avx512(asm, false);
    } else if features.avx2 {
        *used_avx = true;
        emit_chacha20_avx2_xor_loop(asm);
        asm.jmp(done);
    } else {
        emit_chacha_scalar(asm);
    }

    asm.bind_label(ret_zero);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.jmp(done);

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);

    asm.bind_label(done);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Helper: 5x5 radix-2^26 8-lane AVX-512 `vpmuludq` product `(z0..z4) * (p0..p4=z10..z14, s1..s4=z15..z18) -> (d0..d4=z19..z23)`.
/// Uses `z28..z31` as product temporaries (zero spills, 4-wide ILP on Zen 5!).
fn emit_poly_avx512_5x5_mul(asm: &mut X86Asm) {
    // d0 = h0*p0 + h1*s4 + h2*s3 + h3*s2 + h4*s1
    // d1 = h0*p1 + h1*p0 + h2*s4 + h3*s3 + h4*s2
    // d2 = h0*p2 + h1*p1 + h2*p0 + h3*s4 + h4*s3
    // d3 = h0*p3 + h1*p2 + h2*p1 + h3*p0 + h4*s4
    // d4 = h0*p4 + h1*p3 + h2*p2 + h3*p1 + h4*p0
    let rows: [(u8, [u8; 5]); 5] = [
        (19, [10, 18, 17, 16, 15]),
        (20, [11, 10, 18, 17, 16]),
        (21, [12, 11, 10, 18, 17]),
        (22, [13, 12, 11, 10, 18]),
        (23, [14, 13, 12, 11, 10]),
    ];
    // Term 0: h0 * col[0] -> d0..d4
    for &(d, cols) in &rows {
        asm.vpmuludq_zmm(d, 0, cols[0]);
    }
    // Terms 1..4: accumulate in interleaved bursts of 4 temps (z28..z31) for full pipeline throughput
    for term in 1..5usize {
        let h = term as u8;
        asm.vpmuludq_zmm(28, h, rows[0].1[term]);
        asm.vpmuludq_zmm(29, h, rows[1].1[term]);
        asm.vpmuludq_zmm(30, h, rows[2].1[term]);
        asm.vpmuludq_zmm(31, h, rows[3].1[term]);
        asm.vpaddq_zmm(19, 19, 28);
        asm.vpaddq_zmm(20, 20, 29);
        asm.vpaddq_zmm(21, 21, 30);
        asm.vpaddq_zmm(22, 22, 31);
        asm.vpmuludq_zmm(28, h, rows[4].1[term]);
        asm.vpaddq_zmm(23, 23, 28);
    }
}

/// Hardware RFC 8439 Poly1305 multi-block kernel (`crypto::poly1305_blocks`):
/// - On `Avx512` (`blocks >= 16 && hibit == 1`): 8-way parallel `vpmuludq` (`radix 2^26`, 128B/iter)
///   with lane-permuted `vpunpck{l,h}qdq` transpose and exact horizontal combine (`R^{8-l(q)}`)!
/// - Trailing `< 8` blocks & `Scalar|Avx2`: 2-way `MUL+ADC` (32B/iter) + 1-way `MUL+ADC` (16B/iter).
#[allow(clippy::too_many_arguments)]
fn emit_poly1305_blocks(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    st: VReg,
    st_loff: i32,
    data: VReg,
    data_loff: i32,
    off: VReg,
    blocks: VReg,
    hibit: VReg,
    const_blocks: Option<u64>,
    features: CpuFeatures,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let ret_zero = asm.new_label();
    let done = asm.new_label();

    // Bounds check: st.len >= 40, hibit <= 1, blocks < 2^59, off <= data.len && data.len - off >= blocks * 16
    asm.mov_load64(Reg::Rdx, Reg::Rbp, st_loff);
    asm.cmp_ri32(Reg::Rdx, 40);
    asm.jcc(Cond::B, ret_einval);

    let r_hb = layout.read_gpr(asm, hibit, Reg::R10);
    if r_hb != Reg::R10 { asm.mov_rr(Reg::R10, r_hb); }
    asm.cmp_ri32(Reg::R10, 1);
    asm.jcc(Cond::A, ret_einval);

    let r_blk = layout.read_gpr(asm, blocks, Reg::Rcx);
    if r_blk != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_blk); }
    asm.mov_rr(Reg::Rax, Reg::Rcx);
    asm.shift_imm(5, Reg::Rax, 59, true); // shr rax, 59
    asm.test_rr(Reg::Rax, Reg::Rax);
    asm.jcc(Cond::Ne, ret_einval);

    let r_off = layout.read_gpr(asm, off, Reg::R8);
    if r_off != Reg::R8 { asm.mov_rr(Reg::R8, r_off); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, data_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.mov_rr(Reg::Rax, Reg::Rcx);
    asm.shift_imm(4, Reg::Rax, 4, true); // shl rax, 4 (blocks * 16)
    asm.cmp_rr(Reg::Rdx, Reg::Rax);
    asm.jcc(Cond::B, ret_einval);

    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, ret_zero);

    let r_st = layout.read_gpr(asm, st, Reg::Rdi);
    if r_st != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_st); }
    let r_data = layout.read_gpr(asm, data, Reg::Rsi);
    if r_data != Reg::Rsi { asm.mov_rr(Reg::Rsi, r_data); }
    asm.add_rr(Reg::Rsi, Reg::R8);

    // 128B 16B-aligned stack scratch:
    // [rsp+0]=r0, [rsp+8]=r1, [rsp+16]=s1, [rsp+24]=st_ptr, [rsp+32]=orig_blocks, [rsp+40]=hibit,
    // [rsp+48]=p0(R^2), [rsp+56]=p1(R^2), [rsp+64]=p2(R^2), [rsp+72]=q1, [rsp+80]=b1,
    // [rsp+88]=a0, [rsp+96]=a1, [rsp+104]=a2
    asm.sub_ri32(Reg::Rsp, 128);
    asm.mov_store64(Reg::Rsp, 24, Reg::Rdi);
    asm.mov_store64(Reg::Rsp, 32, Reg::Rcx);
    asm.mov_store64(Reg::Rsp, 40, Reg::R10);

    // Clamp r0, r1 and precompute s1 = r1 + (r1 >> 2)
    asm.mov_load64(Reg::Rax, Reg::Rdi, 24);
    asm.mov_ri64(Reg::Rdx, 0x0ffffffc0fffffffu64);
    asm.and_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 0, Reg::Rax);

    asm.mov_load64(Reg::Rax, Reg::Rdi, 32);
    asm.mov_ri64(Reg::Rdx, 0x0ffffffc0ffffffcu64);
    asm.and_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
    asm.mov_rr(Reg::Rdx, Reg::Rax);
    asm.shift_imm(5, Reg::Rdx, 2, true);
    asm.add_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

    // Load (h0=r8, h1=r9, h2=r10) and normalize arbitrary incoming h2 to <= 4
    asm.mov_load64(Reg::R8, Reg::Rdi, 0);
    asm.mov_load64(Reg::R9, Reg::Rdi, 8);
    asm.mov_load64(Reg::R10, Reg::Rdi, 16);
    asm.mov_rr(Reg::Rax, Reg::R10);
    asm.shift_imm(5, Reg::Rax, 2, true);
    asm.and_ri32(Reg::R10, 3);
    asm.mov_ri64(Reg::Rdx, 5);
    asm.mul_r(Reg::Rdx);
    asm.add_rr(Reg::R8, Reg::Rax);
    asm.adc_rr(Reg::R9, Reg::Rdx);
    asm.adc_ri32(Reg::R10, 0);

    let blk2_check = asm.new_label();
    let blk2_r2_ready = asm.new_label();
    let blk1_check = asm.new_label();
    let blk1_loop = asm.new_label();
    let poly_store = asm.new_label();

    // When `blocks` is statically known to be `1` (e.g. AAD/tail/lengths block in AEAD), skip emitting
    // 6.5 KiB of unreachable 8-way AVX-512 + 2-way MUL+ADC code and fall straight into `blk1_loop`!
    let skip_multi = matches!(const_blocks, Some(1));
    emit_poly1305_core(asm, features, skip_multi, used_avx, blk2_check, blk2_r2_ready, blk1_check, blk1_loop, poly_store);

    // Store updated (h0, h1, h2) back to st[0..24]
    asm.bind_label(poly_store);
    asm.mov_load64(Reg::Rdi, Reg::Rsp, 24);
    asm.mov_store64(Reg::Rdi, 0, Reg::R8);
    asm.mov_store64(Reg::Rdi, 8, Reg::R9);
    asm.mov_store64(Reg::Rdi, 16, Reg::R10);
    asm.mov_load64(Reg::Rax, Reg::Rsp, 32);
    asm.add_ri32(Reg::Rsp, 128);
    asm.jmp(done);

    asm.bind_label(ret_zero);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.jmp(done);

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);

    asm.bind_label(done);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Zero-STLF AVX-512BW masked `< 256B` ChaCha20 XOR tail (`first_zmm .. first_zmm + n_blocks`).
/// Preconditions: `1 <= rcx < n_blocks * 64`, `rsi = inp`, `rdi = out`. Clobbers `rax, rcx, zmm25, k1`.
fn emit_chacha_tail_lt256_avx512(asm: &mut X86Asm, first_zmm: u8, n_blocks: u8, done_lbl: usize) {
    for idx in 0..n_blocks {
        let z = first_zmm + idx;
        let disp = (idx as i32) * 64;
        let partial = asm.new_label();
        let next_chunk = if idx + 1 < n_blocks { Some(asm.new_label()) } else { None };
        asm.cmp_ri32(Reg::Rcx, 64);
        asm.jcc(Cond::B, partial);
        asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, disp);
        asm.vpxorq_zmm(z, z, 25);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp, z);
        asm.sub_ri32(Reg::Rcx, 64);
        asm.jcc(Cond::E, done_lbl);
        if let Some(nc) = next_chunk {
            asm.jmp(nc);
        } else {
            asm.jmp(done_lbl);
        }
        asm.bind_label(partial);
        // 1 <= rcx <= 63 => mask = (1u64 << rcx) - 1 (exact 64-bit byte mask without overflow!)
        asm.mov_ri64(Reg::Rax, 1);
        asm.shift_cl(4, Reg::Rax, true);
        asm.sub_ri32(Reg::Rax, 1);
        asm.kmovq_kr(1, Reg::Rax);
        asm.vmovdqu8_load_disp_zmm_k(25, Reg::Rsi, disp, 1, true);
        asm.vpxorq_zmm(z, z, 25);
        asm.vmovdqu8_store_disp_zmm_k(Reg::Rdi, disp, z, 1);
        asm.jmp(done_lbl);
        if let Some(nc) = next_chunk {
            asm.bind_label(nc);
        }
    }
}

/// Shared Poly1305 multi-block core operating on the standard `[rsp+0..112]` base frame:
/// `[rsp+0]=r0, [rsp+8]=r1, [rsp+16]=s1, [rsp+40]=hibit, [rsp+48..88]=R^2(p0,p1,p2,q1,b1), [rsp+88..112]=A(a0,a1,a2)`.
/// Inputs: `(r8, r9, r10) = H`, `rsi = data_ptr`, `rcx = blocks`.
/// Outputs: updated `(r8, r9, r10) = H`, `rsi += blocks*16`, `rcx = 0`, jumping to `poly_done`.
/// v0.8: Captures exact `R^2` during `p == 2` of AVX-512 power setup so 2-way tail NEVER recomputes `R^2`!
#[allow(clippy::too_many_arguments)]
fn emit_poly1305_core(
    asm: &mut X86Asm,
    features: CpuFeatures,
    skip_multi: bool,
    used_avx: &mut bool,
    blk2_check: usize,
    blk2_r2_ready: usize,
    blk1_check: usize,
    blk1_loop: usize,
    poly_done: usize,
) {
    // AVX-512 8-way parallel `vpmuludq` radix-2^26 fast path (128B/iter) when blocks >= 16 && hibit == 1
    if (features.avx512 || features.dispatch) && !skip_multi {
        if !features.dispatch {
            *used_avx = true;
        }
        asm.cmp_ri32(Reg::Rcx, 16);
        asm.jcc(Cond::B, blk2_check);
        if features.dispatch {
            asm.emit_load_dispatch_caps_rax_preserve();
            asm.test_al_imm8(2); // bit 1 = AVX-512
            asm.jcc(Cond::E, blk2_check);
        }
        asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
        asm.cmp_ri32(Reg::Rax, 1);
        asm.jcc(Cond::Ne, blk1_loop);

        const B: i32 = 640;
        asm.sub_ri32(Reg::Rsp, B);
        asm.mov_store64(Reg::Rsp, 576, Reg::R8);  // h0
        asm.mov_store64(Reg::Rsp, 584, Reg::R9);  // h1
        asm.mov_store64(Reg::Rsp, 592, Reg::R10); // h2
        asm.mov_store64(Reg::Rsp, 600, Reg::Rcx); // blocks
        asm.mov_store64(Reg::Rsp, 608, Reg::Rsi); // data ptr

        asm.mov_load64(Reg::R8, Reg::Rsp, B + 0); // cur0 = r0
        asm.mov_load64(Reg::R9, Reg::Rsp, B + 8); // cur1 = r1
        asm.xor_rr32(Reg::R10, Reg::R10);         // cur2 = 0

        // R3-4: Compute R^1..R^4 in scalar (capturing exact R^2 at p=2!), then compute R^5..R^8 in 1 vectorized
        // AVX-512 5x5 multiply and interleave `[R^8, R^4, R^7, R^3, R^6, R^2, R^5, R^1]` via 9 aligned 64B stores!
        for p in 1..=4usize {
            if p == 2 {
                asm.mov_store64(Reg::Rsp, B + 48, Reg::R8);  // p0
                asm.mov_store64(Reg::Rsp, B + 56, Reg::R9);  // p1
                asm.mov_store64(Reg::Rsp, B + 64, Reg::R10); // p2
                asm.mov_rr(Reg::Rax, Reg::R9);
                asm.shift_imm(5, Reg::Rax, 2, true);
                asm.mov_rr(Reg::Rdx, Reg::R10);
                asm.shift_imm(4, Reg::Rdx, 62, true);
                asm.or_rr(Reg::Rax, Reg::Rdx);
                asm.mov_store64(Reg::Rsp, B + 72, Reg::Rax); // q1
                asm.mov_rr(Reg::Rax, Reg::R9);
                asm.and_ri32(Reg::Rax, 3);
                asm.mov_store64(Reg::Rsp, B + 80, Reg::Rax); // b1
            }

            let store_limb = |asm: &mut X86Asm, l: u8| {
                match p {
                    1 => { asm.vmovq_x_r(0, Reg::Rax); asm.vmovdqa64_rr_zmm(20 + l, 0); }
                    2 => { asm.vmovq_x_r(0, Reg::Rax); asm.vmovdqa64_rr_zmm(25 + l, 0); }
                    3 => { asm.vmovq_x_r(5 + l, Reg::Rax); }
                    _ => {
                        asm.vmovq_x_r(l, Reg::Rax);
                        asm.vpbroadcastq_zmm_r64(10 + l, Reg::Rax);
                        if l > 0 {
                            asm.lea_mul5(Reg::Rdx, Reg::Rax);
                            asm.vpbroadcastq_zmm_r64(14 + l, Reg::Rdx);
                        }
                    }
                }
            };

            // c0 = cur0 & 0x3ffffff
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.and_ri32(Reg::Rax, 0x3ff_ffff);
            store_limb(asm, 0);

            // c1 = (cur0 >> 26) & 0x3ffffff
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.shift_imm(5, Reg::Rax, 26, true);
            asm.and_ri32(Reg::Rax, 0x3ff_ffff);
            store_limb(asm, 1);

            // c2 = ((cur0 >> 52) | (cur1 << 12)) & 0x3ffffff
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.shift_imm(5, Reg::Rax, 52, true);
            asm.mov_rr(Reg::Rdx, Reg::R9);
            asm.shift_imm(4, Reg::Rdx, 12, true);
            asm.or_rr(Reg::Rax, Reg::Rdx);
            asm.and_ri32(Reg::Rax, 0x3ff_ffff);
            store_limb(asm, 2);

            // c3 = (cur1 >> 14) & 0x3ffffff
            asm.mov_rr(Reg::Rax, Reg::R9);
            asm.shift_imm(5, Reg::Rax, 14, true);
            asm.and_ri32(Reg::Rax, 0x3ff_ffff);
            store_limb(asm, 3);

            // c4 = (cur1 >> 40) | (cur2 << 24)
            asm.mov_rr(Reg::Rax, Reg::R9);
            asm.shift_imm(5, Reg::Rax, 40, true);
            asm.mov_rr(Reg::Rdx, Reg::R10);
            asm.shift_imm(4, Reg::Rdx, 24, true);
            asm.or_rr(Reg::Rax, Reg::Rdx);
            store_limb(asm, 4);

            if p < 4 {
                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 0);
                asm.mul_r(Reg::R8);
                asm.mov_rr(Reg::R11, Reg::Rax);
                asm.mov_rr(Reg::Rdi, Reg::Rdx);
                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 16);
                asm.mul_r(Reg::R9);
                asm.add_rr(Reg::R11, Reg::Rax);
                asm.adc_rr(Reg::Rdi, Reg::Rdx);

                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 8);
                asm.mul_r(Reg::R8);
                asm.mov_rr(Reg::R8, Reg::Rax);
                asm.add_rr(Reg::R8, Reg::Rdi);
                asm.adc_ri32(Reg::Rdx, 0);
                asm.mov_rr(Reg::Rdi, Reg::Rdx);

                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 0);
                asm.mul_r(Reg::R9);
                asm.add_rr(Reg::R8, Reg::Rax);
                asm.adc_rr(Reg::Rdi, Reg::Rdx);

                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 16);
                asm.mul_r(Reg::R10);
                asm.add_rr(Reg::R8, Reg::Rax);
                asm.adc_rr(Reg::Rdi, Reg::Rdx);

                asm.mov_load64(Reg::Rax, Reg::Rsp, B + 0);
                asm.mul_r(Reg::R10);
                asm.add_rr(Reg::Rax, Reg::Rdi);

                asm.mov_rr(Reg::R9, Reg::R8);
                asm.mov_rr(Reg::R8, Reg::R11);
                asm.mov_rr(Reg::R10, Reg::Rax);
                asm.and_ri32(Reg::R10, 3);
                asm.shift_imm(5, Reg::Rax, 2, true);
                asm.lea_mul5(Reg::Rdx, Reg::Rax);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.adc_ri32(Reg::R9, 0);
                asm.adc_ri32(Reg::R10, 0);

                asm.mov_rr(Reg::Rax, Reg::R10);
                asm.and_ri32(Reg::R10, 3);
                asm.shift_imm(5, Reg::Rax, 2, true);
                asm.lea_mul5(Reg::Rdx, Reg::Rax);
                asm.add_rr(Reg::R8, Reg::Rdx);
                asm.adc_ri32(Reg::R9, 0);
                asm.adc_ri32(Reg::R10, 0);
            }
        }

        // Pack b_l = [R^4, 0, R^3, 0, R^2, 0, R^1, 0] into z0..z4 and multiply by R^4 (z10..z18) -> a = [R^8,0,R^7,0,R^6,0,R^5,0]!
        for l in 0..5u8 {
            asm.vshufi32x4_zmm(25 + l, 25 + l, 20 + l, 0x00); // [R^2,0, R^2,0, R^1,0, R^1,0]
            asm.vshufi32x4_zmm(l, l, 5 + l, 0x00);             // [R^4,0, R^4,0, R^3,0, R^3,0]
            asm.vshufi32x4_zmm(l, l, 25 + l, 0x88);            // [R^4,0, R^3,0, R^2,0, R^1,0]
        }
        emit_poly_avx512_5x5_mul(asm); // z19..z23 = [R^8,0, R^7,0, R^6,0, R^5,0] (unreduced), preserves z0..z4!

        asm.mov_ri64(Reg::Rax, 0x3ff_ffff);
        asm.vpbroadcastq_zmm_r64(5, Reg::Rax);
        asm.mov_ri64(Reg::Rax, 1u64 << 24);
        asm.vpbroadcastq_zmm_r64(6, Reg::Rax);

        // Vector carry-reduce z19..z23 strictly < 2^26
        asm.vpsrlq_imm_zmm(28, 19, 26); asm.vpandq_zmm(19, 19, 5); asm.vpaddq_zmm(20, 20, 28);
        asm.vpsrlq_imm_zmm(28, 20, 26); asm.vpandq_zmm(20, 20, 5); asm.vpaddq_zmm(21, 21, 28);
        asm.vpsrlq_imm_zmm(28, 21, 26); asm.vpandq_zmm(21, 21, 5); asm.vpaddq_zmm(22, 22, 28);
        asm.vpsrlq_imm_zmm(28, 22, 26); asm.vpandq_zmm(22, 22, 5); asm.vpaddq_zmm(23, 23, 28);
        asm.vpsrlq_imm_zmm(28, 23, 26); asm.vpandq_zmm(23, 23, 5);
        asm.vpaddq_zmm(19, 19, 28); asm.vpsllq_imm_zmm(28, 28, 2); asm.vpaddq_zmm(19, 19, 28);
        asm.vpsrlq_imm_zmm(28, 19, 26); asm.vpandq_zmm(19, 19, 5); asm.vpaddq_zmm(20, 20, 28);
        asm.vpsrlq_imm_zmm(28, 20, 26); asm.vpandq_zmm(20, 20, 5); asm.vpaddq_zmm(21, 21, 28);
        asm.vpsrlq_imm_zmm(28, 21, 26); asm.vpandq_zmm(21, 21, 5); asm.vpaddq_zmm(22, 22, 28);

        // Interleave a (z19..z23) & b (z0..z4) -> z10..z14 = [R^8, R^4, R^7, R^3, R^6, R^2, R^5, R^1]!
        for l in 0..5u8 {
            asm.vpunpcklqdq_zmm(10 + l, 19 + l, l);
        }
        for k in 0..4u8 {
            asm.vpsllq_imm_zmm(15 + k, 11 + k, 2);
            asm.vpaddq_zmm(15 + k, 15 + k, 11 + k);
        }
        // Save all 9 power vectors via aligned 64B stores (100% 64B->64B match on combine reload, 0 STLF!)
        for r in 0..9u8 {
            asm.vmovdqu64_store_disp_zmm(Reg::Rsp, (r as i32) * 64, 10 + r);
        }
        // Broadcast lane 0 (R^8) of z10..z18 across all 8 lanes for main 8-way loop!
        for r in 10..=18u8 {
            asm.vpshufd_zmm(r, r, 0x44);
            asm.vshufi32x4_zmm(r, r, r, 0x00);
        }

        asm.mov_load64(Reg::R8, Reg::Rsp, 576);
        asm.mov_load64(Reg::R9, Reg::Rsp, 584);
        asm.mov_load64(Reg::R10, Reg::Rsp, 592);
        asm.mov_load64(Reg::Rcx, Reg::Rsp, 600);
        asm.mov_load64(Reg::Rsi, Reg::Rsp, 608);

        asm.vmovdqu64_load_disp_zmm(24, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, 64);
        asm.vpunpcklqdq_zmm(26, 24, 25);
        asm.vpunpckhqdq_zmm(27, 24, 25);
        asm.vpandq_zmm(0, 26, 5);
        asm.vpsrlq_imm_zmm(1, 26, 26);
        asm.vpandq_zmm(1, 1, 5);
        asm.vpsrlq_imm_zmm(2, 26, 52);
        asm.vpsllq_imm_zmm(28, 27, 12);
        asm.vporq_zmm(2, 2, 28);
        asm.vpandq_zmm(2, 2, 5);
        asm.vpsrlq_imm_zmm(3, 27, 14);
        asm.vpandq_zmm(3, 3, 5);
        asm.vpsrlq_imm_zmm(4, 27, 40);
        asm.vporq_zmm(4, 4, 6);

        // R3-4: Zero-STLF register H_init injection via zero-upper `vmovq xmm7, rax` (0 stack ops!)
        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.and_ri32(Reg::Rax, 0x3ff_ffff);
        asm.vmovq_x_r(7, Reg::Rax);
        asm.vpaddq_zmm(0, 0, 7);

        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.shift_imm(5, Reg::Rax, 26, true);
        asm.and_ri32(Reg::Rax, 0x3ff_ffff);
        asm.vmovq_x_r(7, Reg::Rax);
        asm.vpaddq_zmm(1, 1, 7);

        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.shift_imm(5, Reg::Rax, 52, true);
        asm.mov_rr(Reg::Rdx, Reg::R9);
        asm.shift_imm(4, Reg::Rdx, 12, true);
        asm.or_rr(Reg::Rax, Reg::Rdx);
        asm.and_ri32(Reg::Rax, 0x3ff_ffff);
        asm.vmovq_x_r(7, Reg::Rax);
        asm.vpaddq_zmm(2, 2, 7);

        asm.mov_rr(Reg::Rax, Reg::R9);
        asm.shift_imm(5, Reg::Rax, 14, true);
        asm.and_ri32(Reg::Rax, 0x3ff_ffff);
        asm.vmovq_x_r(7, Reg::Rax);
        asm.vpaddq_zmm(3, 3, 7);

        asm.mov_rr(Reg::Rax, Reg::R9);
        asm.shift_imm(5, Reg::Rax, 40, true);
        asm.mov_rr(Reg::Rdx, Reg::R10);
        asm.shift_imm(4, Reg::Rdx, 24, true);
        asm.or_rr(Reg::Rax, Reg::Rdx);
        asm.vmovq_x_r(7, Reg::Rax);
        asm.vpaddq_zmm(4, 4, 7);

        asm.add_ri32(Reg::Rsi, 128);
        asm.sub_ri32(Reg::Rcx, 8);

        let avx8_loop = asm.new_label();
        asm.bind_label(avx8_loop);
        emit_poly_avx512_5x5_mul(asm);

        asm.vmovdqu64_load_disp_zmm(24, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, 64);
        asm.vpunpcklqdq_zmm(26, 24, 25);
        asm.vpunpckhqdq_zmm(27, 24, 25);

        asm.vpandq_zmm(28, 26, 5);
        asm.vpaddq_zmm(19, 19, 28);

        asm.vpsrlq_imm_zmm(28, 26, 26);
        asm.vpandq_zmm(28, 28, 5);
        asm.vpaddq_zmm(20, 20, 28);

        asm.vpsrlq_imm_zmm(28, 26, 52);
        asm.vpsllq_imm_zmm(29, 27, 12);
        asm.vporq_zmm(28, 28, 29);
        asm.vpandq_zmm(28, 28, 5);
        asm.vpaddq_zmm(21, 21, 28);

        asm.vpsrlq_imm_zmm(28, 27, 14);
        asm.vpandq_zmm(28, 28, 5);
        asm.vpaddq_zmm(22, 22, 28);

        asm.vpsrlq_imm_zmm(28, 27, 40);
        asm.vporq_zmm(28, 28, 6);
        asm.vpaddq_zmm(23, 23, 28);

        asm.vpsrlq_imm_zmm(28, 19, 26);
        asm.vpandq_zmm(0, 19, 5);
        asm.vpaddq_zmm(20, 20, 28);

        asm.vpsrlq_imm_zmm(28, 20, 26);
        asm.vpandq_zmm(1, 20, 5);
        asm.vpaddq_zmm(21, 21, 28);

        asm.vpsrlq_imm_zmm(28, 21, 26);
        asm.vpandq_zmm(2, 21, 5);
        asm.vpaddq_zmm(22, 22, 28);

        asm.vpsrlq_imm_zmm(28, 22, 26);
        asm.vpandq_zmm(3, 22, 5);
        asm.vpaddq_zmm(23, 23, 28);

        asm.vpsrlq_imm_zmm(28, 23, 26);
        asm.vpandq_zmm(4, 23, 5);
        asm.vpaddq_zmm(0, 0, 28);
        asm.vpsllq_imm_zmm(28, 28, 2);
        asm.vpaddq_zmm(0, 0, 28);

        asm.vpsrlq_imm_zmm(28, 0, 26);
        asm.vpandq_zmm(0, 0, 5);
        asm.vpaddq_zmm(1, 1, 28);

        asm.add_ri32(Reg::Rsi, 128);
        asm.sub_ri32(Reg::Rcx, 8);
        asm.cmp_ri32(Reg::Rcx, 8);
        asm.jcc(Cond::Ae, avx8_loop);

        asm.vmovdqu64_load_disp_zmm(10, Reg::Rsp, 0);
        asm.vmovdqu64_load_disp_zmm(11, Reg::Rsp, 64);
        asm.vmovdqu64_load_disp_zmm(12, Reg::Rsp, 128);
        asm.vmovdqu64_load_disp_zmm(13, Reg::Rsp, 192);
        asm.vmovdqu64_load_disp_zmm(14, Reg::Rsp, 256);
        asm.vmovdqu64_load_disp_zmm(15, Reg::Rsp, 320);
        asm.vmovdqu64_load_disp_zmm(16, Reg::Rsp, 384);
        asm.vmovdqu64_load_disp_zmm(17, Reg::Rsp, 448);
        asm.vmovdqu64_load_disp_zmm(18, Reg::Rsp, 512);
        emit_poly_avx512_5x5_mul(asm);

        // R3-4: Zero-STLF 3-step in-register SIMD horizontal sum of z19..z23 -> (r8, r9, r10, r11, rdi)!
        let sum_regs = [Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::Rdi];
        for (li, &sr) in sum_regs.iter().enumerate() {
            let z = 19u8 + (li as u8);
            let dst_lo = li as u8; // z0..z4 (< 16 so VEX `vmovq` extracts cleanly!)
            asm.vshufi32x4_zmm(28, z, z, 0xEE); // [l2, l3, ...]
            asm.vpaddq_zmm(z, z, 28);
            asm.vshufi32x4_zmm(28, z, z, 0x55); // [l1, ...]
            asm.vpaddq_zmm(z, z, 28);
            asm.vpshufd_zmm(28, z, 0x4E);       // swap low64 <-> hi64
            asm.vpaddq_zmm(dst_lo, z, 28);
            asm.vmovq_r_x(sr, dst_lo);
        }

        let carry_step = |asm: &mut X86Asm, lo: Reg, hi: Reg| {
            asm.mov_rr(Reg::Rax, lo);
            asm.shift_imm(5, Reg::Rax, 26, true);
            asm.and_ri32(lo, 0x3ff_ffff);
            asm.add_rr(hi, Reg::Rax);
        };
        carry_step(asm, Reg::R8, Reg::R9);
        carry_step(asm, Reg::R9, Reg::R10);
        carry_step(asm, Reg::R10, Reg::R11);
        carry_step(asm, Reg::R11, Reg::Rdi);
        asm.mov_rr(Reg::Rax, Reg::Rdi);
        asm.shift_imm(5, Reg::Rax, 26, true);
        asm.and_ri32(Reg::Rdi, 0x3ff_ffff);
        asm.lea_mul5(Reg::Rdx, Reg::Rax);
        asm.add_rr(Reg::R8, Reg::Rdx);
        carry_step(asm, Reg::R8, Reg::R9);
        carry_step(asm, Reg::R9, Reg::R10);
        carry_step(asm, Reg::R10, Reg::R11);
        carry_step(asm, Reg::R11, Reg::Rdi);

        asm.mov_rr(Reg::Rax, Reg::R9);
        asm.shift_imm(4, Reg::Rax, 26, true);
        asm.or_rr(Reg::Rax, Reg::R8);
        asm.mov_rr(Reg::Rdx, Reg::R10);
        asm.shift_imm(4, Reg::Rdx, 52, true);
        asm.or_rr(Reg::Rax, Reg::Rdx);
        asm.mov_rr(Reg::Rdx, Reg::R10);
        asm.shift_imm(5, Reg::Rdx, 12, true);
        asm.shift_imm(4, Reg::R11, 14, true);
        asm.or_rr(Reg::Rdx, Reg::R11);
        asm.mov_rr(Reg::R10, Reg::Rdi);
        asm.shift_imm(4, Reg::R10, 40, true);
        asm.or_rr(Reg::Rdx, Reg::R10);
        asm.mov_rr(Reg::R10, Reg::Rdi);
        asm.shift_imm(5, Reg::R10, 24, true);
        asm.mov_rr(Reg::R8, Reg::Rax);
        asm.mov_rr(Reg::R9, Reg::Rdx);

        asm.add_ri32(Reg::Rsp, B);
        if features.dispatch {
            asm.vzeroupper();
        }
        // R^2 is ALREADY populated in [rsp+48..88]! Skip recomputation!
        asm.jmp(blk2_r2_ready);
    }

    asm.bind_label(blk2_check);
    if !skip_multi {
        asm.cmp_ri32(Reg::Rcx, 2);
        asm.jcc(Cond::B, blk1_check);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
        asm.cmp_ri32(Reg::Rax, 1);
        asm.jcc(Cond::Ne, blk1_check);

        asm.mov_store64(Reg::Rsp, 88, Reg::R8);
        asm.mov_store64(Reg::Rsp, 96, Reg::R9);
        asm.mov_store64(Reg::Rsp, 104, Reg::R10);
        asm.mov_load64(Reg::R8, Reg::Rsp, 0);
        asm.mov_load64(Reg::R9, Reg::Rsp, 8);
        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.mul_r(Reg::R8);
        asm.mov_rr(Reg::R11, Reg::Rax);
        asm.mov_rr(Reg::Rdi, Reg::Rdx);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
        asm.mul_r(Reg::R9);
        asm.add_rr(Reg::R11, Reg::Rax);
        asm.adc_rr(Reg::Rdi, Reg::Rdx);
        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.mul_r(Reg::R9);
        asm.mov_rr(Reg::R8, Reg::Rax);
        asm.mov_rr(Reg::R10, Reg::Rdx);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);
        asm.add_rr(Reg::R8, Reg::Rdi);
        asm.adc_ri32(Reg::R10, 0);
        asm.mov_rr(Reg::Rax, Reg::R10);
        asm.and_ri32(Reg::R10, 3);
        asm.shift_imm(5, Reg::Rax, 2, true);
        asm.lea_mul5(Reg::Rdx, Reg::Rax);
        asm.add_rr(Reg::R11, Reg::Rdx);
        asm.adc_ri32(Reg::R8, 0);
        asm.adc_ri32(Reg::R10, 0);
        asm.mov_rr(Reg::Rax, Reg::R10);
        asm.and_ri32(Reg::R10, 3);
        asm.shift_imm(5, Reg::Rax, 2, true);
        asm.lea_mul5(Reg::Rdx, Reg::Rax);
        asm.add_rr(Reg::R11, Reg::Rdx);
        asm.adc_ri32(Reg::R8, 0);
        asm.adc_ri32(Reg::R10, 0);

        asm.mov_store64(Reg::Rsp, 48, Reg::R11);
        asm.mov_store64(Reg::Rsp, 56, Reg::R8);
        asm.mov_store64(Reg::Rsp, 64, Reg::R10);
        asm.mov_rr(Reg::Rax, Reg::R8);
        asm.shift_imm(5, Reg::Rax, 2, true);
        asm.mov_rr(Reg::Rdx, Reg::R10);
        asm.shift_imm(4, Reg::Rdx, 62, true);
        asm.or_rr(Reg::Rax, Reg::Rdx);
        asm.mov_store64(Reg::Rsp, 72, Reg::Rax);
        asm.and_ri32(Reg::R8, 3);
        asm.mov_store64(Reg::Rsp, 80, Reg::R8);

        asm.mov_load64(Reg::R8, Reg::Rsp, 88);
        asm.mov_load64(Reg::R9, Reg::Rsp, 96);
        asm.mov_load64(Reg::R10, Reg::Rsp, 104);

        let blk2_loop = asm.new_label();
        asm.jmp(blk2_loop);

        asm.bind_label(blk2_r2_ready);
        asm.cmp_ri32(Reg::Rcx, 2);
        asm.jcc(Cond::B, blk1_check);

        asm.bind_label(blk2_loop);
        asm.add_rm64(Reg::R8, Reg::Rsi, 0);
        asm.adc_rm64(Reg::R9, Reg::Rsi, 8);
        asm.adc_ri32(Reg::R10, 1);
        asm.mov_store64(Reg::Rsp, 88, Reg::R8);
        asm.mov_store64(Reg::Rsp, 96, Reg::R9);
        asm.mov_store64(Reg::Rsp, 104, Reg::R10);

        asm.mov_load64(Reg::Rdi, Reg::Rsi, 16);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
        asm.mul_r(Reg::Rdi);
        asm.mov_rr(Reg::R8, Reg::Rax);
        asm.mov_rr(Reg::R9, Reg::Rdx);
        asm.xor_rr32(Reg::R10, Reg::R10);
        asm.xor_rr32(Reg::R11, Reg::R11);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R9, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);

        asm.mov_load64(Reg::Rdi, Reg::Rsi, 24);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::Rdx);
        asm.adc_ri32(Reg::R10, 0);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R9, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);

        asm.add_rm64(Reg::R9, Reg::Rsp, 16);
        asm.adc_rm64(Reg::R10, Reg::Rsp, 0);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_load64(Reg::Rdi, Reg::Rsp, 88);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::Rdx);
        asm.adc_ri32(Reg::R10, 0);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 56);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R9, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 64);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R10, Reg::Rax);
        asm.adc_rr(Reg::R11, Reg::Rdx);

        asm.mov_load64(Reg::Rdi, Reg::Rsp, 96);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R9, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 80);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R10, Reg::Rax);
        asm.adc_rr(Reg::R11, Reg::Rdx);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 72);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::Rdx);
        asm.adc_ri32(Reg::R10, 0);
        asm.adc_ri32(Reg::R11, 0);
        asm.xor_rr32(Reg::Rdi, Reg::Rdi);
        asm.add_rr(Reg::Rax, Reg::Rax);
        asm.adc_rr(Reg::Rdx, Reg::Rdx);
        asm.adc_ri32(Reg::Rdi, 0);
        asm.add_rr(Reg::Rax, Reg::Rax);
        asm.adc_rr(Reg::Rdx, Reg::Rdx);
        asm.adc_rr(Reg::Rdi, Reg::Rdi);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::Rdx);
        asm.adc_rr(Reg::R10, Reg::Rdi);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_load64(Reg::Rdi, Reg::Rsp, 104);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R10, Reg::Rax);
        asm.adc_rr(Reg::R11, Reg::Rdx);

        asm.mov_load64(Reg::Rax, Reg::Rsp, 80);
        asm.imul_rr(Reg::Rax, Reg::Rdi, true);
        asm.add_rr(Reg::R11, Reg::Rax);

        asm.lea_mul5(Reg::Rdi, Reg::Rdi);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 72);
        asm.mul_r(Reg::Rdi);
        asm.add_rr(Reg::R9, Reg::Rax);
        asm.adc_rr(Reg::R10, Reg::Rdx);
        asm.adc_ri32(Reg::R11, 0);

        asm.mov_rr(Reg::Rax, Reg::R10);
        asm.shift_imm(5, Reg::Rax, 2, true);
        asm.and_ri32(Reg::R10, 3);
        asm.mov_ri64(Reg::Rdx, 5);
        asm.mul_r(Reg::Rdx);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::Rdx);
        asm.adc_ri32(Reg::R10, 0);

        asm.lea_mul5(Reg::R11, Reg::R11);
        asm.mov_rr(Reg::Rax, Reg::R11);
        asm.shift_imm(4, Reg::Rax, 62, true);
        asm.shift_imm(5, Reg::R11, 2, true);
        asm.add_rr(Reg::R8, Reg::Rax);
        asm.adc_rr(Reg::R9, Reg::R11);
        asm.adc_ri32(Reg::R10, 0);

        asm.mov_rr(Reg::Rax, Reg::R10);
        asm.shift_imm(5, Reg::Rax, 2, true);
        asm.and_ri32(Reg::R10, 3);
        asm.lea_mul5(Reg::Rdx, Reg::Rax);
        asm.add_rr(Reg::R8, Reg::Rdx);
        asm.adc_ri32(Reg::R9, 0);
        asm.adc_ri32(Reg::R10, 0);

        asm.add_ri32(Reg::Rsi, 32);
        asm.sub_ri32(Reg::Rcx, 2);
        asm.cmp_ri32(Reg::Rcx, 2);
        asm.jcc(Cond::Ae, blk2_loop);
    } else {
        asm.bind_label(blk2_r2_ready);
    }

    asm.bind_label(blk1_check);
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, poly_done);

    asm.bind_label(blk1_loop);
    emit_poly1305_step1_inline(asm);
    asm.add_ri32(Reg::Rsi, 16);
    asm.dec_r64(Reg::Rcx);
    asm.jcc(Cond::Ne, blk1_loop);
}

/// Single 16-byte Poly1305 step (`H = (H + [rsi..rsi+16] + hibit*2^128) * R mod 2^130-5`).
/// Uses `[rsp+0]=r0, [rsp+8]=r1, [rsp+16]=s1, [rsp+40]=hibit`, updates `(r8, r9, r10)`. Clobbers `rax, rdx, rdi, r11`.
fn emit_poly1305_step1_inline(asm: &mut X86Asm) {
    asm.add_rm64(Reg::R8, Reg::Rsi, 0);
    asm.adc_rm64(Reg::R9, Reg::Rsi, 8);
    asm.adc_rm64(Reg::R10, Reg::Rsp, 40);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
    asm.mul_r(Reg::R8);
    asm.mov_rr(Reg::R11, Reg::Rax);
    asm.mov_rr(Reg::Rdi, Reg::Rdx);
    asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
    asm.mul_r(Reg::R9);
    asm.add_rr(Reg::R11, Reg::Rax);
    asm.adc_rr(Reg::Rdi, Reg::Rdx);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
    asm.mul_r(Reg::R8);
    asm.mov_rr(Reg::R8, Reg::Rax);
    asm.add_rr(Reg::R8, Reg::Rdi);
    asm.adc_ri32(Reg::Rdx, 0);
    asm.mov_rr(Reg::Rdi, Reg::Rdx);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
    asm.mul_r(Reg::R9);
    asm.add_rr(Reg::R8, Reg::Rax);
    asm.adc_rr(Reg::Rdi, Reg::Rdx);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
    asm.mul_r(Reg::R10);
    asm.add_rr(Reg::R8, Reg::Rax);
    asm.adc_rr(Reg::Rdi, Reg::Rdx);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
    asm.mul_r(Reg::R10);
    asm.add_rr(Reg::Rax, Reg::Rdi);

    asm.mov_rr(Reg::R9, Reg::R8);
    asm.mov_rr(Reg::R8, Reg::R11);
    asm.mov_rr(Reg::R10, Reg::Rax);
    asm.and_ri32(Reg::R10, 3);
    asm.shift_imm(5, Reg::Rax, 2, true);
    asm.lea_mul5(Reg::Rdx, Reg::Rax);
    asm.add_rr(Reg::R8, Reg::Rdx);
    asm.adc_ri32(Reg::R9, 0);
    asm.adc_ri32(Reg::R10, 0);
}

/// v0.8: Hardware vectorized `crc::crc32c_slice` (AVX-512 256B+64B `vpclmulqdq` + 0..7B `crc32` tail)
/// and `crc::crc32_ieee` (SSE2+`pclmulqdq` 16B fold + Barrett reduction + LUT tail). Fail-closed `ud2` on OOB!
#[allow(clippy::too_many_arguments)]
fn emit_crc32_slice(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    seed: VReg,
    data: VReg,
    data_loff: i32,
    off: VReg,
    len: VReg,
    is_ieee: bool,
    ieee_ro_id: Option<u32>,
    features: CpuFeatures,
    used_avx: &mut bool,
) -> Result<(), String> {
    let trap = asm.new_label();
    let bounds_ok = asm.new_label();

    let r_off = layout.read_gpr(asm, off, Reg::R8);
    if r_off != Reg::R8 { asm.mov_rr(Reg::R8, r_off); }
    let r_len = layout.read_gpr(asm, len, Reg::Rcx);
    if r_len != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_len); }

    // Fail-closed bounds check: off <= data.len && data.len - off >= len
    asm.mov_load64(Reg::Rdx, Reg::Rbp, data_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, trap);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::Ae, bounds_ok);
    asm.bind_label(trap);
    asm.ud2();

    asm.bind_label(bounds_ok);
    let r_data = layout.read_gpr(asm, data, Reg::Rdi);
    if r_data != Reg::Rdi { asm.mov_rr(Reg::Rdi, r_data); }
    asm.add_rr(Reg::Rdi, Reg::R8);

    let r_seed = layout.read_gpr(asm, seed, Reg::Rax);
    if r_seed != Reg::Rax { asm.mov_rr32(Reg::Rax, r_seed); } else { asm.mov_rr32(Reg::Rax, Reg::Rax); }

    if is_ieee {
        let ro_id = ieee_ro_id.ok_or_else(|| "Crc32Slice(ieee) missing static LUT rodata".to_string())?;
        asm.mov_rr(Reg::Rsi, Reg::Rcx);
        asm.lea_rip_rodata(Reg::R11, ro_id);
        crc_fold::emit_crc32_ieee_fast(asm, features);
    } else {
        if features.avx512 && features.vpclmul {
            *used_avx = true;
        }
        // Save trailing 0..7 byte count across fast qword CRC loop
        asm.sub_ri32(Reg::Rsp, 16);
        asm.mov_rr(Reg::Rdx, Reg::Rcx);
        asm.and_ri32(Reg::Rdx, 7);
        asm.mov_store64(Reg::Rsp, 0, Reg::Rdx);
        asm.mov_rr(Reg::Rsi, Reg::Rcx);
        asm.shift_imm(5, Reg::Rsi, 3, true); // rsi = len >> 3 (n_qwords)

        crc_fold::emit_crc32c_u64_fast_loop(asm, features);

        let btail_lp = asm.new_label();
        let btail_done = asm.new_label();
        asm.mov_load64(Reg::Rcx, Reg::Rsp, 0);
        asm.add_ri32(Reg::Rsp, 16);
        let emit_hw_btail = |asm: &mut X86Asm| {
            // R3-2: Fast 4-byte `crc32` dword tail before 0..3 byte tail (eliminates 4-iter loop on 1,228B SCTP!)
            let btail_no4 = asm.new_label();
            let lp = asm.new_label();
            asm.cmp_ri32(Reg::Rcx, 4);
            asm.jcc(Cond::B, btail_no4);
            asm.crc32c_u32_disp(Reg::Rax, Reg::Rdi, 0);
            asm.add_ri32(Reg::Rdi, 4);
            asm.sub_ri32(Reg::Rcx, 4);
            asm.bind_label(btail_no4);
            asm.bind_label(lp);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, btail_done);
            asm.mov_load8_zero(Reg::Rdx, Reg::Rdi, 0);
            asm.crc32c_u8(Reg::Rax, Reg::Rdx);
            asm.add_ri32(Reg::Rdi, 1);
            asm.dec_r64(Reg::Rcx);
            asm.jmp(lp);
        };
        let emit_sw_btail = |asm: &mut X86Asm| {
            // Pure baseline x86-64 software Castagnoli 0..7B tail (0 SSE4.2 ops!)
            let bit_lp = asm.new_label();
            asm.mov_ri64(Reg::R10, 0x82F6_3B78u64);
            asm.bind_label(btail_lp);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, btail_done);
            asm.mov_load8_zero(Reg::Rdx, Reg::Rdi, 0);
            asm.xor_rr32(Reg::Rax, Reg::Rdx);
            asm.mov_ri64(Reg::R8, 8);
            asm.bind_label(bit_lp);
            asm.mov_rr32(Reg::Rdx, Reg::Rax);
            asm.and_ri32(Reg::Rdx, 1);
            asm.neg_r(Reg::Rdx, false);
            asm.and_rr(Reg::Rdx, Reg::R10);
            asm.shift_imm(5, Reg::Rax, 1, false);
            asm.xor_rr32(Reg::Rax, Reg::Rdx);
            asm.dec_r64(Reg::R8);
            asm.jcc(Cond::Ne, bit_lp);
            asm.add_ri32(Reg::Rdi, 1);
            asm.dec_r64(Reg::Rcx);
            asm.jmp(btail_lp);
        };
        if features.dispatch {
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, btail_done);
            let lbl_sw_tail = asm.new_label();
            asm.mov_rr32(Reg::R11, Reg::Rax);
            asm.emit_load_dispatch_caps_rax_preserve();
            asm.test_al_imm8(32); // bit 5 = SSE4.2 CRC32C
            asm.mov_rr32(Reg::Rax, Reg::R11); // mov preserves ZF!
            asm.jcc(Cond::E, lbl_sw_tail);
            emit_hw_btail(asm);
            asm.bind_label(lbl_sw_tail);
            emit_sw_btail(asm);
        } else if features.crc32 {
            emit_hw_btail(asm);
        } else {
            emit_sw_btail(asm);
        }
        asm.bind_label(btail_done);
    }

    layout.write_gpr(asm, dst, Reg::Rax);
    Ok(())
}

/// v0.8: Fused Single-Pass Hardware RFC 8439 AEAD_CHACHA20_POLY1305 (`seal` & `open`).
/// - Eliminates separate 4-block ChaCha20 call for Poly1305 OTK (extracts block 0 directly from `loop16`/`loop4`!)
/// - Eliminates `<256B` STLF stalls via AVX-512BW masked `vmovdqu8`
/// - Eliminates redundant Poly1305 `R^2` setup and `.rsn` stack arenas
/// - 100% constant-time tag verification, in-place safe, zero plaintext leakage on `open` failure!
#[allow(clippy::too_many_arguments)]
fn emit_aead_chacha20_poly1305(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    key: VReg,
    k_loff: i32,
    key_off: VReg,
    nonce: VReg,
    n_loff: i32,
    nonce_off: VReg,
    aad: VReg,
    a_loff: i32,
    aad_off: VReg,
    aad_len: VReg,
    inp: VReg,
    in_loff: i32,
    in_off: VReg,
    len: VReg,
    out: VReg,
    out_loff: i32,
    out_off: VReg,
    tag: VReg,
    t_loff: i32,
    tag_off: VReg,
    is_open: bool,
    ro_id: u32,
    cpu: CpuTarget,
    features: CpuFeatures,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let done = asm.new_label();

    // 256B 16B-aligned frame:
    //   [rsp+0..112]  = Poly1305 core frame (r0, r1, s1, defer_decrypt_flag, len, hibit, p0, p1, p2, q1, b1, a0, a1, a2)
    //   [rsp+112]     = key_ptr
    //   [rsp+120]     = nonce_ptr
    //   [rsp+128]     = aad_ptr
    //   [rsp+136]     = aad_len
    //   [rsp+144]     = inp_ptr
    //   [rsp+152]     = out_ptr
    //   [rsp+160]     = tag_ptr
    //   [rsp+168]     = ct_ptr (out_ptr for seal, inp_ptr for open)
    //   [rsp+176..240]= otk[64] (block 0 keystream: r=[176..192], s=[192..208])
    //   [rsp+240..256]= tmp16[16] (padded partial AAD/CT tail & [aad_len, len] block)
    asm.sub_ri32(Reg::Rsp, 256);

    // Helper: validate slice[off..off+need] and store `base + off` into `[rsp + slot]`
    // 1. key[key_off..+32]
    let r_ko = layout.read_gpr(asm, key_off, Reg::R8);
    if r_ko != Reg::R8 { asm.mov_rr(Reg::R8, r_ko); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, k_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 32);
    asm.jcc(Cond::B, ret_einval);
    let r_k = layout.read_gpr(asm, key, Reg::Rax);
    if r_k != Reg::Rax { asm.mov_rr(Reg::Rax, r_k); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 112, Reg::Rax);

    // 2. nonce[nonce_off..+12]
    let r_no = layout.read_gpr(asm, nonce_off, Reg::R8);
    if r_no != Reg::R8 { asm.mov_rr(Reg::R8, r_no); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, n_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 12);
    asm.jcc(Cond::B, ret_einval);
    let r_n = layout.read_gpr(asm, nonce, Reg::Rax);
    if r_n != Reg::Rax { asm.mov_rr(Reg::Rax, r_n); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 120, Reg::Rax);

    // 3. aad[aad_off..+aad_len]
    let r_ao = layout.read_gpr(asm, aad_off, Reg::R8);
    if r_ao != Reg::R8 { asm.mov_rr(Reg::R8, r_ao); }
    let r_al = layout.read_gpr(asm, aad_len, Reg::Rcx);
    if r_al != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_al); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, a_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::B, ret_einval);
    let r_a = layout.read_gpr(asm, aad, Reg::Rax);
    if r_a != Reg::Rax { asm.mov_rr(Reg::Rax, r_a); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 128, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 136, Reg::Rcx);

    // 4. len <= i64::MAX, inp[in_off..+len], out[out_off..+len], tag[tag_off..+16]
    let r_len = layout.read_gpr(asm, len, Reg::Rcx);
    if r_len != Reg::Rcx { asm.mov_rr(Reg::Rcx, r_len); }
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::L, ret_einval);
    asm.mov_store64(Reg::Rsp, 32, Reg::Rcx);

    let r_io = layout.read_gpr(asm, in_off, Reg::R8);
    if r_io != Reg::R8 { asm.mov_rr(Reg::R8, r_io); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, in_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::B, ret_einval);
    let r_in = layout.read_gpr(asm, inp, Reg::Rax);
    if r_in != Reg::Rax { asm.mov_rr(Reg::Rax, r_in); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 144, Reg::Rax);

    let r_oo = layout.read_gpr(asm, out_off, Reg::R8);
    if r_oo != Reg::R8 { asm.mov_rr(Reg::R8, r_oo); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, out_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_rr(Reg::Rdx, Reg::Rcx);
    asm.jcc(Cond::B, ret_einval);
    let r_out = layout.read_gpr(asm, out, Reg::Rax);
    if r_out != Reg::Rax { asm.mov_rr(Reg::Rax, r_out); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 152, Reg::Rax);

    let r_to = layout.read_gpr(asm, tag_off, Reg::R8);
    if r_to != Reg::R8 { asm.mov_rr(Reg::R8, r_to); }
    asm.mov_load64(Reg::Rdx, Reg::Rbp, t_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);
    let r_t = layout.read_gpr(asm, tag, Reg::Rax);
    if r_t != Reg::Rax { asm.mov_rr(Reg::Rax, r_t); }
    asm.add_rr(Reg::Rax, Reg::R8);
    asm.mov_store64(Reg::Rsp, 160, Reg::Rax);

    // ct_ptr = out_ptr for seal, inp_ptr for open
    asm.mov_load64(Reg::Rax, Reg::Rsp, if is_open { 144 } else { 152 });
    asm.mov_store64(Reg::Rsp, 168, Reg::Rax);
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // defer_decrypt_flag = 0

    let poly_start = asm.new_label();
    let defer_decrypt_entry = asm.new_label();

    let emit_aead_avx512 = |asm: &mut X86Asm, do_vzu: bool, defer_lbl: usize| {
        let avx512_to_poly = if do_vzu { asm.new_label() } else { poly_start };
        let emit_qr_groups = |asm: &mut X86Asm, ng: u8| {
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b, b, b + 1); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 3, b + 3, b); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 3, b + 3, 16); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, b + 3); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 1, b + 1, b + 2); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 1, b + 1, 12); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b, b, b + 1); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 3, b + 3, b); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 3, b + 3, 8); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, b + 3); }
            for g in 0..ng { let b = g * 4; asm.vpi32_bin_zmm(0xEF, b + 1, b + 1, b + 2); }
            for g in 0..ng { let b = g * 4; asm.vprold_zmm(b + 1, b + 1, 7); }
        };
        let emit_transpose_4x4 = |asm: &mut X86Asm, b: u8| {
            asm.vshufi32x4_zmm(25, b, b + 1, 0x44);
            asm.vshufi32x4_zmm(26, b + 2, b + 3, 0x44);
            asm.vshufi32x4_zmm(27, b, b + 1, 0xEE);
            asm.vshufi32x4_zmm(28, b + 2, b + 3, 0xEE);
            asm.vshufi32x4_zmm(b, 25, 26, 0x88);
            asm.vshufi32x4_zmm(b + 1, 25, 26, 0xDD);
            asm.vshufi32x4_zmm(b + 2, 27, 28, 0x88);
            asm.vshufi32x4_zmm(b + 3, 27, 28, 0xDD);
        };
        let emit_chacha_setup = |asm: &mut X86Asm, init_ctr: u32| {
            asm.lea_rip_rodata(Reg::R11, ro_id);
            asm.mov_load64(Reg::R8, Reg::Rsp, 112); // key_ptr
            asm.mov_load64(Reg::R9, Reg::Rsp, 120); // nonce_ptr
            asm.vbroadcasti32x4_zmm(16, Reg::R11, 0);
            asm.vbroadcasti32x4_zmm(17, Reg::R8, 0);
            asm.vbroadcasti32x4_zmm(18, Reg::R8, 16);
            // R3-4: Zero-STLF register build of [ctr, n0, n1, n2] in xmm0 -> broadcast to zmm19!
            asm.mov_load32(Reg::Rax, Reg::R9, 0); // n0 zero-extended
            asm.shift_imm(4, Reg::Rax, 32, true); // n0 << 32
            if init_ctr != 0 {
                asm.or_ri32(Reg::Rax, init_ctr as i32);
            }
            asm.mov_load64(Reg::Rdx, Reg::R9, 4); // [n1, n2]
            asm.vmovq_x_r(0, Reg::Rax);
            asm.vpinsrq_r64(0, 0, Reg::Rdx, 1);
            asm.vshufi32x4_zmm(19, 0, 0, 0x00);
            asm.vmovdqu64_load_disp_zmm(25, Reg::R11, 16); // CTR_0123
            asm.vpi32_bin_zmm(0xFE, 19, 19, 25);
            asm.vbroadcasti32x4_zmm(23, Reg::R11, 80); // CTR_STEP_4
            asm.vbroadcasti32x4_zmm(24, Reg::R11, 96); // CTR_STEP_16
        };

        emit_chacha_setup(asm, 0);
        asm.mov_load64(Reg::Rsi, Reg::Rsp, 144); // inp_ptr
        asm.mov_load64(Reg::Rdi, Reg::Rsp, 152); // out_ptr
        asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);  // len

        let fast_1pass = asm.new_label();
        let small_lt960 = asm.new_label();
        let loop16_more = asm.new_label();
        let dr16_more = asm.new_label();
        let loop4_check = asm.new_label();
        let loop4 = asm.new_label();
        let dr4 = asm.new_label();
        let tail_lt256 = asm.new_label();

        if is_open {
            // Overlap check: disjoint iff (inp + len <= out) || (out + len <= inp) || (len == 0)
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, fast_1pass);
            asm.mov_rr(Reg::Rax, Reg::Rsi);
            asm.add_rr(Reg::Rax, Reg::Rcx);
            asm.cmp_rr(Reg::Rax, Reg::Rdi);
            asm.jcc(Cond::Be, fast_1pass);
            asm.mov_rr(Reg::Rax, Reg::Rdi);
            asm.add_rr(Reg::Rax, Reg::Rcx);
            asm.cmp_rr(Reg::Rax, Reg::Rsi);
            asm.jcc(Cond::Be, fast_1pass);

            // Overlapping / in-place open: generate block 0 ONLY for otk, defer decrypt until tag verified!
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            asm.vmovdqa64_rr_zmm(0, 16);
            asm.vmovdqa64_rr_zmm(1, 17);
            asm.vmovdqa64_rr_zmm(2, 18);
            asm.vmovdqa64_rr_zmm(3, 19);
            let dr_otk = asm.new_label();
            asm.mov_ri64(Reg::R11, 10);
            asm.bind_label(dr_otk);
            emit_qr_groups(asm, 1);
            asm.vpshufd_zmm(1, 1, 0x39);
            asm.vpshufd_zmm(2, 2, 0x4E);
            asm.vpshufd_zmm(3, 3, 0x93);
            emit_qr_groups(asm, 1);
            asm.vpshufd_zmm(1, 1, 0x93);
            asm.vpshufd_zmm(2, 2, 0x4E);
            asm.vpshufd_zmm(3, 3, 0x39);
            asm.dec_r64(Reg::R11);
            asm.jcc(Cond::Ne, dr_otk);
            asm.vpi32_bin_zmm(0xFE, 0, 0, 16);
            asm.vpi32_bin_zmm(0xFE, 1, 1, 17);
            asm.vpi32_bin_zmm(0xFE, 2, 2, 18);
            asm.vpi32_bin_zmm(0xFE, 3, 3, 19);
            emit_transpose_4x4(asm, 0);
            asm.vmovdqu64_store_disp_zmm(Reg::Rsp, 176, 0);
            asm.jmp(avx512_to_poly);
        }

        // Fast 1-pass ChaCha20 starting at counter=0 (for seal and disjoint open!)
        asm.bind_label(fast_1pass);
        asm.cmp_ri32(Reg::Rcx, 960);
        asm.jcc(Cond::B, small_lt960);

        // >= 960B (hits 1,200B SRTP & 16 KiB TLS!): 16 blocks [0..15] -> zmm0 = otk, zmm1..15 = pt[0..960] XOR!
        asm.vpi32_bin_zmm(0xFE, 20, 19, 23);
        asm.vpi32_bin_zmm(0xFE, 21, 20, 23);
        asm.vpi32_bin_zmm(0xFE, 22, 21, 23);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vmovdqa64_rr_zmm(b, 16);
            asm.vmovdqa64_rr_zmm(b + 1, 17);
            asm.vmovdqa64_rr_zmm(b + 2, 18);
            asm.vmovdqa64_rr_zmm(b + 3, 19 + g);
        }
        let dr16_first = asm.new_label();
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr16_first);
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x39);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x93);
        }
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x93);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x39);
        }
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr16_first);

        // Group 0: zmm0 -> otk[0..64], zmm1..3 XOR pt[0..192] -> out[0..192]
        asm.vpi32_bin_zmm(0xFE, 0, 0, 16);
        asm.vpi32_bin_zmm(0xFE, 1, 1, 17);
        asm.vpi32_bin_zmm(0xFE, 2, 2, 18);
        asm.vpi32_bin_zmm(0xFE, 3, 3, 19);
        emit_transpose_4x4(asm, 0);
        asm.vmovdqu64_store_disp_zmm(Reg::Rsp, 176, 0);
        asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, 64);
        asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, 128);
        asm.vpxorq_zmm(1, 1, 26);
        asm.vpxorq_zmm(2, 2, 27);
        asm.vpxorq_zmm(3, 3, 28);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 1);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 2);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 128, 3);

        // Groups 1..3: XOR pt[192..960] -> out[192..960]
        for g in 1..4u8 {
            let b = g * 4;
            let disp = (g as i32) * 256 - 64; // 192, 448, 704
            asm.vpi32_bin_zmm(0xFE, b, b, 16);
            asm.vpi32_bin_zmm(0xFE, b + 1, b + 1, 17);
            asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, 18);
            asm.vpi32_bin_zmm(0xFE, b + 3, b + 3, 19 + g);
            emit_transpose_4x4(asm, b);
            asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, disp);
            asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, disp + 64);
            asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, disp + 128);
            asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, disp + 192);
            asm.vpxorq_zmm(b, b, 25);
            asm.vpxorq_zmm(b + 1, b + 1, 26);
            asm.vpxorq_zmm(b + 2, b + 2, 27);
            asm.vpxorq_zmm(b + 3, b + 3, 28);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp, b);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 64, b + 1);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 128, b + 2);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 192, b + 3);
        }
        asm.vpi32_bin_zmm(0xFE, 19, 19, 24);
        asm.vpi32_bin_zmm(0xFE, 20, 20, 24);
        asm.vpi32_bin_zmm(0xFE, 21, 21, 24);
        asm.vpi32_bin_zmm(0xFE, 22, 22, 24);
        asm.add_ri32(Reg::Rsi, 960);
        asm.add_ri32(Reg::Rdi, 960);
        asm.sub_ri32(Reg::Rcx, 960);
        asm.cmp_ri32(Reg::Rcx, 1024);
        asm.jcc(Cond::B, loop4_check);

        // Additional 16-block (1,024B/iter) loop (used for > 1,984B messages AND deferred in-place open!)
        asm.bind_label(loop16_more);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vmovdqa64_rr_zmm(b, 16);
            asm.vmovdqa64_rr_zmm(b + 1, 17);
            asm.vmovdqa64_rr_zmm(b + 2, 18);
            asm.vmovdqa64_rr_zmm(b + 3, 19 + g);
        }
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr16_more);
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x39);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x93);
        }
        emit_qr_groups(asm, 4);
        for g in 0..4u8 {
            let b = g * 4;
            asm.vpshufd_zmm(b + 1, b + 1, 0x93);
            asm.vpshufd_zmm(b + 2, b + 2, 0x4E);
            asm.vpshufd_zmm(b + 3, b + 3, 0x39);
        }
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr16_more);
        for g in 0..4u8 {
            let b = g * 4;
            let disp = (g as i32) * 256;
            asm.vpi32_bin_zmm(0xFE, b, b, 16);
            asm.vpi32_bin_zmm(0xFE, b + 1, b + 1, 17);
            asm.vpi32_bin_zmm(0xFE, b + 2, b + 2, 18);
            asm.vpi32_bin_zmm(0xFE, b + 3, b + 3, 19 + g);
            emit_transpose_4x4(asm, b);
            asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, disp);
            asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, disp + 64);
            asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, disp + 128);
            asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, disp + 192);
            asm.vpxorq_zmm(b, b, 25);
            asm.vpxorq_zmm(b + 1, b + 1, 26);
            asm.vpxorq_zmm(b + 2, b + 2, 27);
            asm.vpxorq_zmm(b + 3, b + 3, 28);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp, b);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 64, b + 1);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 128, b + 2);
            asm.vmovdqu64_store_disp_zmm(Reg::Rdi, disp + 192, b + 3);
        }
        asm.vpi32_bin_zmm(0xFE, 19, 19, 24);
        asm.vpi32_bin_zmm(0xFE, 20, 20, 24);
        asm.vpi32_bin_zmm(0xFE, 21, 21, 24);
        asm.vpi32_bin_zmm(0xFE, 22, 22, 24);
        asm.add_ri32(Reg::Rsi, 1024);
        asm.add_ri32(Reg::Rdi, 1024);
        asm.sub_ri32(Reg::Rcx, 1024);
        asm.cmp_ri32(Reg::Rcx, 1024);
        asm.jcc(Cond::Ae, loop16_more);
        asm.jmp(loop4_check);

        // < 960B path: 4 blocks [0..3] -> zmm0 = otk, zmm1..3 = up to 192B XOR!
        asm.bind_label(small_lt960);
        asm.vmovdqa64_rr_zmm(0, 16);
        asm.vmovdqa64_rr_zmm(1, 17);
        asm.vmovdqa64_rr_zmm(2, 18);
        asm.vmovdqa64_rr_zmm(3, 19);
        let dr4_first = asm.new_label();
        let small_lt192 = asm.new_label();
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr4_first);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x39);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x93);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x93);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x39);
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr4_first);
        asm.vpi32_bin_zmm(0xFE, 0, 0, 16);
        asm.vpi32_bin_zmm(0xFE, 1, 1, 17);
        asm.vpi32_bin_zmm(0xFE, 2, 2, 18);
        asm.vpi32_bin_zmm(0xFE, 3, 3, 19);
        emit_transpose_4x4(asm, 0);
        asm.vmovdqu64_store_disp_zmm(Reg::Rsp, 176, 0);
        asm.vpi32_bin_zmm(0xFE, 19, 19, 23);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::E, avx512_to_poly);
        asm.cmp_ri32(Reg::Rcx, 192);
        asm.jcc(Cond::B, small_lt192);
        asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, 64);
        asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, 128);
        asm.vpxorq_zmm(1, 1, 26);
        asm.vpxorq_zmm(2, 2, 27);
        asm.vpxorq_zmm(3, 3, 28);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 1);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 2);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 128, 3);
        asm.add_ri32(Reg::Rsi, 192);
        asm.add_ri32(Reg::Rdi, 192);
        asm.sub_ri32(Reg::Rcx, 192);
        asm.jmp(loop4_check);

        asm.bind_label(small_lt192);
        emit_chacha_tail_lt256_avx512(asm, 1, 3, avx512_to_poly);

        // Shared 4-block + zero-STLF masked tail (reused by both 1-pass and deferred in-place open!)
        let chacha_exit = asm.new_label();
        asm.bind_label(loop4_check);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::E, chacha_exit);

        asm.bind_label(loop4);
        asm.vmovdqa64_rr_zmm(0, 16);
        asm.vmovdqa64_rr_zmm(1, 17);
        asm.vmovdqa64_rr_zmm(2, 18);
        asm.vmovdqa64_rr_zmm(3, 19);
        asm.mov_ri64(Reg::R11, 10);
        asm.bind_label(dr4);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x39);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x93);
        emit_qr_groups(asm, 1);
        asm.vpshufd_zmm(1, 1, 0x93);
        asm.vpshufd_zmm(2, 2, 0x4E);
        asm.vpshufd_zmm(3, 3, 0x39);
        asm.dec_r64(Reg::R11);
        asm.jcc(Cond::Ne, dr4);
        asm.vpi32_bin_zmm(0xFE, 0, 0, 16);
        asm.vpi32_bin_zmm(0xFE, 1, 1, 17);
        asm.vpi32_bin_zmm(0xFE, 2, 2, 18);
        asm.vpi32_bin_zmm(0xFE, 3, 3, 19);
        emit_transpose_4x4(asm, 0);
        asm.vpi32_bin_zmm(0xFE, 19, 19, 23);

        asm.cmp_ri32(Reg::Rcx, 256);
        asm.jcc(Cond::B, tail_lt256);
        asm.vmovdqu64_load_disp_zmm(25, Reg::Rsi, 0);
        asm.vmovdqu64_load_disp_zmm(26, Reg::Rsi, 64);
        asm.vmovdqu64_load_disp_zmm(27, Reg::Rsi, 128);
        asm.vmovdqu64_load_disp_zmm(28, Reg::Rsi, 192);
        asm.vpxorq_zmm(0, 0, 25);
        asm.vpxorq_zmm(1, 1, 26);
        asm.vpxorq_zmm(2, 2, 27);
        asm.vpxorq_zmm(3, 3, 28);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 64, 1);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 128, 2);
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 192, 3);
        asm.add_ri32(Reg::Rsi, 256);
        asm.add_ri32(Reg::Rdi, 256);
        asm.sub_ri32(Reg::Rcx, 256);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::Ne, loop4);
        asm.jmp(chacha_exit);

        asm.bind_label(tail_lt256);
        emit_chacha_tail_lt256_avx512(asm, 0, 4, chacha_exit);

        asm.bind_label(chacha_exit);
        if do_vzu { asm.vzeroupper(); }
        if is_open {
            // If we came from deferred in-place open (`[rsp+24] == 2`), return 1!
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.cmp_ri32(Reg::Rax, 2);
            asm.jcc(Cond::Ne, poly_start);
            asm.mov_ri64(Reg::Rax, 1);
            asm.jmp(done);

            // Deferred in-place open entry (tag verified OK -> run counter=1..N decrypt!)
            asm.bind_label(defer_lbl);
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            emit_chacha_setup(asm, 1);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 144);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 152);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);
            asm.cmp_ri32(Reg::Rcx, 1024);
            asm.jcc(Cond::B, loop4_check);
            asm.vpi32_bin_zmm(0xFE, 20, 19, 23);
            asm.vpi32_bin_zmm(0xFE, 21, 20, 23);
            asm.vpi32_bin_zmm(0xFE, 22, 21, 23);
            asm.jmp(loop16_more);
        } else {
            asm.jmp(poly_start);
        }
        if do_vzu {
            asm.bind_label(avx512_to_poly);
            asm.vzeroupper();
            asm.jmp(poly_start);
        }
    };

    let emit_aead_avx2 = |asm: &mut X86Asm, do_vzu: bool, defer_lbl: usize| {
        // v0.9 (#7): Hardware AVX2 4-block (256B/iter) ChaCha20 + XMM OTK for AEAD seal & open!
        emit_chacha20_avx2_otk(asm, ro_id);
        let load_avx2_aead_args = |asm: &mut X86Asm| {
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 144);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 152);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);
            asm.mov_load64(Reg::R8, Reg::Rsp, 112);
            asm.mov_load64(Reg::R9, Reg::Rsp, 120);
            asm.mov_ri64(Reg::R10, 1);
            asm.lea_rip_rodata(Reg::R11, ro_id);
        };
        if !is_open {
            load_avx2_aead_args(asm);
            emit_chacha20_avx2_xor_loop(asm);
            if do_vzu { asm.vzeroupper(); }
            asm.jmp(poly_start);
        } else {
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            if do_vzu { asm.vzeroupper(); }
            asm.jmp(poly_start);
            asm.bind_label(defer_lbl);
            load_avx2_aead_args(asm);
            emit_chacha20_avx2_xor_loop(asm);
            if do_vzu { asm.vzeroupper(); }
            asm.mov_ri64(Reg::Rax, 1);
            asm.jmp(done);
        }
    };

    let emit_aead_scalar = |asm: &mut X86Asm, defer_lbl: usize| {
        // Compact scalar ChaCha20 fallback (`--cpu scalar` and dispatch pre-AVX2 CPUs)
        let emit_scalar_chacha_call = |asm: &mut X86Asm, init_ctr: u32, only_otk: bool| {
            const S: i32 = 144;
            asm.sub_ri32(Reg::Rsp, S);
            asm.lea_rip_rodata(Reg::R11, ro_id);
            asm.mov_load64(Reg::R8, Reg::Rsp, S + 112); // key
            asm.mov_load64(Reg::R9, Reg::Rsp, S + 120); // nonce
            asm.mov_load64(Reg::Rax, Reg::R11, 0); asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::R11, 8); asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            for k in 0..4 {
                asm.mov_load64(Reg::Rax, Reg::R8, k * 8);
                asm.mov_store64(Reg::Rsp, 16 + k * 8, Reg::Rax);
            }
            asm.mov_ri64(Reg::Rax, init_ctr as u64);
            asm.mov_store32(Reg::Rsp, 48, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::R9, 0); asm.mov_store64(Reg::Rsp, 52, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::R9, 8); asm.mov_store32(Reg::Rsp, 60, Reg::Rax);

            let emit_qr = |asm: &mut X86Asm, a: i32, b: i32, c: i32, d: i32| {
                let (oa, ob, oc, od) = (64 + a * 4, 64 + b * 4, 64 + c * 4, 64 + d * 4);
                asm.mov_load32(Reg::Rax, Reg::Rsp, oa);
                asm.mov_load32(Reg::Rdx, Reg::Rsp, ob);
                asm.mov_load32(Reg::R8, Reg::Rsp, oc);
                asm.mov_load32(Reg::R9, Reg::Rsp, od);
                asm.add_rr32(Reg::Rax, Reg::Rdx); asm.xor_rr32(Reg::R9, Reg::Rax); asm.rol_imm(Reg::R9, 16, false);
                asm.add_rr32(Reg::R8, Reg::R9);   asm.xor_rr32(Reg::Rdx, Reg::R8); asm.rol_imm(Reg::Rdx, 12, false);
                asm.add_rr32(Reg::Rax, Reg::Rdx); asm.xor_rr32(Reg::R9, Reg::Rax); asm.rol_imm(Reg::R9, 8, false);
                asm.add_rr32(Reg::R8, Reg::R9);   asm.xor_rr32(Reg::Rdx, Reg::R8); asm.rol_imm(Reg::Rdx, 7, false);
                asm.mov_store32(Reg::Rsp, oa, Reg::Rax);
                asm.mov_store32(Reg::Rsp, ob, Reg::Rdx);
                asm.mov_store32(Reg::Rsp, oc, Reg::R8);
                asm.mov_store32(Reg::Rsp, od, Reg::R9);
            };

            let blk_lp = asm.new_label();
            let dr_lp = asm.new_label();
            let done_sc = asm.new_label();
            if !only_otk {
                asm.mov_load64(Reg::Rsi, Reg::Rsp, S + 144);
                asm.mov_load64(Reg::Rdi, Reg::Rsp, S + 152);
                asm.mov_load64(Reg::Rcx, Reg::Rsp, S + 32);
                asm.test_rr(Reg::Rcx, Reg::Rcx);
                asm.jcc(Cond::E, done_sc);
            }
            asm.bind_label(blk_lp);
            for k in 0..8 {
                asm.mov_load64(Reg::Rax, Reg::Rsp, k * 8);
                asm.mov_store64(Reg::Rsp, 64 + k * 8, Reg::Rax);
            }
            asm.mov_ri64(Reg::R11, 10);
            asm.bind_label(dr_lp);
            emit_qr(asm, 0, 4, 8, 12); emit_qr(asm, 1, 5, 9, 13); emit_qr(asm, 2, 6, 10, 14); emit_qr(asm, 3, 7, 11, 15);
            emit_qr(asm, 0, 5, 10, 15); emit_qr(asm, 1, 6, 11, 12); emit_qr(asm, 2, 7, 8, 13); emit_qr(asm, 3, 4, 9, 14);
            asm.dec_r64(Reg::R11);
            asm.jcc(Cond::Ne, dr_lp);
            for k in 0..16 {
                asm.mov_load32(Reg::Rax, Reg::Rsp, 64 + k * 4);
                asm.mov_load32(Reg::Rdx, Reg::Rsp, k * 4);
                asm.add_rr32(Reg::Rax, Reg::Rdx);
                asm.mov_store32(Reg::Rsp, 64 + k * 4, Reg::Rax);
            }
            if only_otk {
                for k in 0..4 {
                    asm.mov_load64(Reg::Rax, Reg::Rsp, 64 + k * 8);
                    asm.mov_store64(Reg::Rsp, S + 176 + k * 8, Reg::Rax);
                }
            } else {
                let take_ok = asm.new_label();
                let xor_lp = asm.new_label();
                asm.mov_rr(Reg::R8, Reg::Rcx);
                asm.cmp_ri32(Reg::R8, 64);
                asm.jcc(Cond::Be, take_ok);
                asm.mov_ri64(Reg::R8, 64);
                asm.bind_label(take_ok);
                asm.lea_disp(Reg::R10, Reg::Rsp, 64);
                asm.xor_rr32(Reg::R9, Reg::R9);
                asm.bind_label(xor_lp);
                asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R9, 1, 1);
                asm.mov_load_sib(Reg::Rdx, Reg::R10, Reg::R9, 1, 1);
                asm.xor_rr32(Reg::Rax, Reg::Rdx);
                asm.mov_store_sib(Reg::Rdi, Reg::R9, 1, Reg::Rax, 1);
                asm.add_ri32(Reg::R9, 1);
                asm.cmp_rr(Reg::R9, Reg::R8);
                asm.jcc(Cond::B, xor_lp);
                asm.add_rr(Reg::Rsi, Reg::R8);
                asm.add_rr(Reg::Rdi, Reg::R8);
                asm.sub_rr(Reg::Rcx, Reg::R8);
                asm.mov_load32(Reg::Rax, Reg::Rsp, 48);
                asm.add_ri32_32(Reg::Rax, 1);
                asm.mov_store32(Reg::Rsp, 48, Reg::Rax);
                asm.test_rr(Reg::Rcx, Reg::Rcx);
                asm.jcc(Cond::Ne, blk_lp);
            }
            asm.bind_label(done_sc);
            asm.add_ri32(Reg::Rsp, S);
        };

        emit_scalar_chacha_call(asm, 0, true); // otk
        if !is_open {
            emit_scalar_chacha_call(asm, 1, false); // encrypt pt -> ct
            asm.jmp(poly_start);
        } else {
            // Defer decrypt until tag is verified!
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            asm.jmp(poly_start);
            asm.bind_label(defer_lbl);
            emit_scalar_chacha_call(asm, 1, false);
            asm.mov_ri64(Reg::Rax, 1);
            asm.jmp(done);
        }
    };

    if features.dispatch {
        let lbl_try_avx2 = asm.new_label();
        let lbl_sw = asm.new_label();
        let defer_avx512 = asm.new_label();
        let defer_avx2 = asm.new_label();
        let defer_scalar = asm.new_label();

        asm.emit_load_dispatch_caps_rax_preserve();
        asm.test_al_imm8(2); // bit 1 = AVX-512
        asm.jcc(Cond::E, lbl_try_avx2);
        emit_aead_avx512(asm, true, defer_avx512);

        asm.bind_label(lbl_try_avx2);
        asm.test_al_imm8(1); // bit 0 = AVX2
        asm.jcc(Cond::E, lbl_sw);
        emit_aead_avx2(asm, true, defer_avx2);

        asm.bind_label(lbl_sw);
        emit_aead_scalar(asm, defer_scalar);

        if is_open {
            asm.bind_label(defer_decrypt_entry);
            asm.emit_load_dispatch_caps_rax_preserve();
            asm.test_al_imm8(2);
            asm.jcc(Cond::Ne, defer_avx512);
            asm.test_al_imm8(1);
            asm.jcc(Cond::Ne, defer_avx2);
            asm.jmp(defer_scalar);
        }
    } else if features.avx512 {
        *used_avx = true;
        emit_aead_avx512(asm, false, defer_decrypt_entry);
    } else if features.avx2 {
        *used_avx = true;
        emit_aead_avx2(asm, false, defer_decrypt_entry);
    } else {
        emit_aead_scalar(asm, defer_decrypt_entry);
    }

    // ---- Fused Single-Pass Poly1305 over `aad || pad16 || ct || pad16 || le64(aad_len) || le64(len)` ----
    asm.bind_label(poly_start);
    // Clamp r0, r1 from otk[0..16] ([rsp+176..192]) and compute s1 = r1 + (r1 >> 2)
    asm.mov_load64(Reg::Rax, Reg::Rsp, 176);
    asm.mov_ri64(Reg::Rdx, 0x0ffffffc0fffffffu64);
    asm.and_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 0, Reg::Rax);

    asm.mov_load64(Reg::Rax, Reg::Rsp, 184);
    asm.mov_ri64(Reg::Rdx, 0x0ffffffc0ffffffcu64);
    asm.and_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
    asm.mov_rr(Reg::Rdx, Reg::Rax);
    asm.shift_imm(5, Reg::Rdx, 2, true);
    asm.add_rr(Reg::Rax, Reg::Rdx);
    asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

    asm.mov_ri64(Reg::Rax, 1);
    asm.mov_store64(Reg::Rsp, 40, Reg::Rax); // hibit = 1

    // H = (0, 0, 0)
    asm.xor_rr32(Reg::R8, Reg::R8);
    asm.xor_rr32(Reg::R9, Reg::R9);
    asm.xor_rr32(Reg::R10, Reg::R10);

    // 1. AAD full 16B blocks (1-way loop) + padded tail
    let aad_lp = asm.new_label();
    let aad_rem_chk = asm.new_label();
    let aad_copy_lp = asm.new_label();
    let aad_done = asm.new_label();
    asm.mov_load64(Reg::Rsi, Reg::Rsp, 128);
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 136);
    asm.shift_imm(5, Reg::Rcx, 4, true); // aad_len >> 4
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, aad_rem_chk);
    asm.bind_label(aad_lp);
    emit_poly1305_step1_inline(asm);
    asm.add_ri32(Reg::Rsi, 16);
    asm.dec_r64(Reg::Rcx);
    asm.jcc(Cond::Ne, aad_lp);

    asm.bind_label(aad_rem_chk);
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 136);
    asm.and_ri32(Reg::Rcx, 15);
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, aad_done);
    if cpu == CpuTarget::Avx512 {
        // R3-4: Branchless, zero-STLF masked load for 1..15B AAD (hits 100% of 12B RTP headers!)
        asm.mov_ri64(Reg::Rax, 1);
        asm.shift_cl(4, Reg::Rax, true);
        asm.sub_ri32(Reg::Rax, 1);
        asm.kmovw_kr(1, Reg::Rax);
        asm.vmovdqu8_load_disp_zmm_k(0, Reg::Rsi, 0, 1, true);
        asm.vmovq_r_x(Reg::Rax, 0);
        asm.vpsrldq_xmm(0, 0, 8);
        asm.vmovq_r_x(Reg::Rdx, 0);
        asm.mov_store64(Reg::Rsp, 240, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 248, Reg::Rdx);
    } else {
        asm.xor_rr32(Reg::Rax, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 240, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 248, Reg::Rax);
        asm.lea_disp(Reg::Rdi, Reg::Rsp, 240);
        asm.xor_rr32(Reg::R11, Reg::R11);
        asm.bind_label(aad_copy_lp);
        asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R11, 1, 1);
        asm.mov_store_sib(Reg::Rdi, Reg::R11, 1, Reg::Rax, 1);
        asm.add_ri32(Reg::R11, 1);
        asm.cmp_rr(Reg::R11, Reg::Rcx);
        asm.jcc(Cond::B, aad_copy_lp);
    }
    asm.lea_disp(Reg::Rsi, Reg::Rsp, 240);
    emit_poly1305_step1_inline(asm);

    asm.bind_label(aad_done);

    // 2. Ciphertext full 16B blocks via full AVX-512 8-way + 2-way (reusing R^2!) + 1-way core!
    let ct_blk2 = asm.new_label();
    let ct_blk2_ready = asm.new_label();
    let ct_blk1_chk = asm.new_label();
    let ct_blk1_lp = asm.new_label();
    let ct_rem_chk = asm.new_label();
    let ct_copy_lp = asm.new_label();
    let ct_done = asm.new_label();
    asm.mov_load64(Reg::Rsi, Reg::Rsp, 168); // ct_ptr
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);
    asm.shift_imm(5, Reg::Rcx, 4, true); // len >> 4
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, ct_rem_chk);
    emit_poly1305_core(asm, features, false, used_avx, ct_blk2, ct_blk2_ready, ct_blk1_chk, ct_blk1_lp, ct_rem_chk);

    asm.bind_label(ct_rem_chk);
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);
    asm.and_ri32(Reg::Rcx, 15);
    asm.test_rr(Reg::Rcx, Reg::Rcx);
    asm.jcc(Cond::E, ct_done);
    if cpu == CpuTarget::Avx512 {
        asm.mov_ri64(Reg::Rax, 1);
        asm.shift_cl(4, Reg::Rax, true);
        asm.sub_ri32(Reg::Rax, 1);
        asm.kmovw_kr(1, Reg::Rax);
        asm.vmovdqu8_load_disp_zmm_k(0, Reg::Rsi, 0, 1, true);
        asm.vmovq_r_x(Reg::Rax, 0);
        asm.vpsrldq_xmm(0, 0, 8);
        asm.vmovq_r_x(Reg::Rdx, 0);
        asm.mov_store64(Reg::Rsp, 240, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 248, Reg::Rdx);
    } else {
        asm.xor_rr32(Reg::Rax, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 240, Reg::Rax);
        asm.mov_store64(Reg::Rsp, 248, Reg::Rax);
        asm.lea_disp(Reg::Rdi, Reg::Rsp, 240);
        asm.xor_rr32(Reg::R11, Reg::R11);
        asm.bind_label(ct_copy_lp);
        asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R11, 1, 1);
        asm.mov_store_sib(Reg::Rdi, Reg::R11, 1, Reg::Rax, 1);
        asm.add_ri32(Reg::R11, 1);
        asm.cmp_rr(Reg::R11, Reg::Rcx);
        asm.jcc(Cond::B, ct_copy_lp);
    }
    asm.lea_disp(Reg::Rsi, Reg::Rsp, 240);
    emit_poly1305_step1_inline(asm);
    asm.bind_label(ct_done);

    // 3. Final lengths block: [le64(aad_len), le64(len)] with hibit=1
    asm.mov_load64(Reg::Rax, Reg::Rsp, 136);
    asm.mov_store64(Reg::Rsp, 240, Reg::Rax);
    asm.mov_load64(Reg::Rax, Reg::Rsp, 32);
    asm.mov_store64(Reg::Rsp, 248, Reg::Rax);
    asm.lea_disp(Reg::Rsi, Reg::Rsp, 240);
    emit_poly1305_step1_inline(asm);

    // 4. Inline Poly1305 finalize in registers: (r8=h0, r9=h1, r10=h2) + pad([rsp+192..208]) -> (r8=t0, r9=t1)
    asm.mov_rr(Reg::Rax, Reg::R10);
    asm.shift_imm(5, Reg::Rax, 2, true);
    asm.and_ri32(Reg::R10, 3);
    asm.lea_mul5(Reg::Rdx, Reg::Rax);
    asm.add_rr(Reg::R8, Reg::Rdx);
    asm.adc_ri32(Reg::R9, 0);
    asm.adc_ri32(Reg::R10, 0);

    // g = h + 5 - 2^130 -> (rax=g0, rdx=g1, rcx=g2)
    asm.mov_rr(Reg::Rax, Reg::R8);
    asm.mov_rr(Reg::Rdx, Reg::R9);
    asm.mov_rr(Reg::Rcx, Reg::R10);
    asm.add_ri32(Reg::Rax, 5);
    asm.adc_ri32(Reg::Rdx, 0);
    asm.adc_ri32(Reg::Rcx, 0);
    asm.sub_ri32(Reg::Rcx, 4);

    // Constant-time select: h_mask = sar(rcx, 63) (-1 if g < 0, 0 if g >= 0); g_mask = ~h_mask
    asm.shift_imm(7, Reg::Rcx, 63, true); // sar rcx, 63
    asm.mov_rr(Reg::R11, Reg::Rcx);
    asm.not_r(Reg::R11, true);            // g_mask
    asm.and_rr(Reg::R8, Reg::Rcx);
    asm.and_rr(Reg::R9, Reg::Rcx);
    asm.and_rr(Reg::Rax, Reg::R11);
    asm.and_rr(Reg::Rdx, Reg::R11);
    asm.or_rr(Reg::R8, Reg::Rax);
    asm.or_rr(Reg::R9, Reg::Rdx);

    // Add pad s = otk[16..32] at [rsp+192..208] mod 2^128
    asm.add_rm64(Reg::R8, Reg::Rsp, 192);
    asm.adc_rm64(Reg::R9, Reg::Rsp, 200);

    if !is_open {
        // Seal: store tag [t0, t1] -> [tag_ptr+0..16], return len
        asm.mov_load64(Reg::Rdi, Reg::Rsp, 160);
        asm.mov_store64(Reg::Rdi, 0, Reg::R8);
        asm.mov_store64(Reg::Rdi, 8, Reg::R9);
        asm.mov_load64(Reg::Rax, Reg::Rsp, 32);
        asm.jmp(done);
    } else {
        // Open: constant-time compare (t0 ^ expected0) | (t1 ^ expected1) == 0
        let tag_bad = asm.new_label();
        let ret_zero_open = asm.new_label();
        asm.mov_load64(Reg::Rdi, Reg::Rsp, 160);
        asm.mov_load64(Reg::Rax, Reg::Rdi, 0);
        asm.xor_rr(Reg::R8, Reg::Rax);
        asm.mov_load64(Reg::Rdx, Reg::Rdi, 8);
        asm.xor_rr(Reg::R9, Reg::Rdx);
        asm.or_rr(Reg::R8, Reg::R9);
        asm.jcc(Cond::Ne, tag_bad);

        // Tag valid! If deferred (in-place or scalar), decrypt now; else already decrypted -> return 1!
        asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
        asm.test_rr(Reg::Rax, Reg::Rax);
        asm.jcc(Cond::Ne, defer_decrypt_entry);
        asm.mov_ri64(Reg::Rax, 1);
        asm.jmp(done);

        // Tag invalid! Zero out_ptr[0..len] iff disjoint from inp_ptr (matches ref_eval & Avx512 bit-exact!)
        asm.bind_label(tag_bad);
        asm.mov_load64(Reg::Rcx, Reg::Rsp, 32);
        asm.test_rr(Reg::Rcx, Reg::Rcx);
        asm.jcc(Cond::E, ret_zero_open);
        asm.mov_load64(Reg::Rsi, Reg::Rsp, 144); // inp_ptr
        asm.mov_load64(Reg::Rdi, Reg::Rsp, 152); // out_ptr
        let do_zero_bad = asm.new_label();
        asm.mov_rr(Reg::Rax, Reg::Rsi);
        asm.add_rr(Reg::Rax, Reg::Rcx);
        asm.cmp_rr(Reg::Rax, Reg::Rdi);
        asm.jcc(Cond::Be, do_zero_bad);
        asm.mov_rr(Reg::Rax, Reg::Rdi);
        asm.add_rr(Reg::Rax, Reg::Rcx);
        asm.cmp_rr(Reg::Rax, Reg::Rsi);
        asm.jcc(Cond::A, ret_zero_open);
        asm.bind_label(do_zero_bad);
        asm.xor_rr32(Reg::Rax, Reg::Rax);
        asm.cld_flag();
        asm.rep_stosb();
        asm.bind_label(ret_zero_open);
        asm.xor_rr32(Reg::Rax, Reg::Rax);
        asm.jmp(done);
    }

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);

    asm.bind_label(done);
    asm.add_ri32(Reg::Rsp, 256);
    layout.write_gpr(asm, dst, Reg::Rax);
}
/// Preserves all callee-saved registers (`rbx, rbp, r12..r15, rsp`) and maintains 16B stack alignment.
fn emit_os_call(
    asm: &mut X86Asm,
    layout: &FnLayout,
    op: OsOp,
    args: &[VReg],
    dst: Option<VReg>,
) -> Result<(), String> {
    const EINVAL: u64 = (-22i64) as u64;
    const AT_FDCWD: u64 = (-100i64) as u64;
    const EINTR: i32 = -4;

    match op {
        OsOp::ArgCount => {
            asm.mov_load64_rip_bss(Reg::Rax, 0);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ArgLen => {
            let idx_r = layout.read_gpr(asm, args[0], Reg::R8);
            if idx_r != Reg::R8 { asm.mov_rr(Reg::R8, idx_r); }
            let oob = asm.new_label();
            let scan = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64_rip_bss(Reg::R9, 0); // argc
            asm.cmp_rr(Reg::R8, Reg::R9);
            asm.jcc(Cond::Ae, oob);
            asm.mov_load64_rip_bss(Reg::R10, 8); // argv
            asm.mov_load_sib(Reg::R10, Reg::R10, Reg::R8, 8, 8); // r10 = argv[idx]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(scan);
            asm.mov_load_sib(Reg::Rcx, Reg::R10, Reg::Rax, 1, 1);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.add_ri32(Reg::Rax, 1);
            asm.jmp(scan);
            asm.bind_label(oob);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ArgCopy => {
            let idx_r = layout.read_gpr(asm, args[0], Reg::R8);
            if idx_r != Reg::R8 { asm.mov_rr(Reg::R8, idx_r); }
            let dst_ptr = layout.read_gpr(asm, args[1], Reg::Rdi);
            if dst_ptr != Reg::Rdi { asm.mov_rr(Reg::Rdi, dst_ptr); }
            let &dst_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::ArgCopy missing dst len_slot".to_string())?;
            asm.mov_load64(Reg::Rsi, Reg::Rbp, dst_loff);

            let oob = asm.new_label();
            let copy_lp = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64_rip_bss(Reg::R9, 0); // argc
            asm.cmp_rr(Reg::R8, Reg::R9);
            asm.jcc(Cond::Ae, oob);
            asm.mov_load64_rip_bss(Reg::R10, 8); // argv
            asm.mov_load_sib(Reg::R10, Reg::R10, Reg::R8, 8, 8); // argv[idx]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.bind_label(copy_lp);
            asm.cmp_rr(Reg::Rax, Reg::Rsi);
            asm.jcc(Cond::Ae, done);
            asm.mov_load_sib(Reg::Rcx, Reg::R10, Reg::Rax, 1, 1);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.mov_store_sib(Reg::Rdi, Reg::Rax, 1, Reg::Rcx, 1);
            asm.add_ri32(Reg::Rax, 1);
            asm.jmp(copy_lp);
            asm.bind_label(oob);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdoutWrite | OsOp::StderrWrite => {
            let fd = if op == OsOp::StdoutWrite { 1u64 } else { 2u64 };
            let ptr_r = layout.read_gpr(asm, args[0], Reg::R8);
            if ptr_r != Reg::R8 { asm.mov_rr(Reg::R8, ptr_r); }
            let &loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall write missing len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, loff);
            // Save [ptr, len, total] on stack so syscall clobbers (rcx, r11) can never lose state
            asm.sub_ri32(Reg::Rsp, 32);
            asm.mov_store64(Reg::Rsp, 0, Reg::R8);
            asm.mov_store64(Reg::Rsp, 8, Reg::R9);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

            let wr_lp = asm.new_label();
            let wr_done = asm.new_label();
            let wr_err = asm.new_label();
            asm.bind_label(wr_lp);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16); // total
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);   // len
            asm.cmp_rr(Reg::R10, Reg::R9);
            asm.jcc(Cond::Ae, wr_done);
            asm.mov_ri64(Reg::Rdi, fd);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0);
            asm.add_rr(Reg::Rsi, Reg::R10);
            asm.mov_rr(Reg::Rdx, Reg::R9);
            asm.sub_rr(Reg::Rdx, Reg::R10);
            asm.mov_ri64(Reg::Rax, 1); // SYS_write
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wr_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, wr_err);
            asm.jcc(Cond::E, wr_done);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16);
            asm.add_rr(Reg::R10, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::R10);
            asm.jmp(wr_lp);

            asm.bind_label(wr_done);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
            asm.bind_label(wr_err);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ReadFile | OsOp::WriteFile => {
            let is_write = op == OsOp::WriteFile;
            let path_ptr = layout.read_gpr(asm, args[0], Reg::R8);
            if path_ptr != Reg::R8 { asm.mov_rr(Reg::R8, path_ptr); }
            let &path_loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall file path missing len_slot".to_string())?;
            let buf_ptr = layout.read_gpr(asm, args[1], Reg::R10);
            if buf_ptr != Reg::R10 { asm.mov_rr(Reg::R10, buf_ptr); }
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall file buf missing len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, path_loff); // r9 = path.len
            asm.mov_load64(Reg::Rdx, Reg::Rbp, buf_loff); // rdx = buf.len

            // Reserve 4128 bytes (16B aligned): [rsp+0]=buf_ptr, [rsp+8]=buf_len, [rsp+16]=fd, [rsp+24]=total, [rsp+32..4128)=path_cstr
            asm.sub_ri32(Reg::Rsp, 4128);
            asm.mov_store64(Reg::Rsp, 0, Reg::R10);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let ret_einval = asm.new_label();
            let ret_raw = asm.new_label();
            let done = asm.new_label();

            // Validate 1 <= path.len < 4096
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::R9, 4096);
            asm.jcc(Cond::Ae, ret_einval);

            // Copy path bytes to `[rsp + 32]` rejecting embedded `\0` with `-22` (EINVAL)!
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            let pcopy = asm.new_label();
            let pcopy_done = asm.new_label();
            asm.bind_label(pcopy);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, pcopy_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(pcopy);
            asm.bind_label(pcopy_done);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store_sib(Reg::R10, Reg::R9, 1, Reg::Rax, 1); // trailing NUL

            // SYS_openat(AT_FDCWD=-100, path_cstr, flags, mode)
            asm.mov_ri64(Reg::Rdi, AT_FDCWD);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            if is_write {
                asm.mov_ri64(Reg::Rdx, 0x241); // O_WRONLY | O_CREAT | O_TRUNC
                asm.mov_ri64(Reg::R10, 0o644);
            } else {
                asm.xor_rr32(Reg::Rdx, Reg::Rdx); // O_RDONLY
                asm.xor_rr32(Reg::R10, Reg::R10);
            }
            asm.mov_ri64(Reg::Rax, 257); // SYS_openat
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, ret_raw);

            asm.mov_store64(Reg::Rsp, 16, Reg::Rax); // fd
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // total = 0

            let io_lp = asm.new_label();
            let io_err = asm.new_label();
            let io_close = asm.new_label();
            asm.bind_label(io_lp);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24); // total
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);   // buf.len
            asm.cmp_rr(Reg::R10, Reg::R9);
            asm.jcc(Cond::Ae, io_close);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16); // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0);  // buf.ptr
            asm.add_rr(Reg::Rsi, Reg::R10);
            asm.mov_rr(Reg::Rdx, Reg::R9);
            asm.sub_rr(Reg::Rdx, Reg::R10);
            asm.mov_ri64(Reg::Rax, if is_write { 1 } else { 0 }); // SYS_write / SYS_read
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, io_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, io_err);
            asm.jcc(Cond::E, io_close);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.add_rr(Reg::R10, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, Reg::R10);
            asm.jmp(io_lp);

            asm.bind_label(io_err);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // preserve -errno across SYS_close

            asm.bind_label(io_close);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16); // fd
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.jmp(ret_raw);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(ret_raw);
            asm.add_ri32(Reg::Rsp, 4128);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Exit => {
            let code_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if code_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, code_r); }
            asm.mov_ri64(Reg::Rax, 231); // SYS_exit_group
            asm.syscall();
            asm.ud2();
        }
        OsOp::MonotonicMs => {
            // SYS_clock_gettime(CLOCK_MONOTONIC=1, rsp) -> tv_sec * 1000 + tv_nsec / 1_000_000
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rdi, 1); // CLOCK_MONOTONIC
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 228); // SYS_clock_gettime
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8); // tv_nsec
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.div_r(Reg::Rcx, false, true); // rax = tv_nsec / 1_000_000
            asm.mov_rr(Reg::R8, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0); // tv_sec
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.imul_rr(Reg::Rax, Reg::Rcx, true);
            asm.add_rr(Reg::Rax, Reg::R8);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::SleepMs => {
            // SYS_nanosleep(req, rem) retrying on EINTR (-4) copying rem -> req
            let ms_r = layout.read_gpr(asm, args[0], Reg::Rax);
            if ms_r != Reg::Rax { asm.mov_rr(Reg::Rax, ms_r); }
            asm.sub_ri32(Reg::Rsp, 32); // [rsp+0..16]=req, [rsp+16..32]=rem
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.div_r(Reg::Rcx, false, true); // rax = sec, rdx = rem_ms
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let lp = asm.new_label();
            let done = asm.new_label();
            asm.bind_label(lp);
            asm.mov_rr(Reg::Rdi, Reg::Rsp);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 35); // SYS_nanosleep
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::Ne, done);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rcx);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rcx);
            asm.jmp(lp);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdinReadTimeout => {
            // SYS_ppoll(pollfd{fd=0, POLLIN=1}, 1, timespec(timeout_ms), NULL, 0) + SYS_read(0, dst, len)
            let tmo_r = layout.read_gpr(asm, args[0], Reg::Rax);
            if tmo_r != Reg::Rax { asm.mov_rr(Reg::Rax, tmo_r); }
            let dst_ptr = layout.read_gpr(asm, args[1], Reg::R8);
            if dst_ptr != Reg::R8 { asm.mov_rr(Reg::R8, dst_ptr); }
            let &dst_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::StdinReadTimeout missing dst len_slot".to_string())?;
            asm.mov_load64(Reg::R9, Reg::Rbp, dst_loff);

            // Stack frame (48B, 16B aligned):
            // [rsp+0]=dst_ptr, [rsp+8]=dst_len, [rsp+16]=tv_sec, [rsp+24]=tv_nsec, [rsp+32]=pollfd
            asm.sub_ri32(Reg::Rsp, 48);
            asm.mov_store64(Reg::Rsp, 0, Reg::R8);
            asm.mov_store64(Reg::Rsp, 8, Reg::R9);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.div_r(Reg::Rcx, false, true); // rax = tv_sec, rdx = rem_ms
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rdx);
            // struct pollfd { i32 fd = 0; i16 events = POLLIN (1); i16 revents = 0; }
            asm.mov_ri64(Reg::Rcx, 0x0000_0001_0000_0000);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rcx);

            let poll_lp = asm.new_label();
            let read_lp = asm.new_label();
            let ret_zero = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(poll_lp);
            asm.lea_disp(Reg::Rdi, Reg::Rsp, 32); // fds
            asm.mov_ri64(Reg::Rsi, 1);            // nfds = 1
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 16); // tmo_p
            asm.xor_rr32(Reg::R10, Reg::R10);     // sigmask = NULL
            asm.xor_rr32(Reg::R8, Reg::R8);       // sigsetsize = 0
            asm.mov_ri64(Reg::Rax, 271);          // SYS_ppoll
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, poll_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done); // 0 = timeout, <0 = -errno

            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);
            asm.test_rr(Reg::Rdx, Reg::Rdx);
            asm.jcc(Cond::E, ret_zero);

            asm.bind_label(read_lp);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);      // fd = 0 (stdin)
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0); // buf
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8); // len
            asm.xor_rr32(Reg::Rax, Reg::Rax);      // SYS_read = 0
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, read_lp);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::StdinRaw => {
            // SYS_ioctl(0, TCGETS=0x5401 / TCSETS=0x5402, &termios) using .bss[32]=saved_flag, .bss[40..104]=saved_termios
            // (.bss[0]=argc, .bss[8]=argv, .bss[16]=runtime CPUID caps — never collide with .bss[16]!)
            let on_r = layout.read_gpr(asm, args[0], Reg::R8);
            if on_r != Reg::R8 { asm.mov_rr(Reg::R8, on_r); }
            asm.sub_ri32(Reg::Rsp, 64);

            let disable_lbl = asm.new_label();
            let already_saved = asm.new_label();
            let ret_zero = asm.new_label();
            let done = asm.new_label();

            asm.test_rr32(Reg::R8, Reg::R8);
            asm.jcc(Cond::E, disable_lbl);

            // Enable raw mode: save original termios once if .bss[32] == 0
            asm.mov_load64_rip_bss(Reg::Rax, 32);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, already_saved);

            asm.xor_rr32(Reg::Rdi, Reg::Rdi);        // fd = 0
            asm.mov_ri64(Reg::Rsi, 0x5401);          // TCGETS
            asm.lea_rip_bss(Reg::Rdx, 40);           // &saved_termios
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64_rip_bss(32, Reg::Rcx);

            asm.bind_label(already_saved);
            // Copy 64 bytes from .bss[40..104] to [rsp..rsp+64]
            asm.lea_rip_bss(Reg::Rcx, 40);
            emit_memcpy_words(asm, Reg::Rsp, 0, Reg::Rcx, 0, 64);
            // Clear ICANON (0x2) | ECHO (0x8) = 0xA in u32 c_lflag at [rsp+12] (upper 32 bits of [rsp+8])
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rcx, 0xFFFF_FFF5_FFFF_FFFF);
            asm.and_rr(Reg::Rax, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            // Set c_cc[VTIME=5] = 0 (@22) and c_cc[VMIN=6] = 1 (@23)
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store8_disp(Reg::Rsp, 22, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store8_disp(Reg::Rsp, 23, Reg::Rax);

            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rsi, 0x5402);          // TCSETS
            asm.mov_rr(Reg::Rdx, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.jmp(done);

            // Disable raw mode: restore saved termios if .bss[32] != 0, else no-op returning 0
            asm.bind_label(disable_lbl);
            asm.mov_load64_rip_bss(Reg::Rax, 32);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_zero);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rsi, 0x5402);          // TCSETS
            asm.lea_rip_bss(Reg::Rdx, 40);
            asm.mov_ri64(Reg::Rax, 16);              // SYS_ioctl
            asm.syscall();
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64_rip_bss(32, Reg::Rcx);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::MonotonicNs => {
            // SYS_clock_gettime(CLOCK_MONOTONIC=1, rsp) -> tv_sec * 1_000_000_000 + tv_nsec
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rdi, 1); // CLOCK_MONOTONIC
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 228); // SYS_clock_gettime
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0); // tv_sec
            asm.mov_ri64(Reg::Rcx, 1_000_000_000);
            asm.imul_rr(Reg::Rax, Reg::Rcx, true);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8); // tv_nsec
            asm.add_rr(Reg::Rax, Reg::Rdx);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpBind => {
            // args: [ipv4_host: u32, port: u32, sockbuf_bytes: u32, reuseport: bool] -> i64
            // Stack frame (64B, 16B aligned):
            // [rsp+0]=ipv4_host, [rsp+8]=port, [rsp+16]=sockbuf_bytes, [rsp+24]=reuseport,
            // [rsp+32]=fd, [rsp+40]=optval / saved_errno, [rsp+48..64]=sockaddr_in
            asm.sub_ri32(Reg::Rsp, 64);
            let ip_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, ip_r);
            let port_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, port_r);
            let sbuf_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, sbuf_r);
            let reuse_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, reuse_r);

            let skip_reuseport = asm.new_label();
            let skip_sockbuf = asm.new_label();
            let close_and_err = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Validate port <= 65535
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::Rax, 65535);
            asm.jcc(Cond::A, ret_einval);

            // SYS_socket(AF_INET=2, SOCK_DGRAM|SOCK_NONBLOCK=2050, 0)
            asm.mov_ri64(Reg::Rdi, 2);
            asm.mov_ri64(Reg::Rsi, 2050);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41); // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax); // fd

            // When reuseport != 0: set SO_REUSEADDR(2)=1 and SO_REUSEPORT(15)=1.
            // When reuseport == 0: keep exclusive UDP bind so duplicate bind returns -EADDRINUSE (-98) on Linux!
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_reuseport);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 2);  // SO_REUSEADDR
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();

            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 15); // SO_REUSEPORT
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_and_err);
            asm.bind_label(skip_reuseport);

            // If sockbuf_bytes > 0: set SO_RCVBUF(8) and SO_SNDBUF(7)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_sockbuf);
            asm.mov_store32(Reg::Rsp, 40, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 8);  // SO_RCVBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 7);  // SO_SNDBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 40);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.bind_label(skip_sockbuf);

            // Build 16B sockaddr_in at [rsp+48..64]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rax); // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 48, Reg::Rax); // sin_family = AF_INET
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 50, Reg::Rax); // sin_port = htons(port)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 0);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::Rsp, 52, Reg::Rax); // sin_addr = htonl(ipv4_host)

            // SYS_bind(fd, &sockaddr_in, 16)
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 48);
            asm.mov_ri64(Reg::Rdx, 16);
            asm.mov_ri64(Reg::Rax, 49); // SYS_bind
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_and_err);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 32); // return fd
            asm.jmp(done);

            asm.bind_label(close_and_err);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax); // preserve -errno
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpLocalPort => {
            // args: [fd: i64] -> i64
            // Stack frame (32B, 16B aligned): [rsp+0..16]=sockaddr_in, [rsp+16..20]=addrlen(16)
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.sub_ri32(Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store32(Reg::Rsp, 16, Reg::Rax);

            asm.mov_rr(Reg::Rsi, Reg::Rsp);      // &sockaddr_in
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 16); // &addrlen
            asm.mov_ri64(Reg::Rax, 51);           // SYS_getsockname
            asm.syscall();

            let done = asm.new_label();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsp, 2); // sin_port (zero-extended)
            asm.rol16_imm8(Reg::Rax, 8);                  // ntohs(sin_port)

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSendTo => {
            // args: [fd: i64, buf: Slice<u8>, len: u64, peer_ip_port: u64] -> i64
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpSendTo missing buf len_slot".to_string())?;
            // Stack frame (48B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=buf.ptr, [rsp+16]=len, [rsp+32..48]=sockaddr_in
            asm.sub_ri32(Reg::Rsp, 48);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let buf_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, buf_r);
            let len_r = layout.read_gpr(asm, args[2], Reg::Rdx);
            asm.mov_store64(Reg::Rsp, 16, len_r);
            let peer_r = layout.read_gpr(asm, args[3], Reg::R8);
            if peer_r != Reg::R8 { asm.mov_rr(Reg::R8, peer_r); }

            let send_lp = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Bounds check: len <= buf.len
            asm.mov_load64(Reg::R9, Reg::Rbp, buf_loff);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16);
            asm.cmp_rr(Reg::Rdx, Reg::R9);
            asm.jcc(Cond::A, ret_einval);

            // Unpack peer_ip_port (in R8) into sockaddr_in at [rsp+32..48]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax);      // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 32, Reg::Rax); // sin_family = AF_INET
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 34, Reg::Rax); // sin_port = htons(peer & 0xFFFF)
            asm.mov_rr(Reg::Rax, Reg::R8);
            asm.shift_imm(5, Reg::Rax, 32, true);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::Rsp, 36, Reg::Rax);      // sin_addr = htonl(peer >> 32)

            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);  // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);  // buf.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16); // len
            asm.mov_ri64(Reg::R10, 0x40);           // MSG_DONTWAIT
            asm.lea_disp(Reg::R8, Reg::Rsp, 32);    // &sockaddr_in
            asm.mov_ri64(Reg::R9, 16);              // addrlen = 16
            asm.mov_ri64(Reg::Rax, 44);             // SYS_sendto
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpRecvFrom => {
            // args: [fd: i64, buf: MutSlice<u8>, out_peer: MutSlice<u64>] -> i64
            let &buf_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpRecvFrom missing buf len_slot".to_string())?;
            let &peer_loff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::UdpRecvFrom missing out_peer len_slot".to_string())?;
            // Stack frame (64B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=buf.ptr, [rsp+16]=buf.len, [rsp+24]=out_peer.ptr,
            // [rsp+32..48]=sockaddr_in, [rsp+48..52]=addrlen
            asm.sub_ri32(Reg::Rsp, 64);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let buf_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, buf_r);
            asm.mov_load64(Reg::Rax, Reg::Rbp, buf_loff);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            let opeer_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, opeer_r);

            let recv_lp = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Check out_peer.len >= 1
            asm.mov_load64(Reg::Rax, Reg::Rbp, peer_loff);
            asm.cmp_ri32(Reg::Rax, 1);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(recv_lp);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store32(Reg::Rsp, 48, Reg::Rax);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);  // fd
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);  // buf.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16); // buf.len
            asm.mov_ri64(Reg::R10, 0x40);           // MSG_DONTWAIT
            asm.lea_disp(Reg::R8, Reg::Rsp, 32);    // &sockaddr_in
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);    // &addrlen
            asm.mov_ri64(Reg::Rax, 45);             // SYS_recvfrom
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, recv_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Unpack sockaddr_in -> ((ip_host as u64) << 32) | (port_host as u64) -> out_peer[0]
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 36);        // sin_addr (net order)
            asm.bswap32(Reg::Rcx);                         // ip_host
            asm.shift_imm(4, Reg::Rcx, 32, true);          // ip_host << 32
            asm.movzx_load16_disp(Reg::Rdx, Reg::Rsp, 34); // sin_port (zero-extended)
            asm.rol16_imm8(Reg::Rdx, 8);                   // port_host
            asm.or_rr(Reg::Rcx, Reg::Rdx);
            asm.mov_load64(Reg::R8, Reg::Rsp, 24);         // out_peer.ptr
            asm.mov_store64(Reg::R8, 0, Reg::Rcx);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSendMmsg => {
            // args: [fd: i64, arena_buf: Slice<u8>, stride: u64, lens: Slice<u64>, peers: Slice<u64>, count: u64] -> i64
            let &arena_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing arena_buf len_slot".to_string())?;
            let &lens_loff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing lens len_slot".to_string())?;
            let &peers_loff = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::UdpSendMmsg missing peers len_slot".to_string())?;
            // Stack frame (6,192 B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=arena_ptr, [rsp+16]=stride, [rsp+24]=lens_ptr, [rsp+32]=peers_ptr, [rsp+40]=count
            // [rsp+48..1072]=sockaddr_in[64], [rsp+1072..2096]=iovec[64], [rsp+2096..6192]=mmsghdr[64]
            asm.sub_ri32(Reg::Rsp, 6192);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let arena_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, arena_r);
            let stride_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, stride_r);
            let lens_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, lens_r);
            let peers_r = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, peers_r);
            let cnt_r = layout.read_gpr(asm, args[5], Reg::Rcx);
            if cnt_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, cnt_r); }
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);

            let build_lp = asm.new_label();
            let build_done = asm.new_label();
            let send_lp = asm.new_label();
            let ret_zero = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Fail-closed EINVAL checks: count <= 64, count <= lens.len, count <= peers.len
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, lens_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, peers_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_zero);

            // count > 0: check stride > 0 and overflow-checked stride * count <= arena_buf.len
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16); // stride
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mul_r(Reg::Rcx);                    // unsigned RDX:RAX = stride * count
            asm.jcc(Cond::O, ret_einval);           // overflow => -EINVAL
            asm.mov_load64(Reg::R8, Reg::Rbp, arena_loff);
            asm.cmp_rr(Reg::Rax, Reg::R8);
            asm.jcc(Cond::A, ret_einval);           // stride * count > arena_buf.len => -EINVAL

            // Populate sockaddr_in[i], iovec[i], mmsghdr[i] for i = 0..count
            asm.xor_rr32(Reg::R8, Reg::R8);         // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);    // &sockaddr_in[i]
            asm.lea_disp(Reg::R10, Reg::Rsp, 1072); // &iovec[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096); // &mmsghdr[i]
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 8);  // arena_ptr + i * stride
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 24); // lens.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 32); // peers.ptr

            asm.bind_label(build_lp);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 40); // count
            asm.cmp_rr(Reg::R8, Reg::Rax);
            asm.jcc(Cond::Ae, build_done);

            // Check lens[i] <= stride
            asm.mov_load_sib(Reg::Rax, Reg::Rsi, Reg::R8, 8, 8); // lens[i]
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);              // stride
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::A, ret_einval);

            // iovec[i] = { arena_ptr + i*stride, lens[i] }
            asm.mov_store64(Reg::R10, 0, Reg::Rdi);
            asm.mov_store64(Reg::R10, 8, Reg::Rax);
            asm.add_rr(Reg::Rdi, Reg::Rcx); // advance arena ptr by stride

            // sockaddr_in[i] from peers[i]
            asm.mov_load_sib(Reg::Rcx, Reg::Rdx, Reg::R8, 8, 8); // peers[i]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R9, 8, Reg::Rax);      // sin_zero = 0
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::R9, 0, Reg::Rax); // sin_family = AF_INET
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::R9, 2, Reg::Rax); // sin_port = htons(peer & 0xFFFF)
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.shift_imm(5, Reg::Rax, 32, true);
            asm.bswap32(Reg::Rax);
            asm.mov_store32(Reg::R9, 4, Reg::Rax);      // sin_addr = htonl(peer >> 32)

            // mmsghdr[i] (64B)
            asm.mov_store64(Reg::R11, 0, Reg::R9);  // msg_name = &sockaddr_in[i]
            asm.mov_ri64(Reg::Rax, 16);
            asm.mov_store64(Reg::R11, 8, Reg::Rax); // msg_namelen = 16 (+ 4B zero pad)
            asm.mov_store64(Reg::R11, 16, Reg::R10);// msg_iov = &iovec[i]
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store64(Reg::R11, 24, Reg::Rax);// msg_iovlen = 1
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R11, 32, Reg::Rax);// msg_control = 0
            asm.mov_store64(Reg::R11, 40, Reg::Rax);// msg_controllen = 0
            asm.mov_store64(Reg::R11, 48, Reg::Rax);// msg_flags = 0 (+ pad)
            asm.mov_store64(Reg::R11, 56, Reg::Rax);// msg_len = 0 (+ pad)

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R10, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(build_lp);

            asm.bind_label(build_done);
            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);    // fd
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 2096);   // &mmsghdr[0]
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);   // vlen = count
            asm.mov_ri64(Reg::R10, 0x40);             // MSG_DONTWAIT
            asm.mov_ri64(Reg::Rax, 307);              // SYS_sendmmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 6192);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpRecvMmsg => {
            // args: [fd: i64, arena_buf: MutSlice<u8>, stride: u64, out_lens: MutSlice<u64>, out_peers: MutSlice<u64>, max_count: u64] -> i64
            let &arena_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing arena_buf len_slot".to_string())?;
            let &lens_loff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing out_lens len_slot".to_string())?;
            let &peers_loff = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::UdpRecvMmsg missing out_peers len_slot".to_string())?;
            // Stack frame (6,192 B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=arena_ptr, [rsp+16]=stride, [rsp+24]=out_lens_ptr, [rsp+32]=out_peers_ptr, [rsp+40]=max_count
            // [rsp+48..1072]=sockaddr_in[64], [rsp+1072..2096]=iovec[64], [rsp+2096..6192]=mmsghdr[64]
            asm.sub_ri32(Reg::Rsp, 6192);
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, fd_r);
            let arena_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, arena_r);
            let stride_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, stride_r);
            let lens_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, lens_r);
            let peers_r = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, peers_r);
            let cnt_r = layout.read_gpr(asm, args[5], Reg::Rcx);
            if cnt_r != Reg::Rcx { asm.mov_rr(Reg::Rcx, cnt_r); }
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);

            let build_lp = asm.new_label();
            let build_done = asm.new_label();
            let recv_lp = asm.new_label();
            let unpack_lp = asm.new_label();
            let unpack_done = asm.new_label();
            let ret_zero = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Fail-closed EINVAL checks
            asm.cmp_ri32(Reg::Rcx, 64);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, lens_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, peers_loff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_zero);

            // max_count > 0: check stride > 0 and overflow-checked stride * max_count <= arena_buf.len
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16); // stride
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mul_r(Reg::Rcx);                    // unsigned RDX:RAX = stride * max_count
            asm.jcc(Cond::O, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, arena_loff);
            asm.cmp_rr(Reg::Rax, Reg::R8);
            asm.jcc(Cond::A, ret_einval);

            // Populate sockaddr_in[i], iovec[i], mmsghdr[i] for i = 0..max_count
            asm.xor_rr32(Reg::R8, Reg::R8);          // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);     // &sockaddr_in[i]
            asm.lea_disp(Reg::R10, Reg::Rsp, 1072);  // &iovec[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096);  // &mmsghdr[i]
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 8);   // arena_ptr + i * stride
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 16);  // stride
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);  // max_count

            asm.bind_label(build_lp);
            asm.cmp_rr(Reg::R8, Reg::Rdx);
            asm.jcc(Cond::Ae, build_done);

            asm.xor_rr32(Reg::Rax, Reg::Rax);

            asm.mov_store64(Reg::R10, 0, Reg::Rdi);  // iov_base
            asm.mov_store64(Reg::R10, 8, Reg::Rsi);  // iov_len = stride
            asm.add_rr(Reg::Rdi, Reg::Rsi);          // arena_ptr += stride

            asm.mov_store64(Reg::R11, 0, Reg::R9);   // msg_name = &sockaddr_in[i]
            asm.mov_ri64(Reg::Rcx, 16);
            asm.mov_store64(Reg::R11, 8, Reg::Rcx);  // msg_namelen = 16
            asm.mov_store64(Reg::R11, 16, Reg::R10); // msg_iov = &iovec[i]
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64(Reg::R11, 24, Reg::Rcx); // msg_iovlen = 1
            asm.mov_store64(Reg::R11, 32, Reg::Rax); // msg_control = 0
            asm.mov_store64(Reg::R11, 40, Reg::Rax); // msg_controllen = 0
            asm.mov_store64(Reg::R11, 48, Reg::Rax); // msg_flags = 0
            asm.mov_store64(Reg::R11, 56, Reg::Rax); // msg_len = 0

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R10, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(build_lp);

            asm.bind_label(build_done);
            asm.bind_label(recv_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);   // fd
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 2096);  // &mmsghdr[0]
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 40);  // vlen = max_count
            asm.mov_ri64(Reg::R10, 0x40);            // MSG_DONTWAIT
            asm.xor_rr32(Reg::R8, Reg::R8);          // timeout = NULL
            asm.mov_ri64(Reg::Rax, 299);             // SYS_recvmmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, recv_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done);                 // <= 0 => return 0 or -errno

            // Unpack n received messages into out_lens[0..n] and out_peers[0..n]
            asm.mov_rr(Reg::Rdi, Reg::Rax);          // rdi = n
            asm.xor_rr32(Reg::R8, Reg::R8);          // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);     // &sockaddr_in[i]
            asm.lea_disp(Reg::R11, Reg::Rsp, 2096);  // &mmsghdr[i]
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 24);  // out_lens.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 32);  // out_peers.ptr

            asm.bind_label(unpack_lp);
            asm.cmp_rr(Reg::R8, Reg::Rdi);
            asm.jcc(Cond::Ae, unpack_done);

            asm.mov_load32(Reg::Rax, Reg::R11, 56);  // mmsghdr[i].msg_len (zero-ext u32 -> u64)
            asm.mov_store_sib(Reg::Rsi, Reg::R8, 8, Reg::Rax, 8); // out_lens[i] = msg_len

            asm.mov_load32(Reg::Rcx, Reg::R9, 4);    // sin_addr (net order)
            asm.bswap32(Reg::Rcx);                   // ip_host
            asm.shift_imm(4, Reg::Rcx, 32, true);    // ip_host << 32
            asm.movzx_load16_disp(Reg::Rax, Reg::R9, 2); // sin_port (zero-ext u16 -> u64)
            asm.rol16_imm8(Reg::Rax, 8);             // port_host
            asm.or_rr(Reg::Rcx, Reg::Rax);
            asm.mov_store_sib(Reg::Rdx, Reg::R8, 8, Reg::Rcx, 8); // out_peers[i]

            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 16);
            asm.add_ri32(Reg::R11, 64);
            asm.jmp(unpack_lp);

            asm.bind_label(unpack_done);
            asm.mov_rr(Reg::Rax, Reg::Rdi);          // return n
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 6192);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpPoll => {
            // args: [fd: i64, timeout_us: u64] -> i64
            // Stack frame (32B, 16B aligned): [rsp+0..16]=timespec, [rsp+16..24]=pollfd{fd:i32, events:i16=1, revents:i16=0}
            let fd_r = layout.read_gpr(asm, args[0], Reg::R8);
            if fd_r != Reg::R8 { asm.mov_rr(Reg::R8, fd_r); }
            let tmo_r = layout.read_gpr(asm, args[1], Reg::Rax);
            if tmo_r != Reg::Rax { asm.mov_rr(Reg::Rax, tmo_r); }

            asm.sub_ri32(Reg::Rsp, 32);
            asm.mov_store32(Reg::Rsp, 16, Reg::R8);  // pollfd.fd
            asm.mov_ri64(Reg::Rcx, 1);               // events=POLLIN(1), revents=0
            asm.mov_store32(Reg::Rsp, 20, Reg::Rcx);

            // timespec { tv_sec = timeout_us / 1_000_000, tv_nsec = (timeout_us % 1_000_000) * 1000 }
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1_000_000);
            asm.div_r(Reg::Rcx, false, true);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

            let poll_lp = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(poll_lp);
            asm.lea_disp(Reg::Rdi, Reg::Rsp, 16); // &pollfd
            asm.mov_ri64(Reg::Rsi, 1);            // nfds = 1
            asm.mov_rr(Reg::Rdx, Reg::Rsp);       // &timespec
            asm.xor_rr32(Reg::R10, Reg::R10);     // sigmask = NULL
            asm.mov_ri64(Reg::R8, 8);             // sigsetsize = 8
            asm.mov_ri64(Reg::Rax, 271);          // SYS_ppoll
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, poll_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done);
            // If kernel reported POLLNVAL (0x20), surface -EBADF (-9)
            asm.movzx_load16_disp(Reg::Rcx, Reg::Rsp, 22);
            asm.and_ri32(Reg::Rcx, 0x20);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, done);
            asm.mov_ri64(Reg::Rax, (-9i64) as u64);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FdClose => {
            // args: [fd: i64] -> i64
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Fork => {
            // args: [] -> i64
            asm.mov_ri64(Reg::Rax, 57); // SYS_fork
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::WaitPid => {
            // args: [pid: i64] -> i64
            // CRITICAL Carbon P0: Linux x86-64 uses SYS_wait4(61) (pid, &status_i32, 0, NULL) with EINTR retry!
            let pid_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_store64(Reg::Rsp, 0, pid_r);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store32(Reg::Rsp, 8, Reg::Rcx);

            let wait_lp = asm.new_label();
            let sig_death = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(wait_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0); // pid
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 8);   // &wstatus
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);      // options = 0
            asm.xor_rr32(Reg::R10, Reg::R10);      // rusage = NULL
            asm.mov_ri64(Reg::Rax, 61);            // SYS_wait4
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wait_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Decode POSIX wait status:
            // if (status & 0x7f) == 0 -> (status >> 8) & 0xff, else -((status & 0x7f) as i64)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.mov_rr(Reg::Rcx, Reg::Rax);
            asm.and_ri32(Reg::Rcx, 0x7F);
            asm.test_rr32(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::Ne, sig_death);
            asm.shift_imm(5, Reg::Rax, 8, false);
            asm.and_ri32(Reg::Rax, 0xFF);
            asm.jmp(done);

            asm.bind_label(sig_death);
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.neg_r(Reg::Rax, true);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::RealtimeSec => {
            // SYS_clock_gettime(CLOCK_REALTIME=0, rsp) -> tv_sec
            asm.sub_ri32(Reg::Rsp, 16);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi); // CLOCK_REALTIME = 0
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 228);      // SYS_clock_gettime
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::GetRandom => {
            // args: [dst: MutSlice<u8>, len: u64] -> i64
            let &dloff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::GetRandom missing dst len_slot".to_string())?;
            // Stack frame (32B): [rsp+0]=ptr, [rsp+8]=len, [rsp+16]=filled
            asm.sub_ri32(Reg::Rsp, 32);
            let ptr_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, ptr_r);
            let len_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, len_r);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rcx);

            let ret_einval = asm.new_label();
            let lp = asm.new_label();
            let ret_ok = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R8, Reg::Rbp, dloff);
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);

            asm.bind_label(lp);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16); // filled
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);   // len
            asm.cmp_rr(Reg::R10, Reg::R9);
            asm.jcc(Cond::Ae, ret_ok);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.add_rr(Reg::Rdi, Reg::R10);
            asm.mov_rr(Reg::Rsi, Reg::R9);
            asm.sub_rr(Reg::Rsi, Reg::R10);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx); // flags = 0
            asm.mov_ri64(Reg::Rax, 318);      // SYS_getrandom
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.jcc(Cond::E, ret_ok);
            asm.mov_load64(Reg::R10, Reg::Rsp, 16);
            asm.add_rr(Reg::R10, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::R10);
            asm.jmp(lp);

            asm.bind_label(ret_ok);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpListen => {
            // args: [ip: Slice<u8>, port: u32, backlog: u32, reuseport: bool] -> i64
            let &ip_loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::TcpListen missing ip len_slot".to_string())?;
            // Stack frame (96B, 16B aligned):
            // [rsp+0]=ip_ptr, [rsp+8]=ip_len, [rsp+16]=port, [rsp+24]=backlog, [rsp+32]=reuseport,
            // [rsp+40]=fd, [rsp+48]=optval/errno, [rsp+56..84]=sockaddr_in/sockaddr_in6 (28B)
            asm.sub_ri32(Reg::Rsp, 96);
            let ip_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, ip_r);
            asm.mov_load64(Reg::Rax, Reg::Rbp, ip_loff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let port_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, port_r);
            let bl_r = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, bl_r);
            let rp_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, rp_r);

            let is_v6 = asm.new_label();
            let got_fam = asm.new_label();
            let skip_rp = asm.new_label();
            let bind_v6 = asm.new_label();
            let do_bind = asm.new_label();
            let close_err = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Validate port <= 65535 and ip_len ∈ {4, 16}
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.cmp_ri32(Reg::Rax, 65535);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::R8, 4);
            asm.mov_ri64(Reg::Rdi, 2); // AF_INET
            asm.jcc(Cond::E, got_fam);
            asm.cmp_ri32(Reg::R8, 16);
            asm.jcc(Cond::Ne, ret_einval);
            asm.bind_label(is_v6);
            asm.mov_ri64(Reg::Rdi, 10); // AF_INET6

            asm.bind_label(got_fam);
            // SYS_socket(family, SOCK_STREAM|SOCK_NONBLOCK|SOCK_CLOEXEC = 0x80801, 0)
            asm.mov_ri64(Reg::Rsi, 0x80801);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41); // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax); // fd

            // SO_REUSEADDR = 1
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 48, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.mov_ri64(Reg::Rsi, 1); // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 2); // SO_REUSEADDR
            asm.lea_disp(Reg::R10, Reg::Rsp, 48);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();

            // TCP_NODELAY = 1
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.mov_ri64(Reg::Rsi, 6); // IPPROTO_TCP
            asm.mov_ri64(Reg::Rdx, 1); // TCP_NODELAY
            asm.lea_disp(Reg::R10, Reg::Rsp, 48);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();

            // Optional SO_REUSEPORT = 1
            asm.mov_load64(Reg::Rax, Reg::Rsp, 32);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_rp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 15); // SO_REUSEPORT
            asm.lea_disp(Reg::R10, Reg::Rsp, 48);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);
            asm.bind_label(skip_rp);

            // Zero 32 bytes at [rsp+56..88]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 64, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 72, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);

            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::R8, 16);
            asm.jcc(Cond::E, bind_v6);

            // IPv4 sockaddr_in (16B) at [rsp+56]
            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 56, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 58, Reg::Rax);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store32(Reg::Rsp, 60, Reg::Rax);
            asm.mov_ri64(Reg::Rdx, 16);
            asm.jmp(do_bind);

            // IPv6 sockaddr_in6 (28B) at [rsp+56]
            asm.bind_label(bind_v6);
            asm.mov_ri64(Reg::Rax, 10);
            asm.mov_store16_disp(Reg::Rsp, 56, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 58, Reg::Rax);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store64(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 8);
            asm.mov_store64(Reg::Rsp, 72, Reg::Rax);
            asm.mov_ri64(Reg::Rdx, 28);

            asm.bind_label(do_bind);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rax, 49); // SYS_bind
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);

            // SYS_listen(fd, backlog)
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 50); // SYS_listen
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);

            asm.mov_load64(Reg::Rax, Reg::Rsp, 40); // return fd
            asm.jmp(done);

            asm.bind_label(close_err);
            asm.mov_store64(Reg::Rsp, 48, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 40);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 96);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpAccept => {
            // args: [listen_fd: i64, out_peer: MutSlice<u8>] -> i64
            let &p_loff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpAccept missing out_peer len_slot".to_string())?;
            // Stack frame (80B, 16B aligned):
            // [rsp+0]=lfd, [rsp+8]=peer_ptr, [rsp+16]=peer_len, [rsp+24]=new_fd,
            // [rsp+32..60]=sockaddr_in6 (28B), [rsp+64]=addrlen (28), [rsp+68]=optval(1)
            asm.sub_ri32(Reg::Rsp, 80);
            let lfd_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, lfd_r);
            let ptr_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, ptr_r);
            asm.mov_load64(Reg::Rax, Reg::Rbp, p_loff);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

            let acc_lp = asm.new_label();
            let check_v6 = asm.new_label();
            let done_peer = asm.new_label();
            let done = asm.new_label();

            asm.bind_label(acc_lp);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 48, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 28);
            asm.mov_store32(Reg::Rsp, 64, Reg::Rax);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R10, 0x80800); // SOCK_NONBLOCK | SOCK_CLOEXEC
            asm.mov_ri64(Reg::Rax, 288);     // SYS_accept4
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, acc_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // new_fd

            // TCP_NODELAY = 1 (best-effort)
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store32(Reg::Rsp, 68, Reg::Rcx);
            asm.mov_rr(Reg::Rdi, Reg::Rax);
            asm.mov_ri64(Reg::Rsi, 6);
            asm.mov_ri64(Reg::Rdx, 1);
            asm.lea_disp(Reg::R10, Reg::Rsp, 68);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();

            // Write out_peer if peer_len >= 20
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.cmp_ri32(Reg::Rcx, 20);
            asm.jcc(Cond::B, done_peer);
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 0, Reg::Rax);
            asm.mov_store64(Reg::R8, 8, Reg::Rax);
            asm.mov_store32(Reg::R8, 16, Reg::Rax);
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsp, 34); // port (network order)
            asm.mov_store16_disp(Reg::R8, 2, Reg::Rax);
            asm.movzx_load16_disp(Reg::Rcx, Reg::Rsp, 32); // sa_family
            asm.cmp_ri32(Reg::Rcx, 2);
            asm.jcc(Cond::Ne, check_v6);
            asm.mov_ri64(Reg::Rax, 4);
            asm.mov_store8_disp(Reg::R8, 0, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 36);
            asm.mov_store32(Reg::R8, 4, Reg::Rax);
            asm.jmp(done_peer);

            asm.bind_label(check_v6);
            asm.cmp_ri32(Reg::Rcx, 10);
            asm.jcc(Cond::Ne, done_peer);
            asm.mov_ri64(Reg::Rax, 6);
            asm.mov_store8_disp(Reg::R8, 0, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 40);
            asm.mov_store64(Reg::R8, 4, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
            asm.mov_store64(Reg::R8, 12, Reg::Rax);

            asm.bind_label(done_peer);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 80);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpConnect => {
            // args: [ip: Slice<u8>, port: u32, bind_ip: Slice<u8>, bind_port: u32, flags: u32] -> i64
            let &ip_loff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::TcpConnect missing ip len_slot".to_string())?;
            let &bip_loff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::TcpConnect missing bind_ip len_slot".to_string())?;
            // Stack frame (128B, 16B aligned):
            // [rsp+0]=ip_ptr, [rsp+8]=ip_len, [rsp+16]=port, [rsp+24]=bip_ptr, [rsp+32]=bip_len,
            // [rsp+40]=bport, [rsp+48]=flags, [rsp+56]=fd, [rsp+64]=optval/errno,
            // [rsp+72..100]=sockaddr (28B)
            asm.sub_ri32(Reg::Rsp, 128);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            asm.mov_load64(Reg::Rax, Reg::Rbp, ip_loff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r2);
            asm.mov_load64(Reg::Rax, Reg::Rbp, bip_loff);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            let r3 = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, r3);
            let r4 = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 48, r4);

            let got_fam = asm.new_label();
            let chk_bip_ok = asm.new_label();
            let skip_bbr = asm.new_label();
            let skip_sbuf = asm.new_label();
            let skip_qack = asm.new_label();
            let skip_bind = asm.new_label();
            let bind_v6 = asm.new_label();
            let bind_v6_ip = asm.new_label();
            let bind_v4_ip = asm.new_label();
            let do_bind = asm.new_label();
            let conn_v6 = asm.new_label();
            let do_conn = asm.new_label();
            let conn_ok = asm.new_label();
            let close_err = asm.new_label();
            let ret_einval = asm.new_label();
            let done = asm.new_label();

            // Validate port in 1..=65535, bind_port <= 65535, ip_len in {4, 16}, bip_len in {0, ip_len}
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::Rax, 65535);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 40);
            asm.cmp_ri32(Reg::Rax, 65535);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);  // ip_len
            asm.mov_load64(Reg::R9, Reg::Rsp, 32); // bip_len
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, chk_bip_ok);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::Ne, ret_einval);
            asm.bind_label(chk_bip_ok);
            asm.cmp_ri32(Reg::R8, 4);
            asm.mov_ri64(Reg::Rdi, 2); // AF_INET
            asm.jcc(Cond::E, got_fam);
            asm.cmp_ri32(Reg::R8, 16);
            asm.jcc(Cond::Ne, ret_einval);
            asm.mov_ri64(Reg::Rdi, 10); // AF_INET6

            asm.bind_label(got_fam);
            asm.mov_ri64(Reg::Rsi, 0x80801); // SOCK_STREAM|SOCK_NONBLOCK|SOCK_CLOEXEC
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41);      // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rax); // fd

            // TCP_NODELAY=1 and SO_KEEPALIVE=1
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 6); // IPPROTO_TCP
            asm.mov_ri64(Reg::Rdx, 1); // TCP_NODELAY
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 1); // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 9); // SO_KEEPALIVE
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();

            // Flag bit 0: TCP_CONGESTION = "bbr\0" (best-effort)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 48);
            asm.and_ri32(Reg::Rax, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_bbr);
            asm.mov_ri64(Reg::Rax, 0x0072_6262); // "bbr\0"
            asm.mov_store32(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 6);  // IPPROTO_TCP
            asm.mov_ri64(Reg::Rdx, 13); // TCP_CONGESTION
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();
            asm.bind_label(skip_bbr);

            // Flag bit 1: 2 MiB SO_SNDBUF / SO_RCVBUF (best-effort)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 48);
            asm.and_ri32(Reg::Rax, 2);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_sbuf);
            asm.mov_ri64(Reg::Rax, 2_097_152);
            asm.mov_store32(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 1);
            asm.mov_ri64(Reg::Rdx, 7); // SO_SNDBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 1);
            asm.mov_ri64(Reg::Rdx, 8); // SO_RCVBUF
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();
            asm.bind_label(skip_sbuf);

            // Flag bit 2: TCP_QUICKACK = 1 (best-effort)
            asm.mov_load32(Reg::Rax, Reg::Rsp, 48);
            asm.and_ri32(Reg::Rax, 4);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, skip_qack);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rsi, 6);
            asm.mov_ri64(Reg::Rdx, 12); // TCP_QUICKACK
            asm.lea_disp(Reg::R10, Reg::Rsp, 64);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);
            asm.syscall();
            asm.bind_label(skip_qack);

            // Optional source bind if bip_len > 0 || bind_port > 0
            asm.mov_load64(Reg::R8, Reg::Rsp, 32); // bip_len
            asm.mov_load32(Reg::R9, Reg::Rsp, 40); // bind_port
            asm.or_rr(Reg::R8, Reg::R9);
            asm.test_rr(Reg::R8, Reg::R8);
            asm.jcc(Cond::E, skip_bind);

            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 72, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 88, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 96, Reg::Rax);

            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::R8, 16);
            asm.jcc(Cond::E, bind_v6);

            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 72, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 40);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 74, Reg::Rax);
            asm.mov_load64(Reg::R9, Reg::Rsp, 32);
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, bind_v4_ip);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
            asm.mov_load32(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store32(Reg::Rsp, 76, Reg::Rax);
            asm.bind_label(bind_v4_ip);
            asm.mov_ri64(Reg::Rdx, 16);
            asm.jmp(do_bind);

            asm.bind_label(bind_v6);
            asm.mov_ri64(Reg::Rax, 10);
            asm.mov_store16_disp(Reg::Rsp, 72, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 40);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 74, Reg::Rax);
            asm.mov_load64(Reg::R9, Reg::Rsp, 32);
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, bind_v6_ip);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 8);
            asm.mov_store64(Reg::Rsp, 88, Reg::Rax);
            asm.bind_label(bind_v6_ip);
            asm.mov_ri64(Reg::Rdx, 28);

            asm.bind_label(do_bind);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 72);
            asm.mov_ri64(Reg::Rax, 49); // SYS_bind
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);
            asm.bind_label(skip_bind);

            // Build destination sockaddr at [rsp+72..100]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 72, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 88, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 96, Reg::Rax);

            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::R8, 16);
            asm.jcc(Cond::E, conn_v6);

            asm.mov_ri64(Reg::Rax, 2);
            asm.mov_store16_disp(Reg::Rsp, 72, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 74, Reg::Rax);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store32(Reg::Rsp, 76, Reg::Rax);
            asm.mov_ri64(Reg::Rdx, 16);
            asm.jmp(do_conn);

            asm.bind_label(conn_v6);
            asm.mov_ri64(Reg::Rax, 10);
            asm.mov_store16_disp(Reg::Rsp, 72, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 16);
            asm.rol16_imm8(Reg::Rax, 8);
            asm.mov_store16_disp(Reg::Rsp, 74, Reg::Rax);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 0);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rcx, 8);
            asm.mov_store64(Reg::Rsp, 88, Reg::Rax);
            asm.mov_ri64(Reg::Rdx, 28);

            asm.bind_label(do_conn);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 72);
            asm.mov_ri64(Reg::Rax, 42); // SYS_connect
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ge, conn_ok);
            asm.cmp_ri32(Reg::Rax, -115); // -EINPROGRESS
            asm.jcc(Cond::E, conn_ok);
            asm.jmp(close_err);

            asm.bind_label(conn_ok);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 56);
            asm.jmp(done);

            asm.bind_label(close_err);
            asm.mov_store64(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 56);
            asm.mov_ri64(Reg::Rax, 3);
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 64);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 128);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpBindDevice => {
            // args: [fd: i64, iface: Slice<u8>] -> i64
            let &iloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpBindDevice missing iface len_slot".to_string())?;
            // Stack frame (64B): [rsp+0]=fd, [rsp+8]=ptr, [rsp+16]=len, [rsp+24..56]=cstr (32B)
            asm.sub_ri32(Reg::Rsp, 64);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            asm.mov_load64(Reg::Rax, Reg::Rbp, iloff);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

            let ret_einval = asm.new_label();
            let cp = asm.new_label();
            let cp_done = asm.new_label();
            let done = asm.new_label();

            asm.cmp_ri32(Reg::Rax, 32);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.lea_disp(Reg::R9, Reg::Rsp, 24);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.bind_label(cp);
            asm.cmp_rr(Reg::Rcx, Reg::Rax);
            asm.jcc(Cond::Ae, cp_done);
            asm.mov_load_sib(Reg::Rdx, Reg::R8, Reg::Rcx, 1, 1);
            asm.mov_store_sib(Reg::R9, Reg::Rcx, 1, Reg::Rdx, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(cp);
            asm.bind_label(cp_done);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_store_sib(Reg::R9, Reg::Rax, 1, Reg::Rdx, 1);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 25); // SO_BINDTODEVICE
            asm.lea_disp(Reg::R10, Reg::Rsp, 24);
            asm.mov_load64(Reg::R8, Reg::Rsp, 16);
            asm.add_ri32(Reg::R8, 1);   // include NUL
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpLocalPort => {
            // args: [fd: i64] -> i64 (works for BOTH AF_INET & AF_INET6: port is at offset 2!)
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.sub_ri32(Reg::Rsp, 48);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 28);
            asm.mov_store32(Reg::Rsp, 32, Reg::Rax);

            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rax, 51); // SYS_getsockname
            asm.syscall();

            let done = asm.new_label();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.movzx_load16_disp(Reg::Rax, Reg::Rsp, 2);
            asm.rol16_imm8(Reg::Rax, 8);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpGetError => {
            // args: [fd: i64] -> i64 (returns SO_ERROR >= 0, or -errno if getsockopt fails)
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.sub_ri32(Reg::Rsp, 16);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store32(Reg::Rsp, 0, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 4);
            asm.mov_store32(Reg::Rsp, 4, Reg::Rax);

            asm.mov_ri64(Reg::Rsi, 1);  // SOL_SOCKET
            asm.mov_ri64(Reg::Rdx, 4);  // SO_ERROR
            asm.mov_rr(Reg::R10, Reg::Rsp);
            asm.lea_disp(Reg::R8, Reg::Rsp, 4);
            asm.mov_ri64(Reg::Rax, 55); // SYS_getsockopt
            asm.syscall();

            let done = asm.new_label();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 0);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpRead => {
            // args: [fd: i64, dst: MutSlice<u8>, off: u64, len: u64] -> i64
            let &dloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpRead missing dst len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 32);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r2);
            let r3 = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r3);

            let ret_einval = asm.new_label();
            let rd_lp = asm.new_label();
            let done = asm.new_label();

            // Wrap-safe bounds: off <= dst_len && dst_len - off >= len
            asm.mov_load64(Reg::R8, Reg::Rbp, dloff);
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(rd_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_rr(Reg::Rsi, Reg::Rcx);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.xor_rr32(Reg::Rax, Reg::Rax); // SYS_read = 0
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, rd_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpWrite => {
            // args: [fd: i64, src: Slice<u8>, off: u64, len: u64] -> i64
            // Uses SYS_sendto(44) with MSG_NOSIGNAL|MSG_DONTWAIT (0x4040) — NEVER triggers SIGPIPE!
            let &sloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpWrite missing src len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 32);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r2);
            let r3 = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r3);

            let ret_einval = asm.new_label();
            let wr_lp = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R8, Reg::Rbp, sloff);
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(wr_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_rr(Reg::Rsi, Reg::Rcx);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_ri64(Reg::R10, 0x4040); // MSG_NOSIGNAL | MSG_DONTWAIT
            asm.xor_rr32(Reg::R8, Reg::R8);
            asm.xor_rr32(Reg::R9, Reg::R9);
            asm.mov_ri64(Reg::Rax, 44);     // SYS_sendto
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wr_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpWritev2 => {
            // args: [fd, b1, o1, l1, b2, o2, l2] -> i64
            // Zero-copy 2-iovec SYS_sendmsg(46) with MSG_NOSIGNAL|MSG_DONTWAIT (0x4040)
            let &l1off = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpWritev2 missing b1 len_slot".to_string())?;
            let &l2off = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::TcpWritev2 missing b2 len_slot".to_string())?;
            // Stack frame (160B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=b1_ptr, [rsp+16]=o1, [rsp+24]=l1, [rsp+32]=b2_ptr, [rsp+40]=o2, [rsp+48]=l2
            // [rsp+64..96]=iov[2], [rsp+96..152]=msghdr(56B)
            asm.sub_ri32(Reg::Rsp, 160);
            for (i, &arg) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, arg, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }

            let ret_einval = asm.new_label();
            let send_lp = asm.new_label();
            let done = asm.new_label();

            // Bounds check b1
            asm.mov_load64(Reg::R8, Reg::Rbp, l1off);
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            // Bounds check b2
            asm.mov_load64(Reg::R8, Reg::Rbp, l2off);
            asm.mov_load64(Reg::R9, Reg::Rsp, 40);
            asm.mov_load64(Reg::R10, Reg::Rsp, 48);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            // Populate iov[0] and iov[1]
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_rr(Reg::Rax, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 64, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.mov_store64(Reg::Rsp, 72, Reg::Rax);

            asm.mov_load64(Reg::Rax, Reg::Rsp, 32);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 40);
            asm.add_rr(Reg::Rax, Reg::Rcx);
            asm.mov_store64(Reg::Rsp, 80, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 48);
            asm.mov_store64(Reg::Rsp, 88, Reg::Rax);

            // Populate msghdr at [rsp+96..152]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 96, Reg::Rax);  // msg_name = NULL
            asm.mov_store64(Reg::Rsp, 104, Reg::Rax); // msg_namelen = 0
            asm.lea_disp(Reg::Rcx, Reg::Rsp, 64);
            asm.mov_store64(Reg::Rsp, 112, Reg::Rcx); // msg_iov = &iov[0]
            asm.mov_ri64(Reg::Rcx, 2);
            asm.mov_store64(Reg::Rsp, 120, Reg::Rcx); // msg_iovlen = 2
            asm.mov_store64(Reg::Rsp, 128, Reg::Rax); // msg_control = NULL
            asm.mov_store64(Reg::Rsp, 136, Reg::Rax); // msg_controllen = 0
            asm.mov_store64(Reg::Rsp, 144, Reg::Rax); // msg_flags = 0

            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 96);
            asm.mov_ri64(Reg::Rdx, 0x4040); // MSG_NOSIGNAL | MSG_DONTWAIT
            asm.mov_ri64(Reg::Rax, 46);     // SYS_sendmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 160);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpShutdownWr => {
            // args: [fd: i64] -> i64
            let fd_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if fd_r != Reg::Rdi { asm.mov_rr(Reg::Rdi, fd_r); }
            asm.mov_ri64(Reg::Rsi, 1);  // SHUT_WR
            asm.mov_ri64(Reg::Rax, 48); // SYS_shutdown
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TcpInfo => {
            // args: [fd: i64, out_u64: MutSlice<u64>] -> i64
            // Exact Linux x86-64 <linux/tcp.h> offsets (sizeof=248):
            // rtt@68(u32), rttvar@72(u32), snd_cwnd@80(u32), total_retrans@100(u32), min_rtt@148(u32), delivery_rate@160(u64)
            let &oloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::TcpInfo missing out_u64 len_slot".to_string())?;
            // Stack frame (288B, 16B aligned):
            // [rsp+0]=fd, [rsp+8]=out_ptr, [rsp+16]=optlen(248), [rsp+32..280]=struct tcp_info(248B)
            asm.sub_ri32(Reg::Rsp, 288);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);

            let ret_einval = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R8, Reg::Rbp, oloff);
            asm.cmp_ri32(Reg::R8, 6);
            asm.jcc(Cond::B, ret_einval);

            // Zero tcp_info buffer (248B -> 31 qwords)
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            for q in 0..31 {
                asm.mov_store64(Reg::Rsp, 32 + q * 8, Reg::Rax);
            }
            asm.mov_ri64(Reg::Rax, 248);
            asm.mov_store32(Reg::Rsp, 16, Reg::Rax);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_ri64(Reg::Rsi, 6);  // IPPROTO_TCP
            asm.mov_ri64(Reg::Rdx, 11); // TCP_INFO
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.lea_disp(Reg::R8, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 55); // SYS_getsockopt
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 32 + 68);
            asm.mov_store64(Reg::R8, 0, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 32 + 72);
            asm.mov_store64(Reg::R8, 8, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 32 + 80);
            asm.mov_store64(Reg::R8, 16, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 32 + 100);
            asm.mov_store64(Reg::R8, 24, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 32 + 148);
            asm.mov_store64(Reg::R8, 32, Reg::Rax);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 32 + 160);
            asm.mov_store64(Reg::R8, 40, Reg::Rax);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 288);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::EpollCreate => {
            // SYS_epoll_create1(EPOLL_CLOEXEC=0x80000)
            asm.mov_ri64(Reg::Rdi, 0x80000);
            asm.mov_ri64(Reg::Rax, 291);
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::EpollCtl => {
            // args: [epfd: i64, op: u32, fd: i64, events: u32, data: u64] -> i64
            // Stack frame (32B): [rsp+0..12] = struct epoll_event { u32 events @ 0; u64 data @ 4; }
            asm.sub_ri32(Reg::Rsp, 32);
            let ev_r = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store32(Reg::Rsp, 0, ev_r);
            let da_r = layout.read_gpr(asm, args[4], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 4, da_r);
            let ep_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, ep_r);
            let op_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store32(Reg::Rsp, 24, op_r);
            let fd_r = layout.read_gpr(asm, args[2], Reg::Rdx);
            if fd_r != Reg::Rdx { asm.mov_rr(Reg::Rdx, fd_r); }

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 24);
            asm.mov_rr(Reg::R10, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 233); // SYS_epoll_ctl
            asm.syscall();

            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::EpollWait => {
            // args: [epfd: i64, out_events: MutSlice<u32>, out_data: MutSlice<u64>, max_events: u64, timeout_ms: i64] -> i64
            let &eloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::EpollWait missing out_events len_slot".to_string())?;
            let &dloff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::EpollWait missing out_data len_slot".to_string())?;
            // Stack frame (1584B, 16B aligned):
            // [rsp+0]=epfd, [rsp+8]=ev_ptr, [rsp+16]=da_ptr, [rsp+24]=max_ev, [rsp+32]=timeout_ms
            // [rsp+48..1584] = epoll_event[128] (128 * 12 = 1536B)
            asm.sub_ri32(Reg::Rsp, 1584);
            for (i, &arg) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, arg, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }

            let ret_einval = asm.new_label();
            let ret_zero = asm.new_label();
            let wait_lp = asm.new_label();
            let unpack_lp = asm.new_label();
            let unpack_done = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24); // max_events
            asm.cmp_ri32(Reg::Rcx, 128);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, eloff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, dloff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_zero);

            asm.bind_label(wait_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 48);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_load64(Reg::R10, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rax, 232); // SYS_epoll_wait
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, wait_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Le, done);

            asm.mov_rr(Reg::Rdi, Reg::Rax);          // n
            asm.xor_rr32(Reg::R8, Reg::R8);          // i = 0
            asm.lea_disp(Reg::R9, Reg::Rsp, 48);     // &epoll_event[i]
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);   // out_events.ptr
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16);  // out_data.ptr

            asm.bind_label(unpack_lp);
            asm.cmp_rr(Reg::R8, Reg::Rdi);
            asm.jcc(Cond::Ae, unpack_done);
            asm.mov_load32(Reg::Rax, Reg::R9, 0);
            asm.mov_store_sib(Reg::Rsi, Reg::R8, 4, Reg::Rax, 4);
            asm.mov_load64(Reg::Rax, Reg::R9, 4);
            asm.mov_store_sib(Reg::Rdx, Reg::R8, 8, Reg::Rax, 8);
            asm.add_ri32(Reg::R8, 1);
            asm.add_ri32(Reg::R9, 12);
            asm.jmp(unpack_lp);

            asm.bind_label(unpack_done);
            asm.mov_rr(Reg::Rax, Reg::Rdi);
            asm.jmp(done);

            asm.bind_label(ret_zero);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 1584);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Pipe2 => {
            // args: [out_fds: MutSlice<i64>] -> i64
            let &floff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::Pipe2 missing out_fds len_slot".to_string())?;
            // Stack frame (32B): [rsp+0]=out_ptr, [rsp+8]=fds[2] (8B: 2x i32)
            asm.sub_ri32(Reg::Rsp, 32);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);

            let ret_einval = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R8, Reg::Rbp, floff);
            asm.cmp_ri32(Reg::R8, 2);
            asm.jcc(Cond::B, ret_einval);

            asm.lea_disp(Reg::Rdi, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rsi, 0x80800); // O_NONBLOCK | O_CLOEXEC
            asm.mov_ri64(Reg::Rax, 293);     // SYS_pipe2
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Best-effort F_SETPIPE_SZ(1031) = 524288 (512 KiB; fallback 65536 if kernel rejects!)
            asm.mov_load32(Reg::Rdi, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rsi, 1031);
            asm.mov_ri64(Reg::Rdx, 524288);
            asm.mov_ri64(Reg::Rax, 72); // SYS_fcntl
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            let pipe_sz_ok = asm.new_label();
            asm.jcc(Cond::Ge, pipe_sz_ok);
            asm.mov_load32(Reg::Rdi, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rsi, 1031);
            asm.mov_ri64(Reg::Rdx, 65536);
            asm.mov_ri64(Reg::Rax, 72); // SYS_fcntl fallback 64 KiB
            asm.syscall();
            asm.bind_label(pipe_sz_ok);

            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 8);
            asm.movsxd(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 0, Reg::Rax);
            asm.mov_load32(Reg::Rax, Reg::Rsp, 12);
            asm.movsxd(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::R8, 8, Reg::Rax);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Splice => {
            // args: [fd_in: i64, fd_out: i64, len: u64, flags: u32] -> i64
            asm.sub_ri32(Reg::Rsp, 32);
            for (i, &arg) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, arg, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let sp_lp = asm.new_label();
            asm.bind_label(sp_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);  // fd_in
            asm.xor_rr32(Reg::Rsi, Reg::Rsi);       // off_in = NULL
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);  // fd_out
            asm.xor_rr32(Reg::R10, Reg::R10);       // off_out = NULL
            asm.mov_load64(Reg::R8, Reg::Rsp, 16);  // len
            asm.mov_load32(Reg::R9, Reg::Rsp, 24);  // flags
            asm.mov_ri64(Reg::Rax, 275);            // SYS_splice
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, sp_lp);

            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Kill => {
            // args: [pid: i64, sig: i64] -> i64
            asm.sub_ri32(Reg::Rsp, 16);
            let p_r = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, p_r);
            let s_r = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, s_r);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rax, 62); // SYS_kill
            asm.syscall();
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::PinCpu => {
            // args: [cpu_id: u32] -> i64 (Linux SYS_sched_setaffinity = 203, 128B cpu_set_t = 1024 CPUs)
            asm.sub_ri32(Reg::Rsp, 144);
            let c_r = layout.read_gpr(asm, args[0], Reg::Rax);
            if c_r != Reg::Rax { asm.mov_rr32(Reg::Rax, c_r); } else { asm.mov_rr32(Reg::Rax, Reg::Rax); }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.cmp_ri32(Reg::Rax, 1024);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_store64(Reg::Rsp, 128, Reg::Rax);

            // Zero 128-byte cpu_set_t mask [rsp+0..128]
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            for q in 0..16i32 {
                asm.mov_store64(Reg::Rsp, q * 8, Reg::Rdx);
            }
            // Set bit (cpu_id & 63) in qword (cpu_id >> 6)
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 128);
            asm.mov_rr(Reg::R8, Reg::Rcx);
            asm.shift_imm(5, Reg::R8, 6, true); // qword_idx = cpu_id >> 6
            asm.and_ri32(Reg::Rcx, 63);
            asm.mov_ri64(Reg::Rdx, 1);
            asm.shift_cl(4, Reg::Rdx, true);    // rdx = 1u64 << (cpu_id & 63)
            asm.mov_store_sib(Reg::Rsp, Reg::R8, 8, Reg::Rdx, 8);

            // SYS_sched_setaffinity(pid=0, cpusetsize=128, mask=rsp)
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rsi, 128);
            asm.mov_rr(Reg::Rdx, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, 203);
            asm.syscall();
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);

            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 144);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FutexWait => {
            // args: [buf: Slice<u32>, idx: u64, expected: u32, timeout_ms: u64] -> i64
            // Linux SYS_futex = 202 (uaddr=rdi, FUTEX_WAIT_PRIVATE=128=rsi, val=rdx, timeout=r10)
            asm.sub_ri32(Reg::Rsp, 48);
            let br = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, br);
            let loff = *layout.len_slot.get(&args[0]).ok_or("FutexWait missing len_slot")?;
            asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let ir = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, ir);
            let er = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, er);
            let tr = layout.read_gpr(asm, args[3], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, tr);

            let ret_einval = asm.new_label();
            let no_timeout = asm.new_label();
            let do_sys = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R9, Reg::Rsp, 16); // idx
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);  // len
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.shift_imm(4, Reg::R9, 2, true);
            asm.add_rr(Reg::Rdi, Reg::R9); // uaddr = buf.ptr + idx*4
            asm.mov_ri64(Reg::Rsi, 128);   // FUTEX_WAIT_PRIVATE
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 32); // timeout_ms (0 => infinite NULL)
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, no_timeout);
            // timespec at [rsp+32]: tv_sec = ms / 1000, tv_nsec = (ms % 1000) * 1_000_000
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rcx, 1000);
            asm.div_r(Reg::Rcx, false, true); // rax = sec, rdx = rem_ms
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.imul_rri32(Reg::Rdx, Reg::Rdx, 1_000_000, true);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rdx);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 24);
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.jmp(do_sys);
            asm.bind_label(no_timeout);
            asm.xor_rr32(Reg::R10, Reg::R10);
            asm.bind_label(do_sys);
            asm.mov_ri64(Reg::Rax, 202); // SYS_futex
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FutexWake => {
            // args: [buf: Slice<u32>, idx: u64, max_wake: u32] -> i64
            asm.sub_ri32(Reg::Rsp, 32);
            let br = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, br);
            let loff = *layout.len_slot.get(&args[0]).ok_or("FutexWake missing len_slot")?;
            asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let ir = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, ir);
            let mr = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, mr);
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.shift_imm(4, Reg::R9, 2, true);
            asm.add_rr(Reg::Rdi, Reg::R9);
            asm.mov_ri64(Reg::Rsi, 129); // FUTEX_WAKE_PRIVATE
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 202); // SYS_futex
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ThreadClone => {
            // args: [stack: MutSlice<u8>, tid_slot: MutSlice<u32>] -> i64
            // Linux SYS_clone = 56: flags = CLONE_VM|CLONE_FS|CLONE_FILES|CLONE_SIGHAND|CLONE_THREAD|CLONE_CHILD_CLEARTID (0x00210f00)
            // Issues #60 & #61: copy caller's frame `[rbp - frame_size .. rbp)` into top of `stack`
            // (`child_rbp = ((stack.ptr + stack.len) & !15) - 16`, `child_rsp = child_rbp - frame_size`),
            // pass `child_rsp` to SYS_clone, and on the child branch switch `rbp = rsp + frame_size` while
            // skipping the parent's `add rsp, 32` so child locals never race with parent AND child `rsp`
            // stays strictly inside `stack`!
            let frame_sz = layout.frame_size;
            let frame_qwords = (frame_sz as u64) / 8;
            let min_stack = (frame_sz + 2048).max(4096);

            asm.sub_ri32(Reg::Rsp, 32);
            let sr = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, sr);
            let sloff = *layout.len_slot.get(&args[0]).ok_or("ThreadClone missing stack len_slot")?;
            asm.mov_load64(Reg::Rax, Reg::Rbp, sloff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let tr = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, tr);
            let tloff = *layout.len_slot.get(&args[1]).ok_or("ThreadClone missing tid len_slot")?;
            asm.mov_load64(Reg::Rax, Reg::Rbp, tloff);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);

            let ret_einval = asm.new_label();
            let copy_loop = asm.new_label();
            let parent_done = asm.new_label();
            let after_cleanup = asm.new_label();
            asm.mov_load64(Reg::R8, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::R8, min_stack);
            asm.jcc(Cond::B, ret_einval);
            asm.mov_load64(Reg::R9, Reg::Rsp, 24);
            asm.cmp_ri32(Reg::R9, 1);
            asm.jcc(Cond::B, ret_einval);

            // child_rbp = ((stack.ptr + stack.len) & !15) - 16
            // child_rsp = child_rbp - frame_sz (16B aligned, strictly inside `stack`)
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.add_rr(Reg::Rdi, Reg::R8);
            asm.alu_ri_w(4, Reg::Rdi, -16, true);
            asm.sub_ri32(Reg::Rdi, 16 + frame_sz);
            asm.mov_store64(Reg::Rsp, 0, Reg::Rdi); // save child_rsp

            // Copy caller frame `[rbp - frame_sz .. rbp)` -> `[child_rsp .. child_rbp)`
            asm.lea_disp(Reg::Rsi, Reg::Rbp, -frame_sz);
            asm.mov_ri64(Reg::Rcx, frame_qwords);
            asm.bind_label(copy_loop);
            asm.mov_load64(Reg::R9, Reg::Rsi, 0);
            asm.mov_store64(Reg::Rdi, 0, Reg::R9);
            asm.add_ri32(Reg::Rsi, 8);
            asm.add_ri32(Reg::Rdi, 8);
            asm.dec_r64(Reg::Rcx);
            asm.jcc(Cond::Ne, copy_loop);

            asm.mov_ri64(Reg::Rdi, 0x0021_0F00); // CLONE_VM|FS|FILES|SIGHAND|THREAD|CHILD_CLEARTID
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 0); // child_rsp
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);    // parent_tidptr = NULL
            asm.mov_load64(Reg::R10, Reg::Rsp, 16); // child_tidptr = tid_slot.ptr
            asm.xor_rr32(Reg::R8, Reg::R8);      // tls = 0
            asm.mov_ri64(Reg::Rax, 56);          // SYS_clone
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, parent_done);

            // Child (`rax == 0`): point `rbp` at private frame copy and skip parent `add rsp, 32`!
            asm.lea_disp(Reg::Rbp, Reg::Rsp, frame_sz);
            asm.jmp(after_cleanup);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(parent_done);
            asm.add_ri32(Reg::Rsp, 32);
            asm.bind_label(after_cleanup);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::ThreadExit => {
            // args: [code: i32] -> void (Linux SYS_exit = 60, terminates ONLY current thread!)
            let cr = layout.read_gpr(asm, args[0], Reg::Rdi);
            if cr != Reg::Rdi { asm.mov_rr32(Reg::Rdi, cr); }
            asm.mov_ri64(Reg::Rax, 60); // SYS_exit
            asm.syscall();
        }
        OsOp::RtSigprocmask => {
            // args: [how: u32, sig_mask: u64, out_old_mask: MutSlice<u64>] -> i64
            let &oloff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::RtSigprocmask missing out_old_mask len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 48);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r2);
            asm.mov_load64(Reg::Rax, Reg::Rbp, oloff);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);

            asm.mov_load32(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 8);
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 32);
            asm.mov_ri64(Reg::R10, 8); // sizeof(sigset_t) = 8 on x86-64
            asm.mov_ri64(Reg::Rax, 14); // SYS_rt_sigprocmask
            asm.syscall();
            let done = asm.new_label();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, done);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
            asm.cmp_ri32(Reg::Rcx, 1);
            asm.jcc(Cond::B, done);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16);
            asm.mov_load64(Reg::R8, Reg::Rsp, 32);
            asm.mov_store64(Reg::Rdx, 0, Reg::R8);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Signalfd => {
            // args: [fd: i64, sig_mask: u64, flags: u32] -> i64
            asm.sub_ri32(Reg::Rsp, 32);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r2);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rdx, 8);
            asm.mov_load32(Reg::R10, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 289); // SYS_signalfd4
            asm.syscall();
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Eventfd => {
            // args: [initval: u32, flags: u32] -> i64
            let r0 = layout.read_gpr(asm, args[0], Reg::R8);
            if r0 != Reg::R8 { asm.mov_rr(Reg::R8, r0); }
            let r1 = layout.read_gpr(asm, args[1], Reg::R9);
            if r1 != Reg::R9 { asm.mov_rr(Reg::R9, r1); }
            asm.mov_rr32(Reg::Rdi, Reg::R8);
            asm.mov_rr32(Reg::Rsi, Reg::R9);
            asm.mov_ri64(Reg::Rax, 290); // SYS_eventfd2
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TimerfdCreate => {
            // args: [clockid: u32, flags: u32] -> i64
            let r0 = layout.read_gpr(asm, args[0], Reg::R8);
            if r0 != Reg::R8 { asm.mov_rr(Reg::R8, r0); }
            let r1 = layout.read_gpr(asm, args[1], Reg::R9);
            if r1 != Reg::R9 { asm.mov_rr(Reg::R9, r1); }
            asm.mov_rr32(Reg::Rdi, Reg::R8);
            asm.mov_rr32(Reg::Rsi, Reg::R9);
            asm.mov_ri64(Reg::Rax, 283); // SYS_timerfd_create
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::TimerfdSettime => {
            // args: [fd: i64, flags: u32, initial_ns: u64, interval_ns: u64] -> i64
            // Stack (64B): [0]=fd, [8]=flags, [16]=init_ns, [24]=intv_ns, [32..64]=itimerspec
            asm.sub_ri32(Reg::Rsp, 64);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            asm.mov_ri64(Reg::Rcx, 1_000_000_000);
            // it_interval = interval_ns / 1e9, % 1e9
            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.div_r(Reg::Rcx, false, true);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rdx);
            // it_value = initial_ns / 1e9, % 1e9
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.div_r(Reg::Rcx, false, true);
            asm.mov_store64(Reg::Rsp, 48, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 56, Reg::Rdx);

            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 8);
            asm.lea_disp(Reg::Rdx, Reg::Rsp, 32);
            asm.xor_rr32(Reg::R10, Reg::R10);
            asm.mov_ri64(Reg::Rax, 286); // SYS_timerfd_settime
            asm.syscall();
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Setsockopt => {
            // args: [fd: i64, level: i32, optname: i32, optval: Slice<u8>, optlen: u32] -> i64
            let &vloff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::Setsockopt missing optval len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 48);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load32(Reg::R8, Reg::Rsp, 32); // optlen
            asm.mov_load64(Reg::R9, Reg::Rbp, vloff);
            asm.cmp_rr(Reg::R8, Reg::R9);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 8);
            asm.movsxd(Reg::Rsi, Reg::Rsi);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 16);
            asm.movsxd(Reg::Rdx, Reg::Rdx);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 54); // SYS_setsockopt
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Getsockopt => {
            // args: [fd: i64, level: i32, optname: i32, out_val: MutSlice<u8>, out_len: MutSlice<u32>] -> i64
            let &vloff = layout.len_slot.get(&args[3])
                .ok_or_else(|| "OsCall::Getsockopt missing out_val len_slot".to_string())?;
            let &lloff = layout.len_slot.get(&args[4])
                .ok_or_else(|| "OsCall::Getsockopt missing out_len len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 64);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R9, Reg::Rbp, lloff);
            asm.cmp_ri32(Reg::R9, 1);
            asm.jcc(Cond::B, ret_einval);
            asm.mov_load64(Reg::Rax, Reg::Rbp, vloff);
            asm.mov_ri64(Reg::Rcx, 0x7FFF_FFFF);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            let len_ok = asm.new_label();
            asm.jcc(Cond::Be, len_ok);
            asm.mov_rr(Reg::Rax, Reg::Rcx);
            asm.bind_label(len_ok);
            asm.mov_store32(Reg::Rsp, 48, Reg::Rax); // socklen_t
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 8);
            asm.movsxd(Reg::Rsi, Reg::Rsi);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 16);
            asm.movsxd(Reg::Rdx, Reg::Rdx);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.lea_disp(Reg::R8, Reg::Rsp, 48);
            asm.mov_ri64(Reg::Rax, 55); // SYS_getsockopt
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::Ne, done);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 32); // out_len.ptr
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 48);
            asm.mov_store32(Reg::Rdx, 0, Reg::Rcx);
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 64);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSetGso => {
            // args: [fd: i64, gso_size: u32] -> i64 (SOL_UDP=17, UDP_SEGMENT=103)
            asm.sub_ri32(Reg::Rsp, 16);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store32(Reg::Rsp, 8, r1);
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 8);
            asm.cmp_ri32(Reg::Rcx, 65535);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_ri64(Reg::Rsi, 17);  // SOL_UDP
            asm.mov_ri64(Reg::Rdx, 103); // UDP_SEGMENT
            asm.lea_disp(Reg::R10, Reg::Rsp, 8);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);  // SYS_setsockopt
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UdpSetGro => {
            // args: [fd: i64, enable: bool] -> i64 (SOL_UDP=17, UDP_GRO=104)
            asm.sub_ri32(Reg::Rsp, 16);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_rr(Reg::Rcx, r1);
            asm.and_ri32(Reg::Rcx, 1);
            asm.mov_store32(Reg::Rsp, 8, Reg::Rcx);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_ri64(Reg::Rsi, 17);  // SOL_UDP
            asm.mov_ri64(Reg::Rdx, 104); // UDP_GRO
            asm.lea_disp(Reg::R10, Reg::Rsp, 8);
            asm.mov_ri64(Reg::R8, 4);
            asm.mov_ri64(Reg::Rax, 54);  // SYS_setsockopt
            asm.syscall();
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UnixListen => {
            // args: [path: Slice<u8>, backlog: u32] -> i64
            // Stack (160B): [0]=path_ptr, [8]=path_len, [16]=backlog, [24]=fd, [32..144]=sockaddr_un(112B)
            let &ploff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::UnixListen missing path len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 160);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            asm.mov_load64(Reg::Rax, Reg::Rbp, ploff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r1);

            let ret_einval = asm.new_label();
            let cp_lp = asm.new_label();
            let cp_done = asm.new_label();
            let close_err = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::Rcx, Reg::Rsp, 8); // path_len
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::Rcx, 107);
            asm.jcc(Cond::Ae, ret_einval);

            // Zero sockaddr_un [rsp+32..144] (14 qwords)
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            for q in 0..14 {
                asm.mov_store64(Reg::Rsp, 32 + q * 8, Reg::Rax);
            }
            asm.mov_ri64(Reg::Rax, 1); // AF_UNIX
            asm.mov_store16_disp(Reg::Rsp, 32, Reg::Rax);
            // Copy path to [rsp+34..], rejecting embedded NUL
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.lea_disp(Reg::R10, Reg::Rsp, 34);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.bind_label(cp_lp);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, cp_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(cp_lp);
            asm.bind_label(cp_done);

            // Best-effort unlink stale path
            asm.lea_disp(Reg::Rdi, Reg::Rsp, 34);
            asm.mov_ri64(Reg::Rax, 87); // SYS_unlink
            asm.syscall();

            // socket(AF_UNIX=1, SOCK_STREAM|NONBLOCK|CLOEXEC=0x80801, 0)
            asm.mov_ri64(Reg::Rdi, 1);
            asm.mov_ri64(Reg::Rsi, 0x80801);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41); // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 24, Reg::Rax); // fd

            // bind(fd, &sun, 2 + path_len + 1)
            asm.mov_rr(Reg::Rdi, Reg::Rax);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);
            asm.add_ri32(Reg::Rdx, 3);
            asm.mov_ri64(Reg::Rax, 49); // SYS_bind
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);

            // listen(fd, backlog)
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 24);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 50); // SYS_listen
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);

            asm.mov_load64(Reg::Rax, Reg::Rsp, 24);
            asm.jmp(done);

            asm.bind_label(close_err);
            asm.mov_store64(Reg::Rsp, 144, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 144);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 160);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UnixAccept => {
            // args: [listen_fd: i64] -> i64
            asm.sub_ri32(Reg::Rsp, 16);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let lp = asm.new_label();
            asm.bind_label(lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.xor_rr32(Reg::Rsi, Reg::Rsi);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::R10, 0x80800); // SOCK_NONBLOCK | SOCK_CLOEXEC
            asm.mov_ri64(Reg::Rax, 288); // SYS_accept4
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, lp);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::UnixConnect => {
            // args: [path: Slice<u8>] -> i64
            // Stack (160B): [0]=path_ptr, [8]=path_len, [16]=fd, [32..144]=sockaddr_un(112B)
            let &ploff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::UnixConnect missing path len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 160);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            asm.mov_load64(Reg::Rax, Reg::Rbp, ploff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);

            let ret_einval = asm.new_label();
            let cp_lp = asm.new_label();
            let cp_done = asm.new_label();
            let close_err = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::Rcx, Reg::Rsp, 8);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::Rcx, 107);
            asm.jcc(Cond::Ae, ret_einval);

            asm.xor_rr32(Reg::Rax, Reg::Rax);
            for q in 0..14 {
                asm.mov_store64(Reg::Rsp, 32 + q * 8, Reg::Rax);
            }
            asm.mov_ri64(Reg::Rax, 1); // AF_UNIX
            asm.mov_store16_disp(Reg::Rsp, 32, Reg::Rax);
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.lea_disp(Reg::R10, Reg::Rsp, 34);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.bind_label(cp_lp);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, cp_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(cp_lp);
            asm.bind_label(cp_done);

            asm.mov_ri64(Reg::Rdi, 1);
            asm.mov_ri64(Reg::Rsi, 0x80801);
            asm.xor_rr32(Reg::Rdx, Reg::Rdx);
            asm.mov_ri64(Reg::Rax, 41); // SYS_socket
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);

            asm.mov_rr(Reg::Rdi, Reg::Rax);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 8);
            asm.add_ri32(Reg::Rdx, 3);
            asm.mov_ri64(Reg::Rax, 42); // SYS_connect
            asm.syscall();
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, close_err);
            asm.mov_load64(Reg::Rax, Reg::Rsp, 16);
            asm.jmp(done);

            asm.bind_label(close_err);
            asm.mov_store64(Reg::Rsp, 144, Reg::Rax);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 3); // SYS_close
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 144);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 160);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::SendmsgScmRights => {
            // args: [sock_fd: i64, data: Slice<u8>, len: u64, pass_fd: i64] -> i64
            // Stack (160B): [0]=sfd, [8]=data_ptr, [16]=len, [24]=pass_fd,
            // [32..48]=iovec(16B), [48..72]=cmsg(24B), [80..136]=msghdr(56B)
            let &dloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::SendmsgScmRights missing data len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 160);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let no_fd = asm.new_label();
            let do_send = asm.new_label();
            let send_lp = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16); // len
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, dloff);
            asm.cmp_rr(Reg::Rcx, Reg::R8);
            asm.jcc(Cond::A, ret_einval);

            // iovec
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);

            // Zero msghdr [80..136]
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            for q in 0..7 {
                asm.mov_store64(Reg::Rsp, 80 + q * 8, Reg::Rax);
            }
            asm.lea_disp(Reg::Rcx, Reg::Rsp, 32);
            asm.mov_store64(Reg::Rsp, 96, Reg::Rcx); // msg_iov
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64(Reg::Rsp, 104, Reg::Rcx); // msg_iovlen = 1

            // Check pass_fd >= 0
            asm.mov_load64(Reg::R8, Reg::Rsp, 24);
            asm.test_rr(Reg::R8, Reg::R8);
            asm.jcc(Cond::L, no_fd);
            // cmsg at [48..72]: cmsg_len=20, cmsg_level=1(SOL_SOCKET), cmsg_type=1(SCM_RIGHTS), fd=pass_fd(i32)
            asm.mov_ri64(Reg::Rax, 20);
            asm.mov_store64(Reg::Rsp, 48, Reg::Rax);
            asm.mov_ri64(Reg::Rax, 1);
            asm.mov_store32(Reg::Rsp, 56, Reg::Rax);
            asm.mov_store32(Reg::Rsp, 60, Reg::Rax);
            asm.mov_store32(Reg::Rsp, 64, Reg::R8);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store32(Reg::Rsp, 68, Reg::Rax);
            asm.lea_disp(Reg::Rcx, Reg::Rsp, 48);
            asm.mov_store64(Reg::Rsp, 112, Reg::Rcx); // msg_control
            asm.mov_ri64(Reg::Rcx, 24);               // CMSG_SPACE(4)
            asm.mov_store64(Reg::Rsp, 120, Reg::Rcx); // msg_controllen
            asm.jmp(do_send);
            asm.bind_label(no_fd);

            asm.bind_label(do_send);
            asm.bind_label(send_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 80);
            asm.mov_ri64(Reg::Rdx, 0x4000); // MSG_NOSIGNAL
            asm.mov_ri64(Reg::Rax, 46); // SYS_sendmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, send_lp);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 160);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::RecvmsgScmRights => {
            // args: [sock_fd: i64, out_data: MutSlice<u8>, out_fd: MutSlice<i64>] -> i64
            // Stack (176B): [0]=sfd, [8]=out_data_ptr, [16]=out_data_len, [24]=out_fd_ptr,
            // [32..48]=iovec, [48..80]=cmsg(32B), [80..136]=msghdr(56B)
            let &dloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::RecvmsgScmRights missing out_data len_slot".to_string())?;
            let &floff = layout.len_slot.get(&args[2])
                .ok_or_else(|| "OsCall::RecvmsgScmRights missing out_fd len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 176);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 8, r1);
            asm.mov_load64(Reg::Rax, Reg::Rbp, dloff);
            asm.mov_store64(Reg::Rsp, 16, Reg::Rax);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r2);

            let ret_einval = asm.new_label();
            let recv_lp = asm.new_label();
            let store_fd = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rbp, floff);
            asm.cmp_ri32(Reg::R8, 1);
            asm.jcc(Cond::B, ret_einval);

            // iovec
            asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
            asm.mov_store64(Reg::Rsp, 32, Reg::Rax);
            asm.mov_store64(Reg::Rsp, 40, Reg::Rcx);
            // zero cmsg(32B) + msghdr(56B)
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            for q in 0..11 {
                asm.mov_store64(Reg::Rsp, 48 + q * 8, Reg::Rax);
            }
            asm.lea_disp(Reg::Rcx, Reg::Rsp, 32);
            asm.mov_store64(Reg::Rsp, 96, Reg::Rcx);  // msg_iov
            asm.mov_ri64(Reg::Rcx, 1);
            asm.mov_store64(Reg::Rsp, 104, Reg::Rcx); // msg_iovlen = 1
            asm.lea_disp(Reg::Rcx, Reg::Rsp, 48);
            asm.mov_store64(Reg::Rsp, 112, Reg::Rcx); // msg_control
            asm.mov_ri64(Reg::Rcx, 32);
            asm.mov_store64(Reg::Rsp, 120, Reg::Rcx); // msg_controllen = 32

            asm.bind_label(recv_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 80);
            asm.mov_ri64(Reg::Rdx, 0x4000_0000); // MSG_CMSG_CLOEXEC
            asm.mov_ri64(Reg::Rax, 47); // SYS_recvmsg
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, recv_lp);
            asm.test_rr(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::L, done);

            // Default got_fd = -1; parse SCM_RIGHTS if msg_controllen >= 20 && cmsg_len >= 20 && level==1 && type==1
            asm.mov_ri64(Reg::R8, u64::MAX);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 120); // msg_controllen
            asm.cmp_ri32(Reg::Rcx, 20);
            asm.jcc(Cond::B, store_fd);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 48);  // cmsg_len
            asm.cmp_ri32(Reg::Rcx, 20);
            asm.jcc(Cond::B, store_fd);
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 56);  // cmsg_level
            asm.cmp_ri32(Reg::Rcx, 1);
            asm.jcc(Cond::Ne, store_fd);
            asm.mov_load32(Reg::Rcx, Reg::Rsp, 60);  // cmsg_type
            asm.cmp_ri32(Reg::Rcx, 1);
            asm.jcc(Cond::Ne, store_fd);
            asm.mov_load32(Reg::R8, Reg::Rsp, 64);   // passed fd (i32)
            asm.movsxd(Reg::R8, Reg::R8);
            asm.bind_label(store_fd);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_store64(Reg::Rdx, 0, Reg::R8);
            asm.jmp(done);

            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 176);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::MmapRoFd => {
            // args: [fd: i64, off: u64, len: u64] -> i64
            asm.sub_ri32(Reg::Rsp, 32);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 16); // len
            asm.test_rr(Reg::Rsi, Reg::Rsi);
            asm.jcc(Cond::E, ret_einval);
            asm.xor_rr32(Reg::Rdi, Reg::Rdi);
            asm.mov_ri64(Reg::Rdx, 1);  // PROT_READ
            asm.mov_ri64(Reg::R10, 1);  // MAP_SHARED
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.mov_ri64(Reg::Rax, 9);  // SYS_mmap
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Munmap => {
            // args: [addr: u64, len: u64] -> i64
            let r0 = layout.read_gpr(asm, args[0], Reg::R8);
            if r0 != Reg::R8 { asm.mov_rr(Reg::R8, r0); }
            let r1 = layout.read_gpr(asm, args[1], Reg::R9);
            if r1 != Reg::R9 { asm.mov_rr(Reg::R9, r1); }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_rr(Reg::Rcx, Reg::R8);
            asm.and_ri32(Reg::Rcx, 4095);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::Ne, ret_einval);
            asm.mov_rr(Reg::Rdi, Reg::R8);
            asm.mov_rr(Reg::Rsi, Reg::R9);
            asm.mov_ri64(Reg::Rax, 11); // SYS_munmap
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Mprotect | OsOp::Madvise | OsOp::MsealPermanent => {
            // args: [addr: u64, len: u64, flag: u32] -> i64
            let sys_nr: u64 = match op {
                OsOp::Mprotect => 10,
                OsOp::Madvise => 28,
                _ => 462, // SYS_mseal
            };
            asm.sub_ri32(Reg::Rsp, 32);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 16);
            asm.test_rr(Reg::Rsi, Reg::Rsi);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_rr(Reg::Rcx, Reg::Rdi);
            asm.and_ri32(Reg::Rcx, 4095);
            asm.test_rr(Reg::Rcx, Reg::Rcx);
            asm.jcc(Cond::Ne, ret_einval);
            if op == OsOp::MsealPermanent {
                asm.test_rr(Reg::Rdx, Reg::Rdx);
                asm.jcc(Cond::Ne, ret_einval);
            }
            asm.mov_ri64(Reg::Rax, sys_nr);
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::MemfdCreate => {
            // args: [name: Slice<u8>, flags: u32] -> i64
            // Stack (288B): [0]=name_ptr, [8]=name_len, [16]=flags, [32..288]=name_buf(256B)
            let &nloff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::MemfdCreate missing name len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 288);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            asm.mov_load64(Reg::Rax, Reg::Rbp, nloff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r1);

            let ret_einval = asm.new_label();
            let cp_lp = asm.new_label();
            let cp_done = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::R9, 249);
            asm.jcc(Cond::A, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.bind_label(cp_lp);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, cp_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(cp_lp);
            asm.bind_label(cp_done);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store_sib(Reg::R10, Reg::R9, 1, Reg::Rax, 1);

            asm.lea_disp(Reg::Rdi, Reg::Rsp, 32);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rax, 319); // SYS_memfd_create
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 288);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Ftruncate => {
            // args: [fd: i64, len: u64] -> i64
            let r0 = layout.read_gpr(asm, args[0], Reg::R8);
            if r0 != Reg::R8 { asm.mov_rr(Reg::R8, r0); }
            let r1 = layout.read_gpr(asm, args[1], Reg::R9);
            if r1 != Reg::R9 { asm.mov_rr(Reg::R9, r1); }
            asm.mov_rr(Reg::Rdi, Reg::R8);
            asm.mov_rr(Reg::Rsi, Reg::R9);
            asm.mov_ri64(Reg::Rax, 77); // SYS_ftruncate
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Fallocate => {
            // args: [fd: i64, mode: u32, off: u64, len: u64] -> i64
            asm.sub_ri32(Reg::Rsp, 32);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load32(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 285); // SYS_fallocate
            asm.syscall();
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FdRead | OsOp::FdWrite => {
            // args: [fd: i64, buf: MutSlice/Slice<u8>, off: u64, len: u64] -> i64
            let sys_nr: u64 = if op == OsOp::FdRead { 0 } else { 1 };
            let &bloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::FdRead/Write missing buf len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 32);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let io_lp = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R8, Reg::Rbp, bloff);
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(io_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_rr(Reg::Rsi, Reg::Rcx);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, sys_nr);
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, io_lp);
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 32);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::Pwrite => {
            // args: [fd: i64, src: Slice<u8>, off: u64, len: u64, file_off: u64] -> i64
            let &sloff = layout.len_slot.get(&args[1])
                .ok_or_else(|| "OsCall::Pwrite missing src len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 48);
            for (i, &a) in args.iter().enumerate() {
                let r = layout.read_gpr(asm, a, Reg::Rax);
                asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
            }
            let ret_einval = asm.new_label();
            let pw_lp = asm.new_label();
            let done = asm.new_label();
            asm.mov_load64(Reg::R8, Reg::Rbp, sloff);
            asm.mov_load64(Reg::R9, Reg::Rsp, 16);
            asm.mov_load64(Reg::R10, Reg::Rsp, 24);
            asm.cmp_rr(Reg::R9, Reg::R8);
            asm.jcc(Cond::A, ret_einval);
            asm.sub_rr(Reg::R8, Reg::R9);
            asm.cmp_rr(Reg::R8, Reg::R10);
            asm.jcc(Cond::B, ret_einval);

            asm.bind_label(pw_lp);
            asm.mov_load64(Reg::Rdi, Reg::Rsp, 0);
            asm.mov_load64(Reg::Rsi, Reg::Rsp, 8);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
            asm.add_rr(Reg::Rsi, Reg::Rcx);
            asm.mov_load64(Reg::Rdx, Reg::Rsp, 24);
            asm.mov_load64(Reg::R10, Reg::Rsp, 32);
            asm.mov_ri64(Reg::Rax, 18); // SYS_pwrite64
            asm.syscall();
            asm.cmp_ri32(Reg::Rax, EINTR);
            asm.jcc(Cond::E, pw_lp);
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 48);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::OpenFd => {
            // args: [path: Slice<u8>, flags: u32, mode: u32] -> i64
            // Stack (288B): [0]=path_ptr, [8]=path_len, [16]=flags, [24]=mode, [32..288]=path_buf(256B)
            let &ploff = layout.len_slot.get(&args[0])
                .ok_or_else(|| "OsCall::OpenFd missing path len_slot".to_string())?;
            asm.sub_ri32(Reg::Rsp, 288);
            let r0 = layout.read_gpr(asm, args[0], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 0, r0);
            asm.mov_load64(Reg::Rax, Reg::Rbp, ploff);
            asm.mov_store64(Reg::Rsp, 8, Reg::Rax);
            let r1 = layout.read_gpr(asm, args[1], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 16, r1);
            let r2 = layout.read_gpr(asm, args[2], Reg::Rax);
            asm.mov_store64(Reg::Rsp, 24, r2);

            let ret_einval = asm.new_label();
            let cp_lp = asm.new_label();
            let cp_done = asm.new_label();
            let done = asm.new_label();

            asm.mov_load64(Reg::R9, Reg::Rsp, 8);
            asm.test_rr(Reg::R9, Reg::R9);
            asm.jcc(Cond::E, ret_einval);
            asm.cmp_ri32(Reg::R9, 255);
            asm.jcc(Cond::Ae, ret_einval);
            asm.mov_load64(Reg::R8, Reg::Rsp, 0);
            asm.lea_disp(Reg::R10, Reg::Rsp, 32);
            asm.xor_rr32(Reg::Rcx, Reg::Rcx);
            asm.bind_label(cp_lp);
            asm.cmp_rr(Reg::Rcx, Reg::R9);
            asm.jcc(Cond::Ae, cp_done);
            asm.mov_load_sib(Reg::Rax, Reg::R8, Reg::Rcx, 1, 1);
            asm.test_rr32(Reg::Rax, Reg::Rax);
            asm.jcc(Cond::E, ret_einval);
            asm.mov_store_sib(Reg::R10, Reg::Rcx, 1, Reg::Rax, 1);
            asm.add_ri32(Reg::Rcx, 1);
            asm.jmp(cp_lp);
            asm.bind_label(cp_done);
            asm.xor_rr32(Reg::Rax, Reg::Rax);
            asm.mov_store_sib(Reg::R10, Reg::R9, 1, Reg::Rax, 1);

            asm.mov_ri64(Reg::Rdi, AT_FDCWD);
            asm.lea_disp(Reg::Rsi, Reg::Rsp, 32);
            asm.mov_load32(Reg::Rdx, Reg::Rsp, 16);
            asm.mov_load32(Reg::R10, Reg::Rsp, 24);
            asm.mov_ri64(Reg::Rax, 257); // SYS_openat
            asm.syscall();
            asm.jmp(done);
            asm.bind_label(ret_einval);
            asm.mov_ri64(Reg::Rax, EINVAL);
            asm.bind_label(done);
            asm.add_ri32(Reg::Rsp, 288);
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
        OsOp::FdAddSeals => {
            // args: [fd: i64, seals: u32] -> i64
            let r0 = layout.read_gpr(asm, args[0], Reg::R8);
            if r0 != Reg::R8 { asm.mov_rr(Reg::R8, r0); }
            let r1 = layout.read_gpr(asm, args[1], Reg::R9);
            if r1 != Reg::R9 { asm.mov_rr(Reg::R9, r1); }
            asm.mov_rr(Reg::Rdi, Reg::R8);
            asm.mov_ri64(Reg::Rsi, 1033); // F_ADD_SEALS
            asm.mov_rr32(Reg::Rdx, Reg::R9);
            asm.mov_ri64(Reg::Rax, 72); // SYS_fcntl
            asm.syscall();
            if let Some(d) = dst { layout.write_gpr(asm, d, Reg::Rax); }
        }
    }
    Ok(())
}

// ============================================================================
// H2.2: Pure Total Multi-Way Diamond `CMOV` Lowering (63a Cycle 2 #3 & #4!)
// ============================================================================

#[derive(Debug, Clone)]
struct CmovArm {
    match_val: Option<i32>, // Some(k) for `op == k`, None for final `else`
    insts: Vec<MirInst>,    // Proven pure & total instructions computing `res_vreg`
    res_vreg: VReg,
}

#[derive(Debug, Clone)]
struct CmovChain {
    prefix_len: usize,
    op_vreg: VReg,
    /// R3-5 (F24.a): Preserve exact comparison width (64-bit vs 32-bit) for CMOV discriminator!
    op_w64: bool,
    target_vreg: VReg,
    arms: Vec<CmovArm>,
    merge_bb: BlockId,
    absorbed_blocks: Vec<BlockId>,
}

fn is_cmov_gpr_ty(ty: &MirType, module: &MirModule) -> bool {
    match ty {
        MirType::Prim(p) => p.is_int() || *p == PrimType::Bool,
        MirType::Enum(en) => module.enums.get(en).is_none_or(|e| e.max_payload_slots == 0),
        _ => false,
    }
}

fn is_pure_total_inst(inst: &MirInst, module: &MirModule) -> bool {
    match inst {
        MirInst::ConstInt { .. } => true,
        // v0.10 (A2): Strictly forbid non-integer/bool/unit-enum Copy (`f32`/`f64`/`Slice`/`Struct`/payload `Enum`)!
        MirInst::Copy { ty, .. } => is_cmov_gpr_ty(ty, module),
        MirInst::Unary { ty, .. } => ty.is_int(), // Only integer unary ops lowered by emit_pure_scalar_inst (63a #2!)
        MirInst::Binary { op, ty, .. } => {
            ty.is_int() && matches!(
                op,
                BinOp::Add | BinOp::AddWrap | BinOp::Sub | BinOp::SubWrap
                | BinOp::Mul | BinOp::MulWrap | BinOp::BitAnd | BinOp::BitOr
                | BinOp::BitXor | BinOp::Shl | BinOp::Shr
            )
        }
        _ => false, // Strictly forbid Div, Rem, Load, Store, Call, Traps (63a #3)!
    }
}

fn resolve_empty_goto(f: &MirFn, mut bb: BlockId, trampolines: &mut Vec<BlockId>) -> BlockId {
    for _ in 0..16 {
        let Some(b) = f.blocks.get(bb as usize) else { break; };
        if b.insts.is_empty() {
            if let MirTerm::Goto(next) = b.term {
                if next != bb {
                    trampolines.push(bb);
                    bb = next;
                    continue;
                }
            }
        }
        break;
    }
    bb
}

fn safe_imm32_from_slice(const_imm: &[Option<u64>], vr: VReg, ty: PrimType) -> Option<i32> {
    let v = const_imm.get(vr as usize).copied().flatten()?;
    if matches!(ty, PrimType::U64 | PrimType::I64) {
        if v <= i32::MAX as u64 { Some(v as i32) } else { None }
    } else if v <= u32::MAX as u64 {
        Some(v as u32 as i32)
    } else {
        None
    }
}

fn detect_cmov_chain(
    f: &MirFn,
    start_bb: BlockId,
    const_imm: &[Option<u64>],
    vreg_use_counts: &[u32],
    pred_counts: &[u32],
    def_count: &[u32],
    module: &MirModule,
) -> Option<CmovChain> {
    // v0.9 + v0.10 (P-01): Reuse precomputed O(1) `pred_counts` so `detect_cmov_chain` is O(1) per block!
    let single_pred = |bb: BlockId| -> bool {
        bb != 0 && bb != start_bb && pred_counts.get(bb as usize).copied().unwrap_or(0) == 1
    };

    let mut cur_bb = start_bb;
    let mut op_vreg: Option<VReg> = None;
    let mut op_w64: Option<bool> = None;
    let mut target_vreg: Option<VReg> = None;
    let mut merge_bb: Option<BlockId> = None;
    let mut arms = Vec::new();
    let mut absorbed = Vec::new();
    let mut prefix_len = 0usize;

    loop {
        let blk = f.blocks.get(cur_bb as usize)?;
        let MirTerm::Branch { cond, then_bb, else_bb } = blk.term else { return None; };
        if then_bb == else_bb || !single_pred(then_bb) || !single_pred(else_bb) {
            return None;
        }
        // Must end with single-use `cond = (op == const_k)` (v0.9 #19: NEVER drop multi-use `cond`!)
        let (cmp_idx, lhs, k_val, w64) = match blk.insts.last() {
            Some(MirInst::Binary { dst, op: BinOp::Eq, lhs, rhs, ty, .. })
                if *dst == cond
                    && vreg_use_counts.get(*dst as usize).copied().unwrap_or(2) == 1
                    && ty.is_int() =>
            {
                let k = safe_imm32_from_slice(const_imm, *rhs, *ty)?;
                let w = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
                (blk.insts.len() - 1, *lhs, k, w)
            }
            _ => return None,
        };
        if cur_bb == start_bb {
            op_vreg = Some(lhs);
            op_w64 = Some(w64);
            prefix_len = cmp_idx;
        } else {
            if Some(lhs) != op_vreg || Some(w64) != op_w64 { return None; }
            if cmp_idx > 1 { return None; } // Only optional ConstInt before cmp in `else if` header
            if cmp_idx == 1 && !matches!(blk.insts[0], MirInst::ConstInt { .. }) { return None; }
            absorbed.push(cur_bb);
        }

        // Validate `then_bb`: must be pure total instructions ending in `Copy { dst: target, src: res }` -> `Goto(merge)`
        let tblk = f.blocks.get(then_bb as usize)?;
        let MirTerm::Goto(raw_m_bb) = tblk.term else { return None; };
        let mut tramps = Vec::new();
        let m_bb = resolve_empty_goto(f, raw_m_bb, &mut tramps);
        if !tramps.iter().all(|&t| single_pred(t)) { return None; }
        if !tblk.insts.iter().all(|i| is_pure_total_inst(i, module)) || tblk.insts.is_empty() { return None; }
        let MirInst::Copy { dst: arm_dst, src: arm_res, ty: arm_ty } = tblk.insts.last()? else { return None; };
        if !is_cmov_gpr_ty(arm_ty, module) || !is_cmov_gpr_ty(&f.vreg_types[*arm_dst as usize], module) {
            return None;
        }
        if let Some(t) = target_vreg {
            if t != *arm_dst { return None; }
        } else {
            target_vreg = Some(*arm_dst);
        }
        if let Some(m) = merge_bb {
            if m != m_bb { return None; }
        } else {
            merge_bb = Some(m_bb);
        }
        absorbed.push(then_bb);
        absorbed.extend(tramps);
        arms.push(CmovArm {
            match_val: Some(k_val),
            insts: tblk.insts[..tblk.insts.len() - 1].to_vec(),
            res_vreg: *arm_res,
        });

        // Inspect `else_bb`: either another `else if` branch OR the final `else` block -> `Goto(merge)`!
        let eblk = f.blocks.get(else_bb as usize)?;
        match eblk.term {
            MirTerm::Goto(raw_em) => {
                let mut e_tramps = Vec::new();
                let em = resolve_empty_goto(f, raw_em, &mut e_tramps);
                if Some(em) != merge_bb || !e_tramps.iter().all(|&t| single_pred(t)) { return None; }
                if !eblk.insts.iter().all(|i| is_pure_total_inst(i, module)) || eblk.insts.is_empty() { return None; }
                let MirInst::Copy { dst: edst, src: eres, ty: ety } = eblk.insts.last()? else { return None; };
                if !is_cmov_gpr_ty(ety, module) || Some(*edst) != target_vreg { return None; }
                absorbed.push(else_bb);
                absorbed.extend(e_tramps);
                arms.push(CmovArm {
                    match_val: None,
                    insts: eblk.insts[..eblk.insts.len() - 1].to_vec(),
                    res_vreg: *eres,
                });
                break;
            }
            MirTerm::Branch { .. } => {
                cur_bb = else_bb;
                if arms.len() > 8 { return None; }
            }
            _ => return None,
        }
    }

    if arms.len() < 2 { return None; }
    let op = op_vreg?;
    let target = target_vreg?;
    if let Some(m) = merge_bb {
        if absorbed.contains(&m) { return None; }
    }
    // 63a Cycle 3 #3 + v0.10 (A3): Strictly forbid mutating `target`, `op`, OR ANY outer variable / parameter!
    // Every `d` defined in `arm.insts` must be strictly arm-local (`def_count[d] == 1`, zero uses outside that arm,
    // and never written by another arm)!
    if target == op || !is_cmov_gpr_ty(&f.vreg_types[target as usize], module) { return None; }
    let mut all_arm_defs: HashSet<VReg> = HashSet::new();
    for arm in &arms {
        let mut arm_local_uses: HashMap<VReg, u32> = HashMap::new();
        for inst in &arm.insts {
            for_each_mir_use(inst, |u| { *arm_local_uses.entry(u).or_insert(0) += 1; });
        }
        *arm_local_uses.entry(arm.res_vreg).or_insert(0) += 1;
        for inst in &arm.insts {
            if let Some(d) = inst_dst(inst) {
                if d == target || d == op { return None; }
                if def_count.get(d as usize).copied().unwrap_or(2) != 1 { return None; }
                let total_u = vreg_use_counts.get(d as usize).copied().unwrap_or(u32::MAX);
                let local_u = arm_local_uses.get(&d).copied().unwrap_or(0);
                if local_u != total_u { return None; }
                if !all_arm_defs.insert(d) { return None; }
            }
        }
    }

    // 63a Cycle 3 #2 & H3.2: Profitability-Gated CMOV Cost Model!
    // Unconditional multi-way CMOV executes ALL arms on every iteration (catastrophic on predictable streams with
    // `imul` or `movabs` like B6!). Convert to branchless CMOV only when `arms <= 2`, zero `Mul`, and total
    // speculative cost <= 4 (charging 64-bit `movabs` constants +2 per 63a #2!).
    if arms.len() > 2 { return None; }
    let mut spec_cost = 0u32;
    for arm in &arms {
        for inst in &arm.insts {
            match inst {
                MirInst::Binary { op: BinOp::Mul | BinOp::MulWrap, .. } => return None,
                MirInst::Binary { .. } | MirInst::Unary { .. } => spec_cost += 1,
                MirInst::ConstInt { val, ty, .. }
                    if matches!(ty, PrimType::U64 | PrimType::I64) && *val > i32::MAX as u64 =>
                {
                    spec_cost += 2; // Charge expensive 64-bit `movabs` materialization (63a #2!)
                }
                _ => {}
            }
        }
    }
    if spec_cost > 4 { return None; }

    Some(CmovChain {
        prefix_len,
        op_vreg: op,
        op_w64: op_w64?,
        target_vreg: target,
        arms,
        merge_bb: merge_bb?,
        absorbed_blocks: absorbed,
    })
}

/// Emit per-arm pure total evaluation + immediate back-to-back `cmp + cmove` (63a #3 & #4 compliant!).
/// Evaluating each arm sequentially into `Rax` while holding the running selection in `Rdx` (never clobbered
/// by `emit_pure_scalar_inst`) lets linear-scan freely reuse registers across arms with ZERO stack spills!
fn emit_branchless_cmov_chain(asm: &mut X86Asm, layout: &FnLayout, chain: &CmovChain) {
    // 1. Evaluate fallback `else` arm into `Rdx`
    let else_arm = chain.arms.last().unwrap();
    for inst in &else_arm.insts {
        emit_pure_scalar_inst(asm, layout, inst);
    }
    let else_reg = layout.read_gpr(asm, else_arm.res_vreg, Reg::Rdx);
    asm.mov_rr(Reg::Rdx, else_reg);

    // 2. Evaluate each `if (op == k_i)` arm in reverse priority order and immediately select via `cmp; cmove`!
    for arm in chain.arms[..chain.arms.len() - 1].iter().rev() {
        for inst in &arm.insts {
            emit_pure_scalar_inst(asm, layout, inst);
        }
        let cand = layout.read_gpr(asm, arm.res_vreg, Reg::Rax);
        let op_reg = layout.read_gpr(asm, chain.op_vreg, Reg::Rcx);
        asm.cmp_ri32_w(op_reg, arm.match_val.unwrap(), chain.op_w64);
        asm.cmovcc(Cond::E, Reg::Rdx, cand);
    }
    layout.write_gpr(asm, chain.target_vreg, Reg::Rdx);
}

fn emit_pure_scalar_inst(asm: &mut X86Asm, layout: &FnLayout, inst: &MirInst) {
    match inst {
        MirInst::ConstInt { dst, val, .. } => {
            if layout.hoisted_consts[*dst as usize] { return; }
            if layout.const_imm[*dst as usize].is_some() && layout.reg_map[*dst as usize].is_none() { return; }
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_ri64(target, *val);
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Copy { dst, src, .. } => {
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            layout.write_gpr(asm, *dst, s);
        }
        MirInst::Unary { dst, op, src, ty, .. } => {
            // Implement every accepted integer Unary op (63a Cycle 3 #2 + R3-5 U8 masking!)
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            let s = layout.read_gpr(asm, *src, Reg::Rax);
            let target = layout.reg_map[*dst as usize].unwrap_or(Reg::Rax);
            asm.mov_rr(target, s);
            match op {
                UnaryOp::Neg => {
                    asm.neg_r(target, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                UnaryOp::BitNot => {
                    asm.not_r(target, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                }
                UnaryOp::Not => { asm.cmp_ri32(target, 0); asm.setcc(Cond::E, target); }
                UnaryOp::Sqrt => {}
            }
            if layout.reg_map[*dst as usize].is_none() { layout.write_gpr(asm, *dst, target); }
        }
        MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
            let w64 = !matches!(ty, PrimType::I32 | PrimType::U32 | PrimType::U8);
            let lreg = layout.read_gpr(asm, *lhs, Reg::Rax);
            let dreg_opt = layout.reg_map[*dst as usize];
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                if let Some(rv) = layout.const_imm[*rhs as usize] {
                    let sh_mask = if *ty == PrimType::U8 { 7 } else if w64 { 63 } else { 31 };
                    let sh = (rv & sh_mask) as u8;
                    let target = dreg_opt.unwrap_or(Reg::Rax);
                    asm.mov_rr(target, lreg);
                    let ext = if *op == BinOp::Shl { 4 } else if ty.is_signed() { 7 } else { 5 };
                    asm.shift_imm(ext, target, sh, w64);
                    if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
                    if dreg_opt.is_none() { layout.write_gpr(asm, *dst, target); }
                    return;
                }
            }
            let rreg = layout.read_gpr(asm, *rhs, Reg::Rcx);
            let target = match dreg_opt { Some(d) if d != rreg => d, _ => Reg::Rax };
            asm.mov_rr(target, lreg);
            match op {
                BinOp::Add | BinOp::AddWrap => if w64 { asm.add_rr(target, rreg); } else { asm.add_rr32(target, rreg); },
                BinOp::Sub | BinOp::SubWrap => if w64 { asm.sub_rr(target, rreg); } else { asm.sub_rr32(target, rreg); },
                BinOp::Mul | BinOp::MulWrap => asm.imul_rr(target, rreg, w64),
                BinOp::BitAnd => asm.and_rr(target, rreg),
                BinOp::BitOr => asm.or_rr(target, rreg),
                BinOp::BitXor => asm.xor_rr(target, rreg),
                BinOp::Shl => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(4, target, w64);
                }
                BinOp::Shr => {
                    asm.mov_rr(Reg::Rcx, rreg);
                    if *ty == PrimType::U8 { asm.and_ri32(Reg::Rcx, 7); }
                    asm.shift_cl(if ty.is_signed() { 7 } else { 5 }, target, w64);
                }
                _ => {}
            }
            if *ty == PrimType::U8 { asm.and_ri32(target, 0xFF); }
            layout.write_gpr(asm, *dst, target);
        }
        _ => {}
    }
}

// ============================================================================
// H2.3: 3-Way Contiguous-Block Hardware `crc32c` + `pclmulqdq` Loop Recognizer
// ============================================================================

#[derive(Debug, Clone)]
struct CrcLoopInfo {
    body_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    data_base: VReg,
    crc_var: VReg,
}

fn collect_single_def_ones(f: &MirFn) -> HashSet<VReg> {
    let mut defs: HashMap<VReg, (u32, Option<u64>)> = HashMap::new();
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } = *inst {
                let e = defs.entry(dst).or_insert((0, Some(1)));
                e.0 += 1;
            } else if let Some(d) = inst_dst(inst) {
                let e = defs.entry(d).or_insert((0, None));
                e.0 += 1;
                e.1 = None;
            }
        }
    }
    defs.into_iter().filter_map(|(v, (c, o))| if c == 1 && o == Some(1) { Some(v) } else { None }).collect()
}

fn header_checks_iv_lt_end(hblk: &MirBlock, cond: VReg, iv: VReg, end: VReg) -> bool {
    hblk.insts.len() == 1
        && matches!(
            hblk.insts[0],
            MirInst::Binary { dst, op: BinOp::Lt, lhs, rhs, ty: PrimType::U64, .. }
            if dst == cond && lhs == iv && rhs == end
        )
}

fn detect_crc32c_u64_loop(f: &MirFn, header: BlockId, iv: VReg, _start: VReg, end: VReg) -> Option<CrcLoopInfo> {
    let hblk = f.blocks.get(header as usize)?;
    let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { return None; };
    if !header_checks_iv_lt_end(hblk, cond, iv, end) { return None; }
    let bblk = f.blocks.get(body_bb as usize)?;
    if !matches!(bblk.term, MirTerm::Goto(h) if h == header) { return None; }

    let const_ones = collect_single_def_ones(f);
    let mut loaded_val: Option<(VReg, VReg)> = None; // (dst, data_base)
    let mut crc_out: Option<(VReg, VReg)> = None;    // (dst, acc_in)
    let mut crc_var: Option<VReg> = None;
    let mut iv_next: Option<VReg> = None;
    let mut iv_updated = false;

    for inst in &bblk.insts {
        match *inst {
            MirInst::Load { dst, base, index, elem: PrimType::U64, col: None, bounds: BoundsProof::StaticProven, .. }
                if index == iv && loaded_val.is_none() =>
            {
                loaded_val = Some((dst, base));
            }
            MirInst::Crc32c { dst, acc, val, is_u64: true }
                if loaded_val.map(|(d, _)| d) == Some(val) && crc_out.is_none() =>
            {
                crc_out = Some((dst, acc));
            }
            MirInst::Copy { dst, src, .. } if crc_out.map(|(d, a)| (d, a)) == Some((src, dst)) => {
                crc_var = Some(dst);
            }
            // R3-5: Recognize ONLY exact `iv = iv +% 1` recurrence!
            MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } if const_ones.contains(&dst) => {}
            MirInst::Binary { dst, op: BinOp::Add | BinOp::AddWrap, lhs, rhs, ty: PrimType::U64, .. }
                if lhs == iv && const_ones.contains(&rhs) && !iv_updated =>
            {
                if dst == iv { iv_updated = true; } else { iv_next = Some(dst); }
            }
            MirInst::Copy { dst, src, .. } if dst == iv && iv_next == Some(src) && !iv_updated => {
                iv_updated = true;
            }
            _ => return None,
        }
    }
    if !iv_updated { return None; }
    let (_, data_base) = loaded_val?;
    Some(CrcLoopInfo { body_bb, exit_bb, iv, end, data_base, crc_var: crc_var? })
}

fn emit_crc_fast_loop_wrapper(asm: &mut X86Asm, layout: &FnLayout, info: &CrcLoopInfo, features: CpuFeatures, bb_labels: &[usize]) {
    // X86-005: Cycle-breaking parallel move for (data_base -> Rdi, iv -> Rcx, end -> Rsi, crc_var -> Rax)
    // eliminates the latent `rdi` overwrite when a source VReg lives in Rdi/Rsi/Rcx!
    let targets = [
        (Reg::Rdi, info.data_base),
        (Reg::Rcx, info.iv),
        (Reg::Rsi, info.end),
        (Reg::Rax, info.crc_var),
    ];
    let mut reg_moves = Vec::with_capacity(4);
    for &(dst_r, vr) in &targets {
        if let Some(sr) = layout.reg_map[vr as usize] {
            reg_moves.push((dst_r, sr));
        }
    }
    emit_parallel_moves(asm, &reg_moves, Reg::R11);
    for &(dst_r, vr) in &targets {
        if layout.reg_map[vr as usize].is_none() {
            if let Some(imm) = layout.const_imm[vr as usize] {
                asm.mov_ri64(dst_r, imm);
            } else {
                asm.mov_load64(dst_r, Reg::Rbp, layout.slot_off[vr as usize]);
            }
        }
    }

    asm.cmp_rr(Reg::Rcx, Reg::Rsi);
    asm.jcc(Cond::Ae, bb_labels[info.exit_bb as usize]);
    asm.sub_rr(Reg::Rsi, Reg::Rcx); // rem = end - start > 0
    asm.shift_imm(4, Reg::Rcx, 3, true); // start * 8
    asm.add_rr(Reg::Rdi, Reg::Rcx);

    emit_crc32c_u64_fast_loop(asm, features);

    layout.write_gpr(asm, info.crc_var, Reg::Rax);
    let end_fin = layout.read_gpr(asm, info.end, Reg::Rsi);
    layout.write_gpr(asm, info.iv, end_fin);
    asm.jmp(bb_labels[info.exit_bb as usize]);
}

// ============================================================================
// Auto-SoA AVX-512 (2x Unrolled 32x f32 + {k1}{z} Tail) / AVX2 Vector Loops
// ============================================================================

type VecMemKey = (VReg, Option<u32>, Option<VReg>);

#[derive(Debug, Clone)]
struct VecLoopInfo {
    body_bb: BlockId,
    exit_bb: BlockId,
    iv: VReg,
    end: VReg,
    elem: PrimType, // PrimType::F32 or PrimType::F64
    body_ops: Vec<VecOp>,
    /// ConstFloat bit patterns defined inside `body_bb` (broadcast directly without needing stack slot).
    const_floats: HashMap<VReg, u64>,
    /// Wave-27 (`X86-027`): Unique `(base, off_opt)` pairs that had `BoundsProof::RuntimeChecked`
    /// and are hoisted to a single O(1) preheader range guard before entering the vector loop.
    bounds_checks: Vec<(VReg, Option<VReg>)>,
    /// P0-01 + Wave-27: Pairs of `(write_key, other_mem_key)` whose disjointness is NOT statically proven
    /// (including same-slice accesses with different affine row offsets!) requiring a runtime byte-range
    /// non-overlap guard branching to exact sequential scalar fallback.
    overlap_guards: Vec<(VecMemKey, VecMemKey)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FmaKind {
    /// `a * b + c`
    Fma,
    /// `a * b - c`
    Fmsub,
    /// `c - a * b`
    Fnmadd,
}

#[derive(Debug, Clone)]
enum VecOp {
    Load { dst: VReg, base: VReg, col: Option<u32>, off: Option<VReg> },
    Store { base: VReg, col: Option<u32>, off: Option<VReg>, val: VReg },
    BroadcastScalar { dst: VReg, src: VReg },
    Bin { dst: VReg, op: BinOp, lhs: VReg, rhs: VReg },
    Fma { dst: VReg, kind: FmaKind, a: VReg, b: VReg, c: VReg },
}

fn mir_inst_def_uses(inst: &MirInst) -> (Option<VReg>, Vec<VReg>) {
    let mut uses = Vec::new();
    for_each_mir_use(inst, |u| uses.push(u));
    (mir_inst_dst(inst), uses)
}

fn mir_term_uses(term: &MirTerm) -> Vec<VReg> {
    match term {
        MirTerm::Branch { cond, .. } => vec![*cond],
        MirTerm::Return(Some(v)) => vec![*v],
        _ => vec![],
    }
}

/// Compute exact dominator set for `target_bb` on `f.blocks` (entry block 0).
fn compute_dominators_of(f: &MirFn, target_bb: BlockId) -> HashSet<BlockId> {
    let nb = f.blocks.len();
    if nb == 0 || (target_bb as usize) >= nb {
        return HashSet::new();
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nb];
    for b in &f.blocks {
        match b.term {
            MirTerm::Goto(t) if (t as usize) < nb => preds[t as usize].push(b.id as usize),
            MirTerm::Branch { then_bb, else_bb, .. } => {
                if (then_bb as usize) < nb { preds[then_bb as usize].push(b.id as usize); }
                if (else_bb as usize) < nb && else_bb != then_bb { preds[else_bb as usize].push(b.id as usize); }
            }
            _ => {}
        }
    }
    let all: Vec<bool> = vec![true; nb];
    let mut dom: Vec<Vec<bool>> = vec![all; nb];
    dom[0] = vec![false; nb];
    dom[0][0] = true;
    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..nb {
            if preds[b].is_empty() { continue; }
            let mut new_d = vec![true; nb];
            for &p in &preds[b] {
                for i in 0..nb {
                    new_d[i] &= dom[p][i];
                }
            }
            new_d[b] = true;
            if new_d != dom[b] {
                dom[b] = new_d;
                changed = true;
            }
        }
    }
    dom[target_bb as usize]
        .iter()
        .enumerate()
        .filter_map(|(i, &is_dom)| if is_dom { Some(i as BlockId) } else { None })
        .collect()
}

/// Plan exact zero-copy vector register assignments for `body_ops` using last-use recycling.
/// Returns `Some((vreg_to_vec, bcast_vregs, n_bcast, max_used_regs))` or `None` if `max_vregs` is exceeded.
fn plan_vec_loop_regs(
    ops: &[VecOp],
    max_vregs: usize,
) -> Option<(HashMap<VReg, u8>, HashSet<VReg>, u8, u8)> {
    // Compute exact last-use op index of each VReg across `ops`
    let mut last_use: HashMap<VReg, usize> = HashMap::new();
    for (idx, op) in ops.iter().enumerate() {
        match op {
            VecOp::Store { val, .. } => { last_use.insert(*val, idx); }
            VecOp::Bin { lhs, rhs, .. } => { last_use.insert(*lhs, idx); last_use.insert(*rhs, idx); }
            VecOp::Fma { a, b, c, .. } => { last_use.insert(*a, idx); last_use.insert(*b, idx); last_use.insert(*c, idx); }
            _ => {}
        }
    }

    let mut vreg_to_vec: HashMap<VReg, u8> = HashMap::new();
    let mut bcast_vregs: HashSet<VReg> = HashSet::new();
    let mut next_vec = 0usize;

    // Assign broadcasts first (invariant across all iterations; shared across 2× unroll halves!)
    for op in ops {
        if let VecOp::BroadcastScalar { dst, .. } = op {
            if !vreg_to_vec.contains_key(dst) {
                if next_vec >= max_vregs { return None; }
                vreg_to_vec.insert(*dst, next_vec as u8);
                bcast_vregs.insert(*dst);
                next_vec += 1;
            }
        }
    }
    let n_bcast = next_vec as u8;
    let mut free_regs: Vec<u8> = Vec::new();
    let alloc_reg = |free: &mut Vec<u8>, next: &mut usize| -> Option<u8> {
        if let Some(r) = free.pop() {
            Some(r)
        } else if *next < max_vregs {
            let r = *next as u8;
            *next += 1;
            Some(r)
        } else {
            None
        }
    };

    let mut released_at: HashSet<VReg> = HashSet::new();
    let is_dead_here = |vr: VReg, idx: usize, lu: &HashMap<VReg, usize>, bcast: &HashSet<VReg>, map: &HashMap<VReg, u8>| -> bool {
        !bcast.contains(&vr) && map.contains_key(&vr) && lu.get(&vr).copied() == Some(idx)
    };

    for (idx, op) in ops.iter().enumerate() {
        let mut reused_vr: Option<VReg> = None;
        match op {
            VecOp::Load { dst, .. } => {
                if !vreg_to_vec.contains_key(dst) {
                    let r = alloc_reg(&mut free_regs, &mut next_vec)?;
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::Bin { dst, op: bop, lhs, rhs } => {
                if !vreg_to_vec.contains_key(dst) {
                    let can_reuse_rhs = matches!(bop, BinOp::Add | BinOp::Mul);
                    let r = if is_dead_here(*lhs, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*lhs);
                        vreg_to_vec[lhs]
                    } else if can_reuse_rhs && is_dead_here(*rhs, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*rhs);
                        vreg_to_vec[rhs]
                    } else {
                        alloc_reg(&mut free_regs, &mut next_vec)?
                    };
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::Fma { dst, a, b, c, .. } => {
                if !vreg_to_vec.contains_key(dst) {
                    // Prefer reusing a dead operand directly (`231` for `c`, `132` for `a`, `213` for `b` -> 0 `vmovaps`!)
                    let r = if is_dead_here(*c, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*c);
                        vreg_to_vec[c]
                    } else if is_dead_here(*a, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*a);
                        vreg_to_vec[a]
                    } else if is_dead_here(*b, idx, &last_use, &bcast_vregs, &vreg_to_vec) {
                        reused_vr = Some(*b);
                        vreg_to_vec[b]
                    } else {
                        alloc_reg(&mut free_regs, &mut next_vec)?
                    };
                    vreg_to_vec.insert(*dst, r);
                }
            }
            VecOp::Store { .. } | VecOp::BroadcastScalar { .. } => {}
        }
        // Release any dead operand registers NOT reused by `dst` so subsequent ops recycle them!
        let mut release = |vr: VReg| {
            if Some(vr) != reused_vr
                && is_dead_here(vr, idx, &last_use, &bcast_vregs, &vreg_to_vec)
                && released_at.insert(vr)
            {
                let r = vreg_to_vec[&vr];
                if !free_regs.contains(&r) {
                    free_regs.push(r);
                }
            }
        };
        match op {
            VecOp::Store { val, .. } => release(*val),
            VecOp::Bin { lhs, rhs, .. } => { release(*lhs); release(*rhs); }
            VecOp::Fma { a, b, c, .. } => { release(*a); release(*b); release(*c); }
            _ => {}
        }
    }

    Some((vreg_to_vec, bcast_vregs, n_bcast, next_vec as u8))
}

/// Emit zero-copy `132`/`213`/`231` FMA/FMSUB/FNMADD instruction on ZMM/YMM/scalar SS or SD!
fn emit_vec_fma_op(asm: &mut X86Asm, cpu: CpuTarget, is_f64: bool, scalar: bool, kind: FmaKind, d: u8, a: u8, b: u8, c: u8) {
    let (form, s1, s2) = if d == c {
        (231u16, a, b)
    } else if d == a {
        (132u16, c, b)
    } else if d == b {
        (213u16, a, c)
    } else {
        if scalar {
            if is_f64 { asm.movsd_rr(d, c); } else { asm.movss_rr(d, c); }
        } else if cpu == CpuTarget::Avx512 {
            asm.vmovaps_masked_zmm(d, c, 0);
        } else {
            asm.vmovaps_rr_ymm(d, c);
        }
        (231u16, a, b)
    };
    let opc = match (kind, form) {
        (FmaKind::Fma, 132) => 0x98u8,
        (FmaKind::Fma, 213) => 0xA8u8,
        (FmaKind::Fma, _) => 0xB8u8,
        (FmaKind::Fmsub, 132) => 0x9Au8,
        (FmaKind::Fmsub, 213) => 0xAAu8,
        (FmaKind::Fmsub, _) => 0xBAu8,
        (FmaKind::Fnmadd, 132) => 0x9Cu8,
        (FmaKind::Fnmadd, 213) => 0xACu8,
        (FmaKind::Fnmadd, _) => 0xBCu8,
    };
    if scalar {
        if is_f64 { asm.vfma_sd(opc + 1, d, s1, s2); } else { asm.vfma_ss(opc + 1, d, s1, s2); }
    } else if cpu == CpuTarget::Avx512 {
        if is_f64 { asm.vfma_pd_zmm(opc, d, s1, s2); } else { asm.vfma_ps_zmm(opc, d, s1, s2); }
    } else {
        if is_f64 { asm.vfma_pd_ymm(opc, d, s1, s2); } else { asm.vfma_ps_ymm(opc, d, s1, s2); }
    }
}

fn is_single_def_const_zero(f: &MirFn, target: VReg) -> bool {
    let mut defs = 0u32;
    let mut is_zero = false;
    for b in &f.blocks {
        for inst in &b.insts {
            if let MirInst::ConstInt { dst, val: 0, ty: PrimType::U64 } = *inst {
                if dst == target {
                    defs += 1;
                    is_zero = true;
                }
            } else {
                for_each_mir_def(inst, |d| {
                    if d == target {
                        defs += 1;
                        is_zero = false;
                    }
                });
            }
        }
    }
    defs == 1 && is_zero
}

fn preheader_sets_iv_zero(f: &MirFn, preheader_bb: BlockId, iv: VReg, start: VReg) -> bool {
    if is_single_def_const_zero(f, start) {
        return true;
    }
    let Some(pblk) = f.blocks.get(preheader_bb as usize) else { return false; };
    let mut iv_zero = false;
    let mut zero_vregs: HashSet<VReg> = HashSet::new();
    for inst in &pblk.insts {
        match *inst {
            MirInst::ConstInt { dst, val: 0, ty: PrimType::U64 } => {
                zero_vregs.insert(dst);
                if dst == iv { iv_zero = true; }
            }
            MirInst::Copy { dst, src, .. } if dst == iv => {
                iv_zero = zero_vregs.contains(&src);
            }
            ref other => {
                for_each_mir_def(other, |d| {
                    if d == iv { iv_zero = false; }
                    zero_vregs.remove(&d);
                });
            }
        }
    }
    iv_zero
}

fn detect_f32_vector_loop(f: &MirFn, preheader_bb: BlockId, header: BlockId, iv: VReg, start: VReg, end: VReg, cpu: CpuTarget) -> Option<VecLoopInfo> {
    let hblk = f.blocks.get(header as usize)?;
    let MirTerm::Branch { cond, then_bb: body_bb, else_bb: exit_bb } = hblk.term else { return None; };
    if !header_checks_iv_lt_end(hblk, cond, iv, end) { return None; }
    let bblk = f.blocks.get(body_bb as usize)?;
    if !matches!(bblk.term, MirTerm::Goto(h) if h == header) { return None; }

    // Determine element type (`F32` or `F64`) from the first FP Load/Store inside `body_bb`
    let mut loop_elem: Option<PrimType> = None;
    for inst in &bblk.insts {
        match *inst {
            MirInst::Load { elem: e @ (PrimType::F32 | PrimType::F64), .. }
            | MirInst::Store { elem: e @ (PrimType::F32 | PrimType::F64), .. } => {
                if let Some(prev) = loop_elem {
                    if prev != e { return None; }
                } else {
                    loop_elem = Some(e);
                }
            }
            _ => {}
        }
    }
    let elem = loop_elem?;
    // Wave-27: Never vectorize tiny constant-trip loops (`end < lanes`, e.g., nbody `0..5`!)
    // — let `unroll_const_loops` unroll them in-place without clobbering outer loop registers!
    let min_lanes: u64 = match (cpu, elem == PrimType::F64) {
        (CpuTarget::Avx512, false) => 16,
        (CpuTarget::Avx512, true) => 8,
        (_, false) => 8,
        (_, true) => 4,
    };
    {
        let mut end_defs = 0u32;
        let mut end_const: Option<u64> = None;
        for b in &f.blocks {
            for inst in &b.insts {
                if let MirInst::ConstInt { dst, val, ty: PrimType::U64 } = *inst {
                    if dst == end { end_defs += 1; end_const = Some(val); }
                } else {
                    for_each_mir_def(inst, |d| { if d == end { end_defs += 1; end_const = None; } });
                }
            }
        }
        if end_defs == 1 && end_const.is_some_and(|v| v < min_lanes) {
            return None;
        }
    }
    let start_is_zero = preheader_sets_iv_zero(f, preheader_bb, iv, start);

    // P0-2 / F06: Collect all non-IV VRegs defined in `body_bb` and reject:
    // (1) ANY loop-carried read-before-def inside `body_bb` (e.g. `y = s[i] + y;`),
    // (2) ANY duplicate definition of the same VReg inside `body_bb`,
    // (3) ANY live-out use of a body-defined VReg in ANY block outside `body_bb` (e.g. `return y;`).
    let mut body_defs: HashSet<VReg> = HashSet::new();
    let mut body_const_floats: HashMap<VReg, u64> = HashMap::new();
    for inst in &bblk.insts {
        let (def, _) = mir_inst_def_uses(inst);
        if let Some(d) = def {
            if d != iv {
                if !body_defs.insert(d) {
                    return None; // duplicate non-IV def inside body
                }
                if let MirInst::ConstFloat { ty, bits, .. } = *inst {
                    if ty == elem {
                        body_const_floats.insert(d, bits);
                    }
                }
            }
        }
    }
    {
        let mut defined_so_far: HashSet<VReg> = HashSet::new();
        for inst in &bblk.insts {
            let (def, uses) = mir_inst_def_uses(inst);
            for u in uses {
                if u != iv && body_defs.contains(&u) && !defined_so_far.contains(&u) {
                    return None; // P0-2: loop-carried scalar recurrence!
                }
            }
            if let Some(d) = def {
                if d != iv {
                    defined_so_far.insert(d);
                }
            }
        }
    }
    for blk in &f.blocks {
        if blk.id == body_bb { continue; }
        for inst in &blk.insts {
            let (_, uses) = mir_inst_def_uses(inst);
            if uses.iter().any(|u| body_defs.contains(u)) {
                return None; // P0-2: body-defined VReg is live-out outside loop!
            }
        }
        if mir_term_uses(&blk.term).iter().any(|u| body_defs.contains(u)) {
            return None; // P0-2: body-defined VReg escapes via terminator (e.g. Return)!
        }
    }

    let const_ones = collect_single_def_ones(f);
    let mut vec_vregs = HashSet::new();
    let mut copy_alias: HashMap<VReg, VReg> = HashMap::new();
    // Affine index map inside body: `idx_vreg -> (inv_off_vreg, is_wrapping)`
    let mut affine_idx: HashMap<VReg, (VReg, bool)> = HashMap::new();
    let resolve = |r: VReg, map: &HashMap<VReg, VReg>| -> VReg { *map.get(&r).unwrap_or(&r) };
    let mut ops = Vec::new();
    let mut mem_reads: Vec<(VReg, Option<u32>, Option<VReg>, AliasClass)> = Vec::new();
    let mut mem_writes: Vec<(VReg, Option<u32>, Option<VReg>, AliasClass)> = Vec::new();
    let mut bounds_checks: Vec<(VReg, Option<VReg>)> = Vec::new();
    let mut bounds_seen: HashSet<(VReg, Option<VReg>)> = HashSet::new();
    let mut has_store = false;
    let mut iv_next: Option<VReg> = None;
    let mut iv_updated = false;

    for inst in &bblk.insts {
        match inst {
            MirInst::Load { dst, base, index, elem: e, col, bounds, alias, .. }
                if *e == elem && matches!(bounds, BoundsProof::StaticProven | BoundsProof::RuntimeChecked) =>
            {
                let (off_opt, is_wrap) = if *index == iv {
                    (None, false)
                } else if let Some(&(off_v, w)) = affine_idx.get(index) {
                    (Some(off_v), w)
                } else {
                    return None;
                };
                if *bounds == BoundsProof::RuntimeChecked {
                    if is_wrap && !start_is_zero { return None; }
                    if bounds_seen.insert((*base, off_opt)) {
                        bounds_checks.push((*base, off_opt));
                    }
                }
                vec_vregs.insert(*dst);
                mem_reads.push((*base, *col, off_opt, *alias));
                ops.push(VecOp::Load { dst: *dst, base: *base, col: *col, off: off_opt });
            }
            MirInst::Store { base, index, val, elem: e, col, bounds, alias, .. }
                if *e == elem
                    && matches!(bounds, BoundsProof::StaticProven | BoundsProof::RuntimeChecked)
                    && vec_vregs.contains(&resolve(*val, &copy_alias)) =>
            {
                let (off_opt, is_wrap) = if *index == iv {
                    (None, false)
                } else if let Some(&(off_v, w)) = affine_idx.get(index) {
                    (Some(off_v), w)
                } else {
                    return None;
                };
                if *bounds == BoundsProof::RuntimeChecked {
                    if is_wrap && !start_is_zero { return None; }
                    if bounds_seen.insert((*base, off_opt)) {
                        bounds_checks.push((*base, off_opt));
                    }
                }
                let v = resolve(*val, &copy_alias);
                has_store = true;
                mem_writes.push((*base, *col, off_opt, *alias));
                ops.push(VecOp::Store { base: *base, col: *col, off: off_opt, val: v });
            }
            MirInst::Binary { dst, op, lhs, rhs, ty, .. }
                if *ty == elem && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) =>
            {
                let l = resolve(*lhs, &copy_alias);
                let r = resolve(*rhs, &copy_alias);
                if !vec_vregs.contains(&l) && !vec_vregs.contains(&r) { return None; }
                if !vec_vregs.contains(&l) {
                    if l == iv || (body_defs.contains(&l) && !body_const_floats.contains_key(&l))
                        || f.vreg_types.get(l as usize) != Some(&MirType::Prim(elem))
                    {
                        return None;
                    }
                    ops.push(VecOp::BroadcastScalar { dst: l, src: l });
                    vec_vregs.insert(l);
                }
                if !vec_vregs.contains(&r) {
                    if r == iv || (body_defs.contains(&r) && !body_const_floats.contains_key(&r))
                        || f.vreg_types.get(r as usize) != Some(&MirType::Prim(elem))
                    {
                        return None;
                    }
                    ops.push(VecOp::BroadcastScalar { dst: r, src: r });
                    vec_vregs.insert(r);
                }
                vec_vregs.insert(*dst);
                ops.push(VecOp::Bin { dst: *dst, op: *op, lhs: l, rhs: r });
            }
            MirInst::Copy { dst, src, ty } if *ty == MirType::Prim(elem) => {
                let s = resolve(*src, &copy_alias);
                if vec_vregs.contains(&s) {
                    copy_alias.insert(*dst, s);
                    vec_vregs.insert(*dst);
                } else {
                    return None;
                }
            }
            // R3-5: Recognize exact `iv = iv +% 1` recurrence FIRST, or loop-invariant affine index `off + iv`!
            MirInst::ConstInt { dst, val: 1, ty: PrimType::U64 } if const_ones.contains(dst) => {}
            MirInst::Binary { dst, op: op @ (BinOp::Add | BinOp::AddWrap), lhs, rhs, ty: PrimType::U64, .. } => {
                if *lhs == iv && const_ones.contains(rhs) && !iv_updated {
                    if *dst == iv { iv_updated = true; } else { iv_next = Some(*dst); }
                } else if *dst != iv && *lhs == iv && *rhs != iv && !body_defs.contains(rhs) {
                    affine_idx.insert(*dst, (*rhs, *op == BinOp::AddWrap));
                } else if *dst != iv && *rhs == iv && *lhs != iv && !body_defs.contains(lhs) {
                    affine_idx.insert(*dst, (*lhs, *op == BinOp::AddWrap));
                } else {
                    return None;
                }
            }
            MirInst::Copy { dst, src, .. } if *dst == iv && iv_next == Some(*src) && !iv_updated => {
                iv_updated = true;
            }
            MirInst::Copy { dst, src, ty: MirType::Prim(PrimType::U64) } if affine_idx.contains_key(src) => {
                let ent = affine_idx[src];
                affine_idx.insert(*dst, ent);
            }
            MirInst::ConstFloat { dst, ty, .. } if *ty == elem => {
                ops.push(VecOp::BroadcastScalar { dst: *dst, src: *dst });
                vec_vregs.insert(*dst);
            }
            _ => return None,
        }
    }

    if !has_store || !iv_updated || ops.len() > 40 { return None; }

    // F17.a: Reject vectorization if distinct `(base, col, off)` count exceeds 8 GPR pointer budget!
    let mut distinct_cols: HashSet<VecMemKey> = HashSet::new();
    for op in &ops {
        match op {
            VecOp::Load { base, col, off, .. } | VecOp::Store { base, col, off, .. } => {
                distinct_cols.insert((*base, *col, *off));
            }
            _ => {}
        }
    }
    if distinct_cols.len() > 8 { return None; }

    // X86-005: General `@fast_math`-gated DAG FMA / FMSUB / FNMADD fusion + FMA-chain leaf reassociation!
    // Without `@fast_math`, strict IEEE-754 bit-exact separate ops are preserved untouched.
    let mut fused = ops;
    if f.fast_math {
        let mut use_cnt: HashMap<VReg, usize> = HashMap::new();
        let mut mul_defs: HashMap<VReg, (usize, VReg, VReg)> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            match op {
                VecOp::Store { val, .. } => *use_cnt.entry(*val).or_default() += 1,
                VecOp::Bin { dst, op: bop, lhs, rhs } => {
                    *use_cnt.entry(*lhs).or_default() += 1;
                    *use_cnt.entry(*rhs).or_default() += 1;
                    if *bop == BinOp::Mul {
                        mul_defs.insert(*dst, (idx, *lhs, *rhs));
                    }
                }
                _ => {}
            }
        }
        let mut dead_idx: HashSet<usize> = HashSet::new();
        let mut next_ops: Vec<Option<VecOp>> = fused.into_iter().map(Some).collect();
        for idx in 0..next_ops.len() {
            let repl = if let Some(VecOp::Bin { dst, op: bop, lhs, rhs }) = next_ops[idx].clone() {
                match bop {
                    BinOp::Add => {
                        if let Some(&(mi, a, b)) = mul_defs.get(&rhs) {
                            if use_cnt.get(&rhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::Fma { dst, kind: FmaKind::Fma, a, b, c: lhs })
                            } else { None }
                        } else if let Some(&(mi, a, b)) = mul_defs.get(&lhs) {
                            if use_cnt.get(&lhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::Fma { dst, kind: FmaKind::Fma, a, b, c: rhs })
                            } else { None }
                        } else { None }
                    }
                    BinOp::Sub => {
                        if let Some(&(mi, a, b)) = mul_defs.get(&lhs) {
                            if use_cnt.get(&lhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::Fma { dst, kind: FmaKind::Fmsub, a, b, c: rhs })
                            } else { None }
                        } else if let Some(&(mi, a, b)) = mul_defs.get(&rhs) {
                            if use_cnt.get(&rhs).copied().unwrap_or(0) == 1 && !dead_idx.contains(&mi) {
                                dead_idx.insert(mi);
                                Some(VecOp::Fma { dst, kind: FmaKind::Fnmadd, a, b, c: lhs })
                            } else { None }
                        } else { None }
                    }
                    _ => None,
                }
            } else { None };
            if let Some(new_op) = repl {
                next_ops[idx] = Some(new_op);
            }
        }
        fused = next_ops
            .into_iter()
            .enumerate()
            .filter_map(|(i, o)| if dead_idx.contains(&i) { None } else { o })
            .collect();

        let mut use_cnt2: HashMap<VReg, usize> = HashMap::new();
        let mut def_pos: HashMap<VReg, usize> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            match op {
                VecOp::Load { dst, .. } | VecOp::BroadcastScalar { dst, .. } => { def_pos.insert(*dst, idx); }
                VecOp::Store { val, .. } => *use_cnt2.entry(*val).or_default() += 1,
                VecOp::Bin { dst, lhs, rhs, .. } => {
                    def_pos.insert(*dst, idx);
                    *use_cnt2.entry(*lhs).or_default() += 1;
                    *use_cnt2.entry(*rhs).or_default() += 1;
                }
                VecOp::Fma { dst, a, b, c, .. } => {
                    def_pos.insert(*dst, idx);
                    *use_cnt2.entry(*a).or_default() += 1;
                    *use_cnt2.entry(*b).or_default() += 1;
                    *use_cnt2.entry(*c).or_default() += 1;
                }
            }
        }
        let mut remap: HashMap<VReg, VReg> = HashMap::new();
        let mut remove_sub: HashSet<usize> = HashSet::new();
        let mut leaf_rewrites: HashMap<usize, VecOp> = HashMap::new();
        for (idx, op) in fused.iter().enumerate() {
            if let VecOp::Bin { dst, op: BinOp::Sub, lhs, rhs } = *op {
                let mut cur = lhs;
                let mut steps = 0usize;
                let mut leaf_idx: Option<(usize, VReg, VReg, VReg)> = None;
                while steps < 8 {
                    if use_cnt2.get(&cur).copied().unwrap_or(0) != 1 { break; }
                    let Some(&ci) = def_pos.get(&cur) else { break; };
                    if leaf_rewrites.contains_key(&ci) { break; }
                    match fused[ci] {
                        VecOp::Fma { kind: FmaKind::Fma, c, .. } => {
                            cur = c;
                            steps += 1;
                        }
                        VecOp::Bin { dst: ld, op: BinOp::Mul, lhs: a, rhs: b } if steps > 0 => {
                            leaf_idx = Some((ci, ld, a, b));
                            break;
                        }
                        _ => break,
                    }
                }
                if let Some((li, ld, a, b)) = leaf_idx {
                    let rhs_def_before = def_pos.get(&rhs).map(|&rp| rp < li).unwrap_or(true);
                    if rhs_def_before {
                        leaf_rewrites.insert(li, VecOp::Fma { dst: ld, kind: FmaKind::Fmsub, a, b, c: rhs });
                        remap.insert(dst, lhs);
                        remove_sub.insert(idx);
                    }
                }
            }
        }
        if !remove_sub.is_empty() {
            let resolve_r = |mut v: VReg, rm: &HashMap<VReg, VReg>| -> VReg {
                while let Some(&n) = rm.get(&v) { v = n; }
                v
            };
            fused = fused
                .into_iter()
                .enumerate()
                .filter_map(|(i, op)| {
                    if remove_sub.contains(&i) { return None; }
                    let op = leaf_rewrites.remove(&i).unwrap_or(op);
                    Some(match op {
                        VecOp::Store { base, col, off, val } => VecOp::Store { base, col, off, val: resolve_r(val, &remap) },
                        VecOp::Bin { dst, op: bop, lhs, rhs } => VecOp::Bin {
                            dst, op: bop, lhs: resolve_r(lhs, &remap), rhs: resolve_r(rhs, &remap),
                        },
                        VecOp::Fma { dst, kind, a, b, c } => VecOp::Fma {
                            dst, kind, a: resolve_r(a, &remap), b: resolve_r(b, &remap), c: resolve_r(c, &remap),
                        },
                        other => other,
                    })
                })
                .collect();
        }
        let first_store = fused.iter().position(|o| matches!(o, VecOp::Store { .. })).unwrap_or(fused.len());
        let mut pinned_loads: Vec<(VReg, VecOp)> = Vec::new();
        let mut remaining: Vec<VecOp> = Vec::with_capacity(fused.len());
        for (idx, op) in fused.into_iter().enumerate() {
            if idx < first_store {
                if let VecOp::Load { dst, .. } = op {
                    pinned_loads.push((dst, op));
                    continue;
                }
            }
            remaining.push(op);
        }
        let mut scheduled = Vec::with_capacity(remaining.len() + pinned_loads.len());
        for op in remaining {
            let mut needed: Vec<VReg> = Vec::new();
            match &op {
                VecOp::Store { val, .. } => needed.push(*val),
                VecOp::Bin { lhs, rhs, .. } => { needed.push(*lhs); needed.push(*rhs); }
                VecOp::Fma { a, b, c, .. } => { needed.push(*a); needed.push(*b); needed.push(*c); }
                _ => {}
            }
            let mut i = 0;
            while i < pinned_loads.len() {
                if needed.contains(&pinned_loads[i].0) {
                    let (_, load_op) = pinned_loads.remove(i);
                    scheduled.push(load_op);
                } else {
                    i += 1;
                }
            }
            scheduled.push(op);
        }
        for (_, load_op) in pinned_loads {
            scheduled.push(load_op);
        }
        fused = scheduled;
    }

    // Classify every `(write_mem, other_mem)` pair using prover `AliasClass` + dominating `DisjointCheck`
    // + Law 3 entry `inout` parameter exclusivity. When `wb == ob && wc == oc && off_w != off_o`
    // (same buffer at different affine row offsets, e.g. `dtrsm` `B[row_i + j]` vs `B[row_k + j]`),
    // ALWAYS require a runtime overlap guard!
    let mut disjoint_pairs: HashSet<(VReg, VReg)> = HashSet::new();
    let dom_bbs = compute_dominators_of(f, header);
    for &dbb in &dom_bbs {
        if let Some(blk) = f.blocks.get(dbb as usize) {
            for inst in &blk.insts {
                if let MirInst::DisjointCheck { a, b, .. } = *inst {
                    disjoint_pairs.insert((a, b));
                    disjoint_pairs.insert((b, a));
                }
            }
        }
    }
    for (i, pi) in f.params.iter().enumerate() {
        let pi_buf = matches!(pi.ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. });
        if !pi_buf { continue; }
        for (j, pj) in f.params.iter().enumerate() {
            if i == j { continue; }
            let pj_buf = matches!(pj.ty, MirType::Slice { .. } | MirType::MutSlice { .. } | MirType::Table { .. });
            if pj_buf && (pi.is_inout || pj.is_inout) {
                disjoint_pairs.insert((pi.vreg, pj.vreg));
                disjoint_pairs.insert((pj.vreg, pi.vreg));
            }
        }
    }

    let mut overlap_guards: Vec<(VecMemKey, VecMemKey)> = Vec::new();
    let mut guard_seen: HashSet<(VecMemKey, VecMemKey)> = HashSet::new();
    for &(wb, wc, wo, wa) in &mem_writes {
        for &(ob, oc, oo, oa) in mem_reads.iter().chain(mem_writes.iter()) {
            if wb == ob && wc == oc && wo == oo {
                continue; // Exact same element index `base[off + iv]` (zero loop-carried dep!)
            }
            if wb == ob && wc != oc {
                continue; // Distinct columns of same SoA Table!
            }
            let statically_disjoint = if wb == ob {
                false // Same slice/col with different affine offsets -> runtime overlap guard!
            } else if disjoint_pairs.contains(&(wb, ob)) {
                true
            } else {
                match (wa, oa) {
                    (AliasClass::NoAlias(id_w), AliasClass::NoAlias(id_o)) => id_w != id_o,
                    _ => false,
                }
            };
            if !statically_disjoint {
                let k1 = ((wb, wc, wo), (ob, oc, oo));
                let k2 = ((ob, oc, oo), (wb, wc, wo));
                if !guard_seen.contains(&k1) && !guard_seen.contains(&k2) {
                    guard_seen.insert(k1);
                    overlap_guards.push(k1);
                }
            }
        }
    }

    // Strict non-modulo vector register budget check with dead-register recycling BEFORE accepting vectorization!
    let max_vregs: usize = if cpu == CpuTarget::Avx512 && overlap_guards.is_empty() { 32 } else { 16 };
    plan_vec_loop_regs(&fused, max_vregs)?;

    Some(VecLoopInfo {
        body_bb,
        exit_bb,
        iv,
        end,
        elem,
        body_ops: fused,
        const_floats: body_const_floats,
        bounds_checks,
        overlap_guards,
    })
}

fn emit_vectorized_f32_loop(
    asm: &mut X86Asm,
    _f: &MirFn,
    layout: &FnLayout,
    info: &VecLoopInfo,
    cpu: CpuTarget,
    bb_labels: &[usize],
) -> Result<(), String> {
    let is_f64 = info.elem == PrimType::F64;
    let elem_bytes: i32 = if is_f64 { 8 } else { 4 };
    let elem_shift: u8 = if is_f64 { 3 } else { 2 };
    let lanes: i32 = match (cpu, is_f64) {
        (CpuTarget::Avx512, false) => 16,
        (CpuTarget::Avx512, true) => 8,
        (_, false) => 8,
        (_, true) => 4,
    };
    let max_vregs: usize = if cpu == CpuTarget::Avx512 && info.overlap_guards.is_empty() { 32 } else { 16 };

    let (vreg_to_vec, bcast_vregs, n_bcast, next_vec) = plan_vec_loop_regs(&info.body_ops, max_vregs)
        .ok_or_else(|| "vector loop register budget exceeded".to_string())?;

    let ptr_regs = [Reg::R8, Reg::R9, Reg::R10, Reg::R11, Reg::R12, Reg::R14, Reg::R15, Reg::R13];
    let mut col_to_gpr: HashMap<VecMemKey, Reg> = HashMap::new();

    // Broadcast loop-invariant scalars & body ConstFloats into their assigned vector registers
    let mut emitted_bcast: HashSet<VReg> = HashSet::new();
    for op in &info.body_ops {
        if let VecOp::BroadcastScalar { dst, src } = op {
            if emitted_bcast.insert(*dst) {
                let vr = vreg_to_vec[dst];
                if let Some(&bits) = info.const_floats.get(src) {
                    asm.mov_ri64(Reg::Rax, bits);
                    if is_f64 { asm.movq_x_r(vr, Reg::Rax); } else { asm.movd_x_r(vr, Reg::Rax); }
                } else {
                    let sx = layout.read_xmm(asm, *src, is_f64, vr);
                    if sx != vr {
                        if is_f64 { asm.movsd_rr(vr, sx); } else { asm.movss_rr(vr, sx); }
                    }
                }
                match (cpu == CpuTarget::Avx512, is_f64) {
                    (true, false) => asm.vbroadcastss_zmm(vr, vr),
                    (true, true) => asm.vbroadcastsd_zmm(vr, vr),
                    (false, false) => asm.vbroadcastss_ymm(vr, vr),
                    (false, true) => asm.vbroadcastsd_ymm(vr, vr),
                }
            }
        }
    }

    // Load column base pointers (shifted by affine `off * elem_bytes` if present) into pinned pointer GPRs
    for op in &info.body_ops {
        match op {
            VecOp::Load { base, col, off, .. } | VecOp::Store { base, col, off, .. } => {
                let key = (*base, *col, *off);
                if !col_to_gpr.contains_key(&key) {
                    let r = ptr_regs[col_to_gpr.len() % ptr_regs.len()];
                    load_base_ptr(asm, layout, *base, *col, r);
                    if let Some(off_vr) = *off {
                        let off_r = layout.read_gpr(asm, off_vr, Reg::Rax);
                        if off_r != Reg::Rax { asm.mov_rr(Reg::Rax, off_r); }
                        asm.shift_imm(4, Reg::Rax, elem_shift, true);
                        asm.add_rr(r, Reg::Rax);
                    }
                    col_to_gpr.insert(key, r);
                }
            }
            _ => {}
        }
    }

    // R3-4 (F15.a) + Wave-27: Parallel-safe staging of (iv -> Rbx, end -> Rsi) so neither can clobber the other!
    let mut bound_moves: Vec<(Reg, Reg)> = Vec::with_capacity(2);
    if let Some(r) = layout.reg_map[info.iv as usize] { bound_moves.push((Reg::Rbx, r)); }
    if let Some(r) = layout.reg_map[info.end as usize] { bound_moves.push((Reg::Rsi, r)); }
    emit_parallel_moves(asm, &bound_moves, Reg::Rax);
    if layout.reg_map[info.iv as usize].is_none() {
        let iv_r = layout.read_gpr(asm, info.iv, Reg::Rbx);
        if iv_r != Reg::Rbx { asm.mov_rr(Reg::Rbx, iv_r); }
    }
    if layout.reg_map[info.end as usize].is_none() {
        let end_r = layout.read_gpr(asm, info.end, Reg::Rsi);
        if end_r != Reg::Rsi { asm.mov_rr(Reg::Rsi, end_r); }
    }

    // 2× Unrolled Vector Main Loop on BOTH AVX-512 (32 f32 / 16 f64 per iter) AND AVX2 (16 f32 / 8 f64)!
    let n_non_bcast = next_vec.saturating_sub(n_bcast);
    let can_unroll2 = (n_bcast as usize + 2 * n_non_bcast as usize) <= max_vregs;
    let copy2_delta: u8 = if cpu == CpuTarget::Avx512 && next_vec <= 16 && max_vregs >= 32 { 16 } else { n_non_bcast };
    let unroll2_disp: i32 = lanes * elem_bytes;
    let unroll2_lbl = asm.new_label();
    let vec_loop_lbl = asm.new_label();
    let tail_lbl = asm.new_label();
    let scalar_fallback_lbl = asm.new_label();
    let done_lbl = asm.new_label();
    let zero_trip_lbl = asm.new_label();
    let bounds_trap_lbl = asm.new_label();

    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, zero_trip_lbl);

    // Wave-27 (`X86-027` P0-1): Hoisted O(1) preheader range check for any `RuntimeChecked` loads/stores!
    for &(base, off_opt) in &info.bounds_checks {
        let &loff = layout.len_slot.get(&base)
            .ok_or_else(|| "F15: missing len_slot for hoisted vector loop bounds check".to_string())?;
        asm.mov_load64(Reg::Rdx, Reg::Rbp, loff);
        if let Some(off_vr) = off_opt {
            let off_r = layout.read_gpr(asm, off_vr, Reg::Rax);
            asm.cmp_rr(off_r, Reg::Rdx);
            asm.jcc(Cond::A, bounds_trap_lbl);
            asm.sub_rr(Reg::Rdx, off_r);
        }
        asm.cmp_rr(Reg::Rdx, Reg::Rsi);
        asm.jcc(Cond::B, bounds_trap_lbl);
    }

    if !info.overlap_guards.is_empty() {
        asm.mov_rr(Reg::Rcx, Reg::Rsi);
        asm.sub_rr(Reg::Rcx, Reg::Rbx);
        asm.shift_imm(4, Reg::Rcx, elem_shift, true);
        for &(w_col, m_col) in &info.overlap_guards {
            let pw = col_to_gpr[&w_col];
            let pm = col_to_gpr[&m_col];
            asm.mov_rr(Reg::Rax, pw);
            asm.sub_rr(Reg::Rax, pm);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::B, scalar_fallback_lbl);
            asm.neg_r(Reg::Rax, true);
            asm.cmp_rr(Reg::Rax, Reg::Rcx);
            asm.jcc(Cond::B, scalar_fallback_lbl);
        }
    }

    // X86-005 + Wave-27: Byte-scaled index (`scale = 1`, `rbx = iv * elem_bytes`, `rdx = end * elem_bytes`)
    // with 4× ZMM unroll (256B / 64 f32 / 32 f64 per iter!) when AVX-512 register budget allows!
    let vec_bytes: i32 = lanes * elem_bytes;
    let unroll2_bytes: i32 = vec_bytes * 2;
    let unroll4_bytes: i32 = vec_bytes * 4;
    let can_unroll4 = cpu == CpuTarget::Avx512
        && info.overlap_guards.is_empty()
        && n_non_bcast > 0
        && (n_bcast as usize + 4 * n_non_bcast as usize) <= 32;
    asm.shift_imm(4, Reg::Rbx, elem_shift, true);
    asm.mov_rr(Reg::Rdx, Reg::Rsi);
    asm.shift_imm(4, Reg::Rdx, elem_shift, true);

    if can_unroll4 {
        let u4_lbl = asm.new_label();
        let u4_skip = asm.new_label();
        asm.mov_rr(Reg::Rax, Reg::Rdx);
        asm.sub_rr(Reg::Rax, Reg::Rbx);
        asm.cmp_ri32(Reg::Rax, unroll4_bytes);
        asm.jcc(Cond::B, u4_skip);
        asm.mov_rr(Reg::Rdi, Reg::Rdx);
        asm.sub_ri32(Reg::Rdi, unroll4_bytes);
        asm.align16_anchor();
        asm.bind_label(u4_lbl);
        let regk = |vr: &VReg, k: u8| -> u8 {
            let base = vreg_to_vec[vr];
            if bcast_vregs.contains(vr) { base } else { base + k * n_non_bcast }
        };
        for op in &info.body_ops {
            match op {
                VecOp::Load { dst, base, col, off } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    for k in 0u8..4u8 {
                        let d = (k as i32) * vec_bytes;
                        if is_f64 {
                            asm.vmovpd_load_sib_scale_zmm(regk(dst, k), p, Reg::Rbx, 1, d, false, 0, false);
                        } else {
                            let _ = asm.vmov_load_sib_scale_zmm(regk(dst, k), p, Reg::Rbx, 1, d, false, 0, false);
                        }
                    }
                }
                VecOp::Store { base, col, off, val } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    for k in 0u8..4u8 {
                        let d = (k as i32) * vec_bytes;
                        if is_f64 {
                            asm.vmovpd_store_sib_scale_zmm(p, Reg::Rbx, 1, d, regk(val, k), false, 0);
                        } else {
                            let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, d, regk(val, k), false, 0);
                        }
                    }
                }
                VecOp::Bin { dst, op, lhs, rhs } => {
                    let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                    for k in 0u8..4u8 {
                        if is_f64 {
                            asm.vpd_bin_zmm(opc, regk(dst, k), regk(lhs, k), regk(rhs, k));
                        } else {
                            asm.vps_bin_zmm(opc, regk(dst, k), regk(lhs, k), regk(rhs, k));
                        }
                    }
                }
                VecOp::Fma { dst, kind, a, b, c } => {
                    for k in 0u8..4u8 {
                        emit_vec_fma_op(asm, cpu, is_f64, false, *kind, regk(dst, k), regk(a, k), regk(b, k), regk(c, k));
                    }
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, unroll4_bytes);
        asm.cmp_rr(Reg::Rbx, Reg::Rdi);
        asm.jcc(Cond::Be, u4_lbl);
        asm.bind_label(u4_skip);
    }

    if can_unroll2 {
        let u2_skip = asm.new_label();
        asm.mov_rr(Reg::Rax, Reg::Rdx);
        asm.sub_rr(Reg::Rax, Reg::Rbx);
        asm.cmp_ri32(Reg::Rax, unroll2_bytes);
        asm.jcc(Cond::B, u2_skip);
        asm.mov_rr(Reg::Rdi, Reg::Rdx);
        asm.sub_ri32(Reg::Rdi, unroll2_bytes);
        asm.align16_anchor();
        asm.bind_label(unroll2_lbl);
        let reg2 = |vr: &VReg| -> u8 {
            let base = vreg_to_vec[vr];
            if bcast_vregs.contains(vr) { base } else { base + copy2_delta }
        };
        for op in &info.body_ops {
            match op {
                VecOp::Load { dst, base, col, off } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if cpu == CpuTarget::Avx512 {
                        if is_f64 {
                            asm.vmovpd_load_sib_scale_zmm(vreg_to_vec[dst], p, Reg::Rbx, 1, 0, false, 0, false);
                            asm.vmovpd_load_sib_scale_zmm(reg2(dst), p, Reg::Rbx, 1, unroll2_disp, false, 0, false);
                        } else {
                            let _ = asm.vmov_load_sib_scale_zmm(vreg_to_vec[dst], p, Reg::Rbx, 1, 0, false, 0, false);
                            let _ = asm.vmov_load_sib_scale_zmm(reg2(dst), p, Reg::Rbx, 1, unroll2_disp, false, 0, false);
                        }
                    } else {
                        let _ = asm.vmov_load_sib_scale_ymm(vreg_to_vec[dst], p, Reg::Rbx, 1, 0);
                        let _ = asm.vmov_load_sib_scale_ymm(reg2(dst), p, Reg::Rbx, 1, unroll2_disp);
                    }
                }
                VecOp::Store { base, col, off, val } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if cpu == CpuTarget::Avx512 {
                        if is_f64 {
                            asm.vmovpd_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, vreg_to_vec[val], false, 0);
                            asm.vmovpd_store_sib_scale_zmm(p, Reg::Rbx, 1, unroll2_disp, reg2(val), false, 0);
                        } else {
                            let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, vreg_to_vec[val], false, 0);
                            let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, unroll2_disp, reg2(val), false, 0);
                        }
                    } else {
                        let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, 0, vreg_to_vec[val]);
                        let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, unroll2_disp, reg2(val));
                    }
                }
                VecOp::Bin { dst, op, lhs, rhs } => {
                    let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                    match (cpu == CpuTarget::Avx512, is_f64) {
                        (true, false) => {
                            asm.vps_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                            asm.vps_bin_zmm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                        }
                        (true, true) => {
                            asm.vpd_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                            asm.vpd_bin_zmm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                        }
                        (false, false) => {
                            asm.vps_bin_ymm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                            asm.vps_bin_ymm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                        }
                        (false, true) => {
                            asm.vpd_bin_ymm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                            asm.vpd_bin_ymm(opc, reg2(dst), reg2(lhs), reg2(rhs));
                        }
                    }
                }
                VecOp::Fma { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, is_f64, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                    emit_vec_fma_op(asm, cpu, is_f64, false, *kind, reg2(dst), reg2(a), reg2(b), reg2(c));
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, unroll2_bytes);
        asm.cmp_rr(Reg::Rbx, Reg::Rdi);
        asm.jcc(Cond::Be, unroll2_lbl);
        asm.bind_label(u2_skip);
    }

    // 1× Vector Loop (scale = 1 byte offset)
    let tail_convert_lbl = asm.new_label();
    asm.mov_rr(Reg::Rax, Reg::Rdx);
    asm.sub_rr(Reg::Rax, Reg::Rbx);
    asm.cmp_ri32(Reg::Rax, vec_bytes);
    asm.jcc(Cond::B, tail_convert_lbl);
    asm.mov_rr(Reg::Rdi, Reg::Rdx);
    asm.sub_ri32(Reg::Rdi, vec_bytes);

    asm.align16_anchor();
    asm.bind_label(vec_loop_lbl);
    for op in &info.body_ops {
        match op {
            VecOp::Load { dst, base, col, off } => {
                let p = col_to_gpr[&(*base, *col, *off)];
                let v = vreg_to_vec[dst];
                if cpu == CpuTarget::Avx512 {
                    if is_f64 { asm.vmovpd_load_sib_scale_zmm(v, p, Reg::Rbx, 1, 0, false, 0, false); }
                    else { let _ = asm.vmov_load_sib_scale_zmm(v, p, Reg::Rbx, 1, 0, false, 0, false); }
                } else {
                    let _ = asm.vmov_load_sib_scale_ymm(v, p, Reg::Rbx, 1, 0);
                }
            }
            VecOp::Store { base, col, off, val } => {
                let p = col_to_gpr[&(*base, *col, *off)];
                let v = vreg_to_vec[val];
                if cpu == CpuTarget::Avx512 {
                    if is_f64 { asm.vmovpd_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, v, false, 0); }
                    else { let _ = asm.vmov_store_sib_scale_zmm(p, Reg::Rbx, 1, 0, v, false, 0); }
                } else {
                    let _ = asm.vmov_store_sib_scale_ymm(p, Reg::Rbx, 1, 0, v);
                }
            }
            VecOp::Bin { dst, op, lhs, rhs } => {
                let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                match (cpu == CpuTarget::Avx512, is_f64) {
                    (true, false) => asm.vps_bin_zmm(opc, d, l, r),
                    (true, true) => asm.vpd_bin_zmm(opc, d, l, r),
                    (false, false) => asm.vps_bin_ymm(opc, d, l, r),
                    (false, true) => asm.vpd_bin_ymm(opc, d, l, r),
                }
            }
            VecOp::Fma { dst, kind, a, b, c } => {
                emit_vec_fma_op(asm, cpu, is_f64, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
            }
            VecOp::BroadcastScalar { .. } => {}
        }
    }
    asm.add_ri32(Reg::Rbx, vec_bytes);
    asm.cmp_rr(Reg::Rbx, Reg::Rdi);
    asm.jcc(Cond::Be, vec_loop_lbl);

    // Convert byte offset back to element index before tail
    asm.bind_label(tail_convert_lbl);
    asm.shift_imm(5, Reg::Rbx, elem_shift, true);
    if cpu == CpuTarget::Avx2 {
        asm.vzeroupper();
    }

    // Tail handling (AVX-512 fault-suppressing `{k1}{z}` vs AVX2 exact scalar remainder)
    asm.bind_label(tail_lbl);
    asm.cmp_rr(Reg::Rbx, Reg::Rsi);
    asm.jcc(Cond::Ae, done_lbl);

    if cpu == CpuTarget::Avx512 {
        asm.mov_rr(Reg::Rcx, Reg::Rsi);
        asm.sub_rr(Reg::Rcx, Reg::Rbx);
        asm.mov_ri64(Reg::Rax, 1);
        asm.shift_cl(4, Reg::Rax, true);
        asm.sub_ri32(Reg::Rax, 1);
        asm.kmovw_kr(1, Reg::Rax);
        for op in &info.body_ops {
            match op {
                VecOp::Load { dst, base, col, off } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if is_f64 {
                        asm.vmovpd_load_sib_scale_zmm(vreg_to_vec[dst], p, Reg::Rbx, 8, 0, false, 1, true);
                    } else {
                        asm.vmovps_load_sib_zmm(vreg_to_vec[dst], p, Reg::Rbx, false, 1, true);
                    }
                }
                VecOp::Store { base, col, off, val } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if is_f64 {
                        asm.vmovpd_store_sib_scale_zmm(p, Reg::Rbx, 8, 0, vreg_to_vec[val], false, 1);
                    } else {
                        asm.vmovps_store_sib_zmm(p, Reg::Rbx, vreg_to_vec[val], false, 1);
                    }
                }
                VecOp::Bin { dst, op, lhs, rhs } => {
                    let opc = match op { BinOp::Add => 0x58, BinOp::Sub => 0x5C, BinOp::Mul => 0x59, _ => 0x5E };
                    if is_f64 {
                        asm.vpd_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                    } else {
                        asm.vps_bin_zmm(opc, vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                    }
                }
                VecOp::Fma { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, is_f64, false, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.jmp(done_lbl);
    }

    // Exact sequential scalar loop: used BOTH as AVX2 remainder tail AND as P0-01 overlap fallback!
    if cpu != CpuTarget::Avx512 || !info.overlap_guards.is_empty() {
        asm.bind_label(scalar_fallback_lbl);
        let scalar_lbl = asm.new_label();
        asm.bind_label(scalar_lbl);
        for op in &info.body_ops {
            match op {
                VecOp::Load { dst, base, col, off } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if is_f64 { asm.movsd_load_sib(vreg_to_vec[dst], p, Reg::Rbx); }
                    else { asm.movss_load_sib(vreg_to_vec[dst], p, Reg::Rbx); }
                }
                VecOp::Store { base, col, off, val } => {
                    let p = col_to_gpr[&(*base, *col, *off)];
                    if is_f64 { asm.movsd_store_sib(p, Reg::Rbx, vreg_to_vec[val]); }
                    else { asm.movss_store_sib(p, Reg::Rbx, vreg_to_vec[val]); }
                }
                VecOp::Bin { dst, op, lhs, rhs } => {
                    let (d, l, r) = (vreg_to_vec[dst], vreg_to_vec[lhs], vreg_to_vec[rhs]);
                    if d == r && d != l && matches!(op, BinOp::Add | BinOp::Mul) {
                        match (is_f64, op) {
                            (true, BinOp::Add) => asm.addsd(d, l),
                            (true, _) => asm.mulsd(d, l),
                            (false, BinOp::Add) => asm.addss(d, l),
                            (false, _) => asm.mulss(d, l),
                        }
                    } else {
                        if d != l {
                            if is_f64 { asm.movsd_rr(d, l); } else { asm.movss_rr(d, l); }
                        }
                        match (is_f64, op) {
                            (true, BinOp::Add) => asm.addsd(d, r),
                            (true, BinOp::Sub) => asm.subsd(d, r),
                            (true, BinOp::Mul) => asm.mulsd(d, r),
                            (true, _) => asm.divsd(d, r),
                            (false, BinOp::Add) => asm.addss(d, r),
                            (false, BinOp::Sub) => asm.subss(d, r),
                            (false, BinOp::Mul) => asm.mulss(d, r),
                            (false, _) => asm.divss(d, r),
                        }
                    }
                }
                VecOp::Fma { dst, kind, a, b, c } => {
                    emit_vec_fma_op(asm, cpu, is_f64, true, *kind, vreg_to_vec[dst], vreg_to_vec[a], vreg_to_vec[b], vreg_to_vec[c]);
                }
                VecOp::BroadcastScalar { .. } => {}
            }
        }
        asm.add_ri32(Reg::Rbx, 1);
        asm.cmp_rr(Reg::Rbx, Reg::Rsi);
        asm.jcc(Cond::B, scalar_lbl);
    }

    asm.bind_label(done_lbl);
    layout.write_gpr(asm, info.iv, Reg::Rsi);
    asm.bind_label(zero_trip_lbl);
    asm.jmp(bb_labels[info.exit_bb as usize]);
    if !info.bounds_checks.is_empty() {
        asm.bind_label(bounds_trap_lbl);
        asm.ud2();
    }
    Ok(())
}

// ========================================================================= //
// Wave-23 (#7): Hardware AES-NI + 4-Block VAES + PCLMULQDQ/VPCLMULQDQ GHASH
//               with Runtime `--cpu dispatch` & Pure Scalar 0-SIGILL Fallback
// ========================================================================= //

/// Helper: guard `vzeroupper` behind cached `.bss[16]` AVX2 bit (0) under `--cpu dispatch`
/// so pre-AVX baseline x86-64 CPUs NEVER execute `vzeroupper` (`0-SIGILL`!).
fn emit_vzeroupper_dispatch_safe(asm: &mut X86Asm, features: CpuFeatures, scratch: Reg) {
    if features.dispatch {
        let skip = asm.new_label();
        asm.mov_load64_rip_bss(scratch, 16);
        asm.alu_ri_w(4, scratch, 1, false); // bit 0 = AVX2 (also set whenever AVX-512 is set)
        asm.jcc(Cond::E, skip);
        asm.vzeroupper();
        asm.bind_label(skip);
    } else {
        asm.vzeroupper();
    }
}

/// Helper: load cached 11-bit runtime CPUID+XGETBV mask into `rax` (from `.bss[16]`).
fn emit_load_dispatch_caps_rax(asm: &mut X86Asm) {
    asm.emit_load_dispatch_caps_rax_preserve();
}

/// Pure baseline x86-64 scalar 1-block AES-128 round (`SubBytes -> ShiftRows -> [MixColumns] -> AddRoundKey`).
/// Preconditions: `rdi = state16`, `rsi = rkey16`, `r10 = aes_ro (SBOX at +0)`, `[rsp..rsp+32)` scratch.
/// Preserves `rdi, rsi, r10, rsp, rbp` and all callee-saved registers.
fn emit_aes_round_scalar_body(asm: &mut X86Asm, is_last: bool) {
    const SHIFT_SRC: [i32; 16] = [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11];
    for (i, &src_i) in SHIFT_SRC.iter().enumerate() {
        asm.movzx_load8_disp(Reg::Rax, Reg::Rdi, src_i);
        asm.mov_load_sib(Reg::Rax, Reg::R10, Reg::Rax, 1, 1);
        asm.mov_store8_disp(Reg::Rsp, i as i32, Reg::Rax);
    }
    if is_last {
        for i in 0..16i32 {
            asm.movzx_load8_disp(Reg::Rax, Reg::Rsp, i);
            asm.movzx_load8_disp(Reg::Rcx, Reg::Rsi, i);
            asm.xor_rr32(Reg::Rax, Reg::Rcx);
            asm.mov_store8_disp(Reg::Rdi, i, Reg::Rax);
        }
        return;
    }
    // Helper closure: compute `xtime(reg_a ^ reg_b) ^ reg_x ^ reg_y ^ reg_z ^ rkey[idx]` -> `[rdi + idx]`
    let emit_mix_byte = |asm: &mut X86Asm, idx: i32, ra: Reg, rb: Reg, rx: Reg, ry: Reg, rz: Reg| {
        asm.mov_rr32(Reg::Rax, ra);
        asm.xor_rr32(Reg::Rax, rb);
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.shift_imm(5, Reg::Rcx, 7, false);  // shr ecx, 7
        asm.neg_r(Reg::Rcx, false);            // neg ecx (0 or -1)
        asm.and_ri32(Reg::Rcx, 0x1b);          // ecx = 0 or 0x1b
        asm.shift_imm(4, Reg::Rax, 1, false);  // shl eax, 1
        asm.xor_rr32(Reg::Rax, Reg::Rcx);      // eax = xtime(ra ^ rb)
        asm.xor_rr32(Reg::Rax, rx);
        asm.xor_rr32(Reg::Rax, ry);
        asm.xor_rr32(Reg::Rax, rz);
        asm.movzx_load8_disp(Reg::Rcx, Reg::Rsi, idx);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.mov_store8_disp(Reg::Rdi, idx, Reg::Rax);
    };
    for c in 0..4i32 {
        let b = c * 4;
        asm.movzx_load8_disp(Reg::R8, Reg::Rsp, b);
        asm.movzx_load8_disp(Reg::R9, Reg::Rsp, b + 1);
        asm.movzx_load8_disp(Reg::R11, Reg::Rsp, b + 2);
        asm.movzx_load8_disp(Reg::Rdx, Reg::Rsp, b + 3);
        emit_mix_byte(asm, b,     Reg::R8,  Reg::R9,  Reg::R9,  Reg::R11, Reg::Rdx);
        emit_mix_byte(asm, b + 1, Reg::R9,  Reg::R11, Reg::R8,  Reg::R11, Reg::Rdx);
        emit_mix_byte(asm, b + 2, Reg::R11, Reg::Rdx, Reg::R8,  Reg::R9,  Reg::Rdx);
        emit_mix_byte(asm, b + 3, Reg::Rdx, Reg::R8,  Reg::R8,  Reg::R9,  Reg::R11);
    }
}

/// Lower `crypto::aes_enc` / `crypto::aes_enc_last` (AES-NI / `--cpu dispatch` / pure scalar).
#[allow(clippy::too_many_arguments)]
fn emit_aes_round(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    state: VReg,
    s_loff: i32,
    state_off: VReg,
    rkey: VReg,
    k_loff: i32,
    rkey_off: VReg,
    is_last: bool,
    ro_id: u32,
    features: CpuFeatures,
) {
    let ret_einval = asm.new_label();
    let done = asm.new_label();

    // Stage all 4 VRegs via permanently-reserved Rax to avoid any caller-saved operand clobber!
    asm.sub_ri32(Reg::Rsp, 64);
    let r_st = layout.read_gpr(asm, state, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 32, r_st);
    let r_so = layout.read_gpr(asm, state_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 40, r_so);
    let r_rk = layout.read_gpr(asm, rkey, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 48, r_rk);
    let r_ko = layout.read_gpr(asm, rkey_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 56, r_ko);

    // Bounds checks: state_off <= s_len && s_len - state_off >= 16; same for rkey
    asm.mov_load64(Reg::R8, Reg::Rsp, 40); // state_off
    asm.mov_load64(Reg::Rdx, Reg::Rbp, s_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::R9, Reg::Rsp, 56); // rkey_off
    asm.mov_load64(Reg::Rdx, Reg::Rbp, k_loff);
    asm.cmp_rr(Reg::R9, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R9);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
    asm.add_rr(Reg::Rdi, Reg::R8);
    asm.mov_load64(Reg::Rsi, Reg::Rsp, 48);
    asm.add_rr(Reg::Rsi, Reg::R9);

    if features.dispatch {
        let lbl_sw = asm.new_label();
        emit_load_dispatch_caps_rax(asm);
        asm.alu_ri_w(4, Reg::Rax, 512, false); // AES-NI bit 9
        asm.jcc(Cond::E, lbl_sw);
        asm.movdqu_load_disp_xmm(0, Reg::Rdi, 0);
        asm.movdqu_load_disp_xmm(1, Reg::Rsi, 0);
        if is_last { asm.aesenclast_xmm(0, 1); } else { asm.aesenc_xmm(0, 1); }
        asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 0);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);

        asm.bind_label(lbl_sw);
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_aes_round_scalar_body(asm, is_last);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else if features.aes {
        asm.movdqu_load_disp_xmm(0, Reg::Rdi, 0);
        asm.movdqu_load_disp_xmm(1, Reg::Rsi, 0);
        if is_last { asm.aesenclast_xmm(0, 1); } else { asm.aesenc_xmm(0, 1); }
        asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 0);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else {
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_aes_round_scalar_body(asm, is_last);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    }

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);
    asm.bind_label(done);
    asm.add_ri32(Reg::Rsp, 64);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Pure scalar AES-128 round-key step (`rdi = out16`, `rsi = prev16`, `r8 = rcon`, `r10 = SBOX`, `[rsp..rsp+16)` scratch).
fn emit_aes_keygen_scalar_body(asm: &mut X86Asm) {
    // t0 = SBOX[prev[13]] ^ rcon; t1 = SBOX[prev[14]]; t2 = SBOX[prev[15]]; t3 = SBOX[prev[12]]
    let rot_idx: [i32; 4] = [13, 14, 15, 12];
    for (j, &idx) in rot_idx.iter().enumerate() {
        asm.movzx_load8_disp(Reg::Rax, Reg::Rsi, idx);
        asm.mov_load_sib(Reg::Rax, Reg::R10, Reg::Rax, 1, 1);
        if j == 0 {
            asm.xor_rr32(Reg::Rax, Reg::R8);
        }
        asm.movzx_load8_disp(Reg::Rcx, Reg::Rsi, j as i32);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.mov_store8_disp(Reg::Rsp, j as i32, Reg::Rax);
    }
    for i in 4..16i32 {
        asm.movzx_load8_disp(Reg::Rax, Reg::Rsi, i);
        asm.movzx_load8_disp(Reg::Rcx, Reg::Rsp, i - 4);
        asm.xor_rr32(Reg::Rax, Reg::Rcx);
        asm.mov_store8_disp(Reg::Rsp, i, Reg::Rax);
    }
    asm.mov_load64(Reg::Rax, Reg::Rsp, 0);
    asm.mov_store64(Reg::Rdi, 0, Reg::Rax);
    asm.mov_load64(Reg::Rax, Reg::Rsp, 8);
    asm.mov_store64(Reg::Rdi, 8, Reg::Rax);
}

/// Hardware AES-NI round-key step (`rdi = out16`, `rsi = prev16`, `r8 = rcon & 0xFF`).
fn emit_aes_keygen_hw_body(asm: &mut X86Asm) {
    asm.movdqu_load_disp_xmm(0, Reg::Rsi, 0);
    asm.aeskeygenassist_xmm(1, 0, 0x00); // xmm1[3] = RotWord(SubWord(W3))
    asm.pshufd_xmm(1, 1, 0xFF);          // xmm1 = [t, t, t, t]
    asm.and_ri32(Reg::R8, 0xFF);
    asm.movd_x_r(2, Reg::R8);            // xmm2 = [rcon, 0, 0, 0]
    asm.pshufd_xmm(2, 2, 0x00);          // xmm2 = [rcon, rcon, rcon, rcon]
    asm.pxor_xmm(1, 2);                  // xmm1 = [t^rcon, t^rcon, t^rcon, t^rcon]
    asm.movdqa_rr_xmm(2, 0);
    asm.pslldq_xmm(2, 4);                // [0, W0, W1, W2]
    asm.pxor_xmm(0, 2);                  // [W0, W0^W1, W1^W2, W2^W3]
    asm.movdqa_rr_xmm(2, 0);
    asm.pslldq_xmm(2, 8);                // [0, 0, W0, W0^W1]
    asm.pxor_xmm(0, 2);                  // [W0, W0^W1, W0^W1^W2, W0^W1^W2^W3]
    asm.pxor_xmm(0, 1);                  // [W0', W1', W2', W3']
    asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 0);
}

/// Lower `crypto::aes_keygen` (`AESKEYGENASSIST` / `--cpu dispatch` / pure scalar).
#[allow(clippy::too_many_arguments)]
fn emit_aes_keygen(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    prev_key: VReg,
    p_loff: i32,
    prev_off: VReg,
    out_key: VReg,
    o_loff: i32,
    out_off: VReg,
    rcon: VReg,
    ro_id: u32,
    features: CpuFeatures,
) {
    let ret_einval = asm.new_label();
    let done = asm.new_label();

    asm.sub_ri32(Reg::Rsp, 64);
    let r_pk = layout.read_gpr(asm, prev_key, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 16, r_pk);
    let r_po = layout.read_gpr(asm, prev_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 24, r_po);
    let r_ok = layout.read_gpr(asm, out_key, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 32, r_ok);
    let r_oo = layout.read_gpr(asm, out_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 40, r_oo);
    let r_rc = layout.read_gpr(asm, rcon, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 48, r_rc);

    asm.mov_load64(Reg::R8, Reg::Rsp, 24); // prev_off
    asm.mov_load64(Reg::Rdx, Reg::Rbp, p_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::R9, Reg::Rsp, 40); // out_off
    asm.mov_load64(Reg::Rdx, Reg::Rbp, o_loff);
    asm.cmp_rr(Reg::R9, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R9);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::Rsi, Reg::Rsp, 16);
    asm.add_rr(Reg::Rsi, Reg::R8);
    asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
    asm.add_rr(Reg::Rdi, Reg::R9);
    asm.mov_load64(Reg::R8, Reg::Rsp, 48); // rcon
    asm.and_ri32(Reg::R8, 0xFF);

    if features.dispatch {
        let lbl_sw = asm.new_label();
        emit_load_dispatch_caps_rax(asm);
        asm.alu_ri_w(4, Reg::Rax, 512, false);
        asm.jcc(Cond::E, lbl_sw);
        emit_aes_keygen_hw_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);

        asm.bind_label(lbl_sw);
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_aes_keygen_scalar_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else if features.aes {
        emit_aes_keygen_hw_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else {
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_aes_keygen_scalar_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    }

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);
    asm.bind_label(done);
    asm.add_ri32(Reg::Rsp, 64);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Lower `crypto::vaes_enc4` / `crypto::vaes_enc4_last`:
/// - `VAES + AVX-512`: 512-bit 4-block `vaesenc`/`vaesenclast zmm0, zmm0, zmm1` + `vzeroupper`
/// - `AES-NI` (e.g., EPYC AVX2 without VAES): 4x `aesenc`/`aesenclast xmm` (0 ZMM!)
/// - `Scalar`: 4x pure baseline x86-64 scalar AES round (0 AES/YMM/ZMM!)
#[allow(clippy::too_many_arguments)]
fn emit_vaes_enc4(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    blocks: VReg,
    b_loff: i32,
    blocks_off: VReg,
    rkey: VReg,
    k_loff: i32,
    rkey_off: VReg,
    is_last: bool,
    ro_id: u32,
    features: CpuFeatures,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let done = asm.new_label();

    asm.sub_ri32(Reg::Rsp, 64);
    let r_bl = layout.read_gpr(asm, blocks, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 32, r_bl);
    let r_bo = layout.read_gpr(asm, blocks_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 40, r_bo);
    let r_rk = layout.read_gpr(asm, rkey, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 48, r_rk);
    let r_ko = layout.read_gpr(asm, rkey_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 56, r_ko);

    asm.mov_load64(Reg::R8, Reg::Rsp, 40);
    asm.mov_load64(Reg::Rdx, Reg::Rbp, b_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 64);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::R9, Reg::Rsp, 56);
    asm.mov_load64(Reg::Rdx, Reg::Rbp, k_loff);
    asm.cmp_rr(Reg::R9, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R9);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::Rdi, Reg::Rsp, 32);
    asm.add_rr(Reg::Rdi, Reg::R8);
    asm.mov_load64(Reg::Rsi, Reg::Rsp, 48);
    asm.add_rr(Reg::Rsi, Reg::R9);

    let emit_vaes_zmm = |asm: &mut X86Asm| {
        asm.vmovdqu64_load_disp_zmm(0, Reg::Rdi, 0);
        asm.vbroadcasti32x4_zmm(1, Reg::Rsi, 0);
        if is_last { asm.vaesenclast_zmm(0, 0, 1); } else { asm.vaesenc_zmm(0, 0, 1); }
        asm.vmovdqu64_store_disp_zmm(Reg::Rdi, 0, 0);
        asm.vzeroupper();
    };
    let emit_aesni_4x = |asm: &mut X86Asm| {
        asm.movdqu_load_disp_xmm(4, Reg::Rsi, 0);
        for lane in 0..4u8 {
            let disp = (lane as i32) * 16;
            asm.movdqu_load_disp_xmm(lane, Reg::Rdi, disp);
            if is_last { asm.aesenclast_xmm(lane, 4); } else { asm.aesenc_xmm(lane, 4); }
            asm.movdqu_store_disp_xmm(Reg::Rdi, disp, lane);
        }
    };
    let emit_scalar_4x = |asm: &mut X86Asm| {
        asm.lea_rip_rodata(Reg::R10, ro_id);
        for lane in 0..4 {
            emit_aes_round_scalar_body(asm, is_last);
            if lane < 3 {
                asm.add_ri32(Reg::Rdi, 16);
            }
        }
    };

    if features.dispatch {
        let lbl_try_aesni = asm.new_label();
        let lbl_sw = asm.new_label();
        emit_load_dispatch_caps_rax(asm);
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.alu_ri_w(4, Reg::Rcx, 1024, false); // VAES bit 10
        asm.jcc(Cond::E, lbl_try_aesni);
        // `emit_vaes_zmm` executes `vzeroupper()` itself on exit; do NOT set `*used_avx = true` under dispatch!
        emit_vaes_zmm(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);

        asm.bind_label(lbl_try_aesni);
        asm.alu_ri_w(4, Reg::Rax, 512, false); // AES-NI bit 9
        asm.jcc(Cond::E, lbl_sw);
        emit_aesni_4x(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);

        asm.bind_label(lbl_sw);
        emit_scalar_4x(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);
    } else if features.vaes {
        *used_avx = true;
        emit_vaes_zmm(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);
    } else if features.aes {
        emit_aesni_4x(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);
    } else {
        emit_scalar_4x(asm);
        asm.mov_ri64(Reg::Rax, 64);
        asm.jmp(done);
    }

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);
    asm.bind_label(done);
    asm.add_ri32(Reg::Rsp, 64);
    layout.write_gpr(asm, dst, Reg::Rax);
}

/// Hardware PCLMULQDQ / VPCLMULQDQ GF(2^128) GHASH multiplication (`rdi = acc16`, `rsi = h16`, `r10 = aes_ro`).
/// Requires `[rsp..rsp+128)` scratch when `use_vpclmul == true`.
fn emit_ghash_mul_hw_body(asm: &mut X86Asm, use_vpclmul: bool) {
    asm.movdqu_load_disp_xmm(0, Reg::Rdi, 0);    // acc BE
    asm.movdqu_load_disp_xmm(1, Reg::Rsi, 0);    // h BE
    asm.movdqu_load_disp_xmm(6, Reg::R10, 256);  // BSWAP128
    asm.pshufb_xmm(0, 6);                        // X = bswap128(acc)
    asm.pshufb_xmm(1, 6);                        // Y = bswap128(h)

    if use_vpclmul {
        // Pack all 4 64x64 carryless multiplies into ONE 512-bit `vpclmulqdq zmm0, zmm0, zmm1, 0x00`!
        asm.movq_store_xmm(Reg::Rsp, 0, 0);      // lane0.lo = X_lo
        asm.movq_store_xmm(Reg::Rsp, 32, 0);     // lane2.lo = X_lo
        asm.pextrq_store_xmm(Reg::Rsp, 16, 0, 1);// lane1.lo = X_hi
        asm.pextrq_store_xmm(Reg::Rsp, 48, 0, 1);// lane3.lo = X_hi
        asm.movq_store_xmm(Reg::Rsp, 64, 1);     // lane0.lo = Y_lo
        asm.movq_store_xmm(Reg::Rsp, 112, 1);    // lane3.lo = Y_lo
        asm.pextrq_store_xmm(Reg::Rsp, 80, 1, 1);// lane1.lo = Y_hi
        asm.pextrq_store_xmm(Reg::Rsp, 96, 1, 1);// lane2.lo = Y_hi
        asm.vmovdqu64_load_disp_zmm(0, Reg::Rsp, 0);
        asm.vmovdqu64_load_disp_zmm(1, Reg::Rsp, 64);
        asm.vpclmulqdq_zmm(0, 0, 1, 0x00);
        asm.vextractf32x4(3, 0, 1);              // xmm3 = hi = X_hi * Y_hi
        asm.vextractf32x4(1, 0, 2);              // xmm1 = m1 = X_lo * Y_hi
        asm.vextractf32x4(2, 0, 3);              // xmm2 = m2 = X_hi * Y_lo
        asm.vzeroupper();
        asm.movdqu_load_disp_xmm(6, Reg::R10, 256);
    } else {
        asm.movdqa_rr_xmm(3, 0);
        asm.movdqa_rr_xmm(2, 0);
        asm.movdqa_rr_xmm(4, 0);
        asm.pclmulqdq_xmm(0, 1, 0x00);           // xmm0 = lo = X_lo * Y_lo
        asm.pclmulqdq_xmm(3, 1, 0x11);           // xmm3 = hi = X_hi * Y_hi
        asm.pclmulqdq_xmm(2, 1, 0x10);           // xmm2 = m1 = X_lo * Y_hi
        asm.pclmulqdq_xmm(4, 1, 0x01);           // xmm4 = m2 = X_hi * Y_lo
        asm.movdqa_rr_xmm(1, 4);                 // xmm1 = m2
    }

    // Combine mid = xmm1 ^ xmm2 into 256-bit (xmm3 : xmm0)
    asm.pxor_xmm(1, 2);
    asm.movdqa_rr_xmm(2, 1);
    asm.pslldq_xmm(1, 8);
    asm.psrldq_xmm(2, 8);
    asm.pxor_xmm(0, 1);                          // lo ^= (mid << 64)
    asm.pxor_xmm(3, 2);                          // hi ^= (mid >> 64)

    // 256-bit shift left by 1 bit: (xmm3 : xmm0) <<= 1
    asm.movdqa_rr_xmm(4, 0);
    asm.movdqa_rr_xmm(5, 3);
    asm.psllq_imm_xmm(0, 1);
    asm.psllq_imm_xmm(3, 1);
    asm.psrlq_imm_xmm(4, 63);                    // [L1>>63 : L0>>63]
    asm.psrlq_imm_xmm(5, 63);                    // [H1>>63 : H0>>63]
    asm.movdqa_rr_xmm(2, 4);
    asm.pslldq_xmm(2, 8);                        // [L0>>63 : 0]
    asm.por_xmm(0, 2);
    asm.psrldq_xmm(4, 8);                        // [0 : L1>>63]
    asm.por_xmm(3, 4);
    asm.pslldq_xmm(5, 8);                        // [H0>>63 : 0]
    asm.por_xmm(3, 5);

    // 2-step PCLMULQDQ reduction modulo g_rev(y) = y^128 + C*y^64 + 1 (C = 0xC200_0000_0000_0000)
    asm.movdqu_load_disp_xmm(7, Reg::R10, 272);  // xmm7[0] = C
    // Step 1: cancel L0
    asm.movdqa_rr_xmm(4, 0);
    asm.pclmulqdq_xmm(4, 7, 0x00);               // A = L0 * C = [A_hi : A_lo]
    asm.movdqa_rr_xmm(5, 4);
    asm.pslldq_xmm(5, 8);                        // [A_lo : 0]
    asm.pxor_xmm(0, 5);                          // xmm0 = [L1' : L0]
    asm.psrldq_xmm(4, 8);                        // [0 : A_hi]
    asm.pxor_xmm(3, 4);                          // xmm3 = [H1 : H0 ^ A_hi]
    asm.movdqa_rr_xmm(5, 0);
    asm.pslldq_xmm(5, 8);
    asm.psrldq_xmm(5, 8);                        // [0 : L0]
    asm.pxor_xmm(3, 5);                          // xmm3 = [H1 : H0']
    // Step 2: cancel L1'
    asm.movdqa_rr_xmm(4, 0);
    asm.pclmulqdq_xmm(4, 7, 0x01);               // B = L1' * C = [B_hi : B_lo]
    asm.pxor_xmm(3, 4);                          // xmm3 = [H1 ^ B_hi : H0' ^ B_lo]
    asm.psrldq_xmm(0, 8);
    asm.pslldq_xmm(0, 8);                        // [L1' : 0]
    asm.pxor_xmm(3, 0);                          // xmm3 = [H1'' : H0'']

    asm.pshufb_xmm(3, 6);                        // back to big-endian
    asm.movdqu_store_disp_xmm(Reg::Rdi, 0, 3);
}

/// Pure constant-time scalar GF(2^128) GHASH multiplication (`rdi = acc16`, `rsi = h16`, 0 SSE/PCLMUL!).
fn emit_ghash_mul_scalar_body(asm: &mut X86Asm) {
    let outer = asm.new_label();
    let inner = asm.new_label();
    asm.push(Reg::Rbx);
    asm.push(Reg::R12);
    asm.push(Reg::R13);
    asm.xor_rr32(Reg::R8, Reg::R8);              // z_hi = 0
    asm.xor_rr32(Reg::R9, Reg::R9);              // z_lo = 0
    asm.mov_load64(Reg::R10, Reg::Rsi, 0);
    asm.bswap64(Reg::R10);                       // v_hi
    asm.mov_load64(Reg::R11, Reg::Rsi, 8);
    asm.bswap64(Reg::R11);                       // v_lo
    asm.mov_ri64(Reg::R12, 0xE100_0000_0000_0000u64);
    asm.xor_rr32(Reg::Rbx, Reg::Rbx);            // byte_idx = 0

    asm.bind_label(outer);
    asm.mov_load_sib(Reg::Rdx, Reg::Rdi, Reg::Rbx, 1, 1);
    asm.mov_ri64(Reg::Rcx, 8);

    asm.bind_label(inner);
    asm.mov_rr(Reg::Rax, Reg::Rdx);
    asm.shift_imm(5, Reg::Rax, 7, true);         // (rdx >> 7)
    asm.and_ri32(Reg::Rax, 1);
    asm.neg_r(Reg::Rax, true);                   // mask = 0 or -1
    asm.shift_imm(4, Reg::Rdx, 1, true);         // next bit into bit 7

    asm.mov_rr(Reg::R13, Reg::R10);
    asm.and_rr(Reg::R13, Reg::Rax);
    asm.xor_rr(Reg::R8, Reg::R13);               // z_hi ^= v_hi & mask
    asm.mov_rr(Reg::R13, Reg::R11);
    asm.and_rr(Reg::R13, Reg::Rax);
    asm.xor_rr(Reg::R9, Reg::R13);               // z_lo ^= v_lo & mask

    asm.mov_rr(Reg::Rax, Reg::R11);
    asm.and_ri32(Reg::Rax, 1);
    asm.neg_r(Reg::Rax, true);                   // lsb_mask = 0 or -1
    asm.mov_rr(Reg::R13, Reg::R10);
    asm.shift_imm(4, Reg::R13, 63, true);        // v_hi << 63
    asm.shift_imm(5, Reg::R11, 1, true);         // v_lo >>= 1
    asm.or_rr(Reg::R11, Reg::R13);               // v_lo |= (v_hi << 63)
    asm.shift_imm(5, Reg::R10, 1, true);         // v_hi >>= 1
    asm.and_rr(Reg::Rax, Reg::R12);
    asm.xor_rr(Reg::R10, Reg::Rax);              // v_hi ^= 0xE100... & lsb_mask

    asm.dec_r64(Reg::Rcx);
    asm.jcc(Cond::Ne, inner);

    asm.add_ri32(Reg::Rbx, 1);
    asm.cmp_ri32(Reg::Rbx, 16);
    asm.jcc(Cond::B, outer);

    asm.bswap64(Reg::R8);
    asm.mov_store64(Reg::Rdi, 0, Reg::R8);
    asm.bswap64(Reg::R9);
    asm.mov_store64(Reg::Rdi, 8, Reg::R9);
    asm.pop(Reg::R13);
    asm.pop(Reg::R12);
    asm.pop(Reg::Rbx);
}

/// Lower `crypto::ghash_mul` (`VPCLMULQDQ` / `PCLMULQDQ` / `--cpu dispatch` / pure scalar).
#[allow(clippy::too_many_arguments)]
fn emit_ghash_mul(
    asm: &mut X86Asm,
    layout: &FnLayout,
    dst: VReg,
    acc: VReg,
    a_loff: i32,
    acc_off: VReg,
    h: VReg,
    h_loff: i32,
    h_off: VReg,
    ro_id: u32,
    features: CpuFeatures,
    used_avx: &mut bool,
) {
    let ret_einval = asm.new_label();
    let done = asm.new_label();

    // 160B stack frame: [0..128) VPCLMUL scratch, [128..160) staged operands (16B aligned!)
    asm.sub_ri32(Reg::Rsp, 160);
    let r_ac = layout.read_gpr(asm, acc, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 128, r_ac);
    let r_ao = layout.read_gpr(asm, acc_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 136, r_ao);
    let r_hv = layout.read_gpr(asm, h, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 144, r_hv);
    let r_ho = layout.read_gpr(asm, h_off, Reg::Rax);
    asm.mov_store64(Reg::Rsp, 152, r_ho);

    asm.mov_load64(Reg::R8, Reg::Rsp, 136);
    asm.mov_load64(Reg::Rdx, Reg::Rbp, a_loff);
    asm.cmp_rr(Reg::R8, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R8);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::R9, Reg::Rsp, 152);
    asm.mov_load64(Reg::Rdx, Reg::Rbp, h_loff);
    asm.cmp_rr(Reg::R9, Reg::Rdx);
    asm.jcc(Cond::A, ret_einval);
    asm.sub_rr(Reg::Rdx, Reg::R9);
    asm.cmp_ri32(Reg::Rdx, 16);
    asm.jcc(Cond::B, ret_einval);

    asm.mov_load64(Reg::Rdi, Reg::Rsp, 128);
    asm.add_rr(Reg::Rdi, Reg::R8);
    asm.mov_load64(Reg::Rsi, Reg::Rsp, 144);
    asm.add_rr(Reg::Rsi, Reg::R9);

    if features.dispatch {
        let lbl_try_pclmul = asm.new_label();
        let lbl_sw = asm.new_label();
        emit_load_dispatch_caps_rax(asm);
        asm.mov_rr32(Reg::Rcx, Reg::Rax);
        asm.alu_ri_w(4, Reg::Rcx, 16, false); // VPCLMULQDQ bit 4
        asm.jcc(Cond::E, lbl_try_pclmul);
        // `emit_ghash_mul_hw_body(..., true)` executes `vzeroupper()` itself; do NOT set `*used_avx = true` under dispatch!
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_ghash_mul_hw_body(asm, true);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);

        asm.bind_label(lbl_try_pclmul);
        asm.alu_ri_w(4, Reg::Rax, 8, false);  // PCLMULQDQ bit 3
        asm.jcc(Cond::E, lbl_sw);
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_ghash_mul_hw_body(asm, false);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);

        asm.bind_label(lbl_sw);
        emit_ghash_mul_scalar_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else if features.vpclmul {
        *used_avx = true;
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_ghash_mul_hw_body(asm, true);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else if features.pclmul {
        asm.lea_rip_rodata(Reg::R10, ro_id);
        emit_ghash_mul_hw_body(asm, false);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    } else {
        emit_ghash_mul_scalar_body(asm);
        asm.mov_ri64(Reg::Rax, 16);
        asm.jmp(done);
    }

    asm.bind_label(ret_einval);
    asm.mov_ri64(Reg::Rax, (-22i64) as u64);
    asm.bind_label(done);
    asm.add_ri32(Reg::Rsp, 160);
    layout.write_gpr(asm, dst, Reg::Rax);
}
