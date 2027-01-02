// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Rule-of-Two Target-Neutral Codegen Platform (`PLT-027`).
//!
//! Shared by all native target backends (x86-64 Linux & AArch64 Linux/macOS)
//! with strictly ZERO `x86 <-> arm` sibling leaf imports:
//! 1. `TargetArch` & `ArmCpuFeatures` (matching frozen `V24Arm64Contracts.lean` `AT_HWCAP` bits).
//! 2. Arch-neutral C99/C11 `--emit header` prototype generator (`emit_c_header`).
//! 3. Parameterized ELF64 `ET_EXEC` / `ET_REL` layout & section/relocation writers
//!    (`EM_X86_64 = 62`, `EM_AARCH64 = 183`, `p_align = 4 KiB | 64 KiB`, 64B `.rodata`, `.note.GNU-stack`).
//! 4. DWARF v4 `.debug_line` builder (`build_dwarf_v4_debug_line`).
//! 5. Transitive `ArenaFreeze` stack-promotion exclusion analysis (`compute_frozen_arena_exclusions`).

use std::collections::{BTreeMap, HashMap, HashSet};
use crate::mir::{MirInst, MirModule, MirType, PrimType, VReg};

pub const EM_X86_64: u16 = 62;
pub const EM_AARCH64: u16 = 183;
pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

pub const ELF_PAGE_X86_64: u64 = 4096;
pub const ELF_PAGE_ARM64: u64 = 65536;

// Linux aarch64 `AT_HWCAP` bit masks (identical to frozen `V24Arm64Contracts.lean`).
pub const ARM64_HWCAP_AES: u64 = 1u64 << 3;
pub const ARM64_HWCAP_PMULL: u64 = 1u64 << 4;
pub const ARM64_HWCAP_SHA2: u64 = 1u64 << 6;
pub const ARM64_HWCAP_CRC32: u64 = 1u64 << 7;
pub const ARM64_HWCAP_ATOMICS: u64 = 1u64 << 8;

/// Supported native compilation targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetArch {
    X86_64Linux,
    Arm64Linux,
    Arm64MacOS,
}

impl TargetArch {
    pub const fn elf_machine(self) -> u16 {
        match self {
            TargetArch::X86_64Linux => EM_X86_64,
            TargetArch::Arm64Linux | TargetArch::Arm64MacOS => EM_AARCH64,
        }
    }

    /// Segment alignment: 4 KiB on x86-64 Linux, 64 KiB on AArch64 (divisible by 4K, 16K, and 64K kernels).
    pub const fn elf_p_align(self) -> u64 {
        match self {
            TargetArch::X86_64Linux => ELF_PAGE_X86_64,
            TargetArch::Arm64Linux | TargetArch::Arm64MacOS => ELF_PAGE_ARM64,
        }
    }

    pub const fn is_macho(self) -> bool {
        matches!(self, TargetArch::Arm64MacOS)
    }

    pub const fn symbol_prefix(self) -> &'static str {
        match self {
            TargetArch::Arm64MacOS => "_",
            TargetArch::X86_64Linux | TargetArch::Arm64Linux => "",
        }
    }

    pub fn parse_triple(s: &str) -> Result<Self, String> {
        match s {
            "x86_64-linux" | "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl" => Ok(Self::X86_64Linux),
            "aarch64-linux" | "arm64-linux" | "aarch64-unknown-linux-gnu" | "aarch64-unknown-linux-musl" => {
                Ok(Self::Arm64Linux)
            }
            "aarch64-macos" | "arm64-macos" | "aarch64-apple-darwin" | "arm64-apple-darwin" => {
                Ok(Self::Arm64MacOS)
            }
            _ => Err(format!(
                "unsupported target `{}` (expected x86_64-linux|aarch64-linux|aarch64-apple-darwin)",
                s
            )),
        }
    }
}

/// Orthogonal AArch64 ISA feature gates matching `V24Arm64Contracts.lean`.
/// Baseline ARMv8.0-A (`baseline_v80`) guarantees `0-SIGILL` on MikroTik Cortex-A53 / Cortex-A72 routers
/// (no unconditional LSE `ldaddal`/`casal`, no unconditional ARMv8 Crypto).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArmCpuFeatures {
    pub neon: bool,
    pub aes: bool,
    pub pmull: bool,
    pub sha2: bool,
    pub crc32: bool,
    pub lse_atomics: bool,
    pub dispatch: bool,
}

impl ArmCpuFeatures {
    /// Strict ARMv8.0-A baseline: NEON (mandatory in ARMv8-A) + LL/SC `ldaxr`/`stlxr` + constant-time scalar crypto.
    pub const fn baseline_v80() -> Self {
        Self {
            neon: true,
            aes: false,
            pmull: false,
            sha2: false,
            crc32: false,
            lse_atomics: false,
            dispatch: false,
        }
    }

    /// Single portable Linux aarch64 binary dispatching ARMv8 Crypto / CRC32 / LSE behind runtime `AT_HWCAP` (`.bss[16]`).
    pub const fn dispatch() -> Self {
        Self {
            neon: true,
            aes: false,
            pmull: false,
            sha2: false,
            crc32: false,
            lse_atomics: false,
            dispatch: true,
        }
    }

    /// Full ARMv8.1-A + Crypto + CRC32 (Apple Silicon M1..M4 / Neoverse / Cortex-A76+).
    pub const fn apple_silicon() -> Self {
        Self {
            neon: true,
            aes: true,
            pmull: true,
            sha2: true,
            crc32: true,
            lse_atomics: true,
            dispatch: false,
        }
    }

    /// Static ARMv8.0-A + Crypto + CRC32 without LSE (Cortex-A53/A72 with Crypto extension).
    pub const fn armv8_crypto() -> Self {
        Self {
            neon: true,
            aes: true,
            pmull: true,
            sha2: true,
            crc32: true,
            lse_atomics: false,
            dispatch: false,
        }
    }

    /// Canonical `AT_HWCAP` bitmask matching `V24Arm64Contracts.lean`.
    pub const fn hwcap_bits(self) -> u64 {
        (if self.aes { ARM64_HWCAP_AES } else { 0 })
            | (if self.pmull { ARM64_HWCAP_PMULL } else { 0 })
            | (if self.sha2 { ARM64_HWCAP_SHA2 } else { 0 })
            | (if self.crc32 { ARM64_HWCAP_CRC32 } else { 0 })
            | (if self.lse_atomics { ARM64_HWCAP_ATOMICS } else { 0 })
    }

    pub fn from_cpu_flag(name: &str) -> Result<Self, String> {
        match name {
            "scalar" | "baseline" | "armv8" | "armv8.0" | "mikrotik" => Ok(Self::baseline_v80()),
            "dispatch" | "auto" => Ok(Self::dispatch()),
            "crypto" | "armv8-crypto" => Ok(Self::armv8_crypto()),
            "apple" | "apple-silicon" | "m1" | "m2" | "m3" | "m4" | "armv8.2" | "neoverse" => {
                Ok(Self::apple_silicon())
            }
            _ => Err(format!(
                "unsupported arm64 --cpu `{}` (expected baseline|dispatch|crypto|apple-silicon)",
                name
            )),
        }
    }
}

// ============================================================================
// 1. Canonical Arch-Neutral C99/C11 `--emit header` Generator
// ============================================================================

fn c_prim_type(p: PrimType) -> Result<&'static str, String> {
    match p {
        PrimType::Void => Ok("void"),
        PrimType::Bool => Ok("bool"),
        PrimType::U8 => Ok("uint8_t"),
        PrimType::I32 => Ok("int32_t"),
        PrimType::U32 => Ok("uint32_t"),
        PrimType::I64 => Ok("int64_t"),
        PrimType::U64 => Ok("uint64_t"),
        PrimType::F32 => Ok("float"),
        PrimType::F64 => Ok("double"),
    }
}

fn c_slice_struct_name(elem: PrimType, is_mut: bool) -> Result<String, String> {
    let tag = match elem {
        PrimType::U8 => "u8",
        PrimType::I32 => "i32",
        PrimType::U32 => "u32",
        PrimType::I64 => "i64",
        PrimType::U64 => "u64",
        PrimType::F32 => "f32",
        PrimType::F64 => "f64",
        PrimType::Bool => "bool",
        PrimType::Void => return Err("E_EXPORT_HEADER_ABI: Slice<void> is not valid in C ABI".into()),
    };
    Ok(if is_mut {
        format!("raisin_mut_slice_{}", tag)
    } else {
        format!("raisin_slice_{}", tag)
    })
}

fn sanitize_c_param(name: &str, used: &mut HashSet<String>) -> String {
    const C_KEYWORDS: &[&str] = &[
        "auto", "break", "case", "char", "const", "continue", "default", "do", "double",
        "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long",
        "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct",
        "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Bool",
        "bool", "true", "false", "class", "namespace", "template", "typename", "virtual",
    ];
    let mut cand = if C_KEYWORDS.contains(&name) {
        format!("{}_arg", name)
    } else {
        name.to_string()
    };
    while !used.insert(cand.clone()) {
        cand.push('_');
    }
    cand
}

/// Emit C99/C11 `.h` header for all `@export("sym")` functions matching Raisin's flat
/// SysV AMD64 & AAPCS64 ABI (`Slice<T>` -> `(const T* ptr, uint64_t len)`, `MutSlice<T>` -> `(T* ptr, uint64_t len)`,
/// `inout scalar` -> `T*`, `Array<T, N>` -> `T*`).
pub fn emit_c_header(mir: &MirModule) -> Result<String, String> {
    let mut typedefs: BTreeMap<String, String> = BTreeMap::new();
    let mut decls: Vec<String> = Vec::new();
    let mut seen_syms: HashSet<String> = HashSet::new();

    for f in &mir.funcs {
        let Some(ref sym) = f.export_sym else { continue; };
        let valid_ident = !sym.is_empty()
            && (sym.as_bytes()[0].is_ascii_alphabetic() || sym.as_bytes()[0] == b'_')
            && sym.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if !valid_ident {
            return Err(format!("E_EXPORT_HEADER_ABI: @export(\"{}\") is not a valid C identifier", sym));
        }
        if !seen_syms.insert(sym.clone()) {
            return Err(format!("E_DUP_EXPORT_SYM: duplicate @export(\"{}\") symbol", sym));
        }
        let ret_str = match &f.ret_ty {
            MirType::Prim(p) => c_prim_type(*p)?.to_string(),
            MirType::Enum(en) if mir.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => {
                "uint32_t".into()
            }
            MirType::Slice { elem, .. } => {
                let sname = c_slice_struct_name(*elem, false)?;
                let ct = c_prim_type(*elem)?;
                typedefs.insert(
                    sname.clone(),
                    format!("typedef struct {{ const {}* ptr; uint64_t len; }} {};", ct, sname),
                );
                sname
            }
            MirType::MutSlice { elem, .. } => {
                let sname = c_slice_struct_name(*elem, true)?;
                let ct = c_prim_type(*elem)?;
                typedefs.insert(
                    sname.clone(),
                    format!("typedef struct {{ {}* ptr; uint64_t len; }} {};", ct, sname),
                );
                sname
            }
            other => {
                return Err(format!(
                    "E_EXPORT_HEADER_ABI: @export(\"{}\") return type {:?} cannot be represented as a flat C99 ABI header prototype",
                    sym, other
                ));
            }
        };

        let mut c_params: Vec<String> = Vec::new();
        let mut used_pnames: HashSet<String> = HashSet::new();
        for p in &f.params {
            match &p.ty {
                MirType::Prim(pt) if *pt != PrimType::Void => {
                    let ct = c_prim_type(*pt)?;
                    let pn = sanitize_c_param(&p.name, &mut used_pnames);
                    if p.is_inout {
                        c_params.push(format!("{}* {}", ct, pn));
                    } else {
                        c_params.push(format!("{} {}", ct, pn));
                    }
                }
                MirType::Enum(en) if mir.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => {
                    let pn = sanitize_c_param(&p.name, &mut used_pnames);
                    if p.is_inout {
                        c_params.push(format!("uint32_t* {}", pn));
                    } else {
                        c_params.push(format!("uint32_t {}", pn));
                    }
                }
                MirType::Slice { elem, .. } => {
                    let ct = c_prim_type(*elem)?;
                    let p_ptr = sanitize_c_param(&format!("{}_ptr", p.name), &mut used_pnames);
                    let p_len = sanitize_c_param(&format!("{}_len", p.name), &mut used_pnames);
                    c_params.push(format!("const {}* {}", ct, p_ptr));
                    c_params.push(format!("uint64_t {}", p_len));
                }
                MirType::MutSlice { elem, .. } => {
                    let ct = c_prim_type(*elem)?;
                    let p_ptr = sanitize_c_param(&format!("{}_ptr", p.name), &mut used_pnames);
                    let p_len = sanitize_c_param(&format!("{}_len", p.name), &mut used_pnames);
                    c_params.push(format!("{}* {}", ct, p_ptr));
                    c_params.push(format!("uint64_t {}", p_len));
                }
                MirType::Array { elem, .. } => {
                    let ct = c_prim_type(*elem)?;
                    let pn = sanitize_c_param(&p.name, &mut used_pnames);
                    if p.is_inout {
                        c_params.push(format!("{}* {}", ct, pn));
                    } else {
                        c_params.push(format!("const {}* {}", ct, pn));
                    }
                }
                MirType::Table { .. } => {
                    let p_cols = sanitize_c_param(&format!("{}_cols", p.name), &mut used_pnames);
                    let p_len = sanitize_c_param(&format!("{}_len", p.name), &mut used_pnames);
                    c_params.push(format!("void* const* {}", p_cols));
                    c_params.push(format!("uint64_t {}", p_len));
                }
                other => {
                    return Err(format!(
                        "E_EXPORT_HEADER_ABI: @export(\"{}\") parameter '{}' ({:?}) cannot be represented as a flat C99 ABI header prototype",
                        sym, p.name, other
                    ));
                }
            }
        }
        let plist = if c_params.is_empty() { "void".into() } else { c_params.join(", ") };
        decls.push(format!("{} {}({});", ret_str, sym, plist));
    }

    let mut out = String::new();
    out.push_str("/* SPDX-License-Identifier: LicenseRef-MITNC-1.0 */\n");
    out.push_str("/* Auto-generated by Raisin (--emit header). Do not edit. */\n");
    out.push_str("#pragma once\n\n");
    out.push_str("#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n");
    out.push_str("#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n");
    for td in typedefs.values() {
        out.push_str(td);
        out.push('\n');
    }
    if !typedefs.is_empty() {
        out.push('\n');
    }
    for d in &decls {
        out.push_str(d);
        out.push('\n');
    }
    out.push_str("\n#ifdef __cplusplus\n}\n#endif\n");
    Ok(out)
}

// ============================================================================
// 2. Parameterized ELF64 Binary & Relocation Helpers (`EM_X86_64` | `EM_AARCH64`)
// ============================================================================

#[inline]
pub fn put_u16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn put_u32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn put_u64(b: &mut [u8], off: usize, v: u64) {
    b[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn align_up_u64(v: u64, a: u64) -> u64 {
    if a == 0 {
        return v;
    }
    (v + a - 1) & !(a - 1)
}

pub fn align_vec(v: &mut Vec<u8>, a: usize) {
    if a == 0 {
        return;
    }
    while v.len() % a != 0 {
        v.push(0);
    }
}

pub fn push_cstr(tab: &mut Vec<u8>, s: &str) -> u32 {
    let off = tab.len() as u32;
    tab.extend_from_slice(s.as_bytes());
    tab.push(0);
    off
}

#[allow(clippy::too_many_arguments)]
pub fn write_elf64_ehdr(
    buf: &mut [u8],
    e_type: u16,
    e_machine: u16,
    e_entry: u64,
    e_phoff: u64,
    e_shoff: u64,
    e_phnum: u16,
    e_shnum: u16,
    e_shstrndx: u16,
) {
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[7] = 0; // ELFOSABI_NONE
    put_u16(buf, 16, e_type);
    put_u16(buf, 18, e_machine);
    put_u32(buf, 20, 1);
    put_u64(buf, 24, e_entry);
    put_u64(buf, 32, e_phoff);
    put_u64(buf, 40, e_shoff);
    put_u32(buf, 48, 0);
    put_u16(buf, 52, 64);
    put_u16(buf, 54, if e_phnum > 0 { 56 } else { 0 });
    put_u16(buf, 56, e_phnum);
    put_u16(buf, 58, 64);
    put_u16(buf, 60, e_shnum);
    put_u16(buf, 62, e_shstrndx);
}

#[allow(clippy::too_many_arguments)]
pub fn write_elf64_phdr(
    buf: &mut [u8],
    off: usize,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    put_u32(buf, off, p_type);
    put_u32(buf, off + 4, p_flags);
    put_u64(buf, off + 8, p_offset);
    put_u64(buf, off + 16, p_vaddr);
    put_u64(buf, off + 24, p_vaddr);
    put_u64(buf, off + 32, p_filesz);
    put_u64(buf, off + 40, p_memsz);
    put_u64(buf, off + 48, p_align);
}

#[allow(clippy::too_many_arguments)]
pub fn write_elf64_shdr(
    buf: &mut [u8],
    idx: usize,
    name: u32,
    ty: u32,
    flags: u64,
    vaddr: u64,
    off: usize,
    size: usize,
    link: u32,
    info: u32,
    align: u64,
    entsize: u64,
) {
    let b = idx * 64;
    put_u32(buf, b, name);
    put_u32(buf, b + 4, ty);
    put_u64(buf, b + 8, flags);
    put_u64(buf, b + 16, vaddr);
    put_u64(buf, b + 24, off as u64);
    put_u64(buf, b + 32, size as u64);
    put_u32(buf, b + 40, link);
    put_u32(buf, b + 44, info);
    put_u64(buf, b + 48, align);
    put_u64(buf, b + 56, entsize);
}

/// Architecture-neutral function symbol metadata for ELF64 / Mach-O object emission.
#[derive(Debug, Clone)]
pub struct ObjFuncSym {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub is_global: bool,
}

/// Architecture-neutral `Elf64_Rela` entry.
#[derive(Debug, Clone)]
pub struct Elf64RelaEntry {
    pub offset: u64,
    pub sym_kind: Elf64RelocTarget,
    pub r_type: u32,
    pub addend: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Elf64RelocTarget {
    TextSection,
    RodataSection,
    BssSection,
    ExternSym(String),
}

/// Emit a complete standard ELF64 `ET_REL` (`.o`) object for ANY target architecture
/// (`EM_X86_64 = 62` or `EM_AARCH64 = 183`) with 64B-aligned `.rodata`, `.note.GNU-stack`,
/// LOCAL `STT_SECTION` symbols strictly before `STB_GLOBAL`, `.rela.text`, and optional DWARF v4 `.debug_line`.
#[allow(clippy::too_many_arguments)]
pub fn emit_elf64_reloc_obj(
    e_machine: u16,
    code: &[u8],
    rodata: &[u8],
    bss_size: usize,
    funcs: &[ObjFuncSym],
    relocs: &[Elf64RelaEntry],
    source_files: &[String],
    line_entries: &[(usize, u32, u32)],
    with_debug_info: bool,
    abs64_reloc_type: u32,
    min_insn_len: u8,
) -> Vec<u8> {
    let has_rodata = !rodata.is_empty()
        || relocs.iter().any(|r| matches!(r.sym_kind, Elf64RelocTarget::RodataSection));
    let has_bss = bss_size > 0
        || relocs.iter().any(|r| matches!(r.sym_kind, Elf64RelocTarget::BssSection));
    let has_rela = !relocs.is_empty();

    let mut shstrtab = vec![0u8];
    let sh_text = push_cstr(&mut shstrtab, ".text");
    let sh_rodata = if has_rodata { push_cstr(&mut shstrtab, ".rodata") } else { 0 };
    let sh_bss = if has_bss { push_cstr(&mut shstrtab, ".bss") } else { 0 };
    let sh_symtab = push_cstr(&mut shstrtab, ".symtab");
    let sh_strtab = push_cstr(&mut shstrtab, ".strtab");
    let sh_shstrtab = push_cstr(&mut shstrtab, ".shstrtab");
    let sh_gnustack = push_cstr(&mut shstrtab, ".note.GNU-stack");
    let sh_relatext = if has_rela { push_cstr(&mut shstrtab, ".rela.text") } else { 0 };
    let sh_debug_line = if with_debug_info { push_cstr(&mut shstrtab, ".debug_line") } else { 0 };
    let sh_rela_debug_line = if with_debug_info { push_cstr(&mut shstrtab, ".rela.debug_line") } else { 0 };

    let mut next_sec = 1u16;
    let sec_text = next_sec; next_sec += 1;
    let sec_rodata = if has_rodata { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_bss = if has_bss { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_symtab = next_sec; next_sec += 1;
    let sec_strtab = next_sec; next_sec += 1;
    let sec_shstrtab = next_sec; next_sec += 1;
    let sec_gnustack = next_sec; next_sec += 1;
    let sec_rela = if has_rela { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_debug_line = if with_debug_info { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_rela_debug_line = if with_debug_info { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let shnum = next_sec as usize;

    let mut strtab = vec![0u8];
    let mut symtab = vec![0u8; 24]; // STN_UNDEF
    let mut sym_count: u32 = 1;

    // 1. LOCAL STT_SECTION symbols MUST precede STB_GLOBAL symbols
    let text_sym_idx = {
        let idx = sym_count;
        let mut s = [0u8; 24];
        s[4] = 3; // STB_LOCAL | STT_SECTION
        put_u16(&mut s, 6, sec_text);
        symtab.extend_from_slice(&s);
        sym_count += 1;
        idx
    };
    let rodata_sym_idx = sec_rodata.map(|sec| {
        let idx = sym_count;
        let mut s = [0u8; 24];
        s[4] = 3;
        put_u16(&mut s, 6, sec);
        symtab.extend_from_slice(&s);
        sym_count += 1;
        idx
    });
    let bss_sym_idx = sec_bss.map(|sec| {
        let idx = sym_count;
        let mut s = [0u8; 24];
        s[4] = 3;
        put_u16(&mut s, 6, sec);
        symtab.extend_from_slice(&s);
        sym_count += 1;
        idx
    });
    // Local functions before first_global_sym
    for f in funcs.iter().filter(|f| !f.is_global) {
        let noff = push_cstr(&mut strtab, &f.name);
        let mut s = [0u8; 24];
        put_u32(&mut s, 0, noff);
        s[4] = 2; // STB_LOCAL | STT_FUNC
        put_u16(&mut s, 6, sec_text);
        put_u64(&mut s, 8, f.offset as u64);
        put_u64(&mut s, 16, f.size as u64);
        symtab.extend_from_slice(&s);
        sym_count += 1;
    }

    let first_global_sym = sym_count;
    let mut defined_globals: HashSet<String> = HashSet::new();
    for f in funcs.iter().filter(|f| f.is_global) {
        let noff = push_cstr(&mut strtab, &f.name);
        let mut s = [0u8; 24];
        put_u32(&mut s, 0, noff);
        s[4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        put_u16(&mut s, 6, sec_text);
        put_u64(&mut s, 8, f.offset as u64);
        put_u64(&mut s, 16, f.size as u64);
        symtab.extend_from_slice(&s);
        defined_globals.insert(f.name.clone());
        sym_count += 1;
    }

    let mut extern_sym_idx: HashMap<String, u32> = HashMap::new();
    for r in relocs {
        if let Elf64RelocTarget::ExternSym(ref name) = r.sym_kind {
            if !extern_sym_idx.contains_key(name) {
                let noff = push_cstr(&mut strtab, name);
                let mut s = [0u8; 24];
                put_u32(&mut s, 0, noff);
                s[4] = 1 << 4; // STB_GLOBAL | STT_NOTYPE
                put_u16(&mut s, 6, 0); // SHN_UNDEF
                symtab.extend_from_slice(&s);
                extern_sym_idx.insert(name.clone(), sym_count);
                sym_count += 1;
            }
        }
    }

    let mut rela_text = Vec::with_capacity(relocs.len() * 24);
    for r in relocs {
        let sym_idx = match &r.sym_kind {
            Elf64RelocTarget::TextSection => text_sym_idx,
            Elf64RelocTarget::RodataSection => rodata_sym_idx.unwrap_or(0),
            Elf64RelocTarget::BssSection => bss_sym_idx.unwrap_or(0),
            Elf64RelocTarget::ExternSym(name) => *extern_sym_idx.get(name).unwrap_or(&0),
        };
        let mut ent = [0u8; 24];
        put_u64(&mut ent, 0, r.offset);
        put_u64(&mut ent, 8, ((sym_idx as u64) << 32) | (r.r_type as u64));
        put_u64(&mut ent, 16, r.addend as u64);
        rela_text.extend_from_slice(&ent);
    }

    let mut out = vec![0u8; 64]; // Ehdr placeholder
    align_vec(&mut out, 16);
    let text_off = out.len();
    out.extend_from_slice(code);
    let text_sz = code.len();

    let (rodata_off, rodata_sz) = if has_rodata {
        align_vec(&mut out, 64);
        let ro = out.len();
        out.extend_from_slice(rodata);
        (ro, rodata.len())
    } else {
        (0, 0)
    };

    align_vec(&mut out, 8);
    let sym_off = out.len();
    out.extend_from_slice(&symtab);
    let sym_sz = symtab.len();

    let str_off = out.len();
    out.extend_from_slice(&strtab);
    let str_sz = strtab.len();

    let shstr_off = out.len();
    out.extend_from_slice(&shstrtab);
    let shstr_sz = shstrtab.len();

    let (rela_off, rela_sz) = if has_rela {
        align_vec(&mut out, 8);
        let ro = out.len();
        out.extend_from_slice(&rela_text);
        (ro, rela_text.len())
    } else {
        (0, 0)
    };

    let (dbg_off, dbg_sz, rela_dbg_off, rela_dbg_sz) = if with_debug_info {
        let (dbg_bytes, addr_patch_off) =
            build_dwarf_v4_debug_line(code.len(), source_files, line_entries, 0, min_insn_len);
        let doff = out.len();
        out.extend_from_slice(&dbg_bytes);
        let dsz = dbg_bytes.len();
        align_vec(&mut out, 8);
        let rdoff = out.len();
        let mut rela = [0u8; 24];
        put_u64(&mut rela, 0, addr_patch_off as u64);
        put_u64(&mut rela, 8, ((text_sym_idx as u64) << 32) | (abs64_reloc_type as u64));
        put_u64(&mut rela, 16, 0);
        out.extend_from_slice(&rela);
        (doff, dsz, rdoff, 24)
    } else {
        (0, 0, 0, 0)
    };

    align_vec(&mut out, 8);
    let shoff = out.len();
    let mut shdrs = vec![0u8; shnum * 64];
    write_elf64_shdr(&mut shdrs, sec_text as usize, sh_text, 1, 6, 0, text_off, text_sz, 0, 0, 16, 0);
    if let Some(s) = sec_rodata {
        write_elf64_shdr(&mut shdrs, s as usize, sh_rodata, 1, 2, 0, rodata_off, rodata_sz, 0, 0, 64, 0);
    }
    if let Some(s) = sec_bss {
        write_elf64_shdr(&mut shdrs, s as usize, sh_bss, 8, 3, 0, shstr_off, bss_size.max(128), 0, 0, 16, 0);
    }
    write_elf64_shdr(
        &mut shdrs,
        sec_symtab as usize,
        sh_symtab,
        2,
        0,
        0,
        sym_off,
        sym_sz,
        sec_strtab as u32,
        first_global_sym,
        8,
        24,
    );
    write_elf64_shdr(&mut shdrs, sec_strtab as usize, sh_strtab, 3, 0, 0, str_off, str_sz, 0, 0, 1, 0);
    write_elf64_shdr(&mut shdrs, sec_shstrtab as usize, sh_shstrtab, 3, 0, 0, shstr_off, shstr_sz, 0, 0, 1, 0);
    write_elf64_shdr(&mut shdrs, sec_gnustack as usize, sh_gnustack, 1, 0, 0, shstr_off, 0, 0, 0, 1, 0);
    if let Some(s) = sec_rela {
        write_elf64_shdr(
            &mut shdrs,
            s as usize,
            sh_relatext,
            4,
            0x40,
            0,
            rela_off,
            rela_sz,
            sec_symtab as u32,
            sec_text as u32,
            8,
            24,
        );
    }
    if let Some(s) = sec_debug_line {
        write_elf64_shdr(&mut shdrs, s as usize, sh_debug_line, 1, 0, 0, dbg_off, dbg_sz, 0, 0, 1, 0);
    }
    if let Some(s) = sec_rela_debug_line {
        write_elf64_shdr(
            &mut shdrs,
            s as usize,
            sh_rela_debug_line,
            4,
            0x40,
            0,
            rela_dbg_off,
            rela_dbg_sz,
            sec_symtab as u32,
            sec_debug_line.unwrap() as u32,
            8,
            24,
        );
    }
    out.extend_from_slice(&shdrs);
    write_elf64_ehdr(&mut out, ET_REL, e_machine, 0, 0, shoff as u64, 0, shnum as u16, sec_shstrtab);
    out
}

// ============================================================================
// 3. Standards-Compliant DWARF v4 `.debug_line` Builder
// ============================================================================

fn push_uleb128(buf: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        buf.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn push_sleb128(buf: &mut Vec<u8>, mut val: i64) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        buf.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

/// Build a DWARF v4 `.debug_line` section for x86-64 (`min_insn_len = 1`) or AArch64 (`min_insn_len = 4`).
/// Returns `(section_bytes, set_address_patch_offset)`.
pub fn build_dwarf_v4_debug_line(
    code_len: usize,
    source_files: &[String],
    line_entries: &[(usize, u32, u32)],
    base_addr: u64,
    min_insn_len: u8,
) -> (Vec<u8>, usize) {
    let min_step = min_insn_len.max(1) as usize;
    let mut out = Vec::<u8>::with_capacity(256);
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&4u16.to_le_bytes()); // DWARF v4
    let hdr_len_pos = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let hdr_start = out.len();

    out.push(min_step as u8); // minimum_instruction_length
    out.push(1);              // maximum_operations_per_instruction
    out.push(1);              // default_is_stmt
    out.push((-5i8) as u8);   // line_base
    out.push(14);             // line_range
    out.push(13);             // opcode_base
    out.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    out.push(0); // include_directories (empty)

    let fallback = ["<raisin>.rsn".to_string()];
    let files: &[String] = if source_files.is_empty() { &fallback } else { source_files };
    let max_fid = line_entries.iter().map(|e| e.1 as usize).max().unwrap_or(0);
    let n_files = files.len().max(max_fid + 1);
    for idx in 0..n_files {
        let name = files.get(idx).map(String::as_str).unwrap_or("<raisin>.rsn");
        out.extend_from_slice(name.as_bytes());
        out.push(0);
        out.push(0);
        out.push(0);
        out.push(0);
    }
    out.push(0);

    let hdr_len = (out.len() - hdr_start) as u32;
    put_u32(&mut out, hdr_len_pos, hdr_len);

    out.push(0x00);
    out.push(0x09);
    out.push(0x02); // DW_LNE_set_address
    let set_addr_off = out.len();
    out.extend_from_slice(&base_addr.to_le_bytes());

    let mut cur_pc: usize = 0;
    let mut cur_file: u32 = 1;
    let mut cur_line: i64 = 1;

    let mut entries = line_entries.to_vec();
    entries.sort_by_key(|e| e.0);
    for (text_off, fid, line) in entries {
        if line == 0 || text_off > code_len {
            continue;
        }
        let target_file = fid + 1;
        if target_file != cur_file {
            out.push(0x04);
            push_uleb128(&mut out, target_file as u64);
            cur_file = target_file;
        }
        if text_off > cur_pc {
            out.push(0x02);
            push_uleb128(&mut out, ((text_off - cur_pc) / min_step) as u64);
            cur_pc = text_off;
        }
        let dline = (line as i64) - cur_line;
        if dline != 0 {
            out.push(0x03);
            push_sleb128(&mut out, dline);
            cur_line = line as i64;
        }
        out.push(0x01);
    }
    if code_len > cur_pc {
        out.push(0x02);
        push_uleb128(&mut out, ((code_len - cur_pc) / min_step) as u64);
    }
    out.extend_from_slice(&[0x00, 0x01, 0x01]); // DW_LNE_end_sequence
    let unit_len = (out.len() - 4) as u32;
    put_u32(&mut out, 0, unit_len);
    (out, set_addr_off)
}

// ============================================================================
// 4. Shared `ArenaFreeze` Stack-Promotion Exclusion Analysis (x86-64 & ARM64!)
// ============================================================================

/// Compute, for every function in `module`, the set of local `ArenaInit` destination VRegs
/// that may ever reach `MirInst::ArenaFreeze` (either directly or transitively via `fn_freezes` / extern).
/// Both `raisin_x86` and `raisin_arm64` MUST forbid Tier-1 stack-arena promotion for these VRegs
/// so `SYS_mprotect(..., PROT_READ)` NEVER turns the caller's live stack page read-only!
pub fn compute_frozen_arena_exclusions(module: &MirModule) -> Vec<HashSet<VReg>> {
    let nfuncs = module.funcs.len();
    let mut fn_id_map: HashMap<&str, usize> = HashMap::with_capacity(nfuncs);
    for (fi, f) in module.funcs.iter().enumerate() {
        fn_id_map.insert(f.name.as_str(), fi);
    }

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
                                for pi in srcs {
                                    if e.insert(pi) {
                                        ch = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::ArenaFreeze { arena, .. } = inst {
                        if let Some(pis) = amap.get(arena) {
                            fn_freezes[fi].extend(pis.iter().copied());
                        }
                    }
                }
            }
        }
        param_aliases.push(amap);
    }

    // Transitive fixpoint across call graph
    let mut changed = true;
    while changed {
        changed = false;
        for (fi, f) in module.funcs.iter().enumerate() {
            let amap = &param_aliases[fi];
            if amap.is_empty() {
                continue;
            }
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Call { callee, args, is_extern, .. } = inst {
                        if *is_extern {
                            for arg in args {
                                if let Some(pis) = amap.get(arg) {
                                    for &pi in pis {
                                        if fn_freezes[fi].insert(pi) {
                                            changed = true;
                                        }
                                    }
                                }
                            }
                        } else if let Some(&cid) = fn_id_map.get(callee.as_str()) {
                            let callee_fr: Vec<usize> = fn_freezes[cid].iter().copied().collect();
                            for cpi in callee_fr {
                                if let Some(arg) = args.get(cpi) {
                                    if let Some(pis) = amap.get(arg) {
                                        for &pi in pis {
                                            if fn_freezes[fi].insert(pi) {
                                                changed = true;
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

    // Step 2: Propagate local `ArenaInit` VRegs -> aliases -> mark excluded if frozen directly/transitively.
    let mut out: Vec<HashSet<VReg>> = Vec::with_capacity(nfuncs);
    for f in &module.funcs {
        let mut local_origins: HashMap<VReg, HashSet<VReg>> = HashMap::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                if let MirInst::ArenaInit { dst, .. } = inst {
                    local_origins.entry(*dst).or_default().insert(*dst);
                }
            }
        }
        let mut ch = true;
        while ch {
            ch = false;
            for bb in &f.blocks {
                for inst in &bb.insts {
                    if let MirInst::Copy { dst, src, .. } = inst {
                        if let Some(origs) = local_origins.get(src).cloned() {
                            let e = local_origins.entry(*dst).or_default();
                            for o in origs {
                                if e.insert(o) {
                                    ch = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut excl: HashSet<VReg> = HashSet::new();
        for bb in &f.blocks {
            for inst in &bb.insts {
                match inst {
                    MirInst::ArenaFreeze { arena, .. } => {
                        if let Some(origs) = local_origins.get(arena) {
                            excl.extend(origs.iter().copied());
                        }
                    }
                    MirInst::Call { callee, args, is_extern, .. } => {
                        if *is_extern {
                            for arg in args {
                                if let Some(origs) = local_origins.get(arg) {
                                    excl.extend(origs.iter().copied());
                                }
                            }
                        } else if let Some(&cid) = fn_id_map.get(callee.as_str()) {
                            for &cpi in &fn_freezes[cid] {
                                if let Some(arg) = args.get(cpi) {
                                    if let Some(origs) = local_origins.get(arg) {
                                        excl.extend(origs.iter().copied());
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        out.push(excl);
    }
    out
}

// =================================================================================================
// Wave-26 (`PLT-030`, Rule-of-Two): Target-Neutral `check_alloc` RA Validator & `verify_emitted_*`
// =================================================================================================

/// Per-instruction physical register clobber contract emitted by each target backend (`x86` or `arm`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InstRegContract {
    pub clobber_gpr_before: u32,
    pub clobber_gpr_after: u32,
    pub clobber_fp_before: u32,
    pub clobber_fp_after: u32,
}

/// Target-neutral register assignment summary checked by `check_alloc`.
#[derive(Debug, Clone, Default)]
pub struct PhysRegAssignment {
    pub gpr_map: Vec<Option<u8>>,
    pub fp_map: Vec<Option<u8>>,
    pub used_callee_saved_gpr: u32,
    pub used_callee_saved_fp: u32,
    pub callee_saved_gpr_mask: u32,
    pub callee_saved_fp_mask: u32,
    pub forbidden_gpr_mask: u32,
    pub forbidden_fp_mask: u32,
    pub stack_slot_off: Vec<Option<i32>>,
    pub protected_save_range: Option<(i32, i32)>,
    pub skip_verify: bool,
}

/// Wave-26 (`PLT-030`, Carbon `P0-TRAP-05`):
/// Independent backward non-SSA CFG liveness & register-allocation verifier shared by BOTH `x86` and `arm`.
pub fn check_alloc(
    f: &crate::mir::MirFn,
    assign: &PhysRegAssignment,
    inst_contracts: &[Vec<InstRegContract>],
) -> Result<(), String> {
    if assign.skip_verify || f.blocks.is_empty() {
        return Ok(());
    }
    let n_vregs = f.vreg_types.len();
    let n_blocks = f.blocks.len();
    if inst_contracts.len() != n_blocks {
        return Err(format!("check_alloc[{}]: contract block count {} != {}", f.name, inst_contracts.len(), n_blocks));
    }

    for (v, &gopt) in assign.gpr_map.iter().enumerate() {
        if let Some(r) = gopt {
            if r >= 32 {
                return Err(format!("check_alloc[{}]: vreg {} invalid GPR {}", f.name, v, r));
            }
            let bit = 1u32 << r;
            if (assign.forbidden_gpr_mask & bit) != 0 {
                return Err(format!("check_alloc[{}]: vreg {} assigned forbidden GPR {}", f.name, v, r));
            }
            if (assign.callee_saved_gpr_mask & bit) != 0 && (assign.used_callee_saved_gpr & bit) == 0 {
                return Err(format!("check_alloc[{}]: vreg {} uses callee-saved GPR {} missing from prologue save mask", f.name, v, r));
            }
        }
    }
    for (v, &fopt) in assign.fp_map.iter().enumerate() {
        if let Some(r) = fopt {
            if r >= 32 {
                return Err(format!("check_alloc[{}]: vreg {} invalid FP reg {}", f.name, v, r));
            }
            let bit = 1u32 << r;
            if (assign.forbidden_fp_mask & bit) != 0 {
                return Err(format!("check_alloc[{}]: vreg {} assigned forbidden FP reg {}", f.name, v, r));
            }
            if (assign.callee_saved_fp_mask & bit) != 0 && (assign.used_callee_saved_fp & bit) == 0 {
                return Err(format!("check_alloc[{}]: vreg {} uses callee-saved FP reg {} missing from prologue save mask", f.name, v, r));
            }
        }
    }
    if let Some((save_lo, save_hi)) = assign.protected_save_range {
        for (v, &off_opt) in assign.stack_slot_off.iter().enumerate() {
            if let Some(off) = off_opt {
                if off >= save_lo && off < save_hi {
                    return Err(format!(
                        "check_alloc[{}]: vreg {} stack slot offset {} collides with protected callee-save range [{}, {})",
                        f.name, v, off, save_lo, save_hi
                    ));
                }
            }
        }
    }

    let words = (n_vregs + 63) / 64;
    let mut id_to_idx: HashMap<crate::mir::BlockId, usize> = HashMap::with_capacity(n_blocks);
    for (bi, blk) in f.blocks.iter().enumerate() {
        id_to_idx.insert(blk.id, bi);
    }
    let mut blk_use = vec![vec![0u64; words]; n_blocks];
    let mut blk_def = vec![vec![0u64; words]; n_blocks];
    for (bi, blk) in f.blocks.iter().enumerate() {
        for inst in &blk.insts {
            if !matches!(inst, crate::mir::MirInst::LoopHint { .. }) {
                crate::mir::for_each_mir_use(inst, |u| {
                    let ui = u as usize;
                    if ui < n_vregs && (blk_def[bi][ui >> 6] & (1u64 << (ui & 63))) == 0 {
                        blk_use[bi][ui >> 6] |= 1u64 << (ui & 63);
                    }
                });
            }
            crate::mir::for_each_mir_def(inst, |d| {
                let di = d as usize;
                if di < n_vregs {
                    blk_def[bi][di >> 6] |= 1u64 << (di & 63);
                }
            });
        }
        match blk.term {
            crate::mir::MirTerm::Branch { cond, .. } => {
                let ci = cond as usize;
                if ci < n_vregs && (blk_def[bi][ci >> 6] & (1u64 << (ci & 63))) == 0 {
                    blk_use[bi][ci >> 6] |= 1u64 << (ci & 63);
                }
            }
            crate::mir::MirTerm::Return(Some(rv)) => {
                let ri = rv as usize;
                if ri < n_vregs && (blk_def[bi][ri >> 6] & (1u64 << (ri & 63))) == 0 {
                    blk_use[bi][ri >> 6] |= 1u64 << (ri & 63);
                }
            }
            _ => {}
        }
    }
    let mut live_in = vec![vec![0u64; words]; n_blocks];
    let mut live_out = vec![vec![0u64; words]; n_blocks];
    let mut changed = true;
    let mut iters = 0usize;
    while changed && iters < n_blocks.saturating_mul(8).max(16) {
        changed = false;
        iters += 1;
        for bi in (0..n_blocks).rev() {
            let mut out = vec![0u64; words];
            match f.blocks[bi].term {
                crate::mir::MirTerm::Goto(t) => {
                    if let Some(&ti) = id_to_idx.get(&t) {
                        for w in 0..words { out[w] |= live_in[ti][w]; }
                    }
                }
                crate::mir::MirTerm::Branch { then_bb, else_bb, .. } => {
                    for tid in [then_bb, else_bb] {
                        if let Some(&ti) = id_to_idx.get(&tid) {
                            for w in 0..words { out[w] |= live_in[ti][w]; }
                        }
                    }
                }
                _ => {}
            }
            let mut inn = vec![0u64; words];
            for w in 0..words {
                inn[w] = blk_use[bi][w] | (out[w] & !blk_def[bi][w]);
            }
            if out != live_out[bi] { live_out[bi] = out; changed = true; }
            if inn != live_in[bi] { live_in[bi] = inn; changed = true; }
        }
    }

    let check_live_unique = |live: &[u64], blk_id: u32, where_str: &str| -> Result<(), String> {
        let mut seen_gpr = [u32::MAX; 32];
        let mut seen_fp = [u32::MAX; 32];
        for (w, &bits) in live.iter().enumerate() {
            let mut m = bits;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                let v = (w << 6) + tz;
                m &= m - 1;
                if let Some(r) = assign.gpr_map.get(v).copied().flatten() {
                    let prev = seen_gpr[r as usize];
                    if prev != u32::MAX {
                        return Err(format!(
                            "check_alloc[{}]: bb{} {} simultaneous live GPR {} collision between v{} and v{}",
                            f.name, blk_id, where_str, r, prev, v
                        ));
                    }
                    seen_gpr[r as usize] = v as u32;
                }
                if let Some(r) = assign.fp_map.get(v).copied().flatten() {
                    let prev = seen_fp[r as usize];
                    if prev != u32::MAX {
                        return Err(format!(
                            "check_alloc[{}]: bb{} {} simultaneous live FP reg {} collision between v{} and v{}",
                            f.name, blk_id, where_str, r, prev, v
                        ));
                    }
                    seen_fp[r as usize] = v as u32;
                }
            }
        }
        Ok(())
    };

    for (bi, blk) in f.blocks.iter().enumerate() {
        let contracts = &inst_contracts[bi];
        if contracts.len() != blk.insts.len() {
            return Err(format!("check_alloc[{}]: bb{} contract inst count {} != {}", f.name, blk.id, contracts.len(), blk.insts.len()));
        }
        let mut live = live_out[bi].clone();
        match blk.term {
            crate::mir::MirTerm::Branch { cond, .. } => {
                let ci = cond as usize;
                if ci < n_vregs { live[ci >> 6] |= 1u64 << (ci & 63); }
            }
            crate::mir::MirTerm::Return(Some(rv)) => {
                let ri = rv as usize;
                if ri < n_vregs { live[ri >> 6] |= 1u64 << (ri & 63); }
            }
            _ => {}
        }
        check_live_unique(&live, blk.id, "term")?;

        for ii in (0..blk.insts.len()).rev() {
            let inst = &blk.insts[ii];
            let c = contracts[ii];
            let mut live_across = live.clone();
            let mut defs_here = Vec::new();
            crate::mir::for_each_mir_def(inst, |d| {
                defs_here.push(d);
                let di = d as usize;
                if di < n_vregs { live_across[di >> 6] &= !(1u64 << (di & 63)); }
            });
            let clob_g = c.clobber_gpr_before | c.clobber_gpr_after;
            let clob_f = c.clobber_fp_before | c.clobber_fp_after;
            if clob_g != 0 || clob_f != 0 {
                for (w, &bits) in live_across.iter().enumerate() {
                    let mut m = bits;
                    while m != 0 {
                        let tz = m.trailing_zeros() as usize;
                        let v = (w << 6) + tz;
                        m &= m - 1;
                        if let Some(r) = assign.gpr_map.get(v).copied().flatten() {
                            if (clob_g & (1u32 << r)) != 0 {
                                return Err(format!(
                                    "check_alloc[{}]: bb{} inst #{} clobbers live-across v{} in GPR {}",
                                    f.name, blk.id, ii, v, r
                                ));
                            }
                        }
                        if let Some(r) = assign.fp_map.get(v).copied().flatten() {
                            if (clob_f & (1u32 << r)) != 0 {
                                return Err(format!(
                                    "check_alloc[{}]: bb{} inst #{} clobbers live-across v{} in FP reg {}",
                                    f.name, blk.id, ii, v, r
                                ));
                            }
                        }
                    }
                }
            }
            if c.clobber_gpr_after != 0 || c.clobber_fp_after != 0 {
                for d in &defs_here {
                    if let Some(r) = assign.gpr_map.get(*d as usize).copied().flatten() {
                        if (c.clobber_gpr_after & (1u32 << r)) != 0 {
                            return Err(format!(
                                "check_alloc[{}]: bb{} inst #{} clobber_gpr_after collides with def v{} in GPR {}",
                                f.name, blk.id, ii, d, r
                            ));
                        }
                    }
                    if let Some(r) = assign.fp_map.get(*d as usize).copied().flatten() {
                        if (c.clobber_fp_after & (1u32 << r)) != 0 {
                            return Err(format!(
                                "check_alloc[{}]: bb{} inst #{} clobber_fp_after collides with def v{} in FP reg {}",
                                f.name, blk.id, ii, d, r
                            ));
                        }
                    }
                }
            }
            live = live_across;
            if !matches!(inst, crate::mir::MirInst::LoopHint { .. }) {
                crate::mir::for_each_mir_use(inst, |u| {
                    let ui = u as usize;
                    if ui < n_vregs { live[ui >> 6] |= 1u64 << (ui & 63); }
                });
            }
            check_live_unique(&live, blk.id, &format!("inst#{}", ii))?;
        }
    }
    Ok(())
}

/// Wave-26 (`PLT-030`, Carbon `P0-TRAP-06` + `P1-FIX-03`):
/// Always-on post-emit ELF64 verifier (`ET_EXEC` and `ET_REL`).
pub fn verify_emitted_elf64(bytes: &[u8], expected_arch: TargetArch) -> Result<(), String> {
    if bytes.len() < 64 {
        return Err(format!("E_EMIT_VERIFY: ELF64 too short ({} bytes)", bytes.len()));
    }
    if &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err("E_EMIT_VERIFY: invalid ELF64 little-endian magic/class".into());
    }
    let rd16 = |off: usize| u16::from_le_bytes([bytes[off], bytes[off + 1]]);
    let rd32 = |off: usize| u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
    let rd64 = |off: usize| u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());

    let e_type = rd16(16);
    let e_machine = rd16(18);
    if e_machine != expected_arch.elf_machine() {
        return Err(format!("E_EMIT_VERIFY: e_machine {} != expected {}", e_machine, expected_arch.elf_machine()));
    }
    let e_entry = rd64(24);
    let e_phoff = rd64(32) as usize;
    let e_shoff = rd64(40) as usize;
    let e_phentsize = rd16(54) as usize;
    let e_phnum = rd16(56) as usize;
    let e_shentsize = rd16(58) as usize;
    let e_shnum = rd16(60) as usize;

    if e_type == ET_EXEC {
        if e_phnum == 0 || e_phentsize != 56 {
            return Err("E_EMIT_VERIFY: ET_EXEC missing valid program headers".into());
        }
        let ph_end = e_phoff.checked_add(e_phnum.saturating_mul(e_phentsize)).ok_or("E_EMIT_VERIFY: phdr overflow")?;
        if ph_end > bytes.len() {
            return Err("E_EMIT_VERIFY: program headers out of bounds".into());
        }
        let mut vaddr_pages: Vec<(u64, u64)> = Vec::new();
        let mut file_spans: Vec<(u64, u64)> = Vec::new();
        let mut entry_in_exec = false;
        for i in 0..e_phnum {
            let p = e_phoff + i * 56;
            let p_type = rd32(p);
            let p_flags = rd32(p + 4);
            let p_offset = rd64(p + 8);
            let p_vaddr = rd64(p + 16);
            let p_filesz = rd64(p + 32);
            let p_memsz = rd64(p + 40);
            let p_align = rd64(p + 48);
            if p_type == 1 {
                if (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
                    return Err(format!("E_EMIT_VERIFY: PT_LOAD #{} violates W^X (flags={:#x})", i, p_flags));
                }
                if p_filesz > p_memsz {
                    return Err(format!("E_EMIT_VERIFY: PT_LOAD #{} filesz > memsz", i));
                }
                if p_offset.checked_add(p_filesz).map_or(true, |e| e > bytes.len() as u64) {
                    return Err(format!("E_EMIT_VERIFY: PT_LOAD #{} file range out of bounds", i));
                }
                let align = p_align.max(1);
                if !align.is_power_of_two() {
                    return Err(format!("E_EMIT_VERIFY: PT_LOAD #{} non-power-of-two p_align {}", i, p_align));
                }
                if (p_offset & (align - 1)) != (p_vaddr & (align - 1)) {
                    return Err(format!(
                        "E_EMIT_VERIFY: PT_LOAD #{} misaligned p_offset={:#x} vs p_vaddr={:#x} (p_align={:#x})",
                        i, p_offset, p_vaddr, align
                    ));
                }
                let v_lo = p_vaddr & !(align - 1);
                let v_hi = align_up_u64(p_vaddr.saturating_add(p_memsz.max(1)), align);
                for &(ov_lo, ov_hi) in &vaddr_pages {
                    if v_lo < ov_hi && ov_lo < v_hi {
                        return Err(format!(
                            "E_EMIT_VERIFY: PT_LOAD #{} vaddr page range [{:#x},{:#x}) overlaps [{:#x},{:#x})",
                            i, v_lo, v_hi, ov_lo, ov_hi
                        ));
                    }
                }
                vaddr_pages.push((v_lo, v_hi));
                if p_filesz > 0 {
                    let f_lo = p_offset;
                    let f_hi = p_offset + p_filesz;
                    for &(of_lo, of_hi) in &file_spans {
                        if f_lo < of_hi && of_lo < f_hi {
                            return Err(format!(
                                "E_EMIT_VERIFY: PT_LOAD #{} file span [{:#x},{:#x}) overlaps [{:#x},{:#x})",
                                i, f_lo, f_hi, of_lo, of_hi
                            ));
                        }
                    }
                    file_spans.push((f_lo, f_hi));
                }
                if (p_flags & PF_X) != 0 && e_entry >= p_vaddr && e_entry < p_vaddr.saturating_add(p_filesz) {
                    entry_in_exec = true;
                }
            }
        }
        if !entry_in_exec {
            return Err(format!("E_EMIT_VERIFY: e_entry {:#x} not inside any PF_X PT_LOAD", e_entry));
        }
    }

    if e_shnum > 0 {
        if e_shentsize != 64 {
            return Err(format!("E_EMIT_VERIFY: unexpected e_shentsize {}", e_shentsize));
        }
        let sh_end = e_shoff.checked_add(e_shnum.saturating_mul(64)).ok_or("E_EMIT_VERIFY: shdr overflow")?;
        if sh_end > bytes.len() {
            return Err("E_EMIT_VERIFY: section headers out of bounds".into());
        }
        for i in 0..e_shnum {
            let s = e_shoff + i * 64;
            let sh_type = rd32(s + 4);
            let sh_offset = rd64(s + 24);
            let sh_size = rd64(s + 32);
            if sh_type != 0 && sh_type != 8 {
                if sh_offset.checked_add(sh_size).map_or(true, |e| e > bytes.len() as u64) {
                    return Err(format!("E_EMIT_VERIFY: section #{} out of bounds", i));
                }
            }
        }
    }
    Ok(())
}

/// Exact AArch64 instruction-class GPR `x18` detector (`PLT-030`, Carbon `P0-TRAP-06` + `P1-FIX-03`).
pub fn a64_insn_uses_gpr18(insn: u32) -> bool {
    let op0 = (insn >> 25) & 0xF;
    let rd = insn & 0x1F;
    let rn = (insn >> 5) & 0x1F;
    let rt2_ra = (insn >> 10) & 0x1F;
    let rm_rs = (insn >> 16) & 0x1F;

    match op0 {
        0x8 | 0x9 => {
            let op_dp = (insn >> 23) & 0x7;
            match op_dp {
                0 | 1 => rd == 18,
                5 => rd == 18,
                2 | 3 | 4 | 6 => rd == 18 || rn == 18,
                7 => rd == 18 || rn == 18 || rm_rs == 18,
                _ => false,
            }
        }
        0xA | 0xB => {
            let top3 = (insn >> 29) & 0x7;
            let op1 = (insn >> 22) & 0xF;
            if (insn & 0x7C00_0000) == 0x1400_0000 {
                false
            } else if (insn & 0xFF00_0010) == 0x5400_0000 {
                false
            } else if (insn & 0x7E00_0000) == 0x3400_0000 || (insn & 0x7E00_0000) == 0x3600_0000 {
                rd == 18
            } else if top3 == 0x6 && (op1 & 0xC) == 0x8 {
                rn == 18
            } else if (insn & 0xFFE0_0000) == 0xD510_0000 || (insn & 0xFFE0_0000) == 0xD530_0000 {
                rd == 18
            } else {
                false
            }
        }
        0x4 | 0x6 | 0xC | 0xE => {
            let is_fp_simd = ((insn >> 26) & 1) == 1;
            let op_hi = (insn >> 28) & 0xF;
            if (insn & 0x3B00_0000) == 0x1800_0000 {
                !is_fp_simd && rd == 18
            } else if (insn & 0x3E00_0000) == 0x0800_0000 {
                rd == 18 || rn == 18 || rm_rs == 18
            } else if (insn & 0x3A00_0000) == 0x2800_0000 {
                rn == 18 || (!is_fp_simd && (rd == 18 || rt2_ra == 18))
            } else if (insn & 0x3A00_0000) == 0x3800_0000 {
                let has_rm = ((insn >> 24) & 1) == 0 && ((insn >> 21) & 1) == 1;
                rn == 18 || (has_rm && rm_rs == 18) || (!is_fp_simd && rd == 18)
            } else if (op_hi & 0x3) == 0 && is_fp_simd {
                rn == 18
            } else {
                false
            }
        }
        0x5 | 0xD => {
            let is_3src = ((insn >> 24) & 0x1F) == 0x1B;
            rd == 18 || rn == 18 || rm_rs == 18 || (is_3src && rt2_ra == 18)
        }
        0x7 | 0xF => {
            if (insn & 0x5F20_FC00) == 0x1E20_0000 {
                let opcode = (insn >> 16) & 0x7;
                let rmode = (insn >> 19) & 0x3;
                match (rmode, opcode) {
                    (0, 6) | (1, 6) => rd == 18,
                    (0, 7) | (1, 7) => rn == 18,
                    (_, 2) | (_, 3) => rn == 18,
                    (_, 0) | (_, 1) => rd == 18,
                    _ => false,
                }
            } else if (insn & 0xBF20_FC00) == 0x0E00_0C00 || (insn & 0xBF20_FC00) == 0x0E00_1C00 {
                rn == 18
            } else if (insn & 0xBF20_FC00) == 0x0E00_3C00 {
                rd == 18
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Wave-26 (`PLT-030`, Carbon `P0-TRAP-06` + `P1-FIX-03`):
/// Always-on post-emit Apple Silicon Mach-O 64-bit `MH_OBJECT` verifier.
pub fn verify_emitted_macho_arm64(bytes: &[u8]) -> Result<(), String> {
    if bytes.len() < 32 {
        return Err(format!("E_EMIT_VERIFY: Mach-O too short ({} bytes)", bytes.len()));
    }
    let rd32 = |off: usize| u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
    let rd64 = |off: usize| u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());

    if rd32(0) != 0xFEED_FACF {
        return Err(format!("E_EMIT_VERIFY: invalid Mach-O64 magic {:#x}", rd32(0)));
    }
    if rd32(4) != 0x0100_000C {
        return Err(format!("E_EMIT_VERIFY: expected CPU_TYPE_ARM64, got {:#x}", rd32(4)));
    }
    if rd32(12) != 1 {
        return Err(format!("E_EMIT_VERIFY: expected MH_OBJECT (1), got {}", rd32(12)));
    }
    let ncmds = rd32(16) as usize;
    let sizeofcmds = rd32(20) as usize;
    if 32 + sizeofcmds > bytes.len() {
        return Err("E_EMIT_VERIFY: Mach-O load commands exceed file length".into());
    }
    let mut off = 32usize;
    let mut saw_seg = false;
    let mut saw_build_ver = false;
    for _ in 0..ncmds {
        if off + 8 > 32 + sizeofcmds {
            return Err("E_EMIT_VERIFY: truncated Mach-O load command".into());
        }
        let cmd = rd32(off);
        let cmdsize = rd32(off + 4) as usize;
        if cmdsize < 8 || off + cmdsize > 32 + sizeofcmds {
            return Err("E_EMIT_VERIFY: invalid Mach-O load command size".into());
        }
        if cmd == 0x19 {
            saw_seg = true;
            if cmdsize < 72 {
                return Err("E_EMIT_VERIFY: truncated LC_SEGMENT_64".into());
            }
            let nsects = rd32(off + 64) as usize;
            if 72 + nsects * 80 > cmdsize {
                return Err("E_EMIT_VERIFY: LC_SEGMENT_64 sections exceed cmdsize".into());
            }
            for si in 0..nsects {
                let s = off + 72 + si * 80;
                let sect_size = rd64(s + 40) as usize;
                let sect_off = rd32(s + 48) as usize;
                let reloff = rd32(s + 56) as usize;
                let nreloc = rd32(s + 60) as usize;
                let flags = rd32(s + 64);
                let is_zerofill = (flags & 0xFF) == 1;
                if !is_zerofill && sect_off.checked_add(sect_size).map_or(true, |e| e > bytes.len()) {
                    return Err(format!("E_EMIT_VERIFY: Mach-O section #{} file range out of bounds", si));
                }
                if nreloc > 0 && reloff.checked_add(nreloc.saturating_mul(8)).map_or(true, |e| e > bytes.len()) {
                    return Err(format!("E_EMIT_VERIFY: Mach-O section #{} relocations out of bounds", si));
                }
                if (flags & 0x8000_0000) != 0 {
                    if sect_size % 4 != 0 {
                        return Err("E_EMIT_VERIFY: ARM64 __text size not 4-byte aligned".into());
                    }
                    for woff in (0..sect_size).step_by(4) {
                        let insn = rd32(sect_off + woff);
                        if insn == 0xD400_0001 {
                            return Err(format!("E_EMIT_VERIFY: Mach-O __text+{:#x} contains forbidden Linux svc #0", woff));
                        }
                        if a64_insn_uses_gpr18(insn) {
                            return Err(format!("E_EMIT_VERIFY: Mach-O __text+{:#x} ({:#010x}) references Darwin-reserved GPR x18", woff, insn));
                        }
                    }
                }
            }
        } else if cmd == 0x32 {
            saw_build_ver = true;
        }
        off += cmdsize;
    }
    if !saw_seg {
        return Err("E_EMIT_VERIFY: Mach-O missing LC_SEGMENT_64".into());
    }
    if !saw_build_ver {
        return Err("E_EMIT_VERIFY: Mach-O missing LC_BUILD_VERSION".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_to_mir;

    #[test]
    fn target_arch_and_arm_features_match_v24_contracts() {
        assert_eq!(TargetArch::X86_64Linux.elf_machine(), 62);
        assert_eq!(TargetArch::X86_64Linux.elf_p_align(), 4096);
        assert_eq!(TargetArch::Arm64Linux.elf_machine(), 183);
        assert_eq!(TargetArch::Arm64Linux.elf_p_align(), 65536);
        assert_eq!(TargetArch::Arm64MacOS.symbol_prefix(), "_");
        assert_eq!(ArmCpuFeatures::baseline_v80().hwcap_bits(), 0);
        assert!(!ArmCpuFeatures::baseline_v80().lse_atomics);
        assert!(ArmCpuFeatures::dispatch().dispatch);
        assert_eq!(
            ArmCpuFeatures::apple_silicon().hwcap_bits(),
            ARM64_HWCAP_AES | ARM64_HWCAP_PMULL | ARM64_HWCAP_SHA2 | ARM64_HWCAP_CRC32 | ARM64_HWCAP_ATOMICS
        );
    }

    #[test]
    fn emit_c_header_and_elf64_arm64_reloc_obj() {
        let src = r#"
module m_plt027;
@export("raisin_add_slice")
fn add_slice(xs: Slice<u8>, out: MutSlice<u64>, tag: inout u32) -> u64 effect(pure) {
    tag = 1u32;
    return xs.len +% out.len;
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let hdr = emit_c_header(&mir).unwrap();
        assert!(hdr.contains("uint64_t raisin_add_slice(const uint8_t* xs_ptr, uint64_t xs_len, uint64_t* out_ptr, uint64_t out_len, uint32_t* tag);"));

        // Emit minimal AArch64 ET_REL .o (`ret` = 0xD65F03C0) with DWARF v4 .debug_line
        let ret_code = 0xD65F_03C0u32.to_le_bytes();
        let syms = vec![ObjFuncSym {
            name: "raisin_add_slice".into(),
            offset: 0,
            size: 4,
            is_global: true,
        }];
        let obj = emit_elf64_reloc_obj(
            EM_AARCH64,
            &ret_code,
            &[1, 2, 3, 4],
            64,
            &syms,
            &[],
            &["m_plt027.rsn".into()],
            &[(0, 0, 3)],
            true,
            257, // R_AARCH64_ABS64
            4,
        );
        assert_eq!(&obj[0..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes([obj[16], obj[17]]), ET_REL);
        assert_eq!(u16::from_le_bytes([obj[18], obj[19]]), EM_AARCH64);
    }

    #[test]
    fn compute_frozen_arena_exclusions_catches_transitive_freeze() {
        let src = r#"
module m_freeze_excl;
fn helper(a: inout Arena) -> void effect(mem) {
    a.freeze();
}
fn caller() -> u64 effect(mem) {
    arena small(512u64) {
        helper(small);
    }
    return 0u64;
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let excl = compute_frozen_arena_exclusions(&mir);
        let caller_idx = mir.funcs.iter().position(|f| f.name == "caller").unwrap();
        assert!(!excl[caller_idx].is_empty(), "transitive ArenaFreeze must exclude stack promotion!");
    }

    #[test]
    fn plt030_a64_x18_decoder_and_check_alloc_and_verify_emitted() {
        // 1. BL +72 bytes has low 5 bits == 18 (0b10010), MUST NOT false-positive!
        assert!(!a64_insn_uses_gpr18(0x9400_0012));
        // 2. Pure NEON `fadd v18.4s, v18.4s, v18.4s` (0x4E20_D400 | 18 | (18<<5) | (18<<16)), MUST NOT false-positive!
        assert!(!a64_insn_uses_gpr18(0x4E32_D652));
        // 3. `cbz x18, +8` (0xB400_0052) MUST be caught!
        assert!(a64_insn_uses_gpr18(0xB400_0052));
        // 4. `ldr q0, [x18]` (0x3DC0_0240) MUST be caught (base Rn = x18)!
        assert!(a64_insn_uses_gpr18(0x3DC0_0240));
        // 5. `add x0, x1, x18` (0x8B12_0020) MUST be caught!
        assert!(a64_insn_uses_gpr18(0x8B12_0020));

        // 6. check_alloc catches live-across clobber, protected stack collision & forbidden reg
        let mir = compile_to_mir("module m; fn f(a: u64, b: u64) -> u64 effect(pure) { let c: u64 = a +% b; return c +% a; }").unwrap();
        let f = &mir.funcs[0];
        let mut assign = PhysRegAssignment {
            gpr_map: vec![None; f.vreg_types.len()],
            fp_map: vec![None; f.vreg_types.len()],
            used_callee_saved_gpr: 1u32 << 19,
            callee_saved_gpr_mask: 0x0FF8_0000,
            forbidden_gpr_mask: 1u32 << 18,
            stack_slot_off: vec![None; f.vreg_types.len()],
            protected_save_range: Some((16, 32)),
            ..PhysRegAssignment::default()
        };
        assign.gpr_map[f.params[0].vreg as usize] = Some(19);
        let contracts: Vec<Vec<InstRegContract>> = f.blocks.iter().map(|b| vec![InstRegContract::default(); b.insts.len()]).collect();
        assert!(check_alloc(f, &assign, &contracts).is_ok());

        // Inject forbidden x18 -> rejected!
        assign.gpr_map[f.params[1].vreg as usize] = Some(18);
        assert!(check_alloc(f, &assign, &contracts).is_err());

        // Inject vreg_off = 16 protected save-range collision -> rejected!
        assign.gpr_map[f.params[1].vreg as usize] = None;
        assign.stack_slot_off[f.params[1].vreg as usize] = Some(16);
        assert!(check_alloc(f, &assign, &contracts).is_err());

        // 7. verify_emitted_elf64 validates clean ARM64 ET_REL object
        let ret_code = 0xD65F_03C0u32.to_le_bytes();
        let obj = emit_elf64_reloc_obj(
            EM_AARCH64, &ret_code, &[1, 2, 3, 4], 64,
            &[ObjFuncSym { name: "f".into(), offset: 0, size: 4, is_global: true }],
            &[], &["m.rsn".into()], &[(0, 0, 1)], true, 257, 4,
        );
        assert!(verify_emitted_elf64(&obj, TargetArch::Arm64Linux).is_ok());
    }
}
