// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 Apple Silicon `aarch64-apple-darwin` Mach-O 64-Bit `MH_OBJECT` Writer (`ARM-003`).
//!
//! Emits native macOS Apple Silicon `.o` objects ready to link directly with Apple `cc`/`ld`:
//! - `MH_MAGIC_64` (`0xFEEDFACF`), `CPU_TYPE_ARM64` (`0x0100000C`), `CPU_SUBTYPE_ARM64_ALL` (`0`)
//! - `LC_SEGMENT_64` containing `__TEXT,__text` (`16B` aligned) + optional 64B-aligned `__TEXT,__const`
//!   + optional `__DATA,__bss` (`S_ZEROFILL`)
//! - `LC_BUILD_VERSION` (`PLATFORM_MACOS = 1`, `minos = 14.0.0`, `sdk = 14.0.0`)
//! - `LC_SYMTAB` with `_`-prefixed global C symbols (`N_SECT | N_EXT`) & section relocations:
//!   - `ARM64_RELOC_BRANCH26` (`2`, `pcrel=1`, `length=2`, `extern=1`)
//!   - `ARM64_RELOC_PAGE21` (`3`, `pcrel=1`, `length=2`, `extern=1`)
//!   - `ARM64_RELOC_PAGEOFF12` (`4`, `pcrel=0`, `length=2`, `extern=1`)
//!   - `ARM64_RELOC_ADDEND` (`10`, `pcrel=0`, `length=2`, `extern=0`, `r_symbolnum=addend24`)
//! - Strict Mach-O Hygiene Gate: refuses to emit FFI `.o` if ANY Linux `svc #0` (`0xD4000001`)
//!   instruction appears in `.text`!

use std::collections::HashMap;
use raisin_core::codegen_common::{align_vec, push_cstr, put_u32, put_u64, verify_emitted_macho_arm64};
use crate::lower_arm64::CompiledArm64Module;

const MH_MAGIC_64: u32 = 0xFEED_FACF;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64_ALL: u32 = 0;
const MH_OBJECT: u32 = 1;
/// Do NOT set `MH_SUBSECTIONS_VIA_SYMBOLS` (`0x2000`): internal `bl` calls inside
/// `__TEXT,__text` (and runtime helper stubs) use pre-resolved PC-relative offsets
/// without per-call `ARM64_RELOC_BRANCH26` relocations. Keeping `flags = 0` guarantees
/// Apple `ld64 -dead_strip` (enabled by default by `rustc` on macOS) preserves the
/// entire `__TEXT,__text` section as one indivisible atom.
const MH_FLAGS_OBJECT: u32 = 0;

const LC_SYMTAB: u32 = 0x02;
const LC_SEGMENT_64: u32 = 0x19;
const LC_BUILD_VERSION: u32 = 0x32;

const PLATFORM_MACOS: u32 = 1;
const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;
const S_ZEROFILL: u32 = 0x0000_0001;

const ARM64_RELOC_BRANCH26: u32 = 2;
const ARM64_RELOC_PAGE21: u32 = 3;
const ARM64_RELOC_PAGEOFF12: u32 = 4;
const ARM64_RELOC_ADDEND: u32 = 10;

const N_UNDF: u8 = 0x00;
const N_SECT: u8 = 0x0E;
const N_EXT: u8 = 0x01;

fn write_fixed16(buf: &mut [u8], off: usize, s: &str) {
    let b = s.as_bytes();
    let n = b.len().min(16);
    buf[off..off + n].copy_from_slice(&b[..n]);
}

/// Pack a Mach-O 8-byte `relocation_info` entry (`r_address: i32`, bitfields `r_symbolnum:24, pcrel:1, len:2, ext:1, type:4`).
fn push_macho_reloc(
    out: &mut Vec<u8>,
    r_address: u32,
    r_symbolnum: u32,
    r_pcrel: bool,
    r_length: u32,
    r_extern: bool,
    r_type: u32,
) {
    out.extend_from_slice(&r_address.to_le_bytes());
    let bits: u32 = (r_symbolnum & 0x00FF_FFFF)
        | ((r_pcrel as u32) << 24)
        | ((r_length & 3) << 25)
        | ((r_extern as u32) << 27)
        | ((r_type & 0xF) << 28);
    out.extend_from_slice(&bits.to_le_bytes());
}

/// Emit a native Apple Silicon Mach-O 64-bit `MH_OBJECT` (`.o`) file directly from `CompiledArm64Module`.
pub fn emit_arm64_macho_obj(compiled: &CompiledArm64Module) -> Result<Vec<u8>, String> {
    // Hard Mach-O FFI Hygiene Check: zero Linux `svc #0` (`0xD4000001`) instructions allowed!
    for (idx, chunk) in compiled.code.chunks_exact(4).enumerate() {
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        if word == 0xD400_0001 {
            return Err(format!(
                "E_MACHO_LINUX_SVC: refusing Mach-O FFI emission with Linux `svc #0` at .text+{:#x}",
                idx * 4
            ));
        }
    }

    let has_const = !compiled.rodata.is_empty() || !compiled.reloc_rodata.is_empty();
    let has_bss = !compiled.reloc_bss.is_empty();
    let nsects: u32 = 1 + (has_const as u32) + (has_bss as u32);

    let sec_text: u8 = 1;
    let sec_const: Option<u8> = if has_const { Some(2) } else { None };
    let sec_bss: Option<u8> = if has_bss { Some(if has_const { 3 } else { 2 }) } else { None };

    // Build Mach-O symbol table (`nlist_64`, 16 bytes each) and string table (starts with `\0`).
    let mut strtab: Vec<u8> = vec![0u8];
    let mut syms: Vec<(u32, u8, u8, u16, u64)> = Vec::new(); // (strx, type, sect, desc, value)

    // Local section anchor symbols for `__TEXT,__const` and `__DATA,__bss` so PAGE21/PAGEOFF12 work cleanly
    // with Apple `ld` (`r_extern = 1` pointing to an internal `N_SECT` label symbol!).
    let const_sym_idx = sec_const.map(|sec| {
        let idx = syms.len() as u32;
        let sx = push_cstr(&mut strtab, "l_raisin_const");
        syms.push((sx, N_SECT, sec, 0, 0)); // vmaddr patched once section vms known
        idx
    });
    let bss_sym_idx = sec_bss.map(|sec| {
        let idx = syms.len() as u32;
        let sx = push_cstr(&mut strtab, "l_raisin_bss");
        syms.push((sx, N_SECT, sec, 0, 0));
        idx
    });

    // Exported & internal function symbols (Darwin prefixes global C symbols with `_`)
    for fi in &compiled.funcs {
        let is_glob = fi.is_exported || fi.name == "main";
        let sym_name = if is_glob {
            format!("_{}", fi.export_sym)
        } else {
            format!("l_fn_{}", fi.export_sym)
        };
        let sx = push_cstr(&mut strtab, &sym_name);
        let n_type = if is_glob { N_SECT | N_EXT } else { N_SECT };
        syms.push((sx, n_type, sec_text, 0, fi.offset as u64));
    }

    // Undefined external call symbols (`_sym`)
    let mut ext_sym_map: HashMap<String, u32> = HashMap::new();
    for &(_, ref name) in &compiled.reloc_calls {
        if !ext_sym_map.contains_key(name) {
            let idx = syms.len() as u32;
            let sx = push_cstr(&mut strtab, &format!("_{}", name));
            syms.push((sx, N_UNDF | N_EXT, 0, 0, 0));
            ext_sym_map.insert(name.clone(), idx);
        }
    }

    // Build `__TEXT,__text` relocation entries (Apple `ld` expects `ARM64_RELOC_ADDEND` immediately
    // BEFORE `ARM64_RELOC_PAGE21` / `ARM64_RELOC_PAGEOFF12` when addend != 0!).
    let mut relocs: Vec<u8> = Vec::new();
    let mut nreloc: u32 = 0;

    for &(off, ref sym) in &compiled.reloc_calls {
        let sidx = *ext_sym_map.get(sym).unwrap_or(&0);
        push_macho_reloc(&mut relocs, off as u32, sidx, true, 2, true, ARM64_RELOC_BRANCH26);
        nreloc += 1;
    }
    for &(off, ro_id, extra) in &compiled.reloc_rodata {
        let ro_off = *compiled
            .rodata_offsets
            .get(ro_id as usize)
            .ok_or_else(|| format!("arm64 Mach-O: bad rodata_id {}", ro_id))?;
        let addend = ((ro_off as i64) + extra) as u32;
        let sidx = const_sym_idx.unwrap_or(0);
        if addend != 0 {
            push_macho_reloc(&mut relocs, off as u32, addend, false, 2, false, ARM64_RELOC_ADDEND);
            nreloc += 1;
        }
        push_macho_reloc(&mut relocs, off as u32, sidx, true, 2, true, ARM64_RELOC_PAGE21);
        nreloc += 1;
        if addend != 0 {
            push_macho_reloc(&mut relocs, (off + 4) as u32, addend, false, 2, false, ARM64_RELOC_ADDEND);
            nreloc += 1;
        }
        push_macho_reloc(&mut relocs, (off + 4) as u32, sidx, false, 2, true, ARM64_RELOC_PAGEOFF12);
        nreloc += 1;
    }
    for &(off, bss_off) in &compiled.reloc_bss {
        let sidx = bss_sym_idx.unwrap_or(0);
        if bss_off != 0 {
            push_macho_reloc(&mut relocs, off as u32, bss_off, false, 2, false, ARM64_RELOC_ADDEND);
            nreloc += 1;
        }
        push_macho_reloc(&mut relocs, off as u32, sidx, true, 2, true, ARM64_RELOC_PAGE21);
        nreloc += 1;
        if bss_off != 0 {
            push_macho_reloc(&mut relocs, (off + 4) as u32, bss_off, false, 2, false, ARM64_RELOC_ADDEND);
            nreloc += 1;
        }
        push_macho_reloc(&mut relocs, (off + 4) as u32, sidx, false, 2, true, ARM64_RELOC_PAGEOFF12);
        nreloc += 1;
    }

    // Header + Load Commands size calculation
    // mach_header_64: 32 bytes
    // LC_SEGMENT_64:  72 + nsects * 80 bytes
    // LC_BUILD_VERSION: 24 bytes
    // LC_SYMTAB:      24 bytes
    let seg_cmdsize = 72u32 + nsects * 80;
    let build_ver_cmdsize = 24u32;
    let symtab_cmdsize = 24u32;
    let sizeofcmds = seg_cmdsize + build_ver_cmdsize + symtab_cmdsize;

    let mut out = vec![0u8; (32 + sizeofcmds) as usize];

    // Section payload layout (starting after load commands, aligned cleanly)
    align_vec(&mut out, 16);
    let text_file_off = out.len();
    let text_vmaddr: u64 = 0;
    let text_size = compiled.code.len() as u64;
    out.extend_from_slice(&compiled.code);

    let (const_vmaddr, const_file_off, const_size) = if has_const {
        align_vec(&mut out, 64);
        let foff = out.len();
        let vm = (foff - text_file_off) as u64;
        let mut ro = compiled.rodata.clone();
        if ro.is_empty() {
            ro.resize(64, 0);
        }
        let sz = ro.len() as u64;
        out.extend_from_slice(&ro);
        (vm, foff, sz)
    } else {
        (0, 0, 0)
    };

    let seg_filesize = (out.len() - text_file_off) as u64;
    let (bss_vmaddr, bss_size) = if has_bss {
        let vm = (seg_filesize + 15) & !15;
        (vm, 128u64)
    } else {
        (0, 0)
    };
    let seg_vmsize = if has_bss { bss_vmaddr + bss_size } else { seg_filesize };

    // Patch anchor symbol addresses now that section vmaddrs are fixed
    if let Some(ci) = const_sym_idx {
        syms[ci as usize].4 = const_vmaddr;
    }
    if let Some(bi) = bss_sym_idx {
        syms[bi as usize].4 = bss_vmaddr;
    }

    // Relocations + Symtab + Strtab
    align_vec(&mut out, 8);
    let reloff = if nreloc > 0 { out.len() as u32 } else { 0 };
    out.extend_from_slice(&relocs);

    align_vec(&mut out, 8);
    let symoff = out.len() as u32;
    let nsyms = syms.len() as u32;
    for &(strx, n_type, n_sect, n_desc, n_value) in &syms {
        out.extend_from_slice(&strx.to_le_bytes());
        out.push(n_type);
        out.push(n_sect);
        out.extend_from_slice(&n_desc.to_le_bytes());
        out.extend_from_slice(&n_value.to_le_bytes());
    }

    let stroff = out.len() as u32;
    align_vec(&mut strtab, 4);
    let strsize = strtab.len() as u32;
    out.extend_from_slice(&strtab);

    // ---- Write mach_header_64 (32 bytes) ----
    put_u32(&mut out, 0, MH_MAGIC_64);
    put_u32(&mut out, 4, CPU_TYPE_ARM64);
    put_u32(&mut out, 8, CPU_SUBTYPE_ARM64_ALL);
    put_u32(&mut out, 12, MH_OBJECT);
    put_u32(&mut out, 16, 3); // ncmds = LC_SEGMENT_64 + LC_BUILD_VERSION + LC_SYMTAB
    put_u32(&mut out, 20, sizeofcmds);
    put_u32(&mut out, 24, MH_FLAGS_OBJECT);
    put_u32(&mut out, 28, 0);

    // ---- Write LC_SEGMENT_64 ----
    let mut lc = 32usize;
    put_u32(&mut out, lc, LC_SEGMENT_64);
    put_u32(&mut out, lc + 4, seg_cmdsize);
    // segname = "" (standard for MH_OBJECT)
    put_u64(&mut out, lc + 24, 0); // vmaddr
    put_u64(&mut out, lc + 32, seg_vmsize);
    put_u64(&mut out, lc + 40, text_file_off as u64);
    put_u64(&mut out, lc + 48, seg_filesize);
    put_u32(&mut out, lc + 56, 7); // maxprot = RWX
    put_u32(&mut out, lc + 60, 7); // initprot = RWX
    put_u32(&mut out, lc + 64, nsects);
    put_u32(&mut out, lc + 68, 0);
    let mut sc = lc + 72;

    // Section 1: __TEXT,__text
    write_fixed16(&mut out, sc, "__text");
    write_fixed16(&mut out, sc + 16, "__TEXT");
    put_u64(&mut out, sc + 32, text_vmaddr);
    put_u64(&mut out, sc + 40, text_size);
    put_u32(&mut out, sc + 48, text_file_off as u32);
    put_u32(&mut out, sc + 52, 4); // align = 2^4 = 16
    put_u32(&mut out, sc + 56, reloff);
    put_u32(&mut out, sc + 60, nreloc);
    put_u32(&mut out, sc + 64, S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS);
    sc += 80;

    if has_const {
        write_fixed16(&mut out, sc, "__const");
        write_fixed16(&mut out, sc + 16, "__TEXT");
        put_u64(&mut out, sc + 32, const_vmaddr);
        put_u64(&mut out, sc + 40, const_size);
        put_u32(&mut out, sc + 48, const_file_off as u32);
        put_u32(&mut out, sc + 52, 6); // align = 2^6 = 64
        put_u32(&mut out, sc + 56, 0);
        put_u32(&mut out, sc + 60, 0);
        put_u32(&mut out, sc + 64, 0);
        sc += 80;
    }
    if has_bss {
        write_fixed16(&mut out, sc, "__bss");
        write_fixed16(&mut out, sc + 16, "__DATA");
        put_u64(&mut out, sc + 32, bss_vmaddr);
        put_u64(&mut out, sc + 40, bss_size);
        put_u32(&mut out, sc + 48, 0);
        put_u32(&mut out, sc + 52, 4); // align = 16
        put_u32(&mut out, sc + 56, 0);
        put_u32(&mut out, sc + 60, 0);
        put_u32(&mut out, sc + 64, S_ZEROFILL);
    }

    // ---- Write LC_BUILD_VERSION (macOS 14.0.0) ----
    lc += seg_cmdsize as usize;
    put_u32(&mut out, lc, LC_BUILD_VERSION);
    put_u32(&mut out, lc + 4, build_ver_cmdsize);
    put_u32(&mut out, lc + 8, PLATFORM_MACOS);
    put_u32(&mut out, lc + 12, 0x000E_0000); // minos = 14.0.0
    put_u32(&mut out, lc + 16, 0x000E_0000); // sdk = 14.0.0
    put_u32(&mut out, lc + 20, 0);           // ntools = 0

    // ---- Write LC_SYMTAB ----
    lc += build_ver_cmdsize as usize;
    put_u32(&mut out, lc, LC_SYMTAB);
    put_u32(&mut out, lc + 4, symtab_cmdsize);
    put_u32(&mut out, lc + 8, symoff);
    put_u32(&mut out, lc + 12, nsyms);
    put_u32(&mut out, lc + 16, stroff);
    put_u32(&mut out, lc + 20, strsize);

    verify_emitted_macho_arm64(&out)?;
    Ok(out)
}
