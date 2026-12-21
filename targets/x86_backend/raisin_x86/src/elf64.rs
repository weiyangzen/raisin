// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 In-Memory Linux x86-64 ELF64 Writer wired to `platform/raisin_elf64` (RSN-Z-014):
//! 1. Standalone freestanding static executable (`ET_EXEC`, zero `as`/`ld`/`libc`):
//!    - PT_LOAD #0: `.text` (`PF_R | PF_X`, vaddr `0x400000`, `e_entry = 0x401000`)
//!    - PT_LOAD #1: `.rodata` + optional `.note.zroid.lang` (`PF_R`, read-only)
//!    - PT_LOAD #2: `.bss` (`PF_R | PF_W`, dynamically sized >= 16 KiB with ZERO 4 KiB cap)
//!    - PT_NOTE (when `lang_note` is provided, default `RAISIN_V04` via CLI `--lang-note`):
//!      name `"ZROID.LANG\0"`, type `0x5A524F49`, desc `"<TAG>\0"`, paired with `.note.zroid.lang` (`SHT_NOTE`)
//! 2. Relocatable ELF64 object (`ET_REL` `.o`, full `.symtab`/`.strtab`/`.rodata`/`.bss`/`.rela.text`
//!    + optional `.note.zroid.lang`, LOCAL `STT_SECTION` before `STB_GLOBAL`, `R_X86_64_PLT32` & `R_X86_64_PC32`).

use crate::asm_x86::{Reg, X86Asm};
use crate::lower_x86::CompiledModule;
use raisin_elf64::{
    compute_dynamic_bss_size, emit_elf64_static_exec, encode_zroid_lang_note, ElfArch,
    StaticExecLayout, DEFAULT_LANG_NOTE_TAG, PAGE_ALIGN_16K, SHF_ALLOC, SHT_NOTE,
    ZROID_LANG_NOTE_SECTION,
};

const BASE_VADDR: u64 = 0x40_0000;
const TEXT_FILE_OFF: u64 = 0x1000;

/// Options controlling freestanding ELF64 static executable emission.
#[derive(Debug, Clone)]
pub struct ElfExecOpts {
    /// Optional `.note.zroid.lang` tag (e.g. `Some("RAISIN_V04")` or `Some("VURO_V16_BRIDGE")`).
    /// `None` preserves the legacy 3-segment header (`e_phnum == 3`) for v0.3 unit tests.
    pub lang_note: Option<String>,
    /// Minimum `.bss` reservation in bytes (0 = auto-compute >= 16 KiB from `reloc_bss`, no 4 KiB cap).
    pub min_bss_size: u64,
    /// `PT_LOAD` alignment (defaults to 16 KiB `0x4000` for Zroid/Android page parity).
    pub page_align: u64,
    /// Emit section header table (`.text`, `.rodata`, `.note.zroid.lang`, `.bss`, `.shstrtab`).
    pub emit_section_headers: bool,
}

impl ElfExecOpts {
    /// Default options for live `raisin build` binaries: `.note.zroid.lang` (`RAISIN_V04`), 16 KiB align, dynamic `.bss`.
    pub fn default_zroid() -> Self {
        Self::for_tag(DEFAULT_LANG_NOTE_TAG)
    }

    /// Options carrying an explicit `--lang-note <TAG>` (e.g. `RAISIN_V04` or `VURO_V16_BRIDGE`).
    pub fn for_tag(tag: &str) -> Self {
        Self {
            lang_note: Some(tag.to_string()),
            min_bss_size: 0,
            page_align: PAGE_ALIGN_16K,
            emit_section_headers: true,
        }
    }

    /// Options carrying an explicit `--lang-note <TAG>` and minimum `.bss` reservation.
    pub fn for_tag_and_bss(tag: &str, min_bss_size: u64) -> Self {
        Self {
            lang_note: Some(tag.to_string()),
            min_bss_size,
            page_align: PAGE_ALIGN_16K,
            emit_section_headers: true,
        }
    }

    /// Legacy 3-segment `ET_EXEC` (no `PT_NOTE`, `e_phnum == 3`) while still routing through `raisin_elf64`
    /// with dynamic `.bss` sizing (zero fixed 4 KiB cap).
    pub fn legacy_three_segment() -> Self {
        Self {
            lang_note: None,
            min_bss_size: 0,
            page_align: PAGE_ALIGN_16K,
            emit_section_headers: false,
        }
    }
}

fn build_start_stub(compiled: &CompiledModule) -> X86Asm {
    let target_off = compiled.main_offset.unwrap_or(0);
    let mut stub = X86Asm::new();
    // Linux kernel enters `_start` with `rsp % 16 == 0`, `[rsp] == argc`, `rsp + 8 == argv`.
    stub.mov_load64(Reg::Rax, Reg::Rsp, 0);
    stub.mov_store64_rip_bss(0, Reg::Rax);
    stub.lea_disp(Reg::Rax, Reg::Rsp, 8);
    stub.mov_store64_rip_bss(8, Reg::Rax);
    let call_pos = stub.code.len();
    stub.code.push(0xE8);
    stub.code.extend_from_slice(&0i32.to_le_bytes());
    stub.mov_rr(Reg::Rdi, Reg::Rax);
    stub.mov_ri64(Reg::Rax, 231); // SYS_exit_group
    stub.syscall();
    stub.align16();

    let stub_len = stub.code.len();
    let rel = (stub_len + target_off) as isize - (call_pos + 5) as isize;
    stub.code[call_pos + 1..call_pos + 5].copy_from_slice(&(rel as i32).to_le_bytes());
    stub
}

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable (legacy 3-segment wrapper
/// preserving `e_phnum == 3` for v0.3 tests; uses `raisin_elf64` with uncapped dynamic `.bss`).
pub fn emit_elf64_exec(compiled: &CompiledModule) -> Result<Vec<u8>, String> {
    let stub = build_start_stub(compiled);
    emit_elf64_exec_with_stub_opts(compiled, &stub, &ElfExecOpts::legacy_three_segment())
}

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable carrying a real `PT_NOTE`
/// + `.note.zroid.lang` provenance section (`name="ZROID.LANG\0"`, `type=0x5A524F49`, `desc="<tag>\0"`).
pub fn emit_elf64_exec_with_note(compiled: &CompiledModule, lang_note: &str) -> Result<Vec<u8>, String> {
    emit_elf64_exec_with_opts(compiled, &ElfExecOpts::for_tag(lang_note))
}

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable using full `ElfExecOpts`.
pub fn emit_elf64_exec_with_opts(
    compiled: &CompiledModule,
    opts: &ElfExecOpts,
) -> Result<Vec<u8>, String> {
    let stub = build_start_stub(compiled);
    emit_elf64_exec_with_stub_opts(compiled, &stub, opts)
}

/// Shared ELF64 `ET_EXEC` builder accepting a pre-assembled `_start` stub (legacy 3-segment defaults).
pub fn emit_elf64_exec_with_stub(compiled: &CompiledModule, stub: &X86Asm) -> Result<Vec<u8>, String> {
    emit_elf64_exec_with_stub_opts(compiled, stub, &ElfExecOpts::legacy_three_segment())
}

/// Core ELF64 `ET_EXEC` builder backed directly by `raisin_elf64::{StaticExecLayout, emit_elf64_static_exec}`.
/// Patches all RIP-relative `.rodata` and `.bss` disp32 relocations across both `stub` and `compiled`.
pub fn emit_elf64_exec_with_stub_opts(
    compiled: &CompiledModule,
    stub: &X86Asm,
    opts: &ElfExecOpts,
) -> Result<Vec<u8>, String> {
    if !compiled.reloc_calls.is_empty() {
        let syms: Vec<&str> = compiled.reloc_calls.iter().map(|(_, s)| s.as_str()).collect();
        return Err(format!(
            "F21: refusing to emit static ET_EXEC with unresolved external call(s): {:?}",
            syms
        ));
    }

    let note_bytes: Option<Vec<u8>> = match opts.lang_note.as_deref() {
        Some(tag) => Some(encode_zroid_lang_note(tag)?),
        None => None,
    };
    let note_len = note_bytes.as_ref().map(|b| b.len()).unwrap_or(0);

    let stub_len = stub.code.len();
    let mut text = stub.code.clone();
    text.extend_from_slice(&compiled.code);

    // Compute dynamic `.bss` size with ZERO 4 KiB cap (via raisin_elf64)
    let mut bss_offs = Vec::with_capacity(stub.reloc_bss.len() + compiled.reloc_bss.len());
    for &(_, off) in &stub.reloc_bss {
        bss_offs.push(off);
    }
    for &(_, off) in &compiled.reloc_bss {
        bss_offs.push(off);
    }
    let bss_size = compute_dynamic_bss_size(&bss_offs, opts.min_bss_size, opts.page_align);

    let layout = StaticExecLayout::plan(
        text.len(),
        compiled.rodata.len(),
        note_len,
        bss_size,
        BASE_VADDR,
        TEXT_FILE_OFF,
        opts.page_align,
    )?;

    // Patch RIP-relative `.bss` relocations inside `_start` stub
    for &(disp_pos, bss_off) in &stub.reloc_bss {
        let target_va = layout.bss_vaddr + bss_off as u64;
        let next_ip_va = layout.text_vaddr + (disp_pos + 4) as u64;
        let disp32 = (target_va as i64 - next_ip_va as i64) as i32;
        text[disp_pos..disp_pos + 4].copy_from_slice(&disp32.to_le_bytes());
    }
    // Patch RIP-relative `.bss` relocations inside compiled functions
    for &(disp_pos, bss_off) in &compiled.reloc_bss {
        let p = stub_len + disp_pos;
        let target_va = layout.bss_vaddr + bss_off as u64;
        let next_ip_va = layout.text_vaddr + (p + 4) as u64;
        let disp32 = (target_va as i64 - next_ip_va as i64) as i32;
        text[p..p + 4].copy_from_slice(&disp32.to_le_bytes());
    }
    // Patch RIP-relative `.rodata` relocations inside compiled functions
    for &(disp_pos, ro_id) in &compiled.reloc_rodata {
        let ro_off = *compiled
            .rodata_offsets
            .get(ro_id as usize)
            .ok_or_else(|| format!("ELF64: out-of-range rodata_id {}", ro_id))?;
        let p = stub_len + disp_pos;
        let target_va = layout.rodata_vaddr + ro_off as u64;
        let next_ip_va = layout.text_vaddr + (p + 4) as u64;
        let disp32 = (target_va as i64 - next_ip_va as i64) as i32;
        text[p..p + 4].copy_from_slice(&disp32.to_le_bytes());
    }

    emit_elf64_static_exec(
        ElfArch::X86_64,
        &layout,
        &text,
        &compiled.rodata,
        note_bytes.as_deref(),
        opts.emit_section_headers,
    )
}

/// Emit a standard Linux x86-64 relocatable ELF64 object file (`ET_REL`, `.o`)
/// preserving legacy section counts when `lang_note` is `None`.
pub fn emit_elf64_obj(compiled: &CompiledModule) -> Vec<u8> {
    emit_elf64_obj_inner(compiled, None).expect("emit_elf64_obj without note cannot fail")
}

/// Emit a standard Linux x86-64 relocatable ELF64 object file (`ET_REL`, `.o`)
/// carrying a real `.note.zroid.lang` (`SHT_NOTE`, `SHF_ALLOC`) provenance section.
pub fn emit_elf64_obj_with_note(
    compiled: &CompiledModule,
    lang_note: &str,
) -> Result<Vec<u8>, String> {
    emit_elf64_obj_inner(compiled, Some(lang_note))
}

fn emit_elf64_obj_inner(
    compiled: &CompiledModule,
    lang_note: Option<&str>,
) -> Result<Vec<u8>, String> {
    let has_rodata = !compiled.rodata.is_empty() || !compiled.reloc_rodata.is_empty();
    let has_bss = !compiled.reloc_bss.is_empty();
    let has_rela = !compiled.reloc_calls.is_empty()
        || !compiled.reloc_rodata.is_empty()
        || !compiled.reloc_bss.is_empty();
    let note_bytes: Option<Vec<u8>> = match lang_note {
        Some(tag) => Some(encode_zroid_lang_note(tag)?),
        None => None,
    };
    let has_note = note_bytes.is_some();

    let bss_offs: Vec<u32> = compiled.reloc_bss.iter().map(|&(_, o)| o).collect();
    let bss_size = if has_bss {
        compute_dynamic_bss_size(&bss_offs, 0, PAGE_ALIGN_16K) as usize
    } else {
        0
    };

    let mut shstrtab = vec![0u8];
    let sh_text = push_cstr(&mut shstrtab, ".text");
    let sh_rodata = if has_rodata { push_cstr(&mut shstrtab, ".rodata") } else { 0 };
    let sh_bss = if has_bss { push_cstr(&mut shstrtab, ".bss") } else { 0 };
    let sh_symtab = push_cstr(&mut shstrtab, ".symtab");
    let sh_strtab = push_cstr(&mut shstrtab, ".strtab");
    let sh_shstrtab = push_cstr(&mut shstrtab, ".shstrtab");
    let sh_gnustack = push_cstr(&mut shstrtab, ".note.GNU-stack");
    let sh_note = if has_note {
        push_cstr(&mut shstrtab, ZROID_LANG_NOTE_SECTION)
    } else {
        0
    };
    let sh_relatext = if has_rela { push_cstr(&mut shstrtab, ".rela.text") } else { 0 };

    // Assign section indices cleanly (preserves exact legacy indices when rodata/bss/note absent!)
    let mut next_sec = 1u16;
    let sec_text = next_sec; next_sec += 1;
    let sec_rodata = if has_rodata { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_bss = if has_bss { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_symtab = next_sec; next_sec += 1;
    let sec_strtab = next_sec; next_sec += 1;
    let sec_shstrtab = next_sec; next_sec += 1;
    let sec_gnustack = next_sec; next_sec += 1;
    let sec_note = if has_note { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_rela = if has_rela { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let shnum = next_sec as usize;

    let mut strtab = vec![0u8];
    let mut symtab = vec![0u8; 24]; // STN_UNDEF (index 0)
    let mut next_sym_idx = 1u32;

    // Emit LOCAL STT_SECTION symbols FIRST (strict ELF64 requirement: all locals < sh_info!)
    let rodata_sym_idx = sec_rodata.map(|sec| {
        let mut sym = [0u8; 24];
        sym[4] = 3; // STB_LOCAL (0 << 4) | STT_SECTION (3)
        put_u16(&mut sym, 6, sec);
        symtab.extend_from_slice(&sym);
        let idx = next_sym_idx;
        next_sym_idx += 1;
        idx
    });
    let bss_sym_idx = sec_bss.map(|sec| {
        let mut sym = [0u8; 24];
        sym[4] = 3; // STB_LOCAL | STT_SECTION
        put_u16(&mut sym, 6, sec);
        symtab.extend_from_slice(&sym);
        let idx = next_sym_idx;
        next_sym_idx += 1;
        idx
    });

    let first_global_sym = next_sym_idx;
    let mut sym_idx_map = std::collections::HashMap::<String, u32>::new();
    for fi in &compiled.funcs {
        let name_off = push_cstr(&mut strtab, &fi.export_sym);
        let mut sym = [0u8; 24];
        put_u32(&mut sym, 0, name_off);
        sym[4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        sym[5] = 0; // STV_DEFAULT
        put_u16(&mut sym, 6, sec_text);
        put_u64(&mut sym, 8, fi.offset as u64);
        put_u64(&mut sym, 16, fi.size as u64);
        symtab.extend_from_slice(&sym);
        sym_idx_map.insert(fi.export_sym.clone(), next_sym_idx);
        next_sym_idx += 1;
    }

    let mut rela_text = Vec::<u8>::with_capacity(
        (compiled.reloc_calls.len() + compiled.reloc_rodata.len() + compiled.reloc_bss.len()) * 24,
    );
    for (pos, ext_sym) in &compiled.reloc_calls {
        let sym_idx = *sym_idx_map.entry(ext_sym.clone()).or_insert_with(|| {
            let name_off = push_cstr(&mut strtab, ext_sym);
            let mut sym = [0u8; 24];
            put_u32(&mut sym, 0, name_off);
            sym[4] = 1 << 4; // STB_GLOBAL | STT_NOTYPE
            sym[5] = 0; // STV_DEFAULT
            put_u16(&mut sym, 6, 0); // SHN_UNDEF
            symtab.extend_from_slice(&sym);
            let idx = next_sym_idx;
            next_sym_idx += 1;
            idx
        });
        let mut rela = [0u8; 24];
        put_u64(&mut rela, 0, *pos as u64);
        put_u64(&mut rela, 8, ((sym_idx as u64) << 32) | 4u64); // R_X86_64_PLT32 = 4
        put_u64(&mut rela, 16, (-4i64) as u64);
        rela_text.extend_from_slice(&rela);
    }
    if let Some(rsym) = rodata_sym_idx {
        for &(pos, ro_id) in &compiled.reloc_rodata {
            let ro_off = compiled.rodata_offsets.get(ro_id as usize).copied().unwrap_or(0) as i64;
            let mut rela = [0u8; 24];
            put_u64(&mut rela, 0, pos as u64);
            put_u64(&mut rela, 8, ((rsym as u64) << 32) | 2u64); // R_X86_64_PC32 = 2
            put_u64(&mut rela, 16, (ro_off - 4) as u64);
            rela_text.extend_from_slice(&rela);
        }
    }
    if let Some(bsym) = bss_sym_idx {
        for &(pos, bss_off) in &compiled.reloc_bss {
            let mut rela = [0u8; 24];
            put_u64(&mut rela, 0, pos as u64);
            put_u64(&mut rela, 8, ((bsym as u64) << 32) | 2u64); // R_X86_64_PC32 = 2
            put_u64(&mut rela, 16, (bss_off as i64 - 4) as u64);
            rela_text.extend_from_slice(&rela);
        }
    }

    let mut out = vec![0u8; 64]; // Ehdr placeholder

    align_vec(&mut out, 16);
    let text_off = out.len();
    out.extend_from_slice(&compiled.code);
    let text_sz = compiled.code.len();

    let (rodata_off, rodata_sz) = if has_rodata {
        align_vec(&mut out, 16);
        let ro = out.len();
        out.extend_from_slice(&compiled.rodata);
        (ro, compiled.rodata.len())
    } else {
        (0, 0)
    };

    let (note_off, note_sz) = if let Some(ref nb) = note_bytes {
        align_vec(&mut out, 4);
        let no = out.len();
        out.extend_from_slice(nb);
        (no, nb.len())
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

    align_vec(&mut out, 8);
    let shoff = out.len();

    let mut shdrs = vec![0u8; shnum * 64];
    write_shdr(&mut shdrs, sec_text as usize, sh_text, 1 /* SHT_PROGBITS */, 6 /* ALLOC|EXECINSTR */, text_off, text_sz, 0, 0, 16, 0);
    if let Some(s) = sec_rodata {
        write_shdr(&mut shdrs, s as usize, sh_rodata, 1 /* SHT_PROGBITS */, 2 /* SHF_ALLOC */, rodata_off, rodata_sz, 0, 0, 16, 0);
    }
    if let Some(s) = sec_bss {
        write_shdr(&mut shdrs, s as usize, sh_bss, 8 /* SHT_NOBITS */, 3 /* ALLOC|WRITE */, shstr_off, bss_size, 0, 0, 16, 0);
    }
    write_shdr(&mut shdrs, sec_symtab as usize, sh_symtab, 2 /* SHT_SYMTAB */, 0, sym_off, sym_sz, sec_strtab as u32, first_global_sym, 8, 24);
    write_shdr(&mut shdrs, sec_strtab as usize, sh_strtab, 3 /* SHT_STRTAB */, 0, str_off, str_sz, 0, 0, 1, 0);
    write_shdr(&mut shdrs, sec_shstrtab as usize, sh_shstrtab, 3 /* SHT_STRTAB */, 0, shstr_off, shstr_sz, 0, 0, 1, 0);
    write_shdr(&mut shdrs, sec_gnustack as usize, sh_gnustack, 1 /* SHT_PROGBITS */, 0, shstr_off, 0, 0, 0, 1, 0);
    if let Some(s) = sec_note {
        write_shdr(&mut shdrs, s as usize, sh_note, SHT_NOTE, SHF_ALLOC, note_off, note_sz, 0, 0, 4, 0);
    }
    if let Some(s) = sec_rela {
        write_shdr(&mut shdrs, s as usize, sh_relatext, 4 /* SHT_RELA */, 0x40 /* SHF_INFO_LINK */, rela_off, rela_sz, sec_symtab as u32, sec_text as u32, 8, 24);
    }
    out.extend_from_slice(&shdrs);

    // Fill Ehdr
    out[0..4].copy_from_slice(b"\x7fELF");
    out[4] = 2; out[5] = 1; out[6] = 1;
    put_u16(&mut out, 16, 1); // ET_REL
    put_u16(&mut out, 18, 62); // EM_X86_64
    put_u32(&mut out, 20, 1);
    put_u64(&mut out, 40, shoff as u64);
    put_u16(&mut out, 52, 64);
    put_u16(&mut out, 58, 64);
    put_u16(&mut out, 60, shnum as u16);
    put_u16(&mut out, 62, sec_shstrtab);

    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn write_shdr(buf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u64, off: usize, size: usize, link: u32, info: u32, align: u64, entsize: u64) {
    let b = idx * 64;
    put_u32(buf, b, name);
    put_u32(buf, b + 4, ty);
    put_u64(buf, b + 8, flags);
    put_u64(buf, b + 16, 0);
    put_u64(buf, b + 24, off as u64);
    put_u64(buf, b + 32, size as u64);
    put_u32(buf, b + 40, link);
    put_u32(buf, b + 44, info);
    put_u64(buf, b + 48, align);
    put_u64(buf, b + 56, entsize);
}

fn push_cstr(tab: &mut Vec<u8>, s: &str) -> u32 {
    let off = tab.len() as u32;
    tab.extend_from_slice(s.as_bytes());
    tab.push(0);
    off
}

fn align_vec(v: &mut Vec<u8>, a: usize) {
    while v.len() % a != 0 { v.push(0); }
}

fn put_u16(b: &mut [u8], off: usize, v: u16) { b[off..off+2].copy_from_slice(&v.to_le_bytes()); }
fn put_u32(b: &mut [u8], off: usize, v: u32) { b[off..off+4].copy_from_slice(&v.to_le_bytes()); }
fn put_u64(b: &mut [u8], off: usize, v: u64) { b[off..off+8].copy_from_slice(&v.to_le_bytes()); }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::asm_x86::CpuTarget;
    use crate::lower_x86::compile_module_x86;
    use raisin_core::compile_to_mir;
    use raisin_elf64::inspect_elf64;
    use raisin_prove_opt::{optimize_module, prove_module, OptLevel};

    #[test]
    fn emits_pt_note_zroid_lang_and_uncapped_bss() {
        let src = r#"
module note_test;
fn main() -> u64 effect(pure) {
    return 0u64;
}
"#;
        let mut mir = compile_to_mir(src).unwrap();
        prove_module(&mut mir).unwrap();
        optimize_module(&mut mir, OptLevel::O3);
        let compiled = compile_module_x86(&mir, CpuTarget::Avx2, OptLevel::O3).unwrap();

        let elf_r = emit_elf64_exec_with_note(&compiled, "RAISIN_V04").unwrap();
        let sum_r = inspect_elf64(&elf_r).unwrap();
        assert_eq!(sum_r.ph_count, 4);
        assert!(sum_r.has_pt_note);
        assert_eq!(sum_r.lang_note.as_deref(), Some("RAISIN_V04"));
        assert!(sum_r.section_names.iter().any(|s| s == ".note.zroid.lang"));
        assert!(sum_r.bss_size >= 16384, "default .bss must exceed 4 KiB cap");

        let elf_v = emit_elf64_exec_with_opts(
            &compiled,
            &ElfExecOpts::for_tag_and_bss("VURO_V16_BRIDGE", 131072),
        )
        .unwrap();
        let sum_v = inspect_elf64(&elf_v).unwrap();
        assert!(sum_v.has_pt_note);
        assert_eq!(sum_v.lang_note.as_deref(), Some("VURO_V16_BRIDGE"));
        assert_eq!(sum_v.bss_size, 131072);

        let obj_n = emit_elf64_obj_with_note(&compiled, "RAISIN_V04").unwrap();
        let sum_o = inspect_elf64(&obj_n).unwrap();
        assert_eq!(sum_o.lang_note.as_deref(), Some("RAISIN_V04"));
        assert!(sum_o.section_names.iter().any(|s| s == ".note.zroid.lang"));
    }
}
