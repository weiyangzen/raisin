// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 In-Memory Linux x86-64 ELF64 Writer:
//! 1. Standalone freestanding 3-segment static executable (`ET_EXEC`, zero `as`/`ld`/`libc`):
//!    - PT_LOAD #0: `.text` (`PF_R | PF_X`, vaddr `0x400000`, `e_entry = 0x401000`)
//!    - PT_LOAD #1: `.rodata` (`PF_R`, page-aligned read-only byte-string literals)
//!    - PT_LOAD #2: `.bss` (`PF_R | PF_W`, page-aligned 4 KiB RW holding `[argc, argv]`)
//! 2. Relocatable ELF64 object (`ET_REL` `.o`, full `.symtab`/`.strtab`/`.rodata`/`.bss`/`.rela.text`
//!    with LOCAL `STT_SECTION` symbols strictly before `STB_GLOBAL`, `R_X86_64_PLT32` & `R_X86_64_PC32`).

use crate::asm_x86::{Reg, X86Asm};
use crate::lower_x86::CompiledModule;

const BASE_VADDR: u64 = 0x40_0000;
const TEXT_FILE_OFF: u64 = 0x1000;
const PAGE_SIZE: u64 = 0x1000;
const BSS_SIZE: u64 = 0x1000;

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable (zero external linker!).
/// `_start` saves `[rsp]` (`argc`) and `rsp + 8` (`argv`) into `.bss` while keeping `rsp % 16 == 0`,
/// invokes `main` (or function 0), and exits via `SYS_exit_group(rax)`.
pub fn emit_elf64_exec(compiled: &CompiledModule) -> Result<Vec<u8>, String> {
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

    emit_elf64_exec_with_stub(compiled, &stub)
}

/// Shared 3-segment ELF64 `ET_EXEC` builder accepting a pre-assembled `_start` stub.
/// Patches all RIP-relative `.rodata` and `.bss` disp32 relocations across both `stub` and `compiled`.
pub fn emit_elf64_exec_with_stub(compiled: &CompiledModule, stub: &X86Asm) -> Result<Vec<u8>, String> {
    if !compiled.reloc_calls.is_empty() {
        let syms: Vec<&str> = compiled.reloc_calls.iter().map(|(_, s)| s.as_str()).collect();
        return Err(format!("F21: refusing to emit static ET_EXEC with unresolved external call(s): {:?}", syms));
    }

    let stub_len = stub.code.len();
    let mut text = stub.code.clone();
    text.extend_from_slice(&compiled.code);

    let text_file_end = TEXT_FILE_OFF + text.len() as u64;
    let rodata_file_off = align_up_u64(text_file_end, PAGE_SIZE);
    let rodata_vaddr = BASE_VADDR + rodata_file_off;
    let rodata_bytes: Vec<u8> = if compiled.rodata.is_empty() {
        vec![0u8; 16]
    } else {
        let mut v = compiled.rodata.clone();
        align_vec(&mut v, 16);
        v
    };
    let rodata_len = rodata_bytes.len() as u64;
    let bss_file_off = align_up_u64(rodata_file_off + rodata_len, PAGE_SIZE);
    let bss_vaddr = BASE_VADDR + bss_file_off;
    let text_vaddr = BASE_VADDR + TEXT_FILE_OFF;

    // Patch RIP-relative `.bss` relocations inside `_start` stub
    for &(disp_pos, bss_off) in &stub.reloc_bss {
        let target_va = bss_vaddr + bss_off as u64;
        let next_ip_va = text_vaddr + (disp_pos + 4) as u64;
        let disp32 = (target_va as i64 - next_ip_va as i64) as i32;
        text[disp_pos..disp_pos + 4].copy_from_slice(&disp32.to_le_bytes());
    }
    // Patch RIP-relative `.bss` relocations inside compiled functions
    for &(disp_pos, bss_off) in &compiled.reloc_bss {
        let p = stub_len + disp_pos;
        let target_va = bss_vaddr + bss_off as u64;
        let next_ip_va = text_vaddr + (p + 4) as u64;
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
        let target_va = rodata_vaddr + ro_off as u64;
        let next_ip_va = text_vaddr + (p + 4) as u64;
        let disp32 = (target_va as i64 - next_ip_va as i64) as i32;
        text[p..p + 4].copy_from_slice(&disp32.to_le_bytes());
    }

    let total_file_size = bss_file_off as usize;
    let mut elf = vec![0u8; total_file_size];

    // ---- Elf64_Ehdr (64 bytes) ----
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[7] = 0; // ELFOSABI_NONE
    put_u16(&mut elf, 16, 2); // ET_EXEC
    put_u16(&mut elf, 18, 62); // EM_X86_64
    put_u32(&mut elf, 20, 1); // EV_CURRENT
    put_u64(&mut elf, 24, text_vaddr); // e_entry
    put_u64(&mut elf, 32, 64); // e_phoff
    put_u64(&mut elf, 40, 0); // e_shoff
    put_u32(&mut elf, 48, 0); // e_flags
    put_u16(&mut elf, 52, 64); // e_ehsize
    put_u16(&mut elf, 54, 56); // e_phentsize
    put_u16(&mut elf, 56, 3); // e_phnum = 3 (.text RX, .rodata R, .bss RW)
    put_u16(&mut elf, 58, 64); // e_shentsize
    put_u16(&mut elf, 60, 0); // e_shnum
    put_u16(&mut elf, 62, 0); // e_shstrndx

    // ---- PT_LOAD #0: ELF header + .text (PF_R | PF_X = 5) ----
    write_phdr(&mut elf, 64, 1, 5, 0, BASE_VADDR, text_file_end, text_file_end, PAGE_SIZE);
    // ---- PT_LOAD #1: .rodata (PF_R = 4) ----
    write_phdr(&mut elf, 64 + 56, 1, 4, rodata_file_off, rodata_vaddr, rodata_len, rodata_len, PAGE_SIZE);
    // ---- PT_LOAD #2: .bss (PF_R | PF_W = 6, p_filesz = 0, p_memsz = 4096) ----
    write_phdr(&mut elf, 64 + 112, 1, 6, bss_file_off, bss_vaddr, 0, BSS_SIZE, PAGE_SIZE);

    elf[TEXT_FILE_OFF as usize..TEXT_FILE_OFF as usize + text.len()].copy_from_slice(&text);
    elf[rodata_file_off as usize..rodata_file_off as usize + rodata_bytes.len()].copy_from_slice(&rodata_bytes);
    Ok(elf)
}

/// Emit a standard Linux x86-64 relocatable ELF64 object file (`ET_REL`, `.o`)
/// with `.text`, optional `.rodata`/`.bss`, `.symtab` (LOCAL `STT_SECTION` before `STB_GLOBAL`),
/// `.strtab`, `.shstrtab`, `.note.GNU-stack`, and (when any relocations exist) `.rela.text`
/// (`R_X86_64_PLT32` addend `-4` for extern calls; `R_X86_64_PC32` for `.rodata`/`.bss`).
pub fn emit_elf64_obj(compiled: &CompiledModule) -> Vec<u8> {
    let has_rodata = !compiled.rodata.is_empty() || !compiled.reloc_rodata.is_empty();
    let has_bss = !compiled.reloc_bss.is_empty();
    let has_rela = !compiled.reloc_calls.is_empty()
        || !compiled.reloc_rodata.is_empty()
        || !compiled.reloc_bss.is_empty();

    let mut shstrtab = vec![0u8];
    let sh_text = push_cstr(&mut shstrtab, ".text");
    let sh_rodata = if has_rodata { push_cstr(&mut shstrtab, ".rodata") } else { 0 };
    let sh_bss = if has_bss { push_cstr(&mut shstrtab, ".bss") } else { 0 };
    let sh_symtab = push_cstr(&mut shstrtab, ".symtab");
    let sh_strtab = push_cstr(&mut shstrtab, ".strtab");
    let sh_shstrtab = push_cstr(&mut shstrtab, ".shstrtab");
    let sh_gnustack = push_cstr(&mut shstrtab, ".note.GNU-stack");
    let sh_relatext = if has_rela { push_cstr(&mut shstrtab, ".rela.text") } else { 0 };

    // Assign section indices cleanly (preserves exact legacy indices when rodata/bss absent!)
    let mut next_sec = 1u16;
    let sec_text = next_sec; next_sec += 1;
    let sec_rodata = if has_rodata { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_bss = if has_bss { let s = next_sec; next_sec += 1; Some(s) } else { None };
    let sec_symtab = next_sec; next_sec += 1;
    let sec_strtab = next_sec; next_sec += 1;
    let sec_shstrtab = next_sec; next_sec += 1;
    let sec_gnustack = next_sec; next_sec += 1;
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
    // External calls: R_X86_64_PLT32 (type = 4), addend = -4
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
    // `.rodata` RIP-relative references: R_X86_64_PC32 (type = 2), addend = rodata_off - 4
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
    // `.bss` RIP-relative references: R_X86_64_PC32 (type = 2), addend = bss_off - 4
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
        write_shdr(&mut shdrs, s as usize, sh_bss, 8 /* SHT_NOBITS */, 3 /* ALLOC|WRITE */, shstr_off, 128, 0, 0, 8, 0);
    }
    write_shdr(&mut shdrs, sec_symtab as usize, sh_symtab, 2 /* SHT_SYMTAB */, 0, sym_off, sym_sz, sec_strtab as u32, first_global_sym, 8, 24);
    write_shdr(&mut shdrs, sec_strtab as usize, sh_strtab, 3 /* SHT_STRTAB */, 0, str_off, str_sz, 0, 0, 1, 0);
    write_shdr(&mut shdrs, sec_shstrtab as usize, sh_shstrtab, 3 /* SHT_STRTAB */, 0, shstr_off, shstr_sz, 0, 0, 1, 0);
    write_shdr(&mut shdrs, sec_gnustack as usize, sh_gnustack, 1 /* SHT_PROGBITS */, 0, shstr_off, 0, 0, 0, 1, 0);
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

    out
}

#[allow(clippy::too_many_arguments)]
fn write_phdr(buf: &mut [u8], off: usize, p_type: u32, p_flags: u32, p_offset: u64, p_vaddr: u64, p_filesz: u64, p_memsz: u64, p_align: u64) {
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

fn align_up_u64(v: u64, a: u64) -> u64 {
    (v + a - 1) & !(a - 1)
}

fn put_u16(b: &mut [u8], off: usize, v: u16) { b[off..off+2].copy_from_slice(&v.to_le_bytes()); }
fn put_u32(b: &mut [u8], off: usize, v: u32) { b[off..off+4].copy_from_slice(&v.to_le_bytes()); }
fn put_u64(b: &mut [u8], off: usize, v: u64) { b[off..off+8].copy_from_slice(&v.to_le_bytes()); }
