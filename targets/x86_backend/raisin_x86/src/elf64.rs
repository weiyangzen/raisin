// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 In-Memory Linux x86-64 ELF64 Writer:
//! 1. Standalone freestanding static executable (`ET_EXEC`, zero `as`/`ld`/`libc`, ~4 KiB!)
//! 2. Relocatable ELF64 object (`ET_REL` `.o`, full `.symtab`/`.strtab` for `objdump -d` & C-ABI linking!)

use crate::asm_x86::{Reg, X86Asm};
use crate::lower_x86::CompiledModule;

const BASE_VADDR: u64 = 0x40_0000;
const TEXT_FILE_OFF: u64 = 0x1000;

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable (zero external linker!).
/// Entrypoint `_start` calls `main` (or function 0) and exits with `sys_exit_group(rax & 0xFF)`.
/// R3-4 (F21): Explicitly rejects unresolved external calls (static ET_EXEC cannot link externs!).
pub fn emit_elf64_exec(compiled: &CompiledModule) -> Result<Vec<u8>, String> {
    if !compiled.reloc_calls.is_empty() {
        let syms: Vec<&str> = compiled.reloc_calls.iter().map(|(_, s)| s.as_str()).collect();
        return Err(format!("F21: refusing to emit static ET_EXEC with unresolved external call(s): {:?}", syms));
    }
    let target_off = compiled.main_offset.unwrap_or(0);

    // Build minimal `_start` stub (~24 bytes):
    //   call <target_off>
    //   mov rdi, rax
    //   mov eax, 231 (SYS_exit_group)
    //   syscall
    let mut stub = X86Asm::new();
    let call_pos = stub.code.len();
    stub.code.push(0xE8);
    stub.code.extend_from_slice(&0i32.to_le_bytes());
    stub.mov_rr(Reg::Rdi, Reg::Rax);
    stub.mov_ri64(Reg::Rax, 231);
    stub.syscall();
    stub.align16();

    let stub_len = stub.code.len();
    let rel = (stub_len + target_off) as isize - (call_pos + 5) as isize;
    stub.code[call_pos + 1..call_pos + 5].copy_from_slice(&(rel as i32).to_le_bytes());

    let mut text = stub.code;
    text.extend_from_slice(&compiled.code);

    let total_size = TEXT_FILE_OFF as usize + text.len();
    let mut elf = vec![0u8; total_size];

    // ---- Elf64_Ehdr (64 bytes) ----
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[7] = 0; // ELFOSABI_NONE
    put_u16(&mut elf, 16, 2); // ET_EXEC
    put_u16(&mut elf, 18, 62); // EM_X86_64
    put_u32(&mut elf, 20, 1); // EV_CURRENT
    put_u64(&mut elf, 24, BASE_VADDR + TEXT_FILE_OFF); // e_entry
    put_u64(&mut elf, 32, 64); // e_phoff
    put_u64(&mut elf, 40, 0); // e_shoff
    put_u32(&mut elf, 48, 0); // e_flags
    put_u16(&mut elf, 52, 64); // e_ehsize
    put_u16(&mut elf, 54, 56); // e_phentsize
    put_u16(&mut elf, 56, 1); // e_phnum
    put_u16(&mut elf, 58, 64); // e_shentsize
    put_u16(&mut elf, 60, 0); // e_shnum
    put_u16(&mut elf, 62, 0); // e_shstrndx

    // ---- Elf64_Phdr (56 bytes at offset 64) ----
    let ph = 64;
    put_u32(&mut elf, ph, 1); // PT_LOAD
    put_u32(&mut elf, ph + 4, 5); // PF_R | PF_X
    put_u64(&mut elf, ph + 8, 0); // p_offset
    put_u64(&mut elf, ph + 16, BASE_VADDR); // p_vaddr
    put_u64(&mut elf, ph + 24, BASE_VADDR); // p_paddr
    put_u64(&mut elf, ph + 32, total_size as u64); // p_filesz
    put_u64(&mut elf, ph + 40, total_size as u64); // p_memsz
    put_u64(&mut elf, ph + 48, 0x1000); // p_align

    elf[TEXT_FILE_OFF as usize..].copy_from_slice(&text);
    Ok(elf)
}

/// Emit a standard Linux x86-64 relocatable ELF64 object file (`ET_REL`, `.o`)
/// with `.text`, `.symtab`, `.strtab`, `.shstrtab`, `.note.GNU-stack`, and (when external
/// calls exist) `.rela.text` with `R_X86_64_PLT32` (`type=4, addend=-4`) relocations (R3-4 / F21).
/// Can be disassembled cleanly with `objdump -d` and linked directly with C/Rust benchmarks!
pub fn emit_elf64_obj(compiled: &CompiledModule) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let sh_text = push_cstr(&mut shstrtab, ".text");
    let sh_symtab = push_cstr(&mut shstrtab, ".symtab");
    let sh_strtab = push_cstr(&mut shstrtab, ".strtab");
    let sh_shstrtab = push_cstr(&mut shstrtab, ".shstrtab");
    let sh_gnustack = push_cstr(&mut shstrtab, ".note.GNU-stack");
    let has_rela = !compiled.reloc_calls.is_empty();
    let sh_relatext = if has_rela { push_cstr(&mut shstrtab, ".rela.text") } else { 0 };

    let mut strtab = vec![0u8];
    let mut symtab = vec![0u8; 24]; // STN_UNDEF (index 0)
    let mut sym_idx_map = std::collections::HashMap::<String, u32>::new();
    let mut next_sym_idx = 1u32;
    for fi in &compiled.funcs {
        let name_off = push_cstr(&mut strtab, &fi.export_sym);
        let mut sym = [0u8; 24];
        put_u32(&mut sym, 0, name_off);
        sym[4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        sym[5] = 0; // STV_DEFAULT
        put_u16(&mut sym, 6, 1); // st_shndx = 1 (.text)
        put_u64(&mut sym, 8, fi.offset as u64);
        put_u64(&mut sym, 16, fi.size as u64);
        symtab.extend_from_slice(&sym);
        sym_idx_map.insert(fi.export_sym.clone(), next_sym_idx);
        next_sym_idx += 1;
    }

    // R3-4 (F21): Emit SHN_UNDEF global symbols and Elf64_Rela entries for all external calls!
    let mut rela_text = Vec::<u8>::with_capacity(compiled.reloc_calls.len() * 24);
    for (pos, ext_sym) in &compiled.reloc_calls {
        let sym_idx = *sym_idx_map.entry(ext_sym.clone()).or_insert_with(|| {
            let name_off = push_cstr(&mut strtab, ext_sym);
            let mut sym = [0u8; 24];
            put_u32(&mut sym, 0, name_off);
            sym[4] = 1 << 4; // STB_GLOBAL | STT_NOTYPE
            sym[5] = 0; // STV_DEFAULT
            put_u16(&mut sym, 6, 0); // SHN_UNDEF
            put_u64(&mut sym, 8, 0);
            put_u64(&mut sym, 16, 0);
            symtab.extend_from_slice(&sym);
            let idx = next_sym_idx;
            next_sym_idx += 1;
            idx
        });
        let mut rela = [0u8; 24];
        put_u64(&mut rela, 0, *pos as u64); // r_offset in .text
        put_u64(&mut rela, 8, ((sym_idx as u64) << 32) | 4u64); // R_X86_64_PLT32 = 4
        put_u64(&mut rela, 16, (-4i64) as u64); // r_addend = -4
        rela_text.extend_from_slice(&rela);
    }

    let mut out = vec![0u8; 64]; // Ehdr placeholder

    // Align and append sections
    align_vec(&mut out, 16);
    let text_off = out.len();
    out.extend_from_slice(&compiled.code);
    let text_sz = compiled.code.len();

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

    // Section headers: NULL(0), .text(1), .symtab(2), .strtab(3), .shstrtab(4), .note.GNU-stack(5), [.rela.text(6)]
    let shnum = if has_rela { 7usize } else { 6usize };
    let mut shdrs = vec![0u8; shnum * 64];
    // 1: .text
    write_shdr(&mut shdrs, 1, sh_text, 1 /* SHT_PROGBITS */, 6 /* ALLOC|EXECINSTR */, text_off, text_sz, 0, 0, 16, 0);
    // 2: .symtab (sh_link = 3 .strtab, sh_info = 1 first global sym)
    write_shdr(&mut shdrs, 2, sh_symtab, 2 /* SHT_SYMTAB */, 0, sym_off, sym_sz, 3, 1, 8, 24);
    // 3: .strtab
    write_shdr(&mut shdrs, 3, sh_strtab, 3 /* SHT_STRTAB */, 0, str_off, str_sz, 0, 0, 1, 0);
    // 4: .shstrtab
    write_shdr(&mut shdrs, 4, sh_shstrtab, 3 /* SHT_STRTAB */, 0, shstr_off, shstr_sz, 0, 0, 1, 0);
    // 5: .note.GNU-stack
    write_shdr(&mut shdrs, 5, sh_gnustack, 1 /* SHT_PROGBITS */, 0, shstr_off, 0, 0, 0, 1, 0);
    if has_rela {
        // 6: .rela.text (SHT_RELA = 4, SHF_INFO_LINK = 0x40, sh_link = 2 .symtab, sh_info = 1 .text)
        write_shdr(&mut shdrs, 6, sh_relatext, 4 /* SHT_RELA */, 0x40 /* SHF_INFO_LINK */, rela_off, rela_sz, 2, 1, 8, 24);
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
    put_u16(&mut out, 60, shnum as u16); // e_shnum
    put_u16(&mut out, 62, 4); // e_shstrndx = .shstrtab

    out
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
