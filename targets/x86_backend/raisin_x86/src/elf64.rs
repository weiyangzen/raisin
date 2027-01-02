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
use raisin_core::{MirModule, MirType, PrimType};

const BASE_VADDR: u64 = 0x40_0000;
const TEXT_FILE_OFF: u64 = 0x1000;
const PAGE_SIZE: u64 = 0x1000;
const BSS_SIZE: u64 = 0x1000;

/// Emit a directly runnable freestanding Linux x86-64 ELF64 executable (zero external linker!).
/// `_start` saves `[rsp]` (`argc`) and `rsp + 8` (`argv`) into `.bss` while keeping `rsp % 16 == 0`,
/// invokes `main`, and exits via `SYS_exit_group(rax)`.
/// v0.9 (#10): Rejects `main`-less modules with `E_NO_MAIN` instead of jumping to offset 0!
pub fn emit_elf64_exec(compiled: &CompiledModule) -> Result<Vec<u8>, String> {
    emit_elf64_exec_opts(compiled, false)
}

/// v0.9 (#9, #10): Emit freestanding Linux x86-64 ELF64 executable, optionally appending
/// `.symtab`/`.strtab`/`.shstrtab` + section headers (`with_symbols = true`) for `nm`/`gdb`/`perf`.
pub fn emit_elf64_exec_opts(compiled: &CompiledModule, with_symbols: bool) -> Result<Vec<u8>, String> {
    emit_elf64_exec_full_opts(compiled, with_symbols, false)
}

/// v0.11 (#7, #9): Emit freestanding Linux x86-64 ELF64 executable with optional `.symtab` (`with_symbols`)
/// and minimal DWARF v4 `.debug_line` (`with_debug_info`, implies `.symtab`).
/// Automatically probes `CPUID`+`XGETBV` into `.bss[16]` in `_start` when the binary uses runtime dispatch.
pub fn emit_elf64_exec_full_opts(
    compiled: &CompiledModule,
    with_symbols: bool,
    with_debug_info: bool,
) -> Result<Vec<u8>, String> {
    let Some(target_off) = compiled.main_offset else {
        return Err(
            "E_NO_MAIN: executable build requires a `main` function (use `--emit obj` for libraries or `raisin test` for test modules)"
                .into(),
        );
    };
    if let Some(ref err) = compiled.main_sig_err {
        return Err(err.clone());
    }
    let mut stub = X86Asm::new();
    // Linux kernel enters `_start` with `rsp % 16 == 0`, `[rsp] == argc`, `rsp + 8 == argv`.
    stub.mov_load64(Reg::Rax, Reg::Rsp, 0);
    stub.mov_store64_rip_bss(0, Reg::Rax);
    stub.lea_disp(Reg::Rax, Reg::Rsp, 8);
    stub.mov_store64_rip_bss(8, Reg::Rax);
    // v0.11 (#7): If module reads `.bss[16]` (`cpu::runtime_caps()` under `--cpu dispatch`), pre-populate
    // `.bss[16] = hw_caps | (1<<63)` once in `_start` via CPUID + OSXSAVE-gated XGETBV!
    if compiled.reloc_bss.iter().any(|&(_, off)| off == 16) {
        stub.emit_runtime_cpuid_probe();
        stub.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000u64);
        stub.or_rr(Reg::Rax, Reg::Rcx);
        stub.mov_store64_rip_bss(16, Reg::Rax);
    }
    let call_pos = stub.code.len();
    stub.code.push(0xE8);
    stub.code.extend_from_slice(&0i32.to_le_bytes());
    if compiled.main_returns_void {
        stub.xor_rr32(Reg::Rdi, Reg::Rdi);
    } else {
        stub.mov_rr(Reg::Rdi, Reg::Rax);
    }
    stub.mov_ri64(Reg::Rax, 231); // SYS_exit_group
    stub.syscall();
    stub.finalize()?;
    stub.align16();

    let stub_len = stub.code.len();
    let rel = (stub_len + target_off) as isize - (call_pos + 5) as isize;
    stub.code[call_pos + 1..call_pos + 5].copy_from_slice(&(rel as i32).to_le_bytes());

    emit_elf64_exec_with_stub_full_opts(compiled, &stub, with_symbols || with_debug_info, with_debug_info)
}

/// Shared 3-segment ELF64 `ET_EXEC` builder accepting a pre-assembled `_start` stub.
/// Patches all RIP-relative `.rodata` and `.bss` disp32 relocations across both `stub` and `compiled`.
pub fn emit_elf64_exec_with_stub(compiled: &CompiledModule, stub: &X86Asm) -> Result<Vec<u8>, String> {
    emit_elf64_exec_with_stub_full_opts(compiled, stub, false, false)
}

pub fn emit_elf64_exec_with_stub_opts(
    compiled: &CompiledModule,
    stub: &X86Asm,
    with_symbols: bool,
) -> Result<Vec<u8>, String> {
    emit_elf64_exec_with_stub_full_opts(compiled, stub, with_symbols, false)
}

pub fn emit_elf64_exec_with_stub_full_opts(
    compiled: &CompiledModule,
    stub: &X86Asm,
    with_symbols: bool,
    with_debug_info: bool,
) -> Result<Vec<u8>, String> {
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

    // v0.9 (#9) + v0.11 (#9): Opt-in `--symbols` / `--debug-info` appends `.symtab`/`.strtab`/`.shstrtab`
    // and optional DWARF v4 `.debug_line` with exact virtual addresses.
    if with_symbols || with_debug_info {
        let mut shstrtab = vec![0u8];
        let sh_text = push_cstr(&mut shstrtab, ".text");
        let sh_rodata = push_cstr(&mut shstrtab, ".rodata");
        let sh_bss = push_cstr(&mut shstrtab, ".bss");
        let sh_symtab = push_cstr(&mut shstrtab, ".symtab");
        let sh_strtab = push_cstr(&mut shstrtab, ".strtab");
        let sh_shstrtab = push_cstr(&mut shstrtab, ".shstrtab");
        let sh_debug_line = if with_debug_info { push_cstr(&mut shstrtab, ".debug_line") } else { 0 };

        let mut strtab = vec![0u8];
        let mut symtab = vec![0u8; 24]; // STN_UNDEF (index 0)
        // Global `_start` symbol at exact `e_entry = text_vaddr`
        let start_name = push_cstr(&mut strtab, "_start");
        let mut s_start = [0u8; 24];
        put_u32(&mut s_start, 0, start_name);
        s_start[4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        put_u16(&mut s_start, 6, 1); // .text section index
        put_u64(&mut s_start, 8, text_vaddr);
        put_u64(&mut s_start, 16, stub_len as u64);
        symtab.extend_from_slice(&s_start);

        for fi in &compiled.funcs {
            let name_off = push_cstr(&mut strtab, &fi.export_sym);
            let mut sym = [0u8; 24];
            put_u32(&mut sym, 0, name_off);
            sym[4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
            put_u16(&mut sym, 6, 1); // .text
            put_u64(&mut sym, 8, text_vaddr + (stub_len as u64) + (fi.offset as u64));
            put_u64(&mut sym, 16, fi.size as u64);
            symtab.extend_from_slice(&sym);
        }

        align_vec(&mut elf, 8);
        let sym_off = elf.len();
        elf.extend_from_slice(&symtab);
        let sym_sz = symtab.len();

        let str_off = elf.len();
        elf.extend_from_slice(&strtab);
        let str_sz = strtab.len();

        let shstr_off = elf.len();
        elf.extend_from_slice(&shstrtab);
        let shstr_sz = shstrtab.len();

        let (dbg_off, dbg_sz) = if with_debug_info {
            let (dbg_bytes, _) = build_dwarf_v4_debug_line(compiled, text_vaddr + stub_len as u64);
            let off = elf.len();
            elf.extend_from_slice(&dbg_bytes);
            (off, dbg_bytes.len())
        } else {
            (0, 0)
        };

        align_vec(&mut elf, 8);
        let shoff = elf.len();
        let shnum: usize = if with_debug_info { 8 } else { 7 };
        let mut shdrs = vec![0u8; shnum * 64];
        write_shdr_vaddr(&mut shdrs, 1, sh_text, 1, 6, text_vaddr, TEXT_FILE_OFF as usize, text.len(), 0, 0, 16, 0);
        write_shdr_vaddr(&mut shdrs, 2, sh_rodata, 1, 2, rodata_vaddr, rodata_file_off as usize, rodata_bytes.len(), 0, 0, 64, 0);
        write_shdr_vaddr(&mut shdrs, 3, sh_bss, 8, 3, bss_vaddr, bss_file_off as usize, BSS_SIZE as usize, 0, 0, 16, 0);
        write_shdr_vaddr(&mut shdrs, 4, sh_symtab, 2, 0, 0, sym_off, sym_sz, 5, 1, 8, 24);
        write_shdr_vaddr(&mut shdrs, 5, sh_strtab, 3, 0, 0, str_off, str_sz, 0, 0, 1, 0);
        write_shdr_vaddr(&mut shdrs, 6, sh_shstrtab, 3, 0, 0, shstr_off, shstr_sz, 0, 0, 1, 0);
        if with_debug_info {
            write_shdr_vaddr(&mut shdrs, 7, sh_debug_line, 1 /* SHT_PROGBITS */, 0, 0, dbg_off, dbg_sz, 0, 0, 1, 0);
        }
        elf.extend_from_slice(&shdrs);

        put_u64(&mut elf, 40, shoff as u64); // e_shoff
        put_u16(&mut elf, 60, shnum as u16); // e_shnum
        put_u16(&mut elf, 62, 6);            // e_shstrndx
    }
    let res = verify_emitted_elf64_x86(&elf);
    res?;
    Ok(elf)
}

fn verify_emitted_elf64_x86(bytes: &[u8]) -> Result<(), String> {
    raisin_core::codegen_common::verify_emitted_elf64(
        bytes,
        raisin_core::codegen_common::TargetArch::X86_64Linux,
    )
}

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
    Ok(if is_mut { format!("raisin_mut_slice_{}", tag) } else { format!("raisin_slice_{}", tag) })
}

fn sanitize_c_param(name: &str, used: &mut std::collections::HashSet<String>) -> String {
    const C_KEYWORDS: &[&str] = &[
        "auto", "break", "case", "char", "const", "continue", "default", "do", "double",
        "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long",
        "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct",
        "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Bool",
        "bool", "true", "false", "class", "namespace", "template", "typename", "virtual",
    ];
    let mut cand = if C_KEYWORDS.contains(&name) { format!("{}_arg", name) } else { name.to_string() };
    while !used.insert(cand.clone()) {
        cand.push('_');
    }
    cand
}

/// v0.9 (#9 Carbon P0-TRAP #7) + v0.10 (A12): Emit C99/C11 `.h` header for all `@export("sym")` functions matching
/// Raisin's exact SysV `compute_fn_abi` with C99 keyword/collision sanitization & duplicate export rejection.
pub fn emit_c_header(mir: &MirModule) -> Result<String, String> {
    let mut typedefs: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    let mut decls: Vec<String> = Vec::new();
    let mut seen_syms: std::collections::HashSet<String> = std::collections::HashSet::new();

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
            MirType::Enum(en) if mir.enums.get(en).is_none_or(|e| e.max_payload_slots == 0) => "uint32_t".into(),
            MirType::Slice { elem, .. } => {
                let sname = c_slice_struct_name(*elem, false)?;
                let ct = c_prim_type(*elem)?;
                typedefs.insert(sname.clone(), format!("typedef struct {{ const {}* ptr; uint64_t len; }} {};", ct, sname));
                sname
            }
            MirType::MutSlice { elem, .. } => {
                let sname = c_slice_struct_name(*elem, true)?;
                let ct = c_prim_type(*elem)?;
                typedefs.insert(sname.clone(), format!("typedef struct {{ {}* ptr; uint64_t len; }} {};", ct, sname));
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
        let mut used_pnames: std::collections::HashSet<String> = std::collections::HashSet::new();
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

/// Emit a standard Linux x86-64 relocatable ELF64 object file (`ET_REL`, `.o`)
/// with `.text`, optional `.rodata`/`.bss`, `.symtab` (LOCAL `STT_SECTION` before `STB_GLOBAL`),
/// `.strtab`, `.shstrtab`, `.note.GNU-stack`, and (when any relocations exist) `.rela.text`
/// (`R_X86_64_PLT32` addend `-4` for extern calls; `R_X86_64_PC32` for `.rodata`/`.bss`).
pub fn emit_elf64_obj(compiled: &CompiledModule) -> Vec<u8> {
    emit_elf64_obj_opts(compiled, false)
}

/// v0.11 (#9): Emit relocatable ELF64 `.o` object, optionally appending DWARF v4 `.debug_line` + `.rela.debug_line`.
pub fn emit_elf64_obj_opts(compiled: &CompiledModule, with_debug_info: bool) -> Vec<u8> {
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
    let sh_debug_line = if with_debug_info { push_cstr(&mut shstrtab, ".debug_line") } else { 0 };
    let sh_rela_debug_line = if with_debug_info { push_cstr(&mut shstrtab, ".rela.debug_line") } else { 0 };

    // Assign section indices cleanly (preserves exact legacy indices when rodata/bss/debug absent!)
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
    let mut symtab = vec![0u8; 24]; // STN_UNDEF (index 0)
    let mut next_sym_idx = 1u32;

    // Emit LOCAL STT_SECTION symbols FIRST (strict ELF64 requirement: all locals < sh_info!)
    let text_sym_idx = if with_debug_info {
        let mut sym = [0u8; 24];
        sym[4] = 3; // STB_LOCAL | STT_SECTION
        put_u16(&mut sym, 6, sec_text);
        symtab.extend_from_slice(&sym);
        let idx = next_sym_idx;
        next_sym_idx += 1;
        Some(idx)
    } else {
        None
    };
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

    // v0.10 (A12): Emit non-@export private/stdlib functions as STB_LOCAL strictly BEFORE `first_global_sym`
    // (`sh_info`) so linking two Raisin `.o` libraries never collides on internal helpers or imported stdlib!
    for fi in &compiled.funcs {
        if fi.is_exported { continue; }
        let name_off = push_cstr(&mut strtab, &fi.export_sym);
        let mut sym = [0u8; 24];
        put_u32(&mut sym, 0, name_off);
        sym[4] = 2; // STB_LOCAL (0 << 4) | STT_FUNC (2)
        sym[5] = 0; // STV_DEFAULT
        put_u16(&mut sym, 6, sec_text);
        put_u64(&mut sym, 8, fi.offset as u64);
        put_u64(&mut sym, 16, fi.size as u64);
        symtab.extend_from_slice(&sym);
        next_sym_idx += 1;
    }

    let first_global_sym = next_sym_idx;
    let mut sym_idx_map = std::collections::HashMap::<String, u32>::new();
    for fi in &compiled.funcs {
        if !fi.is_exported { continue; }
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
        align_vec(&mut out, 64);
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

    let (dbg_off, dbg_sz, rela_dbg_off, rela_dbg_sz) = if with_debug_info {
        let (dbg_bytes, addr_patch_off) = build_dwarf_v4_debug_line(compiled, 0);
        let doff = out.len();
        out.extend_from_slice(&dbg_bytes);
        let dsz = dbg_bytes.len();
        align_vec(&mut out, 8);
        let rdoff = out.len();
        let mut rela = [0u8; 24];
        let tsym = text_sym_idx.unwrap_or(0);
        put_u64(&mut rela, 0, addr_patch_off as u64);
        put_u64(&mut rela, 8, ((tsym as u64) << 32) | 1u64); // R_X86_64_64 = 1
        put_u64(&mut rela, 16, 0);
        out.extend_from_slice(&rela);
        (doff, dsz, rdoff, 24)
    } else {
        (0, 0, 0, 0)
    };

    align_vec(&mut out, 8);
    let shoff = out.len();

    let mut shdrs = vec![0u8; shnum * 64];
    write_shdr(&mut shdrs, sec_text as usize, sh_text, 1 /* SHT_PROGBITS */, 6 /* ALLOC|EXECINSTR */, text_off, text_sz, 0, 0, 16, 0);
    if let Some(s) = sec_rodata {
        write_shdr(&mut shdrs, s as usize, sh_rodata, 1 /* SHT_PROGBITS */, 2 /* SHF_ALLOC */, rodata_off, rodata_sz, 0, 0, 64, 0);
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
    if let Some(s) = sec_debug_line {
        write_shdr(&mut shdrs, s as usize, sh_debug_line, 1 /* SHT_PROGBITS */, 0, dbg_off, dbg_sz, 0, 0, 1, 0);
    }
    if let Some(s) = sec_rela_debug_line {
        write_shdr(&mut shdrs, s as usize, sh_rela_debug_line, 4 /* SHT_RELA */, 0x40 /* SHF_INFO_LINK */, rela_dbg_off, rela_dbg_sz, sec_symtab as u32, sec_debug_line.unwrap() as u32, 8, 24);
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

    debug_assert!(verify_emitted_elf64_x86(&out).is_ok(), "emit_elf64_obj produced invalid ELF64");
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
    write_shdr_vaddr(buf, idx, name, ty, flags, 0, off, size, link, info, align, entsize);
}

#[allow(clippy::too_many_arguments)]
fn write_shdr_vaddr(buf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u64, vaddr: u64, off: usize, size: usize, link: u32, info: u32, align: u64, entsize: u64) {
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

fn push_uleb128(buf: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        buf.push(byte);
        if val == 0 { break; }
    }
}

fn push_sleb128(buf: &mut Vec<u8>, mut val: i64) {
    loop {
        let byte = (val & 0x7F) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        buf.push(if done { byte } else { byte | 0x80 });
        if done { break; }
    }
}

/// v0.11 (#9): Build a standards-compliant DWARF v4 `.debug_line` program section for `gdb`/`perf`/`objdump`.
/// Returns `(section_bytes, set_address_patch_offset)` for `R_X86_64_64` relocation in `ET_REL`.
fn build_dwarf_v4_debug_line(compiled: &CompiledModule, base_addr: u64) -> (Vec<u8>, usize) {
    let mut out = Vec::<u8>::with_capacity(256);
    out.extend_from_slice(&0u32.to_le_bytes()); // unit_length placeholder (bytes 0..4)
    out.extend_from_slice(&4u16.to_le_bytes()); // version = 4
    let hdr_len_pos = out.len();
    out.extend_from_slice(&0u32.to_le_bytes()); // header_length placeholder
    let hdr_start = out.len();

    out.push(1);           // minimum_instruction_length = 1
    out.push(1);           // maximum_operations_per_instruction = 1 (DWARF v4)
    out.push(1);           // default_is_stmt = 1
    out.push((-5i8) as u8); // line_base = -5
    out.push(14);          // line_range = 14
    out.push(13);          // opcode_base = 13
    // standard_opcode_lengths (opcodes 1..12)
    out.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);
    // include_directories: empty list terminated by NUL
    out.push(0);
    // file_names table (1-based indices)
    let fallback = ["<raisin>.rsn".to_string()];
    let files: &[String] = if compiled.source_files.is_empty() { &fallback } else { &compiled.source_files };
    let max_fid = compiled.line_entries.iter().map(|e| e.1 as usize).max().unwrap_or(0);
    let n_files = files.len().max(max_fid + 1);
    for idx in 0..n_files {
        let name = files.get(idx).map(String::as_str).unwrap_or("<raisin>.rsn");
        out.extend_from_slice(name.as_bytes());
        out.push(0); // NUL terminator
        out.push(0); // dir_index = 0
        out.push(0); // mtime = 0
        out.push(0); // size = 0
    }
    out.push(0); // end of file_names table

    let hdr_len = (out.len() - hdr_start) as u32;
    put_u32(&mut out, hdr_len_pos, hdr_len);

    // Line Number Program: DW_LNE_set_address (extended opcode 2, 8-byte address)
    out.push(0x00);
    out.push(0x09); // length = 1 (sub-opcode) + 8 (u64 addr)
    out.push(0x02); // DW_LNE_set_address
    let set_addr_off = out.len();
    out.extend_from_slice(&base_addr.to_le_bytes());

    let mut cur_pc: usize = 0;
    let mut cur_file: u32 = 1;
    let mut cur_line: i64 = 1;

    let mut entries = compiled.line_entries.clone();
    entries.sort_by_key(|e| e.0);
    for (text_off, fid, line) in entries {
        if line == 0 || text_off > compiled.code.len() { continue; }
        let target_file = fid + 1;
        if target_file != cur_file {
            out.push(0x04); // DW_LNS_set_file
            push_uleb128(&mut out, target_file as u64);
            cur_file = target_file;
        }
        if text_off > cur_pc {
            out.push(0x02); // DW_LNS_advance_pc
            push_uleb128(&mut out, (text_off - cur_pc) as u64);
            cur_pc = text_off;
        }
        let dline = (line as i64) - cur_line;
        if dline != 0 {
            out.push(0x03); // DW_LNS_advance_line
            push_sleb128(&mut out, dline);
            cur_line = line as i64;
        }
        out.push(0x01); // DW_LNS_copy
    }
    if compiled.code.len() > cur_pc {
        out.push(0x02); // DW_LNS_advance_pc to end of .text
        push_uleb128(&mut out, (compiled.code.len() - cur_pc) as u64);
    }
    // DW_LNE_end_sequence
    out.extend_from_slice(&[0x00, 0x01, 0x01]);

    let unit_len = (out.len() - 4) as u32;
    put_u32(&mut out, 0, unit_len);
    (out, set_addr_off)
}
