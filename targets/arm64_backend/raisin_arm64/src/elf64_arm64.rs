// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 Linux `aarch64` ELF64 Writer (`ET_EXEC` with `p_align = 64 KiB` + `_start` `auxv`
//! walker populating `.bss[16] = AT_HWCAP` and `.bss[24] = AT_PAGESZ`, and `ET_REL` `.o` via
//! `raisin_core::codegen_common::emit_elf64_reloc_obj`).

use raisin_core::codegen_common::{
    align_up_u64, align_vec, build_dwarf_v4_debug_line, emit_elf64_reloc_obj, push_cstr, put_u16,
    put_u32, put_u64, verify_emitted_elf64, write_elf64_ehdr, write_elf64_phdr, write_elf64_shdr,
    Elf64RelaEntry, Elf64RelocTarget, ObjFuncSym, TargetArch, ELF_PAGE_ARM64, EM_AARCH64, ET_EXEC,
    PF_R, PF_W, PF_X,
};
use crate::asm_arm64::{A64Cond, A64Reg, Arm64Asm};
use crate::lower_arm64::CompiledArm64Module;

const BASE_VADDR: u64 = 0x40_0000;
const TEXT_FILE_OFF: u64 = 0x100;
const BSS_SIZE: u64 = 0x1000;

// Official Linux AArch64 ELF64 relocation types
pub const R_AARCH64_ABS64: u32 = 257;
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
pub const R_AARCH64_CALL26: u32 = 283;

/// Emit a directly runnable freestanding Linux `aarch64` static ELF64 executable (`p_align = 64 KiB`).
/// `_start` walks Linux `auxv` on the initial stack:
///   - `.bss[0]`  = `argc`
///   - `.bss[8]`  = `argv`
///   - `.bss[16]` = `AT_HWCAP` (type 16)
///   - `.bss[24]` = `AT_PAGESZ` (type 6, defaults to 4096 if absent)
/// Then invokes `main` and exits cleanly via `SYS_exit_group` (`x8 = 94`, `svc #0`).
pub fn emit_arm64_elf64_exec(
    compiled: &CompiledArm64Module,
    with_symbols: bool,
    with_debug_info: bool,
) -> Result<Vec<u8>, String> {
    let Some(main_off) = compiled.main_offset else {
        return Err("E_NO_MAIN: arm64 executable build requires a `main` function".into());
    };
    if let Some(ref err) = compiled.main_sig_err {
        return Err(err.clone());
    }
    if !compiled.reloc_calls.is_empty() {
        let syms: Vec<&str> = compiled.reloc_calls.iter().map(|(_, s)| s.as_str()).collect();
        return Err(format!("F21: refusing static arm64 ET_EXEC with unresolved extern call(s): {:?}", syms));
    }

    let mut stub = Arm64Asm::new();
    // Initial Linux aarch64 stack at `_start`:
    //   [sp + 0]              = argc
    //   [sp + 8 ..]           = argv[0..argc-1], NULL
    //   [sp + (argc+2)*8 ..]  = envp[...], NULL
    //   [after envp NULL]     = auxv[] pairs of (a_type: u64, a_val: u64), terminated by a_type == 0
    stub.adrp_add_bss(A64Reg::X9, 0);
    stub.ldr_uoff(A64Reg::X10, A64Reg::Sp, 0, 3); // x10 = argc
    stub.str_uoff(A64Reg::X10, A64Reg::X9, 0, 3); // .bss[0] = argc
    stub.add_imm12(A64Reg::X11, A64Reg::Sp, 8, false, true); // x11 = argv
    stub.str_uoff(A64Reg::X11, A64Reg::X9, 8, 3); // .bss[8] = argv

    // Defaults: AT_HWCAP (.bss[16]) = 0, AT_PAGESZ (.bss[24]) = 4096
    stub.mov_imm64(A64Reg::X12, 0);
    stub.str_uoff(A64Reg::X12, A64Reg::X9, 16, 3);
    stub.mov_imm64(A64Reg::X12, 4096);
    stub.str_uoff(A64Reg::X12, A64Reg::X9, 24, 3);

    // Advance x11 past argv[0..argc] + NULL -> envp
    stub.add_imm12(A64Reg::X12, A64Reg::X10, 1, false, true); // argc + 1
    stub.lsl_imm(A64Reg::X12, A64Reg::X12, 3, true);          // (argc + 1) * 8
    stub.add_rr(A64Reg::X11, A64Reg::X11, A64Reg::X12, true); // x11 = &envp[0]

    // Skip envp[] until NULL
    let env_lp = stub.new_label();
    stub.bind_label(env_lp);
    stub.ldr_uoff(A64Reg::X12, A64Reg::X11, 0, 3);
    stub.add_imm12(A64Reg::X11, A64Reg::X11, 8, false, true);
    stub.cbnz(A64Reg::X12, env_lp, true);

    // Walk auxv[] pairs (x12 = type, x13 = val) until type == 0 (AT_NULL)
    let aux_lp = stub.new_label();
    let aux_not_pagesz = stub.new_label();
    let aux_not_hwcap = stub.new_label();
    let aux_done = stub.new_label();
    stub.bind_label(aux_lp);
    stub.ldr_uoff(A64Reg::X12, A64Reg::X11, 0, 3); // a_type
    stub.cbz(A64Reg::X12, aux_done, true);
    stub.ldr_uoff(A64Reg::X13, A64Reg::X11, 8, 3); // a_val
    stub.add_imm12(A64Reg::X11, A64Reg::X11, 16, false, true);

    stub.cmp_imm12(A64Reg::X12, 6, true); // AT_PAGESZ = 6
    stub.b_cond(A64Cond::Ne, aux_not_pagesz);
    stub.str_uoff(A64Reg::X13, A64Reg::X9, 24, 3);
    stub.b(aux_lp);

    stub.bind_label(aux_not_pagesz);
    stub.cmp_imm12(A64Reg::X12, 16, true); // AT_HWCAP = 16
    stub.b_cond(A64Cond::Ne, aux_not_hwcap);
    stub.str_uoff(A64Reg::X13, A64Reg::X9, 16, 3);
    stub.bind_label(aux_not_hwcap);
    stub.b(aux_lp);

    stub.bind_label(aux_done);
    // Align FP = 0 per AAPCS64 root frame, invoke `main`
    stub.mov_imm64(A64Reg::X29, 0);
    let call_pos = stub.pc();
    stub.emit32(0x9400_0000); // BL main placeholder
    if compiled.main_returns_void {
        stub.mov_imm64(A64Reg::X0, 0);
    }
    stub.mov_imm64(A64Reg::X8, 94); // Linux aarch64 SYS_exit_group = 94!
    stub.svc0();
    stub.brk0();
    stub.finalize()?;
    while stub.code.len() % 16 != 0 {
        stub.nop();
    }

    let stub_len = stub.code.len();
    let bl_imm26 = (((stub_len + main_off) as i64 - call_pos as i64) >> 2) as u32;
    let bl_word = 0x9400_0000 | (bl_imm26 & 0x03FF_FFFF);
    stub.code[call_pos..call_pos + 4].copy_from_slice(&bl_word.to_le_bytes());

    let mut text = stub.code.clone();
    text.extend_from_slice(&compiled.code);

    // 3-segment layout with `p_align = 64 KiB` (`ELF_PAGE_ARM64 = 65536`), where every segment
    // preserves `p_offset % 65536 == p_vaddr % 65536` across 4K, 16K, and 64K ARM64 kernels!
    // Compact file size: rodata immediately follows .text at 4 KiB file offset, with vaddr += 64 KiB
    // so `p_offset % 65536 == p_vaddr % 65536` AND file stays ultra-small (`<= 256 KiB` for MikroTik!).
    let text_file_end = TEXT_FILE_OFF + text.len() as u64;
    let rodata_file_off = align_up_u64(text_file_end, 64);
    let rodata_vaddr = BASE_VADDR + ELF_PAGE_ARM64 + rodata_file_off; // congruent mod 64 KiB!
    let rodata_bytes: Vec<u8> = if compiled.rodata.is_empty() {
        vec![0u8; 64]
    } else {
        let mut v = compiled.rodata.clone();
        align_vec(&mut v, 64);
        v
    };
    let rodata_len = rodata_bytes.len() as u64;
    let bss_file_off = rodata_file_off + rodata_len;
    let bss_vaddr = BASE_VADDR + 2 * ELF_PAGE_ARM64 + bss_file_off; // congruent mod 64 KiB!
    let text_vaddr = BASE_VADDR + TEXT_FILE_OFF;

    // Patch all ADRP+ADD relocations in `_start` stub and compiled code
    for &(pos, bss_off) in &stub.reloc_bss {
        Arm64Asm::patch_adrp_add(&mut text, pos, text_vaddr + pos as u64, bss_vaddr + bss_off as u64)?;
    }
    for &(pos, bss_off) in &compiled.reloc_bss {
        let p = stub_len + pos;
        Arm64Asm::patch_adrp_add(&mut text, p, text_vaddr + p as u64, bss_vaddr + bss_off as u64)?;
    }
    for &(pos, ro_id, extra) in &compiled.reloc_rodata {
        let ro_off = *compiled
            .rodata_offsets
            .get(ro_id as usize)
            .ok_or_else(|| format!("arm64 ELF64: bad rodata_id {}", ro_id))?;
        let p = stub_len + pos;
        let tgt = (rodata_vaddr + ro_off as u64).wrapping_add(extra as u64);
        Arm64Asm::patch_adrp_add(&mut text, p, text_vaddr + p as u64, tgt)?;
    }

    let mut elf = vec![0u8; bss_file_off as usize];
    write_elf64_ehdr(&mut elf, ET_EXEC, EM_AARCH64, text_vaddr, 64, 0, 3, 0, 0);
    write_elf64_phdr(&mut elf, 64, 1, PF_R | PF_X, 0, BASE_VADDR, text_file_end, text_file_end, ELF_PAGE_ARM64);
    write_elf64_phdr(&mut elf, 64 + 56, 1, PF_R, rodata_file_off, rodata_vaddr, rodata_len, rodata_len, ELF_PAGE_ARM64);
    write_elf64_phdr(&mut elf, 64 + 112, 1, PF_R | PF_W, bss_file_off, bss_vaddr, 0, BSS_SIZE, ELF_PAGE_ARM64);

    elf[TEXT_FILE_OFF as usize..TEXT_FILE_OFF as usize + text.len()].copy_from_slice(&text);
    elf[rodata_file_off as usize..rodata_file_off as usize + rodata_bytes.len()].copy_from_slice(&rodata_bytes);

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
        let mut symtab = vec![0u8; 24];
        let start_name = push_cstr(&mut strtab, "_start");
        let mut s_start = [0u8; 24];
        put_u32(&mut s_start, 0, start_name);
        s_start[4] = (1 << 4) | 2;
        put_u16(&mut s_start, 6, 1);
        put_u64(&mut s_start, 8, text_vaddr);
        put_u64(&mut s_start, 16, stub_len as u64);
        symtab.extend_from_slice(&s_start);

        for fi in &compiled.funcs {
            let name_off = push_cstr(&mut strtab, &fi.export_sym);
            let mut sym = [0u8; 24];
            put_u32(&mut sym, 0, name_off);
            sym[4] = (1 << 4) | 2;
            put_u16(&mut sym, 6, 1);
            put_u64(&mut sym, 8, text_vaddr + (stub_len as u64) + (fi.offset as u64));
            put_u64(&mut sym, 16, fi.size as u64);
            symtab.extend_from_slice(&sym);
        }

        align_vec(&mut elf, 8);
        let sym_off = elf.len();
        elf.extend_from_slice(&symtab);
        let str_off = elf.len();
        elf.extend_from_slice(&strtab);
        let shstr_off = elf.len();
        elf.extend_from_slice(&shstrtab);

        let (dbg_off, dbg_sz) = if with_debug_info {
            let (dbg, _) = build_dwarf_v4_debug_line(
                compiled.code.len(),
                &compiled.source_files,
                &compiled.line_entries,
                text_vaddr + stub_len as u64,
                4,
            );
            let off = elf.len();
            elf.extend_from_slice(&dbg);
            (off, dbg.len())
        } else {
            (0, 0)
        };

        align_vec(&mut elf, 8);
        let shoff = elf.len();
        let shnum: usize = if with_debug_info { 8 } else { 7 };
        let mut shdrs = vec![0u8; shnum * 64];
        write_elf64_shdr(&mut shdrs, 1, sh_text, 1, 6, text_vaddr, TEXT_FILE_OFF as usize, text.len(), 0, 0, 16, 0);
        write_elf64_shdr(&mut shdrs, 2, sh_rodata, 1, 2, rodata_vaddr, rodata_file_off as usize, rodata_bytes.len(), 0, 0, 64, 0);
        write_elf64_shdr(&mut shdrs, 3, sh_bss, 8, 3, bss_vaddr, bss_file_off as usize, BSS_SIZE as usize, 0, 0, 16, 0);
        write_elf64_shdr(&mut shdrs, 4, sh_symtab, 2, 0, 0, sym_off, symtab.len(), 5, 1, 8, 24);
        write_elf64_shdr(&mut shdrs, 5, sh_strtab, 3, 0, 0, str_off, strtab.len(), 0, 0, 1, 0);
        write_elf64_shdr(&mut shdrs, 6, sh_shstrtab, 3, 0, 0, shstr_off, shstrtab.len(), 0, 0, 1, 0);
        if with_debug_info {
            write_elf64_shdr(&mut shdrs, 7, sh_debug_line, 1, 0, 0, dbg_off, dbg_sz, 0, 0, 1, 0);
        }
        elf.extend_from_slice(&shdrs);
        put_u64(&mut elf, 40, shoff as u64);
        put_u16(&mut elf, 60, shnum as u16);
        put_u16(&mut elf, 62, 6);
    }

    verify_emitted_elf64(&elf, TargetArch::Arm64Linux)?;
    Ok(elf)
}

/// Emit a standard Linux `aarch64` PIE relocatable ELF64 object (`.o`, `EM_AARCH64 = 183`)
/// using shared `raisin_core::codegen_common::emit_elf64_reloc_obj`.
pub fn emit_arm64_elf64_obj(compiled: &CompiledArm64Module, with_debug_info: bool) -> Result<Vec<u8>, String> {
    let funcs: Vec<ObjFuncSym> = compiled
        .funcs
        .iter()
        .map(|f| ObjFuncSym {
            name: f.export_sym.clone(),
            offset: f.offset,
            size: f.size,
            is_global: f.is_exported || f.name == "main",
        })
        .collect();

    let mut relocs: Vec<Elf64RelaEntry> = Vec::new();
    for &(off, ref sym) in &compiled.reloc_calls {
        relocs.push(Elf64RelaEntry {
            offset: off as u64,
            sym_kind: Elf64RelocTarget::ExternSym(sym.clone()),
            r_type: R_AARCH64_CALL26,
            addend: 0,
        });
    }
    for &(off, ro_id, extra) in &compiled.reloc_rodata {
        let ro_off = *compiled
            .rodata_offsets
            .get(ro_id as usize)
            .ok_or_else(|| format!("arm64 ET_REL: bad rodata_id {}", ro_id))?;
        let addend = (ro_off as i64) + extra;
        relocs.push(Elf64RelaEntry {
            offset: off as u64,
            sym_kind: Elf64RelocTarget::RodataSection,
            r_type: R_AARCH64_ADR_PREL_PG_HI21,
            addend,
        });
        relocs.push(Elf64RelaEntry {
            offset: (off + 4) as u64,
            sym_kind: Elf64RelocTarget::RodataSection,
            r_type: R_AARCH64_ADD_ABS_LO12_NC,
            addend,
        });
    }
    for &(off, bss_off) in &compiled.reloc_bss {
        relocs.push(Elf64RelaEntry {
            offset: off as u64,
            sym_kind: Elf64RelocTarget::BssSection,
            r_type: R_AARCH64_ADR_PREL_PG_HI21,
            addend: bss_off as i64,
        });
        relocs.push(Elf64RelaEntry {
            offset: (off + 4) as u64,
            sym_kind: Elf64RelocTarget::BssSection,
            r_type: R_AARCH64_ADD_ABS_LO12_NC,
            addend: bss_off as i64,
        });
    }

    let obj = emit_elf64_reloc_obj(
        EM_AARCH64,
        &compiled.code,
        &compiled.rodata,
        if compiled.reloc_bss.is_empty() { 0 } else { 128 },
        &funcs,
        &relocs,
        &compiled.source_files,
        &compiled.line_entries,
        with_debug_info,
        R_AARCH64_ABS64,
        4,
    );
    verify_emitted_elf64(&obj, TargetArch::Arm64Linux)?;
    Ok(obj)
}
