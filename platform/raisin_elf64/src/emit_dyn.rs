// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! 16 KiB-aligned (`p_align = 0x4000`) ELF64 `ET_DYN` PIE executable and `.so` shared library writer.
//! Emits `PT_PHDR`, 3x 16 KiB `PT_LOAD` (`R`, `RX`, `RW`), `PT_DYNAMIC`, `PT_GNU_RELRO`,
//! optional `PT_TLS`, `PT_GNU_STACK` (NX), compact `DT_RELR`/`.relr.dyn`, arbitrary-size `.data`/`.bss`,
//! and DWARF5 `.debug_line`.

use crate::dwarf5::encode_dwarf5_debug_line;
use crate::note::encode_zroid_lang_note;
use crate::reloc_apply::{apply_dyn_text_relocs, SectionBases};
use crate::relr::{encode_relr, relr_words_to_bytes};
use crate::types::*;

struct DynSectionRec {
    name_off: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
}

fn build_sysv_hash(names: &[&str]) -> Vec<u8> {
    // names[0] is the empty NULL symbol; indices are 0..names.len()
    let nchain = names.len().max(1) as u32;
    let nbucket = nchain.max(1);
    let mut buckets = vec![0u32; nbucket as usize];
    let mut chains = vec![0u32; nchain as usize];

    for (idx, name) in names.iter().enumerate().skip(1) {
        let h = elf_sysv_hash(name.as_bytes());
        let b = (h % nbucket) as usize;
        chains[idx] = buckets[b];
        buckets[b] = idx as u32;
    }

    let mut out = Vec::with_capacity((2 + nbucket as usize + nchain as usize) * 4);
    push_u32(&mut out, nbucket);
    push_u32(&mut out, nchain);
    for v in buckets {
        push_u32(&mut out, v);
    }
    for v in chains {
        push_u32(&mut out, v);
    }
    out
}

pub fn emit_elf64_dyn(input: &ElfImageInput) -> Result<Vec<u8>, String> {
    if !matches!(input.kind, ElfKind::PieExec | ElfKind::SharedObj) {
        return Err("emit_elf64_dyn requires PieExec or SharedObj".to_string());
    }
    if input.text.is_empty() {
        return Err("ELF64 ET_DYN requires non-empty .text".to_string());
    }
    for &off in &input.data_relr_offsets {
        if off % 8 != 0 || off + 8 > input.data.len() as u64 {
            return Err(format!(
                "data_relr_offset 0x{:x} must be 8-byte aligned within .data (len {})",
                off,
                input.data.len()
            ));
        }
    }

    let has_tdata = !input.tdata.is_empty();
    let has_tbss = input.tbss_size > 0;
    let has_tls = has_tdata || has_tbss;
    let tls_align = input.tls_align.max(16).next_power_of_two();
    let has_data = !input.data.is_empty();
    let has_bss = input.bss_size > 0;

    let note_bytes: Option<Vec<u8>> = match input.lang_note.as_deref() {
        Some(tag) => Some(encode_zroid_lang_note(tag)?),
        None => None,
    };
    let has_note = note_bytes.is_some();
    // PHDR count: PHDR + 3*LOAD + DYNAMIC + GNU_RELRO + [TLS] + [NOTE] + GNU_STACK
    let ph_count: u16 = 7 + u16::from(has_tls) + u16::from(has_note);
    let ph_end: u64 = 64 + (ph_count as u64) * 56;

    // Collect global dynamic symbols
    let mut dyn_syms: Vec<&ElfSymbol> = input
        .symbols
        .iter()
        .filter(|s| s.bind == SymBind::Global && s.section != ElfSection::Undef)
        .collect();
    dyn_syms.sort_by(|a, b| a.name.cmp(&b.name));

    // Build .dynstr
    let mut dynstr = StrTab::new();
    let mut dyn_needed_offs = Vec::with_capacity(input.needed.len());
    for lib in &input.needed {
        dyn_needed_offs.push(dynstr.add(lib));
    }
    let soname_off = input.soname.as_deref().map(|s| dynstr.add(s));
    let mut dyn_sym_name_offs = Vec::with_capacity(dyn_syms.len());
    let mut hash_names: Vec<&str> = Vec::with_capacity(1 + dyn_syms.len());
    hash_names.push("");
    for s in &dyn_syms {
        dyn_sym_name_offs.push(dynstr.add(&s.name));
        hash_names.push(s.name.as_str());
    }
    let hash_bytes = build_sysv_hash(&hash_names);
    let dynsym_len = ((1 + dyn_syms.len()) * 24) as u64;
    let dynstr_len = dynstr.bytes.len() as u64;

    // Count dynamic entries: NEEDED*N + [SONAME] + HASH + STRTAB + STRSZ + SYMTAB + SYMENT
    // + RELR + RELRSZ + RELRENT + FLAGS + FLAGS_1 + NULL
    let dyn_entries_count = input.needed.len()
        + usize::from(soname_off.is_some())
        + 10
        + 1;
    let dynamic_len = (dyn_entries_count * 16) as u64;

    // .got holds 1 entry for entry_vaddr (or symbol 0) + 1 entry for .rodata base
    let got_entries = 2usize;
    let got_len = (got_entries * 8) as u64;

    let rodata_bytes: Vec<u8> = if input.rodata.is_empty() {
        vec![0u8; 16]
    } else {
        input.rodata.clone()
    };

    // Two-pass fixed-point layout so `.relr.dyn` size inside PT_LOAD #0 converges exactly.
    let mut est_relr_len: u64 = ((got_entries + input.data_relr_offsets.len()).max(1) * 8) as u64;
    let relr_bytes: Vec<u8>;
    let (
        hash_off,
        dynsym_off,
        dynstr_off,
        relr_off,
        rodata_off,
        note_off,
        seg0_end,
        text_off,
        text_end,
        rw_off,
        tdata_off,
        dynamic_off,
        got_off,
        relro_end,
        data_off,
        data_end,
        bss_off,
        bss_end,
    ) = loop {
        let h_off = align_up(ph_end, 8);
        let ds_off = align_up(h_off + hash_bytes.len() as u64, 8);
        let dstr_off = ds_off + dynsym_len;
        let rl_off = align_up(dstr_off + dynstr_len, 8);
        let ro_off = align_up(rl_off + est_relr_len, 16);
        let ro_end = ro_off + rodata_bytes.len() as u64;
        let (nt_off, s0_end) = if let Some(ref nb) = note_bytes {
            let no = align_up(ro_end, 4);
            (no, no + nb.len() as u64)
        } else {
            (0, ro_end)
        };

        let t_off = align_up(s0_end, PAGE_ALIGN_16K);
        let t_end = t_off + input.text.len() as u64;

        let r_off = align_up(t_end, PAGE_ALIGN_16K);
        let td_off = align_up(r_off, tls_align);
        let after_tdata = td_off + input.tdata.len() as u64;
        let dy_off = align_up(after_tdata, 8);
        let g_off = align_up(dy_off + dynamic_len, 8);
        let g_end = g_off + got_len;
        let rr_end = align_up(g_end, PAGE_ALIGN_16K);

        let da_off = rr_end;
        let da_end = da_off + input.data.len() as u64;
        let bs_off = align_up(da_end, 16);
        let bs_end = bs_off + input.bss_size;

        let mut relr_addrs = Vec::with_capacity(got_entries + input.data_relr_offsets.len());
        for k in 0..got_entries {
            relr_addrs.push(g_off + (k as u64) * 8);
        }
        for &off in &input.data_relr_offsets {
            relr_addrs.push(da_off + off);
        }
        let words = encode_relr(&relr_addrs)?;
        let bytes = relr_words_to_bytes(&words);
        let new_ro_off = align_up(rl_off + bytes.len() as u64, 16);
        let new_ro_end = new_ro_off + rodata_bytes.len() as u64;
        let new_s0_end = if let Some(ref nb) = note_bytes {
            align_up(new_ro_end, 4) + nb.len() as u64
        } else {
            new_ro_end
        };
        let new_t_off = align_up(new_s0_end, PAGE_ALIGN_16K);
        if bytes.len() as u64 == est_relr_len && new_t_off == t_off {
            relr_bytes = bytes;
            break (
                h_off, ds_off, dstr_off, rl_off, ro_off, nt_off, s0_end, t_off, t_end, r_off, td_off,
                dy_off, g_off, rr_end, da_off, da_end, bs_off, bs_end,
            );
        }
        est_relr_len = bytes.len() as u64;
    };

    let entry_vaddr = if input.kind == ElfKind::PieExec {
        text_off + input.entry_offset
    } else {
        0
    };

    // Assign exact section indices
    let mut shstr = StrTab::new();
    let mut sec_idx: u16 = 0;
    let mut next_idx = || {
        sec_idx += 1;
        sec_idx
    };

    let _sh_hash = next_idx();
    let sh_dynsym = next_idx();
    let sh_dynstr = next_idx();
    let _sh_relr = next_idx();
    let sh_rodata = next_idx();
    let _sh_note = if has_note { Some(next_idx()) } else { None };
    let sh_text = next_idx();
    let sh_tdata = if has_tdata { Some(next_idx()) } else { None };
    let sh_tbss = if has_tbss { Some(next_idx()) } else { None };
    let sh_dynamic = next_idx();
    let sh_got = next_idx();
    let sh_data = if has_data { Some(next_idx()) } else { None };
    let sh_bss = if has_bss { Some(next_idx()) } else { None };
    let _sh_debug_line = next_idx();
    let has_rv_attr = input.arch == ElfArch::RiscV64;
    let _sh_rv_attr = if has_rv_attr { Some(next_idx()) } else { None };
    let _sh_symtab = next_idx();
    let sh_strtab = next_idx();
    let sh_shstrtab = next_idx();
    let total_shnum = sh_shstrtab + 1;

    let resolve_sym_loc = |sym: &ElfSymbol| -> (u16, u64) {
        match sym.section {
            ElfSection::Undef => (0, 0),
            ElfSection::Text => (sh_text, text_off + sym.offset),
            ElfSection::Rodata => (sh_rodata, rodata_off + sym.offset),
            ElfSection::Data => (sh_data.unwrap_or(sh_got), data_off + sym.offset),
            ElfSection::Bss => (sh_bss.unwrap_or(sh_got), bss_off + sym.offset),
            ElfSection::Tdata => (sh_tdata.unwrap_or(sh_dynamic), sym.offset),
            ElfSection::Tbss => (
                sh_tbss.unwrap_or(sh_tdata.unwrap_or(sh_dynamic)),
                align_up(input.tdata.len() as u64, tls_align) + sym.offset,
            ),
        }
    };

    // Build .dynsym bytes
    let mut dynsym_bytes = Vec::with_capacity(dynsym_len as usize);
    push_sym(&mut dynsym_bytes, 0, STB_LOCAL, STT_NOTYPE, 0, 0, 0);
    for (s, &name_off) in dyn_syms.iter().zip(dyn_sym_name_offs.iter()) {
        let (shndx, val) = resolve_sym_loc(s);
        push_sym(
            &mut dynsym_bytes,
            name_off,
            s.bind.as_u8(),
            s.sym_type.as_u8(),
            shndx,
            val,
            s.size,
        );
    }

    // Build .dynamic bytes
    let mut dynamic_bytes = Vec::with_capacity(dynamic_len as usize);
    let mut push_dyn = |tag: i64, val: u64| {
        push_i64(&mut dynamic_bytes, tag);
        push_u64(&mut dynamic_bytes, val);
    };
    for &off in &dyn_needed_offs {
        push_dyn(DT_NEEDED, off as u64);
    }
    if let Some(off) = soname_off {
        push_dyn(DT_SONAME, off as u64);
    }
    push_dyn(DT_HASH, hash_off);
    push_dyn(DT_STRTAB, dynstr_off);
    push_dyn(DT_STRSZ, dynstr_len);
    push_dyn(DT_SYMTAB, dynsym_off);
    push_dyn(DT_SYMENT, 24);
    push_dyn(DT_RELR, relr_off);
    push_dyn(DT_RELRSZ, relr_bytes.len() as u64);
    push_dyn(DT_RELRENT, 8);
    push_dyn(DT_FLAGS, DF_BIND_NOW);
    let flags1 = DF_1_NOW | if input.kind == ElfKind::PieExec { DF_1_PIE } else { 0 };
    push_dyn(DT_FLAGS_1, flags1);
    push_dyn(DT_NULL, 0);

    // Build .got bytes (2 base-relocated pointers covered by DT_RELR)
    let mut got_bytes = Vec::with_capacity(got_len as usize);
    push_u64(&mut got_bytes, text_off + input.entry_offset);
    push_u64(&mut got_bytes, rodata_off);

    // Build DWARF5 .debug_line
    let debug_line_bytes = encode_dwarf5_debug_line(
        input.arch,
        &input.source_dir,
        &input.source_files,
        text_off,
        input.text.len() as u64,
        &input.line_entries,
    );

    // Build .symtab & .strtab (LOCAL strictly before GLOBAL)
    let mut strtab = StrTab::new();
    let mut symtab_bytes = Vec::new();
    push_sym(&mut symtab_bytes, 0, STB_LOCAL, STT_NOTYPE, 0, 0, 0);
    // Section symbols
    push_sym(&mut symtab_bytes, 0, STB_LOCAL, STT_SECTION, sh_text, text_off, 0);
    push_sym(&mut symtab_bytes, 0, STB_LOCAL, STT_SECTION, sh_rodata, rodata_off, 0);
    let mut local_count: u32 = 3;

    for s in input.symbols.iter().filter(|s| s.bind == SymBind::Local) {
        let name_off = strtab.add(&s.name);
        let (shndx, val) = resolve_sym_loc(s);
        push_sym(
            &mut symtab_bytes,
            name_off,
            STB_LOCAL,
            s.sym_type.as_u8(),
            shndx,
            val,
            s.size,
        );
        local_count += 1;
    }
    for s in input.symbols.iter().filter(|s| s.bind == SymBind::Global) {
        let name_off = strtab.add(&s.name);
        let (shndx, val) = resolve_sym_loc(s);
        push_sym(
            &mut symtab_bytes,
            name_off,
            STB_GLOBAL,
            s.sym_type.as_u8(),
            shndx,
            val,
            s.size,
        );
    }

    // Build section metadata & shstrtab
    let mut secs: Vec<DynSectionRec> = Vec::with_capacity(total_shnum as usize);
    secs.push(DynSectionRec {
        name_off: 0,
        sh_type: SHT_NULL,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 0,
        sh_entsize: 0,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".hash"),
        sh_type: SHT_HASH,
        sh_flags: SHF_ALLOC,
        sh_addr: hash_off,
        sh_offset: hash_off,
        sh_size: hash_bytes.len() as u64,
        sh_link: sh_dynsym as u32,
        sh_info: 0,
        sh_addralign: 4,
        sh_entsize: 4,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".dynsym"),
        sh_type: SHT_DYNSYM,
        sh_flags: SHF_ALLOC,
        sh_addr: dynsym_off,
        sh_offset: dynsym_off,
        sh_size: dynsym_bytes.len() as u64,
        sh_link: sh_dynstr as u32,
        sh_info: 1,
        sh_addralign: 8,
        sh_entsize: 24,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".dynstr"),
        sh_type: SHT_STRTAB,
        sh_flags: SHF_ALLOC,
        sh_addr: dynstr_off,
        sh_offset: dynstr_off,
        sh_size: dynstr_len,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".relr.dyn"),
        sh_type: SHT_RELR,
        sh_flags: SHF_ALLOC,
        sh_addr: relr_off,
        sh_offset: relr_off,
        sh_size: relr_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 8,
        sh_entsize: 8,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".rodata"),
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC,
        sh_addr: rodata_off,
        sh_offset: rodata_off,
        sh_size: rodata_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 16,
        sh_entsize: 0,
    });
    if let Some(ref nb) = note_bytes {
        secs.push(DynSectionRec {
            name_off: shstr.add(ZROID_LANG_NOTE_SECTION),
            sh_type: SHT_NOTE,
            sh_flags: SHF_ALLOC,
            sh_addr: note_off,
            sh_offset: note_off,
            sh_size: nb.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 0,
        });
    }
    secs.push(DynSectionRec {
        name_off: shstr.add(".text"),
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC | SHF_EXECINSTR,
        sh_addr: text_off,
        sh_offset: text_off,
        sh_size: input.text.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 16,
        sh_entsize: 0,
    });
    if has_tdata {
        secs.push(DynSectionRec {
            name_off: shstr.add(".tdata"),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC | SHF_TLS,
            sh_addr: tdata_off,
            sh_offset: tdata_off,
            sh_size: input.tdata.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: tls_align,
            sh_entsize: 0,
        });
    }
    if has_tbss {
        let tbss_addr = tdata_off + align_up(input.tdata.len() as u64, tls_align);
        secs.push(DynSectionRec {
            name_off: shstr.add(".tbss"),
            sh_type: SHT_NOBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC | SHF_TLS,
            sh_addr: tbss_addr,
            sh_offset: tdata_off + input.tdata.len() as u64,
            sh_size: input.tbss_size,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: tls_align,
            sh_entsize: 0,
        });
    }
    secs.push(DynSectionRec {
        name_off: shstr.add(".dynamic"),
        sh_type: SHT_DYNAMIC,
        sh_flags: SHF_WRITE | SHF_ALLOC,
        sh_addr: dynamic_off,
        sh_offset: dynamic_off,
        sh_size: dynamic_bytes.len() as u64,
        sh_link: sh_dynstr as u32,
        sh_info: 0,
        sh_addralign: 8,
        sh_entsize: 16,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".got"),
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_WRITE | SHF_ALLOC,
        sh_addr: got_off,
        sh_offset: got_off,
        sh_size: got_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 8,
        sh_entsize: 8,
    });
    if has_data {
        secs.push(DynSectionRec {
            name_off: shstr.add(".data"),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_addr: data_off,
            sh_offset: data_off,
            sh_size: input.data.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
        });
    }
    if has_bss {
        secs.push(DynSectionRec {
            name_off: shstr.add(".bss"),
            sh_type: SHT_NOBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_addr: bss_off,
            sh_offset: data_end,
            sh_size: input.bss_size,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
        });
    }

    // Non-ALLOC sections placed after PT_LOAD #2's file extent (`data_end`)
    let rv_attr_bytes = if has_rv_attr { encode_riscv_attributes() } else { Vec::new() };
    let debug_line_off = align_up(data_end, 8);
    let rv_attr_off = debug_line_off + debug_line_bytes.len() as u64;
    let symtab_off = align_up(rv_attr_off + rv_attr_bytes.len() as u64, 8);
    let strtab_off = symtab_off + symtab_bytes.len() as u64;
    let shstrtab_off = strtab_off + strtab.bytes.len() as u64;

    secs.push(DynSectionRec {
        name_off: shstr.add(".debug_line"),
        sh_type: SHT_PROGBITS,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: debug_line_off,
        sh_size: debug_line_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    });
    if has_rv_attr {
        secs.push(DynSectionRec {
            name_off: shstr.add(".riscv.attributes"),
            sh_type: SHT_RISCV_ATTRIBUTES,
            sh_flags: 0,
            sh_addr: 0,
            sh_offset: rv_attr_off,
            sh_size: rv_attr_bytes.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
        });
    }
    secs.push(DynSectionRec {
        name_off: shstr.add(".symtab"),
        sh_type: SHT_SYMTAB,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: symtab_off,
        sh_size: symtab_bytes.len() as u64,
        sh_link: sh_strtab as u32,
        sh_info: local_count,
        sh_addralign: 8,
        sh_entsize: 24,
    });
    secs.push(DynSectionRec {
        name_off: shstr.add(".strtab"),
        sh_type: SHT_STRTAB,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: strtab_off,
        sh_size: strtab.bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    });
    let shstr_name_off = shstr.add(".shstrtab");
    let shstrtab_len = shstr.bytes.len() as u64;
    secs.push(DynSectionRec {
        name_off: shstr_name_off,
        sh_type: SHT_STRTAB,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: shstrtab_off,
        sh_size: shstrtab_len,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    });

    let shoff = align_up(shstrtab_off + shstrtab_len, 8);
    let total_size = shoff + (secs.len() as u64) * 64;
    let mut out = Vec::with_capacity(total_size as usize);

    // 1. ELF64 Header
    push_ehdr(
        &mut out,
        ET_DYN,
        input.arch,
        entry_vaddr,
        64,
        shoff,
        ph_count,
        secs.len() as u16,
        sh_shstrtab,
    );

    // 2. Program Headers
    let ph_bytes = (ph_count as u64) * 56;
    push_phdr(&mut out, PT_PHDR, PF_R, 64, 64, ph_bytes, ph_bytes, 8);
    push_phdr(&mut out, PT_LOAD, PF_R, 0, 0, seg0_end, seg0_end, PAGE_ALIGN_16K);
    push_phdr(
        &mut out,
        PT_LOAD,
        PF_R | PF_X,
        text_off,
        text_off,
        text_end - text_off,
        text_end - text_off,
        PAGE_ALIGN_16K,
    );
    let rw_filesz = data_end - rw_off;
    let rw_memsz = bss_end.max(data_end) - rw_off;
    push_phdr(
        &mut out,
        PT_LOAD,
        PF_R | PF_W,
        rw_off,
        rw_off,
        rw_filesz,
        rw_memsz,
        PAGE_ALIGN_16K,
    );
    push_phdr(
        &mut out,
        PT_DYNAMIC,
        PF_R | PF_W,
        dynamic_off,
        dynamic_off,
        dynamic_bytes.len() as u64,
        dynamic_bytes.len() as u64,
        8,
    );
    push_phdr(
        &mut out,
        PT_GNU_RELRO,
        PF_R,
        rw_off,
        rw_off,
        relro_end - rw_off,
        relro_end - rw_off,
        1,
    );
    if has_tls {
        let tls_memsz = align_up(input.tdata.len() as u64, tls_align) + input.tbss_size;
        push_phdr(
            &mut out,
            PT_TLS,
            PF_R,
            tdata_off,
            tdata_off,
            input.tdata.len() as u64,
            tls_memsz,
            tls_align,
        );
    }
    if let Some(ref nb) = note_bytes {
        push_phdr(
            &mut out,
            PT_NOTE,
            PF_R,
            note_off,
            note_off,
            nb.len() as u64,
            nb.len() as u64,
            4,
        );
    }
    push_phdr(&mut out, PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);

    // 3. Emit sections at exact computed offsets
    let write_at = |buf: &mut Vec<u8>, off: u64, data: &[u8]| {
        if (buf.len() as u64) < off {
            buf.resize(off as usize, 0);
        }
        buf.extend_from_slice(data);
    };

    write_at(&mut out, hash_off, &hash_bytes);
    write_at(&mut out, dynsym_off, &dynsym_bytes);
    write_at(&mut out, dynstr_off, &dynstr.bytes);
    write_at(&mut out, relr_off, &relr_bytes);
    write_at(&mut out, rodata_off, &rodata_bytes);
    if let Some(ref nb) = note_bytes {
        write_at(&mut out, note_off, nb);
    }
    let mut text_patched = input.text.clone();
    if !input.relocs.is_empty() {
        let bases = SectionBases {
            text: text_off,
            rodata: rodata_off,
            data: data_off,
            bss: bss_off,
            tdata: tdata_off,
            tbss: tdata_off + align_up(input.tdata.len() as u64, tls_align),
        };
        apply_dyn_text_relocs(
            &mut text_patched,
            &input.relocs,
            &input.symbols,
            &bases,
            tls_align,
            input.tdata.len() as u64,
        )?;
    }
    write_at(&mut out, text_off, &text_patched);
    if has_tdata {
        write_at(&mut out, tdata_off, &input.tdata);
    }
    write_at(&mut out, dynamic_off, &dynamic_bytes);
    write_at(&mut out, got_off, &got_bytes);
    if has_data {
        write_at(&mut out, data_off, &input.data);
    } else if (out.len() as u64) < data_end {
        out.resize(data_end as usize, 0);
    }
    write_at(&mut out, debug_line_off, &debug_line_bytes);
    if has_rv_attr {
        write_at(&mut out, rv_attr_off, &rv_attr_bytes);
    }
    write_at(&mut out, symtab_off, &symtab_bytes);
    write_at(&mut out, strtab_off, &strtab.bytes);
    write_at(&mut out, shstrtab_off, &shstr.bytes);

    if (out.len() as u64) < shoff {
        out.resize(shoff as usize, 0);
    }
    for s in &secs {
        push_shdr(
            &mut out,
            s.name_off,
            s.sh_type,
            s.sh_flags,
            s.sh_addr,
            s.sh_offset,
            s.sh_size,
            s.sh_link,
            s.sh_info,
            s.sh_addralign,
            s.sh_entsize,
        );
    }

    Ok(out)
}
