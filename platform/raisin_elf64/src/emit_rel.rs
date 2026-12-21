// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Relocatable ELF64 `ET_REL` `.o` object writer for EM_X86_64, EM_AARCH64, and EM_RISCV.
//! Enforces strict ELF symbol table ordering (LOCAL section/local symbols before GLOBAL),
//! emits `.rela.text`/`.rela.data`, `.tdata`/`.tbss`, and DWARF5 `.debug_line`.

use std::collections::BTreeMap;
use crate::dwarf5::encode_dwarf5_debug_line;
use crate::note::encode_zroid_lang_note;
use crate::types::*;

struct RelSection {
    name_off: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
    bytes: Vec<u8>,
}

pub fn emit_elf64_rel(input: &ElfImageInput) -> Result<Vec<u8>, String> {
    if input.kind != ElfKind::RelocObj {
        return Err("emit_elf64_rel requires ElfKind::RelocObj".to_string());
    }
    if input.text.is_empty() {
        return Err("ELF64 ET_REL requires non-empty .text".to_string());
    }

    let has_rodata = !input.rodata.is_empty();
    let has_data = !input.data.is_empty();
    let has_bss = input.bss_size > 0;
    let has_tdata = !input.tdata.is_empty();
    let has_tbss = input.tbss_size > 0;
    let note_bytes: Option<Vec<u8>> = match input.lang_note.as_deref() {
        Some(tag) => Some(encode_zroid_lang_note(tag)?),
        None => None,
    };
    let has_note = note_bytes.is_some();
    let tls_align = input.tls_align.max(16).next_power_of_two();

    let text_relocs: Vec<&ElfReloc> = input
        .relocs
        .iter()
        .filter(|r| r.target_section == ElfSection::Text)
        .collect();
    let data_relocs: Vec<&ElfReloc> = input
        .relocs
        .iter()
        .filter(|r| r.target_section == ElfSection::Data)
        .collect();

    let mut shstr = StrTab::new();
    let mut idx = 0u16;
    let mut next_idx = || {
        idx += 1;
        idx
    };

    let sh_text = next_idx();
    let sh_rodata = if has_rodata { Some(next_idx()) } else { None };
    let sh_data = if has_data { Some(next_idx()) } else { None };
    let sh_bss = if has_bss { Some(next_idx()) } else { None };
    let sh_tdata = if has_tdata { Some(next_idx()) } else { None };
    let sh_tbss = if has_tbss { Some(next_idx()) } else { None };
    let _sh_note = if has_note { Some(next_idx()) } else { None };
    let _sh_debug_line = next_idx();
    let has_rv_attr = input.arch == ElfArch::RiscV64;
    let _sh_rv_attr = if has_rv_attr { Some(next_idx()) } else { None };
    let sh_rela_text = if !text_relocs.is_empty() { Some(next_idx()) } else { None };
    let sh_rela_data = if !data_relocs.is_empty() && has_data { Some(next_idx()) } else { None };
    let sh_symtab = next_idx();
    let sh_strtab = next_idx();
    let sh_shstrtab = next_idx();

    let sec_to_shndx = |sec: ElfSection| -> u16 {
        match sec {
            ElfSection::Undef => 0,
            ElfSection::Text => sh_text,
            ElfSection::Rodata => sh_rodata.unwrap_or(0),
            ElfSection::Data => sh_data.unwrap_or(0),
            ElfSection::Bss => sh_bss.unwrap_or(0),
            ElfSection::Tdata => sh_tdata.unwrap_or(0),
            ElfSection::Tbss => sh_tbss.unwrap_or(0),
        }
    };

    // Build .symtab and .strtab (LOCAL first, then GLOBAL)
    let mut strtab = StrTab::new();
    let mut symtab = Vec::new();
    let mut sym_indices: BTreeMap<String, u32> = BTreeMap::new();
    push_sym(&mut symtab, 0, STB_LOCAL, STT_NOTYPE, 0, 0, 0);
    let mut cur_sym: u32 = 1;

    // Section symbols (LOCAL)
    let mut push_sec_sym = |name: &str, shndx: u16| {
        push_sym(&mut symtab, 0, STB_LOCAL, STT_SECTION, shndx, 0, 0);
        sym_indices.insert(name.to_string(), cur_sym);
        cur_sym += 1;
    };
    push_sec_sym(".text", sh_text);
    if let Some(sh) = sh_rodata {
        push_sec_sym(".rodata", sh);
    }
    if let Some(sh) = sh_data {
        push_sec_sym(".data", sh);
    }
    if let Some(sh) = sh_bss {
        push_sec_sym(".bss", sh);
    }
    if let Some(sh) = sh_tdata {
        push_sec_sym(".tdata", sh);
    }
    if let Some(sh) = sh_tbss {
        push_sec_sym(".tbss", sh);
    }

    for s in input.symbols.iter().filter(|s| s.bind == SymBind::Local) {
        let off = strtab.add(&s.name);
        push_sym(
            &mut symtab,
            off,
            STB_LOCAL,
            s.sym_type.as_u8(),
            sec_to_shndx(s.section),
            s.offset,
            s.size,
        );
        sym_indices.insert(s.name.clone(), cur_sym);
        cur_sym += 1;
    }

    let first_global = cur_sym;

    for s in input.symbols.iter().filter(|s| s.bind == SymBind::Global) {
        let off = strtab.add(&s.name);
        push_sym(
            &mut symtab,
            off,
            STB_GLOBAL,
            s.sym_type.as_u8(),
            sec_to_shndx(s.section),
            s.offset,
            s.size,
        );
        sym_indices.insert(s.name.clone(), cur_sym);
        cur_sym += 1;
    }

    // Any relocation symbol not yet declared becomes an external GLOBAL SHN_UNDEF symbol
    for r in &input.relocs {
        if !sym_indices.contains_key(&r.symbol_name) {
            let off = strtab.add(&r.symbol_name);
            push_sym(&mut symtab, off, STB_GLOBAL, STT_NOTYPE, 0, 0, 0);
            sym_indices.insert(r.symbol_name.clone(), cur_sym);
            cur_sym += 1;
        }
    }

    let encode_rela = |list: &[&ElfReloc]| -> Result<Vec<u8>, String> {
        let mut out = Vec::with_capacity(list.len() * 24);
        for r in list {
            let sym_idx = *sym_indices
                .get(&r.symbol_name)
                .ok_or_else(|| format!("unresolved reloc symbol '{}'", r.symbol_name))?;
            let r_info = ((sym_idx as u64) << 32) | (r.kind.r_type() as u64);
            push_u64(&mut out, r.offset);
            push_u64(&mut out, r_info);
            push_i64(&mut out, r.addend);
        }
        Ok(out)
    };

    let rela_text_bytes = if sh_rela_text.is_some() {
        encode_rela(&text_relocs)?
    } else {
        Vec::new()
    };
    let rela_data_bytes = if sh_rela_data.is_some() {
        encode_rela(&data_relocs)?
    } else {
        Vec::new()
    };

    let debug_line = encode_dwarf5_debug_line(
        input.arch,
        &input.source_dir,
        &input.source_files,
        0,
        input.text.len() as u64,
        &input.line_entries,
    );

    let mut secs: Vec<RelSection> = Vec::new();
    secs.push(RelSection {
        name_off: 0,
        sh_type: SHT_NULL,
        sh_flags: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 0,
        sh_entsize: 0,
        bytes: Vec::new(),
    });
    secs.push(RelSection {
        name_off: shstr.add(".text"),
        sh_type: SHT_PROGBITS,
        sh_flags: SHF_ALLOC | SHF_EXECINSTR,
        sh_offset: 0,
        sh_size: input.text.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 16,
        sh_entsize: 0,
        bytes: input.text.clone(),
    });
    if has_rodata {
        secs.push(RelSection {
            name_off: shstr.add(".rodata"),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_ALLOC,
            sh_offset: 0,
            sh_size: input.rodata.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
            bytes: input.rodata.clone(),
        });
    }
    if has_data {
        secs.push(RelSection {
            name_off: shstr.add(".data"),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_offset: 0,
            sh_size: input.data.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
            bytes: input.data.clone(),
        });
    }
    if has_bss {
        secs.push(RelSection {
            name_off: shstr.add(".bss"),
            sh_type: SHT_NOBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC,
            sh_offset: 0,
            sh_size: input.bss_size,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 16,
            sh_entsize: 0,
            bytes: Vec::new(),
        });
    }
    if has_tdata {
        secs.push(RelSection {
            name_off: shstr.add(".tdata"),
            sh_type: SHT_PROGBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC | SHF_TLS,
            sh_offset: 0,
            sh_size: input.tdata.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: tls_align,
            sh_entsize: 0,
            bytes: input.tdata.clone(),
        });
    }
    if has_tbss {
        secs.push(RelSection {
            name_off: shstr.add(".tbss"),
            sh_type: SHT_NOBITS,
            sh_flags: SHF_WRITE | SHF_ALLOC | SHF_TLS,
            sh_offset: 0,
            sh_size: input.tbss_size,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: tls_align,
            sh_entsize: 0,
            bytes: Vec::new(),
        });
    }
    if let Some(nb) = note_bytes {
        secs.push(RelSection {
            name_off: shstr.add(ZROID_LANG_NOTE_SECTION),
            sh_type: SHT_NOTE,
            sh_flags: SHF_ALLOC,
            sh_offset: 0,
            sh_size: nb.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 4,
            sh_entsize: 0,
            bytes: nb,
        });
    }
    secs.push(RelSection {
        name_off: shstr.add(".debug_line"),
        sh_type: SHT_PROGBITS,
        sh_flags: 0,
        sh_offset: 0,
        sh_size: debug_line.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
        bytes: debug_line,
    });
    if has_rv_attr {
        let rv_attr = encode_riscv_attributes();
        secs.push(RelSection {
            name_off: shstr.add(".riscv.attributes"),
            sh_type: SHT_RISCV_ATTRIBUTES,
            sh_flags: 0,
            sh_offset: 0,
            sh_size: rv_attr.len() as u64,
            sh_link: 0,
            sh_info: 0,
            sh_addralign: 1,
            sh_entsize: 0,
            bytes: rv_attr,
        });
    }
    if sh_rela_text.is_some() {
        secs.push(RelSection {
            name_off: shstr.add(".rela.text"),
            sh_type: SHT_RELA,
            sh_flags: SHF_INFO_LINK,
            sh_offset: 0,
            sh_size: rela_text_bytes.len() as u64,
            sh_link: sh_symtab as u32,
            sh_info: sh_text as u32,
            sh_addralign: 8,
            sh_entsize: 24,
            bytes: rela_text_bytes,
        });
    }
    if let Some(d_sh) = sh_data {
        if sh_rela_data.is_some() {
            secs.push(RelSection {
                name_off: shstr.add(".rela.data"),
                sh_type: SHT_RELA,
                sh_flags: SHF_INFO_LINK,
                sh_offset: 0,
                sh_size: rela_data_bytes.len() as u64,
                sh_link: sh_symtab as u32,
                sh_info: d_sh as u32,
                sh_addralign: 8,
                sh_entsize: 24,
                bytes: rela_data_bytes,
            });
        }
    }
    secs.push(RelSection {
        name_off: shstr.add(".symtab"),
        sh_type: SHT_SYMTAB,
        sh_flags: 0,
        sh_offset: 0,
        sh_size: symtab.len() as u64,
        sh_link: sh_strtab as u32,
        sh_info: first_global,
        sh_addralign: 8,
        sh_entsize: 24,
        bytes: symtab,
    });
    secs.push(RelSection {
        name_off: shstr.add(".strtab"),
        sh_type: SHT_STRTAB,
        sh_flags: 0,
        sh_offset: 0,
        sh_size: strtab.bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
        bytes: strtab.bytes,
    });
    let shstr_name = shstr.add(".shstrtab");
    let shstr_len = shstr.bytes.len() as u64;
    secs.push(RelSection {
        name_off: shstr_name,
        sh_type: SHT_STRTAB,
        sh_flags: 0,
        sh_offset: 0,
        sh_size: shstr_len,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
        bytes: shstr.bytes,
    });

    // Layout offsets starting immediately after the 64-byte ELF header
    let mut cursor: u64 = 64;
    for s in secs.iter_mut().skip(1) {
        if s.sh_type == SHT_NOBITS {
            s.sh_offset = cursor;
        } else {
            cursor = align_up(cursor, s.sh_addralign.max(1));
            s.sh_offset = cursor;
            cursor += s.bytes.len() as u64;
        }
    }
    let shoff = align_up(cursor, 8);

    let mut out = Vec::with_capacity((shoff + (secs.len() as u64) * 64) as usize);
    push_ehdr(
        &mut out,
        ET_REL,
        input.arch,
        0,
        0,
        shoff,
        0,
        secs.len() as u16,
        sh_shstrtab,
    );
    for s in secs.iter().skip(1) {
        if s.sh_type != SHT_NOBITS {
            if (out.len() as u64) < s.sh_offset {
                out.resize(s.sh_offset as usize, 0);
            }
            out.extend_from_slice(&s.bytes);
        }
    }
    if (out.len() as u64) < shoff {
        out.resize(shoff as usize, 0);
    }
    for s in &secs {
        push_shdr(
            &mut out,
            s.name_off,
            s.sh_type,
            s.sh_flags,
            0,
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
