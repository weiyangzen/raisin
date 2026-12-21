// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raisin v0.4 Multi-Architecture Ring-0 ELF64 Writer (`raisin_elf64`, closes RSN-Z-006 / R6).
//! Emits 16 KiB-aligned (`p_align = 0x4000`) `ET_DYN` PIE executables and `.so` shared libraries
//! with `DT_RELR`, `PT_GNU_RELRO`, arbitrary-size `.data`/`.bss` (>4 KiB), `PT_TLS`, and DWARF5
//! `.debug_line`, plus relocatable `ET_REL` `.o` objects across `EM_X86_64`, `EM_AARCH64`, and `EM_RISCV`.

pub mod dwarf5;
pub mod emit_dyn;
pub mod emit_exec;
pub mod emit_rel;
pub mod note;
pub mod reloc_apply;
pub mod relr;
pub mod types;

pub use dwarf5::encode_dwarf5_debug_line;
pub use emit_dyn::emit_elf64_dyn;
pub use emit_exec::{emit_elf64_static_exec, StaticExecLayout};
pub use emit_rel::emit_elf64_rel;
pub use note::{
    compute_dynamic_bss_size, decode_zroid_lang_note, encode_elf64_note, encode_zroid_lang_note,
    validate_lang_note_tag,
};
pub use relr::{decode_relr, encode_relr, relr_words_to_bytes};
pub use types::*;

/// Emit an ELF64 binary (`ET_DYN` PIE, `ET_DYN` `.so`, or `ET_REL` `.o`) from `ElfImageInput`.
pub fn emit_elf64(input: &ElfImageInput) -> Result<Vec<u8>, String> {
    match input.kind {
        ElfKind::PieExec | ElfKind::SharedObj => emit_elf64_dyn(input),
        ElfKind::RelocObj => emit_elf64_rel(input),
    }
}

fn rd_u16(b: &[u8], off: usize) -> Result<u16, String> {
    let s = b.get(off..off + 2).ok_or_else(|| "truncated u16".to_string())?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}
fn rd_u32(b: &[u8], off: usize) -> Result<u32, String> {
    let s = b.get(off..off + 4).ok_or_else(|| "truncated u32".to_string())?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}
fn rd_u64(b: &[u8], off: usize) -> Result<u64, String> {
    let s = b.get(off..off + 8).ok_or_else(|| "truncated u64".to_string())?;
    Ok(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}
fn rd_i64(b: &[u8], off: usize) -> Result<i64, String> {
    Ok(rd_u64(b, off)? as i64)
}

/// Parse and structurally verify any little-endian ELF64 image.
pub fn inspect_elf64(bytes: &[u8]) -> Result<Elf64Summary, String> {
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 || bytes[5] != 1 {
        return Err("not a valid little-endian ELF64 image".to_string());
    }
    let e_type = rd_u16(bytes, 16)?;
    let e_machine = rd_u16(bytes, 18)?;
    let e_entry = rd_u64(bytes, 24)?;
    let e_phoff = rd_u64(bytes, 32)? as usize;
    let e_shoff = rd_u64(bytes, 40)? as usize;
    let e_flags = rd_u32(bytes, 48)?;
    let e_phentsize = rd_u16(bytes, 54)? as usize;
    let e_phnum = rd_u16(bytes, 56)?;
    let e_shentsize = rd_u16(bytes, 58)? as usize;
    let e_shnum = rd_u16(bytes, 60)?;
    let e_shstrndx = rd_u16(bytes, 62)? as usize;

    let mut min_load_align = u64::MAX;
    let mut max_load_align = 0u64;
    let mut has_relro = false;
    let mut has_tls = false;
    let mut tls_memsz = 0u64;
    let mut has_relr = false;
    let mut is_pie = false;
    let mut has_pt_note = false;
    let mut lang_note: Option<String> = None;

    for i in 0..e_phnum as usize {
        let off = e_phoff + i * e_phentsize;
        let p_type = rd_u32(bytes, off)?;
        let p_offset = rd_u64(bytes, off + 8)?;
        let p_vaddr = rd_u64(bytes, off + 16)?;
        let p_filesz = rd_u64(bytes, off + 32)?;
        let p_memsz = rd_u64(bytes, off + 40)?;
        let p_align = rd_u64(bytes, off + 48)?;
        match p_type {
            PT_LOAD => {
                if p_align > 0 && (p_offset % p_align) != (p_vaddr % p_align) {
                    return Err("PT_LOAD violates p_offset % p_align == p_vaddr % p_align".to_string());
                }
                min_load_align = min_load_align.min(p_align);
                max_load_align = max_load_align.max(p_align);
            }
            PT_GNU_RELRO => has_relro = true,
            PT_TLS => {
                has_tls = true;
                tls_memsz = p_memsz;
            }
            PT_NOTE => {
                has_pt_note = true;
                let n_off = p_offset as usize;
                let n_end = n_off.saturating_add(p_filesz as usize);
                if n_end <= bytes.len() {
                    if let Ok(Some(tag)) = decode_zroid_lang_note(&bytes[n_off..n_end]) {
                        lang_note = Some(tag);
                    }
                }
            }
            PT_DYNAMIC => {
                let d_off = p_offset as usize;
                let d_end = d_off + p_filesz as usize;
                let mut c = d_off;
                while c + 16 <= d_end && c + 16 <= bytes.len() {
                    let tag = rd_i64(bytes, c)?;
                    let val = rd_u64(bytes, c + 8)?;
                    if tag == DT_NULL {
                        break;
                    }
                    if tag == DT_RELR {
                        has_relr = true;
                    }
                    if tag == DT_FLAGS_1 && (val & DF_1_PIE) != 0 {
                        is_pie = true;
                    }
                    c += 16;
                }
            }
            _ => {}
        }
    }
    if min_load_align == u64::MAX {
        min_load_align = 0;
    }

    let shstr_off = if e_shstrndx < e_shnum as usize {
        let off = e_shoff + e_shstrndx * e_shentsize;
        (rd_u64(bytes, off + 24)? as usize, rd_u64(bytes, off + 32)? as usize)
    } else {
        (0, 0)
    };
    let shstr = bytes.get(shstr_off.0..shstr_off.0 + shstr_off.1).unwrap_or(&[]);

    let mut section_names = Vec::new();
    let mut has_debug_line = false;
    let mut relr_count = 0usize;
    let mut data_size = 0u64;
    let mut bss_size = 0u64;

    for i in 0..e_shnum as usize {
        let off = e_shoff + i * e_shentsize;
        let sh_name = rd_u32(bytes, off)? as usize;
        let sh_type = rd_u32(bytes, off + 4)?;
        let sh_offset = rd_u64(bytes, off + 24)? as usize;
        let sh_size = rd_u64(bytes, off + 32)?;
        let name = if sh_name < shstr.len() {
            let tail = &shstr[sh_name..];
            let end = tail.iter().position(|&c| c == 0).unwrap_or(tail.len());
            String::from_utf8_lossy(&tail[..end]).into_owned()
        } else {
            String::new()
        };
        if name == ".debug_line" && sh_size > 16 {
            has_debug_line = true;
        }
        if name == ".data" {
            data_size = sh_size;
        }
        if name == ".bss" {
            bss_size = sh_size;
        }
        if sh_type == SHT_NOTE && lang_note.is_none() {
            let n_end = sh_offset.saturating_add(sh_size as usize);
            if n_end <= bytes.len() {
                if let Ok(Some(tag)) = decode_zroid_lang_note(&bytes[sh_offset..n_end]) {
                    lang_note = Some(tag);
                }
            }
        }
        if sh_type == SHT_RELR {
            has_relr = true;
            if sh_offset + (sh_size as usize) <= bytes.len() {
                let mut words = Vec::new();
                for chunk in bytes[sh_offset..sh_offset + sh_size as usize].chunks_exact(8) {
                    words.push(u64::from_le_bytes([
                        chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                    ]));
                }
                relr_count = decode_relr(&words)?.len();
            }
        }
        section_names.push(name);
    }

    Ok(Elf64Summary {
        e_type,
        e_machine,
        e_entry,
        e_flags,
        ph_count: e_phnum,
        sh_count: e_shnum,
        min_load_align,
        max_load_align,
        has_relro,
        has_tls,
        has_relr,
        has_debug_line,
        relr_count,
        data_size,
        bss_size,
        tls_memsz,
        is_pie,
        has_pt_note,
        lang_note,
        section_names,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relr_encode_decode_roundtrip_dense_and_sparse() {
        let mut addrs = Vec::new();
        for i in 0..140u64 {
            addrs.push(0x10000 + i * 8);
        }
        addrs.push(0x20000);
        addrs.push(0x20010);
        addrs.push(0x24000);
        let words = encode_relr(&addrs).unwrap();
        assert!(words.len() < 12, "RELR must compress 143 slots tightly, got {}", words.len());
        let decoded = decode_relr(&words).unwrap();
        assert_eq!(decoded, addrs);
    }

    #[test]
    fn emit_16k_pie_so_and_rel_across_all_three_arches() {
        let samples: &[(ElfArch, &[u8])] = &[
            (ElfArch::X86_64, &[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]),
            (ElfArch::AArch64, &[0x40, 0x05, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]),
            (ElfArch::RiscV64, &[0x13, 0x05, 0xa0, 0x02, 0x67, 0x80, 0x00, 0x00]),
        ];

        for &(arch, code) in samples {
            // 1. PIE with >4KiB .data, >16KiB .bss, TLS, RELR fixups, DWARF5
            let mut img = ElfImageInput::new(arch, ElfKind::PieExec);
            img.text = code.to_vec();
            img.rodata = b"raisin-v04-rodata\0".to_vec();
            img.data = vec![0x5a; 8192]; // > 4 KiB
            img.bss_size = 65536; // 64 KiB (> 4 KiB cap!)
            img.tdata = vec![0x11; 64];
            img.tbss_size = 128;
            img.data_relr_offsets = vec![0, 8, 16, 4096];
            img.symbols.push(ElfSymbol {
                name: "_start".to_string(),
                section: ElfSection::Text,
                offset: 0,
                size: code.len() as u64,
                bind: SymBind::Global,
                sym_type: SymType::Func,
            });
            img.symbols.push(ElfSymbol {
                name: "tls_slot".to_string(),
                section: ElfSection::Tdata,
                offset: 0,
                size: 8,
                bind: SymBind::Global,
                sym_type: SymType::Tls,
            });
            img.line_entries.push(LineEntry {
                text_offset: 0,
                file_idx: 0,
                line: 10,
                col: 1,
                is_stmt: true,
            });

            let pie = emit_elf64(&img).unwrap();
            let sum = inspect_elf64(&pie).unwrap();
            assert_eq!(sum.e_type, ET_DYN);
            assert_eq!(sum.e_machine, arch.e_machine());
            assert!(sum.is_pie);
            assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
            assert_eq!(sum.max_load_align, PAGE_ALIGN_16K);
            assert!(sum.has_relro);
            assert!(sum.has_tls);
            assert_eq!(sum.tls_memsz, 192);
            assert!(sum.has_relr);
            assert_eq!(sum.relr_count, 6); // 2 GOT + 4 .data
            assert!(sum.has_debug_line);
            assert_eq!(sum.data_size, 8192);
            assert_eq!(sum.bss_size, 65536);

            // 2. Shared library .so
            let mut so_img = img.clone();
            so_img.kind = ElfKind::SharedObj;
            so_img.soname = Some(format!("libraisin_{}.so", arch.name()));
            let so = emit_elf64(&so_img).unwrap();
            let so_sum = inspect_elf64(&so).unwrap();
            assert_eq!(so_sum.e_type, ET_DYN);
            assert!(!so_sum.is_pie);
            assert_eq!(so_sum.min_load_align, PAGE_ALIGN_16K);
            assert!(so_sum.has_relro && so_sum.has_relr && so_sum.has_debug_line);

            // 3. Relocatable ET_REL .o
            let mut rel_img = ElfImageInput::new(arch, ElfKind::RelocObj);
            rel_img.text = code.to_vec();
            rel_img.rodata = b"hello\0".to_vec();
            rel_img.data = vec![1, 2, 3, 4, 5, 6, 7, 8];
            rel_img.bss_size = 16384;
            rel_img.symbols.push(ElfSymbol {
                name: "answer".to_string(),
                section: ElfSection::Text,
                offset: 0,
                size: code.len() as u64,
                bind: SymBind::Global,
                sym_type: SymType::Func,
            });
            rel_img.relocs.push(ElfReloc {
                target_section: ElfSection::Text,
                offset: 0,
                kind: match arch {
                    ElfArch::X86_64 => RelocKind::X86_64Plt32,
                    ElfArch::AArch64 => RelocKind::AArch64Call26,
                    ElfArch::RiscV64 => RelocKind::RiscVCallPlt,
                },
                symbol_name: "ext_helper".to_string(),
                addend: 0,
            });
            let rel = emit_elf64(&rel_img).unwrap();
            let rel_sum = inspect_elf64(&rel).unwrap();
            assert_eq!(rel_sum.e_type, ET_REL);
            assert_eq!(rel_sum.e_machine, arch.e_machine());
            assert!(rel_sum.has_debug_line);
            assert_eq!(rel_sum.bss_size, 16384);
        }
    }

    #[test]
    fn zroid_lang_note_pt_note_and_dynamic_bss_roundtrip() {
        let note_r = encode_zroid_lang_note("RAISIN_V04").unwrap();
        assert_eq!(decode_zroid_lang_note(&note_r).unwrap().as_deref(), Some("RAISIN_V04"));
        let note_v = encode_zroid_lang_note("VURO_V16_BRIDGE").unwrap();
        assert_eq!(decode_zroid_lang_note(&note_v).unwrap().as_deref(), Some("VURO_V16_BRIDGE"));
        assert!(encode_zroid_lang_note("BAD\0TAG").is_err());

        // Dynamic BSS scales beyond 4 KiB without cap
        assert_eq!(compute_dynamic_bss_size(&[], 0, PAGE_ALIGN_16K), 16384);
        assert_eq!(compute_dynamic_bss_size(&[65536], 0, PAGE_ALIGN_16K), 81920);
        assert_eq!(compute_dynamic_bss_size(&[], 131072, PAGE_ALIGN_16K), 131072);

        // Static ET_EXEC with PT_NOTE + .note.zroid.lang + 64 KiB .bss
        let code = [0xB8u8, 0x3C, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x0F, 0x05];
        let layout = StaticExecLayout::plan(
            code.len(),
            16,
            note_v.len(),
            65536,
            0x40_0000,
            0x1000,
            PAGE_ALIGN_16K,
        ).unwrap();
        let elf = emit_elf64_static_exec(
            ElfArch::X86_64,
            &layout,
            &code,
            b"zroid_rodata_ok ",
            Some(&note_v),
            true,
        ).unwrap();
        let sum = inspect_elf64(&elf).unwrap();
        assert_eq!(sum.e_type, ET_EXEC);
        assert_eq!(sum.ph_count, 4);
        assert!(sum.has_pt_note);
        assert_eq!(sum.lang_note.as_deref(), Some("VURO_V16_BRIDGE"));
        assert_eq!(sum.bss_size, 65536);
        assert!(sum.section_names.iter().any(|n| n == ".note.zroid.lang"));

        // Also check ET_DYN PIE with lang_note
        let mut pie_img = ElfImageInput::new(ElfArch::X86_64, ElfKind::PieExec);
        pie_img.text = code.to_vec();
        pie_img.bss_size = 32768;
        pie_img.lang_note = Some("RAISIN_V04".to_string());
        let pie = emit_elf64(&pie_img).unwrap();
        let pie_sum = inspect_elf64(&pie).unwrap();
        assert!(pie_sum.has_pt_note);
        assert_eq!(pie_sum.lang_note.as_deref(), Some("RAISIN_V04"));
        assert!(pie_sum.section_names.iter().any(|n| n == ".note.zroid.lang"));
    }
}
