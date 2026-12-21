// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Freestanding Linux ELF64 `ET_EXEC` writer with optional `.note.zroid.lang` (`PT_NOTE` + `SHT_NOTE`),
//! arbitrary dynamic `.bss` sizing (no 4 KiB cap), and 4 KiB / 16 KiB `PT_LOAD` alignment (RSN-Z-014).

use crate::types::*;

/// Planned virtual/file layout for a freestanding static ELF64 `ET_EXEC` image.
/// Computed first so backend callers can patch RIP-relative `.rodata` and `.bss` displacements
/// against `rodata_vaddr` and `bss_vaddr` before calling [`emit_elf64_static_exec`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StaticExecLayout {
    pub base_vaddr: u64,
    pub page_align: u64,
    pub text_file_off: u64,
    pub text_vaddr: u64,
    pub text_len: u64,
    pub text_file_end: u64,
    pub rodata_file_off: u64,
    pub rodata_vaddr: u64,
    pub rodata_aligned_len: u64,
    pub note_file_off: u64,
    pub note_vaddr: u64,
    pub note_len: u64,
    pub ro_seg_end: u64,
    pub bss_file_off: u64,
    pub bss_vaddr: u64,
    pub bss_size: u64,
}

impl StaticExecLayout {
    pub fn plan(
        text_len: usize,
        rodata_len: usize,
        note_len: usize,
        bss_size: u64,
        base_vaddr: u64,
        text_file_off: u64,
        page_align: u64,
    ) -> Result<Self, String> {
        let align = page_align.max(0x1000);
        if !align.is_power_of_two() {
            return Err(format!("StaticExecLayout: page_align 0x{:x} must be power of two", align));
        }
        if base_vaddr % align != 0 {
            return Err(format!(
                "StaticExecLayout: base_vaddr 0x{:x} not aligned to 0x{:x}",
                base_vaddr, align
            ));
        }
        if text_file_off < 64 + 4 * 56 {
            return Err(format!(
                "StaticExecLayout: text_file_off 0x{:x} too small for ELF64 header + PHDRs",
                text_file_off
            ));
        }
        let text_len_u64 = text_len as u64;
        let text_vaddr = base_vaddr + text_file_off;
        let text_file_end = text_file_off + text_len_u64;

        let rodata_file_off = align_up(text_file_end, align);
        let rodata_vaddr = base_vaddr + rodata_file_off;
        let rodata_aligned_len = if rodata_len == 0 {
            16
        } else {
            align_up(rodata_len as u64, 16)
        };

        let (note_file_off, note_vaddr, ro_seg_end) = if note_len > 0 {
            let n_off = align_up(rodata_file_off + rodata_aligned_len, 4);
            let n_va = base_vaddr + n_off;
            (n_off, n_va, n_off + note_len as u64)
        } else {
            (0, 0, rodata_file_off + rodata_aligned_len)
        };

        let bss_file_off = align_up(ro_seg_end, align);
        let bss_vaddr = base_vaddr + bss_file_off;
        let final_bss = align_up(bss_size.max(0x1000), align);

        Ok(Self {
            base_vaddr,
            page_align: align,
            text_file_off,
            text_vaddr,
            text_len: text_len_u64,
            text_file_end,
            rodata_file_off,
            rodata_vaddr,
            rodata_aligned_len,
            note_file_off,
            note_vaddr,
            note_len: note_len as u64,
            ro_seg_end,
            bss_file_off,
            bss_vaddr,
            bss_size: final_bss,
        })
    }
}

/// Emit a directly executable freestanding Linux ELF64 `ET_EXEC` binary matching `layout`.
/// When `note_bytes` is `Some(nb)` (non-empty), emits `PT_NOTE` + `.note.zroid.lang` (`SHT_NOTE`)
/// and full section headers verifiable via `readelf -n`, `readelf -S`, and `readelf -l`.
pub fn emit_elf64_static_exec(
    arch: ElfArch,
    layout: &StaticExecLayout,
    text: &[u8],
    rodata: &[u8],
    note_bytes: Option<&[u8]>,
    emit_section_headers: bool,
) -> Result<Vec<u8>, String> {
    if text.len() as u64 != layout.text_len {
        return Err(format!(
            "emit_elf64_static_exec: text len {} != planned {}",
            text.len(),
            layout.text_len
        ));
    }
    let nb = note_bytes.filter(|b| !b.is_empty());
    let has_note = nb.is_some();
    if nb.map(|b| b.len() as u64).unwrap_or(0) != layout.note_len {
        return Err("emit_elf64_static_exec: note_bytes len != planned note_len".to_string());
    }

    let mut rodata_buf = if rodata.is_empty() {
        vec![0u8; 16]
    } else {
        let mut v = rodata.to_vec();
        v.resize(layout.rodata_aligned_len as usize, 0);
        v
    };
    if rodata_buf.len() as u64 != layout.rodata_aligned_len {
        rodata_buf.resize(layout.rodata_aligned_len as usize, 0);
    }

    let ph_count: u16 = if has_note { 4 } else { 3 };
    let mut elf = vec![0u8; layout.bss_file_off as usize];

    // Copy .text, .rodata, and optional .note.zroid.lang
    let t0 = layout.text_file_off as usize;
    elf[t0..t0 + text.len()].copy_from_slice(text);
    let r0 = layout.rodata_file_off as usize;
    elf[r0..r0 + rodata_buf.len()].copy_from_slice(&rodata_buf);
    if let Some(note) = nb {
        let n0 = layout.note_file_off as usize;
        elf[n0..n0 + note.len()].copy_from_slice(note);
    }

    // Optional section headers (always enabled when `has_note` or requested)
    let (shoff, shnum, shstrndx) = if emit_section_headers || has_note {
        let mut shstr = StrTab::new();
        let sh_text_name = shstr.add(".text");
        let sh_rodata_name = shstr.add(".rodata");
        let sh_note_name = if has_note {
            shstr.add(ZROID_LANG_NOTE_SECTION)
        } else {
            0
        };
        let sh_bss_name = shstr.add(".bss");
        let sh_shstr_name = shstr.add(".shstrtab");

        let shstr_off = elf.len() as u64;
        elf.extend_from_slice(&shstr.bytes);
        let shstr_size = shstr.bytes.len() as u64;

        let aligned_shoff = align_up(elf.len() as u64, 8);
        elf.resize(aligned_shoff as usize, 0);

        let mut shdrs = Vec::with_capacity(6 * 64);
        // [0] SHT_NULL
        push_shdr(&mut shdrs, 0, SHT_NULL, 0, 0, 0, 0, 0, 0, 0, 0);
        // [1] .text
        push_shdr(
            &mut shdrs,
            sh_text_name,
            SHT_PROGBITS,
            SHF_ALLOC | SHF_EXECINSTR,
            layout.text_vaddr,
            layout.text_file_off,
            layout.text_len,
            0,
            0,
            16,
            0,
        );
        // [2] .rodata
        push_shdr(
            &mut shdrs,
            sh_rodata_name,
            SHT_PROGBITS,
            SHF_ALLOC,
            layout.rodata_vaddr,
            layout.rodata_file_off,
            layout.rodata_aligned_len,
            0,
            0,
            16,
            0,
        );
        // [3] optional .note.zroid.lang
        if has_note {
            push_shdr(
                &mut shdrs,
                sh_note_name,
                SHT_NOTE,
                SHF_ALLOC,
                layout.note_vaddr,
                layout.note_file_off,
                layout.note_len,
                0,
                0,
                4,
                0,
            );
        }
        // .bss (SHT_NOBITS, arbitrary dynamic size)
        push_shdr(
            &mut shdrs,
            sh_bss_name,
            SHT_NOBITS,
            SHF_ALLOC | SHF_WRITE,
            layout.bss_vaddr,
            layout.bss_file_off,
            layout.bss_size,
            0,
            0,
            16,
            0,
        );
        // .shstrtab
        push_shdr(
            &mut shdrs,
            sh_shstr_name,
            SHT_STRTAB,
            0,
            0,
            shstr_off,
            shstr_size,
            0,
            0,
            1,
            0,
        );

        let count: u16 = if has_note { 6 } else { 5 };
        let shstr_idx: u16 = count - 1;
        elf.extend_from_slice(&shdrs);
        (aligned_shoff, count, shstr_idx)
    } else {
        (0u64, 0u16, 0u16)
    };

    // Build Ehdr + Phdrs cleanly via raisin_elf64::types helpers
    let mut hdr = Vec::with_capacity(64 + (ph_count as usize) * 56);
    push_ehdr(
        &mut hdr,
        ET_EXEC,
        arch,
        layout.text_vaddr,
        64,
        shoff,
        ph_count,
        shnum,
        shstrndx,
    );
    // PT_LOAD #0: ELF header + .text (PF_R | PF_X)
    push_phdr(
        &mut hdr,
        PT_LOAD,
        PF_R | PF_X,
        0,
        layout.base_vaddr,
        layout.text_file_end,
        layout.text_file_end,
        layout.page_align,
    );
    // PT_LOAD #1: .rodata + optional .note.zroid.lang (PF_R)
    let ro_seg_len = layout.ro_seg_end - layout.rodata_file_off;
    push_phdr(
        &mut hdr,
        PT_LOAD,
        PF_R,
        layout.rodata_file_off,
        layout.rodata_vaddr,
        ro_seg_len,
        ro_seg_len,
        layout.page_align,
    );
    // PT_LOAD #2: .bss (PF_R | PF_W, p_filesz = 0, p_memsz = dynamic bss_size)
    push_phdr(
        &mut hdr,
        PT_LOAD,
        PF_R | PF_W,
        layout.bss_file_off,
        layout.bss_vaddr,
        0,
        layout.bss_size,
        layout.page_align,
    );
    // Optional PT_NOTE pointing directly at `.note.zroid.lang` inside PT_LOAD #1
    if has_note {
        push_phdr(
            &mut hdr,
            PT_NOTE,
            PF_R,
            layout.note_file_off,
            layout.note_vaddr,
            layout.note_len,
            layout.note_len,
            4,
        );
    }

    elf[0..hdr.len()].copy_from_slice(&hdr);
    Ok(elf)
}
