// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! ELF64 Note (`PT_NOTE` / `SHT_NOTE`) encoder/decoder for Zroid `.note.zroid.lang`
//! provenance tags (`RAISIN_V04`, `VURO_V16_BRIDGE`, etc.) and dynamic `.bss` sizing (RSN-Z-014).

use crate::types::{
    align_up, push_u32, DEFAULT_LANG_NOTE_TAG, PAGE_ALIGN_16K, ZROID_LANG_NOTE_NAME,
    ZROID_LANG_NOTE_TYPE,
};

/// Validate a `--lang-note <TAG>` value (fail-closed on empty, NUL-containing, or non-ASCII tags).
pub fn validate_lang_note_tag(tag: &str) -> Result<(), String> {
    if tag.is_empty() {
        return Err("E_LANG_NOTE_INVALID: --lang-note tag must not be empty".to_string());
    }
    if tag.len() > 255 {
        return Err(format!(
            "E_LANG_NOTE_INVALID: --lang-note tag length {} exceeds 255 bytes",
            tag.len()
        ));
    }
    if !tag.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
        return Err(format!(
            "E_LANG_NOTE_INVALID: --lang-note tag `{}` must contain printable ASCII only",
            tag
        ));
    }
    Ok(())
}

/// Encode a standard 4-byte-aligned ELF64 `Elf64_Nhdr` note entry.
/// `name` is NUL-terminated automatically if not already ending with `\0`.
pub fn encode_elf64_note(name: &str, note_type: u32, desc: &[u8]) -> Vec<u8> {
    let mut name_bytes = name.as_bytes().to_vec();
    if name_bytes.last() != Some(&0) {
        name_bytes.push(0);
    }
    let namesz = name_bytes.len() as u32;
    let descsz = desc.len() as u32;

    let name_padded = align_up(namesz as u64, 4) as usize;
    let desc_padded = align_up(descsz as u64, 4) as usize;
    let mut out = Vec::with_capacity(12 + name_padded + desc_padded);
    push_u32(&mut out, namesz);
    push_u32(&mut out, descsz);
    push_u32(&mut out, note_type);
    out.extend_from_slice(&name_bytes);
    out.resize(12 + name_padded, 0);
    out.extend_from_slice(desc);
    out.resize(12 + name_padded + desc_padded, 0);
    out
}

/// Encode the canonical Zroid language provenance note:
/// - Section: `.note.zroid.lang` (`SHT_NOTE`, `SHF_ALLOC`) + `PT_NOTE`
/// - Owner name: `"ZROID.LANG\0"` (`namesz = 11`)
/// - Type: `0x5A524F49` (`"ZROI"`)
/// - Desc: `"<TAG>\0"` (`descsz = TAG.len() + 1`, e.g. `"RAISIN_V04\0"` or `"VURO_V16_BRIDGE\0"`)
pub fn encode_zroid_lang_note(tag: &str) -> Result<Vec<u8>, String> {
    let effective = if tag.is_empty() {
        DEFAULT_LANG_NOTE_TAG
    } else {
        tag
    };
    validate_lang_note_tag(effective)?;
    let mut desc = Vec::with_capacity(effective.len() + 1);
    desc.extend_from_slice(effective.as_bytes());
    desc.push(0);
    Ok(encode_elf64_note(
        ZROID_LANG_NOTE_NAME,
        ZROID_LANG_NOTE_TYPE,
        &desc,
    ))
}

/// Parse a slice of 4-byte-aligned ELF64 note entries and extract the Zroid language tag if present.
pub fn decode_zroid_lang_note(bytes: &[u8]) -> Result<Option<String>, String> {
    let mut cur = 0usize;
    while cur + 12 <= bytes.len() {
        let namesz = u32::from_le_bytes(bytes[cur..cur + 4].try_into().unwrap()) as usize;
        let descsz = u32::from_le_bytes(bytes[cur + 4..cur + 8].try_into().unwrap()) as usize;
        let n_type = u32::from_le_bytes(bytes[cur + 8..cur + 12].try_into().unwrap());
        let name_start = cur + 12;
        let name_padded = align_up(namesz as u64, 4) as usize;
        let desc_start = name_start
            .checked_add(name_padded)
            .ok_or_else(|| "note name offset overflow".to_string())?;
        let desc_padded = align_up(descsz as u64, 4) as usize;
        let next = desc_start
            .checked_add(desc_padded)
            .ok_or_else(|| "note desc offset overflow".to_string())?;
        if desc_start + descsz > bytes.len() || next > bytes.len() {
            return Err("truncated ELF64 note payload".to_string());
        }
        let raw_name = &bytes[name_start..name_start + namesz];
        let trimmed_name = raw_name.strip_suffix(&[0]).unwrap_or(raw_name);
        if n_type == ZROID_LANG_NOTE_TYPE && trimmed_name == ZROID_LANG_NOTE_NAME.as_bytes() {
            let raw_desc = &bytes[desc_start..desc_start + descsz];
            let trimmed_desc = raw_desc.strip_suffix(&[0]).unwrap_or(raw_desc);
            let s = std::str::from_utf8(trimmed_desc)
                .map_err(|e| format!("invalid UTF-8 in ZROID.LANG note: {}", e))?;
            return Ok(Some(s.to_string()));
        }
        cur = next;
    }
    Ok(None)
}

/// Compute a page-aligned dynamic `.bss` size with ZERO fixed 4 KiB cap.
/// Scales up automatically to cover every referenced `.bss` offset (plus 4 KiB tail headroom)
/// as well as any requested `min_bytes`, and defaults to at least `16 KiB` (`PAGE_ALIGN_16K`).
pub fn compute_dynamic_bss_size(reloc_bss_offs: &[u32], min_bytes: u64, page_align: u64) -> u64 {
    let align = page_align.max(0x1000).next_power_of_two();
    let max_ref_end = reloc_bss_offs
        .iter()
        .copied()
        .max()
        .map(|off| (off as u64).saturating_add(4096))
        .unwrap_or(0);
    let raw = max_ref_end.max(min_bytes).max(PAGE_ALIGN_16K);
    align_up(raw, align)
}
