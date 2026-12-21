// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Compact ELF64 SHT_RELR / DT_RELR relative relocation encoder and decoder.

pub fn encode_relr(addrs_in: &[u64]) -> Result<Vec<u64>, String> {
    if addrs_in.is_empty() {
        return Ok(Vec::new());
    }
    let mut addrs: Vec<u64> = addrs_in.to_vec();
    addrs.sort_unstable();
    addrs.dedup();

    for &a in &addrs {
        if (a & 1) != 0 {
            return Err(format!("RELR address 0x{:x} must be even (8-byte aligned)", a));
        }
    }

    let mut words: Vec<u64> = Vec::new();
    let mut i = 0usize;
    while i < addrs.len() {
        let base = addrs[i];
        words.push(base);
        i += 1;
        let mut cursor = base + 8;

        loop {
            let mut bitmap: u64 = 0;
            let mut consumed = 0usize;
            while i + consumed < addrs.len() {
                let a = addrs[i + consumed];
                if a < cursor {
                    return Err("RELR internal ordering invariant violated".to_string());
                }
                let diff = a - cursor;
                if diff % 8 != 0 || diff >= 63 * 8 {
                    break;
                }
                let bit = (diff / 8) as u32;
                bitmap |= 1u64 << (bit + 1);
                consumed += 1;
            }
            if bitmap == 0 {
                break;
            }
            words.push(bitmap | 1);
            i += consumed;
            cursor += 63 * 8;
        }
    }
    Ok(words)
}

pub fn decode_relr(words: &[u64]) -> Result<Vec<u64>, String> {
    let mut out = Vec::new();
    let mut cursor: Option<u64> = None;
    for &w in words {
        if (w & 1) == 0 {
            out.push(w);
            cursor = Some(w + 8);
        } else {
            let base = cursor.ok_or_else(|| "RELR bitmap word without preceding base address".to_string())?;
            let mut bits = w >> 1;
            let mut k = 0u64;
            while bits != 0 {
                if (bits & 1) != 0 {
                    out.push(base + k * 8);
                }
                bits >>= 1;
                k += 1;
            }
            cursor = Some(base + 63 * 8);
        }
    }
    Ok(out)
}

pub fn relr_words_to_bytes(words: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 8);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}
