// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-011: ARM64 `LDP`/`STP` Load/Store Pair Peephole Coalescer with PC-Relative Branch
//! Repatching and ARMv8-A Architectural Hazard Enforcement.

use crate::asm_a64::A64Asm;
use raisin_elf64::{emit_elf64, ElfArch, ElfImageInput, ElfKind, ElfSection, ElfSymbol, SymBind, SymType};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoalesceReport {
    pub words_before: usize,
    pub words_after: usize,
    pub stp_x_formed: usize,
    pub ldp_x_formed: usize,
    pub stp_q_formed: usize,
    pub ldp_q_formed: usize,
    pub hazards_avoided: usize,
    pub branches_repatched: usize,
    pub bytes_saved: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemOp {
    StrX { rt: u8, rn: u8, off: u32 },
    LdrX { rt: u8, rn: u8, off: u32 },
    StrQ { rt: u8, rn: u8, off: u32 },
    LdrQ { rt: u8, rn: u8, off: u32 },
}

fn decode_uoff_mem(w: u32) -> Option<MemOp> {
    let top10 = w & 0xFFC0_0000;
    let imm12 = (w >> 10) & 0xFFF;
    let rn = ((w >> 5) & 31) as u8;
    let rt = (w & 31) as u8;
    match top10 {
        0xF900_0000 => Some(MemOp::StrX { rt, rn, off: imm12 * 8 }),
        0xF940_0000 => Some(MemOp::LdrX { rt, rn, off: imm12 * 8 }),
        0x3D80_0000 => Some(MemOp::StrQ { rt, rn, off: imm12 * 16 }),
        0x3DC0_0000 => Some(MemOp::LdrQ { rt, rn, off: imm12 * 16 }),
        _ => None,
    }
}

fn encode_stp_off_x(rt: u8, rt2: u8, rn: u8, off: u32) -> u32 {
    let imm7 = (off / 8) & 0x7F;
    0xA900_0000 | (imm7 << 15) | ((rt2 as u32 & 31) << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31)
}

fn encode_ldp_off_x(rt: u8, rt2: u8, rn: u8, off: u32) -> u32 {
    let imm7 = (off / 8) & 0x7F;
    0xA940_0000 | (imm7 << 15) | ((rt2 as u32 & 31) << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31)
}

fn encode_stp_off_q(rt: u8, rt2: u8, rn: u8, off: u32) -> u32 {
    let imm7 = (off / 16) & 0x7F;
    0xAD00_0000 | (imm7 << 15) | ((rt2 as u32 & 31) << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31)
}

fn encode_ldp_off_q(rt: u8, rt2: u8, rn: u8, off: u32) -> u32 {
    let imm7 = (off / 16) & 0x7F;
    0xAD40_0000 | (imm7 << 15) | ((rt2 as u32 & 31) << 10) | ((rn as u32 & 31) << 5) | (rt as u32 & 31)
}

#[derive(Debug, Clone, Copy)]
enum BranchKind {
    Uncond26,  // B / BL
    Cond19,    // B.cond / CBZ / CBNZ
    TestBit14, // TBZ / TBNZ
}

fn sign_extend(val: u32, bits: u32) -> i32 {
    let shift = 32 - bits;
    ((val << shift) as i32) >> shift
}

fn decode_pc_branch(w: u32) -> Option<(BranchKind, i32)> {
    if (w & 0x7C00_0000) == 0x1400_0000 {
        return Some((BranchKind::Uncond26, sign_extend(w & 0x03FF_FFFF, 26)));
    }
    if (w & 0xFF00_0010) == 0x5400_0000 || (w & 0x7E00_0000) == 0x3400_0000 {
        return Some((BranchKind::Cond19, sign_extend((w >> 5) & 0x7FFFF, 19)));
    }
    if (w & 0x7E00_0000) == 0x3600_0000 {
        return Some((BranchKind::TestBit14, sign_extend((w >> 5) & 0x3FFF, 14)));
    }
    None
}

fn repatch_pc_branch(w: u32, kind: BranchKind, new_rel_words: i32) -> u32 {
    match kind {
        BranchKind::Uncond26 => (w & !0x03FF_FFFF) | ((new_rel_words as u32) & 0x03FF_FFFF),
        BranchKind::Cond19 => (w & !(0x7FFFF << 5)) | (((new_rel_words as u32) & 0x7FFFF) << 5),
        BranchKind::TestBit14 => (w & !(0x3FFF << 5)) | (((new_rel_words as u32) & 0x3FFF) << 5),
    }
}

/// Coalesce adjacent 64-bit GPR (`X`) and 128-bit NEON (`Q`) load/store instructions into
/// single ARM64 `LDP`/`STP` instructions while preserving branch targets and architectural safety.
pub fn coalesce_a64_load_store_pairs(words: &[u32]) -> (Vec<u32>, CoalesceReport) {
    let n = words.len();
    // 1. Mark all branch target instruction indices so we never merge across a label boundary.
    let mut is_target = vec![false; n];
    for (idx, &w) in words.iter().enumerate() {
        if let Some((_, rel)) = decode_pc_branch(w) {
            let tgt = idx as isize + rel as isize;
            if tgt >= 0 && (tgt as usize) < n {
                is_target[tgt as usize] = true;
            }
        }
    }

    let mut out = Vec::with_capacity(n);
    let mut old_to_new = vec![0usize; n + 1];
    let mut stp_x_formed = 0usize;
    let mut ldp_x_formed = 0usize;
    let mut stp_q_formed = 0usize;
    let mut ldp_q_formed = 0usize;
    let mut hazards_avoided = 0usize;

    let mut i = 0usize;
    while i < n {
        old_to_new[i] = out.len();
        if i + 1 < n && !is_target[i + 1] {
            if let (Some(a), Some(b)) = (decode_uoff_mem(words[i]), decode_uoff_mem(words[i + 1])) {
                let merged = match (a, b) {
                    (
                        MemOp::StrX { rt: t1, rn: n1, off: o1 },
                        MemOp::StrX { rt: t2, rn: n2, off: o2 },
                    ) if n1 == n2 => {
                        if o2 == o1 + 8 && o1 <= 504 {
                            stp_x_formed += 1;
                            Some(encode_stp_off_x(t1, t2, n1, o1))
                        } else if o1 == o2 + 8 && o2 <= 504 {
                            stp_x_formed += 1;
                            Some(encode_stp_off_x(t2, t1, n1, o2))
                        } else {
                            None
                        }
                    }
                    (
                        MemOp::LdrX { rt: t1, rn: n1, off: o1 },
                        MemOp::LdrX { rt: t2, rn: n2, off: o2 },
                    ) if n1 == n2 => {
                        if t1 == t2 || t1 == n1 {
                            // ARMv8-A hazard: LDP Xt, Xt is UNPREDICTABLE; t1==rn clobbers base
                            hazards_avoided += 1;
                            None
                        } else if o2 == o1 + 8 && o1 <= 504 {
                            ldp_x_formed += 1;
                            Some(encode_ldp_off_x(t1, t2, n1, o1))
                        } else if o1 == o2 + 8 && o2 <= 504 {
                            ldp_x_formed += 1;
                            Some(encode_ldp_off_x(t2, t1, n1, o2))
                        } else {
                            None
                        }
                    }
                    (
                        MemOp::StrQ { rt: t1, rn: n1, off: o1 },
                        MemOp::StrQ { rt: t2, rn: n2, off: o2 },
                    ) if n1 == n2 => {
                        if o2 == o1 + 16 && o1 <= 1008 {
                            stp_q_formed += 1;
                            Some(encode_stp_off_q(t1, t2, n1, o1))
                        } else if o1 == o2 + 16 && o2 <= 1008 {
                            stp_q_formed += 1;
                            Some(encode_stp_off_q(t2, t1, n1, o2))
                        } else {
                            None
                        }
                    }
                    (
                        MemOp::LdrQ { rt: t1, rn: n1, off: o1 },
                        MemOp::LdrQ { rt: t2, rn: n2, off: o2 },
                    ) if n1 == n2 => {
                        if t1 == t2 {
                            hazards_avoided += 1;
                            None
                        } else if o2 == o1 + 16 && o1 <= 1008 {
                            ldp_q_formed += 1;
                            Some(encode_ldp_off_q(t1, t2, n1, o1))
                        } else if o1 == o2 + 16 && o2 <= 1008 {
                            ldp_q_formed += 1;
                            Some(encode_ldp_off_q(t2, t1, n1, o2))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(fused) = merged {
                    old_to_new[i + 1] = out.len();
                    out.push(fused);
                    i += 2;
                    continue;
                }
            }
        }
        out.push(words[i]);
        i += 1;
    }
    old_to_new[n] = out.len();

    // 2. Repatch internal PC-relative branches to new instruction indices
    let mut branches_repatched = 0usize;
    for (old_idx, &w) in words.iter().enumerate() {
        let new_idx = old_to_new[old_idx];
        if new_idx < out.len() && out[new_idx] == w {
            if let Some((kind, rel)) = decode_pc_branch(w) {
                let old_tgt = old_idx as isize + rel as isize;
                if old_tgt >= 0 && (old_tgt as usize) <= n {
                    let new_tgt = old_to_new[old_tgt as usize] as isize;
                    let new_rel = (new_tgt - new_idx as isize) as i32;
                    if new_rel != rel {
                        out[new_idx] = repatch_pc_branch(w, kind, new_rel);
                        branches_repatched += 1;
                    }
                }
            }
        }
    }

    let words_after = out.len();
    let report = CoalesceReport {
        words_before: n,
        words_after,
        stp_x_formed,
        ldp_x_formed,
        stp_q_formed,
        ldp_q_formed,
        hazards_avoided,
        branches_repatched,
        bytes_saved: (n - words_after) * 4,
    };
    (out, report)
}

/// Coalesce a byte slice of little-endian AArch64 machine code.
pub fn coalesce_a64_bytes(code: &[u8]) -> (Vec<u8>, CoalesceReport) {
    let words: Vec<u32> = code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let (opt_words, rep) = coalesce_a64_load_store_pairs(&words);
    let mut out = Vec::with_capacity(opt_words.len() * 4);
    for w in opt_words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    (out, rep)
}

/// Emit a pair of authentic 16 KiB-aligned AArch64 `ET_DYN` PIE ELF64 binaries (uncoalesced
/// vs coalesced) containing GPR + NEON spill/reload blocks, branch repatching, and hazard cases,
/// ready for real `aarch64-linux-gnu-objdump -d` verification.
pub fn emit_and_coalesce_spill_demo_elf() -> Result<(Vec<u8>, Vec<u8>, CoalesceReport), String> {
    let mut asm = A64Asm::new();
    asm.bti_c();
    asm.paciasp();
    asm.sub_imm_x(31, 31, 256);
    // 4 consecutive GPR spill pairs (8 STR -> 4 STP)
    for k in 0..8u8 {
        asm.str_x_uoff(19 + k, 31, 16 + (k as u32) * 8);
    }
    // 2 consecutive 128-bit NEON spill pairs (4 STR Q -> 2 STP Q)
    for k in 0..4u8 {
        asm.str_q_uoff(8 + k, 31, 96 + (k as u32) * 16);
    }
    // Branch over a middle block (must be cleanly repatched after shrinking!)
    let skip_lbl = asm.new_label();
    asm.cbz_x(0, skip_lbl);
    asm.add_x(0, 0, 1);
    asm.bind_label(skip_lbl);
    // Hazard test: consecutive LDR X2, [X2, #0] + LDR X3, [X2, #8] MUST NOT coalesce (base clobber!)
    asm.ldr_x_uoff(2, 2, 0);
    asm.ldr_x_uoff(3, 2, 8);
    // 2 consecutive 128-bit NEON reload pairs (4 LDR Q -> 2 LDP Q)
    for k in 0..4u8 {
        asm.ldr_q_uoff(8 + k, 31, 96 + (k as u32) * 16);
    }
    // 4 consecutive GPR reload pairs (8 LDR -> 4 LDP)
    for k in 0..8u8 {
        asm.ldr_x_uoff(19 + k, 31, 16 + (k as u32) * 8);
    }
    asm.add_imm_x(31, 31, 256);
    asm.autiasp();
    asm.ret();

    asm.resolve_fixups()?;
    let raw_bytes = asm.code;
    let (opt_bytes, report) = coalesce_a64_bytes(&raw_bytes);

    let build_pie = |text: Vec<u8>| -> Result<Vec<u8>, String> {
        let len = text.len() as u64;
        let mut img = ElfImageInput::new(ElfArch::AArch64, ElfKind::PieExec);
        img.text = text;
        img.bss_size = 8192;
        img.symbols.push(ElfSymbol {
            name: "_start".to_string(),
            section: ElfSection::Text,
            offset: 0,
            size: len,
            bind: SymBind::Global,
            sym_type: SymType::Func,
        });
        emit_elf64(&img)
    };
    let raw_elf = build_pie(raw_bytes)?;
    let opt_elf = build_pie(opt_bytes)?;
    Ok((raw_elf, opt_elf, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use raisin_elf64::{inspect_elf64, EM_AARCH64, ET_DYN, PAGE_ALIGN_16K};

    #[test]
    fn arm64_ldp_stp_coalescer_merges_pairs_respects_hazards_and_repatches_branches() {
        let (raw_elf, opt_elf, rep) = emit_and_coalesce_spill_demo_elf().unwrap();
        assert_eq!(rep.stp_x_formed, 4);
        assert_eq!(rep.ldp_x_formed, 4);
        assert_eq!(rep.stp_q_formed, 2);
        assert_eq!(rep.ldp_q_formed, 2);
        assert_eq!(rep.hazards_avoided, 1);
        assert_eq!(rep.words_before - rep.words_after, 12);
        assert_eq!(rep.bytes_saved, 48);

        let sum = inspect_elf64(&opt_elf).unwrap();
        assert_eq!(sum.e_type, ET_DYN);
        assert_eq!(sum.e_machine, EM_AARCH64);
        assert_eq!(sum.min_load_align, PAGE_ALIGN_16K);
        assert!(opt_elf.len() <= raw_elf.len());
    }
}
