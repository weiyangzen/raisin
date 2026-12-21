// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! In-image relocation resolver for freestanding multi-arch `ET_DYN` PIE / `.so` emission.
//! Resolves intra-module PC-relative, page-relative (ADRP/AUIPC), call, and TLS-LE relocations
//! across AArch64, RISC-V 64, and x86-64 without invoking an external linker.

use std::collections::BTreeMap;
use crate::types::*;

pub struct SectionBases {
    pub text: u64,
    pub rodata: u64,
    pub data: u64,
    pub bss: u64,
    pub tdata: u64,
    pub tbss: u64,
}

fn rd_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let s = buf.get(off..off + 4).ok_or_else(|| format!("reloc offset 0x{:x} OOB", off))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn wr_u32_le(buf: &mut [u8], off: usize, val: u32) -> Result<(), String> {
    let s = buf.get_mut(off..off + 4).ok_or_else(|| format!("reloc offset 0x{:x} OOB", off))?;
    s.copy_from_slice(&val.to_le_bytes());
    Ok(())
}

pub fn apply_dyn_text_relocs(
    text: &mut [u8],
    relocs: &[ElfReloc],
    symbols: &[ElfSymbol],
    bases: &SectionBases,
    tls_align: u64,
    tdata_len: u64,
) -> Result<(), String> {
    let mut sym_va: BTreeMap<&str, u64> = BTreeMap::new();
    sym_va.insert(".text", bases.text);
    sym_va.insert(".rodata", bases.rodata);
    sym_va.insert(".data", bases.data);
    sym_va.insert(".bss", bases.bss);
    sym_va.insert(".tdata", 0);
    sym_va.insert(".tbss", align_up(tdata_len, tls_align));

    for s in symbols {
        let va = match s.section {
            ElfSection::Undef => continue,
            ElfSection::Text => bases.text + s.offset,
            ElfSection::Rodata => bases.rodata + s.offset,
            ElfSection::Data => bases.data + s.offset,
            ElfSection::Bss => bases.bss + s.offset,
            ElfSection::Tdata => s.offset,
            ElfSection::Tbss => align_up(tdata_len, tls_align) + s.offset,
        };
        sym_va.insert(s.name.as_str(), va);
    }

    for r in relocs {
        if r.target_section != ElfSection::Text {
            continue;
        }
        let target = *sym_va
            .get(r.symbol_name.as_str())
            .ok_or_else(|| format!("unresolved ET_DYN relocation symbol '{}'", r.symbol_name))?;
        let target_eff = (target as i64).wrapping_add(r.addend) as u64;
        let off = r.offset as usize;
        let pc = bases.text + r.offset;

        match r.kind {
            RelocKind::AArch64AdrPrelPgHi21 => {
                let target_page = target_eff & !0xfffu64;
                let pc_page = pc & !0xfffu64;
                let imm21 = ((target_page as i64).wrapping_sub(pc_page as i64) >> 12) as u32;
                let immlo = (imm21 & 0x3) << 29;
                let immhi = ((imm21 >> 2) & 0x7ffff) << 5;
                let insn = rd_u32_le(text, off)? & !((0x3u32 << 29) | (0x7ffffu32 << 5));
                wr_u32_le(text, off, insn | immlo | immhi)?;
            }
            RelocKind::AArch64AddAbsLo12Nc => {
                let imm12 = (target_eff as u32) & 0xfff;
                let insn = rd_u32_le(text, off)? & !(0xfffu32 << 10);
                wr_u32_le(text, off, insn | (imm12 << 10))?;
            }
            RelocKind::AArch64Call26 | RelocKind::AArch64Jump26 => {
                let delta = (target_eff as i64).wrapping_sub(pc as i64);
                let imm26 = ((delta >> 2) as u32) & 0x03ff_ffff;
                let insn = rd_u32_le(text, off)? & 0xfc00_0000;
                wr_u32_le(text, off, insn | imm26)?;
            }
            RelocKind::AArch64TlsleAddTprelHi12 => {
                // AArch64 ELF TLS Variant I: 16-byte TCB precedes .tdata
                let tprel = target_eff + 16;
                let imm12 = ((tprel >> 12) as u32) & 0xfff;
                let insn = rd_u32_le(text, off)? & !(0xfffu32 << 10);
                wr_u32_le(text, off, insn | (imm12 << 10))?;
            }
            RelocKind::AArch64TlsleAddTprelLo12Nc => {
                let tprel = target_eff + 16;
                let imm12 = (tprel as u32) & 0xfff;
                let insn = rd_u32_le(text, off)? & !(0xfffu32 << 10);
                wr_u32_le(text, off, insn | (imm12 << 10))?;
            }
            RelocKind::RiscVPcrelHi20 => {
                let delta = (target_eff as i64).wrapping_sub(pc as i64);
                let hi20 = ((delta.wrapping_add(0x800) >> 12) as u32) & 0x000f_ffff;
                let insn = rd_u32_le(text, off)? & 0x0000_0fff;
                wr_u32_le(text, off, insn | (hi20 << 12))?;
            }
            RelocKind::RiscVPcrelLo12I => {
                // Paired immediately after the AUIPC at `off - 4`
                let auipc_pc = pc.saturating_sub(4);
                let delta = (target_eff as i64).wrapping_sub(auipc_pc as i64);
                let lo12 = (delta as u32) & 0xfff;
                let insn = rd_u32_le(text, off)? & 0x000f_ffff;
                wr_u32_le(text, off, insn | (lo12 << 20))?;
            }
            RelocKind::RiscVCall | RelocKind::RiscVCallPlt => {
                let delta = (target_eff as i64).wrapping_sub(pc as i64);
                let hi20 = ((delta.wrapping_add(0x800) >> 12) as u32) & 0x000f_ffff;
                let lo12 = (delta as u32) & 0xfff;
                let insn0 = rd_u32_le(text, off)? & 0x0000_0fff;
                wr_u32_le(text, off, insn0 | (hi20 << 12))?;
                let insn1 = rd_u32_le(text, off + 4)? & 0x000f_ffff;
                wr_u32_le(text, off + 4, insn1 | (lo12 << 20))?;
            }
            RelocKind::RiscVJal => {
                let delta = (target_eff as i64).wrapping_sub(pc as i64) as u32;
                let b20 = (delta >> 20) & 0x1;
                let b10_1 = (delta >> 1) & 0x3ff;
                let b11 = (delta >> 11) & 0x1;
                let b19_12 = (delta >> 12) & 0xff;
                let j_imm = (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12);
                let insn = rd_u32_le(text, off)? & 0x0000_0fff;
                wr_u32_le(text, off, insn | j_imm)?;
            }
            RelocKind::RiscVTprelHi20 => {
                let hi20 = (((target_eff as i64).wrapping_add(0x800) >> 12) as u32) & 0x000f_ffff;
                let insn = rd_u32_le(text, off)? & 0x0000_0fff;
                wr_u32_le(text, off, insn | (hi20 << 12))?;
            }
            RelocKind::RiscVTprelLo12I => {
                let lo12 = (target_eff as u32) & 0xfff;
                let insn = rd_u32_le(text, off)? & 0x000f_ffff;
                wr_u32_le(text, off, insn | (lo12 << 20))?;
            }
            RelocKind::X86_64Pc32 | RelocKind::X86_64Plt32 => {
                let delta = (target_eff as i64).wrapping_sub(pc as i64) as i32;
                wr_u32_le(text, off, delta as u32)?;
            }
            RelocKind::RiscVRelax | RelocKind::RiscVTprelAdd => {}
            other => {
                return Err(format!("unsupported in-image ET_DYN text relocation {:?}", other));
            }
        }
    }
    Ok(())
}
