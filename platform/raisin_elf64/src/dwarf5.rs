// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! DWARF Version 5 `.debug_line` section encoder (DWARF5 Section 6.2.4).

use crate::types::{ElfArch, LineEntry};

const DW_LNCT_PATH: u64 = 1;
const DW_LNCT_DIRECTORY_INDEX: u64 = 2;
const DW_FORM_STRING: u64 = 8;
const DW_FORM_UDATA: u64 = 15;

const DW_LNS_COPY: u8 = 1;
const DW_LNS_ADVANCE_PC: u8 = 2;
const DW_LNS_ADVANCE_LINE: u8 = 3;
const DW_LNS_SET_FILE: u8 = 4;
const DW_LNS_SET_COLUMN: u8 = 5;
const DW_LNS_NEGATE_STMT: u8 = 6;

const DW_LNE_END_SEQUENCE: u8 = 1;
const DW_LNE_SET_ADDRESS: u8 = 2;

pub fn push_uleb128(out: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut byte = (val & 0x7f) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

pub fn push_sleb128(out: &mut Vec<u8>, mut val: i64) {
    loop {
        let mut byte = (val & 0x7f) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}

pub fn encode_dwarf5_debug_line(
    arch: ElfArch,
    source_dir: &str,
    source_files: &[String],
    text_vaddr: u64,
    text_len: u64,
    entries: &[LineEntry],
) -> Vec<u8> {
    let min_insn = arch.min_insn_len();
    let dir = if source_dir.is_empty() { "." } else { source_dir };
    let default_files = vec!["module.rsn".to_string()];
    let files = if source_files.is_empty() {
        &default_files[..]
    } else {
        source_files
    };

    let mut hdr = Vec::new();
    hdr.push(min_insn);
    hdr.push(1);
    hdr.push(1);
    hdr.push((-5i8) as u8);
    hdr.push(14);
    hdr.push(13);
    hdr.extend_from_slice(&[0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]);

    hdr.push(1);
    push_uleb128(&mut hdr, DW_LNCT_PATH);
    push_uleb128(&mut hdr, DW_FORM_STRING);
    push_uleb128(&mut hdr, 1);
    hdr.extend_from_slice(dir.as_bytes());
    hdr.push(0);

    hdr.push(2);
    push_uleb128(&mut hdr, DW_LNCT_PATH);
    push_uleb128(&mut hdr, DW_FORM_STRING);
    push_uleb128(&mut hdr, DW_LNCT_DIRECTORY_INDEX);
    push_uleb128(&mut hdr, DW_FORM_UDATA);
    push_uleb128(&mut hdr, files.len() as u64);
    for f in files {
        hdr.extend_from_slice(f.as_bytes());
        hdr.push(0);
        push_uleb128(&mut hdr, 0);
    }

    let mut prog = Vec::new();
    let mut sorted: Vec<LineEntry> = if entries.is_empty() {
        vec![LineEntry {
            text_offset: 0,
            file_idx: 0,
            line: 1,
            col: 1,
            is_stmt: true,
        }]
    } else {
        entries.to_vec()
    };
    sorted.sort_by_key(|e| (e.text_offset, e.line, e.col));

    let start_addr = text_vaddr.saturating_add(sorted[0].text_offset);
    prog.push(0);
    push_uleb128(&mut prog, 9);
    prog.push(DW_LNE_SET_ADDRESS);
    prog.extend_from_slice(&start_addr.to_le_bytes());

    let mut cur_addr = start_addr;
    let mut cur_line: i64 = 1;
    let mut cur_col: u32 = 0;
    let mut cur_file: u32 = u32::MAX;
    let mut cur_is_stmt = true;

    for e in &sorted {
        let target_addr = text_vaddr.saturating_add(e.text_offset);
        let file_clamped = e.file_idx.min(files.len().saturating_sub(1) as u32);
        if file_clamped != cur_file {
            prog.push(DW_LNS_SET_FILE);
            push_uleb128(&mut prog, file_clamped as u64);
            cur_file = file_clamped;
        }
        if e.col != cur_col {
            prog.push(DW_LNS_SET_COLUMN);
            push_uleb128(&mut prog, e.col as u64);
            cur_col = e.col;
        }
        if e.is_stmt != cur_is_stmt {
            prog.push(DW_LNS_NEGATE_STMT);
            cur_is_stmt = e.is_stmt;
        }
        let target_line = e.line.max(1) as i64;
        if target_line != cur_line {
            prog.push(DW_LNS_ADVANCE_LINE);
            push_sleb128(&mut prog, target_line - cur_line);
            cur_line = target_line;
        }
        if target_addr > cur_addr {
            let delta = (target_addr - cur_addr) / (min_insn as u64);
            if delta > 0 {
                prog.push(DW_LNS_ADVANCE_PC);
                push_uleb128(&mut prog, delta);
                cur_addr += delta * (min_insn as u64);
            }
        }
        prog.push(DW_LNS_COPY);
    }

    let end_addr = text_vaddr.saturating_add(text_len.max(min_insn as u64));
    if end_addr > cur_addr {
        let delta = (end_addr - cur_addr + (min_insn as u64) - 1) / (min_insn as u64);
        prog.push(DW_LNS_ADVANCE_PC);
        push_uleb128(&mut prog, delta);
    }

    prog.push(0);
    push_uleb128(&mut prog, 1);
    prog.push(DW_LNE_END_SEQUENCE);

    let unit_len = (2 + 1 + 1 + 4 + hdr.len() + prog.len()) as u32;
    let mut out = Vec::with_capacity(4 + unit_len as usize);
    out.extend_from_slice(&unit_len.to_le_bytes());
    out.extend_from_slice(&5u16.to_le_bytes());
    out.push(8);
    out.push(0);
    out.extend_from_slice(&(hdr.len() as u32).to_le_bytes());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(&prog);
    out
}
