// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Standalone CLI probe for `raisin_elf64` (RSN-Z-006) emitting 16 KiB-aligned ET_DYN PIE,
//! `.so` shared library, and `ET_REL` `.o` artifacts across x86-64, AArch64, and RISC-V 64.

use raisin_elf64::*;
use std::env;
use std::fs;
use std::path::PathBuf;

fn build_sample(arch: ElfArch, kind: ElfKind) -> Result<Vec<u8>, String> {
    let code: &[u8] = match arch {
        ElfArch::X86_64 => &[
            0xb8, 0x2a, 0x00, 0x00, 0x00, // mov eax, 42
            0x48, 0x89, 0xc7, // mov rdi, rax
            0xb8, 0xe7, 0x00, 0x00, 0x00, // mov eax, 231 (SYS_exit_group)
            0x0f, 0x05, // syscall
            0xc3, // ret
        ],
        ElfArch::AArch64 => &[
            0x5f, 0x24, 0x03, 0xd5, // bti c
            0x3f, 0x23, 0x03, 0xd5, // paciasp
            0x40, 0x05, 0x80, 0xd2, // mov x0, #42
            0xc8, 0x0b, 0x80, 0xd2, // mov x8, #94 (SYS_exit_group)
            0x01, 0x00, 0x00, 0xd4, // svc #0
            0xbf, 0x23, 0x03, 0xd5, // autiasp
            0xc0, 0x03, 0x5f, 0xd6, // ret
        ],
        ElfArch::RiscV64 => &[
            0x13, 0x05, 0xa0, 0x02, // addi a0, zero, 42
            0x93, 0x08, 0xe0, 0x05, // addi a7, zero, 94 (SYS_exit_group)
            0x73, 0x00, 0x00, 0x00, // ecall
            0x67, 0x80, 0x00, 0x00, // ret (jalr zero, 0(ra))
        ],
    };

    let mut img = ElfImageInput::new(arch, kind);
    img.text = code.to_vec();
    img.rodata = format!("raisin_elf64_{}\0", arch.name()).into_bytes();
    img.data = vec![0xA5; 12288]; // 12 KiB > 4 KiB
    img.bss_size = 65536; // 64 KiB > 4 KiB
    img.tdata = vec![0x33; 64];
    img.tbss_size = 192;
    img.tls_align = 16;
    img.data_relr_offsets = vec![0, 8, 16, 24, 4096, 8192];
    img.source_dir = "src".to_string();
    img.source_files = vec![format!("probe_{}.rsn", arch.name())];
    img.line_entries = vec![
        LineEntry { text_offset: 0, file_idx: 0, line: 12, col: 1, is_stmt: true },
        LineEntry { text_offset: 4, file_idx: 0, line: 13, col: 5, is_stmt: true },
    ];
    if kind == ElfKind::SharedObj {
        img.soname = Some(format!("libraisin_probe_{}.so.0", arch.name()));
    }
    img.symbols.push(ElfSymbol {
        name: if kind == ElfKind::PieExec { "_start".into() } else { "raisin_entry".into() },
        section: ElfSection::Text,
        offset: 0,
        size: code.len() as u64,
        bind: SymBind::Global,
        sym_type: SymType::Func,
    });
    img.symbols.push(ElfSymbol {
        name: "raisin_tls_state".into(),
        section: ElfSection::Tdata,
        offset: 0,
        size: 64,
        bind: SymBind::Global,
        sym_type: SymType::Tls,
    });
    if kind == ElfKind::RelocObj {
        img.relocs.push(ElfReloc {
            target_section: ElfSection::Text,
            offset: 0,
            kind: match arch {
                ElfArch::X86_64 => RelocKind::X86_64Plt32,
                ElfArch::AArch64 => RelocKind::AArch64Call26,
                ElfArch::RiscV64 => RelocKind::RiscVCallPlt,
            },
            symbol_name: "raisin_runtime_hook".into(),
            addend: 0,
        });
    }
    emit_elf64(&img)
}

fn main() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    let out_dir = args
        .get(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/raisin_elf64_out"));
    fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;

    for arch in [ElfArch::X86_64, ElfArch::AArch64, ElfArch::RiscV64] {
        for (kind, ext) in [
            (ElfKind::PieExec, "pie"),
            (ElfKind::SharedObj, "so"),
            (ElfKind::RelocObj, "o"),
        ] {
            let bytes = build_sample(arch, kind)?;
            let sum = inspect_elf64(&bytes)?;
            let fname = format!("probe_{}.{}", arch.name(), ext);
            let path = out_dir.join(&fname);
            fs::write(&path, &bytes).map_err(|e| format!("{}: {}", path.display(), e))?;
            println!(
                "emitted {} ({} bytes): machine={} type={} align=0x{:x} relro={} tls={} relr={}({}) dwarf5={} data={} bss={}",
                fname,
                bytes.len(),
                sum.e_machine,
                sum.e_type,
                sum.max_load_align,
                sum.has_relro,
                sum.has_tls,
                sum.has_relr,
                sum.relr_count,
                sum.has_debug_line,
                sum.data_size,
                sum.bss_size
            );
        }
    }
    Ok(())
}
