// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Multi-architecture ELF64 constants, relocation types, section/symbol IR,
//! and binary inspection summaries for EM_X86_64 (62), EM_AARCH64 (183), and EM_RISCV (243).

pub const PAGE_ALIGN_16K: u64 = 0x4000;

pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;

pub const EM_X86_64: u16 = 62;
pub const EM_AARCH64: u16 = 183;
pub const EM_RISCV: u16 = 243;

pub const EF_RISCV_RVC: u32 = 0x0001;
pub const EF_RISCV_FLOAT_ABI_DOUBLE: u32 = 0x0004;

pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_NOTE: u32 = 4;
pub const PT_PHDR: u32 = 6;

pub const ZROID_LANG_NOTE_NAME: &str = "ZROID.LANG";
pub const ZROID_LANG_NOTE_SECTION: &str = ".note.zroid.lang";
pub const ZROID_LANG_NOTE_TYPE: u32 = 0x5A52_4F49;
pub const DEFAULT_LANG_NOTE_TAG: &str = "RAISIN_V04";
pub const PT_TLS: u32 = 7;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

pub const SHT_NULL: u32 = 0;
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_HASH: u32 = 5;
pub const SHT_DYNAMIC: u32 = 6;
pub const SHT_NOTE: u32 = 7;
pub const SHT_NOBITS: u32 = 8;
pub const SHT_DYNSYM: u32 = 11;
pub const SHT_RELR: u32 = 19;
pub const SHT_RISCV_ATTRIBUTES: u32 = 0x7000_0003;

pub const SHF_WRITE: u64 = 0x1;
pub const SHF_ALLOC: u64 = 0x2;
pub const SHF_EXECINSTR: u64 = 0x4;
pub const SHF_INFO_LINK: u64 = 0x40;
pub const SHF_TLS: u64 = 0x400;

pub const STB_LOCAL: u8 = 0;
pub const STB_GLOBAL: u8 = 1;

pub const STT_NOTYPE: u8 = 0;
pub const STT_OBJECT: u8 = 1;
pub const STT_FUNC: u8 = 2;
pub const STT_SECTION: u8 = 3;
pub const STT_TLS: u8 = 6;

pub const DT_NULL: i64 = 0;
pub const DT_NEEDED: i64 = 1;
pub const DT_HASH: i64 = 4;
pub const DT_STRTAB: i64 = 5;
pub const DT_SYMTAB: i64 = 6;
pub const DT_STRSZ: i64 = 10;
pub const DT_SYMENT: i64 = 11;
pub const DT_SONAME: i64 = 14;
pub const DT_FLAGS: i64 = 30;
pub const DT_RELRSZ: i64 = 35;
pub const DT_RELR: i64 = 36;
pub const DT_RELRENT: i64 = 37;
pub const DT_FLAGS_1: i64 = 0x6fff_fffb;

pub const DF_BIND_NOW: u64 = 0x8;
pub const DF_1_NOW: u64 = 0x1;
pub const DF_1_PIE: u64 = 0x0800_0000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElfArch {
    X86_64,
    AArch64,
    RiscV64,
}

impl ElfArch {
    pub fn e_machine(self) -> u16 {
        match self {
            Self::X86_64 => EM_X86_64,
            Self::AArch64 => EM_AARCH64,
            Self::RiscV64 => EM_RISCV,
        }
    }

    pub fn e_flags(self) -> u32 {
        match self {
            Self::X86_64 | Self::AArch64 => 0,
            Self::RiscV64 => EF_RISCV_RVC | EF_RISCV_FLOAT_ABI_DOUBLE,
        }
    }

    pub fn min_insn_len(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::AArch64 => 4,
            Self::RiscV64 => 2,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::AArch64 => "aarch64",
            Self::RiscV64 => "riscv64",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElfKind {
    PieExec,
    SharedObj,
    RelocObj,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ElfSection {
    Undef,
    Text,
    Rodata,
    Data,
    Bss,
    Tdata,
    Tbss,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymBind {
    Local,
    Global,
}

impl SymBind {
    pub fn as_u8(self) -> u8 {
        match self {
            Self::Local => STB_LOCAL,
            Self::Global => STB_GLOBAL,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymType {
    NoType,
    Object,
    Func,
    Section,
    Tls,
}

impl SymType {
    pub fn as_u8(self) -> u8 {
        match self {
            Self::NoType => STT_NOTYPE,
            Self::Object => STT_OBJECT,
            Self::Func => STT_FUNC,
            Self::Section => STT_SECTION,
            Self::Tls => STT_TLS,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfSymbol {
    pub name: String,
    pub section: ElfSection,
    pub offset: u64,
    pub size: u64,
    pub bind: SymBind,
    pub sym_type: SymType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RelocKind {
    X86_64Abs64,
    X86_64Pc32,
    X86_64Plt32,
    X86_64Relative,
    X86_64Tpoff32,
    AArch64Abs64,
    AArch64AdrPrelPgHi21,
    AArch64AddAbsLo12Nc,
    AArch64Jump26,
    AArch64Call26,
    AArch64TlsleAddTprelHi12,
    AArch64TlsleAddTprelLo12Nc,
    AArch64Relative,
    RiscV64,
    RiscVRelative,
    RiscVBranch,
    RiscVJal,
    RiscVCall,
    RiscVCallPlt,
    RiscVPcrelHi20,
    RiscVPcrelLo12I,
    RiscVPcrelLo12S,
    RiscVHi20,
    RiscVLo12I,
    RiscVTprelHi20,
    RiscVTprelLo12I,
    RiscVTprelAdd,
    RiscVRelax,
}

impl RelocKind {
    pub fn r_type(self) -> u32 {
        match self {
            Self::X86_64Abs64 => 1,
            Self::X86_64Pc32 => 2,
            Self::X86_64Plt32 => 4,
            Self::X86_64Relative => 8,
            Self::X86_64Tpoff32 => 23,
            Self::AArch64Abs64 => 257,
            Self::AArch64AdrPrelPgHi21 => 275,
            Self::AArch64AddAbsLo12Nc => 277,
            Self::AArch64Jump26 => 282,
            Self::AArch64Call26 => 283,
            Self::AArch64TlsleAddTprelHi12 => 549,
            Self::AArch64TlsleAddTprelLo12Nc => 551,
            Self::AArch64Relative => 1027,
            Self::RiscV64 => 2,
            Self::RiscVRelative => 3,
            Self::RiscVBranch => 16,
            Self::RiscVJal => 17,
            Self::RiscVCall => 18,
            Self::RiscVCallPlt => 19,
            Self::RiscVPcrelHi20 => 23,
            Self::RiscVPcrelLo12I => 24,
            Self::RiscVPcrelLo12S => 25,
            Self::RiscVHi20 => 26,
            Self::RiscVLo12I => 27,
            Self::RiscVTprelHi20 => 29,
            Self::RiscVTprelLo12I => 30,
            Self::RiscVTprelAdd => 32,
            Self::RiscVRelax => 51,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfReloc {
    pub target_section: ElfSection,
    pub offset: u64,
    pub kind: RelocKind,
    pub symbol_name: String,
    pub addend: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineEntry {
    pub text_offset: u64,
    pub file_idx: u32,
    pub line: u32,
    pub col: u32,
    pub is_stmt: bool,
}

#[derive(Debug, Clone)]
pub struct ElfImageInput {
    pub arch: ElfArch,
    pub kind: ElfKind,
    pub soname: Option<String>,
    pub needed: Vec<String>,
    pub entry_offset: u64,
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
    pub data: Vec<u8>,
    pub bss_size: u64,
    pub tdata: Vec<u8>,
    pub tbss_size: u64,
    pub tls_align: u64,
    pub symbols: Vec<ElfSymbol>,
    pub relocs: Vec<ElfReloc>,
    pub data_relr_offsets: Vec<u64>,
    pub source_dir: String,
    pub source_files: Vec<String>,
    pub line_entries: Vec<LineEntry>,
    pub lang_note: Option<String>,
}

impl ElfImageInput {
    pub fn new(arch: ElfArch, kind: ElfKind) -> Self {
        Self {
            arch,
            kind,
            soname: None,
            needed: Vec::new(),
            entry_offset: 0,
            text: Vec::new(),
            rodata: Vec::new(),
            data: Vec::new(),
            bss_size: 0,
            tdata: Vec::new(),
            tbss_size: 0,
            tls_align: 16,
            symbols: Vec::new(),
            relocs: Vec::new(),
            data_relr_offsets: Vec::new(),
            source_dir: ".".to_string(),
            source_files: vec!["module.rsn".to_string()],
            line_entries: Vec::new(),
            lang_note: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Elf64Summary {
    pub e_type: u16,
    pub e_machine: u16,
    pub e_entry: u64,
    pub e_flags: u32,
    pub ph_count: u16,
    pub sh_count: u16,
    pub min_load_align: u64,
    pub max_load_align: u64,
    pub has_relro: bool,
    pub has_tls: bool,
    pub has_relr: bool,
    pub has_debug_line: bool,
    pub relr_count: usize,
    pub data_size: u64,
    pub bss_size: u64,
    pub tls_memsz: u64,
    pub is_pie: bool,
    pub has_pt_note: bool,
    pub lang_note: Option<String>,
    pub section_names: Vec<String>,
}

#[inline]
pub fn align_up(v: u64, align: u64) -> u64 {
    if align <= 1 {
        return v;
    }
    (v + align - 1) & !(align - 1)
}

#[inline]
pub fn push_u16(b: &mut Vec<u8>, v: u16) {
    b.extend_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn push_u32(b: &mut Vec<u8>, v: u32) {
    b.extend_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn push_u64(b: &mut Vec<u8>, v: u64) {
    b.extend_from_slice(&v.to_le_bytes());
}

#[inline]
pub fn push_i64(b: &mut Vec<u8>, v: i64) {
    b.extend_from_slice(&v.to_le_bytes());
}

#[allow(clippy::too_many_arguments)]
pub fn push_ehdr(
    out: &mut Vec<u8>,
    e_type: u16,
    arch: ElfArch,
    e_entry: u64,
    e_phoff: u64,
    e_shoff: u64,
    e_phnum: u16,
    e_shnum: u16,
    e_shstrndx: u16,
) {
    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    out.extend_from_slice(&[0u8; 8]);
    push_u16(out, e_type);
    push_u16(out, arch.e_machine());
    push_u32(out, 1);
    push_u64(out, e_entry);
    push_u64(out, e_phoff);
    push_u64(out, e_shoff);
    push_u32(out, arch.e_flags());
    push_u16(out, 64);
    push_u16(out, if e_phnum > 0 { 56 } else { 0 });
    push_u16(out, e_phnum);
    push_u16(out, 64);
    push_u16(out, e_shnum);
    push_u16(out, e_shstrndx);
}

#[allow(clippy::too_many_arguments)]
pub fn push_phdr(
    out: &mut Vec<u8>,
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
) {
    push_u32(out, p_type);
    push_u32(out, p_flags);
    push_u64(out, p_offset);
    push_u64(out, p_vaddr);
    push_u64(out, p_vaddr);
    push_u64(out, p_filesz);
    push_u64(out, p_memsz);
    push_u64(out, p_align);
}

#[allow(clippy::too_many_arguments)]
pub fn push_shdr(
    out: &mut Vec<u8>,
    sh_name: u32,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: u64,
    sh_entsize: u64,
) {
    push_u32(out, sh_name);
    push_u32(out, sh_type);
    push_u64(out, sh_flags);
    push_u64(out, sh_addr);
    push_u64(out, sh_offset);
    push_u64(out, sh_size);
    push_u32(out, sh_link);
    push_u32(out, sh_info);
    push_u64(out, sh_addralign);
    push_u64(out, sh_entsize);
}

pub fn push_sym(
    out: &mut Vec<u8>,
    st_name: u32,
    bind: u8,
    sym_type: u8,
    st_shndx: u16,
    st_value: u64,
    st_size: u64,
) {
    push_u32(out, st_name);
    out.push((bind << 4) | (sym_type & 0x0f));
    out.push(0);
    push_u16(out, st_shndx);
    push_u64(out, st_value);
    push_u64(out, st_size);
}

pub fn elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h: u32 = 0;
    for &b in name {
        h = (h << 4).wrapping_add(b as u32);
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

pub struct StrTab {
    pub bytes: Vec<u8>,
}

impl StrTab {
    pub fn new() -> Self {
        Self { bytes: vec![0] }
    }

    pub fn add(&mut self, s: &str) -> u32 {
        if s.is_empty() {
            return 0;
        }
        let off = self.bytes.len() as u32;
        self.bytes.extend_from_slice(s.as_bytes());
        self.bytes.push(0);
        off
    }
}

/// Encode ELF `.riscv.attributes` (`SHT_RISCV_ATTRIBUTES`) declaring RV64GC + RVV 1.0 (`v1p0`)
/// so standard `riscv64-linux-gnu-objdump -d` and `readelf -A` natively decode RVV 1.0 opcodes.
pub fn encode_riscv_attributes() -> Vec<u8> {
    const ARCH: &[u8] = b"rv64i2p0_m2p0_a2p0_f2p0_d2p0_c2p0_v1p0_zmmul1p0_zve32f1p0_zve32x1p0_zve64d1p0_zve64f1p0_zve64x1p0_zvl128b1p0_zvl32b1p0_zvl64b1p0\0";
    let file_sub_len = (1 + 4 + 1 + ARCH.len()) as u32;
    let vendor_len = (4 + 6 + file_sub_len as usize) as u32;
    let mut out = Vec::with_capacity(1 + vendor_len as usize);
    out.push(0x41); // format-version 'A'
    push_u32(&mut out, vendor_len);
    out.extend_from_slice(b"riscv\0");
    out.push(0x01); // Tag_File
    push_u32(&mut out, file_sub_len);
    out.push(0x05); // Tag_RISCV_arch
    out.extend_from_slice(ARCH);
    out
}
