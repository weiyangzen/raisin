// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Direct Ring-0 x86-64 + SSE4.2 + AVX2 (VEX) + AVX-512 (EVEX) Machine-Code Assembler.
//! Zero external assembler (`as`/`nasm`); emits verified exact instruction byte streams directly.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Reg {
    Rax = 0, Rcx = 1, Rdx = 2, Rbx = 3,
    Rsp = 4, Rbp = 5, Rsi = 6, Rdi = 7,
    R8 = 8, R9 = 9, R10 = 10, R11 = 11,
    R12 = 12, R13 = 13, R14 = 14, R15 = 15,
}

impl Reg {
    #[inline] pub fn lo(self) -> u8 { (self as u8) & 7 }
    #[inline] pub fn hi(self) -> u8 { ((self as u8) >> 3) & 1 }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cond {
    O = 0x0, No = 0x1,
    E = 0x4, Ne = 0x5,
    L = 0xC, Le = 0xE, G = 0xF, Ge = 0xD,
    B = 0x2, Be = 0x6, A = 0x7, Ae = 0x3,
    P = 0xA, Np = 0xB,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuTarget {
    Scalar,
    Avx2,
    Avx512,
}

/// v0.9 (#7): Orthogonal x86-64 ISA feature gates decoupling SHA-NI, PCLMUL, VPCLMUL, CRC32C,
/// AVX2, and AVX-512 so Skylake-SP (`avx512` without `sha_ni`) never SIGILLs and EPYC Zen 2/3
/// (`avx2 + sha_ni`) unlocks full hardware SHA-NI + AVX2 ChaCha20/AEAD.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CpuFeatures {
    pub avx2: bool,
    pub avx512: bool,
    pub sha_ni: bool,
    pub pclmul: bool,
    pub vpclmul: bool,
    pub crc32: bool,
    /// Wave-23 (#7): Hardware AES-NI (`CPUID.1:ECX[25]`).
    pub aes: bool,
    /// Wave-23 (#7): Hardware 512-bit 4-block VAES (`CPUID.7.0:ECX[9]` + AVX-512 + AES-NI).
    pub vaes: bool,
    /// v0.11 (#7): Portable multi-version runtime dispatch via CPUID+XGETBV (`.bss[16]`).
    /// Keeps unguarded code baseline x86-64 SSE2 while allowing explicit SIMD YMM/ZMM inside runtime-guarded kernels.
    pub dispatch: bool,
}

impl CpuFeatures {
    pub const fn from_target(cpu: CpuTarget) -> Self {
        match cpu {
            CpuTarget::Scalar => Self {
                avx2: false,
                avx512: false,
                sha_ni: false,
                pclmul: false,
                vpclmul: false,
                crc32: false,
                aes: false,
                vaes: false,
                dispatch: false,
            },
            CpuTarget::Avx2 => Self {
                avx2: true,
                avx512: false,
                sha_ni: false,
                pclmul: true,
                vpclmul: false,
                crc32: true,
                aes: true,
                vaes: false,
                dispatch: false,
            },
            CpuTarget::Avx512 => Self {
                avx2: true,
                avx512: true,
                sha_ni: true,
                pclmul: true,
                vpclmul: true,
                crc32: true,
                aes: true,
                vaes: true,
                dispatch: false,
            },
        }
    }

    /// v0.11 (#7): Single portable ELF binary dispatching Scalar / AVX2 / AVX-512 via runtime `CPUID`+`XGETBV`.
    pub const fn dispatch() -> Self {
        Self {
            avx2: false,
            avx512: false,
            sha_ni: false,
            pclmul: false,
            vpclmul: false,
            crc32: false,
            aes: false,
            vaes: false,
            dispatch: true,
        }
    }

    pub const fn effective_target(self) -> CpuTarget {
        if self.avx512 {
            CpuTarget::Avx512
        } else if self.avx2 {
            CpuTarget::Avx2
        } else {
            CpuTarget::Scalar
        }
    }

    pub const fn bits(self) -> u32 {
        (self.avx2 as u32)
            | ((self.avx512 as u32) << 1)
            | ((self.sha_ni as u32) << 2)
            | ((self.pclmul as u32) << 3)
            | ((self.vpclmul as u32) << 4)
            | ((self.crc32 as u32) << 5)
            | ((self.dispatch as u32) << 6)
            | ((self.aes as u32) << 9)
            | ((self.vaes as u32) << 10)
    }

    /// 11-bit hardware ISA mask returned by `cpu::runtime_caps()` (bits 0..5, 9=AES-NI, 10=VAES).
    pub const fn hw_bits(self) -> u64 {
        ((self.bits() & 0x3F) as u64)
            | ((self.aes as u64) << 9)
            | ((self.vaes as u64) << 10)
    }

    pub fn apply_spec(&mut self, spec: &str) -> Result<(), String> {
        for raw in spec.split(',') {
            let tok = raw.trim();
            if tok.is_empty() { continue; }
            let (enable, name) = if let Some(rest) = tok.strip_prefix('+') {
                (true, rest)
            } else if let Some(rest) = tok.strip_prefix('-') {
                (false, rest)
            } else {
                return Err(format!("invalid --cpu-features token `{}` (expected +feat or -feat)", tok));
            };
            match name {
                "sha" | "sha_ni" | "shani" => self.sha_ni = enable,
                "avx2" => {
                    self.avx2 = enable;
                    if !enable {
                        self.avx512 = false;
                        self.vpclmul = false;
                        self.vaes = false;
                    }
                }
                "avx512" | "avx512f" => {
                    self.avx512 = enable;
                    if enable {
                        self.avx2 = true;
                        self.crc32 = true;
                    } else {
                        self.vpclmul = false;
                        self.vaes = false;
                    }
                }
                "pclmul" | "pclmulqdq" => {
                    self.pclmul = enable;
                    // v0.10 (A10): Disabling `pclmul` must also disable `vpclmul` (which shares PCLMULQDQ tails).
                    if !enable {
                        self.vpclmul = false;
                    }
                }
                "vpclmul" | "vpclmulqdq" => {
                    self.vpclmul = enable;
                    if enable {
                        self.pclmul = true;
                    }
                }
                "aes" | "aesni" | "aes_ni" => {
                    self.aes = enable;
                    if !enable {
                        self.vaes = false;
                    }
                }
                "vaes" => {
                    self.vaes = enable;
                    if enable {
                        self.aes = true;
                        self.avx512 = true;
                        self.avx2 = true;
                    }
                }
                "crc32" | "sse4_2" | "sse4.2" => self.crc32 = enable,
                _ => {
                    return Err(format!(
                        "unknown CPU feature `{}` (expected sha|avx2|avx512|pclmul|vpclmul|crc32|aes|vaes)",
                        name
                    ));
                }
            }
        }
        Ok(())
    }

    /// Unified host `/proc/cpuinfo` feature detection using exact `.split_whitespace()` token matching.
    pub fn detect_host() -> (CpuTarget, Self) {
        if let Ok(info) = std::fs::read_to_string("/proc/cpuinfo") {
            let mut has_avx2 = false;
            let mut has_avx512f = false;
            let mut has_avx512bw = false;
            let mut has_avx512vl = false;
            let mut has_bmi2 = false;
            let mut has_sha = false;
            let mut has_pclmul = false;
            let mut has_vpclmul = false;
            let mut has_sse42 = false;
            let mut has_aes = false;
            let mut has_vaes = false;
            for line in info.lines() {
                if let Some(rest) = line.strip_prefix("flags") {
                    if let Some((_, rhs)) = rest.split_once(':') {
                        for flag in rhs.split_whitespace() {
                            match flag {
                                "avx2" => has_avx2 = true,
                                "avx512f" => has_avx512f = true,
                                "avx512bw" => has_avx512bw = true,
                                "avx512vl" => has_avx512vl = true,
                                "bmi2" => has_bmi2 = true,
                                "sha_ni" => has_sha = true,
                                "pclmulqdq" => has_pclmul = true,
                                "vpclmulqdq" => has_vpclmul = true,
                                "sse4_2" => has_sse42 = true,
                                "aes" => has_aes = true,
                                "vaes" => has_vaes = true,
                                _ => {}
                            }
                        }
                        break;
                    }
                }
            }
            let avx512 = has_avx512f && has_avx512bw && has_avx512vl && has_bmi2;
            let feats = Self {
                avx2: has_avx2 || avx512,
                avx512,
                sha_ni: has_sha,
                pclmul: has_pclmul,
                vpclmul: avx512 && has_vpclmul,
                crc32: has_sse42,
                aes: has_aes,
                vaes: avx512 && has_aes && has_vaes,
                dispatch: false,
            };
            return (feats.effective_target(), feats);
        }
        let f = Self::from_target(CpuTarget::Avx2);
        (CpuTarget::Avx2, f)
    }

    pub fn format_summary(self) -> String {
        if self.dispatch {
            format!(
                "dispatch=1 avx512={} avx2={} sha={} vpclmul={} pclmul={} crc32={} aes={} vaes={}",
                self.avx512 as u8, self.avx2 as u8, self.sha_ni as u8,
                self.vpclmul as u8, self.pclmul as u8, self.crc32 as u8,
                self.aes as u8, self.vaes as u8
            )
        } else {
            format!(
                "avx512={} avx2={} sha={} vpclmul={} pclmul={} crc32={} aes={} vaes={}",
                self.avx512 as u8, self.avx2 as u8, self.sha_ni as u8,
                self.vpclmul as u8, self.pclmul as u8, self.crc32 as u8,
                self.aes as u8, self.vaes as u8
            )
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FixupKind {
    Jmp,
    Jcc(Cond),
    Call,
}

#[derive(Debug, Clone)]
struct Fixup {
    /// Start byte index of the jump/call instruction (including opcode bytes)
    insn_pos: usize,
    /// Byte index of the 4-byte rel32 displacement field
    pos: usize,
    label: usize,
    kind: FixupKind,
}

#[derive(Debug, Default)]
pub struct X86Asm {
    pub code: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
    /// Byte offsets where a 16-byte alignment padding should be enforced AFTER short-branch relaxation
    align16_anchors: Vec<usize>,
    pub reloc_calls: Vec<(usize, String)>,
    /// RIP-relative disp32 locations referencing `.rodata` blob `rodata_id`
    pub reloc_rodata: Vec<(usize, u32)>,
    /// RIP-relative disp32 locations referencing `.bss` byte offset (`0` = argc, `8` = argv)
    pub reloc_bss: Vec<(usize, u32)>,
    dup_label_err: Option<String>,
}

impl X86Asm {
    pub fn new() -> Self {
        Self {
            code: Vec::with_capacity(4096),
            labels: Vec::new(),
            fixups: Vec::new(),
            align16_anchors: Vec::new(),
            reloc_calls: Vec::new(),
            reloc_rodata: Vec::new(),
            reloc_bss: Vec::new(),
            dup_label_err: None,
        }
    }

    pub fn new_label(&mut self) -> usize {
        let id = self.labels.len();
        self.labels.push(None);
        id
    }

    pub fn bind_label(&mut self, id: usize) {
        if self.labels[id].is_some() && self.dup_label_err.is_none() {
            self.dup_label_err = Some(format!("F03: label {} bound more than once", id));
        }
        self.labels[id] = Some(self.code.len());
    }

    /// Emit multi-byte optimal x86-64 NOP padding (`n` bytes)
    fn emit_nops_into(buf: &mut Vec<u8>, mut n: usize) {
        while n > 0 {
            let chunk: &[u8] = match n {
                1 => &[0x90],
                2 => &[0x66, 0x90],
                3 => &[0x0F, 0x1F, 0x00],
                4 => &[0x0F, 0x1F, 0x40, 0x00],
                5 => &[0x0F, 0x1F, 0x44, 0x00, 0x00],
                6 => &[0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00],
                7 => &[0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00],
                8 => &[0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
                _ => &[0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
            };
            buf.extend_from_slice(chunk);
            n -= chunk.len();
        }
    }

    pub fn align16(&mut self) {
        let rem = self.code.len() & 15;
        if rem != 0 {
            Self::emit_nops_into(&mut self.code, 16 - rem);
        }
    }

    /// Record a deferred 16-byte alignment anchor enforced cleanly AFTER short-branch relaxation!
    pub fn align16_anchor(&mut self) {
        let pos = self.code.len();
        if self.align16_anchors.last().copied() != Some(pos) {
            self.align16_anchors.push(pos);
        }
    }

    pub fn finalize(&mut self) -> Result<(), String> {
        if let Some(err) = &self.dup_label_err {
            return Err(err.clone());
        }
        for fx in &self.fixups {
            let target = self.labels[fx.label].ok_or_else(|| format!("unbound label {}", fx.label))?;
            let rel = (target as isize) - ((fx.pos + 4) as isize);
            let bytes = (rel as i32).to_le_bytes();
            self.code[fx.pos..fx.pos + 4].copy_from_slice(&bytes);
        }
        Ok(())
    }

    /// Exact iterative short-branch relaxation (`E9 rel32` -> `EB rel8`, `0F 8x rel32` -> `7x rel8`)
    /// with post-relaxation 16-byte alignment anchors (multi-byte x86 NOPs).
    /// Updates all bound label offsets, `reloc_calls`, `reloc_rodata`, and `reloc_bss` cleanly and
    /// returns the final byte offset of every label.
    pub fn finalize_relaxed(&mut self) -> Result<Vec<usize>, String> {
        if let Some(err) = &self.dup_label_err {
            return Err(err.clone());
        }
        for fx in &self.fixups {
            if self.labels[fx.label].is_none() {
                return Err(format!("unbound label {}", fx.label));
            }
        }
        let n_fx = self.fixups.len();
        let n_anc = self.align16_anchors.len();
        if n_fx == 0 && n_anc == 0 {
            return Ok(self.labels.iter().map(|o| o.unwrap_or(0)).collect());
        }

        let mut is_short = vec![false; n_fx];
        let mut anc_pad = vec![0usize; n_anc];

        // v0.10 (P-01): O(K * (F + A)) prefix-sum branch relaxation (replacing O(K * F * (F + A)) linear scan!).
        // Both `fixups` (by `insn_pos`) and `align16_anchors` are emitted strictly monotonically.
        debug_assert!(self.fixups.windows(2).all(|w| w[0].insn_pos <= w[1].insn_pos));
        debug_assert!(self.align16_anchors.windows(2).all(|w| w[0] <= w[1]));

        let fx_positions: Vec<usize> = self.fixups.iter().map(|f| f.insn_pos).collect();
        let anc_positions: &[usize] = &self.align16_anchors;

        // Precompute exact rank indices once via O(log N) binary search so every lookup is O(1)!
        let fx_self_ranks: Vec<(usize, usize)> = self.fixups.iter().enumerate().map(|(i, fx)| {
            // `fx.insn_pos` is monotonically non-decreasing; find first fixup with insn_pos == fx.insn_pos (< orig)
            let fr = if i > 0 && fx_positions[i - 1] == fx.insn_pos {
                fx_positions.partition_point(|&p| p < fx.insn_pos)
            } else {
                i
            };
            let ar = anc_positions.partition_point(|&ap| ap <= fx.insn_pos);
            (fr, ar)
        }).collect();
        let lbl_ranks: Vec<(usize, usize, usize)> = self.labels.iter().map(|opt| {
            if let Some(orig) = *opt {
                (
                    orig,
                    fx_positions.partition_point(|&p| p < orig),
                    anc_positions.partition_point(|&ap| ap <= orig),
                )
            } else {
                (0, 0, 0)
            }
        }).collect();

        let mut prefix_shrink = vec![0usize; n_fx + 1];
        let mut prefix_pad = vec![0usize; n_anc + 1];

        let rebuild_prefix = |is_short: &[bool], anc_pad: &mut [usize], prefix_shrink: &mut [usize], prefix_pad: &mut [usize], fixups: &[Fixup], anchors: &[usize]| {
            prefix_shrink[0] = 0;
            for i in 0..fixups.len() {
                let s = if is_short[i] {
                    if fixups[i].kind == FixupKind::Jmp { 3 } else { 4 }
                } else {
                    0
                };
                prefix_shrink[i + 1] = prefix_shrink[i] + s;
            }
            prefix_pad[0] = 0;
            let mut fx_ptr = 0usize;
            for ai in 0..anchors.len() {
                let ap = anchors[ai];
                while fx_ptr < fixups.len() && fixups[fx_ptr].insn_pos < ap {
                    fx_ptr += 1;
                }
                let pos_before = ap + prefix_pad[ai] - prefix_shrink[fx_ptr];
                let rem = pos_before & 15;
                let pad = if rem == 0 { 0 } else { 16 - rem };
                anc_pad[ai] = pad;
                prefix_pad[ai + 1] = prefix_pad[ai] + pad;
            }
        };

        rebuild_prefix(&is_short, &mut anc_pad, &mut prefix_shrink, &mut prefix_pad, &self.fixups, &self.align16_anchors);

        // Relax short branches conservatively (requiring margin <= 108 when anchors exist so anchor shifts never overflow rel8!)
        let max_short: isize = if n_anc == 0 { 127 } else { 108 };
        let min_short: isize = if n_anc == 0 { -128 } else { -108 };
        for _ in 0..8 {
            let mut changed = false;
            for i in 0..n_fx {
                if is_short[i] || self.fixups[i].kind == FixupKind::Call {
                    continue;
                }
                let (ifr, iar) = fx_self_ranks[i];
                let insn_cur = self.fixups[i].insn_pos + prefix_pad[iar] - prefix_shrink[ifr];
                let (torig, tfr, tar) = lbl_ranks[self.fixups[i].label];
                let tgt_cur = torig + prefix_pad[tar] - prefix_shrink[tfr];
                let old_len = if self.fixups[i].kind == FixupKind::Jmp { 5isize } else { 6isize };
                let rel_after = if tgt_cur >= insn_cur + old_len as usize {
                    (tgt_cur as isize) - (insn_cur as isize + old_len)
                } else {
                    (tgt_cur as isize) - (insn_cur as isize + 2)
                };
                if (min_short..=max_short).contains(&rel_after) {
                    is_short[i] = true;
                    changed = true;
                }
            }
            rebuild_prefix(&is_short, &mut anc_pad, &mut prefix_shrink, &mut prefix_pad, &self.fixups, &self.align16_anchors);
            if !changed {
                break;
            }
        }
        // Final safety verify: un-relax any short branch that landed outside [-128, 127] due to an alignment pad!
        loop {
            let mut unrelaxed = false;
            for i in 0..n_fx {
                if !is_short[i] { continue; }
                let (ifr, iar) = fx_self_ranks[i];
                let insn_cur = self.fixups[i].insn_pos + prefix_pad[iar] - prefix_shrink[ifr];
                let (torig, tfr, tar) = lbl_ranks[self.fixups[i].label];
                let tgt_cur = torig + prefix_pad[tar] - prefix_shrink[tfr];
                let rel = (tgt_cur as isize) - (insn_cur as isize + 2);
                if !(-128..=127).contains(&rel) {
                    is_short[i] = false;
                    unrelaxed = true;
                }
            }
            if !unrelaxed { break; }
            rebuild_prefix(&is_short, &mut anc_pad, &mut prefix_shrink, &mut prefix_pad, &self.fixups, &self.align16_anchors);
        }

        let map_pos_fast = |orig: usize| -> usize {
            let fr = fx_positions.partition_point(|&p| p < orig);
            let ar = anc_positions.partition_point(|&ap| ap <= orig);
            orig + prefix_pad[ar] - prefix_shrink[fr]
        };

        let cur_labels: Vec<usize> = self
            .labels
            .iter()
            .enumerate()
            .map(|(li, opt)| {
                if opt.is_some() {
                    let (orig, fr, ar) = lbl_ranks[li];
                    orig + prefix_pad[ar] - prefix_shrink[fr]
                } else {
                    0
                }
            })
            .collect();

        // Merge fixups and align16 anchors in sorted original byte order and rebuild `code` linearly
        let mut new_code = Vec::with_capacity(self.code.len() + n_anc * 16);
        let mut cursor = 0usize;
        let mut fi = 0usize;
        let mut ai = 0usize;
        while fi < n_fx || ai < n_anc {
            let next_f = if fi < n_fx { self.fixups[fi].insn_pos } else { usize::MAX };
            let next_a = if ai < n_anc { self.align16_anchors[ai] } else { usize::MAX };
            if next_a <= next_f {
                new_code.extend_from_slice(&self.code[cursor..next_a]);
                Self::emit_nops_into(&mut new_code, anc_pad[ai]);
                cursor = next_a;
                ai += 1;
            } else {
                let fx = &self.fixups[fi];
                new_code.extend_from_slice(&self.code[cursor..fx.insn_pos]);
                let insn_new_pos = new_code.len();
                let tgt = cur_labels[fx.label];
                if is_short[fi] {
                    let rel = (tgt as isize) - ((insn_new_pos + 2) as isize);
                    debug_assert!((-128..=127).contains(&rel));
                    match fx.kind {
                        FixupKind::Jmp => {
                            new_code.push(0xEB);
                            new_code.push(rel as i8 as u8);
                            cursor = fx.insn_pos + 5;
                        }
                        FixupKind::Jcc(cond) => {
                            new_code.push(0x70 | (cond as u8));
                            new_code.push(rel as i8 as u8);
                            cursor = fx.insn_pos + 6;
                        }
                        FixupKind::Call => unreachable!(),
                    }
                } else {
                    let orig_end = fx.pos + 4;
                    new_code.extend_from_slice(&self.code[fx.insn_pos..fx.pos]);
                    let disp_new_pos = new_code.len();
                    let rel = (tgt as isize) - ((disp_new_pos + 4) as isize);
                    new_code.extend_from_slice(&(rel as i32).to_le_bytes());
                    cursor = orig_end;
                }
                fi += 1;
            }
        }
        new_code.extend_from_slice(&self.code[cursor..]);

        for (p, _) in &mut self.reloc_calls {
            *p = map_pos_fast(*p);
        }
        for (p, _) in &mut self.reloc_rodata {
            *p = map_pos_fast(*p);
        }
        for (p, _) in &mut self.reloc_bss {
            *p = map_pos_fast(*p);
        }
        for (li, opt) in self.labels.iter_mut().enumerate() {
            if opt.is_some() {
                *opt = Some(cur_labels[li]);
            }
        }
        self.code = new_code;
        self.fixups.clear();
        self.align16_anchors.clear();
        Ok(cur_labels)
    }

    #[inline] fn emit(&mut self, b: u8) { self.code.push(b); }
    #[inline] fn emit_u32(&mut self, v: u32) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn emit_i32(&mut self, v: i32) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn emit_u64(&mut self, v: u64) { self.code.extend_from_slice(&v.to_le_bytes()); }
    #[inline] fn rex(&mut self, w: bool, r: u8, x: u8, b: u8) {
        let byte = 0x40 | ((w as u8) << 3) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1);
        if w || byte != 0x40 { self.emit(byte); }
    }
    #[inline] fn rex_force(&mut self, w: bool, r: u8, x: u8, b: u8) {
        self.emit(0x40 | ((w as u8) << 3) | ((r & 1) << 2) | ((x & 1) << 1) | (b & 1));
    }

    /// Encode ModR/M + optional SIB + disp for `[base + disp]`
    fn emit_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32) {
        let b = base.lo();
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | b);
            if b == 4 { self.emit(0x24); } // SIB for RSP/R12
        } else if (-128..=127).contains(&disp) {
            self.emit(0x40 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit(disp as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit_i32(disp);
        }
    }

    /// Encode ModR/M + SIB for `[base + idx*scale + disp]` (scale in {1, 2, 4, 8}; idx != RSP)
    fn emit_mem_sib(&mut self, reg_field: u8, base: Reg, idx: Reg, scale: u8, disp: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let ss = match scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 0 };
        let b = base.lo();
        let x = idx.lo();
        let sib = (ss << 6) | (x << 3) | b;
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | 4);
            self.emit(sib);
        } else if (-128..=127).contains(&disp) {
            self.emit(0x40 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit(disp as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit_i32(disp);
        }
    }

    // ---- Core x86-64 GPR Instructions ----

    pub fn push(&mut self, r: Reg) {
        if r.hi() != 0 { self.emit(0x41); }
        self.emit(0x50 + r.lo());
    }
    pub fn pop(&mut self, r: Reg) {
        if r.hi() != 0 { self.emit(0x41); }
        self.emit(0x58 + r.lo());
    }
    pub fn ret(&mut self) { self.emit(0xC3); }
    pub fn ud2(&mut self) { self.emit(0x0F); self.emit(0x0B); }
    pub fn syscall(&mut self) { self.emit(0x0F); self.emit(0x05); }

    pub fn mov_rr(&mut self, dst: Reg, src: Reg) {
        if dst == src { return; }
        self.rex(true, src.hi(), 0, dst.hi());
        self.emit(0x89);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn mov_ri64(&mut self, dst: Reg, imm: u64) {
        if imm == 0 {
            self.xor_rr32(dst, dst);
            return;
        }
        if imm <= u32::MAX as u64 {
            if dst.hi() != 0 { self.emit(0x41); }
            self.emit(0xB8 + dst.lo());
            self.emit_u32(imm as u32);
            return;
        }
        self.rex(true, 0, 0, dst.hi());
        self.emit(0xB8 + dst.lo());
        self.emit_u64(imm);
    }

    pub fn xor_rr32(&mut self, dst: Reg, src: Reg) {
        if dst.hi() != 0 || src.hi() != 0 { self.rex(false, src.hi(), 0, dst.hi()); }
        self.emit(0x31);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn mov_load64(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x8B);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    pub fn mov_store64(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(true, src.hi(), 0, base.hi());
        self.emit(0x89);
        self.emit_mem_disp(src.lo(), base, disp);
    }
    /// `mov dst32, dword ptr [base + disp]` (zero-extends 32-bit word to 64-bit `dst`)
    pub fn mov_load32(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(false, dst.hi(), 0, base.hi());
        self.emit(0x8B);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    /// `mov dword ptr [base + disp], src32`
    pub fn mov_store32(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex(false, src.hi(), 0, base.hi());
        self.emit(0x89);
        self.emit_mem_disp(src.lo(), base, disp);
    }
    /// `movzx dst32, word ptr [base + disp]` (zero-extends 16-bit word to 64-bit `dst`)
    pub fn movzx_load16_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(false, dst.hi(), 0, base.hi());
        self.emit(0x0F);
        self.emit(0xB7);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    /// `mov word ptr [base + disp], src16` (`0x66` operand-size prefix strictly BEFORE optional `REX`)
    pub fn mov_store16_disp(&mut self, base: Reg, disp: i32, src: Reg) {
        self.emit(0x66);
        self.rex(false, src.hi(), 0, base.hi());
        self.emit(0x89);
        self.emit_mem_disp(src.lo(), base, disp);
    }
    pub fn lea_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x8D);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    /// `lea dst, [rip + disp32]` referencing `.rodata` blob `rodata_id`
    pub fn lea_rip_rodata(&mut self, dst: Reg, rodata_id: u32) {
        self.rex(true, dst.hi(), 0, 0);
        self.emit(0x8D);
        self.emit((dst.lo() << 3) | 5); // mod=00, rm=101 => RIP-relative disp32
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_rodata.push((pos, rodata_id));
    }

    /// `mov dst, [rip + disp32]` loading 64-bit value from `.bss + bss_off`
    pub fn mov_load64_rip_bss(&mut self, dst: Reg, bss_off: u32) {
        self.rex(true, dst.hi(), 0, 0);
        self.emit(0x8B);
        self.emit((dst.lo() << 3) | 5);
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_bss.push((pos, bss_off));
    }

    /// `mov [rip + disp32], src` storing 64-bit value into `.bss + bss_off`
    pub fn mov_store64_rip_bss(&mut self, bss_off: u32, src: Reg) {
        self.rex(true, src.hi(), 0, 0);
        self.emit(0x89);
        self.emit((src.lo() << 3) | 5);
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_bss.push((pos, bss_off));
    }

    /// `lea dst, [rip + disp32]` taking address of `.bss + bss_off`
    pub fn lea_rip_bss(&mut self, dst: Reg, bss_off: u32) {
        self.rex(true, dst.hi(), 0, 0);
        self.emit(0x8D);
        self.emit((dst.lo() << 3) | 5);
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_bss.push((pos, bss_off));
    }

    /// `movzx dst64, byte ptr [base + disp]`
    pub fn movzx_load8_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x0F);
        self.emit(0xB6);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    /// `mov byte ptr [base + disp], src8`
    pub fn mov_store8_disp(&mut self, base: Reg, disp: i32, src: Reg) {
        self.rex_force(false, src.hi(), 0, base.hi());
        self.emit(0x88);
        self.emit_mem_disp(src.lo(), base, disp);
    }

    /// `test a32, b32` (compact 2-3 byte zero test!)
    pub fn test_rr32(&mut self, a: Reg, b: Reg) {
        if a.hi() != 0 || b.hi() != 0 {
            self.rex(false, b.hi(), 0, a.hi());
        }
        self.emit(0x85);
        self.emit(0xC0 | (b.lo() << 3) | a.lo());
    }

    /// Unscaled 16-bit SIB load: `movzx dst32, word ptr [base + idx*1]` (zero-extends to 64-bit `dst`).
    /// Emits `[optional REX(w=false)] 0F B7 ModRM SIB`, handling `rbp`/`r13` disp8=0 cleanly.
    pub fn movzx_load16_sib(&mut self, dst: Reg, base: Reg, idx: Reg) {
        self.rex(false, dst.hi(), idx.hi(), base.hi());
        self.emit(0x0F);
        self.emit(0xB7);
        self.emit_mem_sib(dst.lo(), base, idx, 1, 0);
    }

    /// Unscaled 16-bit SIB store: `mov word ptr [base + idx*1], src16`.
    /// CRITICAL: `0x66` operand-size override prefix MUST precede optional `REX(w=false)`!
    pub fn mov_store16_sib(&mut self, base: Reg, idx: Reg, src: Reg) {
        self.emit(0x66);
        self.rex(false, src.hi(), idx.hi(), base.hi());
        self.emit(0x89);
        self.emit_mem_sib(src.lo(), base, idx, 1, 0);
    }

    pub fn mov_load64_sib_disp(&mut self, dst: Reg, base: Reg, idx: Reg, disp: i32) {
        self.rex(true, dst.hi(), idx.hi(), base.hi());
        self.emit(0x8B);
        self.emit_mem_sib(dst.lo(), base, idx, 1, disp);
    }
    pub fn mov_store64_sib_disp(&mut self, base: Reg, idx: Reg, disp: i32, src: Reg) {
        self.rex(true, src.hi(), idx.hi(), base.hi());
        self.emit(0x89);
        self.emit_mem_sib(src.lo(), base, idx, 1, disp);
    }
    pub fn mov_load32_sib_disp(&mut self, dst: Reg, base: Reg, idx: Reg, disp: i32) {
        self.rex(false, dst.hi(), idx.hi(), base.hi());
        self.emit(0x8B);
        self.emit_mem_sib(dst.lo(), base, idx, 1, disp);
    }
    pub fn mov_store32_sib_disp(&mut self, base: Reg, idx: Reg, disp: i32, src: Reg) {
        self.rex(false, src.hi(), idx.hi(), base.hi());
        self.emit(0x89);
        self.emit_mem_sib(src.lo(), base, idx, 1, disp);
    }
    pub fn movzx_load16_sib_disp(&mut self, dst: Reg, base: Reg, idx: Reg, disp: i32) {
        self.rex(false, dst.hi(), idx.hi(), base.hi());
        self.emit(0x0F);
        self.emit(0xB7);
        self.emit_mem_sib(dst.lo(), base, idx, 1, disp);
    }
    pub fn mov_store16_sib_disp(&mut self, base: Reg, idx: Reg, disp: i32, src: Reg) {
        self.emit(0x66);
        self.rex(false, src.hi(), idx.hi(), base.hi());
        self.emit(0x89);
        self.emit_mem_sib(src.lo(), base, idx, 1, disp);
    }
    /// Zero-extending byte load: `movzx dst32, byte ptr [base + disp]` (`[REX] 0F B6 /r`)
    pub fn mov_load8_zero(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(false, dst.hi(), 0, base.hi());
        self.emit(0x0F);
        self.emit(0xB6);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    pub fn mov_load_sib(&mut self, dst: Reg, base: Reg, idx: Reg, scale: u8, elem_bytes: u32) {
        match elem_bytes {
            1 => {
                // movzx r64, byte ptr [base + idx*1]
                self.rex(true, dst.hi(), idx.hi(), base.hi());
                self.emit(0x0F); self.emit(0xB6);
                self.emit_mem_sib(dst.lo(), base, idx, 1, 0);
            }
            4 => {
                // mov r32, dword ptr [base + idx*4] (zero-extends to 64-bit)
                self.rex(false, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_mem_sib(dst.lo(), base, idx, scale, 0);
            }
            _ => {
                self.rex(true, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_mem_sib(dst.lo(), base, idx, scale, 0);
            }
        }
    }

    pub fn mov_store_sib(&mut self, base: Reg, idx: Reg, scale: u8, src: Reg, elem_bytes: u32) {
        match elem_bytes {
            1 => {
                self.rex_force(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x88);
                self.emit_mem_sib(src.lo(), base, idx, 1, 0);
            }
            4 => {
                self.rex(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_mem_sib(src.lo(), base, idx, scale, 0);
            }
            _ => {
                self.rex(true, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_mem_sib(src.lo(), base, idx, scale, 0);
            }
        }
    }

    pub fn add_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x01, dst, src, true); }
    pub fn adc_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x11, dst, src, true); }
    pub fn sub_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x29, dst, src, true); }
    pub fn and_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x21, dst, src, true); }
    pub fn and_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x21, dst, src, false); }
    pub fn or_rr(&mut self, dst: Reg, src: Reg)  { self.alu_rr(0x09, dst, src, true); }
    pub fn or_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x09, dst, src, false); }
    pub fn xor_rr(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x31, dst, src, true); }
    pub fn cmp_rr(&mut self, a: Reg, b: Reg)     { self.alu_rr(0x39, a, b, true); }
    /// v0.10 (P-05): Single-instruction `cmp r64, qword ptr [base + disp]` (`REX.W 3B /r`)!
    pub fn cmp_rm64(&mut self, reg: Reg, base: Reg, disp: i32) {
        self.rex(true, reg.hi(), 0, base.hi());
        self.emit(0x3B);
        self.emit_mem_disp(reg.lo(), base, disp);
    }
    /// v0.10 (P-06): Baseline x86-64 `bsf r64, r64` (`REX.W 0F BC /r`)
    pub fn bsf64(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F);
        self.emit(0xBC);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }
    /// v0.10 (P-06): BMI1 `tzcnt r64, r64` (`F3 REX.W 0F BC /r`, returns 64 on 0!)
    pub fn tzcnt64(&mut self, dst: Reg, src: Reg) {
        self.emit(0xF3);
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F);
        self.emit(0xBC);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }
    /// v0.10 (P-06): Non-faulting hardware read prefetch `prefetcht0 [base + idx*1]` (`0F 18 /1`)
    pub fn prefetcht0_sib(&mut self, base: Reg, idx: Reg) {
        if base.hi() != 0 || idx.hi() != 0 {
            self.rex(false, 0, idx.hi(), base.hi());
        }
        self.emit(0x0F);
        self.emit(0x18);
        self.emit_mem_sib(1, base, idx, 1, 0);
    }
    /// v0.10 (P-02): Zero-cycle XMM register-to-register move `movaps xmm_dst, xmm_src` (`[REX] 0F 28 /r`)
    pub fn movaps_rr_xmm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        if dst >= 8 || src >= 8 { self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1); }
        self.emit(0x0F);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// `add dst64, qword ptr [base + disp]` (`REX.W 03 /r`)
    pub fn add_rm64(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x03);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    /// `adc dst64, qword ptr [base + disp]` (`REX.W 13 /r`)
    pub fn adc_rm64(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x13);
        self.emit_mem_disp(dst.lo(), base, disp);
    }
    /// `lea dst64, [src + src*4]` (fast 1-cycle multiply by 5; `src != Rsp`)
    pub fn lea_mul5(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), src.hi(), src.hi());
        self.emit(0x8D);
        self.emit_mem_sib(dst.lo(), src, src, 4, 0);
    }

    pub fn add_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x01, dst, src, false); }
    pub fn sub_rr32(&mut self, dst: Reg, src: Reg) { self.alu_rr(0x29, dst, src, false); }
    pub fn cmp_rr32(&mut self, a: Reg, b: Reg)     { self.alu_rr(0x39, a, b, false); }

    fn alu_rr(&mut self, op: u8, dst: Reg, src: Reg, w64: bool) {
        self.rex(w64, src.hi(), 0, dst.hi());
        self.emit(op);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    pub fn add_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(0, dst, imm, true); }
    pub fn or_ri32(&mut self, dst: Reg, imm: i32)  { self.alu_ri_w(1, dst, imm, true); }
    pub fn adc_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(2, dst, imm, true); }
    pub fn and_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(4, dst, imm, true); }
    pub fn sub_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(5, dst, imm, true); }
    pub fn xor_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(6, dst, imm, true); }
    pub fn cmp_ri32(&mut self, dst: Reg, imm: i32) { self.alu_ri_w(7, dst, imm, true); }

    pub fn alu_ri_w(&mut self, ext: u8, dst: Reg, imm: i32, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x83);
            self.emit(0xC0 | (ext << 3) | dst.lo());
            self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81);
            self.emit(0xC0 | (ext << 3) | dst.lo());
            self.emit_i32(imm);
        }
    }

    pub fn imul_rr(&mut self, dst: Reg, src: Reg, w64: bool) {
        self.rex(w64, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0xAF);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    pub fn imul_rri32(&mut self, dst: Reg, src: Reg, imm: i32, w64: bool) {
        self.rex(w64, dst.hi(), 0, src.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x6B);
            self.emit(0xC0 | (dst.lo() << 3) | src.lo());
            self.emit(imm as i8 as u8);
        } else {
            self.emit(0x69);
            self.emit(0xC0 | (dst.lo() << 3) | src.lo());
            self.emit_i32(imm);
        }
    }

    pub fn add_ri32_32(&mut self, dst: Reg, imm: i32) {
        if dst.hi() != 0 { self.emit(0x41); }
        if (-128..=127).contains(&imm) {
            self.emit(0x83); self.emit(0xC0 | dst.lo()); self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81); self.emit(0xC0 | dst.lo()); self.emit_i32(imm);
        }
    }

    pub fn cmp_ri32_w(&mut self, dst: Reg, imm: i32, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        if (-128..=127).contains(&imm) {
            self.emit(0x83); self.emit(0xF8 | dst.lo()); self.emit(imm as i8 as u8);
        } else {
            self.emit(0x81); self.emit(0xF8 | dst.lo()); self.emit_i32(imm);
        }
    }

    pub fn mov_rr32(&mut self, dst: Reg, src: Reg) {
        if dst.hi() != 0 || src.hi() != 0 { self.rex(false, src.hi(), 0, dst.hi()); }
        self.emit(0x89);
        self.emit(0xC0 | (src.lo() << 3) | dst.lo());
    }

    /// Sign-extend 32-bit `src` to 64-bit `dst`: `movsxd dst, src32` (`REX.W 63 /r`)
    pub fn movsxd(&mut self, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x63);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    /// Fused memory-operand hardware CRC32C: `crc32 dst64, qword ptr [base + disp]`
    pub fn crc32c_u64_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF1);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    /// Fused memory-operand hardware 32-bit CRC32C: `crc32 dst32, dword ptr [base + disp]`
    pub fn crc32c_u32_disp(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.emit(0xF2);
        if dst.hi() != 0 || base.hi() != 0 {
            self.rex(false, dst.hi(), 0, base.hi());
        }
        self.emit(0x0F); self.emit(0x38); self.emit(0xF1);
        self.emit_mem_disp(dst.lo(), base, disp);
    }

    /// Hardware carryless multiply: `pclmulqdq dst_xmm, src_xmm, imm8` (`66 [REX] 0F 3A 44 /r ib`)
    pub fn pclmulqdq_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x3A); self.emit(0x44);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }

    pub fn neg_r(&mut self, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xF7);
        self.emit(0xD8 | dst.lo());
    }

    pub fn not_r(&mut self, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xF7);
        self.emit(0xD0 | dst.lo());
    }

    /// Shift/rotate `dst` by `cl` (ext: 0 = rol, 1 = ror, 4 = shl, 5 = shr, 7 = sar)
    pub fn shift_cl(&mut self, ext: u8, dst: Reg, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xD3);
        self.emit(0xC0 | (ext << 3) | dst.lo());
    }
    pub fn shift_imm(&mut self, ext: u8, dst: Reg, imm: u8, w64: bool) {
        self.rex(w64, 0, 0, dst.hi());
        self.emit(0xC1);
        self.emit(0xC0 | (ext << 3) | dst.lo());
        self.emit(imm);
    }
    pub fn rol_imm(&mut self, dst: Reg, imm: u8, w64: bool) { self.shift_imm(0, dst, imm, w64); }
    pub fn ror_imm(&mut self, dst: Reg, imm: u8, w64: bool) { self.shift_imm(1, dst, imm, w64); }
    pub fn rol_cl(&mut self, dst: Reg, w64: bool) { self.shift_cl(0, dst, w64); }
    pub fn ror_cl(&mut self, dst: Reg, w64: bool) { self.shift_cl(1, dst, w64); }

    /// 16-bit rotate left by imm8: `66 [REX] C1 /0 ib` (e.g. `rol16_imm8(r, 8)` for `htons`/`ntohs`).
    /// CRITICAL: `0x66` operand-size prefix strictly precedes optional `REX`!
    pub fn rol16_imm8(&mut self, dst: Reg, imm: u8) {
        self.emit(0x66);
        self.rex(false, 0, 0, dst.hi());
        self.emit(0xC1);
        self.emit(0xC0 | dst.lo());
        self.emit(imm);
    }

    /// 32-bit byte-swap (`[REX.B] 0F C8+r`), zero-extending result to 64-bit `dst` (`htonl`/`ntohl`).
    pub fn bswap32(&mut self, dst: Reg) {
        self.rex(false, 0, 0, dst.hi());
        self.emit(0x0F);
        self.emit(0xC8 + dst.lo());
    }

    /// 64-bit byte-swap (`REX.W [REX.B] 0F C8+r`).
    pub fn bswap64(&mut self, dst: Reg) {
        self.rex(true, 0, 0, dst.hi());
        self.emit(0x0F);
        self.emit(0xC8 + dst.lo());
    }

    /// `rep movsb` (`F3 A4`): copy `RCX` bytes from `[RSI]` to `[RDI]` (direction controlled by DF).
    pub fn rep_movsb(&mut self) {
        self.emit(0xF3);
        self.emit(0xA4);
    }

    /// `rep stosq` (`F3 48 AB`): store `RAX` into `RCX` 8-byte qwords at `[RDI]`.
    pub fn rep_stosq(&mut self) {
        self.emit(0xF3);
        self.emit(0x48);
        self.emit(0xAB);
    }

    /// `std` (`FD`): set direction flag (backward string move).
    pub fn std_flag(&mut self) {
        self.emit(0xFD);
    }

    /// `cld` (`FC`): clear direction flag (forward string move; MUST always be restored before return!).
    pub fn cld_flag(&mut self) {
        self.emit(0xFC);
    }

    /// 64-bit decrement: `dec r64` (`REX.W [REX.B] FF /1`).
    pub fn dec_r64(&mut self, dst: Reg) {
        self.rex(true, 0, 0, dst.hi());
        self.emit(0xFF);
        self.emit(0xC8 | dst.lo());
    }

    /// Unsigned 64x64 -> 128-bit multiply `RDX:RAX = RAX * src` (`REX.W F7 /4`), setting `CF=OF=1` iff `RDX != 0`.
    pub fn mul_r(&mut self, src: Reg) {
        self.rex(true, 0, 0, src.hi());
        self.emit(0xF7);
        self.emit(0xE0 | src.lo());
    }

    /// Unsigned divide RDX:RAX by `src` (quotient -> RAX, rem -> RDX)
    pub fn div_r(&mut self, src: Reg, signed: bool, w64: bool) {
        if signed {
            if w64 { self.emit(0x48); }
            self.emit(0x99); // cqo / cdq
        } else {
            self.xor_rr32(Reg::Rdx, Reg::Rdx);
        }
        self.rex(w64, 0, 0, src.hi());
        self.emit(0xF7);
        self.emit((if signed { 0xF8 } else { 0xF0 }) | src.lo());
    }

    pub fn setcc(&mut self, cond: Cond, dst: Reg) {
        self.rex_force(false, 0, 0, dst.hi());
        self.emit(0x0F);
        self.emit(0x90 | (cond as u8));
        self.emit(0xC0 | dst.lo());
        // movzx r64, r8
        self.rex(true, dst.hi(), 0, dst.hi());
        self.emit(0x0F); self.emit(0xB6);
        self.emit(0xC0 | (dst.lo() << 3) | dst.lo());
    }

    pub fn cmovcc(&mut self, cond: Cond, dst: Reg, src: Reg) {
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F);
        self.emit(0x40 | (cond as u8));
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    /// Hardware SSE4.2 CRC32C (`crc32 dst32, src8` or `crc32 dst64, src64`)
    pub fn crc32c_u8(&mut self, dst: Reg, src: Reg) {
        self.emit(0xF2);
        self.rex_force(false, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF0);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }
    pub fn crc32c_u64(&mut self, dst: Reg, src: Reg) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, src.hi());
        self.emit(0x0F); self.emit(0x38); self.emit(0xF1);
        self.emit(0xC0 | (dst.lo() << 3) | src.lo());
    }

    pub fn test_rr(&mut self, a: Reg, b: Reg) {
        self.rex(true, b.hi(), 0, a.hi());
        self.emit(0x85);
        self.emit(0xC0 | (b.lo() << 3) | a.lo());
    }

    pub fn jmp(&mut self, label: usize) {
        let insn_pos = self.code.len();
        self.emit(0xE9);
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { insn_pos, pos, label, kind: FixupKind::Jmp });
    }

    pub fn jcc(&mut self, cond: Cond, label: usize) {
        let insn_pos = self.code.len();
        self.emit(0x0F);
        self.emit(0x80 | (cond as u8));
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { insn_pos, pos, label, kind: FixupKind::Jcc(cond) });
    }

    pub fn call_label(&mut self, label: usize) {
        let insn_pos = self.code.len();
        self.emit(0xE8);
        let pos = self.code.len();
        self.emit_i32(0);
        self.fixups.push(Fixup { insn_pos, pos, label, kind: FixupKind::Call });
    }

    // ---- Scalar SSE FP (`xmm0..xmm15`) ----

    pub fn movd_x_r(&mut self, xmm: u8, r: Reg) {
        self.emit(0x66);
        self.rex(false, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movd_r_x(&mut self, r: Reg, xmm: u8) {
        self.emit(0x66);
        self.rex(false, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x7E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movq_x_r(&mut self, xmm: u8, r: Reg) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movq_r_x(&mut self, r: Reg, xmm: u8) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x7E);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
    }
    pub fn movss_load(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movss_store(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movss_load_sib(&mut self, xmm: u8, base: Reg, idx: Reg) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_sib(xmm & 7, base, idx, 4, 0);
    }
    pub fn movss_store_sib(&mut self, base: Reg, idx: Reg, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_sib(xmm & 7, base, idx, 4, 0);
    }
    pub fn movsd_load_sib(&mut self, xmm: u8, base: Reg, idx: Reg) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_sib(xmm & 7, base, idx, 8, 0);
    }
    pub fn movsd_store_sib(&mut self, base: Reg, idx: Reg, xmm: u8) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_sib(xmm & 7, base, idx, 8, 0);
    }
    pub fn movss_rr(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.emit(0xF3);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x10);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn scalar_fp_op(&mut self, f64_mode: bool, opcode: u8, dst: u8, src: u8) {
        self.emit(if f64_mode { 0xF2 } else { 0xF3 });
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn addss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x58, dst, src); }
    pub fn subss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x5C, dst, src); }
    pub fn mulss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x59, dst, src); }
    pub fn divss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x5E, dst, src); }
    pub fn sqrtss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x51, dst, src); }
    pub fn addsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x58, dst, src); }
    pub fn subsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x5C, dst, src); }
    pub fn mulsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x59, dst, src); }
    pub fn divsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x5E, dst, src); }
    pub fn sqrtsd(&mut self, dst: u8, src: u8) { self.scalar_fp_op(true, 0x51, dst, src); }
    /// Scalar SSE `rsqrtss xmm_dst, xmm_src` (`F3 0F 52 /r`) — 12-bit hardware reciprocal sqrt approximation.
    pub fn rsqrtss(&mut self, dst: u8, src: u8) { self.scalar_fp_op(false, 0x52, dst, src); }

    /// `cpuid` (`0F A2`) — queries hardware ISA flags (`eax`/`ecx` in -> `eax,ebx,ecx,edx` out).
    pub fn cpuid(&mut self) {
        self.emit(0x0F);
        self.emit(0xA2);
    }

    /// `xgetbv` (`0F 01 D0`) — reads OS-enabled extended state `XCR0` (`ecx = 0` -> `edx:eax`).
    /// MUST ONLY be executed after verifying `CPUID(1).ECX[27]` (`OSXSAVE`)!
    pub fn xgetbv(&mut self) {
        self.emit(0x0F);
        self.emit(0x01);
        self.emit(0xD0);
    }

    /// v0.11 (#7): Self-contained runtime `CPUID` + `XGETBV` probe returning 6-bit ISA bitmask in `rax`:
    ///   bit 0: AVX2 + FMA + OSXSAVE(XMM|YMM)
    ///   bit 1: AVX-512(F+BW+VL+BMI2) + OSXSAVE(OPMASK|ZMM)
    ///   bit 2: SHA-NI
    ///   bit 3: PCLMULQDQ
    ///   bit 4: VPCLMULQDQ (with AVX-512 + PCLMUL)
    ///   bit 5: SSE4.2 / CRC32C
    /// Preserves every GPR except permanently reserved scratch regs `rax, rcx, rdx`.
    pub fn emit_runtime_cpuid_probe(&mut self) {
        let lbl_done = self.new_label();
        let lbl_no_pclmul = self.new_label();
        let lbl_no_crc = self.new_label();
        let lbl_skip_xgetbv = self.new_label();
        let lbl_no_sha = self.new_label();
        let lbl_no_avx2 = self.new_label();
        let lbl_no_avx512 = self.new_label();
        let lbl_no_vpclmul = self.new_label();
        let lbl_no_f16c = self.new_label();
        let lbl_no_aes = self.new_label();
        let lbl_no_vnni = self.new_label();
        let lbl_no_vaes = self.new_label();
        let lbl_no_bf16 = self.new_label();

        self.push(Reg::Rbx);
        self.push(Reg::R8);
        self.push(Reg::R9);
        self.xor_rr32(Reg::R8, Reg::R8);   // r8 = accumulated 6-bit hw cap mask
        self.xor_rr32(Reg::Rax, Reg::Rax); // leaf 0
        self.xor_rr32(Reg::Rcx, Reg::Rcx);
        self.cpuid();
        self.mov_rr32(Reg::R9, Reg::Rax);  // r9d = max_leaf (upper 32 bits = 0 = XCR0)
        self.cmp_ri32_w(Reg::R9, 1, false);
        self.jcc(Cond::B, lbl_done);

        // Leaf 1: PCLMUL (ECX[1]), CRC32/SSE4.2 (ECX[20]), OSXSAVE|AVX|FMA (ECX[27|28|12])
        self.mov_ri64(Reg::Rax, 1);
        self.xor_rr32(Reg::Rcx, Reg::Rcx);
        self.cpuid();
        // ECX[1]: PCLMULQDQ
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 1, false); // and edx, 2
        self.jcc(Cond::E, lbl_no_pclmul);
        self.alu_ri_w(1, Reg::R8, 8, true);        // or r8, 8
        self.bind_label(lbl_no_pclmul);
        // ECX[20]: SSE4.2 / CRC32C
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 20, false);
        self.jcc(Cond::E, lbl_no_crc);
        self.alu_ri_w(1, Reg::R8, 32, true);       // or r8, 32
        self.bind_label(lbl_no_crc);
        // ECX[29]: F16C (hardware f16<->f32 conversions, bit 6 = 64)
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 29, false);
        self.jcc(Cond::E, lbl_no_f16c);
        self.alu_ri_w(1, Reg::R8, 64, true);       // or r8, 64 (F16C)
        self.bind_label(lbl_no_f16c);
        // Wave-23 (#7): ECX[25]: AES-NI (bit 9 = 512)
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 25, false);
        self.jcc(Cond::E, lbl_no_aes);
        self.alu_ri_w(1, Reg::R8, 512, true);      // or r8, 512 (AES-NI)
        self.bind_label(lbl_no_aes);
        // Check OSXSAVE (27) + AVX (28) + FMA (12) = 0x1800_1000 before executing XGETBV!
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 0x1800_1000u32 as i32, false);
        self.cmp_ri32_w(Reg::Rdx, 0x1800_1000u32 as i32, false);
        self.jcc(Cond::Ne, lbl_skip_xgetbv);
        self.xor_rr32(Reg::Rcx, Reg::Rcx);
        self.xgetbv(); // eax = XCR0[31:0]
        self.mov_rr32(Reg::Rax, Reg::Rax); // zero-extend eax into rax
        self.shift_imm(4, Reg::Rax, 32, true); // shl rax, 32
        self.or_rr(Reg::R9, Reg::Rax);         // r9[63:32] = XCR0, r9[31:0] = max_leaf
        self.bind_label(lbl_skip_xgetbv);

        // Leaf 7, subleaf 0 (only if max_leaf >= 7)
        self.cmp_ri32_w(Reg::R9, 7, false);
        self.jcc(Cond::B, lbl_done);
        self.mov_ri64(Reg::Rax, 7);
        self.xor_rr32(Reg::Rcx, Reg::Rcx);
        self.cpuid();
        // EBX[29]: SHA-NI (independent of AVX/XCR0)
        self.mov_rr32(Reg::Rdx, Reg::Rbx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 29, false);
        self.jcc(Cond::E, lbl_no_sha);
        self.alu_ri_w(1, Reg::R8, 4, true);        // or r8, 4
        self.bind_label(lbl_no_sha);

        // Extract XCR0 = r9 >> 32 into rax
        self.mov_rr(Reg::Rax, Reg::R9);
        self.shift_imm(5, Reg::Rax, 32, true);
        // AVX2: XCR0 & 0x06 == 0x06 (XMM+YMM OS state) && EBX[5] (AVX2)
        self.mov_rr32(Reg::Rdx, Reg::Rax);
        self.alu_ri_w(4, Reg::Rdx, 0x06, false);
        self.cmp_ri32_w(Reg::Rdx, 0x06, false);
        self.jcc(Cond::Ne, lbl_no_avx2);
        self.mov_rr32(Reg::Rdx, Reg::Rbx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 5, false);
        self.jcc(Cond::E, lbl_no_avx2);
        self.alu_ri_w(1, Reg::R8, 1, true);        // or r8, 1 (AVX2)
        self.bind_label(lbl_no_avx2);

        // AVX-512: XCR0 & 0xE6 == 0xE6 (OPMASK+ZMM OS state) && EBX has F(16)+BW(30)+VL(31)+BMI2(8)
        self.mov_rr32(Reg::Rdx, Reg::Rax);
        self.alu_ri_w(4, Reg::Rdx, 0xE6, false);
        self.cmp_ri32_w(Reg::Rdx, 0xE6, false);
        self.jcc(Cond::Ne, lbl_no_avx512);
        self.mov_rr32(Reg::Rdx, Reg::Rbx);
        self.alu_ri_w(4, Reg::Rdx, 0xC001_0100u32 as i32, false);
        self.cmp_ri32_w(Reg::Rdx, 0xC001_0100u32 as i32, false);
        self.jcc(Cond::Ne, lbl_no_avx512);
        self.alu_ri_w(1, Reg::R8, 3, true);        // or r8, 3 (AVX2 | AVX512)
        // VPCLMULQDQ: ECX[10] && PCLMUL (r8 & 8)
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 10, false);
        self.jcc(Cond::E, lbl_no_vpclmul);
        self.mov_rr32(Reg::Rdx, Reg::R8);
        self.alu_ri_w(4, Reg::Rdx, 8, false);
        self.jcc(Cond::E, lbl_no_vpclmul);
        self.alu_ri_w(1, Reg::R8, 16, true);       // or r8, 16 (VPCLMUL)
        self.bind_label(lbl_no_vpclmul);
        // AVX512_VNNI: Leaf 7 subleaf 0 ECX[11] (bit 7 = 128)
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 11, false);
        self.jcc(Cond::E, lbl_no_vnni);
        self.alu_ri_w(1, Reg::R8, 128, true);      // or r8, 128 (AVX512_VNNI)
        self.bind_label(lbl_no_vnni);
        // Wave-23 (#7): VAES: Leaf 7 subleaf 0 ECX[9] && AES-NI (r8 & 512) && AVX-512 (bit 10 = 1024)
        self.mov_rr32(Reg::Rdx, Reg::Rcx);
        self.alu_ri_w(4, Reg::Rdx, 1 << 9, false);
        self.jcc(Cond::E, lbl_no_vaes);
        self.mov_rr32(Reg::Rdx, Reg::R8);
        self.alu_ri_w(4, Reg::Rdx, 512, false);
        self.jcc(Cond::E, lbl_no_vaes);
        self.alu_ri_w(1, Reg::R8, 1024, true);     // or r8, 1024 (VAES)
        self.bind_label(lbl_no_vaes);
        // AVX512_BF16: Leaf 7 subleaf 1 EAX[5] (bit 8 = 256, only if EAX(subleaf 0) >= 1)
        self.mov_ri64(Reg::Rax, 7);
        self.xor_rr32(Reg::Rcx, Reg::Rcx);
        self.cpuid();
        self.cmp_ri32_w(Reg::Rax, 1, false);
        self.jcc(Cond::B, lbl_no_bf16);
        self.mov_ri64(Reg::Rax, 7);
        self.mov_ri64(Reg::Rcx, 1);
        self.cpuid();
        self.alu_ri_w(4, Reg::Rax, 1 << 5, false);
        self.jcc(Cond::E, lbl_no_bf16);
        self.alu_ri_w(1, Reg::R8, 256, true);      // or r8, 256 (AVX512_BF16)
        self.bind_label(lbl_no_bf16);
        self.bind_label(lbl_no_avx512);

        self.bind_label(lbl_done);
        self.mov_rr(Reg::Rax, Reg::R8);
        self.pop(Reg::R9);
        self.pop(Reg::R8);
        self.pop(Reg::Rbx);
    }

    /// Baseline 2-byte `test al, imm8` (`A8 ib`): tests bits in `al` without modifying any register!
    pub fn test_al_imm8(&mut self, imm: u8) {
        self.emit(0xA8);
        self.emit(imm);
    }

    /// Load cached 11-bit runtime CPUID+XGETBV mask into `rax` (from `.bss[16]`),
    /// preserving EVERY GPR except `rax` (hot path: 3 insns; cold miss pushes/pops `rcx, rdx`).
    pub fn emit_load_dispatch_caps_rax_preserve(&mut self) {
        let lbl_ok = self.new_label();
        self.mov_load64_rip_bss(Reg::Rax, 16);
        self.test_rr(Reg::Rax, Reg::Rax);
        self.jcc(Cond::L, lbl_ok);
        self.push(Reg::Rcx);
        self.push(Reg::Rdx);
        self.emit_runtime_cpuid_probe();
        self.mov_ri64(Reg::Rcx, 0x8000_0000_0000_0000u64);
        self.or_rr(Reg::Rcx, Reg::Rax);
        self.mov_store64_rip_bss(16, Reg::Rcx);
        self.pop(Reg::Rdx);
        self.pop(Reg::Rcx);
        self.bind_label(lbl_ok);
    }
    pub fn ucomiss(&mut self, a: u8, b: u8) {
        self.rex(false, (a >> 3) & 1, 0, (b >> 3) & 1);
        self.emit(0x0F); self.emit(0x2E);
        self.emit(0xC0 | ((a & 7) << 3) | (b & 7));
    }
    /// F24: IEEE-754 double-precision `ucomisd xmm_a, xmm_b` (`66 0F 2E /r`)
    pub fn ucomisd(&mut self, a: u8, b: u8) {
        self.emit(0x66);
        self.rex(false, (a >> 3) & 1, 0, (b >> 3) & 1);
        self.emit(0x0F); self.emit(0x2E);
        self.emit(0xC0 | ((a & 7) << 3) | (b & 7));
    }
    /// F21: Emit external `call rel32` with recorded symbol relocation!
    pub fn call_extern(&mut self, sym: &str) {
        self.emit(0xE8);
        let pos = self.code.len();
        self.emit_i32(0);
        self.reloc_calls.push((pos, sym.to_string()));
    }
    pub fn cvtsi2ss64(&mut self, dst_x: u8, src: Reg) {
        self.emit(0xF3);
        self.rex(true, (dst_x >> 3) & 1, 0, src.hi());
        self.emit(0x0F); self.emit(0x2A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | src.lo());
    }
    pub fn cvttss2si64(&mut self, dst: Reg, src_x: u8) {
        self.emit(0xF3);
        self.rex(true, dst.hi(), 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x2C);
        self.emit(0xC0 | (dst.lo() << 3) | (src_x & 7));
    }
    /// R3-5: Exact FP64/FP32 conversions
    pub fn cvtss2sd(&mut self, dst_x: u8, src_x: u8) {
        self.emit(0xF3);
        self.rex(false, (dst_x >> 3) & 1, 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x5A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | (src_x & 7));
    }
    pub fn cvtsd2ss(&mut self, dst_x: u8, src_x: u8) {
        self.emit(0xF2);
        self.rex(false, (dst_x >> 3) & 1, 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x5A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | (src_x & 7));
    }
    pub fn cvtsi2sd64(&mut self, dst_x: u8, src: Reg) {
        self.emit(0xF2);
        self.rex(true, (dst_x >> 3) & 1, 0, src.hi());
        self.emit(0x0F); self.emit(0x2A);
        self.emit(0xC0 | ((dst_x & 7) << 3) | src.lo());
    }
    pub fn cvttsd2si64(&mut self, dst: Reg, src_x: u8) {
        self.emit(0xF2);
        self.rex(true, dst.hi(), 0, (src_x >> 3) & 1);
        self.emit(0x0F); self.emit(0x2C);
        self.emit(0xC0 | (dst.lo() << 3) | (src_x & 7));
    }
    /// R3-5 / X86-005: Scalar FMA/FMSUB/FNMADD `132`/`213`/`231` (`VEX.LIG.66.0F38.W0 opc /r`)
    pub fn vfma_ss(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, false, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vfmadd132ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0x99, dst, src1, src2); }
    pub fn vfmadd213ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xA9, dst, src1, src2); }
    pub fn vfmadd231ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xB9, dst, src1, src2); }
    pub fn vfmsub132ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0x9B, dst, src1, src2); }
    pub fn vfmsub213ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xAB, dst, src1, src2); }
    pub fn vfmsub231ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xBB, dst, src1, src2); }
    pub fn vfnmadd132ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0x9D, dst, src1, src2); }
    pub fn vfnmadd213ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xAD, dst, src1, src2); }
    pub fn vfnmadd231ss(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ss(0xBD, dst, src1, src2); }
    pub fn movsd_load(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movsd_store(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movsd_rr(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.emit(0xF2);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x10);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    // ---- AVX2 (3-byte VEX `C4`) & AVX-512 (4-byte EVEX `62`) Vector Instructions ----

    /// Emit 3-byte VEX prefix (`C4 RXB.mmmmm W.vvvv.L.pp`)
    fn vex3(&mut self, map: u8, pp: u8, l256: bool, w: bool, reg: u8, vvvv: u8, idx: u8, rm: u8) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let x_inv = (!((idx >> 3) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        self.emit(0xC4);
        self.emit((r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (map & 0x1F));
        self.emit(((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | ((l256 as u8) << 2) | (pp & 3));
    }

    /// Emit 4-byte EVEX prefix (`62 P0 P1 P2`) for memory forms (`mod != 11`, `EVEX.X = ~SIB.index[3]`).
    #[allow(clippy::too_many_arguments)]
    fn evex(&mut self, map: u8, pp: u8, ll: u8, w: bool, reg: u8, vvvv: u8, idx: u8, rm: u8, opmask: u8, zeroing: bool) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let r2_inv = (!((reg >> 4) & 1)) & 1;
        let x_inv = (!((idx >> 3) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        let v2_inv = (!((vvvv >> 4) & 1)) & 1;
        let p0 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (r2_inv << 4) | (map & 0x0F);
        let p1 = ((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | 0x04 | (pp & 3);
        let p2 = ((zeroing as u8) << 7) | ((ll & 3) << 5) | (v2_inv << 3) | (opmask & 7);
        self.emit(0x62);
        self.emit(p0);
        self.emit(p1);
        self.emit(p2);
    }

    /// Emit 4-byte EVEX prefix (`62 P0 P1 P2`) for register-register forms (`mod == 11`),
    /// where Intel SDM Vol. 2A Table 2-36 specifies `EVEX.X = ~rm[4]` (for `zmm16..zmm31` as `src2`!).
    #[allow(clippy::too_many_arguments)]
    fn evex_reg(&mut self, map: u8, pp: u8, ll: u8, w: bool, reg: u8, vvvv: u8, rm: u8, opmask: u8, zeroing: bool) {
        let r_inv = (!((reg >> 3) & 1)) & 1;
        let r2_inv = (!((reg >> 4) & 1)) & 1;
        let x_inv = (!((rm >> 4) & 1)) & 1;
        let b_inv = (!((rm >> 3) & 1)) & 1;
        let v2_inv = (!((vvvv >> 4) & 1)) & 1;
        let p0 = (r_inv << 7) | (x_inv << 6) | (b_inv << 5) | (r2_inv << 4) | (map & 0x0F);
        let p1 = ((w as u8) << 7) | (((!vvvv) & 0xF) << 3) | 0x04 | (pp & 3);
        let p2 = ((zeroing as u8) << 7) | ((ll & 3) << 5) | (v2_inv << 3) | (opmask & 7);
        self.emit(0x62);
        self.emit(p0);
        self.emit(p1);
        self.emit(p2);
    }

    pub fn vzeroupper(&mut self) {
        self.emit(0xC5);
        self.emit(0xF8);
        self.emit(0x77);
    }

    /// `kmovw k_dst, r32` (VEX.L0.0F.W0 92 /r) — sets AVX-512 opmask register `k1..k7`!
    pub fn kmovw_kr(&mut self, k: u8, src: Reg) {
        self.vex3(1, 0, false, false, k, 0, 0, src as u8);
        self.emit(0x92);
        self.emit(0xC0 | ((k & 7) << 3) | src.lo());
    }

    /// `kmovq k_dst, r64` (VEX.L0.F2.0F.W1 92 /r) — sets 64-bit AVX-512BW byte opmask register `k1..k7`!
    pub fn kmovq_kr(&mut self, k: u8, src: Reg) {
        self.vex3(1, 3, false, true, k, 0, 0, src as u8);
        self.emit(0x92);
        self.emit(0xC0 | ((k & 7) << 3) | src.lo());
    }

    /// VEX.128 zero-upper `vmovd xmm_dst, r32` (`VEX.128.66.0F.W0 6E /r`) — zeroes bits 32..511!
    pub fn vmovd_x_r(&mut self, xmm: u8, src: Reg) {
        debug_assert!(xmm < 16);
        self.vex3(1, 1, false, false, xmm, 0, 0, src as u8);
        self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | src.lo());
    }
    /// VEX.128 zero-upper `vmovq xmm_dst, r64` (`VEX.128.66.0F.W1 6E /r`) — zeroes bits 64..511!
    pub fn vmovq_x_r(&mut self, xmm: u8, src: Reg) {
        debug_assert!(xmm < 16);
        self.vex3(1, 1, false, true, xmm, 0, 0, src as u8);
        self.emit(0x6E);
        self.emit(0xC0 | ((xmm & 7) << 3) | src.lo());
    }
    /// VEX.128 `vmovq r64, xmm_src` (`VEX.128.66.0F.W1 7E /r`)
    pub fn vmovq_r_x(&mut self, dst: Reg, xmm: u8) {
        debug_assert!(xmm < 16);
        self.vex3(1, 1, false, true, xmm, 0, 0, dst as u8);
        self.emit(0x7E);
        self.emit(0xC0 | ((xmm & 7) << 3) | dst.lo());
    }
    /// VEX.128 `vpinsrq xmm_dst, xmm_src, r64, imm8` (`VEX.128.66.0F3A.W1 22 /r ib`)
    pub fn vpinsrq_r64(&mut self, dst: u8, src: u8, r: Reg, imm8: u8) {
        debug_assert!(dst < 16 && src < 16);
        self.vex3(3, 1, false, true, dst, src, 0, r as u8);
        self.emit(0x22);
        self.emit(0xC0 | ((dst & 7) << 3) | r.lo());
        self.emit(imm8);
    }
    /// VEX.128 `vpsrldq xmm_dst, xmm_src, imm8` (`VEX.128.66.0F.WIG 73 /3 ib`)
    pub fn vpsrldq_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        debug_assert!(dst < 16 && src < 16);
        self.vex3(1, 1, false, false, 0, dst, 0, src);
        self.emit(0x73);
        self.emit(0xC0 | (3 << 3) | (src & 7));
        self.emit(imm8);
    }

    /// `kmovw r32, k_src` (VEX.L0.0F.W0 93 /r)
    pub fn kmovw_rk(&mut self, dst: Reg, k: u8) {
        self.vex3(1, 0, false, false, dst as u8, 0, 0, k);
        self.emit(0x93);
        self.emit(0xC0 | (dst.lo() << 3) | (k & 7));
    }

    /// v0.10 (P-06): `kmovq r64, k_src` (VEX.L0.F2.0F.W1 93 /r) — reads 64-bit AVX-512BW byte mask into GPR!
    pub fn kmovq_rk(&mut self, dst: Reg, k: u8) {
        self.vex3(1, 3, false, true, dst as u8, 0, 0, k);
        self.emit(0x93);
        self.emit(0xC0 | (dst.lo() << 3) | (k & 7));
    }

    /// v0.10 (P-06): AVX-512BW `vpbroadcastb zmm_dst, r32` (`EVEX.512.66.0F38.W0 7A /r`)
    pub fn vpbroadcastb_zmm_r32(&mut self, dst: u8, src: Reg) {
        self.evex_reg(2, 1, 2, false, dst, 0, src as u8, 0, false);
        self.emit(0x7A);
        self.emit(0xC0 | ((dst & 7) << 3) | src.lo());
    }

    /// v0.10 (P-06): AVX-512BW `vpcmpeqb k_dst, zmm1, zmm2` (`EVEX.512.66.0F.WIG 74 /r`)
    pub fn vpcmpeqb_k_zmm_rr(&mut self, k_dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, false, k_dst & 7, src1, src2, 0, false);
        self.emit(0x74);
        self.emit(0xC0 | ((k_dst & 7) << 3) | (src2 & 7));
    }

    /// v0.10 (P-06): AVX2 `vpbroadcastb ymm_dst, xmm_src` (`VEX.256.66.0F38.W0 78 /r`)
    pub fn vpbroadcastb_ymm_xmm(&mut self, dst: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst, 0, 0, src_xmm);
        self.emit(0x78);
        self.emit(0xC0 | ((dst & 7) << 3) | (src_xmm & 7));
    }

    /// v0.10 (P-06): AVX2 `vpcmpeqb ymm_dst, ymm1, ymm2` (`VEX.256.66.0F.WIG 74 /r`)
    pub fn vpcmpeqb_ymm_rr(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(0x74);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// v0.10 (P-06): AVX2 `vpmovmskb r32, ymm_src` (`VEX.256.66.0F.WIG D7 /r`, zero-extends to r64!)
    pub fn vpmovmskb_r32_ymm(&mut self, dst: Reg, src: u8) {
        self.vex3(1, 1, true, false, dst as u8, 0, 0, src);
        self.emit(0xD7);
        self.emit(0xC0 | (dst.lo() << 3) | (src & 7));
    }

    /// F16: Parameterized SIB scale (`1|2|4|8`) ZMM vector load/store!
    pub fn vmov_load_sib_scale_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, scale: u8, disp: i32, aligned64: bool, opmask: u8, zeroing: bool) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.evex(1, 0, 2, false, zmm, 0, idx as u8, base as u8, opmask, zeroing);
        self.emit(if aligned64 { 0x28 } else { 0x10 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
        Ok(())
    }

    pub fn vmov_store_sib_scale_zmm(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, zmm: u8, aligned64: bool, opmask: u8) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.evex(1, 0, 2, false, zmm, 0, idx as u8, base as u8, opmask, false);
        self.emit(if aligned64 { 0x29 } else { 0x11 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
        Ok(())
    }

    /// `vmovups zmm{k}{z}, [base + idx*4 + disp]` (EVEX.512.0F.W0 10 /r)
    pub fn vmovps_load_sib_disp_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, disp: i32, aligned64: bool, opmask: u8, zeroing: bool) {
        let _ = self.vmov_load_sib_scale_zmm(zmm, base, idx, 4, disp, aligned64, opmask, zeroing);
    }

    /// `vmovups [base + idx*4 + disp]{k}, zmm` (EVEX.512.0F.W0 11 /r)
    pub fn vmovps_store_sib_disp_zmm(&mut self, base: Reg, idx: Reg, disp: i32, zmm: u8, aligned64: bool, opmask: u8) {
        let _ = self.vmov_store_sib_scale_zmm(base, idx, 4, disp, zmm, aligned64, opmask);
    }

    fn emit_evex_mem_sib(&mut self, reg_field: u8, base: Reg, idx: Reg, scale: u8, disp: i32, scale_n: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let ss = match scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 0 };
        let b = base.lo();
        let sib = (ss << 6) | (idx.lo() << 3) | b;
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | 4);
            self.emit(sib);
        } else if disp % scale_n == 0 && (-128..=127).contains(&(disp / scale_n)) {
            self.emit(0x40 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit((disp / scale_n) as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit_i32(disp);
        }
    }

    pub fn vmovps_load_sib_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, aligned64: bool, opmask: u8, zeroing: bool) {
        self.vmovps_load_sib_disp_zmm(zmm, base, idx, 0, aligned64, opmask, zeroing);
    }

    pub fn vmovps_store_sib_zmm(&mut self, base: Reg, idx: Reg, zmm: u8, aligned64: bool, opmask: u8) {
        self.vmovps_store_sib_disp_zmm(base, idx, 0, zmm, aligned64, opmask);
    }

    /// `vmovups zmm, [base + disp]` (for stack spills or pointer base)
    pub fn vmovups_load_disp_zmm(&mut self, zmm: u8, base: Reg, disp: i32) {
        // Note: EVEX disp8 is compressed (disp8 * 64); use disp32 when not 64B multiple, or emit clean SIB/disp32
        self.evex(1, 0, 2, false, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x10);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    pub fn vmovups_store_disp_zmm(&mut self, base: Reg, disp: i32, zmm: u8) {
        self.evex(1, 0, 2, false, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x11);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }

    fn emit_evex_mem_disp(&mut self, reg_field: u8, base: Reg, disp: i32, scale_n: i32) {
        let b = base.lo();
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
        } else if disp % scale_n == 0 && (-128..=127).contains(&(disp / scale_n)) {
            self.emit(0x40 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit((disp / scale_n) as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | b);
            if b == 4 { self.emit(0x24); }
            self.emit_i32(disp);
        }
    }

    /// `vbroadcastss zmm, xmm` (EVEX.512.66.0F38.W0 18 /r)
    pub fn vbroadcastss_zmm(&mut self, dst_zmm: u8, src_xmm: u8) {
        self.evex_reg(2, 1, 2, false, dst_zmm, 0, src_xmm, 0, false);
        self.emit(0x18);
        self.emit(0xC0 | ((dst_zmm & 7) << 3) | (src_xmm & 7));
    }

    /// 3-operand AVX-512F `f32` op: `vaddps(0x58)`, `vsubps(0x5C)`, `vmulps(0x59)`, `vdivps(0x5E)`, `vminps(0x5D)`, `vmaxps(0x5F)`
    pub fn vps_bin_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 0, 2, false, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// AVX-512 FMA/FMSUB/FNMADD `132`/`213`/`231` (EVEX.512.66.0F38.W0 opc /r)
    pub fn vfma_ps_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vfmadd132ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0x98, dst, src1, src2); }
    pub fn vfmadd213ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xA8, dst, src1, src2); }
    /// `vfmadd231ps dst, src1, src2` => `dst = src1 * src2 + dst` (EVEX.512.66.0F38.W0 B8 /r)
    pub fn vfmadd231ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xB8, dst, src1, src2); }
    pub fn vfmsub132ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0x9A, dst, src1, src2); }
    pub fn vfmsub213ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xAA, dst, src1, src2); }
    pub fn vfmsub231ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xBA, dst, src1, src2); }
    pub fn vfnmadd132ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0x9C, dst, src1, src2); }
    pub fn vfnmadd213ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xAC, dst, src1, src2); }
    pub fn vfnmadd231ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xBC, dst, src1, src2); }
    /// AVX-512 complex interleaved FMA `vfmaddsub231ps zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F38.W0 B6 /r`).
    pub fn vfmaddsub231ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_zmm(0xB6, dst, src1, src2); }

    /// AVX-512 VPCLMULQDQ 512-bit carryless multiply: `vpclmulqdq zmm_dst, zmm_src1, zmm_src2, imm8`
    /// Encoding: `EVEX.512.66.0F3A.WIG 44 /r ib`
    pub fn vpclmulqdq_zmm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.evex_reg(3, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0x44);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// Wave-23 (#7): AVX-512 4-block VAES encryption round: `vaesenc zmm_dst, zmm_src1, zmm_src2`
    /// Encoding: `EVEX.512.66.0F38.WIG DC /r`
    pub fn vaesenc_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0xDC);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// Wave-23 (#7): AVX-512 4-block VAES final encryption round: `vaesenclast zmm_dst, zmm_src1, zmm_src2`
    /// Encoding: `EVEX.512.66.0F38.WIG DD /r`
    pub fn vaesenclast_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0xDD);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// AVX-512 512-bit bitwise XOR: `vpxorq zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F.W1 EF /r`)
    pub fn vpxorq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0xEF);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// AVX-512 128-bit broadcast: `vbroadcasti32x4 zmm_dst, [base + disp]` (`EVEX.512.66.0F38.W0 5A /r`)
    pub fn vbroadcasti32x4_zmm(&mut self, dst: u8, base: Reg, disp: i32) {
        self.evex(2, 1, 2, false, dst, 0, 0, base as u8, 0, false);
        self.emit(0x5A);
        self.emit_evex_mem_disp(dst & 7, base, disp, 16);
    }

    /// AVX-512 512-bit integer unaligned load/store: `vmovdqu64 zmm, [base + disp]` (`EVEX.512.F3.0F.W1 6F/7F /r`)
    pub fn vmovdqu64_load_disp_zmm(&mut self, zmm: u8, base: Reg, disp: i32) {
        self.evex(1, 2, 2, true, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x6F);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    pub fn vmovdqu64_store_disp_zmm(&mut self, base: Reg, disp: i32, zmm: u8) {
        self.evex(1, 2, 2, true, zmm, 0, 0, base as u8, 0, false);
        self.emit(0x7F);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    pub fn vmovdqu64_load_sib_disp_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.evex(1, 2, 2, true, zmm, 0, idx as u8, base as u8, 0, false);
        self.emit(0x6F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 1, disp, 64);
    }
    pub fn vmovdqu64_store_sib_disp_zmm(&mut self, base: Reg, idx: Reg, disp: i32, zmm: u8) {
        self.evex(1, 2, 2, true, zmm, 0, idx as u8, base as u8, 0, false);
        self.emit(0x7F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 1, disp, 64);
    }
    /// AVX-512BW byte-masked unaligned load/store: `vmovdqu8 zmm {k}{z}, [base + disp]` (`EVEX.512.F2.0F.W0 6F/7F /r`, FVM disp8*64)
    pub fn vmovdqu8_load_disp_zmm_k(&mut self, zmm: u8, base: Reg, disp: i32, opmask: u8, zeroing: bool) {
        self.evex(1, 3, 2, false, zmm, 0, 0, base as u8, opmask, zeroing);
        self.emit(0x6F);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    pub fn vmovdqu8_store_disp_zmm_k(&mut self, base: Reg, disp: i32, zmm: u8, opmask: u8) {
        self.evex(1, 3, 2, false, zmm, 0, 0, base as u8, opmask, false);
        self.emit(0x7F);
        self.emit_evex_mem_disp(zmm & 7, base, disp, 64);
    }
    /// AVX-512 register-register move: `vmovdqa64 zmm_dst, zmm_src` (`EVEX.512.66.0F.W1 6F /r`)
    pub fn vmovdqa64_rr_zmm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.evex_reg(1, 1, 2, true, dst, 0, src, 0, false);
        self.emit(0x6F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// AVX-512 packed 32-bit left rotate: `vprold zmm_dst, zmm_src, imm8` (`EVEX.512.66.0F.W0 72 /1 ib`)
    /// NOTE: `dst` is encoded in EVEX.vvvv+V', ModRM.reg = /1, `src` in ModRM.rm+B+X!
    pub fn vprold_zmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.evex_reg(1, 1, 2, false, 1, dst, src, 0, false);
        self.emit(0x72);
        self.emit(0xC0 | (1 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// AVX-512 intra-lane 32-bit shuffle: `vpshufd zmm_dst, zmm_src, imm8` (`EVEX.512.66.0F.W0 70 /r ib`)
    pub fn vpshufd_zmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.evex_reg(1, 1, 2, false, dst, 0, src, 0, false);
        self.emit(0x70);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    /// AVX-512 128-bit lane shuffle: `vshufi32x4 zmm_dst, zmm_src1, zmm_src2, imm8` (`EVEX.512.66.0F3A.W0 43 /r ib`)
    pub fn vshufi32x4_zmm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.evex_reg(3, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0x43);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }
    /// AVX-512 64-bit unsigned 32x32->64 multiply: `vpmuludq zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F.W1 F4 /r`)
    pub fn vpmuludq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0xF4);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX-512 64-bit packed add: `vpaddq zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F.W1 D4 /r`)
    pub fn vpaddq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0xD4);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX-512 64-bit packed AND: `vpandq zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F.W1 DB /r`)
    pub fn vpandq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0xDB);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX-512 64-bit packed OR: `vporq zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F.W1 EB /r`)
    pub fn vporq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0xEB);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX-512 unpack low/high 64-bit integers per 128-bit lane: `vpunpck{l,h}qdq zmm_dst, zmm_src1, zmm_src2`
    pub fn vpunpcklqdq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0x6C);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vpunpckhqdq_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(0x6D);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX-512 packed 64-bit logical right shift: `vpsrlq zmm_dst, zmm_src, imm8` (`EVEX.512.66.0F.W1 73 /2 ib`)
    pub fn vpsrlq_imm_zmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.evex_reg(1, 1, 2, true, 2, dst, src, 0, false);
        self.emit(0x73);
        self.emit(0xC0 | (2 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// AVX-512 packed 64-bit logical left shift: `vpsllq zmm_dst, zmm_src, imm8` (`EVEX.512.66.0F.W1 73 /6 ib`)
    pub fn vpsllq_imm_zmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.evex_reg(1, 1, 2, true, 6, dst, src, 0, false);
        self.emit(0x73);
        self.emit(0xC0 | (6 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// AVX-512 GPR broadcast: `vpbroadcastq zmm_dst, r64` (`EVEX.512.66.0F38.W1 7C /r`)
    pub fn vpbroadcastq_zmm_r64(&mut self, dst: u8, src: Reg) {
        self.evex_reg(2, 1, 2, true, dst, 0, src as u8, 0, false);
        self.emit(0x7C);
        self.emit(0xC0 | ((dst & 7) << 3) | src.lo());
    }

    // ---- 128-bit SSE2 / SSSE3 / SHA-NI (`xmm0..xmm15`) ----

    pub fn movdqu_load_disp_xmm(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x6F);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movdqu_store_disp_xmm(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x7F);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    pub fn movdqu_load_sib_disp_xmm(&mut self, xmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x6F);
        self.emit_mem_sib(xmm & 7, base, idx, 1, disp);
    }
    pub fn movdqu_store_sib_disp_xmm(&mut self, base: Reg, idx: Reg, disp: i32, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x7F);
        self.emit_mem_sib(xmm & 7, base, idx, 1, disp);
    }
    pub fn movdqa_rr_xmm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x6F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SSE2 bitwise XOR: `pxor dst, src` (`66 [REX] 0F EF /r`)
    pub fn pxor_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0xEF);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SSE2 bitwise AND: `pand dst, src` (`66 [REX] 0F DB /r`)
    pub fn pand_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0xDB);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SSE2 bitwise OR: `por dst, src` (`66 [REX] 0F EB /r`)
    pub fn por_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0xEB);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SSE2 packed 64-bit shift left: `psllq dst, imm8` (`66 [REX] 0F 73 /6 ib`)
    pub fn psllq_imm_xmm(&mut self, dst: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, 0, 0, (dst >> 3) & 1);
        self.emit(0x0F); self.emit(0x73);
        self.emit(0xC0 | (6 << 3) | (dst & 7));
        self.emit(imm8);
    }
    /// SSE2 packed 64-bit shift right logical: `psrlq dst, imm8` (`66 [REX] 0F 73 /2 ib`)
    pub fn psrlq_imm_xmm(&mut self, dst: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, 0, 0, (dst >> 3) & 1);
        self.emit(0x0F); self.emit(0x73);
        self.emit(0xC0 | (2 << 3) | (dst & 7));
        self.emit(imm8);
    }
    /// Wave-23 (#7): Hardware AES-NI standard encryption round: `aesenc dst, src` (`66 [REX] 0F 38 DC /r`)
    pub fn aesenc_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0xDC);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// Wave-23 (#7): Hardware AES-NI final encryption round: `aesenclast dst, src` (`66 [REX] 0F 38 DD /r`)
    pub fn aesenclast_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0xDD);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// Wave-23 (#7): Hardware AES-NI round-key assist: `aeskeygenassist dst, src, imm8` (`66 [REX] 0F 3A DF /r ib`)
    pub fn aeskeygenassist_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x3A); self.emit(0xDF);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    /// SSE2 byte-shift right: `psrldq dst, imm8` (`66 [REX] 0F 73 /3 ib`)
    pub fn psrldq_xmm(&mut self, dst: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, 0, 0, (dst >> 3) & 1);
        self.emit(0x0F); self.emit(0x73);
        self.emit(0xC0 | (3 << 3) | (dst & 7));
        self.emit(imm8);
    }
    /// SSE2 byte-shift left: `pslldq dst, imm8` (`66 [REX] 0F 73 /7 ib`)
    pub fn pslldq_xmm(&mut self, dst: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, 0, 0, (dst >> 3) & 1);
        self.emit(0x0F); self.emit(0x73);
        self.emit(0xC0 | (7 << 3) | (dst & 7));
        self.emit(imm8);
    }
    /// `rep stosb` (`F3 AA`) — zero/fill `rcx` bytes at `[rdi]` with `al`
    pub fn rep_stosb(&mut self) {
        self.emit(0xF3);
        self.emit(0xAA);
    }
    /// SSE2 8-byte exact-width load: `movq xmm, qword ptr [base + disp]` (`F3 [REX] 0F 7E /r`)
    pub fn movq_load_xmm(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.emit(0xF3);
        if xmm >= 8 || base.hi() != 0 {
            self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        }
        self.emit(0x0F); self.emit(0x7E);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    /// SSE2 8-byte exact-width store: `movq qword ptr [base + disp], xmm` (`66 [REX] 0F D6 /r`)
    pub fn movq_store_xmm(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.emit(0x66);
        if xmm >= 8 || base.hi() != 0 {
            self.rex(false, (xmm >> 3) & 1, 0, base.hi());
        }
        self.emit(0x0F); self.emit(0xD6);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    /// SSE4.1 8-byte register insert: `pinsrq xmm, r64, imm8` (`66 REX.W 0F 3A 22 /r ib`)
    pub fn pinsrq_r64_xmm(&mut self, xmm: u8, r: Reg, imm8: u8) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, r.hi());
        self.emit(0x0F); self.emit(0x3A); self.emit(0x22);
        self.emit(0xC0 | ((xmm & 7) << 3) | r.lo());
        self.emit(imm8);
    }
    /// SSE4.1 8-byte memory insert: `pinsrq xmm, qword ptr [base + disp], imm8` (`66 REX.W 0F 3A 22 /r ib`)
    pub fn pinsrq_load_xmm(&mut self, xmm: u8, base: Reg, disp: i32, imm8: u8) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x3A); self.emit(0x22);
        self.emit_mem_disp(xmm & 7, base, disp);
        self.emit(imm8);
    }
    /// SSE4.1 8-byte memory extract: `pextrq qword ptr [base + disp], xmm, imm8` (`66 REX.W 0F 3A 16 /r ib`)
    pub fn pextrq_store_xmm(&mut self, base: Reg, disp: i32, xmm: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(true, (xmm >> 3) & 1, 0, base.hi());
        self.emit(0x0F); self.emit(0x3A); self.emit(0x16);
        self.emit_mem_disp(xmm & 7, base, disp);
        self.emit(imm8);
    }
    pub fn pshufb_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0x00);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn pshufd_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x70);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    pub fn palignr_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x3A); self.emit(0x0F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    pub fn paddd_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0xFE);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn punpcklqdq_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x6C);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn punpckhqdq_xmm(&mut self, dst: u8, src: u8) {
        self.emit(0x66);
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x6D);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SHA-NI: `sha256rnds2 xmm_dst, xmm_src, <xmm0>` (`NP [REX] 0F 38 CB /r` — MUST NOT have `0x66`!)
    pub fn sha256rnds2_xmm(&mut self, dst: u8, src: u8) {
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0xCB);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SHA-NI: `sha256msg1 xmm_dst, xmm_src` (`NP [REX] 0F 38 CC /r` — MUST NOT have `0x66`!)
    pub fn sha256msg1_xmm(&mut self, dst: u8, src: u8) {
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0xCC);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// SHA-NI: `sha256msg2 xmm_dst, xmm_src` (`NP [REX] 0F 38 CD /r` — MUST NOT have `0x66`!)
    pub fn sha256msg2_xmm(&mut self, dst: u8, src: u8) {
        self.rex(false, (dst >> 3) & 1, 0, (src >> 3) & 1);
        self.emit(0x0F); self.emit(0x38); self.emit(0xCD);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    // ---- AVX2 256-bit VEX Unaligned Integer Moves ----

    pub fn vmovdqu_load_disp_ymm(&mut self, ymm: u8, base: Reg, disp: i32) {
        self.vex3(1, 2, true, false, ymm, 0, 0, base as u8);
        self.emit(0x6F);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vmovdqu_store_disp_ymm(&mut self, base: Reg, disp: i32, ymm: u8) {
        self.vex3(1, 2, true, false, ymm, 0, 0, base as u8);
        self.emit(0x7F);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vmovdqu_load_sib_disp_ymm(&mut self, ymm: u8, base: Reg, idx: Reg, disp: i32) {
        self.vex3(1, 2, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x6F);
        self.emit_mem_sib(ymm & 7, base, idx, 1, disp);
    }
    pub fn vmovdqu_store_sib_disp_ymm(&mut self, base: Reg, idx: Reg, disp: i32, ymm: u8) {
        self.vex3(1, 2, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x7F);
        self.emit_mem_sib(ymm & 7, base, idx, 1, disp);
    }

    /// `vsqrtps dst, src` (EVEX.512.0F.W0 51 /r)
    pub fn vsqrtps_zmm(&mut self, dst: u8, src: u8) {
        self.evex_reg(1, 0, 2, false, dst, 0, src, 0, false);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// `vcmpps k_dst, zmm1, zmm2, imm8` (EVEX.512.0F.W0 C2 /r ib) (imm8: 1 = LT_OS, 2 = LE_OS, 0 = EQ_OQ)
    pub fn vcmpps_k_zmm(&mut self, k_dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.evex_reg(1, 0, 2, false, k_dst, src1, src2, 0, false);
        self.emit(0xC2);
        self.emit(0xC0 | ((k_dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// Masked register move `vmovaps dst{k}, src` (EVEX.512.0F.W0 28 /r) for branchless `simd::select`!
    pub fn vmovaps_masked_zmm(&mut self, dst: u8, src: u8, opmask: u8) {
        self.evex_reg(1, 0, 2, false, dst, 0, src, opmask, false);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// AVX-512 integer 32-bit ops (`vpaddd` 0xFE, `vpsubd` 0xFA, `vpandd` 0xDB, `vpord` 0xEB, `vpxord` 0xEF)
    pub fn vpi32_bin_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vpmulld dst, src1, src2` (EVEX.512.66.0F38.W0 40 /r)
    pub fn vpmulld_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0x40);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vmovdqu32 zmm, [base + idx*4]` (EVEX.512.F3.0F.W0 6F /r) / store (0x7F)
    pub fn vmovdqu32_load_sib_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, opmask: u8, zeroing: bool) {
        self.evex(1, 2, 2, false, zmm, 0, idx as u8, base as u8, opmask, zeroing);
        self.emit(0x6F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 4, 0, 64);
    }
    pub fn vmovdqu32_store_sib_zmm(&mut self, base: Reg, idx: Reg, zmm: u8, opmask: u8) {
        self.evex(1, 2, 2, false, zmm, 0, idx as u8, base as u8, opmask, false);
        self.emit(0x7F);
        self.emit_evex_mem_sib(zmm & 7, base, idx, 4, 0, 64);
    }

    // ---- AVX2 256-bit VEX Equivalents (for `--cpu avx2` / EPYC 50.55) ----

    pub fn vmov_load_sib_scale_ymm(&mut self, ymm: u8, base: Reg, idx: Reg, scale: u8, disp: i32) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.vex3(1, 0, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x10);
        self.emit_mem_sib(ymm & 7, base, idx, scale, disp);
        Ok(())
    }
    pub fn vmov_store_sib_scale_ymm(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, ymm: u8) -> Result<(), String> {
        if !matches!(scale, 1 | 2 | 4 | 8) {
            return Err(format!("invalid x86 SIB scale {}", scale));
        }
        self.vex3(1, 0, true, false, ymm, 0, idx as u8, base as u8);
        self.emit(0x11);
        self.emit_mem_sib(ymm & 7, base, idx, scale, disp);
        Ok(())
    }
    pub fn vmovups_load_sib_disp_ymm(&mut self, ymm: u8, base: Reg, idx: Reg, disp: i32) {
        let _ = self.vmov_load_sib_scale_ymm(ymm, base, idx, 4, disp);
    }
    pub fn vmovups_store_sib_disp_ymm(&mut self, base: Reg, idx: Reg, disp: i32, ymm: u8) {
        let _ = self.vmov_store_sib_scale_ymm(base, idx, 4, disp, ymm);
    }
    /// F17: AVX2 integer 32-bit YMM ops (`vpaddd` 0xFE, `vpsubd` 0xFA, `vpand` 0xDB, `vpor` 0xEB, `vpxor` 0xEF)
    pub fn vpi32_bin_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// F17: AVX2 `vpmulld ymm, ymm1, ymm2` (VEX.256.66.0F38.WIG 40 /r)
    pub fn vpmulld_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(0x40);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vmovups_load_sib_ymm(&mut self, ymm: u8, base: Reg, idx: Reg) {
        self.vmovups_load_sib_disp_ymm(ymm, base, idx, 0);
    }
    pub fn vmovups_store_sib_ymm(&mut self, base: Reg, idx: Reg, ymm: u8) {
        self.vmovups_store_sib_disp_ymm(base, idx, 0, ymm);
    }
    pub fn vmovups_load_disp_ymm(&mut self, ymm: u8, base: Reg, disp: i32) {
        self.vex3(1, 0, true, false, ymm, 0, 0, base as u8);
        self.emit(0x10);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vmovups_store_disp_ymm(&mut self, base: Reg, disp: i32, ymm: u8) {
        self.vex3(1, 0, true, false, ymm, 0, 0, base as u8);
        self.emit(0x11);
        self.emit_mem_disp(ymm & 7, base, disp);
    }
    pub fn vbroadcastss_ymm(&mut self, dst_ymm: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst_ymm, 0, 0, src_xmm);
        self.emit(0x18);
        self.emit(0xC0 | ((dst_ymm & 7) << 3) | (src_xmm & 7));
    }
    pub fn vps_bin_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vmovaps_rr_ymm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.vex3(1, 0, true, false, dst, 0, 0, src);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn vfma_ps_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vfmadd132ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0x98, dst, src1, src2); }
    pub fn vfmadd213ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xA8, dst, src1, src2); }
    pub fn vfmadd231ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xB8, dst, src1, src2); }
    pub fn vfmsub132ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0x9A, dst, src1, src2); }
    pub fn vfmsub213ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xAA, dst, src1, src2); }
    pub fn vfmsub231ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xBA, dst, src1, src2); }
    pub fn vfnmadd132ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0x9C, dst, src1, src2); }
    pub fn vfnmadd213ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xAC, dst, src1, src2); }
    pub fn vfnmadd231ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xBC, dst, src1, src2); }
    /// AVX2 complex interleaved FMA `vfmaddsub231ps ymm_dst, ymm_src1, ymm_src2` (`VEX.256.66.0F38.W0 B6 /r`).
    pub fn vfmaddsub231ps_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_ps_ymm(0xB6, dst, src1, src2); }
    pub fn vsqrtps_ymm(&mut self, dst: u8, src: u8) {
        self.vex3(1, 0, true, false, dst, 0, 0, src);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    pub fn vextractf32x4(&mut self, dst_xmm: u8, src_zmm: u8, lane_quad: u8) {
        // EVEX.512.66.0F3A.W0 19 /r ib (dst is r/m!; must use evex_reg so EVEX.X = ~dst_xmm[4] for xmm16..xmm31)
        self.evex_reg(3, 1, 2, false, src_zmm, 0, dst_xmm, 0, false);
        self.emit(0x19);
        self.emit(0xC0 | ((src_zmm & 7) << 3) | (dst_xmm & 7));
        self.emit(lane_quad & 3);
    }
    pub fn vextractf128(&mut self, dst_xmm: u8, src_ymm: u8, half: u8) {
        self.vex3(3, 1, true, false, src_ymm, 0, 0, dst_xmm);
        self.emit(0x19);
        self.emit(0xC0 | ((src_ymm & 7) << 3) | (dst_xmm & 7));
        self.emit(half & 1);
    }
    pub fn vaddps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0x58);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vhaddps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 3, false, false, dst, src1, 0, src2);
        self.emit(0x7C);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// Horizontal sum of 16-lane `f32` ZMM (`src_zmm`) into `xmm_dst` (uses `xmm_tmp` scratch)
    pub fn hsum_f32_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 3);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
    }
    pub fn vmaxps_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0x5F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vshufps_xmm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.vex3(1, 0, false, false, dst, src1, 0, src2);
        self.emit(0xC6);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }
    /// F18: Horizontal max of 16-lane `f32` ZMM (`src_zmm`) into `xmm_dst`
    pub fn hmax_f32_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 3);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0x4E); // swap high/low 64b
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0xB1); // swap adjacent 32b
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// F18: Horizontal max of 8-lane `f32` YMM (`src_ymm`) into `xmm_dst`
    pub fn hmax_f32_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0x4E);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vshufps_xmm(tmp_xmm, dst_xmm, dst_xmm, 0xB1);
        self.vmaxps_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// Horizontal sum of 8-lane `f32` YMM (`src_ymm`) into `xmm_dst`
    pub fn hsum_f32_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vaddps_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
        self.vhaddps_xmm(dst_xmm, dst_xmm, dst_xmm);
    }

    // ---- v0.9 (#7): AVX2 256-bit YMM & VEX.128 XMM Integer/Shuffle Encoders (ChaCha20/AEAD) ----

    /// `vpshufb dst, src1, src2` (VEX.256.66.0F38.WIG 00 /r)
    pub fn vpshufb_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(0x00);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vpshufb dst, src1, src2` (VEX.128.66.0F38.WIG 00 /r)
    pub fn vpshufb_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, false, false, dst, src1, 0, src2);
        self.emit(0x00);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vpslld dst, src, imm8` (VEX.256.66.0F.WIG 72 /6 ib; dst in vvvv, src in r/m)
    pub fn vpslld_imm_ymm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, true, false, 0, dst, 0, src);
        self.emit(0x72);
        self.emit(0xC0 | (6 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vpsrld dst, src, imm8` (VEX.256.66.0F.WIG 72 /2 ib; dst in vvvv, src in r/m)
    pub fn vpsrld_imm_ymm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, true, false, 0, dst, 0, src);
        self.emit(0x72);
        self.emit(0xC0 | (2 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vpslld dst, src, imm8` (VEX.128.66.0F.WIG 72 /6 ib)
    pub fn vpslld_imm_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, false, false, 0, dst, 0, src);
        self.emit(0x72);
        self.emit(0xC0 | (6 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vpsrld dst, src, imm8` (VEX.128.66.0F.WIG 72 /2 ib)
    pub fn vpsrld_imm_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, false, false, 0, dst, 0, src);
        self.emit(0x72);
        self.emit(0xC0 | (2 << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vpshufd dst, src, imm8` (VEX.256.66.0F.WIG 70 /r ib)
    pub fn vpshufd_ymm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, true, false, dst, 0, 0, src);
        self.emit(0x70);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vpshufd dst, src, imm8` (VEX.128.66.0F.WIG 70 /r ib)
    pub fn vpshufd_xmm(&mut self, dst: u8, src: u8, imm8: u8) {
        self.vex3(1, 1, false, false, dst, 0, 0, src);
        self.emit(0x70);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
        self.emit(imm8);
    }
    /// `vbroadcasti128 ymm, [base + disp]` (VEX.256.66.0F38.W0 5A /r)
    pub fn vbroadcasti128_ymm(&mut self, dst_ymm: u8, base: Reg, disp: i32) {
        self.vex3(2, 1, true, false, dst_ymm, 0, 0, base as u8);
        self.emit(0x5A);
        self.emit_mem_disp(dst_ymm & 7, base, disp);
    }
    /// `vperm2i128 dst, src1, src2, imm8` (VEX.256.66.0F3A.W0 46 /r ib)
    pub fn vperm2i128_ymm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.vex3(3, 1, true, false, dst, src1, 0, src2);
        self.emit(0x46);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }
    /// `vinserti128 dst, src1, src2_xmm, imm8` (VEX.256.66.0F3A.W0 38 /r ib)
    pub fn vinserti128_ymm(&mut self, dst: u8, src1: u8, src2_xmm: u8, imm8: u8) {
        self.vex3(3, 1, true, false, dst, src1, 0, src2_xmm);
        self.emit(0x38);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2_xmm & 7));
        self.emit(imm8 & 1);
    }
    /// VEX.128 integer 32-bit XMM ops (`vpaddd` 0xFE, `vpand` 0xDB, `vpor` 0xEB, `vpxor` 0xEF)
    pub fn vpi32_bin_xmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, false, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// `vmovdqa dst, src` (VEX.256.66.0F.WIG 6F /r)
    pub fn vmovdqa_rr_ymm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.vex3(1, 1, true, false, dst, 0, 0, src);
        self.emit(0x6F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// `vmovdqa dst, src` (VEX.128.66.0F.WIG 6F /r)
    pub fn vmovdqa_rr_xmm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.vex3(1, 1, false, false, dst, 0, 0, src);
        self.emit(0x6F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }
    /// `vmovdqu xmm, [base + disp]` (VEX.128.F3.0F.WIG 6F /r)
    pub fn vmovdqu_load_disp_xmm(&mut self, xmm: u8, base: Reg, disp: i32) {
        self.vex3(1, 2, false, false, xmm, 0, 0, base as u8);
        self.emit(0x6F);
        self.emit_mem_disp(xmm & 7, base, disp);
    }
    /// `vmovdqu [base + disp], xmm` (VEX.128.F3.0F.WIG 7F /r)
    pub fn vmovdqu_store_disp_xmm(&mut self, base: Reg, disp: i32, xmm: u8) {
        self.vex3(1, 2, false, false, xmm, 0, 0, base as u8);
        self.emit(0x7F);
        self.emit_mem_disp(xmm & 7, base, disp);
    }

    // ---- v0.11 (X86-013 / #37 / BLAS): AVX-512 & AVX2 `f64` + Compare + Blend + ZMM Reg-Move ----

    /// AVX-512 register-register move: `vmovaps zmm_dst, zmm_src` (`EVEX.512.0F.W0 28 /r`)
    pub fn vmovaps_rr_zmm(&mut self, dst: u8, src: u8) {
        if dst == src { return; }
        self.evex_reg(1, 0, 2, false, dst, 0, src, 0, false);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// AVX-512 masked `f64` move: `vmovapd zmm_dst{k}, zmm_src` (`EVEX.512.66.0F.W1 28 /r`)
    pub fn vmovapd_masked_zmm(&mut self, dst: u8, src: u8, opmask: u8) {
        self.evex_reg(1, 1, 2, true, dst, 0, src, opmask, false);
        self.emit(0x28);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// `vbroadcastsd zmm, xmm` (`EVEX.512.66.0F38.W1 19 /r`)
    pub fn vbroadcastsd_zmm(&mut self, dst_zmm: u8, src_xmm: u8) {
        self.evex_reg(2, 1, 2, true, dst_zmm, 0, src_xmm, 0, false);
        self.emit(0x19);
        self.emit(0xC0 | ((dst_zmm & 7) << 3) | (src_xmm & 7));
    }

    /// 3-operand AVX-512F `f64` op: `vaddpd(0x58)`, `vsubpd(0x5C)`, `vmulpd(0x59)`, `vdivpd(0x5E)`, `vminpd(0x5D)`, `vmaxpd(0x5F)`
    pub fn vpd_bin_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(1, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// AVX-512 `f64` FMA (`EVEX.512.66.0F38.W1 opc /r`)
    pub fn vfma_pd_zmm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, true, dst, src1, src2, 0, false);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vfmadd231pd_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_pd_zmm(0xB8, dst, src1, src2); }
    /// AVX-512 complex interleaved FMA `vfmaddsub231pd zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F38.W1 B6 /r`).
    pub fn vfmaddsub231pd_zmm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_pd_zmm(0xB6, dst, src1, src2); }

    /// `vsqrtpd zmm_dst, zmm_src` (`EVEX.512.66.0F.W1 51 /r`)
    pub fn vsqrtpd_zmm(&mut self, dst: u8, src: u8) {
        self.evex_reg(1, 1, 2, true, dst, 0, src, 0, false);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// `vcmppd k_dst, zmm1, zmm2, imm8` (`EVEX.512.66.0F.W1 C2 /r ib`)
    pub fn vcmppd_k_zmm(&mut self, k_dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.evex_reg(1, 1, 2, true, k_dst & 7, src1, src2, 0, false);
        self.emit(0xC2);
        self.emit(0xC0 | ((k_dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// `vbroadcastsd ymm, xmm` (`VEX.256.66.0F38.W0 19 /r`)
    pub fn vbroadcastsd_ymm(&mut self, dst_ymm: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst_ymm, 0, 0, src_xmm);
        self.emit(0x19);
        self.emit(0xC0 | ((dst_ymm & 7) << 3) | (src_xmm & 7));
    }

    /// 3-operand AVX2 `f64` op (`VEX.256.66.0F.WIG opc /r`)
    pub fn vpd_bin_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// AVX2 `f64` FMA (`VEX.256.66.0F38.W1 opc /r`)
    pub fn vfma_pd_ymm(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, true, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vfmadd231pd_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_pd_ymm(0xB8, dst, src1, src2); }
    /// AVX2 complex interleaved FMA `vfmaddsub231pd ymm_dst, ymm_src1, ymm_src2` (`VEX.256.66.0F38.W1 B6 /r`).
    pub fn vfmaddsub231pd_ymm(&mut self, dst: u8, src1: u8, src2: u8) { self.vfma_pd_ymm(0xB6, dst, src1, src2); }

    /// `vsqrtpd ymm_dst, ymm_src` (`VEX.256.66.0F.WIG 51 /r`)
    pub fn vsqrtpd_ymm(&mut self, dst: u8, src: u8) {
        self.vex3(1, 1, true, false, dst, 0, 0, src);
        self.emit(0x51);
        self.emit(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    /// v0.11 (#37): AVX2 `vcmpps ymm_dst, ymm1, ymm2, imm8` (`VEX.256.0F.WIG C2 /r ib`)
    pub fn vcmpps_ymm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.vex3(1, 0, true, false, dst, src1, 0, src2);
        self.emit(0xC2);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// v0.11 (#37): AVX2 `vmovmskps r32, ymm_src` (`VEX.256.0F.WIG 50 /r`, zero-extends to r64!)
    pub fn vmovmskps_ymm(&mut self, dst: Reg, src_ymm: u8) {
        self.vex3(1, 0, true, false, dst as u8, 0, 0, src_ymm);
        self.emit(0x50);
        self.emit(0xC0 | (dst.lo() << 3) | (src_ymm & 7));
    }

    /// v0.11 (#37): AVX2 `vcmppd ymm_dst, ymm1, ymm2, imm8` (`VEX.256.66.0F.WIG C2 /r ib`)
    pub fn vcmppd_ymm(&mut self, dst: u8, src1: u8, src2: u8, imm8: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(0xC2);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit(imm8);
    }

    /// v0.11 (#37): AVX2 `vmovmskpd r32, ymm_src` (`VEX.256.66.0F.WIG 50 /r`, zero-extends to r64!)
    pub fn vmovmskpd_ymm(&mut self, dst: Reg, src_ymm: u8) {
        self.vex3(1, 1, true, false, dst as u8, 0, 0, src_ymm);
        self.emit(0x50);
        self.emit(0xC0 | (dst.lo() << 3) | (src_ymm & 7));
    }

    /// AVX2 `vpmovzxbd ymm_dst, xmm_src` (`VEX.256.66.0F38.WIG 31 /r`)
    pub fn vpmovzxbd_ymm(&mut self, dst: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst, 0, 0, src_xmm);
        self.emit(0x31);
        self.emit(0xC0 | ((dst & 7) << 3) | (src_xmm & 7));
    }
    /// AVX2 `vpmovzxbq ymm_dst, xmm_src` (`VEX.256.66.0F38.WIG 32 /r`)
    pub fn vpmovzxbq_ymm(&mut self, dst: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst, 0, 0, src_xmm);
        self.emit(0x32);
        self.emit(0xC0 | ((dst & 7) << 3) | (src_xmm & 7));
    }
    /// AVX2 `vpcmpeqd ymm_dst, ymm1, ymm2` (`VEX.256.66.0F.WIG 76 /r`)
    pub fn vpcmpeqd_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, true, false, dst, src1, 0, src2);
        self.emit(0x76);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX2 `vpcmpeqq ymm_dst, ymm1, ymm2` (`VEX.256.66.0F38.WIG 29 /r`)
    pub fn vpcmpeqq_ymm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, true, false, dst, src1, 0, src2);
        self.emit(0x29);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX2 `vblendvps ymm_dst, ymm1, ymm2, ymm3` (`VEX.256.66.0F3A.W0 4A /r /is4`)
    pub fn vblendvps_ymm(&mut self, dst: u8, src1: u8, src2: u8, mask_ymm: u8) {
        self.vex3(3, 1, true, false, dst, src1, 0, src2);
        self.emit(0x4A);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit((mask_ymm & 0xF) << 4);
    }
    /// AVX2 `vblendvpd ymm_dst, ymm1, ymm2, ymm3` (`VEX.256.66.0F3A.W0 4B /r /is4`)
    pub fn vblendvpd_ymm(&mut self, dst: u8, src1: u8, src2: u8, mask_ymm: u8) {
        self.vex3(3, 1, true, false, dst, src1, 0, src2);
        self.emit(0x4B);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
        self.emit((mask_ymm & 0xF) << 4);
    }

    pub fn vaddpd_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, false, false, dst, src1, 0, src2);
        self.emit(0x58);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vmaxpd_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, false, false, dst, src1, 0, src2);
        self.emit(0x5F);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    pub fn vunpckhpd_xmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.vex3(1, 1, false, false, dst, src1, 0, src2);
        self.emit(0x15);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// Horizontal sum of 4-lane `f64` YMM matching `ref_eval::hsum_f64_exact` bit-for-bit: `(v0+v2)+(v1+v3)`.
    pub fn hsum_f64_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vaddpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vunpckhpd_xmm(tmp_xmm, dst_xmm, dst_xmm);
        self.vaddpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// Horizontal max of 4-lane `f64` YMM matching `ref_eval::hmax_f64_exact` bit-for-bit.
    pub fn hmax_f64_ymm(&mut self, dst_xmm: u8, src_ymm: u8, tmp_xmm: u8) {
        self.vextractf128(dst_xmm, src_ymm, 0);
        self.vextractf128(tmp_xmm, src_ymm, 1);
        self.vmaxpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vunpckhpd_xmm(tmp_xmm, dst_xmm, dst_xmm);
        self.vmaxpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// Horizontal sum of 8-lane `f64` ZMM matching `ref_eval::hsum_f64_exact` bit-for-bit (pure AVX-512F!).
    pub fn hsum_f64_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8, tmp2_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vaddpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vextractf32x4(tmp2_xmm, src_zmm, 3);
        self.vaddpd_xmm(tmp_xmm, tmp_xmm, tmp2_xmm);
        self.vaddpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vunpckhpd_xmm(tmp_xmm, dst_xmm, dst_xmm);
        self.vaddpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }
    /// Horizontal max of 8-lane `f64` ZMM matching `ref_eval::hmax_f64_exact` bit-for-bit (pure AVX-512F!).
    pub fn hmax_f64_zmm(&mut self, dst_xmm: u8, src_zmm: u8, tmp_xmm: u8, tmp2_xmm: u8) {
        self.vextractf32x4(dst_xmm, src_zmm, 0);
        self.vextractf32x4(tmp_xmm, src_zmm, 2);
        self.vmaxpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vextractf32x4(tmp_xmm, src_zmm, 1);
        self.vextractf32x4(tmp2_xmm, src_zmm, 3);
        self.vmaxpd_xmm(tmp_xmm, tmp_xmm, tmp2_xmm);
        self.vmaxpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
        self.vunpckhpd_xmm(tmp_xmm, dst_xmm, dst_xmm);
        self.vmaxpd_xmm(dst_xmm, dst_xmm, tmp_xmm);
    }

    // =========================================================================
    // Wave-14 (v0.13 #8): Hardware Atomics (`mfence`, `pause`, `lock xadd`, `lock cmpxchg`)
    // & Low-Precision AI-GEMM (`F16C`, `AVX512_VNNI`, `AVX512_BF16`) Encoders
    // =========================================================================

    /// Full memory barrier `mfence` (`0F AE F0`)
    pub fn mfence(&mut self) {
        self.emit(0x0F); self.emit(0xAE); self.emit(0xF0);
    }
    /// Spin-wait hint `pause` (`F3 90`)
    pub fn pause(&mut self) {
        self.emit(0xF3); self.emit(0x90);
    }
    /// Atomic fetch-add `lock xadd dword ptr [base + disp], reg32` (`F0 [REX] 0F C1 /r`)
    pub fn lock_xadd_m32(&mut self, base: Reg, disp: i32, reg: Reg) {
        self.emit(0xF0);
        self.rex(false, reg.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0xC1);
        self.emit_mem_disp(reg.lo(), base, disp);
    }
    /// Atomic fetch-add `lock xadd qword ptr [base + disp], reg64` (`F0 REX.W 0F C1 /r`)
    pub fn lock_xadd_m64(&mut self, base: Reg, disp: i32, reg: Reg) {
        self.emit(0xF0);
        self.rex(true, reg.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0xC1);
        self.emit_mem_disp(reg.lo(), base, disp);
    }
    /// Atomic CAS `lock cmpxchg dword ptr [base + disp], desired32` (expected in EAX, old returned in EAX)
    pub fn lock_cmpxchg_m32(&mut self, base: Reg, disp: i32, desired: Reg) {
        self.emit(0xF0);
        self.rex(false, desired.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0xB1);
        self.emit_mem_disp(desired.lo(), base, disp);
    }
    /// Atomic CAS `lock cmpxchg qword ptr [base + disp], desired64` (expected in RAX, old returned in RAX)
    pub fn lock_cmpxchg_m64(&mut self, base: Reg, disp: i32, desired: Reg) {
        self.emit(0xF0);
        self.rex(true, desired.hi(), 0, base.hi());
        self.emit(0x0F); self.emit(0xB1);
        self.emit_mem_disp(desired.lo(), base, disp);
    }
    /// F16C: `vcvtph2ps ymm_dst, xmm_src` (`VEX.256.66.0F38.W0 13 /r`) — 8×f16 -> 8×f32
    pub fn vcvtph2ps_ymm_xmm(&mut self, dst_ymm: u8, src_xmm: u8) {
        self.vex3(2, 1, true, false, dst_ymm, 0, 0, src_xmm);
        self.emit(0x13);
        self.emit(0xC0 | ((dst_ymm & 7) << 3) | (src_xmm & 7));
    }
    /// F16C: `vcvtps2ph xmm_dst, ymm_src, imm8` (`VEX.256.66.0F3A.W0 1D /r ib`) — 8×f32 -> 8×f16
    pub fn vcvtps2ph_xmm_ymm(&mut self, dst_xmm: u8, src_ymm: u8, imm8: u8) {
        self.vex3(3, 1, true, false, src_ymm, 0, 0, dst_xmm);
        self.emit(0x1D);
        self.emit(0xC0 | ((src_ymm & 7) << 3) | (dst_xmm & 7));
        self.emit(imm8);
    }
    /// AVX512_VNNI: `vpdpbusd zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.66.0F38.W0 50 /r`) — 16×(4×u8·i8 + i32)
    pub fn vpdpbusd_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 1, 2, false, dst, src1, src2, 0, false);
        self.emit(0x50);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }
    /// AVX512_BF16: `vdpbf16ps zmm_dst, zmm_src1, zmm_src2` (`EVEX.512.F3.0F38.W0 52 /r`) — 16×(2×bf16·bf16 + f32)
    pub fn vdpbf16ps_zmm(&mut self, dst: u8, src1: u8, src2: u8) {
        self.evex_reg(2, 2, 2, false, dst, src1, src2, 0, false);
        self.emit(0x52);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    // =========================================================================
    // Wave-27 (`X86-027`): f64 Masked ZMM Load/Store, FMA PD/SD, Fused EVEX
    // Memory Broadcast (`vbroadcastss/sd zmm, [mem]`), BMI1 `andn`, SIB+disp32
    // =========================================================================

    /// `vmovupd zmm{k}{z}, [base + idx*scale + disp]` (`EVEX.512.66.0F.W1 10 /r`)
    pub fn vmovpd_load_sib_scale_zmm(&mut self, zmm: u8, base: Reg, idx: Reg, scale: u8, disp: i32, aligned64: bool, opmask: u8, zeroing: bool) {
        self.evex(1, 1, 2, true, zmm, 0, idx as u8, base as u8, opmask, zeroing);
        self.emit(if aligned64 { 0x28 } else { 0x10 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
    }

    /// `vmovupd [base + idx*scale + disp]{k}, zmm` (`EVEX.512.66.0F.W1 11 /r`)
    pub fn vmovpd_store_sib_scale_zmm(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, zmm: u8, aligned64: bool, opmask: u8) {
        self.evex(1, 1, 2, true, zmm, 0, idx as u8, base as u8, opmask, false);
        self.emit(if aligned64 { 0x29 } else { 0x11 });
        self.emit_evex_mem_sib(zmm & 7, base, idx, scale, disp, 64);
    }

    /// Scalar FMA SD (`VEX.LIG.66.0F38.W1 opc /r`, opc = 0x99/0xA9/0xB9/0x9B/0xAB/0xBB/0x9D/0xAD/0xBD)
    pub fn vfma_sd(&mut self, opcode: u8, dst: u8, src1: u8, src2: u8) {
        self.vex3(2, 1, false, true, dst, src1, 0, src2);
        self.emit(opcode);
        self.emit(0xC0 | ((dst & 7) << 3) | (src2 & 7));
    }

    /// 1-uop EVEX memory broadcast `vbroadcastss zmm, dword ptr [base + idx*4 + disp]`
    pub fn vbroadcastss_mem_sib_zmm(&mut self, dst_zmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.evex(2, 1, 2, false, dst_zmm, 0, idx as u8, base as u8, 0, false);
        self.emit(0x18);
        self.emit_evex_mem_sib(dst_zmm & 7, base, idx, 4, disp, 4);
    }

    /// 1-uop EVEX memory broadcast `vbroadcastss zmm, dword ptr [base + disp]`
    pub fn vbroadcastss_mem_disp_zmm(&mut self, dst_zmm: u8, base: Reg, disp: i32) {
        self.evex(2, 1, 2, false, dst_zmm, 0, 0, base as u8, 0, false);
        self.emit(0x18);
        self.emit_evex_mem_disp(dst_zmm & 7, base, disp, 4);
    }

    /// 1-uop EVEX memory broadcast `vbroadcastsd zmm, qword ptr [base + idx*8 + disp]`
    pub fn vbroadcastsd_mem_sib_zmm(&mut self, dst_zmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.evex(2, 1, 2, true, dst_zmm, 0, idx as u8, base as u8, 0, false);
        self.emit(0x19);
        self.emit_evex_mem_sib(dst_zmm & 7, base, idx, 8, disp, 8);
    }

    /// 1-uop EVEX memory broadcast `vbroadcastsd zmm, qword ptr [base + disp]`
    pub fn vbroadcastsd_mem_disp_zmm(&mut self, dst_zmm: u8, base: Reg, disp: i32) {
        self.evex(2, 1, 2, true, dst_zmm, 0, 0, base as u8, 0, false);
        self.emit(0x19);
        self.emit_evex_mem_disp(dst_zmm & 7, base, disp, 8);
    }

    /// BMI1 `andn dst, src1, src2`: `dst = (~src1) & src2` (`VEX.LZ.0F38.W0/W1 F2 /r`)
    pub fn andn_rr(&mut self, dst: Reg, src1: Reg, src2: Reg, w64: bool) {
        self.vex3(2, 0, false, w64, dst as u8, src1 as u8, 0, src2 as u8);
        self.emit(0xF2);
        self.emit(0xC0 | (dst.lo() << 3) | src2.lo());
    }

    fn emit_sib_disp(&mut self, reg_field: u8, base: Reg, idx: Reg, scale: u8, disp: i32) {
        debug_assert_ne!(idx, Reg::Rsp);
        let ss = match scale { 1 => 0, 2 => 1, 4 => 2, 8 => 3, _ => 0 };
        let b = base.lo();
        let sib = (ss << 6) | (idx.lo() << 3) | b;
        if disp == 0 && b != 5 {
            self.emit((reg_field << 3) | 4);
            self.emit(sib);
        } else if (-128..=127).contains(&disp) {
            self.emit(0x40 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit(disp as i8 as u8);
        } else {
            self.emit(0x80 | (reg_field << 3) | 4);
            self.emit(sib);
            self.emit_i32(disp);
        }
    }

    /// Scaled SIB + displacement scalar integer load: `[base + idx*scale + disp]`
    pub fn mov_load_sib_disp(&mut self, dst: Reg, base: Reg, idx: Reg, scale: u8, disp: i32, bytes: usize) {
        match bytes {
            1 => {
                self.rex(false, dst.hi(), idx.hi(), base.hi());
                self.emit(0x0F); self.emit(0xB6);
                self.emit_sib_disp(dst.lo(), base, idx, scale, disp);
            }
            2 => {
                self.rex(false, dst.hi(), idx.hi(), base.hi());
                self.emit(0x0F); self.emit(0xB7);
                self.emit_sib_disp(dst.lo(), base, idx, scale, disp);
            }
            4 => {
                self.rex(false, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_sib_disp(dst.lo(), base, idx, scale, disp);
            }
            _ => {
                self.rex(true, dst.hi(), idx.hi(), base.hi());
                self.emit(0x8B);
                self.emit_sib_disp(dst.lo(), base, idx, scale, disp);
            }
        }
    }

    /// Scaled SIB + displacement scalar integer store: `[base + idx*scale + disp] = src`
    pub fn mov_store_sib_disp(&mut self, base: Reg, idx: Reg, scale: u8, disp: i32, src: Reg, bytes: usize) {
        match bytes {
            1 => {
                if src.hi() != 0 || idx.hi() != 0 || base.hi() != 0 || matches!(src, Reg::Rsp | Reg::Rbp | Reg::Rsi | Reg::Rdi) {
                    self.emit(0x40 | (src.hi() << 2) | (idx.hi() << 1) | base.hi());
                }
                self.emit(0x88);
                self.emit_sib_disp(src.lo(), base, idx, scale, disp);
            }
            2 => {
                self.emit(0x66);
                self.rex(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_sib_disp(src.lo(), base, idx, scale, disp);
            }
            4 => {
                self.rex(false, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_sib_disp(src.lo(), base, idx, scale, disp);
            }
            _ => {
                self.rex(true, src.hi(), idx.hi(), base.hi());
                self.emit(0x89);
                self.emit_sib_disp(src.lo(), base, idx, scale, disp);
            }
        }
    }

    pub fn movss_load_sib_disp(&mut self, xmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_sib_disp(xmm & 7, base, idx, 4, disp);
    }

    pub fn movsd_load_sib_disp(&mut self, xmm: u8, base: Reg, idx: Reg, disp: i32) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x10);
        self.emit_sib_disp(xmm & 7, base, idx, 8, disp);
    }

    pub fn movss_store_sib_disp(&mut self, base: Reg, idx: Reg, disp: i32, xmm: u8) {
        self.emit(0xF3);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_sib_disp(xmm & 7, base, idx, 4, disp);
    }

    pub fn movsd_store_sib_disp(&mut self, base: Reg, idx: Reg, disp: i32, xmm: u8) {
        self.emit(0xF2);
        self.rex(false, (xmm >> 3) & 1, idx.hi(), base.hi());
        self.emit(0x0F); self.emit(0x11);
        self.emit_sib_disp(xmm & 7, base, idx, 8, disp);
    }
}
