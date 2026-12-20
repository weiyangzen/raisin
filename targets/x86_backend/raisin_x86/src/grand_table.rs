// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Ring-0 Native Unified Per-Column Medal (`🏅 🥈 🥉`) Grand Table Renderer & Mechanical Linter.
//!
//! Replaces legacy Python `render_grand_table.py` with zero external crates:
//! - Strictly enforces `table_count == 1` (ONE unified Markdown table, rows = systems, cols = metrics).
//! - Independently ranks every comparable numeric column via competition ranking (`1, 1, 3`)
//!   according to each column header's direction (`↓` min-best, `↑` max-best).
//! - Mechanically verifies every cell's `🏅`/`🥈`/`🥉` annotation on `--verify` and `--lint-file`.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) if n.is_finite() => Some(*n),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.expect_lit(b"true").map(|_| JsonVal::Bool(true)),
            Some(b'f') => self.expect_lit(b"false").map(|_| JsonVal::Bool(false)),
            Some(b'n') => self.expect_lit(b"null").map(|_| JsonVal::Null),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.parse_num(),
            Some(c) => Err(format!("unexpected JSON byte '{}' at {}", c as char, self.pos)),
            None => Err("unexpected EOF in JSON".into()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("expected {:?} at {}", std::str::from_utf8(lit).unwrap_or("?"), self.pos))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    if self.pos >= self.bytes.len() {
                        return Err("unterminated JSON string escape".into());
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("truncated \\u escape in JSON".into());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|_| "invalid utf8 in \\u escape".to_string())?;
                            let cp = u32::from_str_radix(hex, 16)
                                .map_err(|_| format!("invalid hex escape \\u{}", hex))?;
                            self.pos += 4;
                            if let Some(ch) = char::from_u32(cp) {
                                out.push(ch);
                            }
                        }
                        other => return Err(format!("unknown JSON escape \\{}", other as char)),
                    }
                }
                _ => {
                    // Preserve UTF-8 multibyte sequences cleanly.
                    let start = self.pos - 1;
                    while self.pos < self.bytes.len()
                        && (self.bytes[self.pos] & 0xC0) == 0x80
                    {
                        self.pos += 1;
                    }
                    let s = std::str::from_utf8(&self.bytes[start..self.pos])
                        .map_err(|_| "invalid utf8 in JSON string".to_string())?;
                    out.push_str(s);
                }
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf8 in JSON number".to_string())?;
        let n: f64 = s.parse().map_err(|_| format!("invalid JSON number `{}`", s))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' after key `{}` at {}", k, self.pos));
            }
            self.pos += 1;
            let v = self.parse_val()?;
            entries.push((k, v));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }
}

pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser::new(src);
    let v = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing bytes in JSON at {}", p.pos));
    }
    Ok(v)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dir {
    Min,
    Max,
}

#[derive(Debug, Clone, Copy)]
pub struct ColSpec {
    pub key: &'static str,
    pub header: &'static str,
    pub dir: Dir,
    pub decimals: usize,
}

pub const COLUMNS: [ColSpec; 14] = [
    ColSpec { key: "compile_small_ms", header: "B1 Cold 300L (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "compile_med_ms", header: "B1 Cold 2KL (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "compile_inc_ms", header: "B1 Incr (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b2_physics_us", header: "B2 SoA Physics (µs) ↓", dir: Dir::Min, decimals: 1 },
    ColSpec { key: "b3_crc4k_us", header: "B3 CRC 4KiB (µs) ↓", dir: Dir::Min, decimals: 3 },
    ColSpec { key: "b3_crc4m_us", header: "B3 CRC 4MiB (µs) ↓", dir: Dir::Min, decimals: 1 },
    ColSpec { key: "b4_arena4k_us", header: "B4 Fresh 4KiB Arena (µs) ↓", dir: Dir::Min, decimals: 3 },
    ColSpec { key: "b5_raytrace_us", header: "B5 RayTrace (µs) ↓", dir: Dir::Min, decimals: 1 },
    ColSpec { key: "b6_exprc_us", header: "B6 ExprC (µs) ↓", dir: Dir::Min, decimals: 1 },
    ColSpec { key: "b7_proof_ms", header: "B7 1K Proofs (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "lean_theorems", header: "Lean Theorems ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "typed_cells", header: "Typed Linear Cells ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "multihop_machines", header: "Multi-Hop Machines ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "mutation_kill", header: "Mutation-Kill ↑", dir: Dir::Max, decimals: 0 },
];

#[derive(Debug, Clone, Default)]
pub struct FormalMetrics {
    pub lean_theorems: Option<f64>,
    pub typed_cells: Option<f64>,
    pub multihop_machines: Option<f64>,
    pub mutation_kill: Option<f64>,
}

#[derive(Debug, Clone)]
pub struct TableRow {
    pub name: String,
    pub metrics: [Option<f64>; 14],
}

fn round_dp(v: f64, decimals: usize) -> f64 {
    let f = 10f64.powi(decimals as i32);
    (v * f).round() / f
}

/// Competition ranking (`1, 1, 3`) for one column; `None` entries excluded.
pub fn rank_column(values: &[Option<f64>], dir: Dir) -> BTreeMap<usize, usize> {
    let mut indexed: Vec<(usize, f64)> = values
        .iter()
        .enumerate()
        .filter_map(|(i, v)| v.map(|x| (i, x)))
        .collect();
    indexed.sort_by(|a, b| match dir {
        Dir::Min => a.1.total_cmp(&b.1),
        Dir::Max => b.1.total_cmp(&a.1),
    });
    let mut ranks = BTreeMap::new();
    let mut prev_val: Option<f64> = None;
    let mut prev_rank = 0usize;
    for (pos0, (row_idx, val)) in indexed.iter().enumerate() {
        let pos = pos0 + 1;
        let r = if let Some(pv) = prev_val {
            if (val - pv).abs() <= 1e-9 {
                prev_rank
            } else {
                prev_val = Some(*val);
                prev_rank = pos;
                pos
            }
        } else {
            prev_val = Some(*val);
            prev_rank = pos;
            pos
        };
        ranks.insert(*row_idx, r);
    }
    ranks
}

fn parse_formal_json(v: &JsonVal) -> FormalMetrics {
    let cov = v.get("coverage");
    let lean_theorems = v
        .get("lean_theorems")
        .or_else(|| v.get("lean_public_theorem_count"))
        .and_then(|x| x.as_f64());
    let typed_cells = v
        .get("typed_cells")
        .or_else(|| cov.and_then(|c| c.get("total_cells")))
        .and_then(|x| x.as_f64());
    let multihop_machines = v
        .get("multihop_machines")
        .or_else(|| cov.and_then(|c| c.get("machines_covered")))
        .and_then(|x| x.as_f64());
    let mutation_kill = v
        .get("mutation_kill")
        .or_else(|| v.get("total_mutation_kill"))
        .or_else(|| v.get("mutation_count"))
        .and_then(|x| x.as_f64());
    FormalMetrics {
        lean_theorems,
        typed_cells,
        multihop_machines,
        mutation_kill,
    }
}

fn formal_for_label(
    label: &str,
    formal_latest: Option<&FormalMetrics>,
    formal_r3: Option<&FormalMetrics>,
) -> FormalMetrics {
    let low = label.to_ascii_lowercase();
    if low.contains("v0.3") || low.contains("wave-3") || low.contains("wave3") {
        if let Some(f) = formal_latest {
            return f.clone();
        }
    }
    if low.contains("v3.3") || low.contains("r4") || low.contains("wave-2") || low.contains("wave2") {
        if let Some(f) = formal_latest {
            return f.clone();
        }
    }
    if low.contains("ngp-boost r3") || low.contains("ngp_r3") {
        if let Some(f) = formal_r3 {
            return f.clone();
        }
        return FormalMetrics {
            lean_theorems: Some(354.0),
            typed_cells: Some(142.0),
            multihop_machines: Some(8.0),
            mutation_kill: Some(80.0),
        };
    }
    if low.contains("cycle 3") {
        return FormalMetrics {
            lean_theorems: Some(23.0),
            typed_cells: None,
            multihop_machines: Some(1.0),
            mutation_kill: Some(25.0),
        };
    }
    if low.contains("cycle 2") {
        return FormalMetrics {
            lean_theorems: Some(20.0),
            typed_cells: None,
            multihop_machines: Some(1.0),
            mutation_kill: Some(20.0),
        };
    }
    if low.contains("cycle 1") {
        return FormalMetrics {
            lean_theorems: Some(16.0),
            typed_cells: None,
            multihop_machines: Some(1.0),
            mutation_kill: Some(16.0),
        };
    }
    if let Some(f) = formal_latest {
        return f.clone();
    }
    FormalMetrics::default()
}

fn jnum(v: &JsonVal, path: &[&str]) -> Option<f64> {
    let mut cur = v;
    for k in path {
        cur = cur.get(k)?;
    }
    cur.as_f64()
}

fn add_peer_rows(
    rows: &mut Vec<TableRow>,
    ref_doc: &JsonVal,
    host_tag: &str,
    include_lean_and_rattle: bool,
    rattle_antt: Option<&JsonVal>,
) {
    if include_lean_and_rattle {
        if let Some(ra) = rattle_antt {
            if let Some(best_core) = jnum(ra, &["antt_b7_1000_theorems_live_50_165", "best_core_ms"]) {
                let mut m = [None; 14];
                m[9] = Some(best_core);
                rows.push(TableRow {
                    name: "`Anthropic AnTT` Core Live (`-j 8 --no-cache`, 50.165)".into(),
                    metrics: m,
                });
            }
            if let Some(best_surf) = jnum(ra, &["antt_b7_1000_theorems_live_50_165", "best_surface_ms"]) {
                let mut m = [None; 14];
                m[9] = Some(best_surf);
                rows.push(TableRow {
                    name: "`Anthropic AnTT` Surface Live (`-j 16 --no-cache`, 50.165)".into(),
                    metrics: m,
                });
            }
        }
        let mut rm = [None; 14];
        rm[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "rustc_o0_ms"]).map(|v| round_dp(v / 10.0, 2));
        rm[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "rustc_o0_ms"]).map(|v| round_dp(v / 10.0, 2));
        rm[2] = Some(100.0);
        rows.push(TableRow {
            name: format!("`Anthropic Rattle` Cited Targets (Upstream, {} ref)", host_tag),
            metrics: rm,
        });
    }

    // rustc -O3
    let mut r_o3 = [None; 14];
    r_o3[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "rustc_o3_ms"]);
    r_o3[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "rustc_o3_ms"]);
    r_o3[3] = jnum(ref_doc, &["exec", "b2_physics", "rust_aos_us"]);
    r_o3[4] = jnum(ref_doc, &["exec", "b3_checksum", "rust_sw_4k_us"]);
    r_o3[5] = jnum(ref_doc, &["exec", "b3_checksum", "rust_sw_4m_us"]);
    r_o3[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "rust_alloc_us"]);
    r_o3[7] = jnum(ref_doc, &["exec", "b5_raytrace", "rust_aos_us"]);
    r_o3[8] = jnum(ref_doc, &["exec", "b6_exprc", "rust_us"]);
    rows.push(TableRow {
        name: format!("`rustc -O3` AoS / Vec ({})", host_tag),
        metrics: r_o3,
    });

    if include_lean_and_rattle {
        let mut r_o0 = [None; 14];
        r_o0[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "rustc_o0_ms"]);
        r_o0[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "rustc_o0_ms"]);
        rows.push(TableRow {
            name: format!("`rustc -O0` Debug ({})", host_tag),
            metrics: r_o0,
        });
    }

    // gcc -O3 AoS/HW
    let mut g_o3 = [None; 14];
    g_o3[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "gcc_o3_ms"]);
    g_o3[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "gcc_o3_ms"]);
    g_o3[3] = jnum(ref_doc, &["exec", "b2_physics", "c_aos_us"]);
    g_o3[4] = jnum(ref_doc, &["exec", "b3_checksum", "c_hw_4k_us"]);
    g_o3[5] = jnum(ref_doc, &["exec", "b3_checksum", "c_hw_4m_us"]);
    g_o3[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "c_malloc_us"]);
    g_o3[7] = jnum(ref_doc, &["exec", "b5_raytrace", "c_aos_us"]);
    g_o3[8] = jnum(ref_doc, &["exec", "b6_exprc", "c_us"]);
    rows.push(TableRow {
        name: format!("`gcc -O3 -march=native` AoS/HW ({})", host_tag),
        metrics: g_o3,
    });

    // gcc -O3 Hand-SoA / libdeflate / Arena
    let mut g_soa = [None; 14];
    g_soa[3] = jnum(ref_doc, &["exec", "b2_physics", "c_soa_us"]);
    g_soa[4] = jnum(ref_doc, &["exec", "b3_checksum", "libdeflate_4k_us"]).filter(|v| *v > 0.0);
    g_soa[5] = jnum(ref_doc, &["exec", "b3_checksum", "libdeflate_4m_us"]).filter(|v| *v > 0.0);
    g_soa[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "c_arena_us"]);
    g_soa[7] = jnum(ref_doc, &["exec", "b5_raytrace", "c_soa_us"]);
    rows.push(TableRow {
        name: format!("`gcc -O3` Hand-SoA / `libdeflate` / Arena ({})", host_tag),
        metrics: g_soa,
    });

    if include_lean_and_rattle {
        let mut lm = [None; 14];
        lm[9] = jnum(ref_doc, &["b7_proof", "lean4_wall_ms"]);
        rows.push(TableRow {
            name: format!("`Lean 4.29` 1:1 Exported 1K Theorems ({})", host_tag),
            metrics: lm,
        });
    }
}

pub fn build_rows_from_receipts(
    receipts: &[(String, JsonVal)],
    peer_refs: &[(String, JsonVal)],
    rattle_antt: Option<&JsonVal>,
    formal_latest: Option<&FormalMetrics>,
    formal_r3: Option<&FormalMetrics>,
) -> Vec<TableRow> {
    let mut rows = Vec::new();
    for (label, d) in receipts {
        let fm = formal_for_label(label, formal_latest, formal_r3);
        let metrics = [
            jnum(d, &["b1_compile", "small_300loc", "raisin_o3_ms"]),
            jnum(d, &["b1_compile", "med_2000loc", "raisin_o3_ms"]),
            jnum(d, &["b1_compile", "med_2000loc", "raisin_inc_ms"]),
            jnum(d, &["exec", "b2_physics", "raisin_us"]),
            jnum(d, &["exec", "b3_checksum", "raisin_4k_us"]),
            jnum(d, &["exec", "b3_checksum", "raisin_4m_us"]),
            jnum(d, &["exec", "b4_arena_4k", "raisin_arena_us"]),
            jnum(d, &["exec", "b5_raytrace", "raisin_us"]),
            jnum(d, &["exec", "b6_exprc", "raisin_us"]),
            jnum(d, &["b7_proof", "raisintt_wall_ms"]),
            fm.lean_theorems,
            fm.typed_cells,
            fm.multihop_machines,
            fm.mutation_kill,
        ];
        rows.push(TableRow {
            name: format!("**{}**", label),
            metrics,
        });
    }

    if !peer_refs.is_empty() {
        for (idx, (tag, ref_doc)) in peer_refs.iter().enumerate() {
            add_peer_rows(&mut rows, ref_doc, tag, idx == 0, rattle_antt);
        }
    } else if let Some((_, ref_doc)) = receipts
        .iter()
        .rev()
        .find(|(_, d)| jnum(d, &["b7_proof", "lean4_wall_ms"]).is_some())
        .or_else(|| receipts.last())
    {
        let tag = ref_doc
            .get("host")
            .and_then(|h| h.get("cpu_flag"))
            .and_then(|c| c.as_str())
            .unwrap_or("host");
        add_peer_rows(&mut rows, ref_doc, tag, true, rattle_antt);
    }

    rows
}

fn format_num(v: f64, decimals: usize) -> String {
    format!("{:.*}", decimals, v)
}

pub fn render_table(rows: &[TableRow]) -> String {
    let mut col_ranks: Vec<BTreeMap<usize, usize>> = Vec::with_capacity(COLUMNS.len());
    for (ci, spec) in COLUMNS.iter().enumerate() {
        // Rank on the exact displayed rounded values so visual ties always share the exact same medal.
        let vals: Vec<Option<f64>> = rows
            .iter()
            .map(|r| r.metrics[ci].map(|v| round_dp(v, spec.decimals)))
            .collect();
        col_ranks.push(rank_column(&vals, spec.dir));
    }

    let mut lines = Vec::with_capacity(rows.len() + 2);
    let mut header = String::from("| System / Compiler Version |");
    let mut sep = String::from("| :--- |");
    for spec in &COLUMNS {
        header.push(' ');
        header.push_str(spec.header);
        header.push_str(" |");
        sep.push_str(" ---: |");
    }
    lines.push(header);
    lines.push(sep);

    for (ri, r) in rows.iter().enumerate() {
        let mut line = format!("| {} |", r.name);
        for (ci, spec) in COLUMNS.iter().enumerate() {
            line.push(' ');
            if let Some(v) = r.metrics[ci] {
                let medal = match col_ranks[ci].get(&ri).copied().unwrap_or(99) {
                    1 => "🏅 ",
                    2 => "🥈 ",
                    3 => "🥉 ",
                    _ => "",
                };
                line.push_str(medal);
                line.push('`');
                line.push_str(&format_num(v, spec.decimals));
                line.push('`');
            } else {
                line.push('—');
            }
            line.push_str(" |");
        }
        lines.push(line);
    }
    lines.join("\n")
}

fn is_md_separator_row(line: &str) -> bool {
    let t = line.trim();
    if !t.starts_with('|') || !t.ends_with('|') {
        return false;
    }
    let inner = &t[1..t.len() - 1];
    let cells: Vec<&str> = inner.split('|').map(str::trim).collect();
    !cells.is_empty()
        && cells.iter().all(|c| {
            !c.is_empty()
                && c.contains("---")
                && c.chars().all(|ch| matches!(ch, '-' | ':' | ' '))
        })
}

fn split_md_row(line: &str) -> Vec<String> {
    let t = line.trim();
    let inner = t.strip_prefix('|').unwrap_or(t);
    let inner = inner.strip_suffix('|').unwrap_or(inner);
    inner.split('|').map(|s| s.trim().to_string()).collect()
}

/// Mechanically verifies `<RULE[user_global]>` on any rendered Grand Table Markdown string:
/// - Strictly ONE Markdown table (`table_count == 1`)
/// - Independent per-column `🏅 🥈 🥉` competition ranking verified against EVERY cell value!
pub fn verify_grand_table(md: &str) -> Result<usize, String> {
    for forbidden in ["🥇", "🏆"] {
        if md.contains(forbidden) {
            return Err(format!("forbidden medal symbol `{}` found (must use 🏅 🥈 🥉)", forbidden));
        }
    }
    let lines: Vec<&str> = md.lines().collect();
    let sep_indices: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter_map(|(i, l)| if is_md_separator_row(l) { Some(i) } else { None })
        .collect();
    if sep_indices.len() != 1 {
        return Err(format!(
            "expected strictly 1 unified Markdown table, found {}",
            sep_indices.len()
        ));
    }
    let sep_idx = sep_indices[0];
    if sep_idx == 0 {
        return Err("table separator found at line 0 without header".into());
    }
    let headers = split_md_row(lines[sep_idx - 1]);
    if headers.len() < 2 {
        return Err("table must have at least 1 model column + 1 metric column".into());
    }
    let mut data_rows: Vec<Vec<String>> = Vec::new();
    for line in &lines[sep_idx + 1..] {
        let t = line.trim();
        if !t.starts_with('|') {
            break;
        }
        let cols = split_md_row(t);
        if cols.len() != headers.len() {
            return Err(format!(
                "row `{}` has {} columns, expected {}",
                cols.first().map(String::as_str).unwrap_or("?"),
                cols.len(),
                headers.len()
            ));
        }
        data_rows.push(cols);
    }
    if data_rows.is_empty() {
        return Err("Grand Table has 0 data rows".into());
    }

    for col_idx in 1..headers.len() {
        let hdr = &headers[col_idx];
        let dir = if hdr.contains('↓') {
            Dir::Min
        } else if hdr.contains('↑') {
            Dir::Max
        } else {
            return Err(format!("metric column `{}` missing optimization arrow (↓ or ↑)", hdr));
        };

        let mut parsed_vals: Vec<Option<f64>> = Vec::with_capacity(data_rows.len());
        let mut cell_medals: Vec<Option<usize>> = Vec::with_capacity(data_rows.len());

        for (ri, row) in data_rows.iter().enumerate() {
            let cell = row[col_idx].trim();
            if cell == "—" || cell == "-" || cell.is_empty() {
                parsed_vals.push(None);
                cell_medals.push(None);
                continue;
            }
            let medal_rank = if cell.contains("🏅") {
                Some(1)
            } else if cell.contains("🥈") {
                Some(2)
            } else if cell.contains("🥉") {
                Some(3)
            } else {
                None
            };
            let cleaned = cell
                .replace("🏅", "")
                .replace("🥈", "")
                .replace("🥉", "")
                .replace('`', "")
                .replace(',', "")
                .trim()
                .to_string();
            let val: f64 = cleaned.parse().map_err(|_| {
                format!(
                    "row {} column `{}` cell `{}` is not numeric",
                    ri, hdr, cell
                )
            })?;
            parsed_vals.push(Some(val));
            cell_medals.push(medal_rank);
        }

        let expected_ranks = rank_column(&parsed_vals, dir);
        if !expected_ranks.is_empty() {
            if !cell_medals.iter().any(|m| *m == Some(1)) {
                return Err(format!("column `{}` missing 🏅 medal", hdr));
            }
            for (ri, got_medal) in cell_medals.iter().enumerate() {
                if let Some(&exp_r) = expected_ranks.get(&ri) {
                    let exp_medal = if exp_r <= 3 { Some(exp_r) } else { None };
                    if *got_medal != exp_medal {
                        return Err(format!(
                            "column `{}` row {} (`{}`): medal mismatch (got {:?}, expected {:?} for rank {})",
                            hdr, ri, data_rows[ri][0], got_medal, exp_medal, exp_r
                        ));
                    }
                }
            }
        }
    }
    Ok(data_rows.len())
}

#[derive(Debug, Clone)]
pub struct TableOpts {
    pub inputs: Vec<(String, String)>,
    pub peers: Vec<(String, String)>,
    pub rattle_antt: Option<String>,
    pub formal_json: Option<String>,
    pub formal_r3: Option<String>,
    pub lint_file: Option<String>,
    pub schema: String,
    pub verify: bool,
    pub out: Option<String>,
}

fn split_flag<'a>(arg: &'a str) -> (&'a str, Option<&'a str>) {
    match arg.split_once('=') {
        Some((k, v)) => (k, Some(v)),
        None => (arg, None),
    }
}

fn parse_kv(s: &str, flag: &str) -> Result<(String, String), String> {
    let (k, v) = s
        .split_once('=')
        .ok_or_else(|| format!("{} expects Label=PATH, got `{}`", flag, s))?;
    if k.is_empty() || v.is_empty() {
        return Err(format!("{} expects non-empty Label=PATH, got `{}`", flag, s));
    }
    Ok((k.to_string(), v.to_string()))
}

pub fn parse_table_args(args: &[String]) -> Result<TableOpts, String> {
    let mut inputs = Vec::new();
    let mut peers = Vec::new();
    let mut rattle_antt = None;
    let mut formal_json = None;
    let mut formal_r3 = None;
    let mut lint_file = None;
    let mut schema = String::from("v02");
    let mut verify = false;
    let mut out = None;

    let mut i = 0usize;
    while i < args.len() {
        let (flag, inline) = split_flag(&args[i]);
        match flag {
            "--input" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --input")?
                };
                inputs.push(parse_kv(&v, "--input")?);
            }
            "--inputs" => {
                if inline.is_some() {
                    return Err("use --input Label=PATH or --inputs Label=PATH ...".into());
                }
                let mut count = 0;
                while i + 1 < args.len() && !args[i + 1].starts_with("--") {
                    i += 1;
                    inputs.push(parse_kv(&args[i], "--inputs")?);
                    count += 1;
                }
                if count == 0 {
                    return Err("--inputs requires at least one Label=PATH argument".into());
                }
            }
            "--peer" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --peer")?
                };
                peers.push(parse_kv(&v, "--peer")?);
            }
            "--peers" => {
                if inline.is_some() {
                    return Err("use --peer HostTag=PATH or --peers HostTag=PATH ...".into());
                }
                let mut count = 0;
                while i + 1 < args.len() && !args[i + 1].starts_with("--") {
                    i += 1;
                    peers.push(parse_kv(&args[i], "--peers")?);
                    count += 1;
                }
                if count == 0 {
                    return Err("--peers requires at least one HostTag=PATH argument".into());
                }
            }
            "--rattle-antt" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --rattle-antt")?
                };
                rattle_antt = Some(v);
            }
            "--formal-json" | "--oracle" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --formal-json")?
                };
                formal_json = Some(v);
            }
            "--formal-r3" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --formal-r3")?
                };
                formal_r3 = Some(v);
            }
            "--lint-file" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --lint-file")?
                };
                lint_file = Some(v);
            }
            "--schema" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --schema")?
                };
                if !matches!(v.as_str(), "v02" | "v03") {
                    return Err(format!("invalid --schema `{}` (expected v02|v03)", v));
                }
                schema = v;
            }
            "--out" => {
                let v = if let Some(val) = inline {
                    val.to_string()
                } else {
                    i += 1;
                    args.get(i).cloned().ok_or("missing value for --out")?
                };
                out = Some(v);
            }
            "--verify" => {
                if inline.is_some() {
                    return Err("--verify takes no value".into());
                }
                verify = true;
            }
            other => return Err(format!("unknown flag or argument for `table`: {}", other)),
        }
        i += 1;
    }

    if lint_file.is_none() && inputs.is_empty() {
        return Err("`raisin table` requires --input Label=PATH (or --lint-file PATH)".into());
    }
    Ok(TableOpts {
        inputs,
        peers,
        rattle_antt,
        formal_json,
        formal_r3,
        lint_file,
        schema,
        verify,
        out,
    })
}

// ============================================================================
// Wave-3 (`--schema v03`): Unified 18-Column Single Grand Table (B1..B10 + Formal)
// ============================================================================

const COLUMNS_V03: [ColSpec; 18] = [
    ColSpec { key: "b1_300l", header: "B1 300L O3 (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b1_2kl", header: "B1 2KL O3 (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b1_inc", header: "B1 Incr (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b2_phys", header: "B2 Physics (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b3_4k", header: "B3 CRC 4K (µs) ↓", dir: Dir::Min, decimals: 3 },
    ColSpec { key: "b3_4m", header: "B3 CRC 4M (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b4_arena", header: "B4 Arena (µs) ↓", dir: Dir::Min, decimals: 3 },
    ColSpec { key: "b5_ray", header: "B5 RayTrace (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b6_expr", header: "B6 ExprC (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b6_rand", header: "B6-Rand (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b8_json", header: "B8 JSON 4M (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b9_hmap", header: "B9 HashMap 262K (µs) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b10_self", header: "B10 SelfHost (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "b7_thm", header: "B7 1K Thms (ms) ↓", dir: Dir::Min, decimals: 2 },
    ColSpec { key: "lean_thms", header: "Lean Thms ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "typed_cells", header: "Typed Cells ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "machines", header: "Machines ↑", dir: Dir::Max, decimals: 0 },
    ColSpec { key: "mut_kills", header: "Mut Kills ↑", dir: Dir::Max, decimals: 0 },
];

struct TableRowV03 {
    name: String,
    metrics: [Option<f64>; 18],
}

fn add_peer_rows_v03(
    rows: &mut Vec<TableRowV03>,
    ref_doc: &JsonVal,
    host_tag: &str,
    include_lean_and_rattle: bool,
    rattle_antt: Option<&JsonVal>,
) {
    if include_lean_and_rattle {
        if let Some(ra) = rattle_antt {
            if let Some(best_core) = jnum(ra, &["antt_b7_1000_theorems_live_50_165", "best_core_ms"]) {
                let mut m = [None; 18];
                m[13] = Some(best_core);
                rows.push(TableRowV03 {
                    name: "`Anthropic AnTT` Core Live (`-j 8 --no-cache`, 50.165)".into(),
                    metrics: m,
                });
            }
            if let Some(best_surf) = jnum(ra, &["antt_b7_1000_theorems_live_50_165", "best_surface_ms"]) {
                let mut m = [None; 18];
                m[13] = Some(best_surf);
                rows.push(TableRowV03 {
                    name: "`Anthropic AnTT` Surface Live (`-j 16 --no-cache`, 50.165)".into(),
                    metrics: m,
                });
            }
        }
        let mut rm = [None; 18];
        rm[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "rustc_o0_ms"]).map(|v| round_dp(v / 10.0, 2));
        rm[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "rustc_o0_ms"]).map(|v| round_dp(v / 10.0, 2));
        rm[2] = Some(100.0);
        rows.push(TableRowV03 {
            name: format!("`Anthropic Rattle` Cited Targets (Upstream, {} ref)", host_tag),
            metrics: rm,
        });
    }

    // rustc -O3
    let mut r_o3 = [None; 18];
    r_o3[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "rustc_o3_ms"]);
    r_o3[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "rustc_o3_ms"]);
    r_o3[3] = jnum(ref_doc, &["exec", "b2_physics", "rust_aos_us"]);
    r_o3[4] = jnum(ref_doc, &["exec", "b3_checksum", "rust_sw_4k_us"]);
    r_o3[5] = jnum(ref_doc, &["exec", "b3_checksum", "rust_sw_4m_us"]);
    r_o3[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "rust_alloc_us"]);
    r_o3[7] = jnum(ref_doc, &["exec", "b5_raytrace", "rust_aos_us"]);
    r_o3[8] = jnum(ref_doc, &["exec", "b6_exprc", "rust_us"]);
    r_o3[9] = jnum(ref_doc, &["exec", "b6_exprc_rand", "rust_us"]);
    r_o3[10] = jnum(ref_doc, &["exec", "b8_json_scan", "rust_us"]);
    r_o3[11] = jnum(ref_doc, &["exec", "b9_hashmap", "rust_us"]);
    rows.push(TableRowV03 {
        name: format!("`rustc -O3` AoS / Vec ({})", host_tag),
        metrics: r_o3,
    });

    // gcc -O3 AoS/HW
    let mut g_o3 = [None; 18];
    g_o3[0] = jnum(ref_doc, &["b1_compile", "small_300loc", "gcc_o3_ms"]);
    g_o3[1] = jnum(ref_doc, &["b1_compile", "med_2000loc", "gcc_o3_ms"]);
    g_o3[3] = jnum(ref_doc, &["exec", "b2_physics", "c_aos_us"]);
    g_o3[4] = jnum(ref_doc, &["exec", "b3_checksum", "c_hw_4k_us"]);
    g_o3[5] = jnum(ref_doc, &["exec", "b3_checksum", "c_hw_4m_us"]);
    g_o3[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "c_malloc_us"]);
    g_o3[7] = jnum(ref_doc, &["exec", "b5_raytrace", "c_aos_us"]);
    g_o3[8] = jnum(ref_doc, &["exec", "b6_exprc", "c_us"]);
    g_o3[9] = jnum(ref_doc, &["exec", "b6_exprc_rand", "c_us"]);
    g_o3[10] = jnum(ref_doc, &["exec", "b8_json_scan", "c_us"]);
    g_o3[11] = jnum(ref_doc, &["exec", "b9_hashmap", "c_us"]);
    rows.push(TableRowV03 {
        name: format!("`gcc -O3 -march=native` AoS/HW ({})", host_tag),
        metrics: g_o3,
    });

    // gcc -O3 Hand-SoA / libdeflate / Arena
    let mut g_soa = [None; 18];
    g_soa[3] = jnum(ref_doc, &["exec", "b2_physics", "c_soa_us"]);
    g_soa[4] = jnum(ref_doc, &["exec", "b3_checksum", "libdeflate_4k_us"]).filter(|v| *v > 0.0);
    g_soa[5] = jnum(ref_doc, &["exec", "b3_checksum", "libdeflate_4m_us"]).filter(|v| *v > 0.0);
    g_soa[6] = jnum(ref_doc, &["exec", "b4_arena_4k", "c_arena_us"]);
    g_soa[7] = jnum(ref_doc, &["exec", "b5_raytrace", "c_soa_us"]);
    rows.push(TableRowV03 {
        name: format!("`gcc -O3` Hand-SoA / `libdeflate` / Arena ({})", host_tag),
        metrics: g_soa,
    });

    if include_lean_and_rattle {
        let mut lm = [None; 18];
        lm[13] = jnum(ref_doc, &["b7_proof", "lean4_wall_ms"]);
        rows.push(TableRowV03 {
            name: format!("`Lean 4.29` 1:1 Exported 1K Theorems ({})", host_tag),
            metrics: lm,
        });
    }
}

fn render_table_v03(
    receipts: &[(String, JsonVal)],
    peer_refs: &[(String, JsonVal)],
    rattle_antt: Option<&JsonVal>,
    formal_latest: Option<&FormalMetrics>,
    formal_r3: Option<&FormalMetrics>,
) -> String {
    let mut rows = Vec::new();
    for (label, d) in receipts {
        let low = label.to_ascii_lowercase();
        let fm = if (low.contains("r4") || low.contains("wave-2") || low.contains("wave2")) && formal_r3.is_some() {
            formal_r3.cloned().unwrap()
        } else {
            formal_for_label(label, formal_latest, formal_r3)
        };
        let metrics = [
            jnum(d, &["b1_compile", "small_300loc", "raisin_o3_ms"]),
            jnum(d, &["b1_compile", "med_2000loc", "raisin_o3_ms"]),
            jnum(d, &["b1_compile", "med_2000loc", "raisin_inc_ms"]),
            jnum(d, &["exec", "b2_physics", "raisin_us"]),
            jnum(d, &["exec", "b3_checksum", "raisin_4k_us"]),
            jnum(d, &["exec", "b3_checksum", "raisin_4m_us"]),
            jnum(d, &["exec", "b4_arena_4k", "raisin_arena_us"]),
            jnum(d, &["exec", "b5_raytrace", "raisin_us"]),
            jnum(d, &["exec", "b6_exprc", "raisin_us"]),
            jnum(d, &["exec", "b6_exprc_rand", "raisin_us"]),
            jnum(d, &["exec", "b8_json_scan", "raisin_us"]),
            jnum(d, &["exec", "b9_hashmap", "raisin_us"]),
            jnum(d, &["b10_selfhost", "stage1_to_stage2_ms"]),
            jnum(d, &["b7_proof", "raisintt_wall_ms"]),
            fm.lean_theorems,
            fm.typed_cells,
            fm.multihop_machines,
            fm.mutation_kill,
        ];
        rows.push(TableRowV03 {
            name: format!("**{}**", label),
            metrics,
        });
    }
    if !peer_refs.is_empty() {
        for (idx, (tag, ref_doc)) in peer_refs.iter().enumerate() {
            add_peer_rows_v03(&mut rows, ref_doc, tag, idx == 0, rattle_antt);
        }
    }

    let mut col_ranks: Vec<BTreeMap<usize, usize>> = Vec::with_capacity(COLUMNS_V03.len());
    for (ci, spec) in COLUMNS_V03.iter().enumerate() {
        let vals: Vec<Option<f64>> = rows
            .iter()
            .map(|r| r.metrics[ci].map(|v| round_dp(v, spec.decimals)))
            .collect();
        col_ranks.push(rank_column(&vals, spec.dir));
    }

    let mut lines = Vec::with_capacity(rows.len() + 2);
    let mut header = String::from("| System / Compiler Version |");
    let mut sep = String::from("| :--- |");
    for spec in &COLUMNS_V03 {
        header.push(' ');
        header.push_str(spec.header);
        header.push_str(" |");
        sep.push_str(" ---: |");
    }
    lines.push(header);
    lines.push(sep);
    for (ri, r) in rows.iter().enumerate() {
        let mut line = format!("| {} |", r.name);
        for (ci, spec) in COLUMNS_V03.iter().enumerate() {
            line.push(' ');
            if let Some(v) = r.metrics[ci] {
                let medal = match col_ranks[ci].get(&ri).copied().unwrap_or(99) {
                    1 => "🏅 ",
                    2 => "🥈 ",
                    3 => "🥉 ",
                    _ => "",
                };
                line.push_str(medal);
                line.push('`');
                line.push_str(&format_num(v, spec.decimals));
                line.push('`');
            } else {
                line.push('—');
            }
            line.push_str(" |");
        }
        lines.push(line);
    }
    lines.join("\n")
}

fn load_json_file(path: &str) -> Result<JsonVal, String> {
    let txt = fs::read_to_string(path).map_err(|e| format!("read {}: {}", path, e))?;
    parse_json(&txt).map_err(|e| format!("parse {}: {}", path, e))
}

pub fn cmd_table(args: &[String]) {
    let opts = parse_table_args(args).unwrap_or_else(|e| {
        eprintln!("argument error: {}", e);
        std::process::exit(2);
    });

    if let Some(ref lf) = opts.lint_file {
        let md = fs::read_to_string(lf).unwrap_or_else(|e| {
            eprintln!("read {}: {}", lf, e);
            std::process::exit(1);
        });
        match verify_grand_table(&md) {
            Ok(nrows) => {
                println!("OK Grand Table verified: {} (1 unified table, {} rows, exact per-column 🏅 🥈 🥉 medals)", lf, nrows);
                return;
            }
            Err(e) => {
                eprintln!("GRAND TABLE LINT FAIL ({}): {}", lf, e);
                std::process::exit(1);
            }
        }
    }

    let mut receipts = Vec::new();
    for (label, path) in &opts.inputs {
        let j = load_json_file(path).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        });
        receipts.push((label.clone(), j));
    }
    let mut peer_refs = Vec::new();
    for (tag, path) in &opts.peers {
        let j = load_json_file(path).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        });
        peer_refs.push((tag.clone(), j));
    }
    let rattle_antt = opts.rattle_antt.as_deref().map(|p| {
        load_json_file(p).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        })
    });
    let formal_latest = opts.formal_json.as_deref().map(|p| {
        let j = load_json_file(p).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        });
        parse_formal_json(&j)
    });
    let formal_r3 = opts.formal_r3.as_deref().map(|p| {
        let j = load_json_file(p).unwrap_or_else(|e| {
            eprintln!("{}", e);
            std::process::exit(1);
        });
        parse_formal_json(&j)
    });

    let md = if opts.schema == "v03" {
        render_table_v03(
            &receipts,
            &peer_refs,
            rattle_antt.as_ref(),
            formal_latest.as_ref(),
            formal_r3.as_ref(),
        )
    } else {
        let rows = build_rows_from_receipts(
            &receipts,
            &peer_refs,
            rattle_antt.as_ref(),
            formal_latest.as_ref(),
            formal_r3.as_ref(),
        );
        render_table(&rows)
    };
    if opts.verify {
        if let Err(e) = verify_grand_table(&md) {
            eprintln!("GRAND TABLE VERIFY FAIL: {}", e);
            std::process::exit(1);
        }
    }
    if let Some(ref out_path) = opts.out {
        if let Some(parent) = Path::new(out_path).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        fs::write(out_path, format!("{}\n", md)).unwrap_or_else(|e| {
            eprintln!("write {}: {}", out_path, e);
            std::process::exit(1);
        });
    }
    println!("{}", md);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn competition_ranking_and_verify_roundtrip() {
        let rows = vec![
            TableRow {
                name: "**Raisin A**".into(),
                metrics: [
                    Some(1.0), Some(3.5), Some(0.5), Some(800.0), Some(0.14), Some(110.0),
                    Some(0.75), Some(280.0), Some(60.0), Some(2.1), Some(360.0), Some(142.0),
                    Some(8.0), Some(112.0),
                ],
            },
            TableRow {
                name: "**Raisin B**".into(),
                metrics: [
                    Some(1.0), Some(4.2), Some(0.6), Some(900.0), Some(0.16), Some(120.0),
                    Some(0.79), Some(310.0), Some(65.0), Some(2.4), Some(360.0), Some(142.0),
                    Some(8.0), Some(80.0),
                ],
            },
            TableRow {
                name: "`rustc -O3`".into(),
                metrics: [
                    Some(50.0), Some(90.0), None, Some(4900.0), Some(19.8), Some(20000.0),
                    Some(0.80), Some(430.0), Some(40.0), None, None, None, None, None,
                ],
            },
        ];
        let md = render_table(&rows);
        assert_eq!(verify_grand_table(&md).unwrap(), 3);
        // Tie on compile_small_ms (1.0 == 1.0) => both get 🏅 and 3rd gets 🥉 (competition ranking 1,1,3)!
        let lines: Vec<&str> = md.lines().collect();
        assert!(lines[2].contains("🏅 `1.00`"));
        assert!(lines[3].contains("🏅 `1.00`"));
        assert!(lines[4].contains("🥉 `50.00`"));
        // Reject corrupted medal!
        let bad = md.replacen("🏅 `1.00`", "🥈 `1.00`", 1);
        assert!(verify_grand_table(&bad).is_err());
        // Reject split tables!
        let split = format!("{}\n\n{}\n", md, md);
        assert!(verify_grand_table(&split).is_err());
    }

    #[test]
    fn table_cli_rejects_unknown_flags() {
        let bad = vec!["--bogus".to_string()];
        assert!(parse_table_args(&bad).is_err());
        let ok = vec![
            "--input".into(),
            "R4=a.json".into(),
            "--peer".into(),
            "50.165=a.json".into(),
            "--verify".into(),
        ];
        let p = parse_table_args(&ok).unwrap();
        assert_eq!(p.inputs.len(), 1);
        assert!(p.verify);
    }
}
