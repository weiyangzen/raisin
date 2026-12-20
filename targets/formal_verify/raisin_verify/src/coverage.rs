// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Zero-Python Mechanical Typed Anti-Cartesian Linear Cell & Multi-Hop Lean 4.29 Coverage Oracle
//! Verifier (`raisin-verify coverage [--self-test]`), replacing `verify/check_coverage.py` (`VER-002`).
//!
//! Enforces:
//! 1. Strict Schema v3 JSON validation (canonical master theorem lock, strict JSON bool `reachable`,
//!    unique IDs / constructors / proof refs across all 8 multi-hop machines).
//! 2. Exact `CoverageOracle.lean` generation with per-cell typed `CellObligation`, 8-machine `rfl`
//!    4-field metadata bijection, 17-conjunct master theorem kernel type assertion, and exact-set
//!    `#print axioms` audit (`{propext, Classical.choice, Quot.sound}` only, 0 `sorryAx`).
//! 3. `P1-02`: Genuine 4/4 corrupted-manifest negative self-tests (`delete_row`, `mutate_guard`,
//!    `string_bool`, `spoof_master_theorem`) asserting fail-closed rejection for exact expected reasons.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const CANONICAL_MASTER_THEOREM: &str = "RaisinFormal.TypedCoverage.master_cross_machine_soundness";
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub const MACHINES: [(&str, &str, &str, &str); 8] = [
    ("CFGProver", "Cfg",   "cfg",   "RaisinFormal.TypedCoverage.cfgMachine"),
    ("Arena",     "Arena", "arena", "RaisinFormal.TypedCoverage.arenaMachine"),
    ("ProvLease", "Prov",  "prov",  "RaisinFormal.TypedCoverage.provMachine"),
    ("DBM",       "Dbm",   "dbm",   "RaisinFormal.TypedCoverage.dbmMachine"),
    ("OptSSA",    "Opt",   "opt",   "RaisinFormal.TypedCoverage.optMachine"),
    ("TTKernel",  "Tt",    "tt",    "RaisinFormal.TypedCoverage.ttMachine"),
    ("X86CFG",    "X86",   "x86",   "RaisinFormal.TypedCoverage.x86Machine"),
    ("Pipeline",  "Pipe",  "pipe",  "RaisinFormal.TypedCoverage.pipeMachine"),
];

pub const CORE_SOUNDNESS_THEOREMS: &[&str] = &[
    "RaisinFormal.AntiCartesian.law1_table_layout_excludes_recursive",
    "RaisinFormal.AntiCartesian.law1_dup_field_path_impossible",
    "RaisinFormal.AntiCartesian.law1_overlapping_column_offsets_impossible",
    "RaisinFormal.AntiCartesian.law1_empty_field_path_and_unpadded_bytes_impossible",
    "RaisinFormal.AntiCartesian.law1_bogus_field_or_extra_bytes_impossible",
    "RaisinFormal.StateMachines.cfg_redef_out_of_width_rejected",
    "RaisinFormal.StateMachines.arena_overlapping_initial_not_wf",
    "RaisinFormal.StateMachines.arena_foreign_handle_rejected",
    "RaisinFormal.StateMachines.arena_unaligned_base_0x1004_traps_at_cap64",
    "RaisinFormal.StateMachines.arena_returned_alias_reset_invalidates_origin",
    "RaisinFormal.StateMachines.arena_dup_inout_rejected_without_reset",
    "RaisinFormal.StateMachines.prov_alloc_u64_overflow_rejected",
    "RaisinFormal.StateMachines.dbm_neg_cycle_implies_unsat",
    "RaisinFormal.StateMachines.dbm_member_edge_overflow_rejected",
    "RaisinFormal.StateMachines.dbm_disconnected_neg_cycle_detected",
    "RaisinFormal.StateMachines.dbm_p1_06_canonical_precedence_witness",
    "RaisinFormal.StateMachines.dbm_decide_entailed_has_sat",
    "RaisinFormal.StateMachines.dbm_decide_entailed_sound",
    "RaisinFormal.StateMachines.dbm_step_query_entailed_sound",
    "RaisinFormal.LeanEquivSuperset.badEnv_not_wf",
    "RaisinFormal.LeanEquivSuperset.natLit_ty_not_wf",
    "RaisinFormal.LeanEquivSuperset.proofless_theorem_not_wf",
    "RaisinFormal.LeanEquivSuperset.tt_env_natlit_ty_impossible",
    "RaisinFormal.TypedCoverage.tt_f13_bad_decl_and_beta_rejected",
    "RaisinFormal.TypedCoverage.tt_reachable_user_decls_have_checked_bodies",
    "RaisinFormal.TypedCoverage.evalBvOp_toNat_eq_bvOpSpec",
    "RaisinFormal.LeanEquivSuperset.raisin_weakening_insert",
    "RaisinFormal.LeanEquivSuperset.raisin_subst_preserves",
    "RaisinFormal.LeanEquivSuperset.reducible_not_cache_sound",
    "RaisinFormal.LeanEquivSuperset.tt_multistep_subject_reduction",
    "RaisinFormal.LeanEquivSuperset.raisintt_equiv_and_superset_sound",
    "RaisinFormal.MirTV.opt_copy_prop_actually_rewrites_uses",
    "RaisinFormal.MirTV.opt_ssa_star_refines",
    "RaisinFormal.X86Refinement.x86_cfg_step_preserves_rsp_coherence",
    "RaisinFormal.TypedCoverage.x86_rsp_coherence_reachable",
    "RaisinFormal.X86Refinement.x86_prologue_epilogue_abi_preserved",
    "RaisinFormal.X86Refinement.x86_missing_epilogue_corrupts_rbx",
    "RaisinFormal.X86Refinement.x86_masked_store_no_inactive_write",
    "RaisinFormal.X86Refinement.x86_masked_store_inactive_byte_mem_preserved",
    "RaisinFormal.X86Refinement.x86_f12_wrap_and_carry_sound",
    "RaisinFormal.X86Refinement.x86_p0_01_overlap_guarded_vec_exact_refinement",
    "RaisinFormal.X86Refinement.x86_p0_01_unguarded_vec_miscompiles_overlap",
    "RaisinFormal.TypedCoverage.x86_f11_counterexamples_closed",
    "RaisinFormal.PipelineRefinement.concrete_pipeline_e2e_soundness",
    "RaisinFormal.PipelineRefinement.concrete_multiblock_loop_pipeline_soundness",
    "RaisinFormal.PipelineRefinement.concrete_corrupt_spill_breaks_refinement",
    "RaisinFormal.PipelineRefinement.runCX86Fuel_eq_runCMirFuel",
    "RaisinFormal.PipelineRefinement.pipe_corrupt_spill_triggers_unmatched_trap",
    "RaisinFormal.PipelineRefinement.pipe_exec_verified_implies_obs_eq",
    "RaisinFormal.PipelineRefinement.pipe_stage3_cannot_self_init",
    "RaisinFormal.PipelineRefinement.pipe_init_implies_wf",
    "RaisinFormal.TypedCoverage.cross_machine_invariant_transfer",
];

// ============================================================================
// Minimal Ring-0 Strict JSON Parser (0 external crates; strict Bool vs Str/Int)
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Option<&[(String, JsonVal)]> {
        if let JsonVal::Obj(v) = self { Some(v) } else { None }
    }
    pub fn as_obj_mut(&mut self) -> Option<&mut Vec<(String, JsonVal)>> {
        if let JsonVal::Obj(v) = self { Some(v) } else { None }
    }
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut JsonVal> {
        self.as_obj_mut()?.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }
    pub fn as_str(&self) -> Option<&str> {
        if let JsonVal::Str(s) = self { Some(s) } else { None }
    }
    pub fn as_bool(&self) -> Option<bool> {
        if let JsonVal::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn as_int(&self) -> Option<i64> {
        if let JsonVal::Int(n) = self { Some(*n) } else { None }
    }
    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        if let JsonVal::Arr(a) = self { Some(a) } else { None }
    }
    pub fn as_arr_mut(&mut self) -> Option<&mut Vec<JsonVal>> {
        if let JsonVal::Arr(a) = self { Some(a) } else { None }
    }
}

struct JsonParser<'a> {
    b: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.b.len() && matches!(self.b[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.b.get(self.pos).copied()
    }
    fn parse_val(&mut self) -> Result<JsonVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JsonVal::Str),
            Some(b't') => self.expect_lit(b"true", JsonVal::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonVal::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonVal::Null),
            Some(c) if c == b'-' || c.is_ascii_digit() => self.parse_int(),
            other => Err(format!("unexpected JSON token {:?} at byte {}", other, self.pos)),
        }
    }
    fn expect_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.b[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at byte {}", self.pos))
        }
    }
    fn parse_int(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.b.get(self.pos) == Some(&b'-') { self.pos += 1; }
        while self.pos < self.b.len() && self.b[self.pos].is_ascii_digit() { self.pos += 1; }
        let s = std::str::from_utf8(&self.b[start..self.pos]).map_err(|_| "utf8 int".to_string())?;
        let n = s.parse::<i64>().map_err(|_| format!("invalid JSON integer `{}`", s))?;
        Ok(JsonVal::Int(n))
    }
    fn parse_str(&mut self) -> Result<String, String> {
        if self.b.get(self.pos) != Some(&b'"') { return Err("expected '\"'".into()); }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.b.len() {
            let c = self.b[self.pos];
            self.pos += 1;
            if c == b'"' { return Ok(out); }
            if c == b'\\' {
                let esc = *self.b.get(self.pos).ok_or("unterminated JSON escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.b.len() { return Err("short \\u escape".into()); }
                        let hex = std::str::from_utf8(&self.b[self.pos..self.pos + 4]).map_err(|_| "utf8")?;
                        let code = u32::from_str_radix(hex, 16).map_err(|_| "bad \\u hex")?;
                        self.pos += 4;
                        out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                    }
                    other => return Err(format!("bad escape \\{}", other as char)),
                }
            } else {
                // Multi-byte UTF-8 sequence preservation
                if c < 0x80 {
                    out.push(c as char);
                } else {
                    let start = self.pos - 1;
                    let width = if c & 0xE0 == 0xC0 { 2 } else if c & 0xF0 == 0xE0 { 3 } else { 4 };
                    if start + width > self.b.len() { return Err("truncated utf8 in JSON".into()); }
                    let s = std::str::from_utf8(&self.b[start..start + width]).map_err(|_| "invalid utf8")?;
                    out.push_str(s);
                    self.pos = start + width;
                }
            }
        }
        Err("unterminated JSON string".into())
    }
    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        if self.peek() == Some(b']') { self.pos += 1; return Ok(JsonVal::Arr(items)); }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => { self.pos += 1; }
                Some(b']') => { self.pos += 1; return Ok(JsonVal::Arr(items)); }
                other => return Err(format!("expected ',' or ']' in array, got {:?}", other)),
            }
        }
    }
    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') { self.pos += 1; return Ok(JsonVal::Obj(entries)); }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            if self.peek() != Some(b':') { return Err("expected ':' in JSON object".into()); }
            self.pos += 1;
            let v = self.parse_val()?;
            entries.push((k, v));
            match self.peek() {
                Some(b',') => { self.pos += 1; }
                Some(b'}') => { self.pos += 1; return Ok(JsonVal::Obj(entries)); }
                other => return Err(format!("expected ',' or '}}' in object, got {:?}", other)),
            }
        }
    }
}

pub fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser { b: src.as_bytes(), pos: 0 };
    let v = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.b.len() {
        return Err(format!("trailing bytes in JSON at {}", p.pos));
    }
    Ok(v)
}

// ============================================================================
// Coverage Manifest Validation + CoverageOracle.lean Emitter + Kernel Auditor
// ============================================================================

#[derive(Debug, Clone)]
pub struct ObligationRow {
    pub id: String,
    pub machine: String,
    pub machine_def: String,
    pub cell_ctor: String,
    pub state_class: String,
    pub event_class: String,
    pub guard_outcome: String,
    pub proof_ref: String,
    pub reachable: bool,
}

#[derive(Debug, Clone)]
pub struct CoverageSummary {
    pub schema_version: i64,
    pub total_cells: usize,
    pub reachable_cells: usize,
    pub unreachable_cells: usize,
    pub total_axiom_audits: usize,
    pub core_theorems_verified: usize,
    pub machines: BTreeMap<String, (usize, usize)>,
}

fn lean_str(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

pub fn validate_manifest(root: &JsonVal) -> Result<(i64, Vec<ObligationRow>, BTreeMap<String, Vec<ObligationRow>>), String> {
    if root.as_obj().is_none() {
        return Err("manifest root must be a JSON object".into());
    }
    let sv = root.get("schema_version").and_then(|v| v.as_int()).unwrap_or(0);
    if sv < 3 {
        return Err(format!("schema_version {} < 3 (Schema v3 bijection required)", sv));
    }
    let oracle_thm = root.get("oracle_theorem").and_then(|v| v.as_str()).unwrap_or("");
    if oracle_thm != CANONICAL_MASTER_THEOREM {
        return Err(format!(
            "oracle_theorem mismatch (F15): got `{}`, expected canonical `{}`",
            oracle_thm, CANONICAL_MASTER_THEOREM
        ));
    }
    let obs_arr = root.get("obligations").and_then(|v| v.as_arr())
        .ok_or_else(|| "empty or invalid obligations list".to_string())?;
    if obs_arr.is_empty() {
        return Err("empty obligations list".into());
    }

    let known: BTreeMap<&str, &str> = MACHINES.iter().map(|m| (m.0, m.3)).collect();
    let mut seen_ids = BTreeSet::new();
    let mut seen_ctors = BTreeSet::new();
    let mut seen_refs = BTreeSet::new();
    let mut by_machine: BTreeMap<String, Vec<ObligationRow>> = MACHINES
        .iter()
        .map(|m| (m.0.to_string(), Vec::new()))
        .collect();
    let mut rows = Vec::with_capacity(obs_arr.len());

    let req_str = |obj: &JsonVal, idx: usize, field: &str| -> Result<String, String> {
        let v = obj.get(field).and_then(|x| x.as_str()).map(str::trim).unwrap_or("");
        if v.is_empty() {
            Err(format!("row {} missing/invalid non-empty string field '{}'", idx, field))
        } else {
            Ok(v.to_string())
        }
    };

    for (idx, item) in obs_arr.iter().enumerate() {
        if item.as_obj().is_none() {
            return Err(format!("row {} is not an object", idx));
        }
        let id = req_str(item, idx, "id")?;
        let machine = req_str(item, idx, "machine")?;
        let machine_def = req_str(item, idx, "machine_def")?;
        let cell_ctor = req_str(item, idx, "cell_ctor")?;
        let state_class = req_str(item, idx, "state_class")?;
        let event_class = req_str(item, idx, "event_class")?;
        let guard_outcome = req_str(item, idx, "guard_outcome")?;
        let proof_ref = req_str(item, idx, "proof_ref")?;

        let reachable = match item.get("reachable") {
            Some(JsonVal::Bool(b)) => *b,
            other => {
                return Err(format!(
                    "row {} has non-boolean 'reachable'={:?}; strict JSON bool required!",
                    id, other
                ));
            }
        };

        if !seen_ids.insert(id.clone()) {
            return Err(format!("duplicate obligation id {}", id));
        }
        let expected_mdef = known.get(machine.as_str())
            .ok_or_else(|| format!("unknown machine `{}` in {}", machine, id))?;
        if machine_def != *expected_mdef {
            return Err(format!("machine_def mismatch in {}: got `{}`, expected `{}`", id, machine_def, expected_mdef));
        }
        if !seen_ctors.insert(cell_ctor.clone()) {
            return Err(format!("duplicate cell_ctor {} in {}", cell_ctor, id));
        }
        let pref_low = proof_ref.to_ascii_lowercase();
        if pref_low.contains("sorry") || pref_low.contains("stub") {
            return Err(format!("invalid or stub proof_ref {} in {}", proof_ref, id));
        }
        if !seen_refs.insert(proof_ref.clone()) {
            return Err(format!("reused proof_ref {} in {}", proof_ref, id));
        }

        let row = ObligationRow {
            id, machine: machine.clone(), machine_def, cell_ctor,
            state_class, event_class, guard_outcome, proof_ref, reachable,
        };
        by_machine.get_mut(&machine).unwrap().push(row.clone());
        rows.push(row);
    }

    for &(mname, _, _, _) in &MACHINES {
        if by_machine[mname].is_empty() {
            return Err(format!("machine {} has 0 rows in manifest", mname));
        }
    }
    Ok((sv, rows, by_machine))
}

fn find_lake_bin() -> String {
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join(".elan/bin/lake");
        if cand.exists() {
            return cand.to_string_lossy().into_owned();
        }
    }
    "lake".into()
}

pub fn run_coverage_check(
    formal_dir: &Path,
    manifest_val: &JsonVal,
    write_oracle: bool,
    skip_lake_build: bool,
) -> Result<CoverageSummary, String> {
    let (sv, obs, by_machine) = validate_manifest(manifest_val)?;

    let specs_dir = formal_dir.join("Specs");
    let mut spec_mods: Vec<String> = fs::read_dir(&specs_dir)
        .map_err(|e| format!("read_dir {}: {}", specs_dir.display(), e))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
        .filter_map(|p| p.file_stem().and_then(|s| s.to_str()).map(String::from))
        .filter(|s| s != "CoverageOracle" && s != "ConformanceRunner" && !s.starts_with('_'))
        .collect();
    spec_mods.sort();

    let mut lines: Vec<String> = spec_mods.iter().map(|m| format!("import Specs.{}", m)).collect();
    lines.push(String::new());
    lines.push("/-! Auto-generated by native Ring-0 `raisin-verify coverage` (Schema v3 / F15 / VER-002) — DO NOT HAND-EDIT. -/".into());
    lines.push(String::new());
    lines.push("namespace RaisinFormal.CoverageOracle".into());
    lines.push("open RaisinFormal.TypedCoverage RaisinFormal.StateMachines RaisinFormal.MirTV RaisinFormal.X86Refinement RaisinFormal.PipelineRefinement".into());
    lines.push(String::new());

    for row in &obs {
        let rb = if row.reachable { "true" } else { "false" };
        lines.push(format!(
            "example : RaisinFormal.TypedCoverage.CellObligation {} {} {} := {}",
            row.machine_def, rb, row.cell_ctor, row.proof_ref
        ));
        lines.push(format!("#print axioms {}", row.proof_ref));
    }
    lines.push(String::new());

    let mut extra_audited: Vec<String> = Vec::new();
    for &(mname, cap, low, _) in &MACHINES {
        let mrows = &by_machine[mname];
        let items: Vec<String> = mrows.iter().map(|r| {
            let rb = if r.reachable { "true" } else { "false" };
            let meta = format!(
                "⟨{}, {}, {}, {}⟩",
                lean_str(&r.id), lean_str(&r.state_class), lean_str(&r.event_class), lean_str(&r.guard_outcome)
            );
            format!("  ({}, {}, {})", r.cell_ctor, meta, rb)
        }).collect();
        let list_lit = format!("[\n{}\n]", items.join(",\n"));
        lines.push(format!("-- Manifest bijection + 4-field metadata equality for {} ({} cells)", mname, mrows.len()));
        lines.push(format!(
            "example : ({}) =\n    allCells_{}.map (fun c => (c, cellSpec_{} c, {}CellReachable c)) := rfl",
            list_lit, cap, cap, low
        ));
        for thm in [
            format!("RaisinFormal.TypedCoverage.allCells_{}_complete", cap),
            format!("RaisinFormal.TypedCoverage.{}_init_implies_inv", low),
            format!("RaisinFormal.TypedCoverage.classify_{}_iff", cap),
            format!("RaisinFormal.TypedCoverage.{}_exhaustive", low),
        ] {
            lines.push(format!("#check @{}", thm));
            lines.push(format!("#print axioms {}", thm));
            extra_audited.push(thm);
        }
        lines.push(String::new());
    }

    // Exact 17-conjunct canonical master theorem type assertion (F15)
    lines.push("-- F15 Exact Kernel Type Lock on master_cross_machine_soundness".into());
    lines.push("example :".into());
    lines.push("    (∀ c : CfgCell, CellObligation cfgMachine (cfgCellReachable c) c) ∧".into());
    lines.push("    (∀ c : ArenaCell, CellObligation arenaMachine (arenaCellReachable c) c) ∧".into());
    lines.push("    (∀ c : ProvCell, CellObligation provMachine (provCellReachable c) c) ∧".into());
    lines.push("    (∀ c : DbmCell, CellObligation dbmMachine (dbmCellReachable c) c) ∧".into());
    lines.push("    (∀ c : OptCell, CellObligation optMachine (optCellReachable c) c) ∧".into());
    lines.push("    (∀ c : TtCell, CellObligation ttMachine (ttCellReachable c) c) ∧".into());
    lines.push("    (∀ c : X86Cell, CellObligation x86Machine (x86CellReachable c) c) ∧".into());
    lines.push("    (∀ c : PipeCell, CellObligation pipeMachine (pipeCellReachable c) c) ∧".into());
    lines.push("    (∀ st op c, classifyCfg st op (cfgStepFn st op).2 = c ↔ CellSem_Cfg c st op (cfgStepFn st op).2 (cfgStepFn st op).1) ∧".into());
    lines.push("    (∀ st op c, classifyArena st op (arenaStepFn st op).2 = c ↔ CellSem_Arena c st op (arenaStepFn st op).2 (arenaStepFn st op).1) ∧".into());
    lines.push("    (∀ st op c, classifyProv st op (provLeaseStepFn st op).2 = c ↔ CellSem_Prov c st op (provLeaseStepFn st op).2 (provLeaseStepFn st op).1) ∧".into());
    lines.push("    (∀ st op c, classifyDbm st op (dbmStepFn st op).2 = c ↔ CellSem_Dbm c st op (dbmStepFn st op).2 (dbmStepFn st op).1) ∧".into());
    lines.push("    (∀ t op c, classifyOpt t op (optTrackStepFn t op).2 = c ↔ CellSem_Opt c t op (optTrackStepFn t op).2 (optTrackStepFn t op).1) ∧".into());
    lines.push("    (∀ st op c, classifyTt st op (ttKernStepFn st op).2 = c ↔ CellSem_Tt c st op (ttKernStepFn st op).2 (ttKernStepFn st op).1) ∧".into());
    lines.push("    (∀ st i c, classifyX86 st i (x86CfgExecInst st i).2 = c ↔ CellSem_X86 c st i (x86CfgExecInst st i).2 (x86CfgExecInst st i).1) ∧".into());
    lines.push("    (∀ st op c, classifyPipe st op (pipeStepFn st op).2 = c ↔ CellSem_Pipe c st op (pipeStepFn st op).2 (pipeStepFn st op).1) ∧".into());
    lines.push("    ((∀ (env : RaisinFormal.AntiCartesian.TyEnv) (tl : RaisinFormal.AntiCartesian.TableLayout) (_hv : RaisinFormal.AntiCartesian.ValidTableLayout env tl)".into());
    lines.push("        (i : Nat) (hi : i < tl.cols.length) (st : X86CfgState) (d : ZmmId) (breg : RegId),".into());
    lines.push("        st.faulted = false → st.halted = false → (st.gpr breg).toNat % 64 = 0 →".into());
    lines.push("        (st.gpr breg).toNat + tl.cols[i].byteOffset < X86_U64_LIMIT →".into());
    lines.push("        let colPtr : BitVec 64 := st.gpr breg + BitVec.ofNat 64 tl.cols[i].byteOffset".into());
    lines.push("        let stCol : X86CfgState := setCfgGpr st breg colPtr".into());
    lines.push("        colPtr.toNat = (st.gpr breg).toNat + tl.cols[i].byteOffset ∧".into());
    lines.push("        colPtr.toNat % 64 = 0 ∧".into());
    lines.push("        (x86CfgExecInst stCol (.vmovapsLoad d breg)).2 ≠ .errMisalignedFault ∧".into());
    lines.push("        ((List.finRange 16).all (fun l => lanePermOk st.perm colPtr.toNat l.val) = true →".into());
    lines.push("          (x86CfgExecInst stCol (.vmovapsLoad d breg)).2 = .okNext ∧".into());
    lines.push("          (x86CfgExecInst stCol (.vmovapsLoad d breg)).1.events =".into());
    lines.push("            st.events ++ (List.finRange 16).map (fun l => MemEvent.read (colPtr.toNat + l.val * 4) 4))) ∧".into());
    lines.push("     (∀ (st : ArenaState), Reachable arenaMachine st →".into());
    lines.push("        PairwiseDisjointHandles st.handles ∧".into());
    lines.push("        ∀ h ∈ st.handles, (st.base + h.base) % 64 = 0 ∧ h.base + h.size ≤ st.cursor) ∧".into());
    lines.push("     (∀ (dbm : DbmState) (a b : Nat) (limit : Int),".into());
    lines.push("        (dbmStepFn dbm (.query a b limit)).2 = .okEntailed →".into());
    lines.push("        (∃ ρ : Nat → Int, ∀ e ∈ dbm.edges, e.holds ρ) ∧".into());
    lines.push("        (∀ ρ : Nat → Int, (∀ e ∈ dbm.edges, e.holds ρ) → ρ a - ρ b ≤ limit)) ∧".into());
    lines.push("     (∀ (pst : PipeStepState) (op : PipeOp), Reachable pipeMachine pst →".into());
    lines.push("        (pipeStepFn pst op).2 ≠ .errUnmatchedTrap ∧".into());
    lines.push("        (∀ v, (pipeStepFn pst .execVerified).2 = .okVerifiedMatch v →".into());
    lines.push("          runCMirFuel pst.fuel (progAt pst.origProg) pipeMirInit =".into());
    lines.push("          runCX86Fuel pst.fuel (progAt pst.x86ProgL) (pipeX86Init pst.abiOk pst.corruptSpill)))) :=".into());
    lines.push(format!("  {}", CANONICAL_MASTER_THEOREM));
    lines.push(String::new());

    for &thm in std::iter::once(&CANONICAL_MASTER_THEOREM).chain(CORE_SOUNDNESS_THEOREMS.iter()) {
        lines.push(format!("#check @{}", thm));
        lines.push(format!("#print axioms {}", thm));
        extra_audited.push(thm.to_string());
    }
    lines.push(String::new());
    lines.push("end RaisinFormal.CoverageOracle".into());

    let oracle_src = lines.join("\n") + "\n";
    let oracle_target = if write_oracle {
        specs_dir.join("CoverageOracle.lean")
    } else {
        specs_dir.join(format!("_CoverageOracleDryRun_{}.lean", std::process::id()))
    };
    fs::write(&oracle_target, &oracle_src)
        .map_err(|e| format!("write {}: {}", oracle_target.display(), e))?;

    let lake = find_lake_bin();
    let result = (|| -> Result<String, String> {
        if !skip_lake_build {
            let b = Command::new(&lake).arg("build").current_dir(formal_dir).output()
                .map_err(|e| format!("spawn lake build: {}", e))?;
            if !b.status.success() {
                return Err(format!(
                    "lake build failed:\n{}\n{}",
                    String::from_utf8_lossy(&b.stdout),
                    String::from_utf8_lossy(&b.stderr)
                ));
            }
        }
        let c = Command::new(&lake)
            .args(["env", "lean"])
            .arg(&oracle_target)
            .current_dir(formal_dir)
            .output()
            .map_err(|e| format!("spawn lake env lean: {}", e))?;
        let out = format!("{}\n{}", String::from_utf8_lossy(&c.stdout), String::from_utf8_lossy(&c.stderr));
        if !c.status.success() {
            return Err(format!("Typed CoverageOracle failed Lean 4 kernel check:\n{}", out));
        }
        Ok(out)
    })();

    if !write_oracle {
        let _ = fs::remove_file(&oracle_target);
    }
    let out = result?;

    // Audit every `#print axioms` output line
    if out.contains("sorryAx") {
        return Err("sorryAx detected in CoverageOracle output".into());
    }
    if out.contains("Lean.ofReduceBool") || out.contains("Lean.trustCompiler") {
        return Err("unsafe compiler reduction axiom (ofReduceBool/trustCompiler) detected".into());
    }

    let mut observed: BTreeSet<String> = BTreeSet::new();
    let mut bad_axioms: Vec<String> = Vec::new();
    let mut verified_theorems = 0usize;

    // Parse multiline `'Theorem' depends on axioms: [...]` OR `'Theorem' does not depend on any axioms`
    let mut idx = 0usize;
    let bytes = out.as_bytes();
    while idx < bytes.len() {
        if bytes[idx] == b'\'' {
            let start = idx + 1;
            if let Some(end_rel) = out[start..].find('\'') {
                let name = &out[start..start + end_rel];
                let after = &out[start + end_rel + 1..];
                let after_trim = after.trim_start();
                if after_trim.starts_with("does not depend on any axioms") {
                    observed.insert(name.to_string());
                    verified_theorems += 1;
                    idx = start + end_rel + 1;
                    continue;
                } else if let Some(rest) = after_trim.strip_prefix("depends on axioms:") {
                    let rest_trim = rest.trim_start();
                    if let Some(bracket_rest) = rest_trim.strip_prefix('[') {
                        if let Some(close) = bracket_rest.find(']') {
                            let ax_list = &bracket_rest[..close];
                            observed.insert(name.to_string());
                            verified_theorems += 1;
                            for ax in ax_list.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                                if !ALLOWED_AXIOMS.contains(&ax) {
                                    bad_axioms.push(format!("{}: disallowed axiom {}", name, ax));
                                }
                            }
                            idx = start + end_rel + 1;
                            continue;
                        }
                    }
                }
            }
        }
        idx += 1;
    }

    if !bad_axioms.is_empty() {
        return Err(format!("disallowed axioms detected:\n  {}", bad_axioms.join("\n  ")));
    }

    let mut expected: BTreeSet<String> = obs.iter().map(|r| r.proof_ref.clone()).collect();
    for e in &extra_audited { expected.insert(e.clone()); }
    if observed != expected {
        let missing: Vec<_> = expected.difference(&observed).take(10).cloned().collect();
        let extra: Vec<_> = observed.difference(&expected).take(10).cloned().collect();
        return Err(format!("exact theorem audit set mismatch (F15): missing={:?}, unexpected={:?}", missing, extra));
    }

    // Raw sorry/axiom source scan across formal/Specs/*.lean
    for entry in fs::read_dir(&specs_dir).map_err(|e| e.to_string())? {
        let p = entry.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|s| s.to_str()) != Some("lean") { continue; }
        let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if fname.starts_with('_') { continue; }
        let txt = fs::read_to_string(&p).map_err(|e| e.to_string())?;
        let stripped = strip_lean_block_comments(&txt);
        for (li, raw) in stripped.lines().enumerate() {
            let code = raw.split("--").next().unwrap_or("").trim();
            if has_word(code, "sorry") || code.starts_with("axiom ") {
                return Err(format!("forbidden sorry/axiom in {}:{}: {}", fname, li + 1, code));
            }
        }
    }

    let mut machines = BTreeMap::new();
    let mut reachable_cells = 0usize;
    let mut unreachable_cells = 0usize;
    for &(mname, _, _, _) in &MACHINES {
        let rc = by_machine[mname].iter().filter(|r| r.reachable).count();
        let uc = by_machine[mname].len() - rc;
        machines.insert(mname.to_string(), (rc, uc));
        reachable_cells += rc;
        unreachable_cells += uc;
    }

    Ok(CoverageSummary {
        schema_version: sv,
        total_cells: obs.len(),
        reachable_cells,
        unreachable_cells,
        total_axiom_audits: verified_theorems,
        core_theorems_verified: CORE_SOUNDNESS_THEOREMS.len(),
        machines,
    })
}

fn strip_lean_block_comments(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let b = s.as_bytes();
    let mut i = 0;
    let mut depth = 0usize;
    while i < b.len() {
        if i + 1 < b.len() && b[i] == b'/' && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < b.len() && b[i] == b'-' && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            out.push(b[i] as char);
            i += 1;
        } else {
            if b[i] == b'\n' { out.push('\n'); }
            i += 1;
        }
    }
    out
}

fn has_word(s: &str, word: &str) -> bool {
    let bytes = s.as_bytes();
    let w = word.as_bytes();
    if w.len() > bytes.len() { return false; }
    for i in 0..=bytes.len() - w.len() {
        if &bytes[i..i + w.len()] == w {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_ok = i + w.len() == bytes.len() || !(bytes[i + w.len()].is_ascii_alphanumeric() || bytes[i + w.len()] == b'_');
            if prev_ok && next_ok { return true; }
        }
    }
    false
}

/// P1-02: Execute 4 REAL independently corrupted manifests against the live Lean 4.29 kernel and
/// validator, asserting ALL 4 fail closed for exact expected reasons!
pub fn run_coverage_self_test(formal_dir: &Path, base_manifest: &JsonVal) -> Result<Vec<String>, String> {
    let mut passed = Vec::new();

    // 1. delete_row: remove row 0 -> MUST fail Lean 4.29 kernel manifest bijection check!
    {
        let mut m = base_manifest.clone();
        m.get_mut("obligations").and_then(|v| v.as_arr_mut()).unwrap().remove(0);
        match run_coverage_check(formal_dir, &m, false, true) {
            Ok(_) => return Err("SELF-TEST FAIL (delete_row): corrupted manifest unexpectedly passed!".into()),
            Err(e) if e.contains("Lean 4 kernel check") || e.contains("type mismatch") || e.contains("rfl") => {
                passed.push("delete_row:REJECTED_BY_LEAN_KERNEL".into());
            }
            Err(e) => return Err(format!("SELF-TEST FAIL (delete_row): rejected for wrong reason: {}", e)),
        }
    }

    // 2. mutate_guard: mutate guard_outcome on row 0 -> MUST fail Lean 4.29 4-field metadata bijection!
    {
        let mut m = base_manifest.clone();
        let row0 = &mut m.get_mut("obligations").and_then(|v| v.as_arr_mut()).unwrap()[0];
        *row0.get_mut("guard_outcome").unwrap() = JsonVal::Str("MUTATED_GUARD_OUTCOME".into());
        match run_coverage_check(formal_dir, &m, false, true) {
            Ok(_) => return Err("SELF-TEST FAIL (mutate_guard): mutated guard_outcome unexpectedly passed!".into()),
            Err(e) if e.contains("Lean 4 kernel check") || e.contains("type mismatch") || e.contains("rfl") => {
                passed.push("mutate_guard:REJECTED_BY_LEAN_KERNEL".into());
            }
            Err(e) => return Err(format!("SELF-TEST FAIL (mutate_guard): rejected for wrong reason: {}", e)),
        }
    }

    // 3. string_bool: replace boolean `reachable` with string `"true"` -> MUST fail strict JSON bool check!
    {
        let mut m = base_manifest.clone();
        let row0 = &mut m.get_mut("obligations").and_then(|v| v.as_arr_mut()).unwrap()[0];
        *row0.get_mut("reachable").unwrap() = JsonVal::Str("true".into());
        match run_coverage_check(formal_dir, &m, false, true) {
            Ok(_) => return Err("SELF-TEST FAIL (string_bool): string reachable unexpectedly passed!".into()),
            Err(e) if e.contains("non-boolean 'reachable'") => {
                passed.push("string_bool:REJECTED_BY_STRICT_BOOL".into());
            }
            Err(e) => return Err(format!("SELF-TEST FAIL (string_bool): rejected for wrong reason: {}", e)),
        }
    }

    // 4. spoof_master_theorem: replace oracle_theorem -> MUST fail canonical master lock!
    {
        let mut m = base_manifest.clone();
        *m.get_mut("oracle_theorem").unwrap() = JsonVal::Str("RaisinFormal.TypedCoverage.spoofed_true".into());
        match run_coverage_check(formal_dir, &m, false, true) {
            Ok(_) => return Err("SELF-TEST FAIL (spoof_master_theorem): spoofed oracle_theorem unexpectedly passed!".into()),
            Err(e) if e.contains("oracle_theorem mismatch") => {
                passed.push("spoof_master_theorem:REJECTED_BY_CANONICAL_LOCK".into());
            }
            Err(e) => return Err(format!("SELF-TEST FAIL (spoof_master_theorem): rejected for wrong reason: {}", e)),
        }
    }

    Ok(passed)
}

pub fn summary_to_json(s: &CoverageSummary, self_tests: &[String]) -> String {
    let st_json = self_tests.iter().map(|x| format!("\"{}\"", x)).collect::<Vec<_>>().join(", ");
    let m_json = s
        .machines
        .iter()
        .map(|(k, (r, u))| format!("    \"{}\": {{\"reachable\": {}, \"unreachable\": {}, \"total\": {}}}", k, r, u, r + u))
        .collect::<Vec<_>>()
        .join(",\n");
    format!(
        "{{\n  \"status\": \"PASS\",\n  \"schema_version\": {},\n  \"total_cells\": {},\n  \"reachable_cells\": {},\n  \"unreachable_cells\": {},\n  \"manifest_bijection_machines_verified\": 8,\n  \"core_soundness_theorems_verified\": {},\n  \"total_axiom_audits\": {},\n  \"axioms_clean\": true,\n  \"self_tests\": [{}],\n  \"machines\": {{\n{}\n  }}\n}}\n",
        s.schema_version, s.total_cells, s.reachable_cells, s.unreachable_cells,
        s.core_theorems_verified, s.total_axiom_audits, st_json, m_json
    )
}
