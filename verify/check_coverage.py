#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Mechanical Typed Anti-Cartesian Linear Cell & Multi-Hop Lean 4 Coverage Oracle Verifier (Schema v3 / R3-8 / F15).

Enforces fail-closed end-to-end soundness between `formal/coverage_obligations.json` and Lean 4.29:
1. Parses `formal/coverage_obligations.json` (schema_version >= 3) and rejects:
   - Any `oracle_theorem` other than the canonical hardcoded `CANONICAL_MASTER_THEOREM` (`F15`).
   - Non-boolean `reachable` values (strict `type(row["reachable"]) is bool` — rejects `"false"`, `0`, etc.).
   - Missing/empty `id`, `machine`, `machine_def`, `cell_ctor`, `state_class`, `event_class`,
     `guard_outcome`, or `proof_ref`.
   - Duplicate `id`, duplicate `cell_ctor`, duplicate `proof_ref`, or unknown/missing machines.
2. Generates `formal/Specs/CoverageOracle.lean` emitting **EXACT LEAN 4 KERNEL ASSERTIONS**:
   a. For ALL 139 cells:
      `example : RaisinFormal.TypedCoverage.CellObligation <mdef> <true|false> <cctor> := <proof_ref>`
      plus `#print axioms <proof_ref>`.
   b. **Exact 1:1 Manifest Bijection & 4-Field Metadata Equality** for ALL 8 machines:
      `example : [ (<cctor>, ⟨"<id>", "<state_class>", "<event_class>", "<guard_outcome>"⟩, <reach>), ... ]`
      `        = allCells_<M>.map (fun c => (c, cellSpec_<M> c, <m>CellReachable c)) := rfl`
      Deleting ANY row, reordering/mutating ANY of the 4 metadata fields, or flipping `reachable`
      causes an immediate Lean 4 kernel type error!
   c. **Exact Kernel Type Assertion (`F15`)** on `master_cross_machine_soundness` proving its FULL
      8-machine exhaustion + 8-machine `classify_<M>_iff` conjunction type (NEVER just `#check`!).
   d. `#check` + `#print axioms` on all 8 `allCells_<M>_complete`, `<m>_init_implies_inv`,
      `classify_<M>_iff`, `<m>_exhaustive`, `master_cross_machine_soundness`, and 36 core soundness
      & counterexample-closure theorems across all 7 spec modules, with **exact set equality**
      between observed `#print axioms` names and expected theorem names (`F15`).
3. Runs `lake build` + `lake env lean Specs/CoverageOracle.lean` and fails closed on ANY error,
   ANY `sorryAx`, ANY `Lean.ofReduceBool`/`Lean.trustCompiler`, or ANY axiom outside
   `{propext, Classical.choice, Quot.sound}`.
"""
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
COV_JSON = FORMAL / "coverage_obligations.json"
ORACLE_LEAN = FORMAL / "Specs" / "CoverageOracle.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CANONICAL_MASTER_THEOREM = "RaisinFormal.TypedCoverage.master_cross_machine_soundness"

# Canonical 8-machine registry: (json_name, CapPrefix, lowPrefix, machine_def)
MACHINES = [
    ("CFGProver",  "Cfg",   "cfg",   "RaisinFormal.TypedCoverage.cfgMachine"),
    ("Arena",      "Arena", "arena", "RaisinFormal.TypedCoverage.arenaMachine"),
    ("ProvLease",  "Prov",  "prov",  "RaisinFormal.TypedCoverage.provMachine"),
    ("DBM",        "Dbm",   "dbm",   "RaisinFormal.TypedCoverage.dbmMachine"),
    ("OptSSA",     "Opt",   "opt",   "RaisinFormal.TypedCoverage.optMachine"),
    ("TTKernel",   "Tt",    "tt",    "RaisinFormal.TypedCoverage.ttMachine"),
    ("X86CFG",     "X86",   "x86",   "RaisinFormal.TypedCoverage.x86Machine"),
    ("Pipeline",   "Pipe",  "pipe",  "RaisinFormal.TypedCoverage.pipeMachine"),
]

CORE_ROUND3_THEOREMS = [
    "RaisinFormal.AntiCartesian.law1_table_layout_excludes_recursive",
    "RaisinFormal.AntiCartesian.law1_dup_field_path_impossible",
    "RaisinFormal.AntiCartesian.law1_overlapping_column_offsets_impossible",
    "RaisinFormal.AntiCartesian.law1_empty_field_path_and_unpadded_bytes_impossible",
    "RaisinFormal.AntiCartesian.law1_bogus_field_or_extra_bytes_impossible",
    "RaisinFormal.StateMachines.cfg_redef_out_of_width_rejected",
    "RaisinFormal.StateMachines.arena_overlapping_initial_not_wf",
    "RaisinFormal.StateMachines.arena_foreign_handle_rejected",
    "RaisinFormal.StateMachines.arena_unaligned_base_0x1004_traps_at_cap64",
    "RaisinFormal.StateMachines.prov_alloc_u64_overflow_rejected",
    "RaisinFormal.StateMachines.dbm_neg_cycle_implies_unsat",
    "RaisinFormal.StateMachines.dbm_member_edge_overflow_rejected",
    "RaisinFormal.StateMachines.dbm_disconnected_neg_cycle_detected",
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
    "RaisinFormal.TypedCoverage.x86_f11_counterexamples_closed",
    "RaisinFormal.PipelineRefinement.concrete_pipeline_e2e_soundness",
    "RaisinFormal.PipelineRefinement.concrete_corrupt_spill_breaks_refinement",
    "RaisinFormal.PipelineRefinement.runCX86Fuel_eq_runCMirFuel",
    "RaisinFormal.PipelineRefinement.pipe_corrupt_spill_triggers_unmatched_trap",
    "RaisinFormal.PipelineRefinement.pipe_exec_verified_implies_obs_eq",
    "RaisinFormal.PipelineRefinement.pipe_stage3_cannot_self_init",
    "RaisinFormal.PipelineRefinement.pipe_init_implies_wf",
    "RaisinFormal.TypedCoverage.cross_machine_invariant_transfer",
]


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def validate_manifest(data: dict) -> tuple[list[dict], dict[str, list[dict]]]:
    if not isinstance(data, dict):
        raise ValueError("manifest root must be a JSON object")
    if data.get("schema_version", 0) < 3:
        raise ValueError("schema_version < 3 (R3-8 requires manifest bijection & classify_iff v3)")
    if data.get("oracle_theorem") != CANONICAL_MASTER_THEOREM:
        raise ValueError(
            f"oracle_theorem mismatch (F15): got {data.get('oracle_theorem')!r}, "
            f"expected canonical {CANONICAL_MASTER_THEOREM!r}"
        )
    obs = data.get("obligations")
    if not isinstance(obs, list) or not obs:
        raise ValueError("empty or invalid obligations list")

    known_machines = {m[0]: m[3] for m in MACHINES}
    seen_ids: set[str] = set()
    seen_ctors: set[str] = set()
    seen_refs: set[str] = set()
    by_machine: dict[str, list[dict]] = {m[0]: [] for m in MACHINES}

    req_str_fields = (
        "id",
        "machine",
        "machine_def",
        "cell_ctor",
        "state_class",
        "event_class",
        "guard_outcome",
        "proof_ref",
    )

    for idx, row in enumerate(obs):
        if not isinstance(row, dict):
            raise ValueError(f"row {idx} is not an object")
        for f in req_str_fields:
            v = row.get(f)
            if not isinstance(v, str) or not v.strip():
                raise ValueError(f"row {idx} missing/invalid non-empty string field '{f}'")
        if type(row.get("reachable")) is not bool:
            raise ValueError(
                f"row {row['id']} has non-boolean 'reachable'={row.get('reachable')!r} "
                f"(type={type(row.get('reachable')).__name__}); strict JSON bool required!"
            )

        oid = row["id"]
        if oid in seen_ids:
            raise ValueError(f"duplicate obligation id {oid}")
        seen_ids.add(oid)

        m = row["machine"]
        if m not in known_machines:
            raise ValueError(f"unknown machine {m!r} in {oid}")
        if row["machine_def"] != known_machines[m]:
            raise ValueError(
                f"machine_def mismatch in {oid}: got {row['machine_def']!r}, expected {known_machines[m]!r}"
            )

        cctor = row["cell_ctor"]
        if cctor in seen_ctors:
            raise ValueError(f"duplicate cell_ctor {cctor} in {oid}")
        seen_ctors.add(cctor)

        pref = row["proof_ref"]
        if "sorry" in pref.lower() or "stub" in pref.lower():
            raise ValueError(f"invalid or stub proof_ref {pref} in {oid}")
        if pref in seen_refs:
            raise ValueError(f"reused proof_ref {pref} in {oid} (every cell requires its own typed theorem)")
        seen_refs.add(pref)

        by_machine[m].append(row)

    for mname, _, _, _ in MACHINES:
        if not by_machine[mname]:
            raise ValueError(f"machine {mname} has 0 rows in manifest")

    return obs, by_machine


def run_check(manifest_path: pathlib.Path = COV_JSON, write_oracle: bool = True) -> dict:
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    obs, by_machine = validate_manifest(data)

    oracle_thm = CANONICAL_MASTER_THEOREM
    spec_mods = sorted(
        p.stem for p in (FORMAL / "Specs").glob("*.lean")
        if p.stem != "CoverageOracle"
    )

    lines = [f"import Specs.{mod}" for mod in spec_mods]
    lines.append("")
    lines.append("/-! Auto-generated by verify/check_coverage.py (schema v3 / R3-8 / F15) — DO NOT HAND-EDIT. -/")
    lines.append("")
    lines.append("namespace RaisinFormal.CoverageOracle")
    lines.append("open RaisinFormal.TypedCoverage RaisinFormal.StateMachines RaisinFormal.MirTV RaisinFormal.X86Refinement RaisinFormal.PipelineRefinement")
    lines.append("")

    # 1. Exact typed CellObligation + #print axioms for every single cell
    for row in obs:
        rb = "true" if row["reachable"] else "false"
        lines.append(
            f"example : RaisinFormal.TypedCoverage.CellObligation {row['machine_def']} {rb} {row['cell_ctor']} := {row['proof_ref']}"
        )
        lines.append(f"#print axioms {row['proof_ref']}")
    lines.append("")

    # 2. Exact 1:1 Manifest Bijection + 4-Field Metadata Equality for ALL 8 machines (kernel `rfl`!)
    extra_audited: list[str] = []
    for mname, cap, low, _ in MACHINES:
        mrows = by_machine[mname]
        items = []
        for r in mrows:
            rb = "true" if r["reachable"] else "false"
            meta = (
                f"⟨{lean_str(r['id'])}, {lean_str(r['state_class'])}, "
                f"{lean_str(r['event_class'])}, {lean_str(r['guard_outcome'])}⟩"
            )
            items.append(f"  ({r['cell_ctor']}, {meta}, {rb})")
        list_lit = "[\n" + ",\n".join(items) + "\n]"
        lines.append(f"-- Manifest bijection + 4-field metadata equality for {mname} ({len(mrows)} cells)")
        lines.append(
            f"example : ({list_lit}) =\n"
            f"    allCells_{cap}.map (fun c => (c, cellSpec_{cap} c, {low}CellReachable c)) := rfl"
        )
        for thm in (
            f"RaisinFormal.TypedCoverage.allCells_{cap}_complete",
            f"RaisinFormal.TypedCoverage.{low}_init_implies_inv",
            f"RaisinFormal.TypedCoverage.classify_{cap}_iff",
            f"RaisinFormal.TypedCoverage.{low}_exhaustive",
        ):
            lines.append(f"#check @{thm}")
            lines.append(f"#print axioms {thm}")
            extra_audited.append(thm)
        lines.append("")

    # 3. Exact Lean 4 Kernel Type Assertion for CANONICAL_MASTER_THEOREM (F15: NEVER trust #check alone!)
    lines.append("-- F15 Exact Kernel Type Lock on master_cross_machine_soundness")
    lines.append("example :")
    lines.append("    (∀ c : CfgCell, CellObligation cfgMachine (cfgCellReachable c) c) ∧")
    lines.append("    (∀ c : ArenaCell, CellObligation arenaMachine (arenaCellReachable c) c) ∧")
    lines.append("    (∀ c : ProvCell, CellObligation provMachine (provCellReachable c) c) ∧")
    lines.append("    (∀ c : DbmCell, CellObligation dbmMachine (dbmCellReachable c) c) ∧")
    lines.append("    (∀ c : OptCell, CellObligation optMachine (optCellReachable c) c) ∧")
    lines.append("    (∀ c : TtCell, CellObligation ttMachine (ttCellReachable c) c) ∧")
    lines.append("    (∀ c : X86Cell, CellObligation x86Machine (x86CellReachable c) c) ∧")
    lines.append("    (∀ c : PipeCell, CellObligation pipeMachine (pipeCellReachable c) c) ∧")
    lines.append("    (∀ st op c, classifyCfg st op (cfgStepFn st op).2 = c ↔ CellSem_Cfg c st op (cfgStepFn st op).2 (cfgStepFn st op).1) ∧")
    lines.append("    (∀ st op c, classifyArena st op (arenaStepFn st op).2 = c ↔ CellSem_Arena c st op (arenaStepFn st op).2 (arenaStepFn st op).1) ∧")
    lines.append("    (∀ st op c, classifyProv st op (provLeaseStepFn st op).2 = c ↔ CellSem_Prov c st op (provLeaseStepFn st op).2 (provLeaseStepFn st op).1) ∧")
    lines.append("    (∀ st op c, classifyDbm st op (dbmStepFn st op).2 = c ↔ CellSem_Dbm c st op (dbmStepFn st op).2 (dbmStepFn st op).1) ∧")
    lines.append("    (∀ t op c, classifyOpt t op (optTrackStepFn t op).2 = c ↔ CellSem_Opt c t op (optTrackStepFn t op).2 (optTrackStepFn t op).1) ∧")
    lines.append("    (∀ st op c, classifyTt st op (ttKernStepFn st op).2 = c ↔ CellSem_Tt c st op (ttKernStepFn st op).2 (ttKernStepFn st op).1) ∧")
    lines.append("    (∀ st i c, classifyX86 st i (x86CfgExecInst st i).2 = c ↔ CellSem_X86 c st i (x86CfgExecInst st i).2 (x86CfgExecInst st i).1) ∧")
    lines.append("    (∀ st op c, classifyPipe st op (pipeStepFn st op).2 = c ↔ CellSem_Pipe c st op (pipeStepFn st op).2 (pipeStepFn st op).1) ∧")
    lines.append("    ((∀ (env : RaisinFormal.AntiCartesian.TyEnv) (tl : RaisinFormal.AntiCartesian.TableLayout) (_hv : RaisinFormal.AntiCartesian.ValidTableLayout env tl)")
    lines.append("        (i : Nat) (hi : i < tl.cols.length) (st : X86CfgState) (d : ZmmId) (breg : RegId),")
    lines.append("        st.faulted = false → st.halted = false → (st.gpr breg).toNat % 64 = 0 →")
    lines.append("        (st.gpr breg).toNat + tl.cols[i].byteOffset < X86_U64_LIMIT →")
    lines.append("        let colPtr : BitVec 64 := st.gpr breg + BitVec.ofNat 64 tl.cols[i].byteOffset")
    lines.append("        let stCol : X86CfgState := setCfgGpr st breg colPtr")
    lines.append("        colPtr.toNat = (st.gpr breg).toNat + tl.cols[i].byteOffset ∧")
    lines.append("        colPtr.toNat % 64 = 0 ∧")
    lines.append("        (x86CfgExecInst stCol (.vmovapsLoad d breg)).2 ≠ .errMisalignedFault ∧")
    lines.append("        ((List.finRange 16).all (fun l => lanePermOk st.perm colPtr.toNat l.val) = true →")
    lines.append("          (x86CfgExecInst stCol (.vmovapsLoad d breg)).2 = .okNext ∧")
    lines.append("          (x86CfgExecInst stCol (.vmovapsLoad d breg)).1.events =")
    lines.append("            st.events ++ (List.finRange 16).map (fun l => MemEvent.read (colPtr.toNat + l.val * 4) 4))) ∧")
    lines.append("     (∀ (st : ArenaState), Reachable arenaMachine st →")
    lines.append("        PairwiseDisjointHandles st.handles ∧")
    lines.append("        ∀ h ∈ st.handles, (st.base + h.base) % 64 = 0 ∧ h.base + h.size ≤ st.cursor) ∧")
    lines.append("     (∀ (dbm : DbmState) (a b : Nat) (limit : Int),")
    lines.append("        (dbmStepFn dbm (.query a b limit)).2 = .okEntailed →")
    lines.append("        (∃ ρ : Nat → Int, ∀ e ∈ dbm.edges, e.holds ρ) ∧")
    lines.append("        (∀ ρ : Nat → Int, (∀ e ∈ dbm.edges, e.holds ρ) → ρ a - ρ b ≤ limit)) ∧")
    lines.append("     (∀ (pst : PipeStepState) (op : PipeOp), Reachable pipeMachine pst →")
    lines.append("        (pipeStepFn pst op).2 ≠ .errUnmatchedTrap ∧")
    lines.append("        (∀ v, (pipeStepFn pst .execVerified).2 = .okVerifiedMatch v →")
    lines.append("          runCMirFuel pst.fuel (progAt pst.origProg) pipeMirInit =")
    lines.append("          runCX86Fuel pst.fuel (progAt pst.x86ProgL) (pipeX86Init pst.abiOk pst.corruptSpill)))) :=")
    lines.append(f"  {oracle_thm}")
    lines.append("")

    # 4. Master oracle + 36 core Round 3 soundness & counterexample-closure theorems
    for thm in [oracle_thm, *CORE_ROUND3_THEOREMS]:
        lines.append(f"#check @{thm}")
        lines.append(f"#print axioms {thm}")
        extra_audited.append(thm)

    lines.append("")
    lines.append("end RaisinFormal.CoverageOracle")

    oracle_src = "\n".join(lines) + "\n"
    if write_oracle:
        ORACLE_LEAN.write_text(oracle_src, encoding="utf-8")
        oracle_target = ORACLE_LEAN
    else:
        tmp = FORMAL / "Specs" / "_CoverageOracleDryRun.lean"
        tmp.write_text(oracle_src, encoding="utf-8")
        oracle_target = tmp

    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~/.elan/bin')}:{env.get('PATH', '')}"
    try:
        r_build = subprocess.run(["lake", "build"], cwd=FORMAL, env=env, text=True, capture_output=True)
        if r_build.returncode != 0:
            raise RuntimeError(f"lake build failed:\n{r_build.stdout}\n{r_build.stderr}")

        r_check = subprocess.run(
            ["lake", "env", "lean", str(oracle_target)],
            cwd=FORMAL,
            env=env,
            text=True,
            capture_output=True,
        )
        out = r_check.stdout + "\n" + r_check.stderr
        if r_check.returncode != 0:
            raise RuntimeError(f"Typed CoverageOracle failed Lean 4 kernel check:\n{out}")
    finally:
        if not write_oracle and oracle_target.exists():
            oracle_target.unlink()

    bad_axioms = []
    verified_theorems = 0
    observed_audited_names: set[str] = set()
    if "sorryAx" in out:
        bad_axioms.append("sorryAx detected in CoverageOracle output")
    if "Lean.ofReduceBool" in out or "Lean.trustCompiler" in out:
        bad_axioms.append("unsafe compiler reduction axiom (ofReduceBool/trustCompiler) detected")

    for m_ax in re.finditer(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]+)\]|does not depend on any axioms)",
        out,
        re.DOTALL,
    ):
        verified_theorems += 1
        observed_audited_names.add(m_ax.group(1))
        if m_ax.group(2):
            axs = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
            extra = axs - ALLOWED_AXIOMS
            if extra:
                bad_axioms.append(f"{m_ax.group(1)}: disallowed axioms {sorted(extra)}")

    if bad_axioms:
        raise RuntimeError("disallowed axioms or sorryAx detected:\n  " + "\n  ".join(bad_axioms))

    expected_audited_names = {r["proof_ref"] for r in obs} | set(extra_audited)
    if observed_audited_names != expected_audited_names:
        missing = sorted(expected_audited_names - observed_audited_names)
        unexpected = sorted(observed_audited_names - expected_audited_names)
        raise RuntimeError(
            f"exact theorem audit set mismatch (F15): missing={missing[:10]}, unexpected={unexpected[:10]}"
        )
    expected_audits = len(obs) + len(extra_audited)
    if verified_theorems < expected_audits:
        raise RuntimeError(
            f"expected >= {expected_audits} verified theorem axiom audits, got {verified_theorems}"
        )

    # Scan all Lean spec files for raw `sorry` or `axiom ` declarations
    for lf in sorted((FORMAL / "Specs").glob("*.lean")):
        if lf.name.startswith("_CoverageOracle"):
            continue
        txt = lf.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        for i, l in enumerate(no_block.splitlines(), 1):
            code = l.split("--", 1)[0].strip()
            if re.search(r"\bsorry\b", code) or code.startswith("axiom "):
                raise RuntimeError(f"forbidden sorry/axiom in {lf.name}:{i}: {code}")

    machines_summary = {}
    reachable_cnt = 0
    unreachable_cnt = 0
    for mname, _, _, _ in MACHINES:
        rc = sum(1 for r in by_machine[mname] if r["reachable"])
        uc = sum(1 for r in by_machine[mname] if not r["reachable"])
        machines_summary[mname] = {"reachable": rc, "unreachable": uc, "total": rc + uc}
        reachable_cnt += rc
        unreachable_cnt += uc

    return {
        "status": "PASS",
        "schema_version": data.get("schema_version"),
        "round": data.get("round"),
        "typed_obligations_verified": len(obs),
        "total_cells": len(obs),
        "reachable_cells": reachable_cnt,
        "unreachable_cells": unreachable_cnt,
        "unique_verified_theorems": len(obs),
        "manifest_bijection_machines_verified": len(MACHINES),
        "classifier_iff_theorems_verified": len(MACHINES),
        "init_implies_inv_theorems_verified": len(MACHINES),
        "core_round3_theorems_verified": len(CORE_ROUND3_THEOREMS),
        "total_axiom_audits": verified_theorems,
        "machines_covered": len(MACHINES),
        "machines": machines_summary,
        "axioms_clean": True,
    }


def main() -> int:
    try:
        summary = run_check(COV_JSON, write_oracle=True)
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
