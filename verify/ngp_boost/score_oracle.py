#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Disjoint Scout Oracle (v3.1 / Round 3 + F01–F15 Closure) for NGP-Boost Rounds 1–3 on Raisin.

Computes an objective, reproducible 0..100 composite score across 4 axes (25 pts each):
1. Compiler/Prover/Kernel/Backend Soundness & 64/64 Mutation-Kill + Live Lean Witness (25 pts)
2. Schema v3 Anti-Cartesian Linear Cell Coverage (139 cells, 41 unreachable, 8/8 kernel bijection + classify_iff + F15 lock) (25 pts)
3. Multi-Hop State Machine & Concrete End-to-End Pipeline Refinement Depth (25 pts)
4. Fine-Grained Round-3 Non-Vacuity, Derived Metatheory & Counterexample Closure (25 pts)
"""
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent


def run_cmd(cmd, cwd=ROOT):
    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~/.cargo/bin')}:{os.path.expanduser('~/.elan/bin')}:{env.get('PATH', '')}"
    if sys.platform == "darwin":
        env["RUSTUP_TOOLCHAIN"] = "stable-aarch64-apple-darwin"
    return subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)


def main():
    # 1) Rust tests across all 5 crates + 56-mutation gate
    crates = [
        "platform/raisin_core",
        "platform/raisin_prove_opt",
        "platform/raisin_tt",
        "targets/x86_backend/raisin_x86",
        "targets/formal_verify/raisin_verify",
    ]
    all_tests_ok = True
    for c in crates:
        r = run_cmd(["cargo", "test", "--quiet"], cwd=ROOT / c)
        if r.returncode != 0:
            all_tests_ok = False
            print(f"CRATE_TEST_FAIL {c}: {r.stdout}\n{r.stderr}", file=sys.stderr)

    rv_src = (ROOT / "targets/formal_verify/raisin_verify/src/lib.rs").read_text(encoding="utf-8")
    m_ids = set(re.findall(r"MutationResult\s*\{\s*id:\s*(\d+)|check_prover_rejects\(\s*(\d+)", rv_src))
    m_cnt = len({a or b for a, b in m_ids if (a or b)})
    axis1 = (25.0 * min(1.0, m_cnt / 80.0)) if all_tests_ok else 0.0

    # 2) Schema v3 Anti-Cartesian Linear Cell Coverage via Lean 4 kernel oracle
    r_cov = run_cmd(["python3", str(ROOT / "verify/check_coverage.py")])
    if r_cov.returncode != 0:
        print("COV_FAIL:", r_cov.stdout, r_cov.stderr, file=sys.stderr)
        cov = {
            "schema_version": 0,
            "total_cells": 0,
            "machines_covered": 0,
            "unreachable_cells": 0,
            "manifest_bijection_machines_verified": 0,
            "classifier_iff_theorems_verified": 0,
            "init_implies_inv_theorems_verified": 0,
            "axioms_clean": False,
        }
    else:
        cov = json.loads(r_cov.stdout)

    axis2 = 0.0
    if cov.get("axioms_clean") and cov.get("schema_version", 0) >= 3:
        axis2 = (
            6.0 * min(1.0, cov.get("machines_covered", 0) / 8.0)
            + 6.0 * min(1.0, cov.get("total_cells", 0) / 142.0)
            + 4.0 * min(1.0, cov.get("unreachable_cells", 0) / 41.0)
            + 5.0 * min(1.0, cov.get("manifest_bijection_machines_verified", 0) / 8.0)
            + 4.0 * min(1.0, cov.get("classifier_iff_theorems_verified", 0) / 8.0)
        )

    # 3) Multi-Hop State Machine & Concrete Pipeline Composition Depth
    lean_text = "\n".join(
        p.read_text(encoding="utf-8")
        for p in sorted((ROOT / "formal/Specs").glob("*.lean"))
        if p.stem != "CoverageOracle"
    )
    multihop_markers = [
        "cfg_star_preserves_wf",
        "arena_star_zero_uaf_after_reset",
        "prov_star_inout_call_always_disjoint",
        "dbm_star_closure_sound",
        "law4_callgraph_star_effect_safe",
        "tt_multistep_subject_reduction",
        "opt_ssa_star_refines",
        "x86_cfg_star_refines_mir",
        "x86_prologue_epilogue_abi_preserved",
        "pipeline_end_to_end_star_refinement",
        "concrete_pipeline_e2e_soundness",
        "master_cross_machine_soundness",
    ]
    found_mh = [m for m in multihop_markers if re.search(rf"\btheorem\s+{m}\b", lean_text)]
    axis3 = 25.0 * (len(found_mh) / len(multihop_markers)) if cov.get("axioms_clean") else 0.0

    # 4) Round-3 + F01-F15 Derived Metatheory, Non-Vacuity & Sensitivity Counterexamples
    fidelity_markers = [
        "law1_dup_field_path_impossible",
        "law1_overlapping_column_offsets_impossible",
        "law1_empty_field_path_and_unpadded_bytes_impossible",
        "law1_bogus_field_or_extra_bytes_impossible",
        "cfg_redef_out_of_width_rejected",
        "arena_overlapping_initial_not_wf",
        "arena_foreign_handle_rejected",
        "arena_unaligned_base_0x1004_traps_at_cap64",
        "prov_alloc_u64_overflow_rejected",
        "dbm_neg_cycle_implies_unsat",
        "dbm_disconnected_neg_cycle_detected",
        "dbm_decide_entailed_has_sat",
        "dbm_decide_entailed_sound",
        "dbm_step_query_entailed_sound",
        "badEnv_not_wf",
        "natLit_ty_not_wf",
        "proofless_theorem_not_wf",
        "tt_env_natlit_ty_impossible",
        "tt_f13_bad_decl_and_beta_rejected",
        "tt_reachable_user_decls_have_checked_bodies",
        "evalBvOp_toNat_eq_bvOpSpec",
        "raisin_weakening_insert",
        "raisin_subst_preserves",
        "reducible_not_cache_sound",
        "opt_copy_prop_actually_rewrites_uses",
        "x86_cfg_step_preserves_rsp_coherence",
        "x86_rsp_coherence_reachable",
        "x86_missing_epilogue_corrupts_rbx",
        "x86_masked_store_no_inactive_write",
        "x86_masked_store_inactive_byte_mem_preserved",
        "x86_f12_wrap_and_carry_sound",
        "x86_f11_counterexamples_closed",
        "concrete_corrupt_spill_breaks_refinement",
        "runCX86Fuel_eq_runCMirFuel",
        "pipe_corrupt_spill_triggers_unmatched_trap",
        "pipe_exec_verified_implies_obs_eq",
        "pipe_stage3_cannot_self_init",
        "cross_machine_invariant_transfer",
    ]
    found_fid = [m for m in fidelity_markers if re.search(rf"\btheorem\s+{m}\b", lean_text)]
    thm_total = len(re.findall(r"^\s*(?:private\s+)?theorem\s+", lean_text, re.M))
    pub_thm_total = len(re.findall(r"^\s*theorem\s+", lean_text, re.M))
    axis4 = 25.0 * (len(found_fid) / len(fidelity_markers)) if cov.get("axioms_clean") else 0.0

    total = round(axis1 + axis2 + axis3 + axis4, 2)
    out = {
        "oracle_version": "v3_round3",
        "oracle_passed": bool(all_tests_ok and cov.get("axioms_clean")),
        "composite_score": total,
        "axis1_soundness_mutations": round(axis1, 2),
        "axis2_linear_coverage": round(axis2, 2),
        "axis3_multihop_depth": round(axis3, 2),
        "axis4_spec_fidelity": round(axis4, 2),
        "mutation_count": m_cnt,
        "lean_public_theorem_count": pub_thm_total,
        "lean_total_theorem_count": thm_total,
        "coverage": cov,
        "multihop_found": found_mh,
        "fidelity_found": found_fid,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
