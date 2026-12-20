// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RaisinTT — Ring-0 "Better Lean" Dependent-Type & Proof Kernel (0 external crates).

pub mod batch;
pub mod kernel;

pub use batch::{
    check_batch_parallel, export_to_lean4, generate_benchmark_suite, obligations_from_mir,
    BatchResult, BvAst, ObligationKind, ProofObligation,
};
pub use kernel::{check_dbm_goal, eval_bv_op, mask_bv, verify_dbm_goal, Arena, BvOp, DbmCheckVerdict, Decl, Level, NatOp, Term, TermId};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependent_polymorphic_id_typechecks() {
        // id : (A : Type 0) -> (x : A) -> A := fun A => fun x => x
        let mut a = Arena::new();
        let type0 = a.mk(Term::Sort(1));
        let v0 = a.mk(Term::Var(0));
        let v1 = a.mk(Term::Var(1));
        let inner_pi = a.mk(Term::Pi { dom: v0, body: v1 });
        let id_ty = a.mk(Term::Pi { dom: type0, body: inner_pi });
        let inner_lam = a.mk(Term::Lam { dom: v0, body: v0 });
        let id_val = a.mk(Term::Lam { dom: type0, body: inner_lam });
        a.check_decl("id".into(), id_ty, id_val, false).unwrap();

        // Check `id Nat 42 = 42` via `Refl`
        let id_c = a.mk(Term::Const("id".into()));
        let nat = a.mk(Term::Const("Nat".into()));
        let n42 = a.mk(Term::NatLit(42));
        let app1 = a.mk(Term::App { fun: id_c, arg: nat });
        let app2 = a.mk(Term::App { fun: app1, arg: n42 });
        let goal = a.mk(Term::Eq { ty: nat, lhs: app2, rhs: n42 });
        let pf = a.mk(Term::Refl { ty: nat, val: n42 });
        a.check_decl("id_42".into(), goal, pf, true).unwrap();
    }

    #[test]
    fn rejects_false_bv_and_false_dbm_proofs() {
        let mut a = Arena::new();
        let bv32 = a.mk(Term::Const("BitVec32".into()));
        let x = a.mk(Term::Var(0));
        let c1 = a.mk(Term::BvLit { width: 32, val: 1 });
        let xp1 = a.mk(Term::BvBin { width: 32, op: BvOp::Add, lhs: x, rhs: c1 });
        let eq_body = a.mk(Term::Eq { ty: bv32, lhs: xp1, rhs: x });
        let goal = a.mk(Term::Pi { dom: bv32, body: eq_body });
        let pf_body = a.mk(Term::BvNormProof { width: 32, lhs: xp1, rhs: x });
        let pf = a.mk(Term::Lam { dom: bv32, body: pf_body });
        assert!(a.check_decl("bad_bv".into(), goal, pf, true).is_err());

        // False DBM: i - n <= 0 does NOT entail i - n <= -1
        let bad_dbm = a.mk(Term::DbmProof { goal_lhs_sub_rhs: -1, hyps: vec![(0, 1, 0)], goal_a: 0, goal_b: 1 });
        let prop_tight = a.mk_dbm_goal_prop(&[(0, 1, 0)], 0, 1, -1);
        assert!(a.check_decl("bad_dbm".into(), prop_tight, bad_dbm, true).is_err());
        // F08: Valid proof of x0 - x1 <= 0 CANNOT be substituted for x0 - x1 <= -1 OR a different graph!
        let valid_dbm_0 = a.mk(Term::DbmProof { goal_lhs_sub_rhs: 0, hyps: vec![(0, 1, 0)], goal_a: 0, goal_b: 1 });
        assert!(a.check_decl("subst_tighter_bound".into(), prop_tight, valid_dbm_0, true).is_err());
        let prop_other_graph = a.mk_dbm_goal_prop(&[(0, 1, 5)], 0, 1, 0);
        assert!(a.check_decl("subst_other_graph".into(), prop_other_graph, valid_dbm_0, true).is_err());
        let prop_exact = a.mk_dbm_goal_prop(&[(0, 1, 0)], 0, 1, 0);
        assert!(a.check_decl("valid_dbm_exact".into(), prop_exact, valid_dbm_0, true).is_ok());
        // R3-7: Inconsistent negative-cycle DBM MUST be rejected (not treated as Entailed!)
        assert_eq!(check_dbm_goal(&[(2, 3, -1), (3, 2, -1)], 0, 0, 0), DbmCheckVerdict::Inconsistent);
        assert!(!verify_dbm_goal(&[(2, 3, -1), (3, 2, -1)], 0, 0, 0));
    }

    #[test]
    fn parallel_1000_theorem_suite_passes_fast() {
        let obs = generate_benchmark_suite(1000);
        let res = check_batch_parallel(&obs, 4);
        assert_eq!(res.passed, 1000);
        assert!(res.failed.is_empty());
        assert!(res.elapsed_us < 500_000, "took {} us", res.elapsed_us);
    }

    #[test]
    fn p1_05_thread_count_invariant_duplicate_and_mixed_batch() {
        let mut obs = generate_benchmark_suite(4);
        // Duplicate an existing valid theorem name!
        obs.push(obs[0].clone());
        // Add an invalid theorem!
        obs.push(ProofObligation {
            name: "bad_nat".into(),
            kind: ObligationKind::CoreEq { lhs_expr: "2 + 2".into(), rhs_expr: "5".into(), ty_name: "Nat".into() },
        });
        let baseline = check_batch_parallel(&obs, 1);
        assert_eq!(baseline.passed, 4);
        assert_eq!(baseline.failed.len(), 2);
        let base_failed_names: Vec<&str> = baseline.failed.iter().map(|(n, _)| n.as_str()).collect();
        for t in [0usize, 1, 2, 4, 6, 8] {
            let r = check_batch_parallel(&obs, t);
            assert_eq!(r.passed, baseline.passed, "passed diverged at threads={}", t);
            let fnames: Vec<&str> = r.failed.iter().map(|(n, _)| n.as_str()).collect();
            assert_eq!(fnames, base_failed_names, "failed set diverged at threads={}", t);
        }
    }

    #[test]
    fn p1_06_dbm_overflow_vs_neg_cycle_parity() {
        let m: i128 = 1i128 << 100;
        let edges = [(0u32, 0u32, -1i128), (1u32, 0u32, 2 - m)];
        assert_eq!(check_dbm_goal(&edges, 0, 0, 0), DbmCheckVerdict::UnknownOverflow);
        // Verify exact agreement with raisin_prove_opt::decide_dbm_edges!
        assert_eq!(
            raisin_prove_opt::decide_dbm_edges(&edges, 0, 0, 0),
            raisin_prove_opt::DbmVerdict::UnknownOverflow
        );
    }

    #[test]
    fn p2_nested_binders_symm_trans_env_gen_whnf_and_rsn_theorem_export() {
        // 1. Nested binders, Let zeta-reduction, Symm, Trans, and env_gen WHNF cache invalidation!
        let mut a = Arena::new();
        let nat = a.mk(Term::Const("Nat".into()));
        let n2 = a.mk(Term::NatLit(2));
        let n3 = a.mk(Term::NatLit(3));
        let n5 = a.mk(Term::NatLit(5));
        let sum = a.mk(Term::NatBin { op: NatOp::Add, lhs: n2, rhs: n3 });
        // Define `five_def : Nat := 2 + 3`
        a.check_decl("five_def".into(), nat, sum, false).unwrap();
        let c_five = a.mk(Term::Const("five_def".into()));
        let eq_5_sum = a.mk(Term::Eq { ty: nat, lhs: n5, rhs: c_five });
        let pf_refl = a.mk(Term::Refl { ty: nat, val: n5 });
        let pf_symm = a.mk(Term::Symm { pf: pf_refl });
        let pf_trans = a.mk(Term::Trans { pf1: pf_refl, pf2: pf_symm });
        a.check_decl("symm_trans_ok".into(), eq_5_sum, pf_trans, true).unwrap();

        // Capture-avoiding de Bruijn substitution under nested Lam: `(fun x : Nat => (fun y : Nat => x)) 5 2 = 5`
        let v0 = a.mk(Term::Var(0));
        let v1 = a.mk(Term::Var(1));
        let inner = a.mk(Term::Lam { dom: nat, body: v1 });
        let outer = a.mk(Term::Lam { dom: nat, body: inner });
        let app1 = a.mk(Term::App { fun: outer, arg: n5 });
        let app2 = a.mk(Term::App { fun: app1, arg: n2 });
        let eq_const = a.mk(Term::Eq { ty: nat, lhs: app2, rhs: n5 });
        let pf_const = a.mk(Term::Refl { ty: nat, val: n5 });
        a.check_decl("k_comb_capture_avoid".into(), eq_const, pf_const, true).unwrap();
        assert_eq!(a.whnf(app2), n5);

        // Let-binding zeta reduction
        let let_term = a.mk(Term::Let { ty: nat, val: sum, body: v0 });
        assert_eq!(a.whnf(let_term), n5);

        // 2. Unified `.rsn` `theorem` elaboration + sparse DBM + Lean 4.29 export live check!
        let rsn_src = r#"
module rsn_tt_bridge;
theorem bv64_id(x: u64, y: u64) : ((x +% 0u64) ^ (y ^ y)) == x := by bv_norm;
theorem bv32_comm(a: u32, b: u32) : (a +% b) == (b +% a) := by bv_norm;
theorem nat_mul_add : (7 * 6 + 3) == 45 := by refl;
theorem sparse_dbm : dbm([(10, 50000, -4), (50000, 99999, 2)] |- (10, 99999, -2)) := by dbm_decide;
"#;
        let mir = raisin_core::compile_to_mir(rsn_src).unwrap();
        let obs = obligations_from_mir(&mir);
        assert_eq!(obs.len(), 4);
        let res = check_batch_parallel(&obs, 2);
        assert_eq!(res.passed, 4, "failed: {:?}", res.failed);

        let lean_src = export_to_lean4("RsnBridgeTest", &obs);
        // Sparse DBM MUST NOT emit 100,000 params — only x10, x50000, x99999!
        assert!(lean_src.contains("(x10 : Int) (x50000 : Int) (x99999 : Int)"));
        assert!(!lean_src.contains("(x100 : Int)"));

        // Live-verify exported `.lean` file with `lean` if installed!
        let lean_bin = std::env::var("HOME").ok().map(|h| format!("{}/.elan/bin/lean", h));
        if let Some(lb) = lean_bin.filter(|p| std::path::Path::new(p).exists()) {
            let tmp_lean = std::env::temp_dir().join(format!("raisin_tt_export_{}.lean", std::process::id()));
            std::fs::write(&tmp_lean, &lean_src).unwrap();
            let out = std::process::Command::new(&lb).arg(&tmp_lean).output().expect("invoke lean");
            let _ = std::fs::remove_file(&tmp_lean);
            assert!(
                out.status.success(),
                "exported Lean 4.29 failed:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
