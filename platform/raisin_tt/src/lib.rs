// SPDX-License-Identifier: Apache-2.0
//! RaisinTT — Ring-0 "Better Lean" Dependent-Type & Proof Kernel (0 external crates).

pub mod batch;
pub mod kernel;

pub use batch::{check_batch_parallel, export_to_lean4, generate_benchmark_suite, BatchResult, BvAst, ObligationKind, ProofObligation};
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
}
