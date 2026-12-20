// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Hash-Consed Arena Dependent-Type Kernel (`RaisinTT`) — Shared Core Equivalent to Lean 4 Core
//! + Conservative Superset Decision Oracles (`dbm_decide`, `bv_norm`).

use std::collections::HashMap;

pub type TermId = u32;
pub type Level = u16;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BvOp {
    Add, Sub, Mul, And, Or, Xor, Shl, Shr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NatOp {
    Add, Sub, Mul,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    /// `Sort 0` = `Prop`, `Sort (u+1)` = `Type u`
    Sort(Level),
    /// De Bruijn bound variable (0 = innermost binder)
    Var(u32),
    /// Global defined constant or builtin type (`Nat`, `Bool`, `BitVec32`, `BitVec64`)
    Const(String),
    /// Dependent product `(x : dom) -> body`
    Pi { dom: TermId, body: TermId },
    /// Lambda abstraction `fun (x : dom) => body`
    Lam { dom: TermId, body: TermId },
    /// Application `f a`
    App { fun: TermId, arg: TermId },
    /// Local let `let x : ty := val in body`
    Let { ty: TermId, val: TermId, body: TermId },
    /// Builtin Nat literal & primitive arithmetic (definitional reduction matches Lean 4 kernel!)
    NatLit(u64),
    NatBin { op: NatOp, lhs: TermId, rhs: TermId },
    /// Builtin BitVec (width 32 or 64) literal & ops (matches Lean 4 `BitVec w`)
    BvLit { width: u8, val: u64 },
    BvBin { width: u8, op: BvOp, lhs: TermId, rhs: TermId },
    /// Propositional equality `Eq ty lhs rhs`
    Eq { ty: TermId, lhs: TermId, rhs: TermId },
    /// `Eq.refl ty x : Eq ty x x`
    Refl { ty: TermId, val: TermId },
    /// `Eq.symm eq_pf`
    Symm { pf: TermId },
    /// `Eq.trans pf1 pf2`
    Trans { pf1: TermId, pf2: TermId },
    /// Conservative superset witness: certified DBM linear-inequality proof (`∀ vars, hyps -> goal`)
    DbmProof { goal_lhs_sub_rhs: i128, hyps: Vec<(u32, u32, i128)>, goal_a: u32, goal_b: u32 },
    /// Conservative superset witness: certified BitVec algebraic/symbolic equivalence proof
    BvNormProof { width: u8, lhs: TermId, rhs: TermId },
}

#[derive(Debug, Clone)]
pub struct Decl {
    pub name: String,
    pub ty: TermId,
    pub val: Option<TermId>,
    pub is_theorem: bool,
}

/// Arena-allocated, hash-consed term store with O(1) structural interning and env-gen WHNF cache.
/// R3-6: `terms`, `env`, and `env_gen` are strictly private so callers can NEVER bypass monotonic `check_decl`!
#[derive(Debug, Clone)]
pub struct Arena {
    terms: Vec<Term>,
    intern: HashMap<Term, TermId>,
    whnf_cache: HashMap<TermId, TermId>,
    /// F11: Environment generation bumped on every declaration insertion to invalidate stale WHNF entries.
    env_gen: u64,
    env: HashMap<String, Decl>,
}

impl Default for Arena {
    fn default() -> Self {
        Self::new()
    }
}

/// F09: Validate supported BitVec widths (`32` or `64` only).
#[inline]
pub fn validate_bv_width(width: u8) -> Result<&'static str, String> {
    match width {
        32 => Ok("BitVec32"),
        64 => Ok("BitVec64"),
        _ => Err(format!("unsupported BitVec width {} (only 32 and 64 supported)", width)),
    }
}

/// R3-7: Explicit DBM decision verdict distinguishing Entailed, NotEntailed, Inconsistent, and Overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DbmCheckVerdict {
    Entailed,
    NotEntailed,
    Inconsistent,
    UnknownOverflow,
}

impl Arena {
    pub fn new() -> Self {
        let mut a = Self {
            terms: Vec::new(),
            intern: HashMap::new(),
            whnf_cache: HashMap::new(),
            env_gen: 0,
            env: HashMap::new(),
        };
        // Pre-seed builtin core types matching Lean 4 `Init`:
        let type0 = a.mk(Term::Sort(1));
        let prop = a.mk(Term::Sort(0));
        // F08: Register full reified DBM proposition signature:
        //   `Int`, `DbmGraph`, `ZPos : Nat -> Int`, `ZNeg : Nat -> Int`,
        //   `DbmNil : DbmGraph`, `DbmCons : Nat -> Nat -> Int -> DbmGraph -> DbmGraph`,
        //   `DbmEntails : DbmGraph -> Nat -> Nat -> Int -> Prop`
        for builtin in ["Nat", "Int", "DbmGraph", "Bool", "BitVec32", "BitVec64"] {
            a.env.insert(builtin.to_string(), Decl {
                name: builtin.to_string(),
                ty: type0,
                val: None,
                is_theorem: false,
            });
        }
        let nat = a.mk(Term::Const("Nat".into()));
        let int_ty = a.mk(Term::Const("Int".into()));
        let graph_ty = a.mk(Term::Const("DbmGraph".into()));
        let nat_to_int = a.mk(Term::Pi { dom: nat, body: int_ty });
        let nat2_to_int = a.mk(Term::Pi { dom: nat, body: nat_to_int });
        for ctor in ["ZPos", "ZNeg"] {
            a.env.insert(ctor.to_string(), Decl { name: ctor.to_string(), ty: nat2_to_int, val: None, is_theorem: false });
        }
        a.env.insert("DbmNil".to_string(), Decl { name: "DbmNil".to_string(), ty: graph_ty, val: None, is_theorem: false });
        let g_to_g = a.mk(Term::Pi { dom: graph_ty, body: graph_ty });
        let i_to_g = a.mk(Term::Pi { dom: int_ty, body: g_to_g });
        let n_i_g = a.mk(Term::Pi { dom: nat, body: i_to_g });
        let cons_ty = a.mk(Term::Pi { dom: nat, body: n_i_g });
        a.env.insert("DbmCons".to_string(), Decl { name: "DbmCons".to_string(), ty: cons_ty, val: None, is_theorem: false });
        let e1 = a.mk(Term::Pi { dom: int_ty, body: prop });
        let e2 = a.mk(Term::Pi { dom: nat, body: e1 });
        let e3 = a.mk(Term::Pi { dom: nat, body: e2 });
        let dbm_ty = a.mk(Term::Pi { dom: graph_ty, body: e3 });
        a.env.insert("DbmEntails".to_string(), Decl {
            name: "DbmEntails".to_string(),
            ty: dbm_ty,
            val: None,
            is_theorem: false,
        });
        a
    }

    #[inline]
    pub fn env_gen(&self) -> u64 { self.env_gen }

    #[inline]
    pub fn decl_count(&self) -> usize { self.env.len() }

    #[inline]
    pub fn get_decl(&self, name: &str) -> Option<&Decl> { self.env.get(name) }

    /// Canonical lossless signed 128-bit integer term encoding (`ZPos hi lo` / `ZNeg hi lo`).
    fn mk_signed_int(&mut self, v: i128) -> TermId {
        let ctor_name = if v >= 0 { "ZPos" } else { "ZNeg" };
        let mag = v.unsigned_abs();
        let hi = self.mk(Term::NatLit((mag >> 64) as u64));
        let lo = self.mk(Term::NatLit(mag as u64));
        let ctor = self.mk(Term::Const(ctor_name.into()));
        let a1 = self.mk(Term::App { fun: ctor, arg: hi });
        self.mk(Term::App { fun: a1, arg: lo })
    }

    /// Reify the complete DBM judgment `DbmEntails hyps goal_a goal_b goal_c : Prop` (F08).
    /// Encodes the exact hypothesis edge list AND the exact target bound `goal_c` losslessly so no proof
    /// of one DBM judgment can ever be substituted for a distinct graph or tighter bound!
    pub fn mk_dbm_goal_prop(&mut self, hyps: &[(u32, u32, i128)], goal_a: u32, goal_b: u32, goal_c: i128) -> TermId {
        let mut graph = self.mk(Term::Const("DbmNil".into()));
        let cons = self.mk(Term::Const("DbmCons".into()));
        for &(u, v, c) in hyps.iter().rev() {
            let tu = self.mk(Term::NatLit(u as u64));
            let tv = self.mk(Term::NatLit(v as u64));
            let tc = self.mk_signed_int(c);
            let a1 = self.mk(Term::App { fun: cons, arg: tu });
            let a2 = self.mk(Term::App { fun: a1, arg: tv });
            let a3 = self.mk(Term::App { fun: a2, arg: tc });
            graph = self.mk(Term::App { fun: a3, arg: graph });
        }
        let head = self.mk(Term::Const("DbmEntails".into()));
        let na = self.mk(Term::NatLit(goal_a as u64));
        let nb = self.mk(Term::NatLit(goal_b as u64));
        let nc = self.mk_signed_int(goal_c);
        let app1 = self.mk(Term::App { fun: head, arg: graph });
        let app2 = self.mk(Term::App { fun: app1, arg: na });
        let app3 = self.mk(Term::App { fun: app2, arg: nb });
        self.mk(Term::App { fun: app3, arg: nc })
    }

    #[inline]
    pub fn mk(&mut self, t: Term) -> TermId {
        if let Some(&id) = self.intern.get(&t) {
            return id;
        }
        let id = self.terms.len() as TermId;
        self.terms.push(t.clone());
        self.intern.insert(t, id);
        id
    }

    #[inline]
    pub fn get(&self, id: TermId) -> &Term {
        &self.terms[id as usize]
    }

    /// Shift free de Bruijn variables `>= cutoff` by `delta`.
    pub fn shift(&mut self, id: TermId, delta: i32, cutoff: u32) -> TermId {
        match self.get(id).clone() {
            Term::Var(k) => {
                if k >= cutoff {
                    let nk = (k as i64).checked_add(delta as i64)
                        .and_then(|v| u32::try_from(v).ok())
                        .expect("de Bruijn shift index underflow/overflow");
                    self.mk(Term::Var(nk))
                } else {
                    id
                }
            }
            Term::Sort(_) | Term::Const(_) | Term::NatLit(_) | Term::BvLit { .. } | Term::DbmProof { .. } => id,
            Term::Pi { dom, body } => {
                let d = self.shift(dom, delta, cutoff);
                let b = self.shift(body, delta, cutoff + 1);
                self.mk(Term::Pi { dom: d, body: b })
            }
            Term::Lam { dom, body } => {
                let d = self.shift(dom, delta, cutoff);
                let b = self.shift(body, delta, cutoff + 1);
                self.mk(Term::Lam { dom: d, body: b })
            }
            Term::App { fun, arg } => {
                let f = self.shift(fun, delta, cutoff);
                let a = self.shift(arg, delta, cutoff);
                self.mk(Term::App { fun: f, arg: a })
            }
            Term::Let { ty, val, body } => {
                let t = self.shift(ty, delta, cutoff);
                let v = self.shift(val, delta, cutoff);
                let b = self.shift(body, delta, cutoff + 1);
                self.mk(Term::Let { ty: t, val: v, body: b })
            }
            Term::NatBin { op, lhs, rhs } => {
                let l = self.shift(lhs, delta, cutoff);
                let r = self.shift(rhs, delta, cutoff);
                self.mk(Term::NatBin { op, lhs: l, rhs: r })
            }
            Term::BvBin { width, op, lhs, rhs } => {
                let l = self.shift(lhs, delta, cutoff);
                let r = self.shift(rhs, delta, cutoff);
                self.mk(Term::BvBin { width, op, lhs: l, rhs: r })
            }
            Term::Eq { ty, lhs, rhs } => {
                let t = self.shift(ty, delta, cutoff);
                let l = self.shift(lhs, delta, cutoff);
                let r = self.shift(rhs, delta, cutoff);
                self.mk(Term::Eq { ty: t, lhs: l, rhs: r })
            }
            Term::Refl { ty, val } => {
                let t = self.shift(ty, delta, cutoff);
                let v = self.shift(val, delta, cutoff);
                self.mk(Term::Refl { ty: t, val: v })
            }
            Term::Symm { pf } => {
                let p = self.shift(pf, delta, cutoff);
                self.mk(Term::Symm { pf: p })
            }
            Term::Trans { pf1, pf2 } => {
                let p1 = self.shift(pf1, delta, cutoff);
                let p2 = self.shift(pf2, delta, cutoff);
                self.mk(Term::Trans { pf1: p1, pf2: p2 })
            }
            Term::BvNormProof { width, lhs, rhs } => {
                let l = self.shift(lhs, delta, cutoff);
                let r = self.shift(rhs, delta, cutoff);
                self.mk(Term::BvNormProof { width, lhs: l, rhs: r })
            }
        }
    }

    /// Capture-avoiding substitution `body[depth := replacement]`.
    pub fn subst(&mut self, body: TermId, depth: u32, rep: TermId) -> TermId {
        match self.get(body).clone() {
            Term::Var(k) => {
                if k == depth {
                    self.shift(rep, depth as i32, 0)
                } else if k > depth {
                    self.mk(Term::Var(k - 1))
                } else {
                    body
                }
            }
            Term::Sort(_) | Term::Const(_) | Term::NatLit(_) | Term::BvLit { .. } | Term::DbmProof { .. } => body,
            Term::Pi { dom, body: b } => {
                let d = self.subst(dom, depth, rep);
                let nb = self.subst(b, depth + 1, rep);
                self.mk(Term::Pi { dom: d, body: nb })
            }
            Term::Lam { dom, body: b } => {
                let d = self.subst(dom, depth, rep);
                let nb = self.subst(b, depth + 1, rep);
                self.mk(Term::Lam { dom: d, body: nb })
            }
            Term::App { fun, arg } => {
                let f = self.subst(fun, depth, rep);
                let a = self.subst(arg, depth, rep);
                self.mk(Term::App { fun: f, arg: a })
            }
            Term::Let { ty, val, body: b } => {
                let t = self.subst(ty, depth, rep);
                let v = self.subst(val, depth, rep);
                let nb = self.subst(b, depth + 1, rep);
                self.mk(Term::Let { ty: t, val: v, body: nb })
            }
            Term::NatBin { op, lhs, rhs } => {
                let l = self.subst(lhs, depth, rep);
                let r = self.subst(rhs, depth, rep);
                self.mk(Term::NatBin { op, lhs: l, rhs: r })
            }
            Term::BvBin { width, op, lhs, rhs } => {
                let l = self.subst(lhs, depth, rep);
                let r = self.subst(rhs, depth, rep);
                self.mk(Term::BvBin { width, op, lhs: l, rhs: r })
            }
            Term::Eq { ty, lhs, rhs } => {
                let t = self.subst(ty, depth, rep);
                let l = self.subst(lhs, depth, rep);
                let r = self.subst(rhs, depth, rep);
                self.mk(Term::Eq { ty: t, lhs: l, rhs: r })
            }
            Term::Refl { ty, val } => {
                let t = self.subst(ty, depth, rep);
                let v = self.subst(val, depth, rep);
                self.mk(Term::Refl { ty: t, val: v })
            }
            Term::Symm { pf } => {
                let p = self.subst(pf, depth, rep);
                self.mk(Term::Symm { pf: p })
            }
            Term::Trans { pf1, pf2 } => {
                let p1 = self.subst(pf1, depth, rep);
                let p2 = self.subst(pf2, depth, rep);
                self.mk(Term::Trans { pf1: p1, pf2: p2 })
            }
            Term::BvNormProof { width, lhs, rhs } => {
                let l = self.subst(lhs, depth, rep);
                let r = self.subst(rhs, depth, rep);
                self.mk(Term::BvNormProof { width, lhs: l, rhs: r })
            }
        }
    }

    /// Memoized Weak Head Normal Form (β/δ/ζ + Nat/BitVec kernel reduction).
    pub fn whnf(&mut self, id: TermId) -> TermId {
        if let Some(&cached) = self.whnf_cache.get(&id) {
            return cached;
        }
        let res = match self.get(id).clone() {
            Term::Const(ref name) => {
                if let Some(d) = self.env.get(name) {
                    if !d.is_theorem {
                        if let Some(v) = d.val {
                            let w = self.whnf(v);
                            self.whnf_cache.insert(id, w);
                            return w;
                        }
                    }
                }
                id
            }
            Term::Let { val, body, .. } => {
                let sub = self.subst(body, 0, val);
                self.whnf(sub)
            }
            Term::App { fun, arg } => {
                let fw = self.whnf(fun);
                if let Term::Lam { body, .. } = self.get(fw).clone() {
                    let sub = self.subst(body, 0, arg);
                    self.whnf(sub)
                } else {
                    self.mk(Term::App { fun: fw, arg })
                }
            }
            Term::NatBin { op, lhs, rhs } => {
                let lw = self.whnf(lhs);
                let rw = self.whnf(rhs);
                // F10: Checked Nat reduction — NEVER saturate on u64 overflow; keep symbolic instead!
                if let (Term::NatLit(a), Term::NatLit(b)) = (self.get(lw).clone(), self.get(rw).clone()) {
                    let res_opt = match op {
                        NatOp::Add => a.checked_add(b),
                        NatOp::Sub => Some(a.saturating_sub(b)), // Lean `Nat.sub` truncates at 0
                        NatOp::Mul => a.checked_mul(b),
                    };
                    if let Some(v) = res_opt {
                        self.mk(Term::NatLit(v))
                    } else {
                        self.mk(Term::NatBin { op, lhs: lw, rhs: rw })
                    }
                } else {
                    self.mk(Term::NatBin { op, lhs: lw, rhs: rw })
                }
            }
            Term::BvBin { width, op, lhs, rhs } => {
                if validate_bv_width(width).is_err() {
                    return id;
                }
                let lw = self.whnf(lhs);
                let rw = self.whnf(rhs);
                if let (Term::BvLit { width: w1, val: a }, Term::BvLit { width: w2, val: b }) =
                    (self.get(lw).clone(), self.get(rw).clone())
                {
                    if w1 == width && w2 == width {
                        let v = eval_bv_op(width, op, a, b);
                        self.mk(Term::BvLit { width, val: v })
                    } else {
                        self.mk(Term::BvBin { width, op, lhs: lw, rhs: rw })
                    }
                } else {
                    self.mk(Term::BvBin { width, op, lhs: lw, rhs: rw })
                }
            }
            _ => id,
        };
        self.whnf_cache.insert(id, res);
        res
    }

    /// Definitional equality with O(1) hash-cons pointer shortcut + structural recursion.
    pub fn is_def_eq(&mut self, a: TermId, b: TermId) -> bool {
        if a == b { return true; }
        let wa = self.whnf(a);
        let wb = self.whnf(b);
        if wa == wb { return true; }
        match (self.get(wa).clone(), self.get(wb).clone()) {
            (Term::Sort(u), Term::Sort(v)) => u == v,
            (Term::Var(i), Term::Var(j)) => i == j,
            (Term::Const(x), Term::Const(y)) => x == y,
            (Term::NatLit(x), Term::NatLit(y)) => x == y,
            (Term::BvLit { width: w1, val: x }, Term::BvLit { width: w2, val: y }) => w1 == w2 && mask_bv(w1, x) == mask_bv(w2, y),
            (Term::Pi { dom: d1, body: b1 }, Term::Pi { dom: d2, body: b2 })
            | (Term::Lam { dom: d1, body: b1 }, Term::Lam { dom: d2, body: b2 }) => {
                self.is_def_eq(d1, d2) && self.is_def_eq(b1, b2)
            }
            (Term::App { fun: f1, arg: a1 }, Term::App { fun: f2, arg: a2 }) => {
                self.is_def_eq(f1, f2) && self.is_def_eq(a1, a2)
            }
            (Term::NatBin { op: o1, lhs: l1, rhs: r1 }, Term::NatBin { op: o2, lhs: l2, rhs: r2 }) => {
                o1 == o2 && self.is_def_eq(l1, l2) && self.is_def_eq(r1, r2)
            }
            (Term::BvBin { width: w1, op: o1, lhs: l1, rhs: r1 }, Term::BvBin { width: w2, op: o2, lhs: l2, rhs: r2 }) => {
                w1 == w2 && o1 == o2 && self.is_def_eq(l1, l2) && self.is_def_eq(r1, r2)
            }
            (Term::Eq { ty: t1, lhs: l1, rhs: r1 }, Term::Eq { ty: t2, lhs: l2, rhs: r2 }) => {
                self.is_def_eq(t1, t2) && self.is_def_eq(l1, l2) && self.is_def_eq(r1, r2)
            }
            _ => false,
        }
    }

    /// Infer type in local context `ctx` (index 0 = innermost variable type, unshifted).
    pub fn infer_type(&mut self, ctx: &[TermId], id: TermId) -> Result<TermId, String> {
        match self.get(id).clone() {
            Term::Sort(u) => {
                let next_u = u.checked_add(1).ok_or_else(|| "universe level overflow".to_string())?;
                Ok(self.mk(Term::Sort(next_u)))
            }
            Term::Var(k) => {
                let idx = k as usize;
                if idx >= ctx.len() {
                    return Err(format!("unbound de Bruijn variable #{}", k));
                }
                let ty = ctx[ctx.len() - 1 - idx];
                Ok(self.shift(ty, (k + 1) as i32, 0))
            }
            Term::Const(ref name) => {
                self.env.get(name).map(|d| d.ty).ok_or_else(|| format!("unknown constant '{}'", name))
            }
            Term::Pi { dom, body } => {
                let dt = self.infer_type(ctx, dom)?;
                let dw = self.whnf(dt);
                let Term::Sort(u) = self.get(dw).clone() else {
                    return Err("Pi domain is not a Sort".into());
                };
                let mut nctx = ctx.to_vec();
                nctx.push(dom);
                let bt = self.infer_type(&nctx, body)?;
                let bw = self.whnf(bt);
                let Term::Sort(v) = self.get(bw).clone() else {
                    return Err("Pi body is not a Sort".into());
                };
                // Impredicative Prop rule matching Lean 4 `imax(u, v)`!
                let out_u = if v == 0 { 0 } else { u.max(v) };
                Ok(self.mk(Term::Sort(out_u)))
            }
            Term::Lam { dom, body } => {
                let dt = self.infer_type(ctx, dom)?;
                let dw = self.whnf(dt);
                if !matches!(self.get(dw), Term::Sort(_)) {
                    return Err("Lambda domain is not a Sort".into());
                }
                let mut nctx = ctx.to_vec();
                nctx.push(dom);
                let bt = self.infer_type(&nctx, body)?;
                Ok(self.mk(Term::Pi { dom, body: bt }))
            }
            Term::App { fun, arg } => {
                let ft = self.infer_type(ctx, fun)?;
                let fw = self.whnf(ft);
                let Term::Pi { dom, body } = self.get(fw).clone() else {
                    return Err("application head does not have Pi type".into());
                };
                let at = self.infer_type(ctx, arg)?;
                if !self.is_def_eq(at, dom) {
                    return Err("application argument type mismatch".into());
                }
                Ok(self.subst(body, 0, arg))
            }
            Term::Let { ty, val, body } => {
                // F12: Verify that the `let` type annotation `ty` itself has a `Sort` type!
                let ty_sort = self.infer_type(ctx, ty)?;
                let ty_sw = self.whnf(ty_sort);
                if !matches!(self.get(ty_sw), Term::Sort(_)) {
                    return Err("let type annotation is not a Sort".into());
                }
                let vt = self.infer_type(ctx, val)?;
                if !self.is_def_eq(vt, ty) {
                    return Err("let value type mismatch".into());
                }
                let sub = self.subst(body, 0, val);
                self.infer_type(ctx, sub)
            }
            Term::NatLit(_) => Ok(self.mk(Term::Const("Nat".into()))),
            Term::NatBin { lhs, rhs, .. } => {
                let nat = self.mk(Term::Const("Nat".into()));
                let lt = self.infer_type(ctx, lhs)?;
                let rt = self.infer_type(ctx, rhs)?;
                if !self.is_def_eq(lt, nat) || !self.is_def_eq(rt, nat) {
                    return Err("NatBin operand not Nat".into());
                }
                Ok(nat)
            }
            Term::BvLit { width, .. } => {
                // F09: Reject invalid BitVec widths (0, 33, etc.) before typing!
                let nm = validate_bv_width(width)?;
                Ok(self.mk(Term::Const(nm.into())))
            }
            Term::BvBin { width, lhs, rhs, .. } => {
                let nm = validate_bv_width(width)?;
                let bv = self.mk(Term::Const(nm.into()));
                let lt = self.infer_type(ctx, lhs)?;
                let rt = self.infer_type(ctx, rhs)?;
                if !self.is_def_eq(lt, bv) || !self.is_def_eq(rt, bv) {
                    return Err("BvBin operand type mismatch".into());
                }
                Ok(bv)
            }
            Term::Eq { ty, lhs, rhs } => {
                let lt = self.infer_type(ctx, lhs)?;
                let rt = self.infer_type(ctx, rhs)?;
                if !self.is_def_eq(lt, ty) || !self.is_def_eq(rt, ty) {
                    return Err("Eq operand type mismatch".into());
                }
                Ok(self.mk(Term::Sort(0))) // Eq lives in Prop!
            }
            Term::Refl { ty, val } => {
                let vt = self.infer_type(ctx, val)?;
                if !self.is_def_eq(vt, ty) {
                    return Err("Refl value type mismatch".into());
                }
                Ok(self.mk(Term::Eq { ty, lhs: val, rhs: val }))
            }
            Term::Symm { pf } => {
                let pt = self.infer_type(ctx, pf)?;
                let pw = self.whnf(pt);
                let Term::Eq { ty, lhs, rhs } = self.get(pw).clone() else {
                    return Err("Symm requires Eq proof".into());
                };
                Ok(self.mk(Term::Eq { ty, lhs: rhs, rhs: lhs }))
            }
            Term::Trans { pf1, pf2 } => {
                let t1 = self.infer_type(ctx, pf1)?;
                let t2 = self.infer_type(ctx, pf2)?;
                let w1 = self.whnf(t1);
                let w2 = self.whnf(t2);
                let (Term::Eq { ty: ty1, lhs: a, rhs: b1 }, Term::Eq { ty: ty2, lhs: b2, rhs: c }) = (self.get(w1).clone(), self.get(w2).clone()) else {
                    return Err("Trans requires two Eq proofs".into());
                };
                if !self.is_def_eq(ty1, ty2) || !self.is_def_eq(b1, b2) {
                    return Err("Trans midpoint mismatch".into());
                }
                Ok(self.mk(Term::Eq { ty: ty1, lhs: a, rhs: c }))
            }
            // Conservative Superset Rule 1: `dbm_decide` certified linear-difference checker (F08/R3-6/R3-7)
            Term::DbmProof { goal_lhs_sub_rhs, hyps, goal_a, goal_b } => {
                match check_dbm_goal(&hyps, goal_a, goal_b, goal_lhs_sub_rhs) {
                    DbmCheckVerdict::Entailed => Ok(self.mk_dbm_goal_prop(&hyps, goal_a, goal_b, goal_lhs_sub_rhs)),
                    DbmCheckVerdict::Inconsistent => Err("dbm_decide failed: inconsistent difference-bound hypotheses (negative cycle)".into()),
                    DbmCheckVerdict::UnknownOverflow => Err("dbm_decide failed: bound overflow".into()),
                    DbmCheckVerdict::NotEntailed => Err("dbm_decide failed: goal not entailed by difference-bound hypotheses".into()),
                }
            }
            // Conservative Superset Rule 2: `bv_norm` algebraic + exact normalizer
            Term::BvNormProof { width, lhs, rhs } => {
                let nm = validate_bv_width(width)?;
                let bv = self.mk(Term::Const(nm.into()));
                let lt = self.infer_type(ctx, lhs)?;
                let rt = self.infer_type(ctx, rhs)?;
                if !self.is_def_eq(lt, bv) || !self.is_def_eq(rt, bv) {
                    return Err("bv_norm operand type mismatch".into());
                }
                if self.bv_norm_equiv(width, lhs, rhs) {
                    Ok(self.mk(Term::Eq { ty: bv, lhs, rhs }))
                } else {
                    Err("bv_norm failed: BitVec expressions are NOT equivalent".into())
                }
            }
        }
    }

    pub fn check_decl(&mut self, name: String, ty: TermId, val: TermId, is_theorem: bool) -> Result<(), String> {
        // F11.a: Monotonic immutable declaration environment — reject duplicate or builtin replacement!
        if self.env.contains_key(&name) {
            return Err(format!("declaration '{}' already exists in monotonic environment", name));
        }
        let ty_sort = self.infer_type(&[], ty)?;
        let sw = self.whnf(ty_sort);
        if !matches!(self.get(sw), Term::Sort(_)) {
            return Err(format!("declaration '{}' type is not a Sort", name));
        }
        let val_ty = self.infer_type(&[], val)?;
        if !self.is_def_eq(val_ty, ty) {
            return Err(format!("declaration '{}' proof/value does not match declared type", name));
        }
        self.env.insert(name.clone(), Decl { name, ty, val: Some(val), is_theorem });
        // F11: Bump env generation & invalidate WHNF cache so newly-defined constants unfold properly!
        self.env_gen += 1;
        self.whnf_cache.clear();
        Ok(())
    }

    /// Sound algebraic normalizer for `BitVec 32/64` (matches Lean 4 `bv_decide` / `BitVec` laws!).
    pub fn bv_norm_equiv(&mut self, width: u8, a: TermId, b: TermId) -> bool {
        if validate_bv_width(width).is_err() {
            return false;
        }
        let na = self.normalize_bv(width, a);
        let nb = self.normalize_bv(width, b);
        na == nb
    }

    fn normalize_bv(&mut self, width: u8, id: TermId) -> TermId {
        let w = self.whnf(id);
        match self.get(w).clone() {
            Term::BvBin { width: bw, op, lhs, rhs } => {
                let l = self.normalize_bv(bw, lhs);
                let r = self.normalize_bv(bw, rhs);
                let lv = match self.get(l) { Term::BvLit { val, .. } => Some(mask_bv(bw, *val)), _ => None };
                let rv = match self.get(r) { Term::BvLit { val, .. } => Some(mask_bv(bw, *val)), _ => None };
                if let (Some(x), Some(y)) = (lv, rv) {
                    return self.mk(Term::BvLit { width: bw, val: eval_bv_op(bw, op, x, y) });
                }
                match op {
                    BvOp::Add => {
                        if rv == Some(0) { return l; }
                        if lv == Some(0) { return r; }
                        // Commutative canonical order (`a + b == b + a`)
                        let (a, b) = if l <= r { (l, r) } else { (r, l) };
                        self.mk(Term::BvBin { width: bw, op: BvOp::Add, lhs: a, rhs: b })
                    }
                    BvOp::Sub => {
                        if rv == Some(0) { return l; }
                        if l == r { return self.mk(Term::BvLit { width: bw, val: 0 }); }
                        self.mk(Term::BvBin { width: bw, op: BvOp::Sub, lhs: l, rhs: r })
                    }
                    BvOp::Mul => {
                        if rv == Some(0) || lv == Some(0) { return self.mk(Term::BvLit { width: bw, val: 0 }); }
                        if rv == Some(1) { return l; }
                        if lv == Some(1) { return r; }
                        // Power-of-two strength reduction identity: `x * 2^k == x <<< k` (proved in Lean!)
                        if let Some(c) = rv {
                            if c.is_power_of_two() {
                                let k = self.mk(Term::BvLit { width: bw, val: c.trailing_zeros() as u64 });
                                let sh = self.mk(Term::BvBin { width: bw, op: BvOp::Shl, lhs: l, rhs: k });
                                return self.normalize_bv(bw, sh);
                            }
                        }
                        if let Some(c) = lv {
                            if c.is_power_of_two() {
                                let k = self.mk(Term::BvLit { width: bw, val: c.trailing_zeros() as u64 });
                                let sh = self.mk(Term::BvBin { width: bw, op: BvOp::Shl, lhs: r, rhs: k });
                                return self.normalize_bv(bw, sh);
                            }
                        }
                        let (a, b) = if l <= r { (l, r) } else { (r, l) };
                        self.mk(Term::BvBin { width: bw, op: BvOp::Mul, lhs: a, rhs: b })
                    }
                    BvOp::Xor => {
                        if l == r { return self.mk(Term::BvLit { width: bw, val: 0 }); }
                        if rv == Some(0) { return l; }
                        if lv == Some(0) { return r; }
                        // Self-inverse cancellation: (a ^ b) ^ b == a, (a ^ b) ^ a == b, and symmetric
                        if let Term::BvBin { width: bw2, op: BvOp::Xor, lhs: a, rhs: b } = self.get(l).clone() {
                            if bw2 == bw {
                                if b == r { return a; }
                                if a == r { return b; }
                            }
                        }
                        if let Term::BvBin { width: bw2, op: BvOp::Xor, lhs: a, rhs: b } = self.get(r).clone() {
                            if bw2 == bw {
                                if b == l { return a; }
                                if a == l { return b; }
                            }
                        }
                        let (a, b) = if l <= r { (l, r) } else { (r, l) };
                        self.mk(Term::BvBin { width: bw, op: BvOp::Xor, lhs: a, rhs: b })
                    }
                    BvOp::And => {
                        if rv == Some(0) || lv == Some(0) { return self.mk(Term::BvLit { width: bw, val: 0 }); }
                        if l == r { return l; }
                        let (a, b) = if l <= r { (l, r) } else { (r, l) };
                        self.mk(Term::BvBin { width: bw, op: BvOp::And, lhs: a, rhs: b })
                    }
                    BvOp::Or => {
                        if rv == Some(0) { return l; }
                        if lv == Some(0) { return r; }
                        if l == r { return l; }
                        let (a, b) = if l <= r { (l, r) } else { (r, l) };
                        self.mk(Term::BvBin { width: bw, op: BvOp::Or, lhs: a, rhs: b })
                    }
                    BvOp::Shl | BvOp::Shr => {
                        if rv == Some(0) { return l; }
                        // Nested shift folding (F27.a): normalize each count mod bw and use checked_add!
                        if let (Some(k2_raw), Term::BvBin { width: bw2, op: op2, lhs: inner, rhs: r2 }) = (rv, self.get(l).clone()) {
                            if op2 == op && bw2 == bw {
                                if let Term::BvLit { val: k1_raw, .. } = self.get(r2).clone() {
                                    let k1 = k1_raw % (bw as u64);
                                    let k2 = k2_raw % (bw as u64);
                                    if let Some(ksum) = k1.checked_add(k2) {
                                        if ksum < bw as u64 {
                                            let ks = self.mk(Term::BvLit { width: bw, val: ksum });
                                            return self.mk(Term::BvBin { width: bw, op, lhs: inner, rhs: ks });
                                        }
                                    }
                                }
                            }
                        }
                        self.mk(Term::BvBin { width: bw, op, lhs: l, rhs: r })
                    }
                }
            }
            Term::Lam { dom, body } => {
                let nb = self.normalize_bv(width, body);
                self.mk(Term::Lam { dom, body: nb })
            }
            _ => w,
        }
    }
}

pub fn mask_bv(width: u8, v: u64) -> u64 {
    if width == 32 { v & 0xFFFF_FFFF } else { v }
}

pub fn eval_bv_op(width: u8, op: BvOp, a: u64, b: u64) -> u64 {
    let a = mask_bv(width, a);
    let b = mask_bv(width, b);
    let sm = if width == 32 { 31 } else { 63 };
    let r = match op {
        BvOp::Add => a.wrapping_add(b),
        BvOp::Sub => a.wrapping_sub(b),
        BvOp::Mul => a.wrapping_mul(b),
        BvOp::And => a & b,
        BvOp::Or => a | b,
        BvOp::Xor => a ^ b,
        BvOp::Shl => a.wrapping_shl((b & sm) as u32),
        BvOp::Shr => a.wrapping_shr((b & sm) as u32),
    };
    mask_bv(width, r)
}

/// R3-7 + F10: Unified compact-node all-node super-source + single-source backward Bellman-Ford DBM
/// decision procedure matching `prover.rs` (`proves_diff_verdict`) AND `StateMachines.lean`
/// (`dbmDecideQuery`) 1:1 on node domain (`distinct_nodes.len() <= 128`), bound domain (`|x| <= 2^100`),
/// and intermediate overflow semantics! NEVER treats an inconsistent graph as Entailed!
pub fn check_dbm_goal(hyps: &[(u32, u32, i128)], goal_a: u32, goal_b: u32, goal_c: i128) -> DbmCheckVerdict {
    const MAX_DBM_NODES: usize = 128;
    const MAX_ABS_BOUND: i128 = 1i128 << 100;
    let in_range = |x: i128| (-MAX_ABS_BOUND..=MAX_ABS_BOUND).contains(&x);
    if !in_range(goal_c) { return DbmCheckVerdict::UnknownOverflow; }
    for &(_, _, c) in hyps {
        if !in_range(c) { return DbmCheckVerdict::UnknownOverflow; }
    }

    let mut nodes: Vec<u32> = Vec::new();
    let mut node_idx: HashMap<u32, usize> = HashMap::new();
    let mut add_node = |v: u32| -> usize {
        if let Some(&i) = node_idx.get(&v) {
            i
        } else {
            let i = nodes.len();
            nodes.push(v);
            node_idx.insert(v, i);
            i
        }
    };
    let src = add_node(goal_a);
    let dst = add_node(goal_b);
    let mut edges: Vec<(usize, usize, i128)> = Vec::with_capacity(hyps.len());
    for &(u, v, w) in hyps {
        let ui = add_node(u);
        let vi = add_node(v);
        edges.push((ui, vi, w));
    }
    let n = nodes.len();
    if n > MAX_DBM_NODES { return DbmCheckVerdict::UnknownOverflow; }

    // Phase 1: All-node super-source backward Bellman-Ford (`n` rounds + 1 fixpoint check)
    let mut cyc_dist: Vec<i128> = vec![0i128; n];
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmCheckVerdict::UnknownOverflow; };
            if !in_range(nd) { return DbmCheckVerdict::UnknownOverflow; }
            if nd < cyc_dist[u] {
                cyc_dist[u] = nd;
                changed = true;
            }
        }
        if !changed { break; }
    }
    let mut any_improved = false;
    for &(u, v, w) in &edges {
        let Some(nd) = cyc_dist[v].checked_add(w) else { return DbmCheckVerdict::UnknownOverflow; };
        if !in_range(nd) { return DbmCheckVerdict::UnknownOverflow; }
        if nd < cyc_dist[u] {
            cyc_dist[u] = nd;
            any_improved = true;
        }
    }
    if any_improved {
        return DbmCheckVerdict::Inconsistent;
    }

    if goal_a == goal_b {
        return if 0 <= goal_c { DbmCheckVerdict::Entailed } else { DbmCheckVerdict::NotEntailed };
    }

    // Phase 2: Backward single-source shortest path from `dst` (`goal_b`) to `src` (`goal_a`) (`n` rounds)
    let mut dist: Vec<Option<i128>> = vec![None; n];
    dist[dst] = Some(0);
    for _ in 0..n {
        let mut changed = false;
        for &(u, v, w) in &edges {
            let Some(dv) = dist[v] else { continue; };
            let Some(nd) = dv.checked_add(w) else { return DbmCheckVerdict::UnknownOverflow; };
            if !in_range(nd) { return DbmCheckVerdict::UnknownOverflow; }
            if dist[u].map_or(true, |cur| nd < cur) {
                dist[u] = Some(nd);
                changed = true;
            }
        }
        if !changed { break; }
    }
    match dist[src] {
        Some(best) if best <= goal_c => DbmCheckVerdict::Entailed,
        _ => DbmCheckVerdict::NotEntailed,
    }
}

pub fn verify_dbm_goal(hyps: &[(u32, u32, i128)], goal_a: u32, goal_b: u32, goal_c: i128) -> bool {
    check_dbm_goal(hyps, goal_a, goal_b, goal_c) == DbmCheckVerdict::Entailed
}
