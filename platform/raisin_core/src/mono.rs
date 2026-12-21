// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Deterministic AST-level `PrimType` monomorphizer & zero-cost `impl` method desugarer
//! for Raisin v0.4 (`fn<T>`, `struct<T>`, `enum<T, E>`, `impl [TypeParams] Type`).
//! Fast-path zero-copy when a module declares no generics or `impl` blocks.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap, VecDeque};

use crate::ast::*;
use crate::diag::{Diagnostic, Span};
use crate::mir::PrimType;

const MAX_MONO_INSTANCES: usize = 256;

/// Monomorphize all generic structs, generic enums, generic functions, and `impl` blocks
/// referenced from concrete items. Returns `Cow::Borrowed(ast)` with zero allocations
/// when no generics or `impl` blocks are present.
pub fn monomorphize_ast<'a>(ast: &'a AstArena) -> Result<Cow<'a, AstArena>, Vec<Diagnostic>> {
    let has_work = ast.structs.iter().any(|s| !s.type_params.is_empty())
        || ast.enums.iter().any(|e| !e.type_params.is_empty())
        || ast.funcs.iter().any(|f| !f.type_params.is_empty())
        || !ast.impls.is_empty();
    if !has_work {
        return Ok(Cow::Borrowed(ast));
    }

    let mut errs = Vec::new();
    let mut struct_templates: HashMap<String, StructDef> = HashMap::new();
    let mut enum_templates: HashMap<String, EnumDef> = HashMap::new();
    let mut fn_templates: HashMap<String, FnDef> = HashMap::new();
    let mut impl_templates: HashMap<String, Vec<(Vec<String>, FnDef)>> = HashMap::new();

    let mut out = AstArena {
        module_name: ast.module_name.clone(),
        module_attrs: ast.module_attrs.clone(),
        imports: ast.imports.clone(),
        consts: ast.consts.clone(),
        structs: Vec::new(),
        enums: Vec::new(),
        impls: Vec::new(),
        externs: ast.externs.clone(),
        funcs: Vec::new(),
        theorems: ast.theorems.clone(),
        exprs: ast.exprs.clone(),
        stmts: ast.stmts.clone(),
    };

    for s in &ast.structs {
        if s.type_params.is_empty() {
            out.structs.push(s.clone());
        } else {
            struct_templates.insert(s.name.clone(), s.clone());
        }
    }
    for e in &ast.enums {
        if e.type_params.is_empty() {
            out.enums.push(e.clone());
        } else {
            enum_templates.insert(e.name.clone(), e.clone());
        }
    }
    for f in &ast.funcs {
        if f.type_params.is_empty() {
            out.funcs.push(f.clone());
        } else {
            fn_templates.insert(f.name.clone(), f.clone());
        }
    }
    // Desugar concrete `impl Type { fn m(...) }` into `Type__m(...)` and register generic `impl<T> Type<T>` templates.
    for ib in &ast.impls {
        if ib.type_params.is_empty() && ib.target_args.is_empty() {
            for m in &ib.methods {
                let mut f2 = m.clone();
                f2.name = format!("{}__{}", ib.target_name, m.name);
                if f2.type_params.is_empty() {
                    out.funcs.push(f2);
                } else {
                    fn_templates.insert(f2.name.clone(), f2);
                }
            }
        } else {
            let entry = impl_templates.entry(ib.target_name.clone()).or_default();
            for m in &ib.methods {
                entry.push((ib.type_params.clone(), m.clone()));
            }
        }
    }

    let mut ctx = MonoCtx {
        src_ast: ast,
        struct_templates,
        enum_templates,
        fn_templates,
        impl_templates,
        inst_structs: BTreeMap::new(),
        inst_enums: BTreeMap::new(),
        inst_funcs: BTreeMap::new(),
        fn_worklist: VecDeque::new(),
        out,
        errs: &mut errs,
    };

    // Walk concrete structs, enums, and consts for generic type instantiations
    let n_structs = ctx.out.structs.len();
    for i in 0..n_structs {
        let fields = ctx.out.structs[i].fields.clone();
        let mut new_fields = Vec::with_capacity(fields.len());
        for mut fd in fields {
            fd.ty = ctx.rewrite_type_expr(&fd.ty);
            new_fields.push(fd);
        }
        ctx.out.structs[i].fields = new_fields;
    }
    let n_enums = ctx.out.enums.len();
    for i in 0..n_enums {
        let vars = ctx.out.enums[i].variants.clone();
        let mut new_vars = Vec::with_capacity(vars.len());
        for mut v in vars {
            v.payload = v.payload.iter().map(|t| ctx.rewrite_type_expr(t)).collect();
            new_vars.push(v);
        }
        ctx.out.enums[i].variants = new_vars;
    }
    let n_consts = ctx.out.consts.len();
    for i in 0..n_consts {
        let ty = ctx.out.consts[i].ty.clone();
        ctx.out.consts[i].ty = ctx.rewrite_type_expr(&ty);
        let eid = ctx.out.consts[i].value;
        ctx.rewrite_expr_in_place(eid);
    }

    // Queue all concrete functions (including concrete `impl` methods)
    for idx in 0..ctx.out.funcs.len() {
        ctx.fn_worklist.push_back(idx);
    }

    while let Some(fi) = ctx.fn_worklist.pop_front() {
        let params = ctx.out.funcs[fi].params.clone();
        let mut new_params = Vec::with_capacity(params.len());
        for mut p in params {
            p.ty = ctx.rewrite_type_expr(&p.ty);
            new_params.push(p);
        }
        ctx.out.funcs[fi].params = new_params;
        let ret = ctx.out.funcs[fi].ret.clone();
        ctx.out.funcs[fi].ret = ctx.rewrite_type_expr(&ret);
        let reqs = ctx.out.funcs[fi].requires.clone();
        for e in reqs { ctx.rewrite_expr_in_place(e); }
        let enss = ctx.out.funcs[fi].ensures.clone();
        for e in enss { ctx.rewrite_expr_in_place(e); }
        let body = ctx.out.funcs[fi].body.clone();
        for s in body { ctx.rewrite_stmt_in_place(s); }
    }

    let out_ast = ctx.out;
    if errs.is_empty() {
        Ok(Cow::Owned(out_ast))
    } else {
        Err(errs)
    }
}

struct MonoCtx<'a> {
    src_ast: &'a AstArena,
    struct_templates: HashMap<String, StructDef>,
    enum_templates: HashMap<String, EnumDef>,
    fn_templates: HashMap<String, FnDef>,
    impl_templates: HashMap<String, Vec<(Vec<String>, FnDef)>>,
    inst_structs: BTreeMap<String, ()>,
    inst_enums: BTreeMap<String, ()>,
    inst_funcs: BTreeMap<String, ()>,
    fn_worklist: VecDeque<usize>,
    out: AstArena,
    errs: &'a mut Vec<Diagnostic>,
}

impl<'a> MonoCtx<'a> {
    fn validate_prim_type_args(&mut self, item_name: &str, type_params: &[String], args: &[TypeExpr], span: Span) -> Option<HashMap<String, TypeExpr>> {
        if args.len() != type_params.len() {
            self.errs.push(Diagnostic::err(
                "E_GENERIC_ARITY",
                format!("generic '{}' expects {} type argument(s), got {}", item_name, type_params.len(), args.len()),
                span,
            ));
            return None;
        }
        let mut subst = HashMap::with_capacity(args.len());
        for (tp, arg) in type_params.iter().zip(args.iter()) {
            let rewritten = self.rewrite_type_expr(arg);
            let is_valid_prim = PrimType::from_name(&rewritten.name).is_some_and(|p| p != PrimType::Void);
            if !is_valid_prim {
                self.errs.push(Diagnostic::err(
                    "E_GENERIC_CONSTRAINT",
                    format!("generic type argument '{}' for '{}' must be a non-void primitive type (PrimType)", rewritten.name, item_name),
                    rewritten.span,
                ));
                return None;
            }
            subst.insert(tp.clone(), rewritten);
        }
        Some(subst)
    }

    fn mangle(base: &str, args: &[TypeExpr]) -> String {
        let mut s = String::from(base);
        for a in args {
            s.push_str("__");
            s.push_str(&a.name);
        }
        s
    }

    fn instantiate_impl_methods(&mut self, base_name: &str, mangled_ty: &str, args: &[TypeExpr], span: Span) {
        let Some(methods) = self.impl_templates.get(base_name).cloned() else { return; };
        for (tps, tmpl) in methods {
            let Some(subst) = self.validate_prim_type_args(base_name, &tps, args, span) else { continue; };
            let fn_name = format!("{}__{}", mangled_ty, tmpl.name);
            if self.inst_funcs.contains_key(&fn_name) {
                continue;
            }
            if self.inst_funcs.len() >= MAX_MONO_INSTANCES {
                self.errs.push(Diagnostic::err("E_GENERIC_RECURSION", format!("monomorphization limit exceeded instantiating '{}'", fn_name), span));
                return;
            }
            self.inst_funcs.insert(fn_name.clone(), ());
            let new_params: Vec<Param> = tmpl.params.iter().map(|p| Param {
                name: p.name.clone(),
                is_inout: p.is_inout,
                is_mut: p.is_mut,
                ty: subst_type_expr(&p.ty, &subst),
                span: p.span,
            }).collect();
            let new_ret = subst_type_expr(&tmpl.ret, &subst);
            let new_reqs: Vec<ExprId> = tmpl.requires.iter().map(|&e| self.clone_expr_subst(e, &subst)).collect();
            let new_enss: Vec<ExprId> = tmpl.ensures.iter().map(|&e| self.clone_expr_subst(e, &subst)).collect();
            let new_body: Vec<StmtId> = tmpl.body.iter().map(|&s| self.clone_stmt_subst(s, &subst)).collect();
            let idx = self.out.funcs.len();
            self.out.funcs.push(FnDef {
                attrs: tmpl.attrs,
                name: fn_name,
                type_params: Vec::new(),
                params: new_params,
                ret: new_ret,
                effect: tmpl.effect,
                requires: new_reqs,
                ensures: new_enss,
                body: new_body,
                span: tmpl.span,
            });
            self.fn_worklist.push_back(idx);
        }
    }

    fn instantiate_struct(&mut self, name: &str, args: &[TypeExpr], span: Span) -> String {
        let Some(tmpl) = self.struct_templates.get(name).cloned() else {
            return name.to_string();
        };
        let Some(subst) = self.validate_prim_type_args(name, &tmpl.type_params, args, span) else {
            return name.to_string();
        };
        let mangled = Self::mangle(name, args);
        if self.inst_structs.contains_key(&mangled) {
            return mangled;
        }
        if self.inst_structs.len() >= MAX_MONO_INSTANCES {
            self.errs.push(Diagnostic::err("E_GENERIC_RECURSION", format!("monomorphization limit exceeded instantiating '{}'", mangled), span));
            return mangled;
        }
        self.inst_structs.insert(mangled.clone(), ());
        let mut new_fields = Vec::with_capacity(tmpl.fields.len());
        for fd in &tmpl.fields {
            let sub_ty = subst_type_expr(&fd.ty, &subst);
            let final_ty = self.rewrite_type_expr(&sub_ty);
            new_fields.push(FieldDef { name: fd.name.clone(), ty: final_ty, span: fd.span });
        }
        self.out.structs.push(StructDef {
            attrs: tmpl.attrs.clone(),
            name: mangled.clone(),
            type_params: Vec::new(),
            fields: new_fields,
            span: tmpl.span,
        });
        self.instantiate_impl_methods(name, &mangled, args, span);
        mangled
    }

    fn instantiate_enum(&mut self, name: &str, args: &[TypeExpr], span: Span) -> String {
        let Some(tmpl) = self.enum_templates.get(name).cloned() else {
            return name.to_string();
        };
        let Some(subst) = self.validate_prim_type_args(name, &tmpl.type_params, args, span) else {
            return name.to_string();
        };
        let mangled = Self::mangle(name, args);
        if self.inst_enums.contains_key(&mangled) {
            return mangled;
        }
        if self.inst_enums.len() >= MAX_MONO_INSTANCES {
            self.errs.push(Diagnostic::err("E_GENERIC_RECURSION", format!("monomorphization limit exceeded instantiating '{}'", mangled), span));
            return mangled;
        }
        self.inst_enums.insert(mangled.clone(), ());
        let mut new_vars = Vec::with_capacity(tmpl.variants.len());
        for v in &tmpl.variants {
            let mut new_payload = Vec::with_capacity(v.payload.len());
            for pte in &v.payload {
                let sub_ty = subst_type_expr(pte, &subst);
                let final_ty = self.rewrite_type_expr(&sub_ty);
                new_payload.push(final_ty);
            }
            new_vars.push(VariantDef { name: v.name.clone(), payload: new_payload, span: v.span });
        }
        self.out.enums.push(EnumDef {
            name: mangled.clone(),
            type_params: Vec::new(),
            variants: new_vars,
            span: tmpl.span,
        });
        self.instantiate_impl_methods(name, &mangled, args, span);
        mangled
    }

    fn instantiate_fn(&mut self, name: &str, args: &[TypeExpr], span: Span) -> String {
        let Some(tmpl) = self.fn_templates.get(name).cloned() else {
            return name.to_string();
        };
        let Some(subst) = self.validate_prim_type_args(name, &tmpl.type_params, args, span) else {
            return name.to_string();
        };
        let mangled = Self::mangle(name, args);
        if self.inst_funcs.contains_key(&mangled) {
            return mangled;
        }
        if self.inst_funcs.len() >= MAX_MONO_INSTANCES {
            self.errs.push(Diagnostic::err("E_GENERIC_RECURSION", format!("monomorphization limit exceeded instantiating '{}'", mangled), span));
            return mangled;
        }
        self.inst_funcs.insert(mangled.clone(), ());

        let new_params: Vec<Param> = tmpl.params.iter().map(|p| Param {
            name: p.name.clone(),
            is_inout: p.is_inout,
            is_mut: p.is_mut,
            ty: subst_type_expr(&p.ty, &subst),
            span: p.span,
        }).collect();
        let new_ret = subst_type_expr(&tmpl.ret, &subst);
        let new_reqs: Vec<ExprId> = tmpl.requires.iter().map(|&e| self.clone_expr_subst(e, &subst)).collect();
        let new_enss: Vec<ExprId> = tmpl.ensures.iter().map(|&e| self.clone_expr_subst(e, &subst)).collect();
        let new_body: Vec<StmtId> = tmpl.body.iter().map(|&s| self.clone_stmt_subst(s, &subst)).collect();

        let idx = self.out.funcs.len();
        self.out.funcs.push(FnDef {
            attrs: tmpl.attrs,
            name: mangled.clone(),
            type_params: Vec::new(),
            params: new_params,
            ret: new_ret,
            effect: tmpl.effect,
            requires: new_reqs,
            ensures: new_enss,
            body: new_body,
            span: tmpl.span,
        });
        self.fn_worklist.push_back(idx);
        mangled
    }

    fn rewrite_type_expr(&mut self, te: &TypeExpr) -> TypeExpr {
        if self.struct_templates.contains_key(&te.name) {
            let mangled = self.instantiate_struct(&te.name, &te.args, te.span);
            return TypeExpr { name: mangled, args: Vec::new(), region: te.region.clone(), span: te.span };
        }
        if self.enum_templates.contains_key(&te.name) {
            let mangled = self.instantiate_enum(&te.name, &te.args, te.span);
            return TypeExpr { name: mangled, args: Vec::new(), region: te.region.clone(), span: te.span };
        }
        let new_args = te.args.iter().map(|a| self.rewrite_type_expr(a)).collect();
        TypeExpr { name: te.name.clone(), args: new_args, region: te.region.clone(), span: te.span }
    }

    fn rewrite_expr_in_place(&mut self, eid: ExprId) {
        let node = self.out.exprs[eid as usize].clone();
        let sp = node.span;
        let new_kind = match node.kind {
            ExprKind::GenericIdent { name, type_args } => {
                let rew_ta: Vec<TypeExpr> = type_args.iter().map(|t| self.rewrite_type_expr(t)).collect();
                if let Some((base, member)) = name.rsplit_once("::") {
                    if self.enum_templates.contains_key(base) {
                        let mangled = self.instantiate_enum(base, &rew_ta, sp);
                        ExprKind::Ident(format!("{}::{}", mangled, member))
                    } else {
                        ExprKind::Ident(name)
                    }
                } else {
                    ExprKind::Ident(name)
                }
            }
            ExprKind::Unary { op, expr } => {
                self.rewrite_expr_in_place(expr);
                ExprKind::Unary { op, expr }
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.rewrite_expr_in_place(lhs);
                self.rewrite_expr_in_place(rhs);
                ExprKind::Binary { op, lhs, rhs }
            }
            ExprKind::Cast { expr, ty } => {
                self.rewrite_expr_in_place(expr);
                let ty2 = self.rewrite_type_expr(&ty);
                ExprKind::Cast { expr, ty: ty2 }
            }
            ExprKind::Call { callee, type_args, args } => {
                for &a in &args { self.rewrite_expr_in_place(a); }
                let rew_ta: Vec<TypeExpr> = type_args.iter().map(|t| self.rewrite_type_expr(t)).collect();
                if self.fn_templates.contains_key(&callee) {
                    let mangled = self.instantiate_fn(&callee, &rew_ta, sp);
                    ExprKind::Call { callee: mangled, type_args: Vec::new(), args }
                } else if let Some((base, member)) = callee.rsplit_once("::") {
                    if !rew_ta.is_empty() && self.enum_templates.contains_key(base) {
                        let is_variant = self.enum_templates[base].variants.iter().any(|v| v.name == member);
                        let mangled = self.instantiate_enum(base, &rew_ta, sp);
                        let new_callee = if is_variant {
                            format!("{}::{}", mangled, member)
                        } else {
                            format!("{}__{}", mangled, member)
                        };
                        ExprKind::Call { callee: new_callee, type_args: Vec::new(), args }
                    } else if !rew_ta.is_empty() && self.struct_templates.contains_key(base) {
                        let mangled = self.instantiate_struct(base, &rew_ta, sp);
                        ExprKind::Call { callee: format!("{}__{}", mangled, member), type_args: Vec::new(), args }
                    } else {
                        let assoc = format!("{}__{}", base, member);
                        if self.fn_templates.contains_key(&assoc) {
                            let mangled = self.instantiate_fn(&assoc, &rew_ta, sp);
                            ExprKind::Call { callee: mangled, type_args: Vec::new(), args }
                        } else {
                            ExprKind::Call { callee, type_args: rew_ta, args }
                        }
                    }
                } else {
                    ExprKind::Call { callee, type_args: rew_ta, args }
                }
            }
            ExprKind::MethodCall { receiver, method, type_args, args } => {
                self.rewrite_expr_in_place(receiver);
                for &a in &args { self.rewrite_expr_in_place(a); }
                let rew_ta: Vec<TypeExpr> = type_args.iter().map(|t| self.rewrite_type_expr(t)).collect();
                ExprKind::MethodCall { receiver, method, type_args: rew_ta, args }
            }
            ExprKind::Field { base, field } => {
                self.rewrite_expr_in_place(base);
                ExprKind::Field { base, field }
            }
            ExprKind::Index { base, index } => {
                self.rewrite_expr_in_place(base);
                self.rewrite_expr_in_place(index);
                ExprKind::Index { base, index }
            }
            ExprKind::SubSlice { base, lo, hi } => {
                self.rewrite_expr_in_place(base);
                self.rewrite_expr_in_place(lo);
                self.rewrite_expr_in_place(hi);
                ExprKind::SubSlice { base, lo, hi }
            }
            ExprKind::StructLit { name, type_args, fields } => {
                for &(_, fv) in &fields { self.rewrite_expr_in_place(fv); }
                let rew_ta: Vec<TypeExpr> = type_args.iter().map(|t| self.rewrite_type_expr(t)).collect();
                if self.struct_templates.contains_key(&name) {
                    let mangled = self.instantiate_struct(&name, &rew_ta, sp);
                    ExprKind::StructLit { name: mangled, type_args: Vec::new(), fields }
                } else {
                    ExprKind::StructLit { name, type_args: rew_ta, fields }
                }
            }
            other => other,
        };
        self.out.exprs[eid as usize] = ExprNode { kind: new_kind, span: sp };
    }

    fn rewrite_stmt_in_place(&mut self, sid: StmtId) {
        let node = self.out.stmts[sid as usize].clone();
        let sp = node.span;
        let new_kind = match node.kind {
            StmtKind::Let { name, is_mut, ty, value } => {
                let ty2 = ty.map(|t| self.rewrite_type_expr(&t));
                self.rewrite_expr_in_place(value);
                StmtKind::Let { name, is_mut, ty: ty2, value }
            }
            StmtKind::Assign { target, op, value } => {
                self.rewrite_expr_in_place(target);
                self.rewrite_expr_in_place(value);
                StmtKind::Assign { target, op, value }
            }
            StmtKind::If { cond, then_body, else_body } => {
                self.rewrite_expr_in_place(cond);
                for &s in &then_body { self.rewrite_stmt_in_place(s); }
                for &s in &else_body { self.rewrite_stmt_in_place(s); }
                StmtKind::If { cond, then_body, else_body }
            }
            StmtKind::ForRange { var, start, end, inclusive, step, invariants, body } => {
                self.rewrite_expr_in_place(start);
                self.rewrite_expr_in_place(end);
                if let Some(se) = step { self.rewrite_expr_in_place(se); }
                for &e in &invariants { self.rewrite_expr_in_place(e); }
                for &s in &body { self.rewrite_stmt_in_place(s); }
                StmtKind::ForRange { var, start, end, inclusive, step, invariants, body }
            }
            StmtKind::While { cond, invariants, body } => {
                self.rewrite_expr_in_place(cond);
                for &e in &invariants { self.rewrite_expr_in_place(e); }
                for &s in &body { self.rewrite_stmt_in_place(s); }
                StmtKind::While { cond, invariants, body }
            }
            StmtKind::Match { scrutinee, arms } => {
                self.rewrite_expr_in_place(scrutinee);
                for arm in &arms {
                    for &s in &arm.body { self.rewrite_stmt_in_place(s); }
                }
                StmtKind::Match { scrutinee, arms }
            }
            StmtKind::Lease { targets, body } => {
                for &s in &body { self.rewrite_stmt_in_place(s); }
                StmtKind::Lease { targets, body }
            }
            StmtKind::ArenaScope { name, cap_bytes, body } => {
                self.rewrite_expr_in_place(cap_bytes);
                for &s in &body { self.rewrite_stmt_in_place(s); }
                StmtKind::ArenaScope { name, cap_bytes, body }
            }
            StmtKind::Return { value } => {
                if let Some(v) = value { self.rewrite_expr_in_place(v); }
                StmtKind::Return { value }
            }
            StmtKind::ExprStmt { expr } => {
                self.rewrite_expr_in_place(expr);
                StmtKind::ExprStmt { expr }
            }
            other => other,
        };
        self.out.stmts[sid as usize] = StmtNode { kind: new_kind, span: sp };
    }

    fn clone_expr_subst(&mut self, eid: ExprId, subst: &HashMap<String, TypeExpr>) -> ExprId {
        let node = self.src_ast.expr(eid).clone();
        let kind = match node.kind {
            ExprKind::IntLit { value, suffix } => ExprKind::IntLit { value, suffix },
            ExprKind::FloatLit { value, is_f32 } => ExprKind::FloatLit { value, is_f32 },
            ExprKind::BoolLit(b) => ExprKind::BoolLit(b),
            ExprKind::ByteStrLit(v) => ExprKind::ByteStrLit(v),
            ExprKind::Ident(s) => ExprKind::Ident(s),
            ExprKind::GenericIdent { name, type_args } => ExprKind::GenericIdent {
                name,
                type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
            },
            ExprKind::Unary { op, expr } => ExprKind::Unary { op, expr: self.clone_expr_subst(expr, subst) },
            ExprKind::Binary { op, lhs, rhs } => ExprKind::Binary {
                op,
                lhs: self.clone_expr_subst(lhs, subst),
                rhs: self.clone_expr_subst(rhs, subst),
            },
            ExprKind::Cast { expr, ty } => ExprKind::Cast {
                expr: self.clone_expr_subst(expr, subst),
                ty: subst_type_expr(&ty, subst),
            },
            ExprKind::Call { callee, type_args, args } => ExprKind::Call {
                callee,
                type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
                args: args.iter().map(|&a| self.clone_expr_subst(a, subst)).collect(),
            },
            ExprKind::MethodCall { receiver, method, type_args, args } => ExprKind::MethodCall {
                receiver: self.clone_expr_subst(receiver, subst),
                method,
                type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
                args: args.iter().map(|&a| self.clone_expr_subst(a, subst)).collect(),
            },
            ExprKind::Field { base, field } => ExprKind::Field {
                base: self.clone_expr_subst(base, subst),
                field,
            },
            ExprKind::Index { base, index } => ExprKind::Index {
                base: self.clone_expr_subst(base, subst),
                index: self.clone_expr_subst(index, subst),
            },
            ExprKind::SubSlice { base, lo, hi } => ExprKind::SubSlice {
                base: self.clone_expr_subst(base, subst),
                lo: self.clone_expr_subst(lo, subst),
                hi: self.clone_expr_subst(hi, subst),
            },
            ExprKind::StructLit { name, type_args, fields } => ExprKind::StructLit {
                name,
                type_args: type_args.iter().map(|t| subst_type_expr(t, subst)).collect(),
                fields: fields.iter().map(|(k, v)| (k.clone(), self.clone_expr_subst(*v, subst))).collect(),
            },
        };
        self.out.push_expr(kind, node.span)
    }

    fn clone_stmt_subst(&mut self, sid: StmtId, subst: &HashMap<String, TypeExpr>) -> StmtId {
        let node = self.src_ast.stmt(sid).clone();
        let kind = match node.kind {
            StmtKind::Let { name, is_mut, ty, value } => StmtKind::Let {
                name,
                is_mut,
                ty: ty.map(|t| subst_type_expr(&t, subst)),
                value: self.clone_expr_subst(value, subst),
            },
            StmtKind::Assign { target, op, value } => StmtKind::Assign {
                target: self.clone_expr_subst(target, subst),
                op,
                value: self.clone_expr_subst(value, subst),
            },
            StmtKind::If { cond, then_body, else_body } => StmtKind::If {
                cond: self.clone_expr_subst(cond, subst),
                then_body: then_body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
                else_body: else_body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
            },
            StmtKind::ForRange { var, start, end, inclusive, step, invariants, body } => StmtKind::ForRange {
                var,
                start: self.clone_expr_subst(start, subst),
                end: self.clone_expr_subst(end, subst),
                inclusive,
                step: step.map(|e| self.clone_expr_subst(e, subst)),
                invariants: invariants.iter().map(|&e| self.clone_expr_subst(e, subst)).collect(),
                body: body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
            },
            StmtKind::While { cond, invariants, body } => StmtKind::While {
                cond: self.clone_expr_subst(cond, subst),
                invariants: invariants.iter().map(|&e| self.clone_expr_subst(e, subst)).collect(),
                body: body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
            },
            StmtKind::Break => StmtKind::Break,
            StmtKind::Continue => StmtKind::Continue,
            StmtKind::Match { scrutinee, arms } => StmtKind::Match {
                scrutinee: self.clone_expr_subst(scrutinee, subst),
                arms: arms.iter().map(|a| MatchArm {
                    pat: a.pat.clone(),
                    body: a.body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
                    span: a.span,
                }).collect(),
            },
            StmtKind::Lease { targets, body } => StmtKind::Lease {
                targets,
                body: body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
            },
            StmtKind::ArenaScope { name, cap_bytes, body } => StmtKind::ArenaScope {
                name,
                cap_bytes: self.clone_expr_subst(cap_bytes, subst),
                body: body.iter().map(|&s| self.clone_stmt_subst(s, subst)).collect(),
            },
            StmtKind::Return { value } => StmtKind::Return {
                value: value.map(|e| self.clone_expr_subst(e, subst)),
            },
            StmtKind::ExprStmt { expr } => StmtKind::ExprStmt {
                expr: self.clone_expr_subst(expr, subst),
            },
        };
        self.out.push_stmt(kind, node.span)
    }
}

fn subst_type_expr(te: &TypeExpr, subst: &HashMap<String, TypeExpr>) -> TypeExpr {
    if te.args.is_empty() {
        if let Some(rep) = subst.get(&te.name) {
            return TypeExpr {
                name: rep.name.clone(),
                args: rep.args.clone(),
                region: te.region.clone().or_else(|| rep.region.clone()),
                span: te.span,
            };
        }
    }
    TypeExpr {
        name: te.name.clone(),
        args: te.args.iter().map(|a| subst_type_expr(a, subst)).collect(),
        region: te.region.clone(),
        span: te.span,
    }
}
