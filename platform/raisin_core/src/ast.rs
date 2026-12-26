// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Flat Arena-Indexed AST (`ExprId`/`StmtId` u32 handles) for Raisin v0.3.

use crate::diag::Span;

pub type ExprId = u32;
pub type StmtId = u32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EffectKind {
    Pure,
    Mem,
    Io,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VerifyMode {
    Strict,
    Checked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Attr {
    Verify(VerifyMode, Span),
    FastMath(Span),
    Export(String, Span),
    Inline(Span),
    Unroll(u32, Span),
    SimdWidth(u32, Span),
    MustUse(Span),
    Test(Span),
    ExpectTrap(Span),
    ExpectErr { code: String, line: Option<u32>, col: Option<u32>, span: Span },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TheoremTactic {
    Refl,
    BvNorm,
    DbmDecide,
}

#[derive(Debug, Clone, PartialEq)]
pub enum TheoremGoal {
    Eq { lhs: ExprId, rhs: ExprId },
    Dbm { hyps: Vec<(u32, u32, i128)>, goal_a: u32, goal_b: u32, goal_c: i128 },
}

#[derive(Debug, Clone, PartialEq)]
pub struct TheoremDef {
    pub attrs: Vec<Attr>,
    pub name: String,
    pub params: Vec<Param>,
    pub goal: TheoremGoal,
    pub tactic: TheoremTactic,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportDecl {
    /// Logical path segments (e.g. `["stdlib", "str"]` or `[".", "lexer"]` or `["..", "common", "util"]`).
    pub path: Vec<String>,
    pub is_relative: bool,
    pub alias: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDef {
    pub name: String,
    pub ty: TypeExpr,
    pub value: ExprId,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MatchPat {
    Variant { enum_name: Option<String>, variant: String, bindings: Vec<String> },
    Int { value: u64, neg: bool, suffix: Option<String>, overflow: bool },
    Or(Vec<MatchPat>),
    Wildcard,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MatchArm {
    pub pat: MatchPat,
    pub body: Vec<StmtId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeExpr {
    pub name: String,
    pub args: Vec<TypeExpr>,
    pub region: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDef {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    pub name: String,
    pub type_params: Vec<String>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantDef {
    pub name: String,
    pub payload: Vec<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDef {
    pub name: String,
    pub type_params: Vec<String>,
    pub variants: Vec<VariantDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplBlock {
    pub type_params: Vec<String>,
    pub target_name: String,
    pub target_args: Vec<TypeExpr>,
    pub methods: Vec<FnDef>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub is_inout: bool,
    pub is_mut: bool,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternFnDef {
    pub abi: String,
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub effect: EffectKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDef {
    pub attrs: Vec<Attr>,
    pub name: String,
    pub type_params: Vec<String>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub effect: EffectKind,
    pub requires: Vec<ExprId>,
    pub ensures: Vec<ExprId>,
    pub body: Vec<StmtId>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add, Sub, Mul, Div, Rem,
    AddWrap, SubWrap, MulWrap,
    BitAnd, BitOr, BitXor, Shl, Shr,
    Eq, Ne, Lt, Le, Gt, Ge,
    And, Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssignOp {
    Assign, AddEq, SubEq, MulEq, BitAndEq, BitOrEq, BitXorEq,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ExprNode {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ExprKind {
    IntLit { value: u64, suffix: Option<String> },
    FloatLit { value: f64, is_f32: bool },
    BoolLit(bool),
    ByteStrLit(Vec<u8>),
    Ident(String),
    GenericIdent { name: String, type_args: Vec<TypeExpr> },
    Unary { op: UnaryOp, expr: ExprId },
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId },
    Cast { expr: ExprId, ty: TypeExpr },
    Call { callee: String, type_args: Vec<TypeExpr>, args: Vec<ExprId> },
    MethodCall { receiver: ExprId, method: String, type_args: Vec<TypeExpr>, args: Vec<ExprId> },
    Field { base: ExprId, field: String },
    Index { base: ExprId, index: ExprId },
    SubSlice { base: ExprId, lo: ExprId, hi: Option<ExprId> },
    StructLit { name: String, type_args: Vec<TypeExpr>, fields: Vec<(String, ExprId)> },
}

#[derive(Debug, Clone, PartialEq)]
pub struct StmtNode {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StmtKind {
    Let { name: String, is_mut: bool, ty: Option<TypeExpr>, value: ExprId },
    Assign { target: ExprId, op: AssignOp, value: ExprId },
    If { cond: ExprId, then_body: Vec<StmtId>, else_body: Vec<StmtId> },
    ForRange {
        var: String,
        start: ExprId,
        end: ExprId,
        inclusive: bool,
        step: Option<ExprId>,
        invariants: Vec<ExprId>,
        body: Vec<StmtId>,
    },
    While { cond: ExprId, invariants: Vec<ExprId>, body: Vec<StmtId> },
    Break,
    Continue,
    Match { scrutinee: ExprId, arms: Vec<MatchArm> },
    Lease { targets: Vec<String>, body: Vec<StmtId> },
    ArenaScope { name: String, cap_bytes: ExprId, body: Vec<StmtId> },
    Return { value: Option<ExprId> },
    ExprStmt { expr: ExprId },
}

#[derive(Debug, Clone, Default)]
pub struct AstArena {
    pub module_name: String,
    pub module_attrs: Vec<Attr>,
    pub imports: Vec<ImportDecl>,
    pub consts: Vec<ConstDef>,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub impls: Vec<ImplBlock>,
    pub externs: Vec<ExternFnDef>,
    pub funcs: Vec<FnDef>,
    pub theorems: Vec<TheoremDef>,
    pub exprs: Vec<ExprNode>,
    pub stmts: Vec<StmtNode>,
}

impl AstArena {
    #[inline]
    pub fn push_expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        let id = self.exprs.len() as ExprId;
        self.exprs.push(ExprNode { kind, span });
        id
    }
    #[inline]
    pub fn push_stmt(&mut self, kind: StmtKind, span: Span) -> StmtId {
        let id = self.stmts.len() as StmtId;
        self.stmts.push(StmtNode { kind, span });
        id
    }
    #[inline]
    pub fn expr(&self, id: ExprId) -> &ExprNode { &self.exprs[id as usize] }
    #[inline]
    pub fn stmt(&self, id: StmtId) -> &StmtNode { &self.stmts[id as usize] }
}
