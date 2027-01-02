// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Raisin Ring-0 Compiler Core: Zero-copy Lexer, Arena FlatAST Parser,
//! Auto-SoA FlatSSA-MIR Lowering, and Bit-Exact RefEval Interpreter.

pub mod ast;
pub mod codegen_common;
pub mod diag;
pub mod lexer;
pub mod mir;
pub mod module_loader;
pub mod mono;
pub mod parser;
pub mod ref_eval;

pub use ast::{
    AstArena, Attr, BinOp, ConstDef, EffectKind, ImplBlock, ImportDecl, MatchArm, MatchPat,
    TheoremDef, TheoremGoal, TheoremTactic, UnaryOp, VerifyMode,
};
pub use codegen_common::{
    a64_insn_uses_gpr18, align_up_u64, align_vec, build_dwarf_v4_debug_line, check_alloc,
    compute_frozen_arena_exclusions, emit_c_header, emit_elf64_reloc_obj, push_cstr, put_u16,
    put_u32, put_u64, verify_emitted_elf64, verify_emitted_macho_arm64, write_elf64_ehdr,
    write_elf64_phdr, write_elf64_shdr, ArmCpuFeatures, Elf64RelaEntry, Elf64RelocTarget,
    InstRegContract, ObjFuncSym, PhysRegAssignment, TargetArch, ARM64_HWCAP_AES,
    ARM64_HWCAP_ATOMICS, ARM64_HWCAP_CRC32, ARM64_HWCAP_PMULL, ARM64_HWCAP_SHA2, ELF_PAGE_ARM64,
    ELF_PAGE_X86_64, EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X,
};
pub use diag::{default_fix_hint, render_diagnostics, Diagnostic, SourceFile, SourceMap, Span};
pub use lexer::{decode_byte_char, decode_str_bytes, lex, lex_with_file, Token, TokenKind};
pub use mir::{
    for_each_mir_def, for_each_mir_use, is_value_inout_ty, lower_module, verify_mir, AlignProof,
    AliasClass, AtomicOp, BlockId, BoundsProof, ContractExpr, MirBlock, MirBvExpr, MirEnumLayout,
    MirFn, MirInst, MirModule, MirParam, MirStructLayout, MirTerm, MirTheorem, MirTheoremKind,
    MirType, MirVariantLayout, OsOp, PrimType, Provenance, RegionId, SimdOp, SimdType, SoaLayout,
    VReg, MAX_CANONICAL_LEN,
};
pub use module_loader::{
    find_stdlib_dir, load_program_from_file, load_program_virtual, resolve_stdlib_dir,
    LoadedProgram,
};
pub use parser::{parse, parse_with_file};
pub use ref_eval::{crc32c_sw_u64, crc32c_sw_u8, eval_fn, eval_fn_with_config, EvalConfig, EvalHeap, OsHostState, Val, VirtualUdpSocket};

pub fn compile_to_mir(src: &str) -> Result<MirModule, Vec<Diagnostic>> {
    let tokens = lex(src)?;
    let ast = parse(src, &tokens)?;
    lower_module(&ast)
}

pub fn compile_file_to_mir(path: &std::path::Path) -> Result<(MirModule, SourceMap), (Vec<Diagnostic>, SourceMap)> {
    compile_file_to_mir_with_stdlib(path, None)
}

pub fn compile_file_to_mir_with_stdlib(
    path: &std::path::Path,
    stdlib_override: Option<&std::path::Path>,
) -> Result<(MirModule, SourceMap), (Vec<Diagnostic>, SourceMap)> {
    let loaded = load_program_from_file(path, stdlib_override)?;
    match lower_module(&loaded.ast) {
        Ok(mir) => Ok((mir, loaded.source_map)),
        Err(errs) => Err((errs, loaded.source_map)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn auto_soa_table_and_ref_eval() {
        let src = r#"
module physics;
struct Vec3 { x: f32, y: f32, z: f32 }
struct Particle { pos: Vec3, vel: Vec3, mass: f32 }

fn step(n: u64, dt: f32, p: inout Table<Particle>) -> f32
    effect(pure)
    requires(p.len >= n)
{
    let mut acc: f32 = 0.0f32;
    for i in 0..n {
        p[i].pos.x = p[i].pos.x + p[i].vel.x * dt;
        acc = acc + p[i].pos.x;
    }
    return acc;
}
"#;
        let mir = compile_to_mir(src).expect("compile_to_mir");
        assert_eq!(mir.structs["Particle"].columns.len(), 7);
        let mut heap = EvalHeap::default();
        let tbl = heap.alloc_table(&mir.structs["Particle"], 4);
        if let Val::Buf { id, .. } = tbl {
            // Set vel.x (col 3) = 2.0f32 for all 4 rows
            for i in 0..4 {
                heap.bufs[id][3][i*4..i*4+4].copy_from_slice(&2.0f32.to_le_bytes());
            }
        }
        let res = eval_fn(&mir, "step", &[Val::Int(4), Val::F32(0.5), tbl], &mut heap).unwrap();
        assert_eq!(res, Val::F32(4.0));
    }

    #[test]
    fn reject_recursive_struct_law1() {
        let src = r#"
module bad;
struct Node { next: Node, val: i32 }
fn f(t: inout Table<Node>) -> void effect(pure) {}
"#;
        let err = compile_to_mir(src).unwrap_err();
        assert!(err.iter().any(|d| d.code == "E_LAW1_RECURSIVE_STRUCT"));
    }

    #[test]
    fn extern_returns_may_alias() {
        let src = r#"
module ffi;
extern "C" fn get_buf() -> MutSlice<u32> effect(mem);
fn f() -> MutSlice<u32> effect(mem) {
    return get_buf();
}
"#;
        let mir = compile_to_mir(src).unwrap();
        assert_eq!(mir.externs["get_buf"].ret_ty.provenance(), Some(Provenance::ExternMayAlias));
    }

    #[test]
    fn simd_fast_vs_ieee_min_nan() {
        let src = r#"
module simd_nan;
fn test_min(a: f32, b: f32) -> f32 effect(pure) {
    let va: v16f32 = simd::broadcast(a);
    let vb: v16f32 = simd::broadcast(b);
    let vc: v16f32 = simd::fast_min(va, vb);
    return simd::hsum(vc);
}
"#;
        let mir = compile_to_mir(src).unwrap();
        let mut heap = EvalHeap::default();
        let res = eval_fn(&mir, "test_min", &[Val::F32(f32::NAN), Val::F32(1.0)], &mut heap).unwrap();
        assert_eq!(res, Val::F32(16.0)); // x86 vminps picks 2nd operand (1.0) on NaN!
    }

    #[test]
    fn lexer_tokens_spans_and_errors() {
        let src = "module m;\n/* ok */\ntheorem t : (1 +% 2) == 3 := by refl;\n|- 0xffu32 1.5f32";
        let toks = lex(src).expect("lex valid");
        assert_eq!(toks[0].kind, TokenKind::KwModule);
        assert_eq!((toks[0].line, toks[0].col), (1, 1));
        assert_eq!(toks[3].kind, TokenKind::KwTheorem);
        assert_eq!((toks[3].line, toks[3].col), (3, 1));
        assert!(toks.iter().any(|t| t.kind == TokenKind::PlusWrap));
        assert!(toks.iter().any(|t| t.kind == TokenKind::ColonEq));
        assert!(toks.iter().any(|t| t.kind == TokenKind::KwBy));
        assert!(toks.iter().any(|t| t.kind == TokenKind::Turnstile));

        let err_comment = lex("module m; /* unterminated").unwrap_err();
        assert_eq!(err_comment[0].code, "E_LEX_UNTERM_COMMENT");
        let err_str = lex("module m; \"unterminated").unwrap_err();
        assert_eq!(err_str[0].code, "E_LEX_UNTERM_STR");
        let err_char = lex("module m; $").unwrap_err();
        assert_eq!(err_char[0].code, "E_LEX_UNEXPECTED");
        assert_eq!((err_char[0].span.line, err_char[0].span.col), (1, 11));
    }

    #[test]
    fn parser_pratt_precedence_and_ast_shape() {
        // Verify precedence: `1 + 2 * 3 == 7 && true || false` parses as `(((1 + (2 * 3)) == 7) && true) || false`
        let src = "module p; fn f() -> bool effect(pure) { return 1u64 + 2u64 * 3u64 == 7u64 && true || false; }";
        let toks = lex(src).unwrap();
        let ast = parse(src, &toks).unwrap();
        let ret_stmt = ast.stmt(ast.funcs[0].body[0]);
        let ast::StmtKind::Return { value: Some(root) } = &ret_stmt.kind else { panic!("expected return"); };
        let ast::ExprKind::Binary { op: BinOp::Or, lhs, .. } = &ast.expr(*root).kind else { panic!("expected Or at root"); };
        let ast::ExprKind::Binary { op: BinOp::And, lhs: cmp, .. } = &ast.expr(*lhs).kind else { panic!("expected And under Or"); };
        let ast::ExprKind::Binary { op: BinOp::Eq, lhs: add, .. } = &ast.expr(*cmp).kind else { panic!("expected Eq under And"); };
        let ast::ExprKind::Binary { op: BinOp::Add, rhs: mul, .. } = &ast.expr(*add).kind else { panic!("expected Add under Eq"); };
        assert!(matches!(ast.expr(*mul).kind, ast::ExprKind::Binary { op: BinOp::Mul, .. }));
    }

    #[test]
    fn p0_04_strict_operator_type_legality_matrix() {
        // Logical && and || MUST reject non-bool operands (closes P0-04 RefEval vs Native split!)
        for op in ["&&", "||"] {
            for ty in ["u8", "i32", "u32", "i64", "u64", "f32", "f64"] {
                let src = format!("module m; fn f(x: {}) -> bool effect(pure) {{ return x {} x; }}", ty, op);
                let errs = compile_to_mir(&src).expect_err(&format!("must reject {} {} {}", ty, op, ty));
                assert!(errs.iter().any(|d| d.code == "E_LOGIC_NON_BOOL"), "got {:?}", errs);
            }
            // Positive twin: bool && bool / bool || bool MUST succeed!
            let ok_src = format!("module m; fn f(x: bool, y: bool) -> bool effect(pure) {{ return x {} y; }}", op);
            let mir = compile_to_mir(&ok_src).unwrap();
            let mut heap = EvalHeap::default();
            let r = eval_fn(&mir, "f", &[Val::Bool(true), Val::Bool(false)], &mut heap).unwrap();
            assert_eq!(r, Val::Bool(op == "||"));
        }

        // Unary `-` on Slice<u32> MUST reject with E_UNARY_NON_PRIMITIVE (NEVER fabricate I64!)
        let neg_slice = "module m; fn f(s: Slice<u32>) -> i64 effect(pure) { return -s; }";
        let errs = compile_to_mir(neg_slice).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_UNARY_NON_PRIMITIVE"), "got {:?}", errs);

        // Unary `-` on unsigned u32/u64/bool MUST reject with E_UNARY_INVALID_TYPE; signed i32/i64/f32/f64 succeed!
        for bad_ty in ["u8", "u32", "u64", "bool"] {
            let src = format!("module m; fn f(x: {}) -> {} effect(pure) {{ return -x; }}", bad_ty, bad_ty);
            let errs = compile_to_mir(&src).unwrap_err();
            assert!(errs.iter().any(|d| d.code == "E_UNARY_INVALID_TYPE"), "neg {} -> {:?}", bad_ty, errs);
        }
        for ok_ty in ["i32", "i64", "f32", "f64"] {
            let src = format!("module m; fn f(x: {}) -> {} effect(pure) {{ return -x; }}", ok_ty, ok_ty);
            compile_to_mir(&src).expect(&format!("neg {} should pass", ok_ty));
        }

        // Unary `!` only on bool; `~` only on integers
        assert!(compile_to_mir("module m; fn f(x: u64) -> bool effect(pure) { return !x; }").unwrap_err().iter().any(|d| d.code == "E_UNARY_INVALID_TYPE"));
        assert!(compile_to_mir("module m; fn f(x: f32) -> f32 effect(pure) { return ~x; }").unwrap_err().iter().any(|d| d.code == "E_UNARY_INVALID_TYPE"));
        assert!(compile_to_mir("module m; fn f(x: bool) -> bool effect(pure) { return !x; }").is_ok());
        assert!(compile_to_mir("module m; fn f(x: u32) -> u32 effect(pure) { return ~x; }").is_ok());

        // Arithmetic on bool & Rem/Shift on float MUST reject
        assert!(compile_to_mir("module m; fn f(a: bool, b: bool) -> bool effect(pure) { return a + b; }").unwrap_err().iter().any(|d| d.code == "E_BINOP_INVALID_TYPE"));
        assert!(compile_to_mir("module m; fn f(a: f32, b: f32) -> f32 effect(pure) { return a % b; }").unwrap_err().iter().any(|d| d.code == "E_BINOP_INVALID_TYPE"));
        assert!(compile_to_mir("module m; fn f(a: f64, b: f64) -> f64 effect(pure) { return a << b; }").unwrap_err().iter().any(|d| d.code == "E_BINOP_INVALID_TYPE"));
    }

    #[test]
    fn sroa_struct_lit_and_enum_match_execution() {
        let src = r#"
module aggs;
struct Vec2 { x: i32, y: i32 }
enum Mode { Add, Sub, Mul }

fn eval_mode(a: i32, b: i32, m: Mode) -> i32 effect(pure) {
    let mut v: Vec2 = Vec2 { x: a, y: b };
    v.x = v.x +% 1i32;
    let mut out: i32 = 0i32;
    match m {
        Mode::Add => { out = v.x +% v.y; }
        Mode::Sub => { out = v.x -% v.y; }
        Mode::Mul => { out = v.x *% v.y; }
    }
    return out;
}

@test
fn test_struct_and_enum() -> i32 effect(pure) {
    return eval_mode(4i32, 3i32, Mode::Mul);
}
"#;
        let mir = compile_to_mir(src).expect("compile struct_lit + enum match");
        assert!(mir.funcs.iter().any(|f| f.name == "test_struct_and_enum" && f.is_test));
        let mut heap = EvalHeap::default();
        let r = eval_fn(&mir, "test_struct_and_enum", &[], &mut heap).unwrap();
        assert_eq!(r, Val::Int(15)); // (4 + 1) * 3 = 15

        // Negative twins: missing field in StructLit & non-exhaustive match MUST reject!
        let bad_lit = "module b; struct Vec2 { x: i32, y: i32 } fn f() -> i32 effect(pure) { let v = Vec2 { x: 1i32 }; return v.x; }";
        assert!(compile_to_mir(bad_lit).unwrap_err().iter().any(|d| d.code == "E_STRUCT_LIT_MISSING_FIELD"));
        let bad_match = "module b; enum E { A, B } fn f(e: E) -> i32 effect(pure) { match e { E::A => { return 1i32; } } return 0i32; }";
        assert!(compile_to_mir(bad_match).unwrap_err().iter().any(|d| d.code == "E_MATCH_NON_EXHAUSTIVE"));
    }

    #[test]
    fn unified_rsn_theorems_and_test_attrs() {
        let src = r#"
@expect_err("E_DEMO", 10, 5)
module unified_proofs;

theorem add_zero_u64(x: u64) : (x +% 0u64) == x := by bv_norm;
theorem nat_eq : (2 + 3 * 4) == 14 := by refl;
theorem dbm_step : dbm([(0, 1, 3), (1, 2, -1)] |- (0, 2, 2)) := by dbm_decide;

@test
@expect_trap
fn div_zero_trap(x: u64) -> u64 effect(pure) {
    return x / 0u64;
}
"#;
        let mir = compile_to_mir(src).expect("compile unified .rsn theorems");
        assert_eq!(mir.expect_err, Some(("E_DEMO".to_string(), Some(10), Some(5))));
        assert_eq!(mir.theorems.len(), 3);
        assert!(matches!(mir.theorems[0].kind, MirTheoremKind::BvIdentity { width: 64, .. }));
        assert!(matches!(mir.theorems[1].kind, MirTheoremKind::NatEq { .. }));
        assert!(matches!(mir.theorems[2].kind, MirTheoremKind::DbmEntail { goal_a: 0, goal_b: 2, goal_c: 2, .. }));
        assert!(mir.funcs[0].is_test && mir.funcs[0].expect_trap);
    }

    #[test]
    fn ref_eval_shared_buffer_overlapping_slices() {
        // Exact P0-01 reproducer evaluated sequentially on shared backing buffer in RefEval!
        let src = r#"
module overlap;
fn cp(s: MutSlice<f32>, d: MutSlice<f32>) effect(pure) requires(d.len >= s.len) {
    for i in 0..s.len {
        d[i] = s[i];
    }
}
"#;
        let mir = compile_to_mir(src).unwrap();
        // Verify P0-01 MIR provenance: non-inout parameters MUST be MayAlias, NOT NoAlias!
        assert_eq!(mir.funcs[0].params[0].alias_class, AliasClass::MayAlias);
        assert_eq!(mir.funcs[0].params[1].alias_class, AliasClass::MayAlias);

        let mut heap = EvalHeap::default();
        let mut init_bytes = Vec::with_capacity(40 * 4);
        for i in 0..40 {
            init_bytes.extend_from_slice(&((i + 1) as f32).to_le_bytes());
        }
        let backing = heap.alloc_slice_from_bytes(PrimType::F32, init_bytes);
        let Val::Buf { id: backing_id, .. } = backing else { unreachable!(); };
        let s_view = heap.alloc_slice_view(backing_id, PrimType::F32, 0, 16).unwrap();
        let d_view = heap.alloc_slice_view(backing_id, PrimType::F32, 1, 16).unwrap();

        eval_fn(&mir, "cp", &[s_view, d_view], &mut heap).unwrap();
        let v16 = f32::from_le_bytes(heap.bufs[backing_id][0][16 * 4..17 * 4].try_into().unwrap());
        assert_eq!(v16, 1.0f32, "sequential overlap carry must propagate 1.0 to v[16]");
    }

    #[test]
    fn v03_rodata_byte_char_const_break_continue_and_subslice() {
        let src = r#"
module v03_core;
const MAGIC: u8 = b'R';
const HEADER: Slice<u8> = b"\x7fELF\n";

fn scan_demo() -> u64 effect(pure) {
    let s: Slice<u8> = "hello\nworld";
    let sub: Slice<u8> = s[6..11];
    let mut sum: u64 = HEADER[0] as u64 +% MAGIC as u64;
    for i in 0..sub.len {
        if sub[i] == b'r' {
            continue;
        }
        if sub[i] == b'd' {
            break;
        }
        sum = sum +% sub[i] as u64;
    }
    return sum;
}
"#;
        let mir = compile_to_mir(src).expect("compile v03 core");
        assert!(mir.rodata.len() >= 2);
        let mut heap = EvalHeap::default();
        let r = eval_fn(&mir, "scan_demo", &[], &mut heap).unwrap();
        // 0x7f (127) + b'R' (82) + b'w' (119) + b'o' (111) + b'l' (108) = 547
        assert_eq!(r, Val::Int(127 + 82 + 119 + 111 + 108));
    }

    #[test]
    fn v03_sroa_struct_inout_payload_enum_and_monomorphized_generics() {
        let src = r#"
module v03_types;

struct Pair<T> { a: T, b: T }

enum Tok {
    Ident(u32, u32),
    Int(u64),
    Eof,
}

fn swap_pair<T>(p: inout Pair<T>) -> void effect(pure) {
    let tmp: T = p.a;
    p.a = p.b;
    p.b = tmp;
}

fn make_pair<T>(x: T, y: T) -> Pair<T> effect(pure) {
    return Pair::<T> { a: x, b: y };
}

fn score_tok(t: Tok) -> u64 effect(pure) {
    let mut out: u64 = 0u64;
    match t {
        Tok::Ident(start, len) => { out = (start as u64) *% 100u64 +% (len as u64); }
        Tok::Int(v) => { out = v; }
        Tok::Eof => { out = 999u64; }
    }
    return out;
}

fn run_all() -> u64 effect(pure) {
    let mut p: Pair<u64> = make_pair::<u64>(10u64, 42u64);
    swap_pair::<u64>(p);
    let t1: Tok = Tok::Ident(3u32, 7u32);
    let t2: Tok = Tok::Int(p.a);
    let t3: Tok = Tok::Eof;
    return score_tok(t1) +% score_tok(t2) +% score_tok(t3) +% p.b;
}
"#;
        let mir = compile_to_mir(src).expect("compile v03 generics + payload enum + inout struct");
        let mut heap = EvalHeap::default();
        let r = eval_fn(&mir, "run_all", &[], &mut heap).unwrap();
        // 307 + 42 + 999 + 10 = 1358
        assert_eq!(r, Val::Int(1358));

        // Reject extern "C" with struct, payload enum, table, and generic
        let bad_ext = r#"
module bad_ext;
struct P { x: u64 }
enum E { A(u64), B }
extern "C" fn f1(p: P) -> u64 effect(io);
extern "C" fn f2(e: E) -> u64 effect(io);
extern "C" fn f3(t: Table<P>) -> u64 effect(io);
extern "C" fn f4<T>(x: T) -> T effect(io);
"#;
        let errs = compile_to_mir(bad_ext).unwrap_err();
        let count = errs.iter().filter(|d| d.code == "E_EXTERN_ABI_UNSUPPORTED").count();
        assert!(count >= 4, "expected >=4 E_EXTERN_ABI_UNSUPPORTED, got {:?}", errs);
    }

    #[test]
    fn v03_multifile_diamond_import_cycle_and_source_map_carets() {
        use std::collections::BTreeMap;
        let mut files = BTreeMap::new();
        files.insert("base.rsn".into(), "module base;\nconst K: u64 = 7u64;\nfn base_add(x: u64) -> u64 effect(pure) { return x +% K; }\ntheorem base_thm : (1 + 2) == 3 := by refl;\n".into());
        files.insert("left.rsn".into(), "module left;\nimport ./base;\nfn left_fn(x: u64) -> u64 effect(pure) { return base::base_add(x) +% 1u64; }\n".into());
        files.insert("right.rsn".into(), "module right;\nimport ./base;\nfn right_fn(x: u64) -> u64 effect(pure) { return base::base_add(x) +% 2u64; }\n".into());
        files.insert("main.rsn".into(), "module main;\nimport ./left;\nimport ./right;\nfn main() -> u64 effect(pure) { return left::left_fn(10u64) +% right::right_fn(10u64); }\n".into());

        let loaded = load_program_virtual("main.rsn", &files).expect("diamond import");
        let mir = lower_module(&loaded.ast).expect("lower diamond");
        assert_eq!(mir.theorems.len(), 1, "diamond theorem must be deduplicated");
        let mut heap = EvalHeap::default();
        assert_eq!(eval_fn(&mir, "main", &[], &mut heap).unwrap(), Val::Int(18 + 19));

        // Cycle test -> E_IMPORT_CYCLE + caret formatting with file_id!
        let mut cyc = BTreeMap::new();
        cyc.insert("a.rsn".into(), "module a;\nimport ./b;\nfn fa() -> u64 effect(pure) { return 0u64; }\n".into());
        cyc.insert("b.rsn".into(), "module b;\nimport ./a;\nfn fb() -> u64 effect(pure) { return 0u64; }\n".into());
        let (errs, sm) = load_program_virtual("a.rsn", &cyc).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "E_IMPORT_CYCLE"), "got {:?}", errs);
        let rendered = errs[0].format_with_source(&sm);
        assert!(rendered.contains("b.rsn:2:1") && rendered.contains("^"), "caret format:\n{}", rendered);
    }

    #[test]
    fn v03_os_syscalls_and_embedded_nul_rejection_in_ref_eval() {
        let src = r#"
module os_test;
fn run_io(out: inout MutSlice<u8>) -> i64 effect(io) requires(out.len >= 32) {
    let n_args: u64 = os::arg_count();
    let w: i64 = os::write_file("hello.txt", "raisin-v03");
    let bad: i64 = os::read_file(b"bad\0path", out);
    let r: i64 = os::read_file("hello.txt", out);
    let _sw: i64 = os::stdout_write(out[0..10]);
    return (n_args as i64) +% w +% r +% bad;
}
"#;
        let mir = compile_to_mir(src).expect("compile os_test");
        let mut heap = EvalHeap::default();
        heap.os.args.push(b"prog".to_vec());
        heap.os.args.push(b"input.rsn".to_vec());
        let buf = heap.alloc_slice(PrimType::U8, 32);
        let res = eval_fn(&mir, "run_io", &[buf], &mut heap).unwrap();
        // 2 + 10 + 10 + (-22) = 0
        assert_eq!(res, Val::Int(0));
        assert_eq!(heap.os.stdout, b"raisin-v03");
    }

    #[test]
    fn v04_issues_1_2_4_5_and_impl_generic_enum_loop_or_patterns() {
        // Issue #4: cross-module const, fn, struct & enum hygiene (local-first shadowing, zero collision)
        let mut files = std::collections::BTreeMap::new();
        files.insert(
            "a.rsn".into(),
            "module a;\nconst COLS: u64 = 10u64;\nstruct Boxed { v: u64 }\nfn get() -> u64 effect(pure) { let b: Boxed = Boxed { v: COLS }; return b.v; }\n".into(),
        );
        files.insert(
            "b.rsn".into(),
            "module b;\nimport ./a;\nconst COLS: u64 = 20u64;\nstruct Boxed { v: u64, w: u64 }\nfn get() -> u64 effect(pure) { let b: Boxed = Boxed { v: COLS, w: a::COLS }; return b.v +% b.w +% a::get(); }\n".into(),
        );
        let loaded = load_program_virtual("b.rsn", &files).expect("hygienic module merge");
        let mir = lower_module(&loaded.ast).expect("lower hygienic modules");
        let mut heap = EvalHeap::default();
        assert_eq!(eval_fn(&mir, "get", &[], &mut heap).unwrap(), Val::Int(20 + 10 + 10));

        // Issue #2 + impl + generic enum + loop + `|` or-patterns
        let src = r#"
module v04_all;
enum Opt<T> { Some(T), None }
impl<T> Opt<T> {
    fn or_else(self, def: T) -> T effect(pure) {
        match self {
            Opt::Some(v) => { return v; }
            Opt::None => { return def; }
        }
        return def;
    }
}
struct Counter { n: u64 }
impl Counter {
    fn new(v: u64) -> Counter effect(pure) { return Counter { n: v }; }
    fn step(inout self, d: u64) -> void effect(pure) { self.n = self.n +% d; }
}
fn inc(x: inout u64) -> void effect(pure) { x = x +% 1u64; }
fn run() -> u64 effect(io) {
    let mut c: Counter = Counter::new(5u64);
    c.step(3u64);
    inc(c.n);
    let mut x: u64 = 0u64;
    loop {
        inc(x);
        match x {
            1u64 | 2u64 => { continue; }
            3u64 => { break; }
            _ => { break; }
        }
    }
    let o: Opt<u64> = Opt::<u64>::Some(c.n +% x);
    let t0: u64 = os::monotonic_ms();
    let _s: i64 = os::sleep_ms(10u64);
    let t1: u64 = os::monotonic_ms();
    arena a(1024u64) {
        let mut buf: MutSlice<u8> = a.alloc_slice::<u8>(8u64);
        let n: i64 = os::stdin_read_timeout(5u64, buf);
        let _r: i64 = os::stdin_raw(true);
        let _r2: i64 = os::stdin_raw(false);
        return o.or_else(0u64) +% (t1 -% t0) +% (n as u64);
    }
}
"#;
        let mir2 = compile_to_mir(src).expect("compile v04_all");
        let mut h2 = EvalHeap::default();
        h2.os.stdin_buf = b"xy".to_vec();
        let res = eval_fn(&mir2, "run", &[], &mut h2).unwrap();
        // c.n = 5 + 3 + 1 = 9; x = 3; o = 12; sleep = 10ms; stdin read = 2 bytes => 24
        assert_eq!(res, Val::Int(24));

        // Issue #2 negative checks: immutable, rvalue, duplicate alias, extern inout scalar
        assert!(compile_to_mir("module m; fn f(x: inout u64) -> void effect(pure) { x = 1u64; } fn g() -> void effect(pure) { let v: u64 = 0u64; f(v); }").unwrap_err().iter().any(|d| d.code == "E_IMMUT_ASSIGN"));
        assert!(compile_to_mir("module m; fn f(x: inout u64) -> void effect(pure) { x = 1u64; } fn g() -> void effect(pure) { f(7u64); }").unwrap_err().iter().any(|d| d.code == "E_INOUT_NOT_LVALUE"));
        assert!(compile_to_mir("module m; fn f(a: inout u64, b: inout u64) -> void effect(pure) { a = b; } fn g() -> void effect(pure) { let mut v: u64 = 0u64; f(v, v); }").unwrap_err().iter().any(|d| d.code == "E_ALIAS_DUPLICATE_INOUT"));
        assert!(compile_to_mir("module m; extern \"C\" fn f(a: inout u64) -> void effect(io);").unwrap_err().iter().any(|d| d.code == "E_EXTERN_ABI_UNSUPPORTED"));

        // Issue #5: resolve_stdlib_dir rejects missing explicit override cleanly
        assert!(resolve_stdlib_dir(None, Some(std::path::Path::new("/nonexistent/raisin/stdlib/dir"))).is_err());
    }

    #[test]
    fn v05_byte_mem_rot_and_virtual_udp_fork_refeval() {
        // 1. Positive ByteLoadLe/ByteStoreLe + BitRot + wrap-safe OOB traps
        let src = r#"
module v05_core;
fn roundtrip() -> u64 effect(pure) {
    arena a(1024u64) {
        let mut b: MutSlice<u8> = a.alloc_slice::<u8>(20u64);
        mem::store_u16_le(b, 1u64, 0xBEEFu32);
        mem::store_u32_le(b, 3u64, 0x12345678u32);
        mem::store_u64_le(b, 7u64, 0x0123456789ABCDEFu64);
        let x16: u32 = mem::load_u16_le(b, 1u64);
        let x32: u32 = mem::load_u32_le(b, 3u64);
        let x64: u64 = mem::load_u64_le(b, 7u64);
        let r32: u32 = bit::rotr32(bit::rotl32(x32, 13u32), 13u32);
        let r64: u64 = bit::rotr64(bit::rotl64(x64, 67u64), 3u64);
        if x16 != 0xBEEFu32 || r32 != x32 || r64 != x64 { return 1u64; }
    }
    return 0u64;
}
fn oob_wrap() -> u32 effect(pure) {
    arena a(256u64) {
        let b: MutSlice<u8> = a.alloc_slice::<u8>(16u64);
        return mem::load_u32_le(b, 0xFFFFFFFFFFFFFFFEu64);
    }
}
"#;
        let mir = compile_to_mir(src).expect("compile v05_core");
        let mut heap = EvalHeap::default();
        assert_eq!(eval_fn(&mir, "roundtrip", &[], &mut heap).unwrap(), Val::Int(0));
        assert!(eval_fn(&mir, "oob_wrap", &[], &mut heap).is_err(), "wrap-around off+width MUST trap in RefEval");

        // 2. Reject immutable Slice<u8>/Slice<u64> writes with E_IMMUT_SLICE
        for bad in [
            "module m; fn f(b: Slice<u8>) -> void effect(pure) { mem::store_u16_le(b, 0u64, 1u32); }",
            "module m; fn f(b: Slice<u8>) -> void effect(pure) { mem::store_u32_le(b, 0u64, 1u32); }",
            "module m; fn f(b: Slice<u8>) -> void effect(pure) { mem::store_u64_le(b, 0u64, 1u64); }",
            "module m; fn f(fd: i64, b: Slice<u8>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, b, p); }",
            "module m; fn f(fd: i64, b: MutSlice<u8>, p: Slice<u64>) -> i64 effect(io) { return os::udp_recvfrom(fd, b, p); }",
            "module m; fn f(fd: i64, b: Slice<u8>, l: MutSlice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 1u64); }",
            "module m; fn f(fd: i64, b: MutSlice<u8>, l: Slice<u64>, p: MutSlice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 1u64); }",
            "module m; fn f(fd: i64, b: MutSlice<u8>, l: MutSlice<u64>, p: Slice<u64>) -> i64 effect(io) { return os::udp_recvmmsg(fd, b, 64u64, l, p, 1u64); }",
        ] {
            let errs = compile_to_mir(bad).expect_err(&format!("expected E_IMMUT_SLICE for: {}", bad));
            assert!(errs.iter().any(|d| d.code == "E_IMMUT_SLICE"), "got {:?}", errs);
        }

        // 3. Virtual UDP loopback, fail-closed sendmmsg/recvmmsg, monotonic_ns, fork/waitpid
        let net_src = r#"
module v05_net_sim;
fn run() -> u64 effect(io) {
    let t0: u64 = os::monotonic_ns();
    let t1: u64 = os::monotonic_ns();
    if t0 == 0u64 || (t1 -% t0) != 1000u64 { return 1u64; }
    let sfd: i64 = os::udp_bind(0x7F000001u32, 0u32, 65536u32, false);
    let cfd: i64 = os::udp_bind(0x7F000001u32, 0u32, 65536u32, false);
    let port: i64 = os::udp_local_port(sfd);
    let peer: u64 = (0x7F000001u64 << 32u64) | ((port as u64) & 0xFFFFu64);
    arena a(4096u64) {
        let mut tx: MutSlice<u8> = a.alloc_slice::<u8>(256u64);
        let mut rx: MutSlice<u8> = a.alloc_slice::<u8>(256u64);
        let mut tl: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        let mut tp: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        let mut rl: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        let mut rp: MutSlice<u64> = a.alloc_slice::<u64>(2u64);
        mem::store_u32_le(tx, 0u64, 0xAABBCCDDu32);
        mem::store_u32_le(tx, 64u64, 0x11223344u32);
        tl[0u64] = 4u64; tl[1u64] = 4u64;
        tp[0u64] = peer; tp[1u64] = peer;
        if os::udp_sendmmsg(cfd, tx, 64u64, tl, tp, 2u64) != 2i64 { return 2u64; }
        if os::udp_recvmmsg(sfd, rx, 64u64, rl, rp, 2u64) != 2i64 { return 3u64; }
        if mem::load_u32_le(rx, 0u64) != 0xAABBCCDDu32 || mem::load_u32_le(rx, 64u64) != 0x11223344u32 { return 4u64; }
        if os::udp_sendmmsg(cfd, tx, 64u64, tl, tp, 65u64) != -22i64 { return 5u64; }
    }
    if os::fd_close(sfd) != 0i64 || os::fd_close(cfd) != 0i64 { return 6u64; }
    let pid: i64 = os::fork();
    if pid != 10001i64 || os::waitpid(pid) != 0i64 || os::waitpid(pid) != -10i64 { return 7u64; }
    return 0u64;
}
"#;
        let nmir = compile_to_mir(net_src).expect("compile v05_net_sim");
        let mut nheap = EvalHeap::default();
        assert_eq!(eval_fn(&nmir, "run", &[], &mut nheap).unwrap(), Val::Int(0));
    }

    #[test]
    fn v09_strict_const_short_circuit_must_use_lit_infer_parse_recovery_and_deep_refeval() {
        // 1. #18 Strict const type & range checking (negatives + signed MIN positive)
        let bad_consts = [
            ("module c1; const X: u64 = b\"xy\"; fn f() -> u64 effect(pure) { return 0u64; }", "E_TYPE_MISMATCH"),
            ("module c2; const X: u64 = 1u8; fn f() -> u64 effect(pure) { return 0u64; }", "E_TYPE_MISMATCH"),
            ("module c3; const X: bool = 1u64; fn f() -> u64 effect(pure) { return 0u64; }", "E_TYPE_MISMATCH"),
            ("module c4; const X: Slice<u64> = b\"\\x07\"; fn f() -> u64 effect(pure) { return 0u64; }", "E_TYPE_MISMATCH"),
            ("module c5; const X: u8 = 300; fn f() -> u64 effect(pure) { return 0u64; }", "E_LIT_OVERFLOW"),
            ("module c6; const X: u64 = 1u64 + 2u8; fn f() -> u64 effect(pure) { return 0u64; }", "E_TYPE_MISMATCH"),
        ];
        for (src, exp) in bad_consts {
            let errs = compile_to_mir(src).expect_err(src);
            assert!(errs.iter().any(|d| d.code == exp), "expected {} for `{}`, got {:?}", exp, src, errs);
        }
        let ok_const = r#"
module c_ok;
const MIN32: i32 = -2147483648i32;
const MIN64: i64 = -9223372036854775808i64;
const BYTES: Slice<u8> = b"ok";
const SUM: u64 = 10 + 20u64;
fn f() -> u64 effect(pure) {
    if MIN32 < 0i32 && MIN64 < 0i64 && SUM == 30 && 2 == BYTES.len { return 0u64; }
    return 1u64;
}
"#;
        let cmir = compile_to_mir(ok_const).expect("signed MIN & bidirectional lit infer const");
        let mut h = EvalHeap::default();
        assert_eq!(eval_fn(&cmir, "f", &[], &mut h).unwrap(), Val::Int(0));

        // 2. #14 Short-circuit && / || (side-effect probe + OOB avoidance in value & cond contexts)
        let sc_src = r#"
module sc;
fn bump(n: inout u64, ret: bool) -> bool effect(pure) {
    n = n +% 1u64;
    return ret;
}
@verify(checked)
fn test_sc() -> u64 effect(pure) {
    let mut hits: u64 = 0;
    if false && bump(hits, true) { return 1; }
    if hits != 0 { return 2; }
    if true || bump(hits, false) {
        if hits != 0 { return 3; }
    }
    let v1: bool = false && bump(hits, true);
    let v2: bool = true || bump(hits, false);
    if v1 || !v2 || hits != 0 { return 4; }
    arena a(64u64) {
        let mut s: MutSlice<u8> = a.alloc_slice::<u8>(4u64);
        s[0] = 9u8;
        let i: u64 = 4;
        if i < s.len && s[i] == 9u8 { return 5; }
        if i >= s.len || s[i] == 9u8 {
            return 0;
        }
    }
    return 6;
}
"#;
        let scmir = compile_to_mir(sc_src).expect("compile short-circuit");
        let mut sh = EvalHeap::default();
        assert_eq!(eval_fn(&scmir, "test_sc", &[], &mut sh).unwrap(), Val::Int(0));

        // 3. #17 Iterative heap-frame RefEval deep recursion (500 frames >> old 64 limit!) + configurable cap
        let rec_src = r#"
module rec;
fn sum_down(n: u64) -> u64 effect(pure) {
    if n == 0 { return 0; }
    return n +% sum_down(n -% 1);
}
"#;
        let rmir = compile_to_mir(rec_src).expect("compile deep recursion");
        let mut rh = EvalHeap::default();
        assert_eq!(eval_fn(&rmir, "sum_down", &[Val::Int(500)], &mut rh).unwrap(), Val::Int(125250));
        let capped = eval_fn_with_config(
            &rmir,
            "sum_down",
            &[Val::Int(50)],
            &mut rh,
            EvalConfig { max_recursion_depth: 10, max_steps: 100_000 },
        );
        assert!(capped.unwrap_err().contains("recursion limit"));

        // 4. #15 Parser `;` recovery emits ONLY 1 `E_PARSE_EXPR` on `let x: u64 = ;`
        let bad_p = "module p;\nfn main() -> u64 effect(pure) {\n    let x: u64 = ;\n    return 0u64;\n}\n";
        let perrs = compile_to_mir(bad_p).expect_err("parse err");
        assert_eq!(perrs.len(), 1, "expected exactly 1 parse diagnostic, got {:?}", perrs);
        assert_eq!(perrs[0].code, "E_PARSE_EXPR");

        // 5. #8 `@must_use` rejects discarded Call and MethodCall, accepts `let _ = ...`
        let mu_bad = r#"
module mu;
struct Boxed { v: u64 }
impl Boxed {
    @must_use
    fn check(self) -> bool effect(pure) { return self.v > 0; }
}
@must_use
fn ping() -> u64 effect(pure) { return 1; }
fn caller() -> u64 effect(pure) {
    ping();
    let b: Boxed = Boxed { v: 1 };
    b.check();
    return 0;
}
"#;
        let mu_errs = compile_to_mir(mu_bad).expect_err("must_use err");
        assert_eq!(mu_errs.iter().filter(|d| d.code == "E_UNUSED_MUST_USE").count(), 2);
        let mu_ok = mu_bad.replace("ping();", "let _ = ping();").replace("b.check();", "let _ = b.check();");
        compile_to_mir(&mu_ok).expect("let _ = acknowledges @must_use");
    }
}
