// SPDX-License-Identifier: Apache-2.0
//! Raisin Ring-0 Compiler Core: Zero-copy Lexer, Arena FlatAST Parser,
//! Auto-SoA FlatSSA-MIR Lowering, and Bit-Exact RefEval Interpreter.

pub mod ast;
pub mod diag;
pub mod lexer;
pub mod mir;
pub mod parser;
pub mod ref_eval;

pub use ast::{AstArena, BinOp, EffectKind, UnaryOp, VerifyMode};
pub use diag::{Diagnostic, Span};
pub use lexer::{lex, Token, TokenKind};
pub use mir::{
    lower_module, AlignProof, AliasClass, BlockId, BoundsProof, ContractExpr, MirBlock, MirFn,
    MirInst, MirModule, MirParam, MirTerm, MirType, PrimType, Provenance, RegionId, SimdOp,
    SimdType, SoaLayout, VReg, MAX_CANONICAL_LEN,
};
pub use parser::parse;
pub use ref_eval::{crc32c_sw_u64, crc32c_sw_u8, eval_fn, EvalHeap, Val};

pub fn compile_to_mir(src: &str) -> Result<MirModule, Vec<Diagnostic>> {
    let tokens = lex(src)?;
    let ast = parse(src, &tokens)?;
    lower_module(&ast)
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
}
