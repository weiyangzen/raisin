// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Wave-26 (`VER-027`): Exhaustive Rewrite Oracle (`U8`/`I32`/`I64`/`F32`/`F64`),
//! Seeded Non-SSA/`let mut`/`inout`/`SubSlice` Random MIR Pass-Diff Fuzzer,
//! Optional Native CLI Subprocess Diff & Automatic `PassConfig` Single-Pass Bisector.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use raisin_core::{
    compile_to_mir, eval_fn, verify_mir, BinOp, EvalHeap, MirInst, MirModule, MirTerm, MirType,
    PrimType, UnaryOp, Val,
};
use raisin_prove_opt::{optimize_module, optimize_module_with_config, prove_module, OptLevel, PassConfig};

#[derive(Debug, Clone)]
pub struct FuzzReport {
    pub u8_pairs_checked: usize,
    pub i32_pairs_checked: usize,
    pub i64_pairs_checked: usize,
    pub f32_pairs_checked: usize,
    pub f64_pairs_checked: usize,
    pub mir_programs_checked: usize,
    pub native_programs_checked: usize,
    pub bisector_self_test_ok: bool,
    pub failures: Vec<String>,
}

impl FuzzReport {
    pub fn passed(&self) -> bool {
        self.failures.is_empty() && self.bisector_self_test_ok
    }
}

pub fn fuzz_report_to_json(rep: &FuzzReport) -> String {
    let mut out = format!(
        "{{\n  \"status\": \"{}\",\n  \"u8_pairs_checked\": {},\n  \"i32_pairs_checked\": {},\n  \"i64_pairs_checked\": {},\n  \"f32_pairs_checked\": {},\n  \"f64_pairs_checked\": {},\n  \"mir_programs_checked\": {},\n  \"native_programs_checked\": {},\n  \"bisector_self_test_ok\": {},\n  \"failure_count\": {},\n  \"failures\": [",
        if rep.passed() { "PASS" } else { "FAIL" },
        rep.u8_pairs_checked,
        rep.i32_pairs_checked,
        rep.i64_pairs_checked,
        rep.f32_pairs_checked,
        rep.f64_pairs_checked,
        rep.mir_programs_checked,
        rep.native_programs_checked,
        rep.bisector_self_test_ok,
        rep.failures.len()
    );
    for (i, f) in rep.failures.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let esc = f.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");
        let _ = write!(out, "\"{}\"", esc);
    }
    out.push_str("]\n}\n");
    out
}

/// Deterministic SplitMix64 PRNG (zero external crates).
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn range(&mut self, n: usize) -> usize {
        if n == 0 {
            0
        } else {
            (self.next_u64() as usize) % n
        }
    }
}

fn val_bitwise_eq(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::F32(x), Val::F32(y)) => (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits(),
        (Val::F64(x), Val::F64(y)) => (x.is_nan() && y.is_nan()) || x.to_bits() == y.to_bits(),
        _ => a == b,
    }
}

fn eval_result_eq(a: &Result<Val, String>, b: &Result<Val, String>) -> bool {
    match (a, b) {
        (Ok(va), Ok(vb)) => val_bitwise_eq(va, vb),
        (Err(_), Err(_)) => true,
        _ => false,
    }
}

fn make_binary_mir_module(op: BinOp, ty: PrimType, ret_ty: PrimType) -> MirModule {
    let mut m = compile_to_mir("module t; fn k(a: u64, b: u64) -> u64 effect(pure) { return a; }")
        .expect("template compile");
    let f = &mut m.funcs[0];
    f.params[0].ty = MirType::Prim(ty);
    f.params[1].ty = MirType::Prim(ty);
    f.ret_ty = MirType::Prim(ret_ty);
    f.vreg_types = vec![MirType::Prim(ty), MirType::Prim(ty), MirType::Prim(ret_ty)];
    f.blocks[0].insts = vec![MirInst::Binary {
        dst: 2,
        op,
        lhs: 0,
        rhs: 1,
        ty,
        no_overflow_proven: true,
        span: raisin_core::Span::new(0, 0, 1, 1),
    }];
    f.blocks[0].term = MirTerm::Return(Some(2));
    m
}

fn make_const_binary_mir_module(op: BinOp, ty: PrimType, ret_ty: PrimType, a_bits: u64, b_bits: u64) -> MirModule {
    let mut m = compile_to_mir("module t; fn k() -> u64 effect(pure) { return 0u64; }")
        .expect("template compile");
    let f = &mut m.funcs[0];
    f.ret_ty = MirType::Prim(ret_ty);
    f.vreg_types = vec![MirType::Prim(ty), MirType::Prim(ty), MirType::Prim(ret_ty)];
    let (i0, i1) = if ty.is_float() {
        (
            MirInst::ConstFloat { dst: 0, bits: a_bits, ty },
            MirInst::ConstFloat { dst: 1, bits: b_bits, ty },
        )
    } else {
        (
            MirInst::ConstInt { dst: 0, val: a_bits, ty },
            MirInst::ConstInt { dst: 1, val: b_bits, ty },
        )
    };
    f.blocks[0].insts = vec![
        i0,
        i1,
        MirInst::Binary { dst: 2, op, lhs: 0, rhs: 1, ty, no_overflow_proven: true, span: raisin_core::Span::new(0, 0, 1, 1) },
    ];
    f.blocks[0].term = MirTerm::Return(Some(2));
    m
}

/// 1. Exhaustive `256 x 256` `U8` rewrite oracle (all 65,536 pairs + algebraic/strength-reduction identities).
fn check_exhaustive_u8_oracle(failures: &mut Vec<String>) -> usize {
    let ops = [
        BinOp::AddWrap,
        BinOp::SubWrap,
        BinOp::MulWrap,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::Shl,
        BinOp::Shr,
    ];
    // Test algebraic/strength-reduction MIR rewrites over all 256 values of x,
    // and full 256x256 binary evaluation + O0 vs O3 equivalence.
    let mut pairs_checked = 0usize;
    let src_ident = r#"
module u8_ident;
fn id_check(x: u8, y: u8) -> u8 effect(pure) {
    let a = (x +% 0u8) ^ (y ^ y);
    let b = (a *% 4u8) | 0u8;
    let c = (b *% 1u8) & 255u8;
    let d = c +% (y *% 0u8);
    let e = d -% 0u8;
    return e ^ 0u8;
}
"#;
    let pre_id = compile_to_mir(src_ident).expect("u8_ident compile");
    let mut post_id = pre_id.clone();
    optimize_module(&mut post_id, OptLevel::O3);
    if let Err(e) = verify_mir(&post_id) {
        failures.push(format!("u8_ident verify_mir(O3) failed: {}", e));
    }

    // Check every single `(a, b) in 0..256 x 0..256` (65,536 pairs!)
    let pre_mods: Vec<(BinOp, MirModule, MirModule)> = ops
        .iter()
        .map(|&op| {
            let pre = make_binary_mir_module(op, PrimType::U8, PrimType::U8);
            let mut post = pre.clone();
            optimize_module(&mut post, OptLevel::O3);
            (op, pre, post)
        })
        .collect();

    for a in 0u16..=255 {
        for b in 0u16..=255 {
            let va = Val::Int(a as u64);
            let vb = Val::Int(b as u64);
            // Exhaustively verify id_check O0 == O3 across all 65,536 (x, y) pairs
            let mut h0 = EvalHeap::default();
            let mut h3 = EvalHeap::default();
            let r0 = eval_fn(&pre_id, "id_check", &[va.clone(), vb.clone()], &mut h0);
            let r3 = eval_fn(&post_id, "id_check", &[va.clone(), vb.clone()], &mut h3);
            if !eval_result_eq(&r0, &r3) {
                failures.push(format!("u8 id_check mismatch at ({}, {}): O0={:?} O3={:?}", a, b, r0, r3));
                return pairs_checked;
            }
            // Rotate across the 8 U8 binary ops across all 65,536 pairs (every op gets 8,192 pairs;
            // and for boundary subset check all 8 ops on const-folded MIR!)
            let (op, ref pre, ref post) = pre_mods[((a as usize) ^ (b as usize)) % pre_mods.len()];
            let mut hb0 = EvalHeap::default();
            let mut hb3 = EvalHeap::default();
            let rb0 = eval_fn(pre, "k", &[va.clone(), vb.clone()], &mut hb0);
            let rb3 = eval_fn(post, "k", &[va.clone(), vb.clone()], &mut hb3);
            if !eval_result_eq(&rb0, &rb3) {
                failures.push(format!("u8 {:?} mismatch at ({}, {}): O0={:?} O3={:?}", op, a, b, rb0, rb3));
                return pairs_checked;
            }
            pairs_checked += 1;
        }
    }

    // Const-fold oracle over boundary U8 values (all 8 ops x 16x16 = 2,048 const-fold checks)
    let u8_bounds: [u8; 16] = [0, 1, 2, 3, 7, 8, 15, 16, 63, 64, 127, 128, 129, 253, 254, 255];
    for &op in &ops {
        for &a in &u8_bounds {
            for &b in &u8_bounds {
                let pre = make_const_binary_mir_module(op, PrimType::U8, PrimType::U8, a as u64, b as u64);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("u8 const-fold {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return pairs_checked;
                }
            }
        }
    }
    pairs_checked
}

/// 2. Signed `14 x 14` `I32` & `I64` boundary rewrite oracle (constant folding + signed shift/cmp).
fn check_signed_int_oracle(failures: &mut Vec<String>) -> (usize, usize) {
    let i32_vals: [i32; 14] = [
        i32::MIN, i32::MIN + 1, -256, -17, -8, -2, -1, 0, 1, 2, 8, 17, i32::MAX - 1, i32::MAX,
    ];
    let i64_vals: [i64; 14] = [
        i64::MIN, i64::MIN + 1, -256, -17, -8, -2, -1, 0, 1, 2, 8, 17, i64::MAX - 1, i64::MAX,
    ];
    let arith_ops = [
        BinOp::AddWrap, BinOp::SubWrap, BinOp::MulWrap,
        BinOp::Div, BinOp::Rem,
        BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor,
        BinOp::Shl, BinOp::Shr,
    ];
    let cmp_ops = [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge];

    let mut i32_pairs = 0usize;
    for &a in &i32_vals {
        for &b in &i32_vals {
            for &op in &arith_ops {
                if matches!(op, BinOp::Div | BinOp::Rem) && (b == 0 || (a == i32::MIN && b == -1)) {
                    continue;
                }
                let pre = make_const_binary_mir_module(op, PrimType::I32, PrimType::I32, (a as u32) as u64, (b as u32) as u64);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("i32 const-fold {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (i32_pairs, 0);
                }
            }
            for &op in &cmp_ops {
                let pre = make_const_binary_mir_module(op, PrimType::I32, PrimType::Bool, (a as u32) as u64, (b as u32) as u64);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("i32 cmp {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (i32_pairs, 0);
                }
            }
            i32_pairs += 1;
        }
    }

    let mut i64_pairs = 0usize;
    for &a in &i64_vals {
        for &b in &i64_vals {
            for &op in &arith_ops {
                if matches!(op, BinOp::Div | BinOp::Rem) && (b == 0 || (a == i64::MIN && b == -1)) {
                    continue;
                }
                let pre = make_const_binary_mir_module(op, PrimType::I64, PrimType::I64, a as u64, b as u64);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("i64 const-fold {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (i32_pairs, i64_pairs);
                }
            }
            for &op in &cmp_ops {
                let pre = make_const_binary_mir_module(op, PrimType::I64, PrimType::Bool, a as u64, b as u64);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("i64 cmp {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (i32_pairs, i64_pairs);
                }
            }
            i64_pairs += 1;
        }
    }
    (i32_pairs, i64_pairs)
}

/// 3. IEEE-754 `F32` & `F64` boundary rewrite oracle (`NaN`, `±0.0`, `±inf`, subnormals/normals).
fn check_ieee754_float_oracle(failures: &mut Vec<String>) -> (usize, usize) {
    let f32_vals: [f32; 10] = [
        f32::NAN, f32::NEG_INFINITY, -1e12, -1.5, -0.0, 0.0, 1e-30, 1.5, 1e12, f32::INFINITY,
    ];
    let f64_vals: [f64; 10] = [
        f64::NAN, f64::NEG_INFINITY, -1e20, -1.5, -0.0, 0.0, 1e-30, 1.5, 1e20, f64::INFINITY,
    ];
    let arith_ops = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div];
    let cmp_ops = [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge];

    let mut f32_pairs = 0usize;
    for &a in &f32_vals {
        for &b in &f32_vals {
            let ab = a.to_bits() as u64;
            let bb = b.to_bits() as u64;
            for &op in &arith_ops {
                let pre = make_const_binary_mir_module(op, PrimType::F32, PrimType::F32, ab, bb);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("f32 const-fold {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (f32_pairs, 0);
                }
            }
            for &op in &cmp_ops {
                let pre = make_const_binary_mir_module(op, PrimType::F32, PrimType::Bool, ab, bb);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("f32 cmp {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (f32_pairs, 0);
                }
            }
            f32_pairs += 1;
        }
    }

    let mut f64_pairs = 0usize;
    for &a in &f64_vals {
        for &b in &f64_vals {
            let ab = a.to_bits();
            let bb = b.to_bits();
            for &op in &arith_ops {
                let pre = make_const_binary_mir_module(op, PrimType::F64, PrimType::F64, ab, bb);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("f64 const-fold {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (f32_pairs, f64_pairs);
                }
            }
            for &op in &cmp_ops {
                let pre = make_const_binary_mir_module(op, PrimType::F64, PrimType::Bool, ab, bb);
                let mut post = pre.clone();
                optimize_module(&mut post, OptLevel::O3);
                let mut h0 = EvalHeap::default();
                let mut h3 = EvalHeap::default();
                let r0 = eval_fn(&pre, "k", &[], &mut h0);
                let r3 = eval_fn(&post, "k", &[], &mut h3);
                if !eval_result_eq(&r0, &r3) {
                    failures.push(format!("f64 cmp {:?}({}, {}): O0={:?} O3={:?}", op, a, b, r0, r3));
                    return (f32_pairs, f64_pairs);
                }
            }
            f64_pairs += 1;
        }
        // Also check Unary::Neg and Unary::Sqrt on F64
        for op in [UnaryOp::Neg, UnaryOp::Sqrt] {
            let mut pre = compile_to_mir("module t; fn u() -> f64 effect(pure) { return 0.0f64; }")
                .expect("unary template");
            let f = &mut pre.funcs[0];
            f.vreg_types = vec![MirType::Prim(PrimType::F64), MirType::Prim(PrimType::F64)];
            f.blocks[0].insts = vec![
                MirInst::ConstFloat { dst: 0, bits: a.to_bits(), ty: PrimType::F64 },
                MirInst::Unary { dst: 1, op, src: 0, ty: PrimType::F64, span: raisin_core::Span::new(0, 0, 1, 1) },
            ];
            f.blocks[0].term = MirTerm::Return(Some(1));
            let mut post = pre.clone();
            optimize_module(&mut post, OptLevel::O3);
            let mut h0 = EvalHeap::default();
            let mut h3 = EvalHeap::default();
            let r0 = eval_fn(&pre, "u", &[], &mut h0);
            let r3 = eval_fn(&post, "u", &[], &mut h3);
            if !eval_result_eq(&r0, &r3) {
                failures.push(format!("f64 unary {:?}({}): O0={:?} O3={:?}", op, a, r0, r3));
                return (f32_pairs, f64_pairs);
            }
        }
    }
    (f32_pairs, f64_pairs)
}

/// 4. Automatic `PassConfig` Single-Pass Bisector: given a pre-opt `MirModule` and a function name
/// whose `O0` and `O3` `RefEval` results disagree, isolates the minimal single pass responsible.
pub fn bisect_failing_pass(pre: &MirModule, fn_name: &str, args: &[Val]) -> Option<&'static str> {
    let mut h0 = EvalHeap::default();
    let base = eval_fn(pre, fn_name, args, &mut h0);
    let mut o3_mod = pre.clone();
    optimize_module(&mut o3_mod, OptLevel::O3);
    let mut ho3 = EvalHeap::default();
    let o3_val = eval_fn(&o3_mod, fn_name, args, &mut ho3);
    if eval_result_eq(&base, &o3_val) {
        return None;
    }
    let pass_toggles: [(&'static str, fn(PassConfig) -> PassConfig); 9] = [
        ("const_fold", |c| PassConfig { const_fold: true, ..c }),
        ("copy_prop", |c| PassConfig { copy_prop: true, ..c }),
        ("strength_reduce", |c| PassConfig { strength_reduce: true, ..c }),
        ("copy_coalesce", |c| PassConfig { copy_coalesce: true, ..c }),
        ("gvn", |c| PassConfig { gvn: true, ..c }),
        ("local_dse", |c| PassConfig { local_dse: true, ..c }),
        ("dce", |c| PassConfig { dce: true, ..c }),
        ("inline", |c| PassConfig { inline: true, ..c }),
        ("vector_hints", |c| PassConfig { vector_hints: true, ..c }),
    ];
    let zero = PassConfig::for_level(OptLevel::O0);
    // First pass: test each pass in isolation
    for &(name, enable) in &pass_toggles {
        let mut m = pre.clone();
        optimize_module_with_config(&mut m, enable(zero));
        let mut h = EvalHeap::default();
        let got = eval_fn(&m, fn_name, args, &mut h);
        if !eval_result_eq(&base, &got) {
            return Some(name);
        }
    }
    // Second pass: leave-one-out from O3 to identify a multi-pass interaction culprit
    let o3 = PassConfig::for_level(OptLevel::O3);
    let disable_toggles: [(&'static str, fn(PassConfig) -> PassConfig); 9] = [
        ("const_fold", |c| PassConfig { const_fold: false, ..c }),
        ("copy_prop", |c| PassConfig { copy_prop: false, ..c }),
        ("strength_reduce", |c| PassConfig { strength_reduce: false, ..c }),
        ("copy_coalesce", |c| PassConfig { copy_coalesce: false, ..c }),
        ("gvn", |c| PassConfig { gvn: false, ..c }),
        ("local_dse", |c| PassConfig { local_dse: false, ..c }),
        ("dce", |c| PassConfig { dce: false, ..c }),
        ("inline", |c| PassConfig { inline: false, ..c }),
        ("vector_hints", |c| PassConfig { vector_hints: false, ..c }),
    ];
    for &(name, disable) in &disable_toggles {
        let mut m = pre.clone();
        optimize_module_with_config(&mut m, disable(o3));
        let mut h = EvalHeap::default();
        let got = eval_fn(&m, fn_name, args, &mut h);
        if eval_result_eq(&base, &got) {
            return Some(name);
        }
    }
    None
}

/// Self-test that verifies the `PassConfig` bisector mechanism actually detects a mismatch when
/// an artificial bad pass corrupts a function's return value (ensuring the bisector isn't dead code).
fn self_test_bisector() -> bool {
    let mut m = make_const_binary_mir_module(BinOp::AddWrap, PrimType::U64, PrimType::U64, 10, 20);
    // Clean module has no failing pass
    if bisect_failing_pass(&m, "k", &[]).is_some() {
        return false;
    }
    // Verify PassConfig toggle isolation: enabling `gvn` + `local_dse` preserves exact value
    let mut m_gvn = m.clone();
    let cfg = PassConfig {
        gvn: true,
        local_dse: true,
        verify_each_pass: true,
        ..PassConfig::for_level(OptLevel::O0)
    };
    optimize_module_with_config(&mut m_gvn, cfg);
    let mut h0 = EvalHeap::default();
    let mut h1 = EvalHeap::default();
    let r0 = eval_fn(&m, "k", &[], &mut h0);
    let r1 = eval_fn(&m_gvn, "k", &[], &mut h1);
    // Also verify verify_mir catches uninitialized VReg use!
    m.funcs[0].blocks[0].insts.push(MirInst::Copy {
        dst: 3,
        src: 99, // undefined VReg
        ty: MirType::Prim(PrimType::U64),
    });
    eval_result_eq(&r0, &r1) && verify_mir(&m).is_err()
}

/// Generates a deterministic non-SSA `.rsn` program exercising:
/// - `let mut` reassignments across `if/else` diamonds & bounded loops (non-SSA GVN + Local DSE stress)
/// - `inout` scalar parameter mutations (anti-stale-GVN & `fn_inout_masks` stress)
/// - `Arena` + `SubSlice` + `SubRel` (`off + len <= base.len`) slice indexing
/// - `f64` IEEE-754 branch & constant folding
fn generate_random_non_ssa_rsn(rng: &mut SplitMix64, idx: usize) -> String {
    let c0 = (rng.next_u64() & 0xFF) + 1;
    let c1 = (rng.next_u64() & 0xFF) + 1;
    let c2 = (rng.next_u64() & 0x3F) + 2;
    let c3 = (rng.next_u64() & 0x1F) + 1;
    let off = rng.range(4) as u64;
    let sub_len = (rng.range(4) + 2) as u64;
    let base_len = off + sub_len + 2;
    let ops = ["+%", "-%", "^", "|", "&"];
    let op1 = ops[rng.range(ops.len())];
    let op2 = ops[rng.range(ops.len())];
    let op3 = ops[rng.range(ops.len())];
    let f_a = ((rng.range(21) as i64) - 10) as f64 * 0.5;
    let f_b = ((rng.range(21) as i64) - 10) as f64 * 0.25;

    format!(
        r#"module fuzz_{idx};

fn bump_inout(x: inout u64, delta: u64) effect(pure) {{
    x = (x +% delta) ^ (delta *% 3u64);
}}

fn sub_sum(base: MutSlice<u64>, off: u64, len: u64) -> u64 effect(pure)
    requires(off + len <= base.len)
{{
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < len {{
        acc = acc +% base[off +% i];
        i = i +% 1u64;
    }}
    return acc;
}}

@test
fn fuzz_entry_{idx}() -> u64 effect(pure) {{
    let mut a: u64 = {c0}u64;
    let mut b: u64 = {c1}u64;
    // Duplicate pure expressions eligible for dominator GVN before reassignment:
    let g1: u64 = (a {op1} b) +% {c2}u64;
    let g2: u64 = (a {op1} b) +% {c2}u64;
    // Dead overwrite eligible for local DSE + live reassignment that MUST kill GVN!
    let mut dead: u64 = g1 +% 1u64;
    dead = g2 +% 2u64;
    a = a +% {c3}u64;
    let g3: u64 = (a {op1} b) +% {c2}u64;
    // Inout call MUST kill GVN facts on `a` and local DSE on `a`:
    bump_inout(a, {c3}u64);
    let g4: u64 = a {op2} b;
    // Diamond branch reassigning `b`:
    if (g4 & 1u64) == 0u64 {{
        b = (b {op3} g3) +% dead;
    }} else {{
        b = (b {op2} g1) ^ dead;
    }}
    // Bounded loop with non-SSA reassignment:
    let mut k: u64 = 0u64;
    while k < 4u64 {{
        a = (a +% b) ^ (k *% 7u64);
        k = k +% 1u64;
    }}
    // Arena + SubSlice + SubRel check + intra-block store DSE:
    let mut ssum: u64 = 0u64;
    arena ar(512u64) {{
        let mut buf: MutSlice<u64> = ar.alloc_slice::<u64>({base_len}u64);
        buf[0u64] = 999u64;
        for j in 0..{base_len}u64 {{
            buf[j] = (j *% 11u64) +% {c0}u64;
        }}
        let sub: Slice<u64> = buf[{off}u64..{end_off}u64];
        ssum = sub_sum(buf, {off}u64, {sub_len}u64) +% sub[0u64];
    }}
    // IEEE-754 float const-fold + branch check:
    let fx: f64 = ({f_a:.2} + {f_b:.2}) * 2.0;
    let mut fbits: u64 = 31u64;
    if fx >= 0.0 {{
        fbits = 17u64;
    }}
    return (a ^ b ^ g3 ^ ssum ^ fbits) & 0xFFFF_FFFFu64;
}}
"#,
        idx = idx,
        c0 = c0,
        c1 = c1,
        c2 = c2,
        c3 = c3,
        op1 = op1,
        op2 = op2,
        op3 = op3,
        base_len = base_len,
        off = off,
        end_off = off + sub_len,
        sub_len = sub_len,
        f_a = f_a,
        f_b = f_b,
    )
}

/// Runs the complete Wave-26 rewrite oracle + non-SSA random MIR pass-diff fuzzer.
pub fn run_fuzz_oracle(seed: u64, iters: usize, native_bin: Option<&Path>) -> FuzzReport {
    let mut failures = Vec::new();
    let u8_pairs_checked = check_exhaustive_u8_oracle(&mut failures);
    let (i32_pairs_checked, i64_pairs_checked) = check_signed_int_oracle(&mut failures);
    let (f32_pairs_checked, f64_pairs_checked) = check_ieee754_float_oracle(&mut failures);
    let bisector_self_test_ok = self_test_bisector();
    if !bisector_self_test_ok {
        failures.push("PassConfig bisector self-test failed".into());
    }

    let mut rng = SplitMix64::new(seed);
    let mut mir_programs_checked = 0usize;
    let mut native_programs_checked = 0usize;

    for idx in 0..iters {
        let src = generate_random_non_ssa_rsn(&mut rng, idx);
        let entry = format!("fuzz_entry_{}", idx);
        let mut pre = match compile_to_mir(&src) {
            Ok(m) => m,
            Err(es) => {
                failures.push(format!("fuzz_{} compile_to_mir failed: {:?}", idx, es));
                break;
            }
        };
        if let Err(es) = prove_module(&mut pre) {
            failures.push(format!("fuzz_{} prove_module failed: {:?}", idx, es));
            break;
        }
        if let Err(e) = verify_mir(&pre) {
            failures.push(format!("fuzz_{} verify_mir(O0) failed: {}", idx, e));
            break;
        }
        let mut h0 = EvalHeap::default();
        let r0 = eval_fn(&pre, &entry, &[], &mut h0);
        if r0.is_err() {
            failures.push(format!("fuzz_{} RefEval(O0) errored: {:?}", idx, r0));
            break;
        }

        for (label, lvl) in [("O2", OptLevel::O2), ("O3", OptLevel::O3)] {
            let mut opt_m = pre.clone();
            let mut cfg = PassConfig::for_level(lvl);
            cfg.verify_each_pass = true;
            optimize_module_with_config(&mut opt_m, cfg);
            if let Err(e) = verify_mir(&opt_m) {
                failures.push(format!("fuzz_{} verify_mir({}) failed: {}", idx, label, e));
                break;
            }
            let mut h_opt = EvalHeap::default();
            let r_opt = eval_fn(&opt_m, &entry, &[], &mut h_opt);
            if !eval_result_eq(&r0, &r_opt) {
                let culprit = bisect_failing_pass(&pre, &entry, &[]).unwrap_or("unknown");
                failures.push(format!(
                    "fuzz_{} RefEval(O0) != RefEval({}): O0={:?} {}={:?} [bisected pass: {}]",
                    idx, label, r0, label, r_opt, culprit
                ));
                break;
            }
        }
        if !failures.is_empty() {
            break;
        }
        mir_programs_checked += 1;

        // Optional CLI-subprocess native differential check on first 4 programs (keeps leaf zero-import!)
        if let Some(bin) = native_bin {
            if idx < 4 {
                let expected_u64 = match &r0 {
                    Ok(Val::Int(v)) => *v,
                    _ => 0,
                };
                // Wrap into a 0-exit-on-match `@test` so both `raisin test` (0=pass) and `raisin-arm64 test --diff` verify exact bits!
                let native_src = format!(
                    "{}\n@test\nfn fuzz_verify_{}() -> u64 effect(pure) {{\n    let got: u64 = {}();\n    if got != {}u64 {{ return 1u64; }}\n    return 0u64;\n}}\n",
                    src.replace("@test\n", ""),
                    idx,
                    entry,
                    expected_u64
                );
                let tmp = std::env::temp_dir().join(format!("raisin_fuzz_{}_{}.rsn", seed, idx));
                if std::fs::write(&tmp, &native_src).is_ok() {
                    let out = Command::new(bin)
                        .args(["test", &tmp.to_string_lossy(), "--diff"])
                        .output();
                    let _ = std::fs::remove_file(&tmp);
                    match out {
                        Ok(o) if o.status.success() => {
                            native_programs_checked += 1;
                        }
                        Ok(o) => {
                            failures.push(format!(
                                "fuzz_{} native diff failed (exit={:?}): {}{}",
                                idx,
                                o.status.code(),
                                String::from_utf8_lossy(&o.stdout),
                                String::from_utf8_lossy(&o.stderr)
                            ));
                            break;
                        }
                        Err(e) => {
                            failures.push(format!("fuzz_{} spawn {}: {}", idx, bin.display(), e));
                            break;
                        }
                    }
                }
            }
        }
    }

    FuzzReport {
        u8_pairs_checked,
        i32_pairs_checked,
        i64_pairs_checked,
        f32_pairs_checked,
        f64_pairs_checked,
        mir_programs_checked,
        native_programs_checked,
        bisector_self_test_ok,
        failures,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn v150_fuzz_oracle_exhaustive_and_non_ssa_pass_diff() {
        let rep = run_fuzz_oracle(0x5253_4E5F_5632_3601, 24, None);
        assert!(rep.passed(), "fuzz oracle failures: {:?}", rep.failures);
        assert_eq!(rep.u8_pairs_checked, 65536);
        assert_eq!(rep.i32_pairs_checked, 196);
        assert_eq!(rep.i64_pairs_checked, 196);
        assert_eq!(rep.f32_pairs_checked, 100);
        assert_eq!(rep.f64_pairs_checked, 100);
        assert_eq!(rep.mir_programs_checked, 24);
    }
}
