// SPDX-License-Identifier: Apache-2.0
//! Bit-exact `FlatSSA-MIR` reference interpreter (`RefEval`) serving as ground-truth oracle.

use crate::ast::{BinOp, UnaryOp};
use crate::mir::*;

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    Void,
    Int(u64),
    F32(f32),
    F64(f64),
    Bool(bool),
    SimdF32(Vec<f32>),
    SimdF64(Vec<f64>),
    SimdU32(Vec<u32>),
    SimdU64(Vec<u64>),
    SimdU8(Vec<u8>),
    /// Handle into heap buffer table (buf_id, len, col_count)
    Buf { id: usize, len: u64, cols: u32 },
    Arena { id: usize },
}

#[derive(Debug, Default)]
pub struct EvalHeap {
    /// Each buffer is a list of columns; each column is a raw byte Vec.
    pub bufs: Vec<Vec<Vec<u8>>>,
    /// Arena live buffers & generation tracking for runtime sanity checking.
    pub arena_bufs: Vec<Vec<usize>>,
}

impl EvalHeap {
    pub fn alloc_slice(&mut self, elem: PrimType, len: u64) -> Val {
        let id = self.bufs.len();
        let bytes = (len as usize) * (elem.byte_size() as usize);
        self.bufs.push(vec![vec![0u8; bytes]]);
        Val::Buf { id, len, cols: 1 }
    }

    pub fn alloc_slice_from_bytes(&mut self, elem: PrimType, data: Vec<u8>) -> Val {
        let len = (data.len() / elem.byte_size().max(1) as usize) as u64;
        let id = self.bufs.len();
        self.bufs.push(vec![data]);
        Val::Buf { id, len, cols: 1 }
    }

    pub fn alloc_table(&mut self, layout: &SoaLayout, len: u64) -> Val {
        let id = self.bufs.len();
        let cols: Vec<Vec<u8>> = layout.columns.iter()
            .map(|c| vec![0u8; (len as usize) * (c.elem.byte_size() as usize)])
            .collect();
        let col_count = cols.len() as u32;
        self.bufs.push(cols);
        Val::Buf { id, len, cols: col_count }
    }

    pub fn new_arena(&mut self) -> Val {
        let id = self.arena_bufs.len();
        self.arena_bufs.push(Vec::new());
        Val::Arena { id }
    }
}

pub fn eval_fn(module: &MirModule, fn_name: &str, args: &[Val], heap: &mut EvalHeap) -> Result<Val, String> {
    eval_fn_depth(module, fn_name, args, heap, 0)
}

fn eval_fn_depth(module: &MirModule, fn_name: &str, args: &[Val], heap: &mut EvalHeap, depth: usize) -> Result<Val, String> {
    if depth > 64 { return Err("recursion limit exceeded".into()); }
    let mf = module.funcs.iter().find(|f| f.name == fn_name)
        .ok_or_else(|| format!("function '{}' not found", fn_name))?;
    if args.len() != mf.params.len() {
        return Err(format!("arity mismatch for '{}': expected {}, got {}", fn_name, mf.params.len(), args.len()));
    }
    let mut regs = vec![Val::Void; mf.vreg_types.len().max(1)];
    for (p, a) in mf.params.iter().zip(args.iter()) {
        regs[p.vreg as usize] = a.clone();
        if let Some(lv) = p.len_vreg {
            if let Val::Buf { len, .. } = a { regs[lv as usize] = Val::Int(*len); }
        }
    }

    let mut bb = 0usize;
    let mut steps = 0u64;
    loop {
        steps += 1;
        if steps > 50_000_000 { return Err("step limit exceeded in RefEval".into()); }
        let block = &mf.blocks[bb];
        for inst in &block.insts {
            match inst {
                MirInst::ConstInt { dst, val, .. } => regs[*dst as usize] = Val::Int(*val),
                MirInst::ConstFloat { dst, ty, bits } => {
                    regs[*dst as usize] = if *ty == PrimType::F32 {
                        Val::F32(f32::from_bits(*bits as u32))
                    } else {
                        Val::F64(f64::from_bits(*bits))
                    };
                }
                MirInst::ConstBool { dst, val } => regs[*dst as usize] = Val::Bool(*val),
                MirInst::Copy { dst, src, .. } => regs[*dst as usize] = regs[*src as usize].clone(),
                MirInst::Unary { dst, op, src, ty } => {
                    regs[*dst as usize] = eval_unary(*op, &regs[*src as usize], *ty);
                }
                MirInst::Binary { dst, op, lhs, rhs, ty, .. } => {
                    regs[*dst as usize] = eval_binary(*op, &regs[*lhs as usize], &regs[*rhs as usize], *ty)?;
                }
                MirInst::Cast { dst, src, from, to } => {
                    regs[*dst as usize] = eval_cast(&regs[*src as usize], *from, *to);
                }
                MirInst::SliceLen { dst, slice } => {
                    if let Val::Buf { len, .. } = regs[*slice as usize] {
                        regs[*dst as usize] = Val::Int(len);
                    } else {
                        return Err("SliceLen on non-buffer".into());
                    }
                }
                MirInst::Load { dst, base, index, elem, col, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("Load on non-buf".into()); };
                    if (idx as u64) >= len { return Err(format!("OOB Load idx={} len={}", idx, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = &heap.bufs[id][ci];
                    regs[*dst as usize] = read_prim(bytes, idx, *elem);
                }
                MirInst::Store { base, index, val, elem, col, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("Store on non-buf".into()); };
                    if (idx as u64) >= len { return Err(format!("OOB Store idx={} len={}", idx, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = &mut heap.bufs[id][ci];
                    write_prim(bytes, idx, *elem, &regs[*val as usize]);
                }
                MirInst::SimdBroadcast { dst, scalar, ty } => {
                    let n = ty.lanes as usize;
                    regs[*dst as usize] = match ty.elem {
                        PrimType::F32 => Val::SimdF32(vec![as_f32(&regs[*scalar as usize]); n]),
                        PrimType::F64 => Val::SimdF64(vec![as_f64(&regs[*scalar as usize]); n]),
                        PrimType::U32 | PrimType::I32 => Val::SimdU32(vec![as_u64(&regs[*scalar as usize]) as u32; n]),
                        PrimType::U64 | PrimType::I64 => Val::SimdU64(vec![as_u64(&regs[*scalar as usize]); n]),
                        _ => Val::SimdU8(vec![as_u64(&regs[*scalar as usize]) as u8; n]),
                    };
                }
                MirInst::SimdLoad { dst, base, index, col, ty, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("SimdLoad on non-buf".into()); };
                    let n = ty.lanes as usize;
                    if (idx + n) as u64 > len { return Err(format!("OOB SimdLoad idx={} lanes={} len={}", idx, n, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = &heap.bufs[id][ci];
                    regs[*dst as usize] = match ty.elem {
                        PrimType::F32 => Val::SimdF32((0..n).map(|k| read_f32(bytes, idx + k)).collect()),
                        PrimType::F64 => Val::SimdF64((0..n).map(|k| read_f64(bytes, idx + k)).collect()),
                        PrimType::I32 | PrimType::U32 => Val::SimdU32((0..n).map(|k| read_u32(bytes, idx + k)).collect()),
                        PrimType::I64 | PrimType::U64 => Val::SimdU64((0..n).map(|k| read_u64(bytes, idx + k)).collect()),
                        _ => Val::SimdU8(bytes[idx..idx + n].to_vec()),
                    };
                }
                MirInst::SimdStore { base, index, val, col, ty, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("SimdStore on non-buf".into()); };
                    let n = ty.lanes as usize;
                    if (idx + n) as u64 > len { return Err(format!("OOB SimdStore idx={} lanes={} len={}", idx, n, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = &mut heap.bufs[id][ci];
                    match &regs[*val as usize] {
                        Val::SimdF32(v) => for k in 0..n { write_f32(bytes, idx + k, v[k]); },
                        Val::SimdF64(v) => for k in 0..n { write_f64(bytes, idx + k, v[k]); },
                        Val::SimdU32(v) => for k in 0..n { write_u32(bytes, idx + k, v[k]); },
                        Val::SimdU64(v) => for k in 0..n { write_u64(bytes, idx + k, v[k]); },
                        Val::SimdU8(v) => bytes[idx..idx + n].copy_from_slice(&v[..n]),
                        _ => return Err("SimdStore type mismatch".into()),
                    }
                }
                MirInst::SimdBin { dst, op, lhs, rhs, .. } => {
                    regs[*dst as usize] = eval_simd_bin(*op, &regs[*lhs as usize], &regs[*rhs as usize])?;
                }
                MirInst::SimdFma { dst, a, b, c, .. } => {
                    regs[*dst as usize] = match (&regs[*a as usize], &regs[*b as usize], &regs[*c as usize]) {
                        (Val::SimdF32(va), Val::SimdF32(vb), Val::SimdF32(vc)) => {
                            Val::SimdF32(va.iter().zip(vb).zip(vc).map(|((x, y), z)| x.mul_add(*y, *z)).collect())
                        }
                        (Val::SimdF64(va), Val::SimdF64(vb), Val::SimdF64(vc)) => {
                            Val::SimdF64(va.iter().zip(vb).zip(vc).map(|((x, y), z)| x.mul_add(*y, *z)).collect())
                        }
                        _ => return Err("SimdFma type mismatch".into()),
                    };
                }
                MirInst::SimdUnary { dst, op, src, .. } => {
                    regs[*dst as usize] = match (*op, &regs[*src as usize]) {
                        (SimdOp::Sqrt, Val::SimdF32(v)) => Val::SimdF32(v.iter().map(|x| x.sqrt()).collect()),
                        (SimdOp::Sqrt, Val::SimdF64(v)) => Val::SimdF64(v.iter().map(|x| x.sqrt()).collect()),
                        _ => return Err("SimdUnary mismatch".into()),
                    };
                }
                MirInst::SimdReduce { dst, op, src, .. } => {
                    regs[*dst as usize] = match (*op, &regs[*src as usize]) {
                        (SimdOp::HSum, Val::SimdF32(v)) => Val::F32(v.iter().copied().sum()),
                        (SimdOp::HSum, Val::SimdF64(v)) => Val::F64(v.iter().copied().sum()),
                        (SimdOp::HSum, Val::SimdU32(v)) => Val::Int(v.iter().fold(0u32, |a, &b| a.wrapping_add(b)) as u64),
                        (SimdOp::HSum, Val::SimdU64(v)) => Val::Int(v.iter().fold(0u64, |a, &b| a.wrapping_add(b))),
                        (SimdOp::HMax, Val::SimdF32(v)) => Val::F32(v.iter().copied().fold(f32::NEG_INFINITY, |a, b| if a > b { a } else { b })),
                        _ => return Err("SimdReduce mismatch".into()),
                    };
                }
                MirInst::SimdSelect { dst, mask, a, b, .. } => {
                    let m = as_u64(&regs[*mask as usize]);
                    regs[*dst as usize] = match (&regs[*a as usize], &regs[*b as usize]) {
                        (Val::SimdF32(va), Val::SimdF32(vb)) => Val::SimdF32((0..va.len()).map(|i| if (m >> i) & 1 != 0 { va[i] } else { vb[i] }).collect()),
                        (Val::SimdU32(va), Val::SimdU32(vb)) => Val::SimdU32((0..va.len()).map(|i| if (m >> i) & 1 != 0 { va[i] } else { vb[i] }).collect()),
                        _ => return Err("SimdSelect mismatch".into()),
                    };
                }
                MirInst::Crc32c { dst, acc, val, is_u64 } => {
                    let c = as_u64(&regs[*acc as usize]) as u32;
                    let v = as_u64(&regs[*val as usize]);
                    let res = if *is_u64 { crc32c_sw_u64(c, v) } else { crc32c_sw_u8(c, v as u8) };
                    regs[*dst as usize] = Val::Int(res as u64);
                }
                MirInst::ArenaInit { dst, .. } => regs[*dst as usize] = heap.new_arena(),
                MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
                    let n = as_u64(&regs[*len as usize]);
                    let v = heap.alloc_slice(*elem, n);
                    if let (Val::Arena { id: aid }, Val::Buf { id: bid, .. }) = (&regs[*arena as usize], &v) {
                        heap.arena_bufs[*aid].push(*bid);
                    }
                    regs[*dst as usize] = v;
                }
                MirInst::ArenaAllocTable { dst, arena, struct_name, len, .. } => {
                    let n = as_u64(&regs[*len as usize]);
                    let layout = module.structs.get(struct_name).ok_or("missing table layout")?;
                    let v = heap.alloc_table(layout, n);
                    if let (Val::Arena { id: aid }, Val::Buf { id: bid, .. }) = (&regs[*arena as usize], &v) {
                        heap.arena_bufs[*aid].push(*bid);
                    }
                    regs[*dst as usize] = v;
                }
                MirInst::ArenaReset { .. } | MirInst::DisjointCheck { .. }
                | MirInst::LeaseEnter { .. } | MirInst::LeaseExit { .. }
                | MirInst::LoopHint { .. } => {}
                MirInst::Call { dst, callee, args, .. } => {
                    let call_args: Vec<Val> = args.iter().map(|r| regs[*r as usize].clone()).collect();
                    let r = eval_fn_depth(module, callee, &call_args, heap, depth + 1)?;
                    if let Some(d) = dst { regs[*d as usize] = r; }
                }
            }
        }
        match &block.term {
            MirTerm::Goto(t) => bb = *t as usize,
            MirTerm::Branch { cond, then_bb, else_bb } => {
                let take = match regs[*cond as usize] { Val::Bool(b) => b, Val::Int(i) => i != 0, _ => false };
                bb = if take { *then_bb as usize } else { *else_bb as usize };
            }
            MirTerm::Return(r) => return Ok(r.map(|x| regs[x as usize].clone()).unwrap_or(Val::Void)),
            MirTerm::Trap(msg) => return Err(format!("trap: {}", msg)),
        }
    }
}

pub fn crc32c_sw_u8(mut crc: u32, byte: u8) -> u32 {
    crc ^= byte as u32;
    for _ in 0..8 {
        let mask = (crc & 1).wrapping_neg();
        crc = (crc >> 1) ^ (0x82F6_3B78 & mask);
    }
    crc
}

pub fn crc32c_sw_u64(mut crc: u32, val: u64) -> u32 {
    for b in val.to_le_bytes() {
        crc = crc32c_sw_u8(crc, b);
    }
    crc
}

fn as_u64(v: &Val) -> u64 { match v { Val::Int(i) => *i, Val::Bool(b) => *b as u64, _ => 0 } }
fn as_f32(v: &Val) -> f32 { match v { Val::F32(x) => *x, Val::F64(x) => *x as f32, _ => 0.0 } }
fn as_f64(v: &Val) -> f64 { match v { Val::F64(x) => *x, Val::F32(x) => *x as f64, _ => 0.0 } }

fn mask_int(v: u64, ty: PrimType) -> u64 {
    match ty {
        PrimType::U8 => v & 0xFF,
        PrimType::I32 | PrimType::U32 => v & 0xFFFF_FFFF,
        _ => v,
    }
}

fn eval_unary(op: UnaryOp, v: &Val, ty: PrimType) -> Val {
    match (op, ty) {
        (UnaryOp::Neg, PrimType::F32) => Val::F32(-as_f32(v)),
        (UnaryOp::Neg, PrimType::F64) => Val::F64(-as_f64(v)),
        (UnaryOp::Neg, _) => Val::Int(mask_int(as_u64(v).wrapping_neg(), ty)),
        (UnaryOp::Not, _) => Val::Bool(match v { Val::Bool(b) => !b, _ => as_u64(v) == 0 }),
        (UnaryOp::BitNot, _) => Val::Int(mask_int(!as_u64(v), ty)),
    }
}

fn eval_binary(op: BinOp, l: &Val, r: &Val, ty: PrimType) -> Result<Val, String> {
    if ty == PrimType::F32 {
        let (a, b) = (as_f32(l), as_f32(r));
        return Ok(match op {
            BinOp::Add | BinOp::AddWrap => Val::F32(a + b),
            BinOp::Sub | BinOp::SubWrap => Val::F32(a - b),
            BinOp::Mul | BinOp::MulWrap => Val::F32(a * b),
            BinOp::Div => Val::F32(a / b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Ge => Val::Bool(a >= b),
            _ => Val::F32(0.0),
        });
    }
    if ty == PrimType::F64 {
        let (a, b) = (as_f64(l), as_f64(r));
        return Ok(match op {
            BinOp::Add | BinOp::AddWrap => Val::F64(a + b),
            BinOp::Sub | BinOp::SubWrap => Val::F64(a - b),
            BinOp::Mul | BinOp::MulWrap => Val::F64(a * b),
            BinOp::Div => Val::F64(a / b),
            BinOp::Eq => Val::Bool(a == b),
            BinOp::Ne => Val::Bool(a != b),
            BinOp::Lt => Val::Bool(a < b),
            BinOp::Le => Val::Bool(a <= b),
            BinOp::Gt => Val::Bool(a > b),
            BinOp::Ge => Val::Bool(a >= b),
            _ => Val::F64(0.0),
        });
    }
    if matches!(op, BinOp::And | BinOp::Or) {
        let a = matches!(l, Val::Bool(true));
        let b = matches!(r, Val::Bool(true));
        return Ok(Val::Bool(if op == BinOp::And { a && b } else { a || b }));
    }
    let (a, b) = (mask_int(as_u64(l), ty), mask_int(as_u64(r), ty));
    let shift_mask = if matches!(ty, PrimType::I32 | PrimType::U32) { 31 } else { 63 };
    let res = match op {
        BinOp::Add | BinOp::AddWrap => Val::Int(mask_int(a.wrapping_add(b), ty)),
        BinOp::Sub | BinOp::SubWrap => Val::Int(mask_int(a.wrapping_sub(b), ty)),
        BinOp::Mul | BinOp::MulWrap => Val::Int(mask_int(a.wrapping_mul(b), ty)),
        BinOp::Div => {
            if b == 0 { return Err("division by zero".into()); }
            if ty == PrimType::I32 { Val::Int(((a as i32).wrapping_div(b as i32)) as u32 as u64) }
            else if ty == PrimType::I64 { Val::Int(((a as i64).wrapping_div(b as i64)) as u64) }
            else { Val::Int(mask_int(a / b, ty)) }
        }
        BinOp::Rem => {
            if b == 0 { return Err("rem by zero".into()); }
            if ty == PrimType::I32 { Val::Int(((a as i32).wrapping_rem(b as i32)) as u32 as u64) }
            else if ty == PrimType::I64 { Val::Int(((a as i64).wrapping_rem(b as i64)) as u64) }
            else { Val::Int(mask_int(a % b, ty)) }
        }
        BinOp::BitAnd => Val::Int(mask_int(a & b, ty)),
        BinOp::BitOr => Val::Int(mask_int(a | b, ty)),
        BinOp::BitXor => Val::Int(mask_int(a ^ b, ty)),
        BinOp::Shl => Val::Int(mask_int(a.wrapping_shl((b & shift_mask) as u32), ty)),
        BinOp::Shr => {
            if ty == PrimType::I32 { Val::Int(((a as i32).wrapping_shr((b & 31) as u32)) as u32 as u64) }
            else if ty == PrimType::I64 { Val::Int(((a as i64).wrapping_shr((b & 63) as u32)) as u64) }
            else { Val::Int(mask_int(a.wrapping_shr((b & shift_mask) as u32), ty)) }
        }
        BinOp::Eq => Val::Bool(a == b),
        BinOp::Ne => Val::Bool(a != b),
        BinOp::Lt => Val::Bool(if ty == PrimType::I32 { (a as i32) < (b as i32) } else if ty == PrimType::I64 { (a as i64) < (b as i64) } else { a < b }),
        BinOp::Le => Val::Bool(if ty == PrimType::I32 { (a as i32) <= (b as i32) } else if ty == PrimType::I64 { (a as i64) <= (b as i64) } else { a <= b }),
        BinOp::Gt => Val::Bool(if ty == PrimType::I32 { (a as i32) > (b as i32) } else if ty == PrimType::I64 { (a as i64) > (b as i64) } else { a > b }),
        BinOp::Ge => Val::Bool(if ty == PrimType::I32 { (a as i32) >= (b as i32) } else if ty == PrimType::I64 { (a as i64) >= (b as i64) } else { a >= b }),
        BinOp::And | BinOp::Or => unreachable!(),
    };
    Ok(res)
}

fn eval_cast(v: &Val, from: PrimType, to: PrimType) -> Val {
    match (from, to) {
        (PrimType::F32, PrimType::F64) => Val::F64(as_f32(v) as f64),
        (PrimType::F64, PrimType::F32) => Val::F32(as_f64(v) as f32),
        (PrimType::F32, _) => Val::Int(mask_int((as_f32(v) as i64) as u64, to)),
        (PrimType::F64, _) => Val::Int(mask_int((as_f64(v) as i64) as u64, to)),
        (_, PrimType::F32) => Val::F32(if from.is_signed() { (as_u64(v) as i64) as f32 } else { as_u64(v) as f32 }),
        (_, PrimType::F64) => Val::F64(if from.is_signed() { (as_u64(v) as i64) as f64 } else { as_u64(v) as f64 }),
        (PrimType::I32, PrimType::I64) => Val::Int(((as_u64(v) as i32) as i64) as u64),
        _ => Val::Int(mask_int(as_u64(v), to)),
    }
}

/// Bit-exact x86 `vminps` (`a < b ? a : b`, chooses second operand on NaN or signed zero tie)
/// vs IEEE-754 `ieee_min` (adopted from Cycle 1 63a Grill #5).
fn fast_min_f32(a: f32, b: f32) -> f32 { if a < b { a } else { b } }
fn fast_max_f32(a: f32, b: f32) -> f32 { if a > b { a } else { b } }
fn ieee_min_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() { a } else if b.is_nan() { b } else if a == 0.0 && b == 0.0 { if a.is_sign_negative() { a } else { b } } else if a < b { a } else { b }
}
fn ieee_max_f32(a: f32, b: f32) -> f32 {
    if a.is_nan() { a } else if b.is_nan() { b } else if a == 0.0 && b == 0.0 { if a.is_sign_positive() { a } else { b } } else if a > b { a } else { b }
}

fn eval_simd_bin(op: SimdOp, l: &Val, r: &Val) -> Result<Val, String> {
    match (l, r) {
        (Val::SimdF32(a), Val::SimdF32(b)) => Ok(match op {
            SimdOp::Add => Val::SimdF32(a.iter().zip(b).map(|(x, y)| x + y).collect()),
            SimdOp::Sub => Val::SimdF32(a.iter().zip(b).map(|(x, y)| x - y).collect()),
            SimdOp::Mul => Val::SimdF32(a.iter().zip(b).map(|(x, y)| x * y).collect()),
            SimdOp::Div => Val::SimdF32(a.iter().zip(b).map(|(x, y)| x / y).collect()),
            SimdOp::FastMin => Val::SimdF32(a.iter().zip(b).map(|(x, y)| fast_min_f32(*x, *y)).collect()),
            SimdOp::FastMax => Val::SimdF32(a.iter().zip(b).map(|(x, y)| fast_max_f32(*x, *y)).collect()),
            SimdOp::IeeeMin => Val::SimdF32(a.iter().zip(b).map(|(x, y)| ieee_min_f32(*x, *y)).collect()),
            SimdOp::IeeeMax => Val::SimdF32(a.iter().zip(b).map(|(x, y)| ieee_max_f32(*x, *y)).collect()),
            SimdOp::CmpLt | SimdOp::CmpLe | SimdOp::CmpEq => {
                let mut m = 0u64;
                for (i, (x, y)) in a.iter().zip(b).enumerate() {
                    let hit = match op { SimdOp::CmpLt => x < y, SimdOp::CmpLe => x <= y, _ => x == y };
                    if hit { m |= 1u64 << i; }
                }
                Val::Int(m)
            }
            _ => return Err("unsupported f32 simd op".into()),
        }),
        (Val::SimdU32(a), Val::SimdU32(b)) => Ok(match op {
            SimdOp::Add => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_add(*y)).collect()),
            SimdOp::Sub => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_sub(*y)).collect()),
            SimdOp::Mul => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_mul(*y)).collect()),
            SimdOp::BitAnd => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x & y).collect()),
            SimdOp::BitOr => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x | y).collect()),
            SimdOp::BitXor => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x ^ y).collect()),
            _ => return Err("unsupported u32 simd op".into()),
        }),
        (Val::SimdU64(a), Val::SimdU64(b)) => Ok(match op {
            SimdOp::Add => Val::SimdU64(a.iter().zip(b).map(|(x, y)| x.wrapping_add(*y)).collect()),
            SimdOp::Sub => Val::SimdU64(a.iter().zip(b).map(|(x, y)| x.wrapping_sub(*y)).collect()),
            SimdOp::BitAnd => Val::SimdU64(a.iter().zip(b).map(|(x, y)| x & y).collect()),
            SimdOp::BitOr => Val::SimdU64(a.iter().zip(b).map(|(x, y)| x | y).collect()),
            SimdOp::BitXor => Val::SimdU64(a.iter().zip(b).map(|(x, y)| x ^ y).collect()),
            _ => return Err("unsupported u64 simd op".into()),
        }),
        _ => Err("SimdBin operand type mismatch".into()),
    }
}

fn read_u32(b: &[u8], idx: usize) -> u32 { u32::from_le_bytes(b[idx*4..idx*4+4].try_into().unwrap()) }
fn read_u64(b: &[u8], idx: usize) -> u64 { u64::from_le_bytes(b[idx*8..idx*8+8].try_into().unwrap()) }
fn read_f32(b: &[u8], idx: usize) -> f32 { f32::from_bits(read_u32(b, idx)) }
fn read_f64(b: &[u8], idx: usize) -> f64 { f64::from_bits(read_u64(b, idx)) }
fn write_u32(b: &mut [u8], idx: usize, v: u32) { b[idx*4..idx*4+4].copy_from_slice(&v.to_le_bytes()); }
fn write_u64(b: &mut [u8], idx: usize, v: u64) { b[idx*8..idx*8+8].copy_from_slice(&v.to_le_bytes()); }
fn write_f32(b: &mut [u8], idx: usize, v: f32) { write_u32(b, idx, v.to_bits()); }
fn write_f64(b: &mut [u8], idx: usize, v: f64) { write_u64(b, idx, v.to_bits()); }

fn read_prim(b: &[u8], idx: usize, ty: PrimType) -> Val {
    match ty {
        PrimType::U8 => Val::Int(b[idx] as u64),
        PrimType::Bool => Val::Bool(b[idx] != 0),
        PrimType::I32 | PrimType::U32 => Val::Int(read_u32(b, idx) as u64),
        PrimType::I64 | PrimType::U64 => Val::Int(read_u64(b, idx)),
        PrimType::F32 => Val::F32(read_f32(b, idx)),
        PrimType::F64 => Val::F64(read_f64(b, idx)),
        PrimType::Void => Val::Void,
    }
}

fn write_prim(b: &mut [u8], idx: usize, ty: PrimType, val: &Val) {
    match ty {
        PrimType::U8 | PrimType::Bool => b[idx] = as_u64(val) as u8,
        PrimType::I32 | PrimType::U32 => write_u32(b, idx, as_u64(val) as u32),
        PrimType::I64 | PrimType::U64 => write_u64(b, idx, as_u64(val)),
        PrimType::F32 => write_f32(b, idx, as_f32(val)),
        PrimType::F64 => write_f64(b, idx, as_f64(val)),
        PrimType::Void => {}
    }
}
