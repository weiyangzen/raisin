// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! Bit-exact `FlatSSA-MIR` reference interpreter (`RefEval`) serving as ground-truth oracle.

use std::collections::{BTreeMap, VecDeque};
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
    /// v0.3: Flat struct or tagged-union payload enum aggregate
    Agg(Vec<Val>),
}

#[derive(Debug, Clone)]
pub struct VirtualUdpSocket {
    pub ipv4_host: u32,
    pub port: u16,
    pub reuseport: bool,
    pub sockbuf_bytes: u32,
    pub rx_queue: VecDeque<(u64, Vec<u8>)>,
}

#[derive(Debug, Clone)]
pub struct VirtualTcpListener {
    pub ip: Vec<u8>,
    pub port: u16,
    pub reuseport: bool,
    pub accept_queue: VecDeque<i64>,
}

#[derive(Debug, Clone)]
pub struct VirtualTcpConn {
    pub local_port: u16,
    pub peer_ip: Vec<u8>,
    pub peer_port: u16,
    pub peer_fd: Option<i64>,
    pub rx_buf: VecDeque<u8>,
    pub wr_closed: bool,
    pub peer_closed: bool,
}

#[derive(Debug, Clone)]
pub struct VirtualPipeEnd {
    pub is_write: bool,
    pub pipe_id: usize,
}

#[derive(Debug, Clone)]
pub struct VirtualPipeBuf {
    pub buf: VecDeque<u8>,
    pub rd_open: bool,
    pub wr_open: bool,
}

#[derive(Debug, Clone, Default)]
pub struct VirtualEpoll {
    pub interests: BTreeMap<i64, (u32, u64)>,
}

#[derive(Debug, Default, Clone)]
pub struct OsHostState {
    pub args: Vec<Vec<u8>>,
    pub vfs: BTreeMap<Vec<u8>, Vec<u8>>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub exit_code: Option<i32>,
    pub allow_host_fs: bool,
    /// v0.4 (Issue #1): deterministic monotonic clock (ms) for virtual RefEval
    pub monotonic_ms: u64,
    /// v0.4 (Issue #1): virtual stdin byte stream + cursor
    pub stdin_buf: Vec<u8>,
    pub stdin_pos: usize,
    /// v0.4 (Issue #1): virtual raw terminal mode state
    pub stdin_raw: bool,
    /// v0.5: deterministic monotonic nanosecond clock (`+1000 ns` per call, starts > 0)
    pub monotonic_ns: u64,
    /// v0.5: virtual loopback UDP socket table keyed by fd (>= 100)
    pub udp_sockets: BTreeMap<i64, VirtualUdpSocket>,
    /// v0.5: next virtual fd counter (starts at 100)
    pub next_fd: i64,
    /// v0.5: next ephemeral UDP port (starts at 40000)
    pub next_ephemeral_port: u16,
    /// v0.5: deterministic round-robin cursor for `SO_REUSEPORT` delivery
    pub reuseport_rr: BTreeMap<(u32, u16), usize>,
    /// v0.5: virtual child process table (pid -> exit_status)
    pub child_pids: BTreeMap<i64, i64>,
    /// v0.5: next virtual child pid (starts at 10001)
    pub next_pid: i64,
    /// v0.7: deterministic realtime epoch clock (seconds) and PRNG state
    pub realtime_sec: u64,
    pub rng_state: u64,
    /// v0.7: virtual TCP listeners, TCP connections, pipes, and epoll instances
    pub tcp_listeners: BTreeMap<i64, VirtualTcpListener>,
    pub tcp_conns: BTreeMap<i64, VirtualTcpConn>,
    pub pipe_ends: BTreeMap<i64, VirtualPipeEnd>,
    pub pipes: BTreeMap<usize, VirtualPipeBuf>,
    pub next_pipe_id: usize,
    pub epolls: BTreeMap<i64, VirtualEpoll>,
}

#[derive(Debug, Clone)]
pub struct ArenaState {
    /// Physical base address (aligned or unaligned; F07 exact correspondence with x86 native lowering).
    pub base_addr: u64,
    pub cap: u64,
    pub cursor: u64,
    pub gen: u64,
    pub bufs: Vec<usize>,
}

#[derive(Debug, Default)]
pub struct EvalHeap {
    /// Each buffer is a list of columns; each column is a raw byte Vec.
    pub bufs: Vec<Vec<Vec<u8>>>,
    /// Shared-buffer sub-slice view mapping: `Some((backing_buf_id, byte_offset))` for overlapping views!
    pub buf_views: Vec<Option<(usize, usize)>>,
    /// Per-buffer primary element byte size (for exact byte-range DisjointCheck on overlapping views).
    pub buf_elem_bytes: Vec<usize>,
    /// F13: Per-buffer owning `(arena_id, alloc_gen)` for strict use-after-reset detection!
    pub buf_arena_tag: Vec<Option<(usize, u64)>>,
    /// F13: Full arena state (capacity, 64B-aligned cursor, monotonic generation, live buffers).
    pub arenas: Vec<ArenaState>,
    /// Legacy alias list kept synchronized for inspection.
    pub arena_bufs: Vec<Vec<usize>>,
    /// F13/R3-3: Active LIFO lease stack recording leased arena IDs!
    pub lease_stack: Vec<Vec<usize>>,
    /// v0.3: Deterministic OS syscall host state (`args`, `vfs`, `stdout`, `stderr`, `exit_code`).
    pub os: OsHostState,
}

impl EvalHeap {
    pub fn alloc_slice(&mut self, elem: PrimType, len: u64) -> Val {
        let id = self.bufs.len();
        let eb = elem.byte_size().max(1) as usize;
        let bytes = (len as usize).saturating_mul(eb);
        self.bufs.push(vec![vec![0u8; bytes]]);
        self.buf_views.push(None);
        self.buf_elem_bytes.push(eb);
        self.buf_arena_tag.push(None);
        Val::Buf { id, len, cols: 1 }
    }

    pub fn alloc_slice_from_bytes(&mut self, elem: PrimType, data: Vec<u8>) -> Val {
        let eb = elem.byte_size().max(1) as usize;
        let len = (data.len() / eb) as u64;
        let id = self.bufs.len();
        self.bufs.push(vec![data]);
        self.buf_views.push(None);
        self.buf_elem_bytes.push(eb);
        self.buf_arena_tag.push(None);
        Val::Buf { id, len, cols: 1 }
    }

    /// Create an offset sub-slice view into an existing backing buffer (enabling exact overlapping-slice RefEval!).
    pub fn alloc_slice_view(&mut self, backing_id: usize, elem: PrimType, elem_offset: u64, len: u64) -> Result<Val, String> {
        let (root_id, base_off) = self.resolve_root(backing_id)?;
        let eb = elem.byte_size().max(1) as usize;
        let rel_off = (elem_offset as usize).checked_mul(eb).ok_or("slice view offset overflow")?;
        let byte_off = base_off.checked_add(rel_off).ok_or("slice view total offset overflow")?;
        let byte_len = (len as usize).checked_mul(eb).ok_or("slice view length overflow")?;
        let end = byte_off.checked_add(byte_len).ok_or("slice view end overflow")?;
        let total = self.bufs.get(root_id).and_then(|c| c.first()).map(|v| v.len()).ok_or("invalid backing buffer")?;
        if end > total {
            return Err(format!("slice view [{}..{}] exceeds backing buffer size {}", byte_off, end, total));
        }
        let id = self.bufs.len();
        self.bufs.push(Vec::new());
        self.buf_views.push(Some((root_id, byte_off)));
        self.buf_elem_bytes.push(eb);
        let tag = self.buf_arena_tag.get(root_id).copied().flatten();
        self.buf_arena_tag.push(tag);
        Ok(Val::Buf { id, len, cols: 1 })
    }

    pub fn resolve_root(&self, id: usize) -> Result<(usize, usize), String> {
        if id >= self.bufs.len() {
            return Err(format!("invalid/unknown buffer id {}", id));
        }
        if let Some(Some((root_id, off))) = self.buf_views.get(id) {
            Ok((*root_id, *off))
        } else {
            Ok((id, 0))
        }
    }

    pub fn buf_col_slice(&self, id: usize, ci: usize) -> Result<&[u8], String> {
        let (root_id, byte_off) = self.resolve_root(id)?;
        let raw = self.bufs.get(root_id).and_then(|b| b.get(ci))
            .ok_or_else(|| format!("invalid buffer/column ({}, {})", id, ci))?;
        raw.get(byte_off..).ok_or_else(|| format!("view offset {} exceeds backing size {}", byte_off, raw.len()))
    }

    pub fn buf_col_slice_mut(&mut self, id: usize, ci: usize) -> Result<&mut [u8], String> {
        let (root_id, byte_off) = self.resolve_root(id)?;
        let raw = self.bufs.get_mut(root_id).and_then(|b| b.get_mut(ci))
            .ok_or_else(|| format!("invalid buffer/column ({}, {})", id, ci))?;
        let rlen = raw.len();
        raw.get_mut(byte_off..).ok_or_else(|| format!("view offset {} exceeds backing size {}", byte_off, rlen))
    }

    pub fn alloc_table(&mut self, layout: &SoaLayout, len: u64) -> Val {
        let id = self.bufs.len();
        let cols: Vec<Vec<u8>> = layout.columns.iter()
            .map(|c| vec![0u8; (len as usize).saturating_mul(c.elem.byte_size() as usize)])
            .collect();
        let col_count = cols.len() as u32;
        self.bufs.push(cols);
        self.buf_views.push(None);
        self.buf_elem_bytes.push(layout.columns.first().map(|c| c.elem.byte_size().max(1) as usize).unwrap_or(1));
        self.buf_arena_tag.push(None);
        Val::Buf { id, len, cols: col_count }
    }

    pub fn new_arena_with_cap(&mut self, cap: u64) -> Val {
        let id = self.arenas.len();
        self.arenas.push(ArenaState { base_addr: 0, cap, cursor: 0, gen: 0, bufs: Vec::new() });
        self.arena_bufs.push(Vec::new());
        Val::Arena { id }
    }

    pub fn new_arena_with_base(&mut self, base_addr: u64, cap: u64) -> Val {
        let id = self.arenas.len();
        self.arenas.push(ArenaState { base_addr, cap, cursor: 0, gen: 0, bufs: Vec::new() });
        self.arena_bufs.push(Vec::new());
        Val::Arena { id }
    }

    pub fn new_arena(&mut self) -> Val {
        self.new_arena_with_cap(64 * 1024 * 1024)
    }

    /// F07/F13: Checked physical-address 64B-aligned arena allocation matching `lower_x86.rs` bit-for-bit!
    pub fn arena_alloc_bytes(&mut self, aid: usize, raw_bytes: u64) -> Result<u64, String> {
        let ar = self.arenas.get_mut(aid).ok_or_else(|| format!("invalid arena id {}", aid))?;
        let raw_ptr = ar.base_addr.checked_add(ar.cursor).ok_or("arena base+cursor overflow")?;
        let aligned_ptr = raw_ptr.checked_add(63).ok_or("arena cursor alignment overflow")? & !63u64;
        let aligned_cursor = aligned_ptr - ar.base_addr;
        let next = aligned_cursor.checked_add(raw_bytes).ok_or("arena allocation size overflow")?;
        let _end_ptr = ar.base_addr.checked_add(next).ok_or("arena end pointer overflow")?;
        if next > ar.cap {
            return Err(format!("arena capacity exceeded: need {} > cap {}", next, ar.cap));
        }
        ar.cursor = next;
        Ok(ar.gen)
    }

    /// F13: Reset invalidates all prior handles by incrementing generation & zeroing cursor.
    /// Rejects reset while arena is leased!
    pub fn reset_arena(&mut self, aid: usize) -> Result<(), String> {
        if self.lease_stack.iter().any(|frame| frame.contains(&aid)) {
            return Err(format!("cannot reset leased arena {}", aid));
        }
        let ar = self.arenas.get_mut(aid).ok_or_else(|| format!("invalid arena id {}", aid))?;
        ar.gen = ar.gen.checked_add(1).ok_or("arena generation overflow")?;
        ar.cursor = 0;
        ar.bufs.clear();
        if let Some(v) = self.arena_bufs.get_mut(aid) { v.clear(); }
        Ok(())
    }

    /// F13/R3-3: Reject unknown buffer IDs AND handles invalidated by `arena.reset()`.
    pub fn check_buf_live(&self, bid: usize) -> Result<(), String> {
        if bid >= self.bufs.len() {
            return Err(format!("invalid/unknown buffer id {}", bid));
        }
        if let Some(Some((aid, tag_gen))) = self.buf_arena_tag.get(bid) {
            let ar = self.arenas.get(*aid).ok_or("invalid owning arena")?;
            if ar.gen != *tag_gen {
                return Err(format!("use-after-reset on arena {} handle (tag gen {} != live gen {})", aid, tag_gen, ar.gen));
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EvalConfig {
    pub max_recursion_depth: usize,
    pub max_steps: u64,
}

impl Default for EvalConfig {
    fn default() -> Self {
        Self {
            max_recursion_depth: 8192,
            max_steps: 250_000_000,
        }
    }
}

struct EvalFrame<'a> {
    mf: &'a MirFn,
    regs: Vec<Val>,
    frame_args: Vec<Val>,
    bb: usize,
    ip: usize,
    caller_dst: Option<VReg>,
    /// `(callee_param_idx, caller_arg_vreg, is_val_inout)`
    caller_inout_vregs: Vec<(usize, VReg, bool)>,
}

fn make_eval_frame<'a>(
    mf: &'a MirFn,
    fargs: Vec<Val>,
    caller_dst: Option<VReg>,
    caller_inout_vregs: Vec<(usize, VReg, bool)>,
) -> EvalFrame<'a> {
    let mut regs = vec![Val::Void; mf.vreg_types.len().max(1)];
    for (p, a) in mf.params.iter().zip(fargs.iter()) {
        regs[p.vreg as usize] = a.clone();
        if let Some(lv) = p.len_vreg {
            if let Val::Buf { len, .. } = a { regs[lv as usize] = Val::Int(*len); }
        }
    }
    EvalFrame { mf, regs, frame_args: fargs, bb: 0, ip: 0, caller_dst, caller_inout_vregs }
}

pub fn eval_fn(module: &MirModule, fn_name: &str, args: &[Val], heap: &mut EvalHeap) -> Result<Val, String> {
    eval_fn_with_config(module, fn_name, args, heap, EvalConfig::default())
}

pub fn eval_fn_with_config(
    module: &MirModule,
    fn_name: &str,
    args: &[Val],
    heap: &mut EvalHeap,
    config: EvalConfig,
) -> Result<Val, String> {
    let init_fn = module.funcs.iter().find(|f| f.name == fn_name)
        .ok_or_else(|| format!("function '{}' not found", fn_name))?;
    if args.len() != init_fn.params.len() {
        return Err(format!("arity mismatch for '{}': expected {}, got {}", fn_name, init_fn.params.len(), args.len()));
    }

    // v0.9 (#17): Iterative explicit heap call-frame stack — eliminates host Rust stack overflow
    // and supports deep recursion (default 8,192 frames, configurable via `--recursion-limit`).
    let mut frames: Vec<EvalFrame<'_>> = Vec::with_capacity(16);
    frames.push(make_eval_frame(init_fn, args.to_vec(), None, Vec::new()));

    let mut steps = 0u64;
    loop {
        let cur_depth = frames.len();
        let cur = frames.last_mut().expect("non-empty EvalFrame stack");
        let mf = cur.mf;
        let block = &mf.blocks[cur.bb];
        if cur.ip < block.insts.len() {
            let inst = &block.insts[cur.ip];
            cur.ip += 1;
            let regs = &mut cur.regs;
            let frame_args = &mut cur.frame_args;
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
                    if let Val::Buf { id, len, .. } = regs[*slice as usize] {
                        heap.check_buf_live(id)?;
                        regs[*dst as usize] = Val::Int(len);
                    } else {
                        return Err("SliceLen on non-buffer".into());
                    }
                }
                MirInst::Load { dst, base, index, elem, col, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("Load on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    if (idx as u64) >= len { return Err(format!("OOB Load idx={} len={}", idx, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = heap.buf_col_slice(id, ci)?;
                    regs[*dst as usize] = read_prim(bytes, idx, *elem)?;
                }
                MirInst::Store { base, index, val, elem, col, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("Store on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    if (idx as u64) >= len { return Err(format!("OOB Store idx={} len={}", idx, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = heap.buf_col_slice_mut(id, ci)?;
                    write_prim(bytes, idx, *elem, &regs[*val as usize])?;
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
                    heap.check_buf_live(id)?;
                    let n = ty.lanes as usize;
                    let end = idx.checked_add(n).ok_or("SimdLoad index overflow")?;
                    if (end as u64) > len { return Err(format!("OOB SimdLoad idx={} lanes={} len={}", idx, n, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = heap.buf_col_slice(id, ci)?;
                    let eb = ty.elem.byte_size() as usize;
                    let byte_end = end.checked_mul(eb).ok_or("SimdLoad byte offset overflow")?;
                    if byte_end > bytes.len() { return Err(format!("SimdLoad byte OOB {} > {}", byte_end, bytes.len())); }
                    regs[*dst as usize] = match ty.elem {
                        PrimType::F32 => Val::SimdF32((0..n).map(|k| read_f32(bytes, idx + k)).collect::<Result<_, _>>()?),
                        PrimType::F64 => Val::SimdF64((0..n).map(|k| read_f64(bytes, idx + k)).collect::<Result<_, _>>()?),
                        PrimType::I32 | PrimType::U32 => Val::SimdU32((0..n).map(|k| read_u32(bytes, idx + k)).collect::<Result<_, _>>()?),
                        PrimType::I64 | PrimType::U64 => Val::SimdU64((0..n).map(|k| read_u64(bytes, idx + k)).collect::<Result<_, _>>()?),
                        PrimType::U8 => Val::SimdU8(bytes.get(idx..end).ok_or("SimdLoad u8 OOB")?.to_vec()),
                        _ => return Err(format!("unsupported SimdLoad element type {:?}", ty.elem)),
                    };
                }
                MirInst::SimdStore { base, index, val, col, ty, .. } => {
                    let idx = as_u64(&regs[*index as usize]) as usize;
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("SimdStore on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let n = ty.lanes as usize;
                    let end = idx.checked_add(n).ok_or("SimdStore index overflow")?;
                    if (end as u64) > len { return Err(format!("OOB SimdStore idx={} lanes={} len={}", idx, n, len)); }
                    let ci = col.unwrap_or(0) as usize;
                    let bytes = heap.buf_col_slice_mut(id, ci)?;
                    let eb = ty.elem.byte_size() as usize;
                    let byte_end = end.checked_mul(eb).ok_or("SimdStore byte offset overflow")?;
                    if byte_end > bytes.len() { return Err(format!("SimdStore byte OOB {} > {}", byte_end, bytes.len())); }
                    match (ty.elem, &regs[*val as usize]) {
                        (PrimType::F32, Val::SimdF32(v)) if v.len() == n => for k in 0..n { write_f32(bytes, idx + k, v[k])?; },
                        (PrimType::F64, Val::SimdF64(v)) if v.len() == n => for k in 0..n { write_f64(bytes, idx + k, v[k])?; },
                        (PrimType::I32 | PrimType::U32, Val::SimdU32(v)) if v.len() == n => for k in 0..n { write_u32(bytes, idx + k, v[k])?; },
                        (PrimType::I64 | PrimType::U64, Val::SimdU64(v)) if v.len() == n => for k in 0..n { write_u64(bytes, idx + k, v[k])?; },
                        (PrimType::U8, Val::SimdU8(v)) if v.len() == n => {
                            let dst_slice = bytes.get_mut(idx..end).ok_or("SimdStore u8 byte OOB")?;
                            dst_slice.copy_from_slice(&v[..n]);
                        }
                        _ => return Err("SimdStore element type or lane-count mismatch".into()),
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
                    // F05: Exact bit-for-bit reduction tree matching x86 `hsum_f32_ymm`/`hsum_f32_zmm` & `hmax_f32_*`!
                    regs[*dst as usize] = match (*op, &regs[*src as usize]) {
                        (SimdOp::HSum, Val::SimdF32(v)) => Val::F32(hsum_f32_exact(v)),
                        (SimdOp::HSum, Val::SimdF64(v)) => Val::F64(v.iter().copied().sum()),
                        (SimdOp::HSum, Val::SimdU32(v)) => Val::Int(v.iter().fold(0u32, |a, &b| a.wrapping_add(b)) as u64),
                        (SimdOp::HSum, Val::SimdU64(v)) => Val::Int(v.iter().fold(0u64, |a, &b| a.wrapping_add(b))),
                        (SimdOp::HMax, Val::SimdF32(v)) => Val::F32(hmax_f32_exact(v)),
                        _ => return Err("SimdReduce mismatch".into()),
                    };
                }
                MirInst::SimdSelect { dst, mask, a, b, .. } => {
                    let m = as_u64(&regs[*mask as usize]);
                    regs[*dst as usize] = match (&regs[*a as usize], &regs[*b as usize]) {
                        (Val::SimdF32(va), Val::SimdF32(vb)) if va.len() == vb.len() => {
                            Val::SimdF32((0..va.len()).map(|i| if (m >> i) & 1 != 0 { va[i] } else { vb[i] }).collect())
                        }
                        (Val::SimdU32(va), Val::SimdU32(vb)) if va.len() == vb.len() => {
                            Val::SimdU32((0..va.len()).map(|i| if (m >> i) & 1 != 0 { va[i] } else { vb[i] }).collect())
                        }
                        _ => return Err("SimdSelect type or lane-count mismatch".into()),
                    };
                }
                MirInst::Crc32c { dst, acc, val, is_u64 } => {
                    let c = as_u64(&regs[*acc as usize]) as u32;
                    let v = as_u64(&regs[*val as usize]);
                    let res = if *is_u64 { crc32c_sw_u64(c, v) } else { crc32c_sw_u8(c, v as u8) };
                    regs[*dst as usize] = Val::Int(res as u64);
                }
                MirInst::ArenaInit { dst, cap_bytes, .. } => {
                    let cap = as_u64(&regs[*cap_bytes as usize]);
                    regs[*dst as usize] = heap.new_arena_with_cap(cap);
                }
                MirInst::ArenaAllocSlice { dst, arena, elem, len, .. } => {
                    let n = as_u64(&regs[*len as usize]);
                    let raw = n.checked_mul(elem.byte_size() as u64).ok_or("ArenaAllocSlice byte overflow")?;
                    let Val::Arena { id: aid } = regs[*arena as usize] else { return Err("ArenaAllocSlice on non-arena".into()); };
                    let gen = heap.arena_alloc_bytes(aid, raw)?;
                    let v = heap.alloc_slice(*elem, n);
                    if let Val::Buf { id: bid, .. } = v {
                        heap.buf_arena_tag[bid] = Some((aid, gen));
                        heap.arenas[aid].bufs.push(bid);
                        heap.arena_bufs[aid].push(bid);
                    }
                    regs[*dst as usize] = v;
                }
                MirInst::ArenaAllocTable { dst, arena, struct_name, len, .. } => {
                    let n = as_u64(&regs[*len as usize]);
                    let layout = module.structs.get(struct_name).ok_or("missing table layout")?;
                    let Val::Arena { id: aid } = regs[*arena as usize] else { return Err("ArenaAllocTable on non-arena".into()); };
                    let mut total_bytes = 0u64;
                    for c in &layout.columns {
                        let cb = n.checked_mul(c.elem.byte_size() as u64).ok_or("ArenaAllocTable col overflow")?;
                        let aligned_cb = cb.checked_add(63).ok_or("ArenaAllocTable align overflow")? & !63u64;
                        total_bytes = total_bytes.checked_add(aligned_cb).ok_or("ArenaAllocTable total overflow")?;
                    }
                    let gen = heap.arena_alloc_bytes(aid, total_bytes)?;
                    let v = heap.alloc_table(layout, n);
                    if let Val::Buf { id: bid, .. } = v {
                        heap.buf_arena_tag[bid] = Some((aid, gen));
                        heap.arenas[aid].bufs.push(bid);
                        heap.arena_bufs[aid].push(bid);
                    }
                    regs[*dst as usize] = v;
                }
                MirInst::ArenaReset { arena, .. } | MirInst::ArenaDestroy { arena, .. } => {
                    let Val::Arena { id: aid } = regs[*arena as usize] else { return Err("ArenaReset/Destroy on non-arena".into()); };
                    heap.reset_arena(aid)?;
                }
                MirInst::DisjointCheck { a, b, .. } => {
                    if let (Val::Buf { id: id1, len: l1, .. }, Val::Buf { id: id2, len: l2, .. }) = (&regs[*a as usize], &regs[*b as usize]) {
                        heap.check_buf_live(*id1)?;
                        heap.check_buf_live(*id2)?;
                        let (r1, off1) = heap.resolve_root(*id1)?;
                        let (r2, off2) = heap.resolve_root(*id2)?;
                        let eb1 = heap.buf_elem_bytes.get(*id1).copied().unwrap_or(1);
                        let eb2 = heap.buf_elem_bytes.get(*id2).copied().unwrap_or(1);
                        let end1 = off1.saturating_add((*l1 as usize).saturating_mul(eb1));
                        let end2 = off2.saturating_add((*l2 as usize).saturating_mul(eb2));
                        if r1 == r2 && off1 < end2 && off2 < end1 {
                            return Err("DisjointCheck trap: aliasing buffers".into());
                        }
                    }
                }
                MirInst::LeaseEnter { targets, .. } => {
                    let mut frame = Vec::new();
                    for &t in targets {
                        match regs[t as usize] {
                            Val::Arena { id } => frame.push(id),
                            Val::Buf { id, .. } => {
                                heap.check_buf_live(id)?;
                                if let Some(Some((aid, _))) = heap.buf_arena_tag.get(id) {
                                    frame.push(*aid);
                                }
                            }
                            _ => {}
                        }
                    }
                    heap.lease_stack.push(frame);
                }
                MirInst::LeaseExit { .. } => {
                    if heap.lease_stack.pop().is_none() {
                        return Err("LeaseExit underflow".into());
                    }
                }
                MirInst::LoopHint { .. } => {}
                MirInst::RodataSlice { dst, len_dst, rodata_id, len } => {
                    let blob = module.rodata.get(*rodata_id as usize)
                        .ok_or_else(|| format!("invalid rodata_id {}", rodata_id))?
                        .clone();
                    regs[*dst as usize] = heap.alloc_slice_from_bytes(PrimType::U8, blob);
                    regs[*len_dst as usize] = Val::Int(*len);
                }
                MirInst::SubSlice { dst, len_dst, base, lo, hi, elem, .. } => {
                    let Val::Buf { id, len: parent_len, .. } = regs[*base as usize] else {
                        return Err("SubSlice on non-buffer".into());
                    };
                    heap.check_buf_live(id)?;
                    let lo_v = as_u64(&regs[*lo as usize]);
                    let hi_v = as_u64(&regs[*hi as usize]);
                    if lo_v > hi_v || hi_v > parent_len {
                        return Err(format!("OOB SubSlice [{}..{}] on len {}", lo_v, hi_v, parent_len));
                    }
                    let sub_len = hi_v - lo_v;
                    let view = heap.alloc_slice_view(id, *elem, lo_v, sub_len)?;
                    regs[*dst as usize] = view;
                    regs[*len_dst as usize] = Val::Int(sub_len);
                }
                MirInst::OsCall { dst, op, args: oargs, .. } => {
                    let res = eval_os_call(*op, oargs, &regs, heap)?;
                    if matches!(op, OsOp::Exit) {
                        return Ok(Val::Void);
                    }
                    if let Some(d) = dst {
                        regs[*d as usize] = res;
                    }
                }
                MirInst::AggregateMake { dst, fields, .. } => {
                    let vals: Vec<Val> = fields.iter().map(|&f| regs[f as usize].clone()).collect();
                    regs[*dst as usize] = Val::Agg(vals);
                }
                MirInst::AggregateGet { dst, agg, field_idx, .. } => {
                    let Val::Agg(ref vals) = regs[*agg as usize] else {
                        return Err("AggregateGet on non-aggregate".into());
                    };
                    let v = vals.get(*field_idx as usize)
                        .ok_or_else(|| format!("AggregateGet field {} out of range ({})", field_idx, vals.len()))?
                        .clone();
                    regs[*dst as usize] = v;
                }
                MirInst::InoutWriteBack { param, val, .. } => {
                    let updated = regs[*val as usize].clone();
                    regs[*param as usize] = updated.clone();
                    if let Some(pi) = mf.params.iter().position(|p| p.vreg == *param) {
                        frame_args[pi] = updated;
                    }
                }
                MirInst::ByteLoadLe { dst, base, byte_off, width, .. } => {
                    let off = as_u64(&regs[*byte_off as usize]);
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("ByteLoadLe on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let w = *width as u64;
                    if !matches!(*width, 2 | 4 | 8) {
                        return Err(format!("invalid ByteLoadLe width {}", width));
                    }
                    let Some(end) = off.checked_add(w) else {
                        return Err(format!("ByteLoadLe offset overflow off={} width={}", off, w));
                    };
                    if end > len {
                        return Err(format!("OOB ByteLoadLe off={} width={} len={}", off, w, len));
                    }
                    let bytes = heap.buf_col_slice(id, 0)?;
                    let s = bytes.get(off as usize..end as usize)
                        .ok_or_else(|| format!("ByteLoadLe byte OOB {}..{} > {}", off, end, bytes.len()))?;
                    let v = match *width {
                        2 => u16::from_le_bytes([s[0], s[1]]) as u64,
                        4 => u32::from_le_bytes([s[0], s[1], s[2], s[3]]) as u64,
                        _ => u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]),
                    };
                    regs[*dst as usize] = Val::Int(v);
                }
                MirInst::ByteStoreLe { base, byte_off, val, width, .. } => {
                    let off = as_u64(&regs[*byte_off as usize]);
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("ByteStoreLe on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let w = *width as u64;
                    if !matches!(*width, 2 | 4 | 8) {
                        return Err(format!("invalid ByteStoreLe width {}", width));
                    }
                    let Some(end) = off.checked_add(w) else {
                        return Err(format!("ByteStoreLe offset overflow off={} width={}", off, w));
                    };
                    if end > len {
                        return Err(format!("OOB ByteStoreLe off={} width={} len={}", off, w, len));
                    }
                    let v = as_u64(&regs[*val as usize]);
                    let bytes = heap.buf_col_slice_mut(id, 0)?;
                    let blen = bytes.len();
                    let dst_s = bytes.get_mut(off as usize..end as usize)
                        .ok_or_else(|| format!("ByteStoreLe byte OOB {}..{} > {}", off, end, blen))?;
                    match *width {
                        2 => dst_s.copy_from_slice(&(v as u16).to_le_bytes()),
                        4 => dst_s.copy_from_slice(&(v as u32).to_le_bytes()),
                        _ => dst_s.copy_from_slice(&v.to_le_bytes()),
                    }
                }
                MirInst::BitRot { dst, val, count, is_left, is_u64 } => {
                    let v = as_u64(&regs[*val as usize]);
                    let k = as_u64(&regs[*count as usize]);
                    let out = if *is_u64 {
                        if *is_left { v.rotate_left((k & 63) as u32) } else { v.rotate_right((k & 63) as u32) }
                    } else {
                        let v32 = v as u32;
                        let r32 = if *is_left { v32.rotate_left((k & 31) as u32) } else { v32.rotate_right((k & 31) as u32) };
                        r32 as u64
                    };
                    regs[*dst as usize] = Val::Int(out);
                }
                MirInst::ByteLoadBe { dst, base, byte_off, width, .. } => {
                    let off = as_u64(&regs[*byte_off as usize]);
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("ByteLoadBe on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let w = *width as u64;
                    if !matches!(*width, 2 | 4 | 8) {
                        return Err(format!("invalid ByteLoadBe width {}", width));
                    }
                    let Some(end) = off.checked_add(w) else {
                        return Err(format!("ByteLoadBe offset overflow off={} width={}", off, w));
                    };
                    if end > len {
                        return Err(format!("OOB ByteLoadBe off={} width={} len={}", off, w, len));
                    }
                    let bytes = heap.buf_col_slice(id, 0)?;
                    let s = bytes.get(off as usize..end as usize)
                        .ok_or_else(|| format!("ByteLoadBe byte OOB {}..{} > {}", off, end, bytes.len()))?;
                    let v = match *width {
                        2 => u16::from_be_bytes([s[0], s[1]]) as u64,
                        4 => u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as u64,
                        _ => u64::from_be_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]),
                    };
                    regs[*dst as usize] = Val::Int(v);
                }
                MirInst::ByteStoreBe { base, byte_off, val, width, .. } => {
                    let off = as_u64(&regs[*byte_off as usize]);
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("ByteStoreBe on non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let w = *width as u64;
                    if !matches!(*width, 2 | 4 | 8) {
                        return Err(format!("invalid ByteStoreBe width {}", width));
                    }
                    let Some(end) = off.checked_add(w) else {
                        return Err(format!("ByteStoreBe offset overflow off={} width={}", off, w));
                    };
                    if end > len {
                        return Err(format!("OOB ByteStoreBe off={} width={} len={}", off, w, len));
                    }
                    let v = as_u64(&regs[*val as usize]);
                    let bytes = heap.buf_col_slice_mut(id, 0)?;
                    let blen = bytes.len();
                    let dst_s = bytes.get_mut(off as usize..end as usize)
                        .ok_or_else(|| format!("ByteStoreBe byte OOB {}..{} > {}", off, end, blen))?;
                    match *width {
                        2 => dst_s.copy_from_slice(&(v as u16).to_be_bytes()),
                        4 => dst_s.copy_from_slice(&(v as u32).to_be_bytes()),
                        _ => dst_s.copy_from_slice(&v.to_be_bytes()),
                    }
                }
                MirInst::MulHiU64 { dst, lhs, rhs } => {
                    let a = as_u64(&regs[*lhs as usize]);
                    let b = as_u64(&regs[*rhs as usize]);
                    let hi = (((a as u128) * (b as u128)) >> 64) as u64;
                    regs[*dst as usize] = Val::Int(hi);
                }
                MirInst::BitCtz64 { dst, src } => {
                    let v = as_u64(&regs[*src as usize]);
                    regs[*dst as usize] = Val::Int(v.trailing_zeros() as u64);
                }
                MirInst::SimdEqMaskU8 { dst, base, byte_off, needle, .. } => {
                    let Val::Buf { id, len, .. } = regs[*base as usize] else { return Err("SimdEqMaskU8 non-buf".into()); };
                    heap.check_buf_live(id)?;
                    let off = as_u64(&regs[*byte_off as usize]);
                    let target = (as_u64(&regs[*needle as usize]) & 0xFF) as u8;
                    if off > len || (len - off) < 64 {
                        return Err(format!("OOB SimdEqMaskU8 off={} len={}", off, len));
                    }
                    let slice = &heap.buf_col_slice(id, 0)?[off as usize..(off as usize + 64)];
                    let mut mask = 0u64;
                    for (i, &b) in slice.iter().enumerate() {
                        if b == target { mask |= 1u64 << i; }
                    }
                    regs[*dst as usize] = Val::Int(mask);
                }
                MirInst::Prefetch { base, .. } => {
                    let Val::Buf { id, .. } = regs[*base as usize] else { return Err("Prefetch non-buf".into()); };
                    heap.check_buf_live(id)?;
                }
                MirInst::MemCopy { dst, dst_buf, dst_off, src_buf, src_off, len, .. } => {
                    let Val::Buf { id: did, len: dlen, .. } = regs[*dst_buf as usize] else { return Err("MemCopy dst non-buf".into()); };
                    let Val::Buf { id: sid, len: slen, .. } = regs[*src_buf as usize] else { return Err("MemCopy src non-buf".into()); };
                    heap.check_buf_live(did)?;
                    heap.check_buf_live(sid)?;
                    let doff = as_u64(&regs[*dst_off as usize]);
                    let soff = as_u64(&regs[*src_off as usize]);
                    let n = as_u64(&regs[*len as usize]);
                    let ok_dst = doff <= dlen && (dlen - doff) >= n;
                    let ok_src = soff <= slen && (slen - soff) >= n;
                    if !ok_dst || !ok_src {
                        regs[*dst as usize] = Val::Int((-22i64) as u64);
                    } else if n == 0 {
                        regs[*dst as usize] = Val::Int(0);
                    } else {
                        let tmp = heap.buf_col_slice(sid, 0)?[soff as usize..(soff + n) as usize].to_vec();
                        let dst_slice = heap.buf_col_slice_mut(did, 0)?;
                        dst_slice[doff as usize..(doff + n) as usize].copy_from_slice(&tmp);
                        regs[*dst as usize] = Val::Int(n);
                    }
                }
                MirInst::Sha256Compress { dst, st, data, off, blocks, .. } => {
                    let Val::Buf { id: st_id, len: st_len, .. } = regs[*st as usize] else { return Err("Sha256Compress st non-buf".into()); };
                    let Val::Buf { id: d_id, len: d_len, .. } = regs[*data as usize] else { return Err("Sha256Compress data non-buf".into()); };
                    heap.check_buf_live(st_id)?;
                    heap.check_buf_live(d_id)?;
                    let doff = as_u64(&regs[*off as usize]);
                    let nblk = as_u64(&regs[*blocks as usize]);
                    let bytes_need = nblk.checked_mul(64);
                    let ok = st_len >= 32
                        && nblk <= (i64::MAX as u64)
                        && doff <= d_len
                        && bytes_need.is_some_and(|bn| (d_len - doff) >= bn);
                    if !ok {
                        regs[*dst as usize] = Val::Int((-22i64) as u64);
                    } else if nblk == 0 {
                        regs[*dst as usize] = Val::Int(0);
                    } else {
                        let total_bytes = (nblk * 64) as usize;
                        let st_bytes = heap.buf_col_slice(st_id, 0)?;
                        let mut h = [0u32; 8];
                        for i in 0..8 {
                            h[i] = u32::from_le_bytes([
                                st_bytes[i * 4],
                                st_bytes[i * 4 + 1],
                                st_bytes[i * 4 + 2],
                                st_bytes[i * 4 + 3],
                            ]);
                        }
                        let msg = heap.buf_col_slice(d_id, 0)?[doff as usize..doff as usize + total_bytes].to_vec();
                        sha256_compress_sw(&mut h, &msg);
                        let st_mut = heap.buf_col_slice_mut(st_id, 0)?;
                        for i in 0..8 {
                            st_mut[i * 4..i * 4 + 4].copy_from_slice(&h[i].to_le_bytes());
                        }
                        regs[*dst as usize] = Val::Int(nblk);
                    }
                }
                MirInst::ChaCha20Xor { dst, key, nonce, counter, inp, in_off, out, out_off, len, .. } => {
                    let Val::Buf { id: kid, len: klen, .. } = regs[*key as usize] else { return Err("ChaCha20Xor key non-buf".into()); };
                    let Val::Buf { id: nid, len: nlen, .. } = regs[*nonce as usize] else { return Err("ChaCha20Xor nonce non-buf".into()); };
                    let Val::Buf { id: iid, len: ilen, .. } = regs[*inp as usize] else { return Err("ChaCha20Xor inp non-buf".into()); };
                    let Val::Buf { id: oid, len: olen, .. } = regs[*out as usize] else { return Err("ChaCha20Xor out non-buf".into()); };
                    heap.check_buf_live(kid)?;
                    heap.check_buf_live(nid)?;
                    heap.check_buf_live(iid)?;
                    heap.check_buf_live(oid)?;
                    let ctr = as_u64(&regs[*counter as usize]) as u32;
                    let ioff = as_u64(&regs[*in_off as usize]);
                    let ooff = as_u64(&regs[*out_off as usize]);
                    let n = as_u64(&regs[*len as usize]);
                    let ok = klen >= 32
                        && nlen >= 12
                        && n <= (i64::MAX as u64)
                        && ioff <= ilen && (ilen - ioff) >= n
                        && ooff <= olen && (olen - ooff) >= n;
                    if !ok {
                        regs[*dst as usize] = Val::Int((-22i64) as u64);
                    } else if n == 0 {
                        regs[*dst as usize] = Val::Int(0);
                    } else {
                        let mut k32 = [0u8; 32];
                        k32.copy_from_slice(&heap.buf_col_slice(kid, 0)?[0..32]);
                        let mut n12 = [0u8; 12];
                        n12.copy_from_slice(&heap.buf_col_slice(nid, 0)?[0..12]);
                        let mut buf = heap.buf_col_slice(iid, 0)?[ioff as usize..(ioff + n) as usize].to_vec();
                        chacha20_xor_sw(&k32, &n12, ctr, &mut buf);
                        let out_s = heap.buf_col_slice_mut(oid, 0)?;
                        out_s[ooff as usize..(ooff + n) as usize].copy_from_slice(&buf);
                        regs[*dst as usize] = Val::Int(n);
                    }
                }
                MirInst::Poly1305Blocks { dst, st, data, off, blocks, hibit, .. } => {
                    let Val::Buf { id: st_id, len: st_len, .. } = regs[*st as usize] else { return Err("Poly1305Blocks st non-buf".into()); };
                    let Val::Buf { id: d_id, len: d_len, .. } = regs[*data as usize] else { return Err("Poly1305Blocks data non-buf".into()); };
                    heap.check_buf_live(st_id)?;
                    heap.check_buf_live(d_id)?;
                    let doff = as_u64(&regs[*off as usize]);
                    let nblk = as_u64(&regs[*blocks as usize]);
                    let hb = as_u64(&regs[*hibit as usize]);
                    let bytes_need = nblk.checked_mul(16);
                    let ok = st_len >= 40
                        && hb <= 1
                        && nblk < (1u64 << 59)
                        && doff <= d_len
                        && bytes_need.is_some_and(|bn| (d_len - doff) >= bn);
                    if !ok {
                        regs[*dst as usize] = Val::Int((-22i64) as u64);
                    } else if nblk == 0 {
                        regs[*dst as usize] = Val::Int(0);
                    } else {
                        let st_b = heap.buf_col_slice(st_id, 0)?;
                        let mut h0 = u64::from_le_bytes(st_b[0..8].try_into().unwrap());
                        let mut h1 = u64::from_le_bytes(st_b[8..16].try_into().unwrap());
                        let mut h2 = u64::from_le_bytes(st_b[16..24].try_into().unwrap());
                        let r0 = u64::from_le_bytes(st_b[24..32].try_into().unwrap()) & 0x0ffffffc0fffffffu64;
                        let r1 = u64::from_le_bytes(st_b[32..40].try_into().unwrap()) & 0x0ffffffc0ffffffcu64;
                        let total_bytes = (nblk * 16) as usize;
                        let msg = heap.buf_col_slice(d_id, 0)?[doff as usize..doff as usize + total_bytes].to_vec();
                        poly1305_blocks_sw(&mut h0, &mut h1, &mut h2, r0, r1, &msg, hb);
                        let st_mut = heap.buf_col_slice_mut(st_id, 0)?;
                        st_mut[0..8].copy_from_slice(&h0.to_le_bytes());
                        st_mut[8..16].copy_from_slice(&h1.to_le_bytes());
                        st_mut[16..24].copy_from_slice(&h2.to_le_bytes());
                        regs[*dst as usize] = Val::Int(nblk);
                    }
                }
                MirInst::Crc32Slice { dst, seed, data, off, len, is_ieee, .. } => {
                    let Val::Buf { id: d_id, len: d_len, .. } = regs[*data as usize] else { return Err("Crc32Slice data non-buf".into()); };
                    heap.check_buf_live(d_id)?;
                    let mut c = as_u64(&regs[*seed as usize]) as u32;
                    let doff = as_u64(&regs[*off as usize]);
                    let n = as_u64(&regs[*len as usize]);
                    if doff > d_len || (d_len - doff) < n {
                        return Err("trap: crc32 slice out of bounds".into());
                    }
                    let slice = &heap.buf_col_slice(d_id, 0)?[doff as usize..(doff + n) as usize];
                    if *is_ieee {
                        for &b in slice {
                            c ^= b as u32;
                            for _ in 0..8 {
                                c = if (c & 1) != 0 { (c >> 1) ^ 0xEDB8_8320u32 } else { c >> 1 };
                            }
                        }
                    } else {
                        for &b in slice {
                            c = crc32c_sw_u8(c, b);
                        }
                    }
                    regs[*dst as usize] = Val::Int(c as u64);
                }
                MirInst::AeadChaCha20Poly1305 {
                    dst, key, key_off, nonce, nonce_off, aad, aad_off, aad_len,
                    inp, in_off, len, out, out_off, tag, tag_off, is_open, ..
                } => {
                    let Val::Buf { id: kid, len: klen, .. } = regs[*key as usize] else { return Err("Aead key non-buf".into()); };
                    let Val::Buf { id: nid, len: nlen, .. } = regs[*nonce as usize] else { return Err("Aead nonce non-buf".into()); };
                    let Val::Buf { id: aid, len: alen_buf, .. } = regs[*aad as usize] else { return Err("Aead aad non-buf".into()); };
                    let Val::Buf { id: iid, len: ilen, .. } = regs[*inp as usize] else { return Err("Aead inp non-buf".into()); };
                    let Val::Buf { id: oid, len: olen, .. } = regs[*out as usize] else { return Err("Aead out non-buf".into()); };
                    let Val::Buf { id: tid, len: tlen, .. } = regs[*tag as usize] else { return Err("Aead tag non-buf".into()); };
                    heap.check_buf_live(kid)?;
                    heap.check_buf_live(nid)?;
                    heap.check_buf_live(aid)?;
                    heap.check_buf_live(iid)?;
                    heap.check_buf_live(oid)?;
                    heap.check_buf_live(tid)?;
                    let koff = as_u64(&regs[*key_off as usize]);
                    let noff = as_u64(&regs[*nonce_off as usize]);
                    let aoff = as_u64(&regs[*aad_off as usize]);
                    let alen = as_u64(&regs[*aad_len as usize]);
                    let ioff = as_u64(&regs[*in_off as usize]);
                    let n = as_u64(&regs[*len as usize]);
                    let ooff = as_u64(&regs[*out_off as usize]);
                    let toff = as_u64(&regs[*tag_off as usize]);
                    let ok = koff <= klen && (klen - koff) >= 32
                        && noff <= nlen && (nlen - noff) >= 12
                        && aoff <= alen_buf && (alen_buf - aoff) >= alen
                        && ioff <= ilen && (ilen - ioff) >= n
                        && ooff <= olen && (olen - ooff) >= n
                        && toff <= tlen && (tlen - toff) >= 16
                        && n <= (i64::MAX as u64);
                    if !ok {
                        regs[*dst as usize] = Val::Int((-22i64) as u64);
                    } else {
                        let mut k32 = [0u8; 32];
                        k32.copy_from_slice(&heap.buf_col_slice(kid, 0)?[koff as usize..koff as usize + 32]);
                        let mut n12 = [0u8; 12];
                        n12.copy_from_slice(&heap.buf_col_slice(nid, 0)?[noff as usize..noff as usize + 12]);
                        let aad_bytes = heap.buf_col_slice(aid, 0)?[aoff as usize..(aoff + alen) as usize].to_vec();
                        let in_bytes = heap.buf_col_slice(iid, 0)?[ioff as usize..(ioff + n) as usize].to_vec();

                        let mut otk = [0u8; 64];
                        chacha20_xor_sw(&k32, &n12, 0, &mut otk);
                        let poly_aead_sw = |ct_bytes: &[u8]| -> [u8; 16] {
                            let r0 = u64::from_le_bytes(otk[0..8].try_into().unwrap()) & 0x0ffffffc0fffffffu64;
                            let r1 = u64::from_le_bytes(otk[8..16].try_into().unwrap()) & 0x0ffffffc0ffffffcu64;
                            let (mut h0, mut h1, mut h2) = (0u64, 0u64, 0u64);
                            let mut feed_padded = |bytes: &[u8]| {
                                let full = bytes.len() & !15;
                                if full > 0 {
                                    poly1305_blocks_sw(&mut h0, &mut h1, &mut h2, r0, r1, &bytes[..full], 1);
                                }
                                let rem = bytes.len() - full;
                                if rem > 0 {
                                    let mut blk = [0u8; 16];
                                    blk[..rem].copy_from_slice(&bytes[full..]);
                                    poly1305_blocks_sw(&mut h0, &mut h1, &mut h2, r0, r1, &blk, 1);
                                }
                            };
                            feed_padded(&aad_bytes);
                            feed_padded(ct_bytes);
                            let mut lens_blk = [0u8; 16];
                            lens_blk[0..8].copy_from_slice(&(aad_bytes.len() as u64).to_le_bytes());
                            lens_blk[8..16].copy_from_slice(&(ct_bytes.len() as u64).to_le_bytes());
                            poly1305_blocks_sw(&mut h0, &mut h1, &mut h2, r0, r1, &lens_blk, 1);

                            // Finalize mod 2^130 - 5 + pad
                            let q = h2 >> 2;
                            let (nh0, c0) = h0.overflowing_add(q.wrapping_mul(5));
                            let (nh1, c1) = h1.overflowing_add(c0 as u64);
                            let nh2 = (h2 & 3).wrapping_add(c1 as u64);
                            let (g0, gc0) = nh0.overflowing_add(5);
                            let (g1, gc1) = nh1.overflowing_add(gc0 as u64);
                            let g2 = nh2.wrapping_add(gc1 as u64).wrapping_sub(4);
                            let mask = (g2 >> 63).wrapping_sub(1);
                            let f0 = (nh0 & !mask) | (g0 & mask);
                            let f1 = (nh1 & !mask) | (g1 & mask);
                            let p0 = u64::from_le_bytes(otk[16..24].try_into().unwrap());
                            let p1 = u64::from_le_bytes(otk[24..32].try_into().unwrap());
                            let (t0, tc) = f0.overflowing_add(p0);
                            let t1 = f1.wrapping_add(p1).wrapping_add(tc as u64);
                            let mut out_tag = [0u8; 16];
                            out_tag[0..8].copy_from_slice(&t0.to_le_bytes());
                            out_tag[8..16].copy_from_slice(&t1.to_le_bytes());
                            out_tag
                        };

                        if !*is_open {
                            let mut ct = in_bytes;
                            if !ct.is_empty() {
                                chacha20_xor_sw(&k32, &n12, 1, &mut ct);
                            }
                            let computed_tag = poly_aead_sw(&ct);
                            heap.buf_col_slice_mut(oid, 0)?[ooff as usize..(ooff + n) as usize].copy_from_slice(&ct);
                            heap.buf_col_slice_mut(tid, 0)?[toff as usize..toff as usize + 16].copy_from_slice(&computed_tag);
                            regs[*dst as usize] = Val::Int(n);
                        } else {
                            let expected_tag = heap.buf_col_slice(tid, 0)?[toff as usize..toff as usize + 16].to_vec();
                            let computed_tag = poly_aead_sw(&in_bytes);
                            let mut diff = 0u8;
                            for i in 0..16 { diff |= expected_tag[i] ^ computed_tag[i]; }
                            if diff != 0 {
                                // v0.10 (M6): Resolve root backing buffers so overlapping sub-slice views
                                // match native physical-address non-zeroing semantics identically!
                                let (r_out, b_out) = heap.resolve_root(oid)?;
                                let (r_in, b_in) = heap.resolve_root(iid)?;
                                let o_start = (b_out as u64).saturating_add(ooff);
                                let i_start = (b_in as u64).saturating_add(ioff);
                                let disjoint = r_out != r_in
                                    || o_start.saturating_add(n) <= i_start
                                    || i_start.saturating_add(n) <= o_start;
                                if disjoint && n > 0 {
                                    heap.buf_col_slice_mut(oid, 0)?[ooff as usize..(ooff + n) as usize].fill(0);
                                }
                                regs[*dst as usize] = Val::Int(0);
                            } else {
                                let mut pt = in_bytes;
                                if !pt.is_empty() {
                                    chacha20_xor_sw(&k32, &n12, 1, &mut pt);
                                }
                                heap.buf_col_slice_mut(oid, 0)?[ooff as usize..(ooff + n) as usize].copy_from_slice(&pt);
                                regs[*dst as usize] = Val::Int(1);
                            }
                        }
                    }
                }
                MirInst::Call { dst, callee, args: cargs, .. } => {
                    if cur_depth >= config.max_recursion_depth {
                        return Err(format!("recursion limit exceeded (depth {})", config.max_recursion_depth));
                    }
                    let call_args: Vec<Val> = cargs.iter().map(|r| regs[*r as usize].clone()).collect();
                    for a in &call_args {
                        if let Val::Buf { id, .. } = a { heap.check_buf_live(*id)?; }
                    }
                    let callee_fn = module.funcs.iter().find(|f| f.name == *callee)
                        .ok_or_else(|| format!("function '{}' not found", callee))?;
                    if call_args.len() != callee_fn.params.len() {
                        return Err(format!("arity mismatch for '{}': expected {}, got {}", callee, callee_fn.params.len(), call_args.len()));
                    }
                    let caller_inout_vregs: Vec<(usize, VReg, bool)> = cargs.iter().enumerate().map(|(idx, &arg_vr)| {
                        let is_val_inout = callee_fn.params.get(idx)
                            .is_some_and(|p| p.is_inout && is_value_inout_ty(&p.ty));
                        (idx, arg_vr, is_val_inout)
                    }).collect();
                    let next_frame = make_eval_frame(callee_fn, call_args, *dst, caller_inout_vregs);
                    frames.push(next_frame);
                }
            }
        } else {
            steps += 1;
            if steps > config.max_steps { return Err("step limit exceeded in RefEval".into()); }
            match &block.term {
                MirTerm::Goto(t) => {
                    cur.bb = *t as usize;
                    cur.ip = 0;
                }
                MirTerm::Branch { cond, then_bb, else_bb } => {
                    let take = match cur.regs[*cond as usize] { Val::Bool(b) => b, Val::Int(i) => i != 0, _ => false };
                    cur.bb = if take { *then_bb as usize } else { *else_bb as usize };
                    cur.ip = 0;
                }
                MirTerm::Return(r) => {
                    let rv = r.map(|x| cur.regs[x as usize].clone()).unwrap_or(Val::Void);
                    if let Val::Buf { id, .. } = &rv { heap.check_buf_live(*id)?; }
                    let finished = frames.pop().expect("EvalFrame present");
                    if let Some(parent) = frames.last_mut() {
                        for (pi, arg_vr, is_val_inout) in finished.caller_inout_vregs {
                            if let Some(new_val) = finished.frame_args.get(pi) {
                                if is_val_inout || matches!(new_val, Val::Agg(_)) {
                                    parent.regs[arg_vr as usize] = new_val.clone();
                                }
                            }
                        }
                        if let Some(d) = finished.caller_dst {
                            parent.regs[d as usize] = rv;
                        }
                    } else {
                        return Ok(rv);
                    }
                }
                MirTerm::Trap(msg) => return Err(format!("trap: {}", msg)),
            }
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

const SHA256_K_SW: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress_sw(h: &mut [u32; 8], msg: &[u8]) {
    let mut w = [0u32; 64];
    for blk in msg.chunks_exact(64) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([blk[i * 4], blk[i * 4 + 1], blk[i * 4 + 2], blk[i * 4 + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K_SW[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
}

#[inline]
fn chacha_qr_sw(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]); s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]); s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]); s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]); s[b] = (s[b] ^ s[c]).rotate_left(7);
}

fn chacha20_xor_sw(key: &[u8; 32], nonce: &[u8; 12], mut ctr: u32, data: &mut [u8]) {
    let mut init = [0u32; 16];
    init[0] = 0x61707865;
    init[1] = 0x3320646e;
    init[2] = 0x79622d32;
    init[3] = 0x6b206574;
    for i in 0..8 {
        init[4 + i] = u32::from_le_bytes([key[i * 4], key[i * 4 + 1], key[i * 4 + 2], key[i * 4 + 3]]);
    }
    for i in 0..3 {
        init[13 + i] = u32::from_le_bytes([nonce[i * 4], nonce[i * 4 + 1], nonce[i * 4 + 2], nonce[i * 4 + 3]]);
    }
    let mut ks = [0u8; 64];
    for chunk in data.chunks_mut(64) {
        init[12] = ctr;
        let mut x = init;
        for _ in 0..10 {
            chacha_qr_sw(&mut x, 0, 4, 8, 12);
            chacha_qr_sw(&mut x, 1, 5, 9, 13);
            chacha_qr_sw(&mut x, 2, 6, 10, 14);
            chacha_qr_sw(&mut x, 3, 7, 11, 15);
            chacha_qr_sw(&mut x, 0, 5, 10, 15);
            chacha_qr_sw(&mut x, 1, 6, 11, 12);
            chacha_qr_sw(&mut x, 2, 7, 8, 13);
            chacha_qr_sw(&mut x, 3, 4, 9, 14);
        }
        for i in 0..16 {
            let w = x[i].wrapping_add(init[i]).to_le_bytes();
            ks[i * 4..i * 4 + 4].copy_from_slice(&w);
        }
        for (b, k) in chunk.iter_mut().zip(ks.iter()) {
            *b ^= *k;
        }
        ctr = ctr.wrapping_add(1);
    }
}

fn poly1305_blocks_sw(h0: &mut u64, h1: &mut u64, h2: &mut u64, r0: u64, r1: u64, msg: &[u8], hibit: u64) {
    let s1 = r1.wrapping_add(r1 >> 2);
    // Normalize arbitrary incoming h2 to <= 4 unconditionally (matches x86-64 entry pre-carry!)
    let q_init = *h2 >> 2;
    let p_init = (q_init as u128) * 5u128;
    let (n0, c0) = h0.overflowing_add(p_init as u64);
    let (n1a, c1a) = h1.overflowing_add((p_init >> 64) as u64);
    let (n1, c1b) = n1a.overflowing_add(c0 as u64);
    *h0 = n0;
    *h1 = n1;
    *h2 = (*h2 & 3).wrapping_add((c1a as u64) + (c1b as u64));

    for blk in msg.chunks_exact(16) {
        let m0 = u64::from_le_bytes(blk[0..8].try_into().unwrap());
        let m1 = u64::from_le_bytes(blk[8..16].try_into().unwrap());
        let (a0, ca0) = h0.overflowing_add(m0);
        let (a1t, ca1a) = h1.overflowing_add(m1);
        let (a1, ca1b) = a1t.overflowing_add(ca0 as u64);
        let a2 = h2.wrapping_add(hibit).wrapping_add((ca1a as u64) + (ca1b as u64));

        let d0 = (a0 as u128) * (r0 as u128) + (a1 as u128) * (s1 as u128);
        let d1 = (a0 as u128) * (r1 as u128)
            + (a1 as u128) * (r0 as u128)
            + (a2 as u128) * (s1 as u128)
            + (d0 >> 64);
        let d2 = (a2 as u128) * (r0 as u128) + (d1 >> 64);
        let d2_u64 = d2 as u64;
        let q = d2_u64 >> 2;
        let q5 = q.wrapping_mul(5);
        let (f0, fc0) = (d0 as u64).overflowing_add(q5);
        let (f1, fc1) = (d1 as u64).overflowing_add(fc0 as u64);
        *h0 = f0;
        *h1 = f1;
        *h2 = (d2_u64 & 3).wrapping_add(fc1 as u64);
    }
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
    let shift_mask = match ty {
        PrimType::U8 => 7,
        PrimType::I32 | PrimType::U32 => 31,
        _ => 63,
    };
    let res = match op {
        BinOp::Add | BinOp::AddWrap => Val::Int(mask_int(a.wrapping_add(b), ty)),
        BinOp::Sub | BinOp::SubWrap => Val::Int(mask_int(a.wrapping_sub(b), ty)),
        BinOp::Mul | BinOp::MulWrap => Val::Int(mask_int(a.wrapping_mul(b), ty)),
        BinOp::Div => {
            if b == 0 { return Err("division by zero".into()); }
            if ty == PrimType::I32 {
                if (a as i32) == i32::MIN && (b as i32) == -1 { return Err("i32 signed division overflow".into()); }
                Val::Int(((a as i32).wrapping_div(b as i32)) as u32 as u64)
            } else if ty == PrimType::I64 {
                if (a as i64) == i64::MIN && (b as i64) == -1 { return Err("i64 signed division overflow".into()); }
                Val::Int(((a as i64).wrapping_div(b as i64)) as u64)
            } else { Val::Int(mask_int(a / b, ty)) }
        }
        BinOp::Rem => {
            if b == 0 { return Err("rem by zero".into()); }
            if ty == PrimType::I32 {
                if (a as i32) == i32::MIN && (b as i32) == -1 { return Err("i32 signed rem overflow".into()); }
                Val::Int(((a as i32).wrapping_rem(b as i32)) as u32 as u64)
            } else if ty == PrimType::I64 {
                if (a as i64) == i64::MIN && (b as i64) == -1 { return Err("i64 signed rem overflow".into()); }
                Val::Int(((a as i64).wrapping_rem(b as i64)) as u64)
            } else { Val::Int(mask_int(a % b, ty)) }
        }
        BinOp::BitAnd => if ty == PrimType::Bool { Val::Bool((a & b) != 0) } else { Val::Int(mask_int(a & b, ty)) },
        BinOp::BitOr => if ty == PrimType::Bool { Val::Bool((a | b) != 0) } else { Val::Int(mask_int(a | b, ty)) },
        BinOp::BitXor => if ty == PrimType::Bool { Val::Bool((a ^ b) != 0) } else { Val::Int(mask_int(a ^ b, ty)) },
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
    // F05: Identity casts FIRST, then exact bit-for-bit agreement with x86 cvttss2si64/cvttsd2si64 + movsxd!
    if from == to {
        return match to {
            PrimType::F32 => Val::F32(as_f32(v)),
            PrimType::F64 => Val::F64(as_f64(v)),
            PrimType::Bool => Val::Bool(as_u64(v) != 0),
            PrimType::Void => Val::Void,
            _ => Val::Int(mask_int(as_u64(v), to)),
        };
    }
    let float_to_i64_x86 = |x: f64| -> u64 {
        if x.is_nan() || x < (i64::MIN as f64) || x >= 9223372036854775808.0_f64 {
            i64::MIN as u64
        } else {
            (x as i64) as u64
        }
    };
    match (from, to) {
        (PrimType::F32, PrimType::F64) => Val::F64(as_f32(v) as f64),
        (PrimType::F64, PrimType::F32) => Val::F32(as_f64(v) as f32),
        (PrimType::F32, _) => Val::Int(mask_int(float_to_i64_x86(as_f32(v) as f64), to)),
        (PrimType::F64, _) => Val::Int(mask_int(float_to_i64_x86(as_f64(v)), to)),
        (PrimType::I32, PrimType::F32) => Val::F32((as_u64(v) as u32 as i32) as f32),
        (PrimType::I32, PrimType::F64) => Val::F64((as_u64(v) as u32 as i32) as f64),
        (PrimType::I64, PrimType::F32) => Val::F32((as_u64(v) as i64) as f32),
        (PrimType::I64, PrimType::F64) => Val::F64((as_u64(v) as i64) as f64),
        (_, PrimType::F32) => Val::F32(mask_int(as_u64(v), from) as f32),
        (_, PrimType::F64) => Val::F64(mask_int(as_u64(v), from) as f64),
        (PrimType::I32, PrimType::I64 | PrimType::U64) => Val::Int(((as_u64(v) as u32 as i32) as i64) as u64),
        (f_ty, PrimType::Bool) if f_ty.is_int() => Val::Bool(mask_int(as_u64(v), from) != 0),
        _ => Val::Int(mask_int(as_u64(v), to)),
    }
}

/// F05: Exact horizontal sum order matching x86 `hsum_f32_ymm` (8-lane) and `hsum_f32_zmm` (16-lane).
fn hsum_f32_exact(v: &[f32]) -> f32 {
    if v.len() == 8 {
        let t = [v[0] + v[4], v[1] + v[5], v[2] + v[6], v[3] + v[7]];
        (t[0] + t[1]) + (t[2] + t[3])
    } else if v.len() == 16 {
        let mut t = [v[0], v[1], v[2], v[3]];
        for q in 1..4 {
            for j in 0..4 {
                t[j] += v[q * 4 + j];
            }
        }
        (t[0] + t[1]) + (t[2] + t[3])
    } else {
        v.iter().copied().sum()
    }
}

/// F05: Exact horizontal max order matching x86 `hmax_f32_ymm` (8-lane) and `hmax_f32_zmm` (16-lane).
fn hmax_f32_exact(v: &[f32]) -> f32 {
    if v.len() == 8 {
        let t = [
            fast_max_f32(v[0], v[4]), fast_max_f32(v[1], v[5]),
            fast_max_f32(v[2], v[6]), fast_max_f32(v[3], v[7]),
        ];
        let p0 = fast_max_f32(t[0], t[2]);
        let p1 = fast_max_f32(t[1], t[3]);
        fast_max_f32(p0, p1)
    } else if v.len() == 16 {
        let mut t = [v[0], v[1], v[2], v[3]];
        for q in 1..4 {
            for j in 0..4 {
                t[j] = fast_max_f32(t[j], v[q * 4 + j]);
            }
        }
        let p0 = fast_max_f32(t[0], t[2]);
        let p1 = fast_max_f32(t[1], t[3]);
        fast_max_f32(p0, p1)
    } else {
        v.iter().copied().fold(f32::NEG_INFINITY, fast_max_f32)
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
        (Val::SimdF32(a), Val::SimdF32(b)) if a.len() == b.len() => Ok(match op {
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
        (Val::SimdU32(a), Val::SimdU32(b)) if a.len() == b.len() => Ok(match op {
            SimdOp::Add => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_add(*y)).collect()),
            SimdOp::Sub => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_sub(*y)).collect()),
            SimdOp::Mul => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x.wrapping_mul(*y)).collect()),
            SimdOp::BitAnd => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x & y).collect()),
            SimdOp::BitOr => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x | y).collect()),
            SimdOp::BitXor => Val::SimdU32(a.iter().zip(b).map(|(x, y)| x ^ y).collect()),
            _ => return Err("unsupported u32 simd op".into()),
        }),
        (Val::SimdU64(a), Val::SimdU64(b)) if a.len() == b.len() => Ok(match op {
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

fn checked_slice<'a>(b: &'a [u8], idx: usize, sz: usize) -> Result<&'a [u8], String> {
    let off = idx.checked_mul(sz).ok_or("byte offset mul overflow")?;
    let end = off.checked_add(sz).ok_or("byte offset add overflow")?;
    b.get(off..end).ok_or_else(|| format!("byte read OOB {}..{} > {}", off, end, b.len()))
}
fn checked_slice_mut<'a>(b: &'a mut [u8], idx: usize, sz: usize) -> Result<&'a mut [u8], String> {
    let off = idx.checked_mul(sz).ok_or("byte offset mul overflow")?;
    let end = off.checked_add(sz).ok_or("byte offset add overflow")?;
    let blen = b.len();
    b.get_mut(off..end).ok_or_else(|| format!("byte write OOB {}..{} > {}", off, end, blen))
}

fn read_u32(b: &[u8], idx: usize) -> Result<u32, String> {
    let s = checked_slice(b, idx, 4)?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}
fn read_u64(b: &[u8], idx: usize) -> Result<u64, String> {
    let s = checked_slice(b, idx, 8)?;
    Ok(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}
fn read_f32(b: &[u8], idx: usize) -> Result<f32, String> { Ok(f32::from_bits(read_u32(b, idx)?)) }
fn read_f64(b: &[u8], idx: usize) -> Result<f64, String> { Ok(f64::from_bits(read_u64(b, idx)?)) }
fn write_u32(b: &mut [u8], idx: usize, v: u32) -> Result<(), String> {
    checked_slice_mut(b, idx, 4)?.copy_from_slice(&v.to_le_bytes());
    Ok(())
}
fn write_u64(b: &mut [u8], idx: usize, v: u64) -> Result<(), String> {
    checked_slice_mut(b, idx, 8)?.copy_from_slice(&v.to_le_bytes());
    Ok(())
}
fn write_f32(b: &mut [u8], idx: usize, v: f32) -> Result<(), String> { write_u32(b, idx, v.to_bits()) }
fn write_f64(b: &mut [u8], idx: usize, v: f64) -> Result<(), String> { write_u64(b, idx, v.to_bits()) }

fn read_prim(b: &[u8], idx: usize, ty: PrimType) -> Result<Val, String> {
    Ok(match ty {
        PrimType::U8 => Val::Int(checked_slice(b, idx, 1)?[0] as u64),
        PrimType::Bool => Val::Bool(checked_slice(b, idx, 1)?[0] != 0),
        PrimType::I32 | PrimType::U32 => Val::Int(read_u32(b, idx)? as u64),
        PrimType::I64 | PrimType::U64 => Val::Int(read_u64(b, idx)?),
        PrimType::F32 => Val::F32(read_f32(b, idx)?),
        PrimType::F64 => Val::F64(read_f64(b, idx)?),
        PrimType::Void => Val::Void,
    })
}

fn write_prim(b: &mut [u8], idx: usize, ty: PrimType, val: &Val) -> Result<(), String> {
    match ty {
        PrimType::U8 | PrimType::Bool => { checked_slice_mut(b, idx, 1)?[0] = as_u64(val) as u8; Ok(()) }
        PrimType::I32 | PrimType::U32 => write_u32(b, idx, as_u64(val) as u32),
        PrimType::I64 | PrimType::U64 => write_u64(b, idx, as_u64(val)),
        PrimType::F32 => write_f32(b, idx, as_f32(val)),
        PrimType::F64 => write_f64(b, idx, as_f64(val)),
        PrimType::Void => Ok(()),
    }
}

fn read_u8_slice_exact(val: &Val, heap: &EvalHeap) -> Result<Vec<u8>, String> {
    let Val::Buf { id, len, .. } = *val else { return Err("OS call expects Slice<u8>".into()); };
    heap.check_buf_live(id)?;
    let bytes = heap.buf_col_slice(id, 0)?;
    let n = len as usize;
    if n > bytes.len() { return Err("OS slice view OOB".into()); }
    Ok(bytes[..n].to_vec())
}

fn eval_os_call(op: OsOp, oargs: &[VReg], regs: &[Val], heap: &mut EvalHeap) -> Result<Val, String> {
    const EINVAL: i64 = -22;
    const ENOENT: i64 = -2;
    match op {
        OsOp::ArgCount => Ok(Val::Int(heap.os.args.len() as u64)),
        OsOp::ArgLen => {
            let idx = as_u64(&regs[oargs[0] as usize]) as usize;
            let len = heap.os.args.get(idx).map(|a| a.len() as u64).unwrap_or(0);
            Ok(Val::Int(len))
        }
        OsOp::ArgCopy => {
            let idx = as_u64(&regs[oargs[0] as usize]) as usize;
            let Val::Buf { id, len, .. } = regs[oargs[1] as usize] else { return Err("arg_copy expects MutSlice<u8>".into()); };
            heap.check_buf_live(id)?;
            let Some(arg_bytes) = heap.os.args.get(idx).cloned() else {
                return Ok(Val::Int(EINVAL as u64));
            };
            let n = arg_bytes.len().min(len as usize);
            let dst = heap.buf_col_slice_mut(id, 0)?;
            dst[..n].copy_from_slice(&arg_bytes[..n]);
            Ok(Val::Int(n as i64 as u64))
        }
        OsOp::ReadFile => {
            let path = read_u8_slice_exact(&regs[oargs[0] as usize], heap)?;
            if path.is_empty() || path.len() >= 4096 || path.contains(&0) {
                return Ok(Val::Int(EINVAL as u64));
            }
            let Val::Buf { id, len, .. } = regs[oargs[1] as usize] else { return Err("read_file expects MutSlice<u8>".into()); };
            heap.check_buf_live(id)?;
            let content = if let Some(v) = heap.os.vfs.get(&path) {
                v.clone()
            } else if heap.os.allow_host_fs {
                let pstr = std::str::from_utf8(&path).map_err(|_| "non-utf8 path".to_string())?;
                match std::fs::read(pstr) {
                    Ok(bytes) => bytes,
                    Err(_) => return Ok(Val::Int(ENOENT as u64)),
                }
            } else {
                return Ok(Val::Int(ENOENT as u64));
            };
            let n = content.len().min(len as usize);
            let dst = heap.buf_col_slice_mut(id, 0)?;
            dst[..n].copy_from_slice(&content[..n]);
            Ok(Val::Int(n as i64 as u64))
        }
        OsOp::WriteFile => {
            let path = read_u8_slice_exact(&regs[oargs[0] as usize], heap)?;
            if path.is_empty() || path.len() >= 4096 || path.contains(&0) {
                return Ok(Val::Int(EINVAL as u64));
            }
            let data = read_u8_slice_exact(&regs[oargs[1] as usize], heap)?;
            let n = data.len() as i64;
            if heap.os.allow_host_fs {
                let pstr = std::str::from_utf8(&path).map_err(|_| "non-utf8 path".to_string())?;
                if std::fs::write(pstr, &data).is_err() {
                    return Ok(Val::Int(ENOENT as u64));
                }
            } else {
                heap.os.vfs.insert(path, data);
            }
            Ok(Val::Int(n as u64))
        }
        OsOp::StdoutWrite => {
            let data = read_u8_slice_exact(&regs[oargs[0] as usize], heap)?;
            let n = data.len() as i64;
            heap.os.stdout.extend_from_slice(&data);
            Ok(Val::Int(n as u64))
        }
        OsOp::StderrWrite => {
            let data = read_u8_slice_exact(&regs[oargs[0] as usize], heap)?;
            let n = data.len() as i64;
            heap.os.stderr.extend_from_slice(&data);
            Ok(Val::Int(n as u64))
        }
        OsOp::Exit => {
            let code = as_u64(&regs[oargs[0] as usize]) as i32;
            heap.os.exit_code = Some(code);
            Ok(Val::Void)
        }
        OsOp::MonotonicMs => {
            Ok(Val::Int(heap.os.monotonic_ms))
        }
        OsOp::SleepMs => {
            let ms = as_u64(&regs[oargs[0] as usize]);
            heap.os.monotonic_ms = heap.os.monotonic_ms.saturating_add(ms);
            Ok(Val::Int(0))
        }
        OsOp::StdinReadTimeout => {
            let timeout_ms = as_u64(&regs[oargs[0] as usize]);
            let Val::Buf { id, len, .. } = regs[oargs[1] as usize] else {
                return Err("stdin_read_timeout expects MutSlice<u8>".into());
            };
            heap.check_buf_live(id)?;
            let avail = heap.os.stdin_buf.len().saturating_sub(heap.os.stdin_pos);
            if avail == 0 {
                heap.os.monotonic_ms = heap.os.monotonic_ms.saturating_add(timeout_ms);
                return Ok(Val::Int(0));
            }
            let n = avail.min(len as usize);
            let start = heap.os.stdin_pos;
            let bytes = heap.os.stdin_buf[start..start + n].to_vec();
            heap.os.stdin_pos += n;
            let dst = heap.buf_col_slice_mut(id, 0)?;
            dst[..n].copy_from_slice(&bytes);
            Ok(Val::Int(n as i64 as u64))
        }
        OsOp::StdinRaw => {
            let on = match regs[oargs[0] as usize] {
                Val::Bool(b) => b,
                Val::Int(v) => v != 0,
                _ => false,
            };
            heap.os.stdin_raw = on;
            Ok(Val::Int(0))
        }
        OsOp::MonotonicNs => {
            if heap.os.monotonic_ns == 0 {
                heap.os.monotonic_ns = 1_000_000;
            }
            heap.os.monotonic_ns = heap.os.monotonic_ns.saturating_add(1000);
            Ok(Val::Int(heap.os.monotonic_ns))
        }
        OsOp::UdpBind => {
            const EADDRINUSE: i64 = -98;
            let ipv4_host = as_u64(&regs[oargs[0] as usize]) as u32;
            let port_raw = as_u64(&regs[oargs[1] as usize]);
            let sockbuf_bytes = as_u64(&regs[oargs[2] as usize]) as u32;
            let reuseport = match regs[oargs[3] as usize] {
                Val::Bool(b) => b,
                Val::Int(v) => v != 0,
                _ => false,
            };
            if port_raw > 65535 {
                return Ok(Val::Int(EINVAL as u64));
            }
            let bound_port: u16 = if port_raw == 0 {
                if heap.os.next_ephemeral_port < 40000 {
                    heap.os.next_ephemeral_port = 40000;
                }
                let mut cand = heap.os.next_ephemeral_port;
                let mut tries = 0u32;
                while heap.os.udp_sockets.values().any(|s| s.port == cand) {
                    cand = if cand == 65000 { 40000 } else { cand + 1 };
                    tries += 1;
                    if tries > 25000 {
                        return Ok(Val::Int(EADDRINUSE as u64));
                    }
                }
                heap.os.next_ephemeral_port = if cand == 65000 { 40000 } else { cand + 1 };
                cand
            } else {
                let p = port_raw as u16;
                let conflict = heap.os.udp_sockets.values().any(|s| {
                    s.port == p
                        && (s.ipv4_host == ipv4_host || s.ipv4_host == 0 || ipv4_host == 0)
                        && !(reuseport && s.reuseport)
                });
                if conflict {
                    return Ok(Val::Int(EADDRINUSE as u64));
                }
                p
            };
            if heap.os.next_fd < 100 {
                heap.os.next_fd = 100;
            }
            let fd = heap.os.next_fd;
            heap.os.next_fd += 1;
            heap.os.udp_sockets.insert(
                fd,
                VirtualUdpSocket {
                    ipv4_host,
                    port: bound_port,
                    reuseport,
                    sockbuf_bytes,
                    rx_queue: VecDeque::new(),
                },
            );
            Ok(Val::Int(fd as u64))
        }
        OsOp::UdpLocalPort => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            match heap.os.udp_sockets.get(&fd) {
                Some(sock) => Ok(Val::Int(sock.port as u64)),
                None => Ok(Val::Int(EBADF as u64)),
            }
        }
        OsOp::UdpSendTo => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: buf_len, .. } = regs[oargs[1] as usize] else {
                return Err("udp_sendto expects Slice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            let send_len = as_u64(&regs[oargs[2] as usize]);
            let peer_ip_port = as_u64(&regs[oargs[3] as usize]);
            let Some(src_sock) = heap.os.udp_sockets.get(&fd) else {
                return Ok(Val::Int(EBADF as u64));
            };
            let src_ip = if src_sock.ipv4_host == 0 { 0x7F00_0001u32 } else { src_sock.ipv4_host };
            let src_peer = ((src_ip as u64) << 32) | (src_sock.port as u64);
            let dst_ip = (peer_ip_port >> 32) as u32;
            let dst_port = (peer_ip_port & 0xFFFF) as u16;
            if send_len > buf_len || dst_port == 0 {
                return Ok(Val::Int(EINVAL as u64));
            }
            let raw = heap.buf_col_slice(bid, 0)?;
            let n = send_len as usize;
            if n > raw.len() {
                return Ok(Val::Int(EINVAL as u64));
            }
            let payload = raw[..n].to_vec();
            deliver_virtual_udp(&mut heap.os, src_peer, dst_ip, dst_port, payload);
            Ok(Val::Int(send_len))
        }
        OsOp::UdpRecvFrom => {
            const EBADF: i64 = -9;
            const EAGAIN: i64 = -11;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: buf_len, .. } = regs[oargs[1] as usize] else {
                return Err("udp_recvfrom expects MutSlice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            let Val::Buf { id: pid, len: peer_len, .. } = regs[oargs[2] as usize] else {
                return Err("udp_recvfrom expects MutSlice<u64>".into());
            };
            heap.check_buf_live(pid)?;
            if peer_len < 1 {
                return Ok(Val::Int(EINVAL as u64));
            }
            let Some(sock) = heap.os.udp_sockets.get_mut(&fd) else {
                return Ok(Val::Int(EBADF as u64));
            };
            let Some((src_peer, payload)) = sock.rx_queue.pop_front() else {
                return Ok(Val::Int(EAGAIN as u64));
            };
            let n = payload.len().min(buf_len as usize);
            {
                let dst = heap.buf_col_slice_mut(bid, 0)?;
                if n > dst.len() {
                    return Ok(Val::Int(EINVAL as u64));
                }
                dst[..n].copy_from_slice(&payload[..n]);
            }
            {
                let pbuf = heap.buf_col_slice_mut(pid, 0)?;
                write_u64(pbuf, 0, src_peer)?;
            }
            Ok(Val::Int(n as i64 as u64))
        }
        OsOp::UdpSendMmsg => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: aid, len: arena_len, .. } = regs[oargs[1] as usize] else {
                return Err("udp_sendmmsg expects Slice<u8>".into());
            };
            heap.check_buf_live(aid)?;
            let stride = as_u64(&regs[oargs[2] as usize]);
            let Val::Buf { id: lid, len: lens_len, .. } = regs[oargs[3] as usize] else {
                return Err("udp_sendmmsg expects Slice<u64>".into());
            };
            heap.check_buf_live(lid)?;
            let Val::Buf { id: pid, len: peers_len, .. } = regs[oargs[4] as usize] else {
                return Err("udp_sendmmsg expects Slice<u64>".into());
            };
            heap.check_buf_live(pid)?;
            let count = as_u64(&regs[oargs[5] as usize]);
            let Some(src_sock) = heap.os.udp_sockets.get(&fd) else {
                return Ok(Val::Int(EBADF as u64));
            };
            let src_ip = if src_sock.ipv4_host == 0 { 0x7F00_0001u32 } else { src_sock.ipv4_host };
            let src_peer = ((src_ip as u64) << 32) | (src_sock.port as u64);
            // Carbon Grill fail-closed invariants:
            if count > 64 || count > lens_len || count > peers_len {
                return Ok(Val::Int(EINVAL as u64));
            }
            let Some(total_bytes) = stride.checked_mul(count) else {
                return Ok(Val::Int(EINVAL as u64));
            };
            if total_bytes > arena_len {
                return Ok(Val::Int(EINVAL as u64));
            }
            if count == 0 {
                return Ok(Val::Int(0));
            }
            let cnt = count as usize;
            let mut pkts: Vec<(u32, u16, Vec<u8>)> = Vec::with_capacity(cnt);
            {
                let arena_bytes = heap.buf_col_slice(aid, 0)?;
                let lens_bytes = heap.buf_col_slice(lid, 0)?;
                let peers_bytes = heap.buf_col_slice(pid, 0)?;
                if (total_bytes as usize) > arena_bytes.len() {
                    return Ok(Val::Int(EINVAL as u64));
                }
                for i in 0..cnt {
                    let pkt_len = read_u64(lens_bytes, i)?;
                    let pkt_peer = read_u64(peers_bytes, i)?;
                    let dst_ip = (pkt_peer >> 32) as u32;
                    let dst_port = (pkt_peer & 0xFFFF) as u16;
                    if pkt_len > stride || dst_port == 0 {
                        return Ok(Val::Int(EINVAL as u64));
                    }
                    let base = (i as u64).checked_mul(stride).ok_or("sendmmsg offset overflow")? as usize;
                    let end = base.checked_add(pkt_len as usize).ok_or("sendmmsg end overflow")?;
                    let slice = arena_bytes.get(base..end).ok_or("sendmmsg arena OOB")?;
                    pkts.push((dst_ip, dst_port, slice.to_vec()));
                }
            }
            for (dst_ip, dst_port, payload) in pkts {
                deliver_virtual_udp(&mut heap.os, src_peer, dst_ip, dst_port, payload);
            }
            Ok(Val::Int(count))
        }
        OsOp::UdpRecvMmsg => {
            const EBADF: i64 = -9;
            const EAGAIN: i64 = -11;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: aid, len: arena_len, .. } = regs[oargs[1] as usize] else {
                return Err("udp_recvmmsg expects MutSlice<u8>".into());
            };
            heap.check_buf_live(aid)?;
            let stride = as_u64(&regs[oargs[2] as usize]);
            let Val::Buf { id: lid, len: out_lens_len, .. } = regs[oargs[3] as usize] else {
                return Err("udp_recvmmsg expects MutSlice<u64>".into());
            };
            heap.check_buf_live(lid)?;
            let Val::Buf { id: pid, len: out_peers_len, .. } = regs[oargs[4] as usize] else {
                return Err("udp_recvmmsg expects MutSlice<u64>".into());
            };
            heap.check_buf_live(pid)?;
            let max_count = as_u64(&regs[oargs[5] as usize]);
            if !heap.os.udp_sockets.contains_key(&fd) {
                return Ok(Val::Int(EBADF as u64));
            }
            // Carbon Grill fail-closed invariants:
            if max_count > 64 || max_count > out_lens_len || max_count > out_peers_len {
                return Ok(Val::Int(EINVAL as u64));
            }
            let Some(total_bytes) = stride.checked_mul(max_count) else {
                return Ok(Val::Int(EINVAL as u64));
            };
            if total_bytes > arena_len {
                return Ok(Val::Int(EINVAL as u64));
            }
            if max_count == 0 {
                return Ok(Val::Int(0));
            }
            let mut popped: Vec<(u64, Vec<u8>)> = Vec::new();
            if let Some(sock) = heap.os.udp_sockets.get_mut(&fd) {
                for _ in 0..(max_count as usize) {
                    if let Some(pkt) = sock.rx_queue.pop_front() {
                        popped.push(pkt);
                    } else {
                        break;
                    }
                }
            }
            if popped.is_empty() {
                return Ok(Val::Int(EAGAIN as u64));
            }
            let got = popped.len();
            for (i, (src_peer, payload)) in popped.into_iter().enumerate() {
                let n = payload.len().min(stride as usize);
                let base = (i as u64).checked_mul(stride).ok_or("recvmmsg offset overflow")? as usize;
                let end = base.checked_add(n).ok_or("recvmmsg end overflow")?;
                {
                    let dst = heap.buf_col_slice_mut(aid, 0)?;
                    if end > dst.len() {
                        return Ok(Val::Int(EINVAL as u64));
                    }
                    dst[base..end].copy_from_slice(&payload[..n]);
                }
                {
                    let lbuf = heap.buf_col_slice_mut(lid, 0)?;
                    write_u64(lbuf, i, n as u64)?;
                }
                {
                    let pbuf = heap.buf_col_slice_mut(pid, 0)?;
                    write_u64(pbuf, i, src_peer)?;
                }
            }
            Ok(Val::Int(got as i64 as u64))
        }
        OsOp::UdpPoll => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let timeout_us = as_u64(&regs[oargs[1] as usize]);
            let Some(sock) = heap.os.udp_sockets.get(&fd) else {
                return Ok(Val::Int(EBADF as u64));
            };
            if !sock.rx_queue.is_empty() {
                Ok(Val::Int(1))
            } else {
                if heap.os.monotonic_ns == 0 {
                    heap.os.monotonic_ns = 1_000_000;
                }
                heap.os.monotonic_ns = heap.os.monotonic_ns.saturating_add(timeout_us.saturating_mul(1000));
                Ok(Val::Int(0))
            }
        }
        OsOp::FdClose => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            if heap.os.udp_sockets.remove(&fd).is_some()
                || heap.os.tcp_listeners.remove(&fd).is_some()
                || heap.os.epolls.remove(&fd).is_some()
            {
                for ep in heap.os.epolls.values_mut() { ep.interests.remove(&fd); }
                Ok(Val::Int(0))
            } else if let Some(conn) = heap.os.tcp_conns.remove(&fd) {
                if let Some(pfd) = conn.peer_fd {
                    if let Some(peer) = heap.os.tcp_conns.get_mut(&pfd) {
                        peer.peer_closed = true;
                        peer.peer_fd = None;
                    }
                }
                for ep in heap.os.epolls.values_mut() { ep.interests.remove(&fd); }
                Ok(Val::Int(0))
            } else if let Some(pe) = heap.os.pipe_ends.remove(&fd) {
                if let Some(pb) = heap.os.pipes.get_mut(&pe.pipe_id) {
                    if pe.is_write { pb.wr_open = false; } else { pb.rd_open = false; }
                    if !pb.rd_open && !pb.wr_open { heap.os.pipes.remove(&pe.pipe_id); }
                }
                for ep in heap.os.epolls.values_mut() { ep.interests.remove(&fd); }
                Ok(Val::Int(0))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::Fork => {
            if heap.os.next_pid < 10001 {
                heap.os.next_pid = 10001;
            }
            let pid = heap.os.next_pid;
            heap.os.next_pid += 1;
            heap.os.child_pids.insert(pid, 0);
            Ok(Val::Int(pid as u64))
        }
        OsOp::WaitPid => {
            const ECHILD: i64 = -10;
            let pid = as_u64(&regs[oargs[0] as usize]) as i64;
            if pid == -1 {
                if let Some((&first_pid, _)) = heap.os.child_pids.iter().next() {
                    let status = heap.os.child_pids.remove(&first_pid).unwrap_or(0);
                    Ok(Val::Int(status as u64))
                } else {
                    Ok(Val::Int(ECHILD as u64))
                }
            } else if let Some(status) = heap.os.child_pids.remove(&pid) {
                Ok(Val::Int(status as u64))
            } else {
                Ok(Val::Int(ECHILD as u64))
            }
        }
        OsOp::RealtimeSec => {
            if heap.os.realtime_sec == 0 {
                heap.os.realtime_sec = 1_766_500_000;
            }
            Ok(Val::Int(heap.os.realtime_sec))
        }
        OsOp::GetRandom => {
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[0] as usize] else {
                return Err("getrandom expects MutSlice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            let req_len = as_u64(&regs[oargs[1] as usize]);
            if req_len > blen {
                return Ok(Val::Int(EINVAL as u64));
            }
            if heap.os.rng_state == 0 {
                heap.os.rng_state = 0x9E37_79B9_7F4A_7C15u64;
            }
            let mut st = heap.os.rng_state;
            let dst = heap.buf_col_slice_mut(bid, 0)?;
            for i in 0..(req_len as usize) {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15u64);
                let mut z = st;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
                z = z ^ (z >> 31);
                dst[i] = (z & 0xFF) as u8;
            }
            heap.os.rng_state = st;
            Ok(Val::Int(req_len))
        }
        OsOp::TcpListen => {
            const EADDRINUSE: i64 = -98;
            let Val::Buf { id: ip_id, len: ip_len, .. } = regs[oargs[0] as usize] else {
                return Err("tcp_listen expects Slice<u8>".into());
            };
            heap.check_buf_live(ip_id)?;
            let port_raw = as_u64(&regs[oargs[1] as usize]);
            let _backlog = as_u64(&regs[oargs[2] as usize]);
            let reuseport = match regs[oargs[3] as usize] { Val::Bool(b) => b, Val::Int(v) => v != 0, _ => false };
            if (ip_len != 4 && ip_len != 16) || port_raw > 65535 {
                return Ok(Val::Int(EINVAL as u64));
            }
            let ip_bytes = heap.buf_col_slice(ip_id, 0)?[..ip_len as usize].to_vec();
            let bound_port: u16 = if port_raw == 0 {
                if heap.os.next_ephemeral_port < 40000 { heap.os.next_ephemeral_port = 40000; }
                let mut cand = heap.os.next_ephemeral_port;
                let mut tries = 0u32;
                while heap.os.tcp_listeners.values().any(|s| s.port == cand) {
                    cand = if cand == 65000 { 40000 } else { cand + 1 };
                    tries += 1;
                    if tries > 25000 { return Ok(Val::Int(EADDRINUSE as u64)); }
                }
                heap.os.next_ephemeral_port = if cand == 65000 { 40000 } else { cand + 1 };
                cand
            } else {
                let p = port_raw as u16;
                let conflict = heap.os.tcp_listeners.values().any(|s| s.port == p && !(reuseport && s.reuseport));
                if conflict { return Ok(Val::Int(EADDRINUSE as u64)); }
                p
            };
            if heap.os.next_fd < 100 { heap.os.next_fd = 100; }
            let fd = heap.os.next_fd;
            heap.os.next_fd += 1;
            heap.os.tcp_listeners.insert(fd, VirtualTcpListener {
                ip: ip_bytes,
                port: bound_port,
                reuseport,
                accept_queue: VecDeque::new(),
            });
            Ok(Val::Int(fd as u64))
        }
        OsOp::TcpAccept => {
            const EBADF: i64 = -9;
            const EAGAIN: i64 = -11;
            let lfd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: pid, len: plen, .. } = regs[oargs[1] as usize] else {
                return Err("tcp_accept expects MutSlice<u8>".into());
            };
            heap.check_buf_live(pid)?;
            let Some(listener) = heap.os.tcp_listeners.get_mut(&lfd) else {
                return Ok(Val::Int(EBADF as u64));
            };
            let Some(cfd) = listener.accept_queue.pop_front() else {
                return Ok(Val::Int(EAGAIN as u64));
            };
            if plen >= 20 {
                if let Some(conn) = heap.os.tcp_conns.get(&cfd) {
                    let ip_clone = conn.peer_ip.clone();
                    let pport = conn.peer_port;
                    let dst = heap.buf_col_slice_mut(pid, 0)?;
                    for b in dst[..20].iter_mut() { *b = 0; }
                    dst[0] = if ip_clone.len() == 16 { 6 } else { 4 };
                    dst[2] = (pport >> 8) as u8;
                    dst[3] = (pport & 0xFF) as u8;
                    dst[4..4 + ip_clone.len()].copy_from_slice(&ip_clone);
                }
            }
            Ok(Val::Int(cfd as u64))
        }
        OsOp::TcpConnect => {
            const ECONNREFUSED: i64 = -111;
            let Val::Buf { id: ip_id, len: ip_len, .. } = regs[oargs[0] as usize] else {
                return Err("tcp_connect expects Slice<u8>".into());
            };
            let Val::Buf { id: bip_id, len: bip_len, .. } = regs[oargs[2] as usize] else {
                return Err("tcp_connect bind_ip expects Slice<u8>".into());
            };
            heap.check_buf_live(ip_id)?;
            heap.check_buf_live(bip_id)?;
            let port_raw = as_u64(&regs[oargs[1] as usize]);
            let bind_port = as_u64(&regs[oargs[3] as usize]);
            let _flags = as_u64(&regs[oargs[4] as usize]);
            if (ip_len != 4 && ip_len != 16) || port_raw == 0 || port_raw > 65535 || bind_port > 65535
                || (bip_len != 0 && bip_len != ip_len)
            {
                return Ok(Val::Int(EINVAL as u64));
            }
            let dst_ip = heap.buf_col_slice(ip_id, 0)?[..ip_len as usize].to_vec();
            let dst_port = port_raw as u16;
            let listener_fd = heap.os.tcp_listeners.iter()
                .find(|(_, l)| l.port == dst_port && l.ip.len() == dst_ip.len())
                .map(|(&fd, _)| fd);
            let Some(lfd) = listener_fd else {
                return Ok(Val::Int(ECONNREFUSED as u64));
            };
            if heap.os.next_fd < 100 { heap.os.next_fd = 100; }
            if heap.os.next_ephemeral_port < 40000 { heap.os.next_ephemeral_port = 40000; }
            let cfd = heap.os.next_fd; heap.os.next_fd += 1;
            let sfd = heap.os.next_fd; heap.os.next_fd += 1;
            let lport = if bind_port > 0 { bind_port as u16 } else {
                let p = heap.os.next_ephemeral_port;
                heap.os.next_ephemeral_port = if p == 65000 { 40000 } else { p + 1 };
                p
            };
            heap.os.tcp_conns.insert(cfd, VirtualTcpConn {
                local_port: lport,
                peer_ip: dst_ip.clone(),
                peer_port: dst_port,
                peer_fd: Some(sfd),
                rx_buf: VecDeque::new(),
                wr_closed: false,
                peer_closed: false,
            });
            heap.os.tcp_conns.insert(sfd, VirtualTcpConn {
                local_port: dst_port,
                peer_ip: dst_ip,
                peer_port: lport,
                peer_fd: Some(cfd),
                rx_buf: VecDeque::new(),
                wr_closed: false,
                peer_closed: false,
            });
            if let Some(l) = heap.os.tcp_listeners.get_mut(&lfd) {
                l.accept_queue.push_back(sfd);
            }
            Ok(Val::Int(cfd as u64))
        }
        OsOp::TcpBindDevice => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[1] as usize] else {
                return Err("tcp_bind_device expects Slice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            if blen >= 32 { return Ok(Val::Int(EINVAL as u64)); }
            if heap.os.tcp_conns.contains_key(&fd) || heap.os.tcp_listeners.contains_key(&fd) || heap.os.udp_sockets.contains_key(&fd) {
                Ok(Val::Int(0))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpLocalPort => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            if let Some(l) = heap.os.tcp_listeners.get(&fd) {
                Ok(Val::Int(l.port as u64))
            } else if let Some(c) = heap.os.tcp_conns.get(&fd) {
                Ok(Val::Int(c.local_port as u64))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpGetError => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            if heap.os.tcp_conns.contains_key(&fd) || heap.os.tcp_listeners.contains_key(&fd) {
                Ok(Val::Int(0))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpRead => {
            const EBADF: i64 = -9;
            const EAGAIN: i64 = -11;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[1] as usize] else {
                return Err("tcp_read expects MutSlice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            let off = as_u64(&regs[oargs[2] as usize]);
            let req = as_u64(&regs[oargs[3] as usize]);
            if off > blen || (blen - off) < req {
                return Ok(Val::Int(EINVAL as u64));
            }
            if let Some(conn) = heap.os.tcp_conns.get_mut(&fd) {
                if conn.rx_buf.is_empty() {
                    return Ok(Val::Int(if conn.peer_closed { 0 } else { EAGAIN as u64 }));
                }
                let n = conn.rx_buf.len().min(req as usize);
                let mut tmp = Vec::with_capacity(n);
                for _ in 0..n { tmp.push(conn.rx_buf.pop_front().unwrap()); }
                let dst = heap.buf_col_slice_mut(bid, 0)?;
                dst[off as usize..off as usize + n].copy_from_slice(&tmp);
                Ok(Val::Int(n as u64))
            } else if let Some(pe) = heap.os.pipe_ends.get(&fd).cloned() {
                if pe.is_write { return Ok(Val::Int(EBADF as u64)); }
                let Some(pb) = heap.os.pipes.get_mut(&pe.pipe_id) else { return Ok(Val::Int(0)); };
                if pb.buf.is_empty() {
                    return Ok(Val::Int(if !pb.wr_open { 0 } else { EAGAIN as u64 }));
                }
                let n = pb.buf.len().min(req as usize);
                let mut tmp = Vec::with_capacity(n);
                for _ in 0..n { tmp.push(pb.buf.pop_front().unwrap()); }
                let dst = heap.buf_col_slice_mut(bid, 0)?;
                dst[off as usize..off as usize + n].copy_from_slice(&tmp);
                Ok(Val::Int(n as u64))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpWrite => {
            const EBADF: i64 = -9;
            const EPIPE: i64 = -32;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[1] as usize] else {
                return Err("tcp_write expects Slice<u8>".into());
            };
            heap.check_buf_live(bid)?;
            let off = as_u64(&regs[oargs[2] as usize]);
            let req = as_u64(&regs[oargs[3] as usize]);
            if off > blen || (blen - off) < req {
                return Ok(Val::Int(EINVAL as u64));
            }
            let data = heap.buf_col_slice(bid, 0)?[off as usize..(off + req) as usize].to_vec();
            if let Some(conn) = heap.os.tcp_conns.get(&fd) {
                if conn.wr_closed || conn.peer_closed { return Ok(Val::Int(EPIPE as u64)); }
                let Some(pfd) = conn.peer_fd else { return Ok(Val::Int(EPIPE as u64)); };
                if let Some(peer) = heap.os.tcp_conns.get_mut(&pfd) {
                    peer.rx_buf.extend(data);
                    Ok(Val::Int(req))
                } else {
                    Ok(Val::Int(EPIPE as u64))
                }
            } else if let Some(pe) = heap.os.pipe_ends.get(&fd).cloned() {
                if !pe.is_write { return Ok(Val::Int(EBADF as u64)); }
                let Some(pb) = heap.os.pipes.get_mut(&pe.pipe_id) else { return Ok(Val::Int(EPIPE as u64)); };
                if !pb.rd_open { return Ok(Val::Int(EPIPE as u64)); }
                pb.buf.extend(data);
                Ok(Val::Int(req))
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpWritev2 => {
            const EBADF: i64 = -9;
            const EPIPE: i64 = -32;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: b1, len: bl1, .. } = regs[oargs[1] as usize] else { return Err("tcp_writev2 b1".into()); };
            let o1 = as_u64(&regs[oargs[2] as usize]);
            let l1 = as_u64(&regs[oargs[3] as usize]);
            let Val::Buf { id: b2, len: bl2, .. } = regs[oargs[4] as usize] else { return Err("tcp_writev2 b2".into()); };
            let o2 = as_u64(&regs[oargs[5] as usize]);
            let l2 = as_u64(&regs[oargs[6] as usize]);
            heap.check_buf_live(b1)?;
            heap.check_buf_live(b2)?;
            if o1 > bl1 || (bl1 - o1) < l1 || o2 > bl2 || (bl2 - o2) < l2 {
                return Ok(Val::Int(EINVAL as u64));
            }
            let mut data = Vec::with_capacity((l1 + l2) as usize);
            data.extend_from_slice(&heap.buf_col_slice(b1, 0)?[o1 as usize..(o1 + l1) as usize]);
            data.extend_from_slice(&heap.buf_col_slice(b2, 0)?[o2 as usize..(o2 + l2) as usize]);
            let total = l1 + l2;
            if let Some(conn) = heap.os.tcp_conns.get(&fd) {
                if conn.wr_closed || conn.peer_closed { return Ok(Val::Int(EPIPE as u64)); }
                let Some(pfd) = conn.peer_fd else { return Ok(Val::Int(EPIPE as u64)); };
                if let Some(peer) = heap.os.tcp_conns.get_mut(&pfd) {
                    peer.rx_buf.extend(data);
                    Ok(Val::Int(total))
                } else {
                    Ok(Val::Int(EPIPE as u64))
                }
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::TcpShutdownWr => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let pfd = if let Some(c) = heap.os.tcp_conns.get_mut(&fd) {
                c.wr_closed = true;
                c.peer_fd
            } else {
                return Ok(Val::Int(EBADF as u64));
            };
            if let Some(p) = pfd {
                if let Some(peer) = heap.os.tcp_conns.get_mut(&p) {
                    peer.peer_closed = true;
                }
            }
            Ok(Val::Int(0))
        }
        OsOp::TcpInfo => {
            const EBADF: i64 = -9;
            let fd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[1] as usize] else {
                return Err("tcp_info expects MutSlice<u64>".into());
            };
            heap.check_buf_live(bid)?;
            if blen < 6 { return Ok(Val::Int(EINVAL as u64)); }
            if !heap.os.tcp_conns.contains_key(&fd) { return Ok(Val::Int(EBADF as u64)); }
            let dst = heap.buf_col_slice_mut(bid, 0)?;
            write_u64(dst, 0, 500)?;        // tcpi_rtt = 500 us
            write_u64(dst, 1, 50)?;         // tcpi_rttvar = 50 us
            write_u64(dst, 2, 10)?;         // tcpi_snd_cwnd = 10
            write_u64(dst, 3, 0)?;          // tcpi_total_retrans = 0
            write_u64(dst, 4, 450)?;        // tcpi_min_rtt = 450 us
            write_u64(dst, 5, 10_000_000)?; // tcpi_delivery_rate = 10 MB/s
            Ok(Val::Int(0))
        }
        OsOp::EpollCreate => {
            if heap.os.next_fd < 100 { heap.os.next_fd = 100; }
            let fd = heap.os.next_fd;
            heap.os.next_fd += 1;
            heap.os.epolls.insert(fd, VirtualEpoll::default());
            Ok(Val::Int(fd as u64))
        }
        OsOp::EpollCtl => {
            const EBADF: i64 = -9;
            const ENOENT: i64 = -2;
            let epfd = as_u64(&regs[oargs[0] as usize]) as i64;
            let op = as_u64(&regs[oargs[1] as usize]) as u32;
            let fd = as_u64(&regs[oargs[2] as usize]) as i64;
            let events = as_u64(&regs[oargs[3] as usize]) as u32;
            let data = as_u64(&regs[oargs[4] as usize]);
            let Some(ep) = heap.os.epolls.get_mut(&epfd) else { return Ok(Val::Int(EBADF as u64)); };
            match op {
                1 => { ep.interests.insert(fd, (events, data)); Ok(Val::Int(0)) } // EPOLL_CTL_ADD
                2 => { if ep.interests.remove(&fd).is_some() { Ok(Val::Int(0)) } else { Ok(Val::Int(ENOENT as u64)) } } // EPOLL_CTL_DEL
                3 => { ep.interests.insert(fd, (events, data)); Ok(Val::Int(0)) } // EPOLL_CTL_MOD
                _ => Ok(Val::Int(EINVAL as u64)),
            }
        }
        OsOp::EpollWait => {
            const EBADF: i64 = -9;
            let epfd = as_u64(&regs[oargs[0] as usize]) as i64;
            let Val::Buf { id: ev_id, len: ev_len, .. } = regs[oargs[1] as usize] else { return Err("epoll_wait ev".into()); };
            let Val::Buf { id: da_id, len: da_len, .. } = regs[oargs[2] as usize] else { return Err("epoll_wait data".into()); };
            heap.check_buf_live(ev_id)?;
            heap.check_buf_live(da_id)?;
            let max_ev = as_u64(&regs[oargs[3] as usize]);
            let timeout_ms = as_u64(&regs[oargs[4] as usize]) as i64;
            if max_ev > 128 || max_ev > ev_len || max_ev > da_len { return Ok(Val::Int(EINVAL as u64)); }
            let Some(ep) = heap.os.epolls.get(&epfd).cloned() else { return Ok(Val::Int(EBADF as u64)); };
            let mut ready: Vec<(u32, u64)> = Vec::new();
            for (&fd, &(mask, data)) in &ep.interests {
                if ready.len() >= max_ev as usize { break; }
                let mut rev = 0u32;
                if let Some(l) = heap.os.tcp_listeners.get(&fd) {
                    if !l.accept_queue.is_empty() && (mask & 1) != 0 { rev |= 1; }
                } else if let Some(c) = heap.os.tcp_conns.get(&fd) {
                    if (!c.rx_buf.is_empty() || c.peer_closed) && (mask & 1) != 0 { rev |= 1; }
                    if !c.wr_closed && (mask & 4) != 0 { rev |= 4; }
                } else if let Some(u) = heap.os.udp_sockets.get(&fd) {
                    if !u.rx_queue.is_empty() && (mask & 1) != 0 { rev |= 1; }
                }
                if rev != 0 { ready.push((rev, data)); }
            }
            if ready.is_empty() && timeout_ms > 0 {
                heap.os.monotonic_ms = heap.os.monotonic_ms.saturating_add(timeout_ms as u64);
                heap.os.monotonic_ns = heap.os.monotonic_ns.saturating_add((timeout_ms as u64).saturating_mul(1_000_000));
            }
            for (i, &(rev, data)) in ready.iter().enumerate() {
                {
                    let eb = heap.buf_col_slice_mut(ev_id, 0)?;
                    let off = i * 4;
                    eb[off..off + 4].copy_from_slice(&rev.to_le_bytes());
                }
                {
                    let db = heap.buf_col_slice_mut(da_id, 0)?;
                    write_u64(db, i, data)?;
                }
            }
            Ok(Val::Int(ready.len() as u64))
        }
        OsOp::Pipe2 => {
            let Val::Buf { id: bid, len: blen, .. } = regs[oargs[0] as usize] else {
                return Err("pipe2 expects MutSlice<i64>".into());
            };
            heap.check_buf_live(bid)?;
            if blen < 2 { return Ok(Val::Int(EINVAL as u64)); }
            if heap.os.next_fd < 100 { heap.os.next_fd = 100; }
            let rfd = heap.os.next_fd; heap.os.next_fd += 1;
            let wfd = heap.os.next_fd; heap.os.next_fd += 1;
            let pid = heap.os.next_pipe_id; heap.os.next_pipe_id += 1;
            heap.os.pipes.insert(pid, VirtualPipeBuf { buf: VecDeque::new(), rd_open: true, wr_open: true });
            heap.os.pipe_ends.insert(rfd, VirtualPipeEnd { is_write: false, pipe_id: pid });
            heap.os.pipe_ends.insert(wfd, VirtualPipeEnd { is_write: true, pipe_id: pid });
            let dst = heap.buf_col_slice_mut(bid, 0)?;
            write_u64(dst, 0, rfd as u64)?;
            write_u64(dst, 1, wfd as u64)?;
            Ok(Val::Int(0))
        }
        OsOp::Splice => {
            const EBADF: i64 = -9;
            const EAGAIN: i64 = -11;
            const EPIPE: i64 = -32;
            let fd_in = as_u64(&regs[oargs[0] as usize]) as i64;
            let fd_out = as_u64(&regs[oargs[1] as usize]) as i64;
            let req = as_u64(&regs[oargs[2] as usize]) as usize;
            let _flags = as_u64(&regs[oargs[3] as usize]);
            // Read up to `req` bytes from fd_in (TCP conn or pipe read-end), write to fd_out (pipe write-end or TCP conn)
            let chunk: Vec<u8> = if let Some(c) = heap.os.tcp_conns.get_mut(&fd_in) {
                if c.rx_buf.is_empty() {
                    return Ok(Val::Int(if c.peer_closed { 0 } else { EAGAIN as u64 }));
                }
                let n = c.rx_buf.len().min(req);
                (0..n).map(|_| c.rx_buf.pop_front().unwrap()).collect()
            } else if let Some(pe) = heap.os.pipe_ends.get(&fd_in).cloned() {
                if pe.is_write { return Ok(Val::Int(EBADF as u64)); }
                let Some(pb) = heap.os.pipes.get_mut(&pe.pipe_id) else { return Ok(Val::Int(0)); };
                if pb.buf.is_empty() {
                    return Ok(Val::Int(if !pb.wr_open { 0 } else { EAGAIN as u64 }));
                }
                let n = pb.buf.len().min(req);
                (0..n).map(|_| pb.buf.pop_front().unwrap()).collect()
            } else {
                return Ok(Val::Int(EBADF as u64));
            };
            let n = chunk.len() as u64;
            if let Some(pe) = heap.os.pipe_ends.get(&fd_out).cloned() {
                if !pe.is_write { return Ok(Val::Int(EBADF as u64)); }
                let Some(pb) = heap.os.pipes.get_mut(&pe.pipe_id) else { return Ok(Val::Int(EPIPE as u64)); };
                if !pb.rd_open { return Ok(Val::Int(EPIPE as u64)); }
                pb.buf.extend(chunk);
                Ok(Val::Int(n))
            } else if let Some(c) = heap.os.tcp_conns.get(&fd_out) {
                if c.wr_closed || c.peer_closed { return Ok(Val::Int(EPIPE as u64)); }
                let Some(pfd) = c.peer_fd else { return Ok(Val::Int(EPIPE as u64)); };
                if let Some(peer) = heap.os.tcp_conns.get_mut(&pfd) {
                    peer.rx_buf.extend(chunk);
                    Ok(Val::Int(n))
                } else {
                    Ok(Val::Int(EPIPE as u64))
                }
            } else {
                Ok(Val::Int(EBADF as u64))
            }
        }
        OsOp::Kill => {
            const ESRCH: i64 = -3;
            let pid = as_u64(&regs[oargs[0] as usize]) as i64;
            let sig = as_u64(&regs[oargs[1] as usize]) as i64;
            if let Some(st) = heap.os.child_pids.get_mut(&pid) {
                if sig != 0 { *st = -sig; }
                Ok(Val::Int(0))
            } else {
                Ok(Val::Int(ESRCH as u64))
            }
        }
        OsOp::PinCpu => {
            const EINVAL: i64 = -22;
            let cpu_id = as_u64(&regs[oargs[0] as usize]) as u32;
            if cpu_id >= 1024 {
                Ok(Val::Int(EINVAL as u64))
            } else {
                Ok(Val::Int(0))
            }
        }
    }
}

fn deliver_virtual_udp(os: &mut OsHostState, src_peer: u64, dst_ip: u32, dst_port: u16, payload: Vec<u8>) {
    let targets: Vec<i64> = os.udp_sockets.iter()
        .filter(|(_, s)| s.port == dst_port && (s.ipv4_host == dst_ip || s.ipv4_host == 0 || dst_ip == 0))
        .map(|(&fd, _)| fd)
        .collect();
    if targets.is_empty() {
        return;
    }
    let rr = os.reuseport_rr.entry((dst_ip, dst_port)).or_insert(0);
    let chosen_fd = targets[*rr % targets.len()];
    *rr = rr.wrapping_add(1);
    if let Some(sock) = os.udp_sockets.get_mut(&chosen_fd) {
        sock.rx_queue.push_back((src_peer, payload));
    }
}
