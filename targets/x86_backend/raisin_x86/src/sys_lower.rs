// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! RSN-Z-012 / RSN-Z-013: Native x86-64 Linux Kernel-Mode Syscall, Slice Pointer,
//! Raw Volatile Memory, Monotonic Clock, Hardware Atomic, and Lexical Arena-Drop Lowering.

use raisin_core::abi_layout::TargetAbi;
use raisin_core::arena_drop::emit_x86_64_munmap_epilogue;
use raisin_core::atomics_rt::{encode_x86_64_atomic64, AtomicOrdering, AtomicRmwOp};
use raisin_core::os_sys::{generic_syscall_arity, syscall_abi_for};
use raisin_core::{MirFn, MirType, OsOp, VReg};

use crate::asm_x86::{Cond, Reg, X86Asm};
use super::FnLayout;

/// Linux x86-64 syscall argument register order (`nr` in `rax`, `a1..a6` in `rdi, rsi, rdx, r10, r8, r9`).
const SYSCALL_REGS: [Reg; 7] = [
    Reg::Rax,
    Reg::Rdi,
    Reg::Rsi,
    Reg::Rdx,
    Reg::R10,
    Reg::R8,
    Reg::R9,
];

/// Stage `args` safely onto a 16B-aligned temporary stack area (`64` bytes), then load them into
/// `target_regs[0..args.len()]` with zero register-move cycle clobbering.
/// Preserves all callee-saved registers (`rbx, rbp, r12..r15, rsp`).
fn stage_args_into_regs(
    asm: &mut X86Asm,
    layout: &FnLayout,
    args: &[VReg],
    target_regs: &[Reg],
) -> Result<(), String> {
    if args.len() > target_regs.len() || args.len() > 8 {
        return Err(format!("sys_lower: invalid staged arg count {}", args.len()));
    }
    if args.is_empty() {
        return Ok(());
    }
    asm.sub_ri32(Reg::Rsp, 64);
    for (i, &vr) in args.iter().enumerate() {
        // `Rax` is permanently reserved as scratch by regalloc, so reading into `Rax` never clobbers live VRegs.
        let r = layout.read_gpr(asm, vr, Reg::Rax);
        asm.mov_store64(Reg::Rsp, (i as i32) * 8, r);
    }
    for (i, &dst_reg) in target_regs.iter().take(args.len()).enumerate() {
        asm.mov_load64(dst_reg, Reg::Rsp, (i as i32) * 8);
    }
    asm.add_ri32(Reg::Rsp, 64);
    Ok(())
}

/// Lowers all RSN-Z-012 / RSN-Z-013 `OsOp` intrinsics into native Linux x86-64 machine code.
pub(super) fn emit_sys_os_call(
    asm: &mut X86Asm,
    layout: &FnLayout,
    f: &MirFn,
    op: OsOp,
    args: &[VReg],
    dst: Option<VReg>,
) -> Result<(), String> {
    let abi = syscall_abi_for(TargetAbi::X86_64SysV);

    if let Some(nargs) = generic_syscall_arity(op) {
        let expected = 1 + nargs;
        if args.len() != expected {
            return Err(format!("sys_lower: {:?} expects {} args, got {}", op, expected, args.len()));
        }
        // Stage [nr, a1..aN] onto stack, load into [rax, rdi, rsi, rdx, r10, r8, r9], execute `syscall`.
        stage_args_into_regs(asm, layout, args, &SYSCALL_REGS[..expected])?;
        asm.syscall();
        if let Some(d) = dst {
            layout.write_gpr(asm, d, Reg::Rax);
        }
        return Ok(());
    }

    match op {
        OsOp::SlicePtr | OsOp::MutSlicePtr => {
            let r = layout.read_gpr(asm, args[0], Reg::Rax);
            if r != Reg::Rax {
                asm.mov_rr(Reg::Rax, r);
            }
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::AddrOf => {
            match &f.vreg_types[args[0] as usize] {
                MirType::Struct(_) => {
                    let off = layout.slot_off[args[0] as usize];
                    asm.lea_disp(Reg::Rax, Reg::Rbp, off);
                }
                _ => {
                    let r = layout.read_gpr(asm, args[0], Reg::Rax);
                    if r != Reg::Rax {
                        asm.mov_rr(Reg::Rax, r);
                    }
                }
            }
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::SliceLen => {
            let &loff = layout
                .len_slot
                .get(&args[0])
                .ok_or_else(|| format!("sys_lower: SliceLen missing len_slot for v{}", args[0]))?;
            asm.mov_load64(Reg::Rax, Reg::Rbp, loff);
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::MmapFd => {
            if args.len() != 6 {
                return Err(format!("sys_lower: MmapFd expects 6 args, got {}", args.len()));
            }
            stage_args_into_regs(asm, layout, args, &SYSCALL_REGS[1..7])?;
            asm.mov_ri64(Reg::Rax, abi.sys_mmap);
            asm.syscall();
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::MunmapRaw => {
            if args.len() != 2 {
                return Err(format!("sys_lower: MunmapRaw expects 2 args, got {}", args.len()));
            }
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi, Reg::Rsi])?;
            asm.mov_ri64(Reg::Rax, abi.sys_munmap);
            asm.syscall();
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::MunmapSlice => {
            if args.len() != 1 {
                return Err("sys_lower: MunmapSlice expects 1 arg".to_string());
            }
            let ptr_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if ptr_r != Reg::Rdi {
                asm.mov_rr(Reg::Rdi, ptr_r);
            }
            let &loff = layout
                .len_slot
                .get(&args[0])
                .ok_or_else(|| format!("sys_lower: MunmapSlice missing len_slot for v{}", args[0]))?;
            asm.mov_load64(Reg::Rsi, Reg::Rbp, loff);
            let eb = f.vreg_types[args[0] as usize]
                .elem_prim()
                .map(|p| p.byte_size())
                .unwrap_or(1);
            match eb {
                2 => asm.shift_imm(4, Reg::Rsi, 1, true),
                4 => asm.shift_imm(4, Reg::Rsi, 2, true),
                8 => asm.shift_imm(4, Reg::Rsi, 3, true),
                _ => {}
            }
            asm.mov_ri64(Reg::Rax, abi.sys_munmap);
            asm.syscall();
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::MemLoadU8 | OsOp::MemLoadU16 | OsOp::MemLoadU32 | OsOp::MemLoadU64 => {
            let addr_r = layout.read_gpr(asm, args[0], Reg::Rdi);
            if addr_r != Reg::Rdi {
                asm.mov_rr(Reg::Rdi, addr_r);
            }
            match op {
                OsOp::MemLoadU8 => asm.movzx_load8_disp(Reg::Rax, Reg::Rdi, 0),
                OsOp::MemLoadU16 => asm.movzx_load16_disp(Reg::Rax, Reg::Rdi, 0),
                OsOp::MemLoadU32 => asm.mov_load32_disp(Reg::Rax, Reg::Rdi, 0),
                OsOp::MemLoadU64 => asm.mov_load64(Reg::Rax, Reg::Rdi, 0),
                _ => unreachable!(),
            }
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::MemStoreU8 | OsOp::MemStoreU16 | OsOp::MemStoreU32 | OsOp::MemStoreU64 => {
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi, Reg::Rsi])?;
            match op {
                OsOp::MemStoreU8 => asm.mov_store8_disp(Reg::Rdi, 0, Reg::Rsi),
                OsOp::MemStoreU16 => asm.mov_store16_disp(Reg::Rdi, 0, Reg::Rsi),
                OsOp::MemStoreU32 => asm.mov_store32_disp(Reg::Rdi, 0, Reg::Rsi),
                OsOp::MemStoreU64 => asm.mov_store64(Reg::Rdi, 0, Reg::Rsi),
                _ => unreachable!(),
            }
        }
        OsOp::ClockNs => {
            // SYS_clock_gettime(CLOCK_MONOTONIC = 1, &timespec) -> tv_sec * 1_000_000_000 + tv_nsec
            asm.sub_ri32(Reg::Rsp, 16);
            asm.mov_ri64(Reg::Rdi, 1);
            asm.mov_rr(Reg::Rsi, Reg::Rsp);
            asm.mov_ri64(Reg::Rax, abi.sys_clock_gettime);
            asm.syscall();
            asm.mov_load64(Reg::Rax, Reg::Rsp, 0); // tv_sec
            asm.mov_ri64(Reg::Rcx, 1_000_000_000);
            asm.imul_rr(Reg::Rax, Reg::Rcx, true);
            asm.mov_load64(Reg::Rcx, Reg::Rsp, 8); // tv_nsec
            asm.add_rr(Reg::Rax, Reg::Rcx);
            asm.add_ri32(Reg::Rsp, 16);
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::AtomicLoadI64 => {
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi])?;
            let bytes = encode_x86_64_atomic64(AtomicRmwOp::Load, AtomicOrdering::SeqCst)?;
            asm.emit_raw_bytes(&bytes);
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::AtomicStoreI64 => {
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi, Reg::Rsi])?;
            let bytes = encode_x86_64_atomic64(AtomicRmwOp::Store, AtomicOrdering::SeqCst)?;
            asm.emit_raw_bytes(&bytes);
        }
        OsOp::AtomicAddI64 => {
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi, Reg::Rsi])?;
            let bytes = encode_x86_64_atomic64(AtomicRmwOp::FetchAdd, AtomicOrdering::SeqCst)?;
            asm.emit_raw_bytes(&bytes);
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::AtomicCasI64 => {
            // encode_x86_64_atomic64(Cas): addr in rdi, expected in rax, desired in rsi -> prev in rax
            stage_args_into_regs(asm, layout, args, &[Reg::Rdi, Reg::Rax, Reg::Rsi])?;
            let bytes = encode_x86_64_atomic64(AtomicRmwOp::Cas, AtomicOrdering::SeqCst)?;
            asm.emit_raw_bytes(&bytes);
            if let Some(d) = dst {
                layout.write_gpr(asm, d, Reg::Rax);
            }
        }
        OsOp::AtomicFence => {
            let bytes = encode_x86_64_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst)?;
            asm.emit_raw_bytes(&bytes);
        }
        OsOp::ArenaDrop => {
            let ar_vr = args[0];
            if let Some(&hdr_off) = layout.arena_hdr_off.get(&ar_vr) {
                let bytes = emit_x86_64_munmap_epilogue(hdr_off);
                asm.emit_raw_bytes(&bytes);
            }
        }
        other => return Err(format!("sys_lower: unexpected non-sys OsOp {:?}", other)),
    }
    Ok(())
}

/// Emit guarded non-positive check for `os::sleep_ms(ms: i64 | u64)` so `ms <= 0` returns `0`
/// cleanly without invoking `SYS_nanosleep` with negative `tv_sec`.
pub(super) fn emit_sleep_ms_guarded(
    asm: &mut X86Asm,
    layout: &FnLayout,
    arg: VReg,
    dst: Option<VReg>,
) {
    const EINTR: i32 = -4;
    let abi = syscall_abi_for(TargetAbi::X86_64SysV);
    let ms_r = layout.read_gpr(asm, arg, Reg::Rax);
    if ms_r != Reg::Rax {
        asm.mov_rr(Reg::Rax, ms_r);
    }
    let ret_zero = asm.new_label();
    let done = asm.new_label();
    asm.cmp_ri32(Reg::Rax, 0);
    asm.jcc(Cond::Le, ret_zero);

    asm.sub_ri32(Reg::Rsp, 32); // [rsp+0..16]=req, [rsp+16..32]=rem
    asm.xor_rr32(Reg::Rdx, Reg::Rdx);
    asm.mov_ri64(Reg::Rcx, 1000);
    asm.div_r(Reg::Rcx, false, true); // rax = sec, rdx = rem_ms
    asm.mov_store64(Reg::Rsp, 0, Reg::Rax);
    asm.mov_ri64(Reg::Rcx, 1_000_000);
    asm.imul_rr(Reg::Rdx, Reg::Rcx, true);
    asm.mov_store64(Reg::Rsp, 8, Reg::Rdx);

    let lp = asm.new_label();
    let after_loop = asm.new_label();
    asm.bind_label(lp);
    asm.mov_rr(Reg::Rdi, Reg::Rsp);
    asm.lea_disp(Reg::Rsi, Reg::Rsp, 16);
    asm.mov_ri64(Reg::Rax, abi.sys_nanosleep);
    asm.syscall();
    asm.cmp_ri32(Reg::Rax, EINTR);
    asm.jcc(Cond::Ne, after_loop);
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 16);
    asm.mov_store64(Reg::Rsp, 0, Reg::Rcx);
    asm.mov_load64(Reg::Rcx, Reg::Rsp, 24);
    asm.mov_store64(Reg::Rsp, 8, Reg::Rcx);
    asm.jmp(lp);

    asm.bind_label(after_loop);
    asm.add_ri32(Reg::Rsp, 32);
    asm.jmp(done);

    asm.bind_label(ret_zero);
    asm.xor_rr32(Reg::Rax, Reg::Rax);

    asm.bind_label(done);
    if let Some(d) = dst {
        layout.write_gpr(asm, d, Reg::Rax);
    }
}

#[cfg(test)]
mod tests {
    use crate::asm_x86::CpuTarget;
    use crate::lower_x86::compile_module_x86;
    use raisin_core::compile_to_mir;
    use raisin_prove_opt::{optimize_module, prove_module, OptLevel};

    #[test]
    fn rsn_z_012_x86_emits_syscall_raw_mem_and_hardware_atomics() {
        let src = r#"
module x86_sys_test;

fn atomic_worker(addr: i64) -> i64 effect(mem) {
    os::atomic_store_i64(addr, 10i64);
    let old: i64 = os::atomic_add_i64(addr, 5i64);
    let cas: i64 = os::atomic_cas_i64(addr, 15i64, 42i64);
    os::atomic_fence();
    return os::atomic_load_i64(addr) +% old +% cas;
}

fn main() -> i64 effect(io) {
    let pid: i64 = os::syscall0(39i64);
    let p: i64 = os::mmap_fd(0i64, 4096i64, 3i64, 34i64, -1i64, 0i64);
    os::mem_store_u8(p, 171i64);
    os::mem_store_u16(p +% 2i64, 4660i64);
    os::mem_store_u32(p +% 4i64, 305419896i64);
    os::mem_store_u64(p +% 8i64, 1311768467463790320i64);
    let s: i64 = os::mem_load_u8(p) +% os::mem_load_u16(p +% 2i64)
        +% os::mem_load_u32(p +% 4i64) +% os::mem_load_u64(p +% 8i64);
    let a: i64 = atomic_worker(p +% 16i64);
    let t0: i64 = os::clock_ns();
    let _sl: i64 = os::sleep_ms(0i64);
    let _un: i64 = os::munmap_raw(p, 4096i64);
    return pid +% s +% a +% t0;
}
"#;
        let mut mir = compile_to_mir(src).expect("compile_to_mir");
        prove_module(&mut mir).expect("prove_module");
        let _ = optimize_module(&mut mir, OptLevel::O2);
        let compiled = compile_module_x86(&mir, CpuTarget::Avx2, OptLevel::O2).expect("compile_module_x86");
        // Verify real x86-64 `syscall` (0F 05), `lock xadd` (F0 48 0F C1), `lock cmpxchg` (F0 48 0F B1), `mfence` (0F AE F0)
        assert!(compiled.code.windows(2).any(|w| w == [0x0F, 0x05]), "missing syscall");
        assert!(compiled.code.windows(4).any(|w| w == [0xF0, 0x48, 0x0F, 0xC1]), "missing LOCK XADD");
        assert!(compiled.code.windows(4).any(|w| w == [0xF0, 0x48, 0x0F, 0xB1]), "missing LOCK CMPXCHG");
        assert!(compiled.code.windows(3).any(|w| w == [0x0F, 0xAE, 0xF0]), "missing MFENCE");
    }

    #[test]
    fn rsn_z_013_repr_c_packed_and_arena_drop_wiring() {
        let src = r#"
module x86_wiring_test;

@repr(C)
struct MixedC {
    a: u8,
    b: u32,
    c: u16,
    d: i8,
    e: u64,
    f: i16,
}

@repr(packed)
struct PackedWire {
    tag: u8,
    len: u16,
    addr: u64,
    crc: u32,
}

fn check_layout() -> i64 effect(io) {
    let sz_c: u64 = sizeof::<MixedC>();
    let off_b: u64 = offsetof::<MixedC>("b");
    let off_e: u64 = offsetof::<MixedC>("e");
    let sz_p: u64 = sizeof::<PackedWire>();
    let off_addr: u64 = offsetof::<PackedWire>("addr");
    arena ws(4096u64) {
        let mut buf: MutSlice<u16> = ws.alloc_slice::<u16>(8u64);
        buf[0] = 1000u16;
        return (sz_c +% off_b +% off_e +% sz_p +% off_addr +% (buf[0] as u64)) as i64;
    }
}
"#;
        let mut mir = compile_to_mir(src).expect("compile_to_mir");
        assert_eq!(mir.struct_layouts["MixedC"].byte_size, 32);
        assert_eq!(mir.struct_layouts["MixedC"].field_offsets, vec![0, 4, 8, 10, 16, 24]);
        assert_eq!(mir.struct_layouts["PackedWire"].byte_size, 15);
        assert_eq!(mir.struct_layouts["PackedWire"].field_offsets, vec![0, 1, 3, 11]);
        prove_module(&mut mir).expect("prove_module");
        let _ = optimize_module(&mut mir, OptLevel::O2);
        let compiled = compile_module_x86(&mir, CpuTarget::Avx2, OptLevel::O2).expect("compile_module_x86");
        // Verify SYS_munmap (`mov eax, 11; syscall` -> B8 0B 00 00 00 0F 05) from wired `arena_drop`
        assert!(
            compiled.code.windows(7).any(|w| w == [0xB8, 0x0B, 0x00, 0x00, 0x00, 0x0F, 0x05]),
            "missing wired arena_drop SYS_munmap epilogue"
        );
    }
}
