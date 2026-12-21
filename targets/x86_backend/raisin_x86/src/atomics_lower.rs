// SPDX-License-Identifier: LicenseRef-MITNC-1.0
//! x86-64 Hardware Atomics Lowering wired directly to `raisin_core::atomics_rt` (RSN-Z-014 / RSN-Z-004).
//! Provides `emit_x86_atomic_load`, `emit_x86_atomic_store`, `emit_x86_atomic_xadd` (`LOCK XADD` `F0 48 0F C1`),
//! `emit_x86_atomic_cmpxchg` (`LOCK CMPXCHG` `F0 48 0F B1`), `emit_x86_atomic_mfence` (`MFENCE` `0F AE F0`),
//! `emit_x86_atomic_swap`, static `@realtime` verification hook, and an executable self-test ELF builder.

use std::collections::BTreeSet;

use raisin_core::atomics_rt::{
    encode_x86_64_atomic64, prove_realtime_module, AtomicOrdering, AtomicRmwOp,
    RealtimeProofReport,
};
use raisin_core::{Diagnostic, MirModule};

use crate::asm_x86::{Cond, Reg, X86Asm};
use crate::lower_x86::{CompiledFnInfo, CompiledModule};

/// Emit REX.W + opcode(s) + ModRM (+ optional SIB/disp8) for an indirect `[addr]` 64-bit operand paired with `reg`.
fn emit_indirect_mem_op(asm: &mut X86Asm, prefix: Option<u8>, opcodes: &[u8], addr: Reg, reg: Reg) {
    if let Some(p) = prefix {
        asm.code.push(p);
    }
    let rex = 0x48u8 | (reg.hi() << 2) | addr.hi();
    asm.code.push(rex);
    asm.code.extend_from_slice(opcodes);
    let alo = addr.lo();
    let rlo = reg.lo();
    if alo == 4 {
        // RSP / R12 requires SIB byte 0x24 ([base])
        asm.code.push((rlo << 3) | 4);
        asm.code.push(0x24);
    } else if alo == 5 {
        // RBP / R13 requires mod=01 + disp8=0 ([base + 0])
        asm.code.push(0x40 | (rlo << 3) | 5);
        asm.code.push(0x00);
    } else {
        asm.code.push((rlo << 3) | alo);
    }
}

/// Emit 64-bit x86-64 atomic load `dst = *[addr]` with ordering validated by `raisin_core::atomics_rt`.
/// Under x86-64 TSO, aligned 64-bit `mov dst, [addr]` provides Acquire/SeqCst load semantics.
pub fn emit_x86_atomic_load(
    asm: &mut X86Asm,
    dst: Reg,
    addr: Reg,
    ord: AtomicOrdering,
) -> Result<(), String> {
    let canonical = encode_x86_64_atomic64(AtomicRmwOp::Load, ord)?;
    if dst == Reg::Rax && addr == Reg::Rdi {
        asm.code.extend_from_slice(&canonical);
    } else {
        emit_indirect_mem_op(asm, None, &[0x8B], addr, dst);
    }
    Ok(())
}

/// Emit 64-bit x86-64 atomic store `*[addr] = val` with ordering validated by `raisin_core::atomics_rt`.
/// - `Relaxed` / `Release`: `mov [addr], val` (x86-64 TSO guarantees Release ordering).
/// - `SeqCst`: `xchg [addr], val` (implicit `LOCK` full barrier) when using canonical `(Rdi, Rsi)`,
///   or `mov [addr], val; mfence` (`0F AE F0`) for general registers so `val` is preserved.
pub fn emit_x86_atomic_store(
    asm: &mut X86Asm,
    addr: Reg,
    val: Reg,
    ord: AtomicOrdering,
) -> Result<(), String> {
    let canonical = encode_x86_64_atomic64(AtomicRmwOp::Store, ord)?;
    if addr == Reg::Rdi && val == Reg::Rsi {
        asm.code.extend_from_slice(&canonical);
    } else {
        emit_indirect_mem_op(asm, None, &[0x89], addr, val);
        if ord == AtomicOrdering::SeqCst {
            let fence = encode_x86_64_atomic64(AtomicRmwOp::Fence, AtomicOrdering::SeqCst)?;
            asm.code.extend_from_slice(&fence);
        }
    }
    Ok(())
}

/// Emit 64-bit x86-64 atomic exchange `dst = xchg(*[addr], val)` (implicit `LOCK` barrier).
pub fn emit_x86_atomic_swap(
    asm: &mut X86Asm,
    dst: Reg,
    addr: Reg,
    val: Reg,
    ord: AtomicOrdering,
) -> Result<(), String> {
    let canonical = encode_x86_64_atomic64(AtomicRmwOp::Swap, ord)?;
    if dst == Reg::Rax && addr == Reg::Rdi && val == Reg::Rsi {
        asm.code.extend_from_slice(&canonical);
        return Ok(());
    }
    if dst != addr {
        if dst != val {
            asm.mov_rr(dst, val);
        }
        emit_indirect_mem_op(asm, None, &[0x87], addr, dst);
    } else {
        let scratch = if addr != Reg::Rax { Reg::Rax } else { Reg::Rcx };
        asm.mov_rr(scratch, val);
        emit_indirect_mem_op(asm, None, &[0x87], addr, scratch);
        asm.mov_rr(dst, scratch);
    }
    Ok(())
}

/// Emit 64-bit x86-64 atomic fetch-add `dst = fetch_add(*[addr], delta)` encoding real
/// `LOCK XADD [addr], reg` (`F0 48 0F C1 ...`), validated against `raisin_core::atomics_rt`.
pub fn emit_x86_atomic_xadd(
    asm: &mut X86Asm,
    dst: Reg,
    addr: Reg,
    delta: Reg,
    ord: AtomicOrdering,
) -> Result<(), String> {
    let canonical = encode_x86_64_atomic64(AtomicRmwOp::FetchAdd, ord)?;
    if dst == Reg::Rax && addr == Reg::Rdi && delta == Reg::Rsi {
        asm.code.extend_from_slice(&canonical);
        return Ok(());
    }
    if dst != addr {
        if dst != delta {
            asm.mov_rr(dst, delta);
        }
        emit_indirect_mem_op(asm, Some(0xF0), &[0x0F, 0xC1], addr, dst);
    } else {
        let scratch = if addr != Reg::Rax { Reg::Rax } else { Reg::Rcx };
        asm.mov_rr(scratch, delta);
        emit_indirect_mem_op(asm, Some(0xF0), &[0x0F, 0xC1], addr, scratch);
        asm.mov_rr(dst, scratch);
    }
    Ok(())
}

/// Emit 64-bit x86-64 atomic compare-and-exchange `RAX = cmpxchg(*[addr], expected, desired)`
/// encoding real `LOCK CMPXCHG [addr], desired` (`F0 48 0F B1 ...`), validated against `raisin_core::atomics_rt`.
/// Result (previous memory value) is returned in `Reg::Rax`, with `ZF=1` iff the exchange succeeded.
pub fn emit_x86_atomic_cmpxchg(
    asm: &mut X86Asm,
    addr: Reg,
    expected: Reg,
    desired: Reg,
    ord: AtomicOrdering,
) -> Result<(), String> {
    let canonical = encode_x86_64_atomic64(AtomicRmwOp::Cas, ord)?;
    if addr == Reg::Rdi && expected == Reg::Rax && desired == Reg::Rsi {
        asm.code.extend_from_slice(&canonical);
        return Ok(());
    }
    // Avoid clobbering `addr` or `desired` if either currently resides in `Rax`.
    let mut eff_addr = addr;
    let mut eff_desired = desired;
    if eff_addr == Reg::Rax {
        let tmp = if desired != Reg::R10 && expected != Reg::R10 {
            Reg::R10
        } else {
            Reg::R11
        };
        asm.mov_rr(tmp, Reg::Rax);
        eff_addr = tmp;
    }
    if eff_desired == Reg::Rax {
        let tmp = if eff_addr != Reg::R11 && expected != Reg::R11 {
            Reg::R11
        } else {
            Reg::Rcx
        };
        asm.mov_rr(tmp, Reg::Rax);
        eff_desired = tmp;
    }
    if expected != Reg::Rax {
        asm.mov_rr(Reg::Rax, expected);
    }
    emit_indirect_mem_op(asm, Some(0xF0), &[0x0F, 0xB1], eff_addr, eff_desired);
    Ok(())
}

/// Emit hardware memory fence validated against `raisin_core::atomics_rt`:
/// - `SeqCst` / `AcqRel`: `MFENCE` (`0F AE F0`)
/// - `Release`: `SFENCE` (`0F AE F8`)
/// - `Acquire`: `LFENCE` (`0F AE E8`)
pub fn emit_x86_atomic_mfence(asm: &mut X86Asm, ord: AtomicOrdering) -> Result<(), String> {
    let bytes = encode_x86_64_atomic64(AtomicRmwOp::Fence, ord)?;
    asm.code.extend_from_slice(&bytes);
    Ok(())
}

/// Verify `@realtime` functions (if any are present in `mir`) using `raisin_core::atomics_rt::prove_realtime_module`.
pub fn verify_realtime_contracts_if_any(
    mir: &MirModule,
    realtime_roots: &[&str],
) -> Result<Option<RealtimeProofReport>, Vec<Diagnostic>> {
    if realtime_roots.is_empty() {
        return Ok(None);
    }
    let certified_externs = BTreeSet::new();
    prove_realtime_module(mir, realtime_roots, &certified_externs).map(Some)
}

/// Build a self-contained, executable x86-64 `CompiledModule` exporting real hardware-atomic
/// helper functions (`raisin_atomic_load_i64`, `raisin_atomic_store_i64`, `raisin_atomic_xadd_i64`,
/// `raisin_atomic_cmpxchg_i64`, `raisin_atomic_mfence`) plus a runnable `main()` self-test
/// that exercises every atomic operation live on stack memory and returns 0 iff all pass.
pub fn build_atomic_selftest_module() -> Result<CompiledModule, String> {
    let mut asm = X86Asm::new();
    let lbl_load = asm.new_label();
    let lbl_store = asm.new_label();
    let lbl_xadd = asm.new_label();
    let lbl_cas = asm.new_label();
    let lbl_fence = asm.new_label();
    let lbl_main = asm.new_label();
    let lbl_fail = asm.new_label();

    let mut funcs = Vec::new();

    // 1. raisin_atomic_load_i64(rdi=addr) -> rax
    let off_load = asm.code.len();
    asm.bind_label(lbl_load);
    emit_x86_atomic_load(&mut asm, Reg::Rax, Reg::Rdi, AtomicOrdering::SeqCst)?;
    asm.ret();
    let sz_load = asm.code.len() - off_load;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "raisin_atomic_load_i64".to_string(),
        export_sym: "raisin_atomic_load_i64".to_string(),
        offset: off_load,
        size: sz_load,
        used_avx: false,
        vectorized_loops: 0,
    });

    // 2. raisin_atomic_store_i64(rdi=addr, rsi=val)
    let off_store = asm.code.len();
    asm.bind_label(lbl_store);
    emit_x86_atomic_store(&mut asm, Reg::Rdi, Reg::Rsi, AtomicOrdering::SeqCst)?;
    asm.ret();
    let sz_store = asm.code.len() - off_store;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "raisin_atomic_store_i64".to_string(),
        export_sym: "raisin_atomic_store_i64".to_string(),
        offset: off_store,
        size: sz_store,
        used_avx: false,
        vectorized_loops: 0,
    });

    // 3. raisin_atomic_xadd_i64(rdi=addr, rsi=delta) -> rax (old value)
    let off_xadd = asm.code.len();
    asm.bind_label(lbl_xadd);
    emit_x86_atomic_xadd(&mut asm, Reg::Rax, Reg::Rdi, Reg::Rsi, AtomicOrdering::AcqRel)?;
    asm.ret();
    let sz_xadd = asm.code.len() - off_xadd;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "raisin_atomic_xadd_i64".to_string(),
        export_sym: "raisin_atomic_xadd_i64".to_string(),
        offset: off_xadd,
        size: sz_xadd,
        used_avx: false,
        vectorized_loops: 0,
    });

    // 4. raisin_atomic_cmpxchg_i64(rdi=addr, rax=expected, rsi=desired) -> rax (prev value)
    let off_cas = asm.code.len();
    asm.bind_label(lbl_cas);
    emit_x86_atomic_cmpxchg(&mut asm, Reg::Rdi, Reg::Rax, Reg::Rsi, AtomicOrdering::SeqCst)?;
    asm.ret();
    let sz_cas = asm.code.len() - off_cas;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "raisin_atomic_cmpxchg_i64".to_string(),
        export_sym: "raisin_atomic_cmpxchg_i64".to_string(),
        offset: off_cas,
        size: sz_cas,
        used_avx: false,
        vectorized_loops: 0,
    });

    // 5. raisin_atomic_mfence()
    let off_fence = asm.code.len();
    asm.bind_label(lbl_fence);
    emit_x86_atomic_mfence(&mut asm, AtomicOrdering::SeqCst)?;
    asm.ret();
    let sz_fence = asm.code.len() - off_fence;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "raisin_atomic_mfence".to_string(),
        export_sym: "raisin_atomic_mfence".to_string(),
        offset: off_fence,
        size: sz_fence,
        used_avx: false,
        vectorized_loops: 0,
    });

    // 6. main() -> 0 on live hardware-atomic selftest PASS, non-zero exit code on mismatch
    let off_main = asm.code.len();
    asm.bind_label(lbl_main);
    asm.push(Reg::Rbx);
    asm.sub_ri32(Reg::Rsp, 16);
    // Keep slot pointer in callee-saved Rbx
    asm.mov_rr(Reg::Rbx, Reg::Rsp);

    // store(&slot, 40)
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.mov_ri64(Reg::Rsi, 40);
    asm.call_label(lbl_store);

    // old = xadd(&slot, 2) -> expect old == 40, slot == 42
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.mov_ri64(Reg::Rsi, 2);
    asm.call_label(lbl_xadd);
    asm.mov_ri64(Reg::R10, 1);
    asm.cmp_ri32(Reg::Rax, 40);
    asm.jcc(Cond::Ne, lbl_fail);

    // load(&slot) -> expect 42
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.call_label(lbl_load);
    asm.mov_ri64(Reg::R10, 2);
    asm.cmp_ri32(Reg::Rax, 42);
    asm.jcc(Cond::Ne, lbl_fail);

    // cmpxchg(&slot, expected=42, desired=100) -> expect prev == 42, slot == 100
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.mov_ri64(Reg::Rax, 42);
    asm.mov_ri64(Reg::Rsi, 100);
    asm.call_label(lbl_cas);
    asm.mov_ri64(Reg::R10, 3);
    asm.cmp_ri32(Reg::Rax, 42);
    asm.jcc(Cond::Ne, lbl_fail);

    // failed cmpxchg(&slot, expected=999, desired=7) -> expect prev == 100, slot unchanged (100)
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.mov_ri64(Reg::Rax, 999);
    asm.mov_ri64(Reg::Rsi, 7);
    asm.call_label(lbl_cas);
    asm.mov_ri64(Reg::R10, 4);
    asm.cmp_ri32(Reg::Rax, 100);
    asm.jcc(Cond::Ne, lbl_fail);

    // mfence + final load(&slot) -> expect 100
    asm.call_label(lbl_fence);
    asm.mov_rr(Reg::Rdi, Reg::Rbx);
    asm.call_label(lbl_load);
    asm.mov_ri64(Reg::R10, 5);
    asm.cmp_ri32(Reg::Rax, 100);
    asm.jcc(Cond::Ne, lbl_fail);

    // Success -> return 0
    asm.xor_rr32(Reg::Rax, Reg::Rax);
    asm.add_ri32(Reg::Rsp, 16);
    asm.pop(Reg::Rbx);
    asm.ret();

    asm.bind_label(lbl_fail);
    asm.mov_rr(Reg::Rax, Reg::R10);
    asm.add_ri32(Reg::Rsp, 16);
    asm.pop(Reg::Rbx);
    asm.ret();

    let sz_main = asm.code.len() - off_main;
    asm.align16();
    funcs.push(CompiledFnInfo {
        name: "main".to_string(),
        export_sym: "main".to_string(),
        offset: off_main,
        size: sz_main,
        used_avx: false,
        vectorized_loops: 0,
    });

    asm.finalize()?;

    Ok(CompiledModule {
        code: asm.code,
        rodata: Vec::new(),
        rodata_offsets: Vec::new(),
        funcs,
        main_offset: Some(off_main),
        reloc_calls: asm.reloc_calls,
        reloc_rodata: asm.reloc_rodata,
        reloc_bss: asm.reloc_bss,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf64::{emit_elf64_exec_with_note, emit_elf64_obj_with_note};
    use std::fs;
    use std::process::Command;

    #[test]
    fn encodes_exact_lock_xadd_cmpxchg_mfence_and_rejects_bad_orderings() {
        let mut a = X86Asm::new();
        assert!(emit_x86_atomic_load(&mut a, Reg::Rax, Reg::Rdi, AtomicOrdering::Release).is_err());
        assert!(emit_x86_atomic_store(&mut a, Reg::Rdi, Reg::Rsi, AtomicOrdering::Acquire).is_err());
        assert!(emit_x86_atomic_mfence(&mut a, AtomicOrdering::Relaxed).is_err());

        let mut xadd = X86Asm::new();
        emit_x86_atomic_xadd(&mut xadd, Reg::Rax, Reg::Rdi, Reg::Rsi, AtomicOrdering::AcqRel).unwrap();
        assert!(
            xadd.code.windows(4).any(|w| w == [0xF0, 0x48, 0x0F, 0xC1]),
            "LOCK XADD bytes F0 48 0F C1 missing: {:02x?}",
            xadd.code
        );

        let mut cas = X86Asm::new();
        emit_x86_atomic_cmpxchg(&mut cas, Reg::Rdi, Reg::Rax, Reg::Rsi, AtomicOrdering::SeqCst).unwrap();
        assert_eq!(cas.code, vec![0xF0, 0x48, 0x0F, 0xB1, 0x37]);

        let mut mf = X86Asm::new();
        emit_x86_atomic_mfence(&mut mf, AtomicOrdering::SeqCst).unwrap();
        assert_eq!(mf.code, vec![0x0F, 0xAE, 0xF0]);

        // Also test RSP/RBP/R12/R13 special ModRM/SIB addressing modes
        let mut special = X86Asm::new();
        for addr in [Reg::Rsp, Reg::Rbp, Reg::R12, Reg::R13, Reg::R8] {
            emit_x86_atomic_load(&mut special, Reg::Rax, addr, AtomicOrdering::Acquire).unwrap();
            emit_x86_atomic_xadd(&mut special, Reg::R9, addr, Reg::R10, AtomicOrdering::SeqCst).unwrap();
            emit_x86_atomic_cmpxchg(&mut special, addr, Reg::Rcx, Reg::Rdx, AtomicOrdering::SeqCst).unwrap();
        }
        assert!(!special.code.is_empty());
    }

    #[test]
    fn selftest_atomics_disassemble_cleanly_and_execute_live_on_linux_x86_64() {
        let cm = build_atomic_selftest_module().unwrap();
        let obj = emit_elf64_obj_with_note(&cm, "RAISIN_V04").unwrap();
        let tmp_o = std::env::temp_dir().join(format!("rsn_atomics_{}.o", std::process::id()));
        fs::write(&tmp_o, &obj).unwrap();
        let out = Command::new("objdump").args(["-d", "-M", "intel"]).arg(&tmp_o).output().unwrap();
        let _ = fs::remove_file(&tmp_o);
        assert!(out.status.success(), "objdump failed");
        let dis = String::from_utf8_lossy(&out.stdout);
        assert!(dis.contains("lock xadd"), "expected lock xadd in objdump:\n{}", dis);
        assert!(dis.contains("lock cmpxchg"), "expected lock cmpxchg in objdump:\n{}", dis);
        assert!(dis.contains("mfence"), "expected mfence in objdump:\n{}", dis);
        assert!(!dis.contains("(bad)"), "bad instruction in atomics disassembly:\n{}", dis);

        if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            let elf = emit_elf64_exec_with_note(&cm, "RAISIN_V04").unwrap();
            let tmp_bin = std::env::temp_dir().join(format!("rsn_atomics_exec_{}", std::process::id()));
            fs::write(&tmp_bin, &elf).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                fs::set_permissions(&tmp_bin, fs::Permissions::from_mode(0o755)).unwrap();
            }
            let mut st = None;
            for _ in 0..25 {
                match Command::new(&tmp_bin).status() {
                    Ok(status) => { st = Some(status); break; }
                    Err(e) if e.raw_os_error() == Some(26) => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(e) => panic!("exec failed: {:?}", e),
                }
            }
            let st = st.expect("ETXTBSY retry exhausted");
            let _ = fs::remove_file(&tmp_bin);
            assert_eq!(st.code(), Some(0), "live x86-64 atomic selftest binary failed with {:?}", st);
        }
    }
}
