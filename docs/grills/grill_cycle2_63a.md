# Cycle 2 Monitored Technical Grill Audit (`gpt-6.3-astra`)

- **Model**: `gpt-6.3-astra` (`reasoning_effort = high`, single-turn read-only, anti-slop prompt)
- **Target**: Cycle 2 concrete codegen & compiler hypotheses (`H2.1` GPR regalloc, `H2.2` branchless `CMOV`, `H2.3` 3-way parallel `crc32c+pclmulqdq`, `H2.4` flat-Vec zero-HashMap pipeline).

## Audit Table (6 Findings)

| # | 63a Finding | Monitor Decision | Concrete Action Applied in Cycle 2 |
|---|---|---|---|
| 1 | `H2.1` loses caller-saved GPRs (`r8..r11, rsi, rdi`) across `Call` instructions | **ADOPT** | Partition allocatable GPRs cleanly: `rax, rcx, rdx` are permanent scratch/fixed-ABI regs; callee-saved `rbx, r12..r15` hold loop-live values across calls; caller-saved `r8..r11, rsi, rdi` are allocated ONLY to intervals with zero intervening `Call` (or spilled across calls). |
| 2 | `H2.1` fixed-reg clobbers (`rax:rdx` in `div`/`mul`) & sign-extended `cmp r64, 0x80000000` | **ADOPT** | Keep `rax, rcx, rdx` unallocated as reserved scratch/fixed regs; emit immediate ALU/CMP ONLY for `i32` values in `[0, i32::MAX]` (unsigned) or `[i32::MIN, i32::MAX]` (signed), materializing larger constants with `movabs`. |
| 3 | `H2.2` `CMOV` speculates traps (`div` by zero, OOB load, impure calls) | **ADOPT** | Restrict `CMOV` diamond lowering strictly to pure total integer expressions (`AddWrap/SubWrap/MulWrap/BitAnd/BitOr/BitXor/Shl/Shr/ConstInt/Copy`); keep real branches whenever any arm contains `Div/Rem/Load/Store/Call`. |
| 4 | `H2.2` candidate ALU ops overwrite EFLAGS before `cmove` | **ADOPT** | Evaluate all pure candidate values into distinct temp GPRs FIRST, then emit `cmp op_reg, imm; cmove dst, cand_i` back-to-back with zero flag-modifying instructions between `cmp` and `cmove`. |
| 5 | `H2.3` 3-way CRC32C striding breaks byte order, duplicates initial seed, needs reflected Castagnoli GF(2) constants & crossover guard | **ADOPT** | Split **contiguous** blocks `[0..K)`, `[K..2K)`, `[2K..3K)` with `crc0 = seed`, `crc1 = 0`, `crc2 = 0`; derive exact reflected Castagnoli (`0x82F63B78`) shift constants mechanically via bit-exact GF(2) multiplication + `pclmulqdq` + `crc32` reduction (unit-tested bit-for-bit against `crc32c_sw_u64`!); guard crossover (`n >= 3 * K`, else 4× unrolled register-pinned `crc32`). |
| 6 | `H2.4` `Vec`-indexed tables assume dense per-fn `VReg`s & clean slabs | **ADOPT** | Verified `MirFn` assigns dense `0..vreg_types.len()` per function; allocate fresh right-sized `Vec` per function (`vec![None; n]`) and push on new VRegs (`strength_reduced`) so zero stale entries ever occur. |

## Slop Filter Summary
- **Slop rejected**: 0 fluff lines (anti-slop constraint held 100%). All 6 findings prevented real x86-64 miscompilations.
