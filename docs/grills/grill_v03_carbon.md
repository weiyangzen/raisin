# Wave-3 (`v0.3`) Blueprint Audit — Carbon (`pro` Subagent)

- **Auditor**: Carbon (`Gemini` frontier `pro` isolated read-only subagent, `65cd6b14`)
- **Scope**: `PLT-005..007`, `X86-005..007`, `VER-005..006`, `M-004..005`, `docs/LANGUAGE_SPEC.md` §5, `blueprint_stack.json`
- **Summary**: **5 × P0**, **6 × P1**, **1 × P2** (12 concrete codebase-grounded findings)

---

### F-01 `[P0]` — Sub-Slice `s[lo..hi]` Silent Overlapping-Slice SIMD Miscompilation & Alias-Root Escape
- **Target IDs**: `PLT-005`, `PLT-006`, `X86-005`
- **Failure Mode**:
  1. `mir.rs:1048` coerces `MutSlice -> Slice`, `prover.rs:1368` checks only `(inout, inout)` pairs, and `lower_x86.rs:2833-2834` blindly returns `(AliasClass::NoAlias(_), AliasClass::MayAlias) => true`. Thus `f(s[0..16], s[4..20])` where `f(src: Slice<f32>, dst: inout MutSlice<f32>)` compiles cleanly and emits an unguarded overlapping AVX-512 loop.
  2. Minting a fresh `Owned` ID on `MirInst::SubSlice` breaks root-aliasing checks (`s[0..8]` vs `s[4..12]`).
  3. Inheriting `base_aligned64` on `s[lo..hi]` without proving `(lo * elem_bytes) % 64 == 0` causes `#GP` on `vmovaps`.
  4. `SubSlice` must also check `env.is_handle_reset(s)`, preserve immutability, inherit dynamic `region_origins`, prove `0 <= lo <= hi <= s.len` + byte-offset no-wrap, and never be DCE'd when unchecked.
- **Concrete Fix**: Inherit exact root `Provenance` ID on `SubSlice`, clear `base_aligned64` unless `(lo * elem_bytes) % 64 == 0`, check ALL `(inout arg, any aliasing slice/table arg)` pairs in `prover.rs:1368`, and fix `lower_x86.rs:2833-2834` + dominator-walk `DisjointCheck`.

### F-02 `[P0]` — Freestanding Linux `argc`/`argv`, `os::*` Syscalls & `.rodata` ELF64 Impossibility
- **Target IDs**: `X86-005`, `PLT-005`, `LANGUAGE_SPEC.md §5.1`
- **Failure Mode**:
  1. `elf64.rs:68-75` emits only ONE `PT_LOAD` (`PF_R | PF_X`); writing `argc`/`argv` from `_start` into any static address `SIGSEGV`s without a writable `PF_R | PF_W` `.bss` segment.
  2. `_start` starts with `rsp % 16 == 0`; preserving SysV 16B alignment before `call main` is mandatory.
  3. `os::read_file`/`write_file` take non-NUL-terminated `Slice<u8>` paths, requiring stack NUL-copy (`< 4096`, rejecting embedded `\0`), short `read`/`write` & `EINTR` loops, `O_CREAT|O_TRUNC|O_WRONLY` + `0o644`, and `exit_group = 231` (not `exit = 60`).
  4. `X86Asm` needs `lea_rip_disp32` + `reloc_data`; `ET_REL` `.symtab` needs local `STT_SECTION` before `STB_GLOBAL` with bumped `sh_info` and re-indexed `sh_link`/`e_shstrndx`.
- **Concrete Fix**: Emit 3 page-aligned `PT_LOAD` segments in `ET_EXEC` (`.text` RX, `.rodata` R, `.bss` RW 16B for `argc/argv`), fix `ET_REL` `STT_SECTION` + `R_X86_64_PC32`, and freeze exact NUL/short-IO/`exit_group=231` semantics.

### F-03 `[P0]` — Multi-File `import` Diamond Collisions, Missing `Span.file_id` & `extern "C"` ABI Traps
- **Target IDs**: `PLT-005`, `PLT-006`
- **Failure Mode**:
  1. `Span` lacks `file_id`, so cross-file caret excerpts slice the wrong source text.
  2. Diamond imports `A -> {B, C} -> D` trigger false `E_DUP_*` without canonical-path DAG dedup.
  3. Lifting `E_STRUCT_VALUE_ABI` globally without gating `extern "C"` corrupts SysV C ABI; generic `fn<T>` must also be rejected on `extern "C"`.
  4. `Slice<NonPrim>` (`mir.rs:702`) conflicts with unconstrained `struct Buf<T>` unless `T` is constrained to `PrimType` or `Slice<Struct>` layout is specified.
- **Concrete Fix**: Add backward-compatible `Span.file_id` + `SourceMap`, canonical-path DAG dedup for `import`, keep `extern "C"` gated against SROA structs/payload enums/generics, and freeze `T: PrimType` for `Slice<T>`/`ArenaBuf<T>` (while `Table<Struct>` handles structured records).

### F-04 `[P0]` — Self-Hosting (`X86-006`) Missing Language Primitives, Fixed-Cap `Arena`, & Scope Boundary
- **Target IDs**: `X86-006`, `PLT-005`, `PLT-007`, `M-004`
- **Failure Mode**:
  1. `.rsn` lacks `break`/`continue`, `b'x'` byte literals, and `const` declarations needed for readable compiler loops.
  2. `Arena` is fixed-cap `sys_mmap` (`ud2` on overflow) with no `munmap`/`mremap`; doubling `ArenaBuf<T>` leaks old slices unless documented as bounded-slab copy-on-grow.
  3. Without freezing an explicit `raisin_self` subset (parallel SoA `u32`/`u64` arrays in a pre-sized slab arena, pinned `--cpu`, zero timestamps/HashMaps), `3,850` LOC is unrealistic and `stage2 == stage3` risks nondeterminism or triviality.
- **Concrete Fix**: Add `break`, `continue`, `const`, and `b'x'` byte-char literals to `PLT-005`; explicitly freeze `raisin_self`'s deterministic SoA subset & fixed-ceiling slab `ArenaBuf`; require `raisin-stage2` in `M-004` to compile ≥3 unseen external `.rsn` programs with bit-exact parity vs `Stage-0`.

### F-05 `[P0]` — Cumulative vs Incremental `b3ehive` Budget Overruns
- **Target IDs**: `PLT-005..007`, `X86-005`, `X86-007`, `VER-005..006`
- **Failure Mode**: Wave-3 items estimated incremental delta LOC while retaining full legacy crate directories in `owned_paths` whose cumulative LOC exceeds `default_budget_loc_cap: 5000`.
- **Concrete Fix**: Scope new Wave-3 `owned_paths` cleanly to newly created focused modules/directories where possible (`module_loader.rs`, `regalloc.rs`, `bootstrap/raisin_self/`, `stdlib/v03/`, `tests/v03/`, `formal/Specs/V03*.lean`) and document incremental delta budgets explicitly in `estimate_basis`.

### F-06 `[P1]` — Inverted Critical-Path Dependency `X86-005 -> PLT-007`
- **Target IDs**: `X86-005`, `PLT-007`
- **Failure Mode**: `X86-005` unnecessarily depended on `PLT-007` (stdlib/examples/guide), serializing backend work behind stdlib code that actually needs `X86-005` for native execution.
- **Concrete Fix**: Change `X86-005` `depends_on` to `[X86-004, plt#PLT-006]`.

### F-07 `[P1]` — Misdiagnosed `B1` Bottleneck & Thread-Spawn Backfire on `<2.2 ms` 2KL
- **Target IDs**: `PLT-006`, `X86-005`
- **Failure Mode**: `opt.rs` already has zero `HashMap`; real `B1` time is `mir_us` (1,035 µs) + `parse_us` (646 µs) + `prover.rs:463-594` (487 µs) + `codegen_us` (610 µs) + `~729 µs` OS spawn. Spawning OS threads at `>= 16` funcs adds `1.61 ms` (`50.165`) / `5.82 ms` (`50.55`) overhead, making `B1` **slower**.
- **Concrete Fix**: Retarget `B1` speedup to dense `FnId`/`StructId` `Vec` tables in `mir.rs`, `parser.rs`, and `prover.rs:463-594`; gate parallel threads at `>= 512` funcs (single-threaded on 2KL!).

### F-08 `[P1]` — `B6 ExprC` Jump-Table Trap (Period-4 Predictable Input)
- **Target IDs**: `X86-005`, `X86-007`
- **Failure Mode**: `(i*7+3)&3` is periodic period-4 (`~100%` predicted); indirect jump tables can hurt. Root cause of R4 regression (`71.2 -> 94.2 µs`) is loop-body stack spills + unhoisted 64-bit const + branch/compare structure.
- **Concrete Fix**: Empirically benchmark direct-branch zero-spill vs CMOV vs jump-table on `50.165`/`50.55`, fix the R4 regression root cause, and add an LFSR pseudo-random `ops[i]` sub-case to `B6` in `X86-007`.

### F-09 `[P1]` — `B5 RayTrace` Already Hoists Broadcasts; Real Gap Is General DAG FMA + `vfmsub` + L2 Capacity
- **Target IDs**: `X86-005`
- **Failure Mode**: `lower_x86.rs:2923-2934` already hoists `vbroadcastss`. Missing optimizations: non-adjacent `(Mul, Add)` / `(Mul, Sub)` `vfmsub231ps` fusion gated by `@fast_math`, `132`/`213` zero-copy register selection, and unroll/prefetch.
- **Concrete Fix**: Retarget `B5` to DAG `(Mul, Add/Sub)` FMA (`vfmsub231ps`) + zero-copy `132`/`213` + L2-aware unroll, preserving `<1e-3` parity (and exact `0.0` without `@fast_math`).

### F-10 `[P1]` — Linear-Scan `regalloc.rs` Clobbers (`syscall` `rcx`/`r11`), Loop-Body Spill Metric & `B3` Combine Overhead
- **Target IDs**: `X86-005`
- **Failure Mode**: `syscall` clobbers `rcx`/`r11`, `crc_fold`/`vec_loop`/`Call` clobber fixed regs, `lower_x86.rs:2548` has a latent `rdi` overwrite hazard, `collect_disasm_xray` counts prologue/epilogue spills instead of loop-body spills, and `B3` `K=64` does 2,730 serial combines on 4 MiB.
- **Concrete Fix**: Add explicit clobber masks + parallel-move cycle breaking in `regalloc.rs`, add loop-body-only spill counter in `collect_disasm_xray`, and use full-buffer 4-way accumulate + single end-combine (keeping `K=64` + `tail_4x`/`tail_1x` for small/odd lengths).

### F-11 `[P1]` — Lean 4.29 Non-Vacuity (`VER-005`) & Targeted v0.3 Mutants (`VER-006`)
- **Target IDs**: `VER-005`, `VER-006`
- **Failure Mode**: `bootstrap_fixedpoint_deterministic` must not be a vacuous `rfl`; `linear_scan_interference_refines_mir` must model clobbers + spill slots + negative counterexamples; `subslice` proofs must reject `(Slice, inout MutSlice)` overlap.
- **Concrete Fix**: Require `List.Perm` confluence + negative sensitivity counterexamples in `VER-005`, and map ≥8 of ≥12 new live mutants in `VER-006` directly to F-01..F-03/F-10 v0.3 invariants.

### F-12 `[P2]` — `verify/GRAND_TABLE.md` Overwrite Breaks `M-003.sh` + `B8`/`B9` Fairness
- **Target IDs**: `X86-007`, `M-005`
- **Failure Mode**: `M-003.sh:73-84` diffs `verify/GRAND_TABLE.md` against Wave-2 output; overwriting it breaks `M-003.sh`. `B8`/`B9` need identical algorithms/hash functions across `.rsn`/`rustc`/`gcc` to stay apples-to-apples.
- **Concrete Fix**: Write Wave-3 unified table to `verify/GRAND_TABLE_V03.md` (`--schema v03`) leaving `verify/GRAND_TABLE.md` frozen for `M-003.sh`; freeze identical FNV-1a/linear-probing & JSON state machine across all 3 languages in `B8`/`B9`.
