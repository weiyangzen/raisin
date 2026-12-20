# Wave-3 (`v0.3`) Blueprint Audit — Codex `gpt-6.3-astra` Persistent

- **Auditor**: `codex exec -s read-only` (`model = gpt-6.3-astra`, `reasoning_effort = xhigh`, persistent session `01a29368-53d0-7431-b6e4-aa4c77e620cd`)
- **Scope**: `PLT-005..007`, `X86-005..007`, `VER-005..006`, `M-004..005`, `docs/LANGUAGE_SPEC.md` §5, `blueprint_stack.json`
- **Disposition Ledger (Combined with Carbon Audit `docs/grills/grill_v03_carbon.md`)**:

| # | 63a Finding | Severity | Monitor Decision | Concrete Blueprint Change Applied |
| :--- | :--- | :--- | :--- | :--- |
| F-01 | Missing MIR contract (`SubSlice`, `OsCall`, `rodata`) | P0 | **ADOPT** | Freeze exact `MirInst::SubSlice`/`OsCall` + `MirModule.rodata` layout, effect/trap semantics & exhaustive consumer handling in `PLT-005` & `LANGUAGE_SPEC.md §5.1`. |
| F-02 | Unparseable claimed syntax (`StrLit` expr, `s[lo..hi]`, `import`, `Span.file_id`) | P0 | **ADOPT** | Add decoded byte-string AST, range sub-slice, `KwImport` + canonical-path DAG loader, `break`/`continue`/`const`/`b'x'`, and `Span.file_id` + `SourceMap` in `PLT-005`. |
| F-03 | Sub-slice provenance & DBM (`s[40..50]` inheriting parent len, `(NoAlias, MayAlias)` vector bug) | P0 | **ADOPT** | Track view `(root, lo, hi-lo, gen, mut)` with exact `0 <= lo <= hi <= parent.len`, clear `Aligned64` on unaligned `lo`, check ALL `(inout, aliasing)` pairs, and fix `lower_x86.rs:2833`. |
| F-04 | Payload enums, generics, SROA struct ABI & `extern "C"` boundaries | P0 | **ADOPT** | Freeze internal-only SROA struct ABI, payload enum tag+field layout & exhaustiveness, `PrimType`-constrained `Slice<T>`/`ArenaBuf<T>`, deterministic mono keys, and `E_EXTERN_ABI_UNSUPPORTED` on `extern "C"`. |
| F-05 | Freestanding ELF `.text`/`.rodata`/`.bss` `PT_LOAD`, `argc`/`argv`, `exit_group=231`, `openat` NUL/short-IO | P0 | **ADOPT** | Emit 3 page-aligned `PT_LOAD` segments (`RX`/`R`/`RW`), save `argc`/`argv` into `.bss` at `_start` (`rsp%16==0`), fix `exit_group=231`, NUL-copy `<4096` + short-IO/EINTR loops, `ET_REL` `STT_SECTION` + `R_X86_64_PC32`. |
| F-06 | Parallel compile thread-spawn conflicts with 2ms `B1` cold target | P1 | **ADOPT** | Gate parallel compile at measured break-even (`>= 512` funcs; single-threaded on `B1` 2KL); optimize real `B1` hot spots (`mir.rs`, `parser.rs`, `prover.rs:463-594`) via dense `FnId`/`StructId` `Vec` tables. |
| F-07 | `B6` jump-table profitability on period-4 input & missing switch IR | P1 | **ADOPT** | Fix R4 `94.2 vs 71.2 µs` regression; empirically select fastest zero-spill dispatch (direct/CMOV/switch-table) on `50.165` & `50.55`; add LFSR pseudo-random `B6` sub-case in `X86-007`. |
| F-08 | `B5` broadcast already hoisted; real gap is DAG `(Mul, Add/Sub)` `vfmadd`/`vfmsub` | P1 | **ADOPT** | Retarget `B5` to `@fast_math`-gated DAG `vfmadd`/`vfmsub` + zero-copy `132`/`213` + unroll while keeping strict-FP bit-exact. |
| F-09 | `regalloc.rs` clobbers (`Call`, `syscall` `rcx`/`r11`, backedges) & 4-way CRC32C combine | P1 | **ADOPT** | Add explicit clobber masks + parallel-move cycle breaking + loop-body-only spill counter + 4-way full-buffer CRC32C accumulate-then-combine. |
| F-10 | Self-host (`X86-006`) subset & anti-toy semantic fixed-point proof | P0 | **ADOPT** | Freeze explicit SoA slab-arena `raisin_self` subset, deterministic `--cpu`, bit-exact `sha256(stage2) == sha256(stage3)`, AND verify `stage2` compiles ≥3 unseen external `.rsn` programs matching `Stage-0`. |
| F-11 | Lean `VER-005`/`VER-006` non-vacuity & targeted mutants (note: manifest is already 142 cells, not 140) | P1 | **ADAPT** | Adopt `List.Perm` bootstrap confluence, clobber+spill `linear_scan` theorem + negative counterexamples, `(Slice, inout)` sub-slice counterexample, and ≥48 targeted live pass mutants; reject false 140-cell claim (`142` verified by `VER-002`). |
| F-12 | `X86-005 -> PLT-007` inverted dep + cumulative budget & `GRAND_TABLE.md` freeze | P2 | **ADOPT** | Remove `plt#PLT-007` from `X86-005.depends_on`, keep `verify/GRAND_TABLE.md` frozen for `M-003.sh` (write Wave-3 table to `verify/GRAND_TABLE_V03.md`), and scope Wave-3 `owned_paths` cleanly. |

## Raw `gpt-6.3-astra` Findings (12 Items)

1. **F-01 · PLT-005/006 · P0 · Missing MIR contract**: `MirInst` has no `SubSlice` or `OsCall`, and `MirModule` has no `rodata` field (`mir.rs:206-275, 355-362`).
2. **F-02 · PLT-005 · P0 · Claimed syntax is unparseable**: `ExprKind` lacks `StrLit`, bracket parsing lacks `s[lo..hi]`, `TokenKind` lacks `KwImport`, `Span` lacks `file_id`.
3. **F-03 · PLT-005/006/X86-005 · P0 · Sub-slice provenance and DBM are insufficient**: Views need `(root, offset, len, gen, mut)`, `0 <= lo <= hi <= parent.len`, alignment check, reset invalidation, and `(NoAlias, MayAlias)` fix in `lower_x86.rs:2831-2835`.
4. **F-04 · PLT-005/X86-005 · P0 · Payload enums, generics, and aggregate ABI remain rejected**: Define payload layout, pattern bindings, deterministic mono keys, internal SROA ABI, and `extern "C"` restrictions.
5. **F-05 · X86-005/LANGUAGE_SPEC §5 · P0 · Freestanding ELF and Linux ABI claims are absent**: Define RX/R/RW `PT_LOAD` segments, `.rodata` + `R_X86_64_PC32`, `_start` `argc`/`argv` extraction, syscall clobbers, short-I/O/`EINTR`, and `exit_group=231`.
6. **F-06 · PLT-006/X86-005 · P1 · Parallelism conflicts with B1 cold-build target**: Introduce measured activation threshold (single-threaded on 2KL), preserve source-order assembly, certify parallel == serial hashes.
7. **F-07 · X86-005 · P1 · B6 jump-table profitability**: Compare direct branch, CMOV, and jump table on both predictable period-4 and randomized inputs + 64-bit constant LICM.
8. **F-08 · X86-005 · P1 · B5 broadcast already hoisted; misses FMA/vfmsub fusion**: Retarget to `@fast_math`-gated DAG `(Mul, Add/Sub)` → `vfmadd`/`vfmsub` + zero-copy `132`/`213`.
9. **F-09 · X86-005 · P1 · Allocator clobbers & CRC 3-way vs 4-way**: Unified allocator with explicit GPR/vector/call/syscall clobber masks + real 4-way CRC32C combine.
10. **F-10 · X86-006/M-004 · P0 · Self-host subset & non-trivial fixed point**: Freeze subset, deterministic ordering, compile unseen external `.rsn` programs through all stages, compare bit-for-bit.
11. **F-11 · VER-005/006 · P1 · Lean non-vacuity & 48+ mutants**: Model clobbers/spills/negative counterexamples in Lean, keep single authoritative cell manifest, add ≥48 targeted live pass mutants.
12. **F-12 · blueprint_stack/DAG · P2 · Budgets & `X86-005 -> PLT-007` dependency**: Remove `PLT-007` from `X86-005`, scope delta manifests cleanly.
