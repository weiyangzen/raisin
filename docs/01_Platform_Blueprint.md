# Raisin — Platform Blueprint (`plt`)

```yaml
blueprint_id: plt
role: platform
same_name_gantt: docs/01_Platform_Gantt.md
stable_id_pattern: ^PLT-\d{3}$
revision: v3.5.1
budget_enforcement: empirical
```

> Shared Ring-0 (`0` external crates, `0` Python) `.rsn` language frontend, interprocedural static prover, pass-isolated SSA optimizer, deterministic `RaisinTT` proof kernel, and dogfooded `.rsn` standard/twin test corpus consumed by BOTH `x86` (native backend + 5-way differential/benchmark runner) and `ver` (Lean 4.29 formal verification + Rust↔Lean conformance + compiler-pass mutation oracle), strictly satisfying Rule-of-Two and zero reverse dependencies.

## Checklist

- [x] [PLT-001] Unified `.rsn` Zero-Copy Frontend, Exhaustive Typechecker, `FlatSSA-MIR` Lowering, and Shared-Buffer Offset-View `RefEval` (`platform/raisin_core/`): Parse Systems Items + Native `.rsn` `theorem`/`by` Proofs + `@test`/`@expect_err`/`@expect_trap` Directives; Close `P0-04` (Strict `Bool`-Only `&&`/`||`, Reject Non-Primitive Unary Ops Without `I64` Fabrication, Real `StructLit` & `enum`/`match` Lowering); Add Isolated `lexer`/`parser` Unit Suites & Exhaustive `PrimType × Op / Cast` Matrix; Extend `RefEval` with Shared Backing Allocations & Overlapping Sub-Slice Views
  - layer: L1
  - depends_on: [top#M-001]
  - owned_paths: platform/raisin_core/, verify/gates/PLT-001.sh
  - oracle: verify/gates/PLT-001.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 4150
  - estimate_basis: measured platform/raisin_core baseline (3,904 LOC across lexer/parser/ast/mir/ref_eval/diag) + unified .rsn theorem/@test grammar, StructLit/enum lowering, shared-buffer RefEval, and isolated lexer/parser/type-matrix unit tests (~246 net delta LOC after dead-fallback cleanup)
  - capability: raisin_unified_rsn_frontend_refeval
  - canon: [C-VURO-CORE, C-LEARN-OPT]

- [x] [PLT-002] Interprocedural `i128`-DBM / Returned-Arena `@r` / Exclusivity / Vector-Alias Static Prover, Pass-Isolated `O0`/`O2`/`O3` Flat-Vec SSA Optimizer, and Authenticated SHA-256 Incremental Cache (`platform/raisin_prove_opt/`): Close `P0-01` (Export Prover `NoAlias` vs `ExternMayAlias` Annotations to MIR Loops/MemOps), `P0-02` (Propagate Input `@r` Arena Origins Across `extern "C"` & Internal Return Values/Copies/Branches), `P0-03` (Enforce `MirType::Arena` `inout` Exclusivity Without `reset()`), `P1-06` (Canonical DBM Negative-Cycle vs Overflow Precedence), `P1-08` (Multi-Block FIPS 180-4 SHA-256 + Authenticated `(magic, ver, len, sha256)` Atomic Cache), and `P2` (Distinct `O2` vs `O3` Pipeline + Full-Operand CopyProp/Coalesce + Per-Pass Isolation Entrypoints)
  - layer: L2
  - depends_on: [PLT-001]
  - owned_paths: platform/raisin_prove_opt/, verify/gates/PLT-002.sh
  - oracle: verify/gates/PLT-002.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3450
  - estimate_basis: measured platform/raisin_prove_opt baseline (2,601 LOC across prover.rs/opt.rs/cache.rs/lib.rs) + returned-arena provenance, Arena inout exclusivity, vector alias tagging, per-pass O2/O3 isolation harness, and authenticated cache (~850 delta LOC)
  - capability: raisin_interproc_prover_and_isolated_opt
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-RATTLE-GAP, C-NGP-EXP]

- [x] [PLT-003] Deterministic Parallel `.rsn` Proof Kernel & Full-Fidelity Lean 4.29 Exporter (`RaisinTT` in `platform/raisin_tt/`): Elaborate Native `.rsn` `theorem`/`by` & Contract Obligations Directly (Zero Separate `.rtt` Vaporware); Close `P1-05` (Global Pre-Batch Symbol Uniqueness & Topological Dependency Check Ensuring Identical Verdicts Across `--threads 1..N+1`), `P1-06` (Exact DBM Verdict Parity with `prover.rs` & Lean 4.29), and `P2` (Fine-Grained Universe `imax`, Nested-Binder De Bruijn Capture Avoidance, `Symm`/`Trans`, `env_gen` WHNF Invalidation, and Symbolic-Shift/Sparse-Var `export_to_lean4` Verified Live by `lean`)
  - layer: L2
  - depends_on: [PLT-002]
  - owned_paths: platform/raisin_tt/, verify/gates/PLT-003.sh
  - oracle: verify/gates/PLT-003.sh
  - tier: T2
  - budget: loc<4500
  - est_loc: 2350
  - estimate_basis: measured platform/raisin_tt baseline (1,202 LOC across kernel.rs/batch.rs/lib.rs) + .rsn theorem elaborator bridge, global deterministic batch scheduler, full export_to_lean4 coverage, and fine-grained binder/WHNF/thread-invariance tests (~1,150 delta LOC)
  - capability: raisintt_deterministic_rsn_proof_kernel
  - canon: [C-VURO-CORE, C-RATTLE-GAP]

- [x] [PLT-004] Dogfooded `.rsn` Standard Verification Library & Fine-Grained 1-Mutation Twin `.rsn` Corpus (`stdlib/`, `tests/`): Author ≥3,000 LOC of Real `.rsn` Modules Covering Auto-SoA `Table<T>`, `@r` `Arena` Lifecycle & Returned Aliases, Portable `simd<T,N>`, `RaisinTT` `theorem` Suites, Optimizer Pass Fixtures, Overlapping-Slice Views (`{-VL,-1,0,+1,+VL}`), Tail Boundary Lengths (`0..193`), Runtime `@expect_trap` Cases, and Paired Positive/Negative 1-Mutation `@expect_err("E_CODE", line, col)` Twins (`P1-07`)
  - layer: L3
  - depends_on: [PLT-003]
  - owned_paths: stdlib/, tests/, verify/gates/PLT-004.sh
  - oracle: verify/gates/PLT-004.sh
  - tier: T2
  - budget: loc<4800
  - est_loc: 3600
  - estimate_basis: dogfooded stdlib/*.rsn (~750 LOC: slice/arena/simd/crc/math contracts & theorems) + tests/{frontend,prover,opt,backend,tt,traps}/*.rsn (~2,780 LOC across >=180 fine-grained @test & 1-mutation twin .rsn fixtures) + verify/gates/PLT-004.sh (~70 LOC)
  - capability: raisin_stdlib_and_twin_rsn_corpus
  - canon: [C-VURO-CORE, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-005] General-Purpose `.rsn` v0.3 Frontend, SOTA Single-Thread Dense Prover/Opt, Multi-File `RaisinTT`, General-Purpose Stdlib (`buf`/`str`/`hashmap`/`os`/`json`), Real-World Apps, v0.3 Twin Corpus & Developer Guide (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `platform/raisin_tt/`, `stdlib/`, `examples/`, `tests/`, `docs/GUIDE.md`): Add Decoded `"..."`/`b"..."`/`b'x'` (`MirModule.rodata`), `break`/`continue`/`const`, `MirInst::SubSlice` Tracking `(root, lo, hi-lo, gen, mut)` (Exact Root Provenance, `is_handle_reset`, Odd-Offset `Aligned64` Clearing, ALL `(inout, Any Aliasing)` Pair Checks), Canonical-Path DAG `import` Loader (`module_loader.rs`, Diamond Dedup, `E_IMPORT_CYCLE`) + Backward-Compatible `Span.file_id` & Caret `SourceMap`; Support Internal SROA `struct` ABI, Tagged-Union Payload `enum` + Exhaustive Destructuring `match`, `PrimType`-Monomorphized Generics (Gating `extern "C"` via `E_EXTERN_ABI_UNSUPPORTED`), and `MirInst::OsCall` (`effect(io)`, `i64` Bytes/`-errno`, Embedded-NUL Rejection) in MIR & `RefEval`; Replace `mir.rs`/`parser.rs`/`prover.rs:463-594` Hot `HashMap<String, _>` with Dense `FnId`/`StructId` `Vec` Tables (Single-Threaded on `B1` 2KL; Parallel Strictly `>= 512` Funcs) + Imported `RaisinTT` Theorem Dedup; Author `stdlib/{buf,str,hashmap,os,json}.rsn`, `examples/04_cli_json_tool.rsn`, `examples/05_generics_and_payload_enums.rsn`, ≥18 v0.3 Positive/Negative Twin Pairs (`(Slice, inout MutSlice)` Overlap, Odd-Offset `Aligned64`, Sub-Slice UAF, Import Cycle, Payload-Enum Non-Exhaustive, `extern "C"` Aggregate Rejection, `os::*` Effect Violation) & Refresh `docs/GUIDE.md`
  - layer: L8
  - depends_on: [PLT-004]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, platform/raisin_tt/, stdlib/, examples/, tests/, docs/GUIDE.md, verify/gates/PLT-005.sh
  - oracle: verify/gates/PLT-005.sh
  - tier: T3
  - budget: loc<4950
  - est_loc: 4650
  - estimate_basis: incremental delta over PLT-001..004: v0.3 frontend/MIR/RefEval constructs (~2,050 LOC) + prover.rs FnId dense Vec & SubSlice/OsCall/(inout,any) alias proving (~750 LOC) + opt.rs & RaisinTT dedup (~320 LOC) + 5 stdlib modules (~720 LOC) + 2 examples & >=18 v0.3 twins (~560 LOC) + refreshed GUIDE.md & gate PLT-005.sh (~250 LOC)
  - capability: raisin_v03_general_frontend_prover_stdlib
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-LEARN-ELF, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-006] Raisin `v0.4` Module Hygiene, Generalized `inout` Scalars/Enums/Fields, Interactive `os::*` TUI Primitives, Zero-Cost `impl` Methods, Generic `enum` (`Option<T>`/`Result<T,E>`), `loop`/`|` Or-Patterns & 14-Pattern Stdlib/Corpus (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/`, `examples/`, `tests/v04/`, `docs/V04_SPEC_AND_PATTERNS.md`): Resolve Issues `#1`/`#2`/`#4`/`#5` in Frontend, Prover, Optimizer & `RefEval`: (1) Module-Scoped Canonical Mangling (`__m{i}__{name}`) with Local-First Shadowing + Qualified `mod::item` / Direct-Import Resolution Eliminating Cross-Module `const`/`fn`/`struct`/`enum` Collisions; (2) 6-Step CWD-Independent `resolve_stdlib_dir` (`--stdlib` -> `RAISIN_STDLIB` -> `RAISIN_ROOT/stdlib` -> `current_exe()` Sibling/Share/Ancestor -> `entry_dir` -> CWD) & `compile_file_to_mir_with_stdlib`; (3) Unified `inout` Write-Back (`InoutWriteBack`) for Scalars, Unit/Payload Enums & Mutable Struct Fields with `E_IMMUT_ASSIGN`/`E_INOUT_NOT_LVALUE`/`E_ALIAS_DUPLICATE_INOUT`, Prover Caller Fact Invalidation & Optimizer `const_ints`/`copy_map`/Coalesce Invalidation Across `inout` Calls; (4) `OsOp::{MonotonicMs, SleepMs, StdinReadTimeout, StdinRaw}` with Deterministic Virtual `RefEval` Clock/Stdin/Raw-Mode & `effect(io)`/UAF Checks; (5) Zero-Cost `impl Type` Inherent Methods & Associated Constructors, Generic `enum` Monomorphization (`Option<T>`, `Result<T, E>`), `loop { ... }`, and `match` `|` Or-Patterns; (6) Author `stdlib/{option,result,ringbuf}.rsn`, Update `stdlib/os.rsn`, Author 14-Pattern `examples/06_design_patterns_and_tui.rsn`, `tests/v04/` Issue `#1`–`#5` & Pattern Twins, and Author `docs/V04_SPEC_AND_PATTERNS.md`
  - layer: L12
  - depends_on: [PLT-005]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/, examples/, tests/v04/, docs/V04_SPEC_AND_PATTERNS.md, verify/gates/PLT-006.sh
  - oracle: verify/gates/PLT-006.sh
  - tier: T3
  - budget: loc<4950
  - est_loc: 3850
  - estimate_basis: incremental delta over PLT-005: hygienic module_loader.rs & resolve_stdlib_dir (~480 LOC) + lexer/parser/ast/mono impl/generic-enum/loop/or-pat (~680 LOC) + mir.rs/ref_eval.rs/prover.rs/opt.rs generalized inout & 4 TUI OsOps (~840 LOC) + stdlib/{option,result,ringbuf,os}.rsn (~460 LOC) + examples/06_design_patterns_and_tui.rsn & tests/v04/ twins (~980 LOC) + LANGUAGE_SPEC/GUIDE updates & gate PLT-006.sh (~410 LOC)
  - capability: raisin_v04_hygiene_inout_tui_patterns
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-007] Raisin `v0.5` Bare-Metal Networking, Zero-Parse LE Byte-Memory, Hardware Rotate Intrinsics & Crypto/Net Stdlib (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/{os,net}.rsn`, `tests/v05/`, `docs/grills/carbon_grill_v05_rpc.md`): Add Dedicated Unscaled `MirInst::ByteLoadLe` / `MirInst::ByteStoreLe` (`width ∈ {2,4,8}`, `mem::load_u16_le -> u32` with DBM `[0,65535]`, `mem::load_u32_le -> u32`, `mem::load_u64_le -> u64`, `mem::store_u{16,32,64}_le` with Static DBM `off + width <= buf.len`, `needs_full_prover`, Arena-Reset & `E_IMMUT_SLICE` Checks, Non-DCE `opt.rs` Guards), Hardware Rotate Pure Ops `MirInst::BitRot` (`bit::rotl32/rotr32/rotl64/rotr64`), and 11 Freestanding `OsOp` Networking/Timing/Process Syscalls (`MonotonicNs`, `UdpBind`, `UdpLocalPort`, `UdpSendTo`, `UdpRecvFrom`, `UdpSendMmsg`, `UdpRecvMmsg`, `UdpPoll`, `FdClose`, `Fork`, `WaitPid`) with Deterministic Virtual Loopback UDP & Fork Tables in `RefEval` (Strict Fail-Closed `count <= 64`, Overflow-Safe `stride * count <= buf.len`, `lens[i] <= stride`, `effect(io)`); Author `stdlib/net.rsn` (IPv4 Pack/Unpack, 256-Entry `@verify(strict)` CRC-16/CCITT-FALSE LUT, RFC SipHash-2-4 + `normalize_nonzero_mac`, RFC BLAKE3-256) & `tests/v05/` Positive/Negative Twin Corpus
  - layer: L15
  - depends_on: [PLT-006]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/os.rsn, stdlib/net.rsn, tests/v05/, docs/grills/carbon_grill_v05_rpc.md, verify/gates/PLT-007.sh
  - oracle: verify/gates/PLT-007.sh
  - tier: T3
  - budget: loc<3200
  - est_loc: 2450
  - estimate_basis: incremental delta over PLT-006: mir.rs/ref_eval.rs/prover.rs/opt.rs ByteLoadLe/ByteStoreLe/BitRot & 11 net/process OsOps (~1,120 LOC) + stdlib/net.rsn CRC16 LUT/SipHash-2-4/BLAKE3-256 & os.rsn wrappers (~620 LOC) + tests/v05/ twins & Carbon Grill record (~560 LOC) + gate PLT-007.sh (~150 LOC)
  - capability: raisin_v05_native_net_mem_rot
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-008] Raisin `v0.6` Post-Prover MIR Small-Function Inlining (`Opt-1`), Register-Resident Zero-Arena BLAKE3-256 / SipHash-2-4 (`stdlib/net.rsn`), and Fast RPO / Cached-DBM / Dense-Bitmask Static Prover (`Opt-3`) (`platform/raisin_prove_opt/`, `stdlib/net.rsn`, `verify/gates/PLT-008.sh`): Add Sound Acyclic MIR Small-Function Inliner (`opt.rs`: Single-Block In-Place + Multi-Block DAG Split, `arg_unique` Copy-Setup Eliminating `f(z, z)` Aliasing, `InoutWriteBack` Rewrite, Conservative `AliasClass::MayAlias` Reset on Inlined Memory/SubSlice Ops, Recursive-SCC Exclusion, 2-Round Post-Inline Cleanup, `RAISIN_NO_INLINE=1` OFAT Toggle); Optimize `stdlib/net.rsn` with Zero-Arena Register-Resident Single-Chunk `blake3_hash_single_chunk` (`len <= 1024 B`), Fully-Unrolled 7-Round Static Message Schedule & 2-Address In-Place `blake3_g`/`sipround`; Accelerate `prover.rs` with Reverse-Post-Order Priority-Heap Worklist (`compute_rpo_ranks`), In-Place `meet_in_place`/`widen_in_place`/`widen_to_top_in_place`, Dense `vreg_flags` O(1) `kill_vreg`, FNV-1a `FastMap`/`FastSet`, `u128` Bitset `RegionSet`, and Cached-Consistency + 1-Hop + Direct-Interval `proves_diff_fast` (`RAISIN_LEGACY_PROVER=1` OFAT Toggle); Strictly Exclude `Opt-2` (`io_uring`)
  - layer: L18
  - depends_on: [PLT-007]
  - owned_paths: platform/raisin_prove_opt/, stdlib/net.rsn, verify/gates/PLT-008.sh
  - oracle: verify/gates/PLT-008.sh
  - tier: T3
  - budget: loc<2800
  - est_loc: 1650
  - estimate_basis: incremental delta over PLT-007: opt.rs sound acyclic small-fn inliner (~580 LOC) + prover.rs RPO heap, cached-DBM 1-hop/interval fast path, vreg_flags & in-place lattice meet/widen (~650 LOC) + stdlib/net.rsn register-resident single-chunk BLAKE3 & 2-addr crypto (~290 LOC) + lib.rs Opt-1/Opt-3 parity unit tests & gate PLT-008.sh (~130 LOC)
  - capability: raisin_v06_inline_regcrypto_fastprover
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-011] Raisin `v0.9` Frontend Soundness, Prover Contract Completeness, Iterative Heap `RefEval`, `@must_use`/Literal Inference & RFC 8489 20B STUN Interop (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/`, `tests/v09/`, `docs/V09_REFACTOR_BLUEPRINT.md`, `docs/grills/carbon_grill_v09_refactor.md`): Resolve Issues `#6`, `#8` (P2-light), `#11`, `#12`, `#14`, `#15` (parser/diag), `#16`, `#17`, `#18`, `#20`, `#21` per Carbon-Locked `docs/V09_REFACTOR_BLUEPRINT.md`: (1) Strict `eval_const_expr` type-matching, mixed-suffix rejection, `i32::MIN`/`i64::MIN` negation & range checks (`#18`); (2) Short-circuit `&&`/`||` via direct `FnLower::lower_cond` CFG branches for `If`/`While`, value-diamond for value contexts, `UnaryOp::Not` `cmp_defs` inversion & frozen `E_LOGIC_NON_BOOL` at binary span (`#14`); (3) Hygienic `FnLower::lower_contract` constant folding, by-value `mut`-param entry snapshot, `E_CONTRACT_UNSUPPORTED` on unsupported shapes/`inout` in `ensures`/symbolic `*%`, `Eq`/`Ne` const & `ConstBool` intervals, `result.len` & verified `callee.ensures` call-site injection (`#11`, `#16`); (4) Non-wrapping `Mul` `ProductBound` monotone row-major `a * w + b` proving (`w_pos` via `x < w`, `i128::checked_mul` callsite guard), unsigned `E_ARITH_OVERFLOW` display clamp, transitive lower-bound propagation, `SliceLen`/tail-subslice interval propagation (`#20`), and `ContractExpr::Field`/`FieldLen` struct-field contracts (`#21`) (`#12`); (5) Explicit `Vec<EvalFrame>` heap-stack `RefEval` (default `8,192`, `EvalConfig`, `inout`/`Agg` write-back, full-stack `OsOp::Exit` unwind, `250M` global step cap) (`#17`); (6) RFC 8489 20B plain + sequential-TLV `FINGERPRINT` STUN Binding in `stun_handle_binding_base`/`fast` preserving 96B SHA-NI+PCLMUL fast path & failing closed on unauthenticated `MI`/`MI-SHA256` (`#6`); (7) Parser trailing `;` recovery & deduplicated `diag::render_diagnostics` (`#15`); (8) `Attr::MustUse` on `Call`+`MethodCall` (`E_UNUSED_MUST_USE`) + bidirectional local int-literal inference (`#8`) + `tests/v09/` positive/negative twins
  - layer: L21
  - depends_on: [PLT-008]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/, tests/v09/, docs/V09_REFACTOR_BLUEPRINT.md, docs/grills/carbon_grill_v09_refactor.md, verify/gates/PLT-011.sh
  - oracle: verify/gates/PLT-011.sh
  - tier: T3
  - budget: loc<3400
  - est_loc: 2350
  - estimate_basis: incremental delta over PLT-008: raisin_core strict const, lower_cond short-circuit, Attr::MustUse & bidirectional int inference, iterative Vec<EvalFrame> RefEval, parser semi recovery & diag::render_diagnostics (~880 LOC) + raisin_prove_opt hygienic contract folding, mut-param snapshot, callee ensures, ProductBound monotone a*w+b, unsigned overflow display & Not cmp_defs (~780 LOC) + stdlib/webrtc_stun.rsn 20B/40B RFC 8489 STUN & @must_use annotations (~240 LOC) + tests/v09/ twins & gate PLT-011.sh (~450 LOC)
  - capability: raisin_v09_issue_refactor_hardening
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-012] Raisin `v0.10` Minimalist P0 Soundness/Frontend/Stdlib Sealing, Granlund–Montgomery `MulHiU64` Constant `Div`/`Rem`, Prover Mask/`Rem`/Alias Completeness & `u64` Hardware Primitives (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `platform/raisin_tt/`, `stdlib/`, `tests/v010/`, `docs/V010_MINIMALIST_BLUEPRINT.md`): Execute Cut-1 & Cut-2 Platform layers per `docs/V010_MINIMALIST_BLUEPRINT.md`: (1) Seal `S1+S3` (delete unsound `!fits` `ProductBound` & tautological `.min(phi)`), `S2+S2-ext1+S2-ext2` (unified `collect_call_mutated_vregs` incl. `extern_value_inout_flags` + callee struct-field `ensures` + wrapped-`MutSlice` alias), `S4` (parenthesized `format_nat_expr` + balanced-paren recursive-descent `parse_simple_nat` + `export_to_lean4`), and `S5` (`UnaryOp::Neg` in `needs_full_prover` + signed `INT_MIN` overflow check); (2) Seal `M1–M8` (nested struct SROA assign, reject payload-enum `==`/`!=`, `SubSlice.hi: Option<ExprId>`, `for` `start`/`end` snapshot, `match` int pattern range/suffix/dup check, `AeadOpen` `resolve_root` overlap check, reject `f32/f64 <-> bool` cast & illegal compound-assign ops); (3) Seal stdlib security siblings `B3` (RFC 3550/8285 RTP CSRC+extension AAD & slice checks in `webrtc_stun.rsn`), `B4` (`crypto_tls13.rsn` `key_share` clamp + `seal_record` check + `Finished` 3B len + SPKI EOF), and `B5` (`crypto_p256.rsn` strict X.690 DER integer validation); (4) Add Cut-2 platform levers `P-03` (Granlund–Montgomery `MulHiU64` non-pow2 constant `Div`/`Rem` in `opt.rs` + `extern` inout mask), `P-04` (unified `tighten_with_aliases`, variable-mask `BitAnd`, `Div`/`Rem` bounds, `for lo..hi` `set_diff`, `SubSlice` DBM `diff`), and `P-06` (`simd::eq_mask_u8`, `bit::ctz64`, `mem::prefetch_r0` MIR + `RefEval`) + `tests/v010/` corpus
  - layer: L24
  - depends_on: [PLT-011]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, platform/raisin_tt/, stdlib/, tests/v010/, docs/V010_MINIMALIST_BLUEPRINT.md, verify/gates/PLT-012.sh
  - oracle: verify/gates/PLT-012.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1180
  - estimate_basis: incremental delta over PLT-011: prover.rs S1-S5 + P1/P3/P5/P6/BitAnd (~220 LOC) + opt.rs Granlund-Montgomery MulHiU64 & extern inout mask (~110 LOC) + raisin_core/raisin_tt M1-M8, S4 paren parser & 3 u64 primitives (~290 LOC) + stdlib B3/B4/B5 security fixes (~160 LOC) + V010 blueprint, tests/v010/ & PLT-012.sh (~400 LOC)
  - capability: raisin_v010_minimalist_platform
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-013] Raisin `v0.11` Platform Prover/Contract Completeness (`#23`, `#26`–`#36`, `#40`–`#44`, `#46`), `v4f64`/Full-Compare SIMD + HW `sqrt` + `cpu::runtime_caps`, and Complete Pure-`.rsn` JEDEC-Aware BLAS / NumPy / SciPy / Pandas Stdlib (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/`, `tests/v011/`, `docs/V011_BLAS_BLUEPRINT.md`, `docs/learn/blas_numpy_scipy_pandas_jedec_1to1.md`): Execute Cut-1 Platform & Stdlib layers per `docs/V011_BLAS_BLUEPRINT.md`: (1) Seal P0 platform bugs `#43` (contract const folding range check `E_LIT_OVERFLOW`), `#32`+`#48` (real CFG dominator back-edge test `dominates(si, bi)` + type-clamped unsigned `widen_in_place >= 0`), and `#46` (no dead const-eq DBM nodes + O(1) interval check before DBM cap + component-local Bellman-Ford); (2) Complete all 13 Prover/Contract/Diagnostic P1s: `#23` (post-state-only `ensures` on `inout` params & struct fields), `#26` (multi-slice `ProductBound` matching), `#31`+`#33` (`ProductBound` interval intersection with `interval_mul_checked`), `#36` (float→int cast range), `#34` (unsigned `!= 0` / `== 0` false-branch `>= 1`), `#29` (`s.len >= start + N` `start.hi` narrowing + same-offset dual sub-slice relation), `#27` (fitting int cast equality & repeated cast reuse), `#40`+`#30` (loop exit negated guard + threshold widening), `#35` (`span` on `Binary`/`Unary`/`Cast`, `unbounded` formatting, failing `requires` clause text), `#41` (`a+b<=K`, `w*K`, `i<w*h`, `||`, `result==w*h`), `#42` (returned struct `ensures(result.field.len >= cap)`), `#44` (interprocedural return-slice provenance), plus `#28` (unit-variant `==`/`!=` on payload enum + `RefEval` fix); (3) Add `v4f64` alias, `SimdOp::{CmpGt, CmpGe, CmpNe}` + `F64` `RefEval`, `UnaryOp::Sqrt`, and `OsOp::CpuCaps`; (4) Ship `stdlib/math.rsn` (`#38`), `stdlib/hashmap.rsn` (`#45`), `stdlib/blas.rsn` (complete Level 1/2/3 + strided-batched + pre-packed + fused bias/act epilogue + `omatcopy`/`imatcopy`/`geam` + JEDEC contiguous packing & 4K-skew), `stdlib/ndarray.rsn` (NumPy/`ndarray`), `stdlib/linalg.rsn` (SciPy LU/Cholesky/QR/TRSM/solve/inv/det), `stdlib/dataframe.rsn` (Pandas/Polars columnar filter/groupby/rolling/corr) + `tests/v011/` corpus & `PLT-013.sh`
  - layer: L27
  - depends_on: [PLT-012]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/, tests/v011/, docs/V011_BLAS_BLUEPRINT.md, docs/learn/blas_numpy_scipy_pandas_jedec_1to1.md, verify/gates/PLT-013.sh
  - oracle: verify/gates/PLT-013.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3450
  - estimate_basis: incremental delta over PLT-012: raisin_core #43/#28/#35 spans/v4f64/Sqrt/CpuCaps/RefEval (~340 LOC) + raisin_prove_opt #32/#48/#46/#23/#26/#27/#29/#30/#31/#33/#34/#35/#36/#40/#41/#42/#44 (~780 LOC) + stdlib/blas.rsn, ndarray.rsn, linalg.rsn, dataframe.rsn, math.rsn, hashmap.rsn (~1,680 LOC) + docs/V011_BLAS_BLUEPRINT.md, 1:1 learn canon, tests/v011/ & PLT-013.sh (~650 LOC)
  - capability: raisin_v011_blas_prover_simd_platform
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-014] Raisin `v0.12` `#39` 64B-Aligned `.rodata` Const Numeric Slices (`Slice<f32|f64|i32|u32|i64|u64|u8|bool>`), Complete C99 `stdlib::math`, `stdlib::complex` (`Complex32`/`Complex64`), Strided `incx`/`incy` + Banded/Packed L2 + Blocked L3 & Complete `C`/`Z` Complex BLAS (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/`, `tests/v012/`): Execute Wave-13 Platform & Stdlib per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) Implement `#39` `ExprKind::ArrayLit` parser/mono/loader/const-eval/MIR/RefEval/Prover (`Aligned64` `.rodata` numeric slices + float const folding); (2) Expand `stdlib/math.rsn` to full C99 `libm` (`isnan`/`isinf`/`isfinite`/`copysign`/`signbit`/`ldexp`/`frexp`/`pow`/`log2`/`log10`/`expm1`/`log1p`/`cbrt`/`hypot`/`tan`/`asin`/`acos`/`atan`/`sinh`/`cosh`/`asinh`/`acosh`/`atanh`/`round`/`trunc`/`fmod`/`remainder`/`nextafter` × `f32`/`f64`); (3) Add `stdlib/complex.rsn` (`Complex32`/`Complex64` ops, overflow-safe `abs`, `arg`, `conj`, `exp`, `log`, `sqrt`, `sin`, `cos`); (4) Add `stdlib/blas_ext.rsn` (strided `incx`/`incy` L1 + `rotm`/`rotmg`/`sdsdot`/`dsdot`, full Banded/Packed real L2 `gbmv`/`sbmv`/`tbmv`/`tbsv`/`spmv`/`spr`/`spr2`/`tpmv`/`tpsv` × `S`/`D`, blocked L3 wrappers delegating interior blocks to BLIS `sgemm`/`dgemm`) and `stdlib/blas_complex.rsn` (full Netlib `C`/`Z` L1, L2 Hermitian/General/Banded/Packed, L3 `cgemm`/`zgemm`/`chemm`/`zhemm`/`csymm`/`zsymm`/`cherk`/`zherk`/`cher2k`/`zher2k`/`csyrk`/`zsyrk`/`csyr2k`/`zsyr2k`/`ctrmm`/`ztrmm`/`ctrsm`/`ztrsm` with 3M/BLIS complex blocking) + `tests/v012/` corpus & `PLT-014.sh`
  - layer: L30
  - depends_on: [PLT-013]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/, tests/v012/, verify/gates/PLT-014.sh
  - oracle: verify/gates/PLT-014.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3850
  - estimate_basis: #39 ArrayLit & typed RodataSlice across raisin_core + prover (~280 LOC) + full C99 stdlib/math.rsn (~520 LOC) + stdlib/complex.rsn (~320 LOC) + stdlib/blas_ext.rsn (~1,150 LOC) + stdlib/blas_complex.rsn (~1,280 LOC) + tests/v012/ & PLT-014.sh (~300 LOC)
  - capability: raisin_v012_complete_4prefix_blas_libm_rodata_slices
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-015] Raisin `v0.13` `#8` Native Atomics (`atomic::*`), Freestanding Linux Threads (`os::thread_spawn_raw`/`thread_exit`/`futex_wait`/`futex_wake`), `stdlib::sync`, `stdlib::parallel` & Low-Precision `stdlib::blas_ai` (`f16`/`bf16`/`i8` GEMM + `gemm_batched`) (`platform/raisin_core/`, `platform/raisin_prove_opt/`, `stdlib/`, `tests/v013/`): Execute Wave-14 Platform & Stdlib per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) Add `MirInst::Atomic` (`LoadU32`/`StoreU32`/`FetchAddU32`/`CasU32`/`LoadU64`/`StoreU64`/`FetchAddU64`/`CasU64`/`Fence`) and `OsOp::{FutexWait,FutexWake,ThreadClone,ThreadExit}` across `raisin_core`, `raisin_prove_opt` (bounds, mutability, arena UAF & `effect(io)` enforcement), and `ref_eval`; (2) Add `stdlib/sync.rsn` (spinlock, futex mutex, barrier, latch, SPSC ring buffer) & `stdlib/parallel.rsn` (disjoint worker tile partitioning, NUMA first-touch & multi-core `jc`/`ic` BLIS parallel GEMM); (3) Add `stdlib/blas_ai.rsn` (IEEE-754 `f16` binary16 & `bf16` conversions, `hgemm`, `sbgemm`, `igemm_i8_i32`, `sgemm_batched`, `dgemm_batched`, `gemm_ex`) + `tests/v013/` & `PLT-015.sh`
  - layer: L33
  - depends_on: [PLT-014]
  - owned_paths: platform/raisin_core/, platform/raisin_prove_opt/, stdlib/, tests/v013/, verify/gates/PLT-015.sh
  - oracle: verify/gates/PLT-015.sh
  - tier: T3
  - budget: loc<4200
  - est_loc: 2850
  - estimate_basis: MirInst::Atomic & OsOp thread/futex across core+prover+opt+ref_eval (~420 LOC) + stdlib/sync.rsn (~340 LOC) + stdlib/parallel.rsn (~520 LOC) + stdlib/blas_ai.rsn (~1,150 LOC) + tests/v013/ & PLT-015.sh (~420 LOC)
  - capability: raisin_v013_threads_atomics_parallel_blas_ai_gemm
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-016] Raisin `v0.14` Complete Core LAPACK Pure-`.rsn` Stdlib (`stdlib/linalg_factor.rsn`, `stdlib/linalg_svd.rsn`, `stdlib/linalg_eig.rsn`, `stdlib/linalg_high.rsn`, `tests/v014/`): Execute Wave-15 Core LAPACK per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/linalg_factor.rsn` (blocked `dgetrf`/`dgetrs`/`dgetri`, `dpotrf`/`dpotrs`/`dpotri`, symmetric indefinite `dsytrf`/`dsytrs` LDLT, blocked Householder WY `dgeqrf`/`dorgqr`/`dormqr`, column-pivoted `dgeqp3`); (2) `stdlib/linalg_svd.rsn` (Householder bidiagonal `dgebrd`, Givens/Jacobi/Golub-Kahan `dgesvd`/`dgesdd` thin & full SVD + singular values `svdvals`); (3) `stdlib/linalg_eig.rsn` (symmetric tridiagonal `dsytrd` + implicit QL/QR `dsyevd`/`dsyev`, generalized symmetric `dsygv`, general Hessenberg `dgehrd` + Francis double-shift QR real Schur `dhseqr` + `dgeev` complex/real eigenvalues); (4) `stdlib/linalg_high.rsn` (`lstsq`, `pinv`, `cond`, `matrix_rank`, `null_space`, `orth`, Higham Padé-13 `expm`, inverse scaling & squaring `logm`, Denman-Beavers/Schur `sqrtm`, banded `dgbsv`, tridiagonal `dgtsv`/`dptsv`) + `tests/v014/` & `PLT-016.sh`
  - layer: L36
  - depends_on: [PLT-015]
  - owned_paths: stdlib/, tests/v014/, verify/gates/PLT-016.sh
  - oracle: verify/gates/PLT-016.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3800
  - estimate_basis: stdlib/linalg_factor.rsn (~950 LOC) + stdlib/linalg_svd.rsn (~850 LOC) + stdlib/linalg_eig.rsn (~950 LOC) + stdlib/linalg_high.rsn (~780 LOC) + tests/v014/ & PLT-016.sh (~270 LOC)
  - capability: raisin_v014_complete_core_lapack
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-017] Raisin `v0.15` True N-D NumPy Tensor Engine Pure-`.rsn` Stdlib (`stdlib/ndarray_nd.rsn`, `stdlib/ndarray_ops.rsn`, `tests/v015/`): Execute Wave-16 N-D NumPy Engine per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/ndarray_nd.rsn` (`NdMeta` `ndim<=8` shape/strides/offset, C/F contiguity, general N-D broadcasting stride synthesis, zero-copy `reshape`/`transpose`/`swapaxes`/`moveaxis`/`squeeze`/`expand_dims`/`slice_axis`, multi-dtype `NdF64`/`NdF32`/`NdI64`/`NdU64`/`NdBool`/`NdC64`, N-D creation `arange`/`linspace`/`logspace`/`geomspace`/`meshgrid`/`diag`/`tril`/`triu`, broadcasted binary ufuncs, `concatenate`/`stack`/`vstack`/`hstack`/`split`/`tile`/`repeat`/`pad`/`roll`/`flip`/`rot90`); (2) `stdlib/ndarray_ops.rsn` (BLAS-backed batched N-D `matmul`, `tensordot`, `einsum` pair lowering, `kron`/`outer`/`inner`/`vdot`/`cross`, axis & `nan*` reductions, `median`/`percentile`/`quantile`, `unique`/`searchsorted`/`isin`/`bincount`/`histogram`/`histogram2d`/`interp`/`convolve`/`correlate`/`diff`/`gradient`/`trapezoid`) + `tests/v015/` & `PLT-017.sh`
  - layer: L39
  - depends_on: [PLT-016]
  - owned_paths: stdlib/, tests/v015/, verify/gates/PLT-017.sh
  - oracle: verify/gates/PLT-017.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3200
  - estimate_basis: stdlib/ndarray_nd.rsn (~1,450 LOC) + stdlib/ndarray_ops.rsn (~1,400 LOC) + tests/v015/ & PLT-017.sh (~350 LOC)
  - capability: raisin_v015_true_nd_numpy_tensor_engine
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-018] Raisin `v0.16` `stdlib::fft`, `stdlib::sparse` & `stdlib::random` Pure-`.rsn` Stdlib (`stdlib/fft.rsn`, `stdlib/sparse.rsn`, `stdlib/random.rsn`, `tests/v016/`): Execute Wave-17 per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/fft.rsn` (Radix-2 Cooley-Tukey + Bluestein Chirp-Z arbitrary/prime-`N` O(N log N) `fft_1d`/`ifft_1d`/`rfft_1d`/`irfft_1d`/`fft_2d`/`ifft_2d`, Makhoul O(N log N) `dct_ii`/`idct_ii`/`dst_ii`/`idst_ii`, `fftfreq`/`rfftfreq`/`fftshift`/`ifftshift`); (2) `stdlib/sparse.rsn` (`CsrF64`/`CscF64`/`CooF64`, `coo_to_csr`/`csr_to_csc`/`csr_transpose`, `csr_spmv`/`csr_spmm`/`csr_add`/`csr_ilu0`/`csr_ilu0_apply`, Krylov `csr_cg`/`csr_pcg`/`csr_bicgstab`/`csr_gmres`/`csr_minres`); (3) `stdlib/random.rsn` (`SplitMix64`, `Pcg64`, `Xoshiro256PP`, `Philox4x32`, `uniform`/`integers`/`normal`/`exponential`/`gamma`/`beta`/`chisquare`/`student_t`/`f_dist`/`lognormal`/`weibull`/`cauchy`/`laplace`/`binomial`/`poisson`/`geometric`/`multivariate_normal`/`shuffle`/`choice`) + `tests/v016/` & `PLT-018.sh`
  - layer: L42
  - depends_on: [PLT-017]
  - owned_paths: stdlib/, tests/v016/, verify/gates/PLT-018.sh
  - oracle: verify/gates/PLT-018.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3400
  - estimate_basis: stdlib/fft.rsn (~950 LOC) + stdlib/sparse.rsn (~1,200 LOC) + stdlib/random.rsn (~950 LOC) + tests/v016/ & PLT-018.sh (~300 LOC)
  - capability: raisin_v016_fft_sparse_random_engine
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-019] Raisin `v0.17` `stdlib::special` & `stdlib::stats` Pure-`.rsn` Stdlib (`stdlib/special.rsn`, `stdlib/stats.rsn`, `tests/v017/`): Execute Wave-18 per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/special.rsn` (64B `.rodata` Lanczos/Bernoulli tables, `erf`/`erfc`/`erfcx`/`erfinv`/`erfcinv`/`ndtr`/`ndtri`, `gamma`/`gammaln`/`gammasgn`/`digamma`/`trigamma`/`gammainc`/`gammaincc`/`gammaincinv`, `beta`/`betaln`/`betainc`/`betaincinv`/`binom`/`factorial`, Bessel `j0`/`j1`/`jn`/`y0`/`y1`/`i0`/`i1`/`k0`/`k1`, `airy_ai`, AGM `ellipk`/`ellipe`, orthogonal polys, `lambertw`, `zeta`, `exp1`/`expi`/`sici`, `expit`/`logit`/`logsumexp`/`softmax`/`entr`/`rel_entr`/`kl_div`); (2) `stdlib/stats.rsn` (18 distributions × `{pdf/pmf,logpdf,cdf,sf,ppf,mean,var}`, descriptive/rank/correlation/KDE, and 10 hypothesis tests) + `tests/v017/` & `PLT-019.sh`
  - layer: L45
  - depends_on: [PLT-018]
  - owned_paths: stdlib/, tests/v017/, verify/gates/PLT-019.sh
  - oracle: verify/gates/PLT-019.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 3400
  - estimate_basis: stdlib/special.rsn (~1,550 LOC) + stdlib/stats.rsn (~1,550 LOC) + tests/v017/ & PLT-019.sh (~300 LOC)
  - capability: raisin_v017_scipy_special_and_stats
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-020] Raisin `v0.18` `stdlib::{optimize,integrate,interpolate,signal,spatial}` Pure-`.rsn` Stdlib (`stdlib/optimize.rsn`, `stdlib/integrate.rsn`, `stdlib/interpolate.rsn`, `stdlib/signal.rsn`, `stdlib/spatial.rsn`, `tests/v018/`): Execute Wave-19 per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/optimize.rsn` (1D roots/min, Nelder-Mead, BFGS/L-BFGS, Levenberg-Marquardt, Simplex LP, Hungarian assignment); (2) `stdlib/integrate.rsn` (`.rodata` GK15 adaptive `quad`, Simpson/Romberg/cumtrapz, RK23/RK45 Dormand-Prince & stiff BDF); (3) `stdlib/interpolate.rsn` (CubicSpline via `dgtsv`, PCHIP, Akima, Cox–de Boor B-spline, bilinear grid, RBF); (4) `stdlib/signal.rsn` (`fftconvolve`, 7 windows, `firwin`/`lfilter`/`sosfilt`/`sosfiltfilt`/`butter`, `periodogram`/`welch`/`hilbert`/`detrend`/`find_peaks`/`savgol`); (5) `stdlib/spatial.rsn` (BLAS `cdist`/`pdist`, balanced `KDTree`, 2D ConvexHull & Delaunay) + `tests/v018/` & `PLT-020.sh`
  - layer: L48
  - depends_on: [PLT-019]
  - owned_paths: stdlib/, tests/v018/, verify/gates/PLT-020.sh
  - oracle: verify/gates/PLT-020.sh
  - tier: T3
  - budget: loc<4900
  - est_loc: 4100
  - estimate_basis: optimize (~850) + integrate (~750) + interpolate (~700) + signal (~850) + spatial (~750) + tests/v018 & PLT-020.sh (~200)
  - capability: raisin_v018_scipy_domains_opt_int_interp_sig_spatial
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-021] Raisin `v1.0-sci` Industrial DataFrame v2 & Zero-Copy SIMD Columnar I/O Pure-`.rsn` Stdlib (`stdlib/dataframe_v2.rsn`, `stdlib/io_table.rsn`, `tests/v019/`): Execute Wave-20 per `docs/SCIENTIFIC_STACK_ROADMAP_BLUEPRINT.md`: (1) `stdlib/dataframe_v2.rsn` (Arrow bit-packed `validity: MutSlice<u64>` null bitmaps, `fillna`/`ffill`/`bfill`/`dropna`, relational hash joins `inner`/`left`/`right`/`outer`/`semi`/`anti`, time-series `join_asof` backward/forward/nearest with tolerance, null-aware multi-key multi-agg `groupby`, `pivot`/`melt`/`concat`/`drop_duplicates`, multi-key stable `sort_values`, `rolling_mean`/`rolling_std`/`ewm_mean`, Hinnant civil `DateTime64`, vectorized `StrColV2` ops); (2) `stdlib/io_table.rsn` (`simd::eq_mask_u8`+`bit::ctz64` SIMD CSV/TSV parser & writer with quotes/escapes/nulls, NDJSON columnar extractor, checksummed binary Arrow IPC columnar serializer & deserializer) + `tests/v019/` & `PLT-021.sh`
  - layer: L51
  - depends_on: [PLT-020]
  - owned_paths: stdlib/, tests/v019/, verify/gates/PLT-021.sh
  - oracle: verify/gates/PLT-021.sh
  - tier: T3
  - budget: loc<4800
  - est_loc: 2100
  - estimate_basis: stdlib/dataframe_v2.rsn (~1,050 LOC) + stdlib/io_table.rsn (~800 LOC) + tests/v019/ & PLT-021.sh (~250 LOC)
  - capability: raisin_v100_sci_dataframe_v2_simd_io_complete
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-022] Wave-21 `v1.0.1` Prover Hardening (`#52`, `#49`–`#51`, `#53`, `#56`), TLS 1.3 Validated ALPN (`#55`) & Complete Zero-Alloc `stdlib::json` (`#54`): Execute Wave-21 per `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`: (1) Fix P0 `#52` in `platform/raisin_prove_opt/src/prover.rs` (selective `ensures`-field DBM binding + **1-pivot Fourier-Motzkin transitive edge splice** before deleting dead DBM nodes so `>= 32` 4-field struct bindings stay well under 128-node cap with zero lost transitive bounds); (2) Fix all 5 P1 Prover completeness bugs (`#49` finite-lattice `slice_len_intervals: HashMap<VReg, Interval>` CFG meet with `0` fresh VRegs in `meet_in_place` + `E_POSTCONDITION_UNPROVEN`, `#50` guard-to-diff propagation in `tighten_with_aliases`, `#51` `Shr`/`Shl` transfers strictly guarded by `!ty.is_signed() && li.lo >= 0 && k < bit_width`, `#53` `Ne(a,b)` refining `a <= b` to `a < b`, `#56` intersecting `insert_interval` + bounded fixpoint `ingest_contract`); (3) Fix `#55` in `stdlib/crypto_tls13.rsn` (`tls13_client_build_hello_ex` wire-validated ALPN, default `http/1.1`, public state helpers, server `EncryptedExtensions` ALPN check); (4) Close `#54` in `stdlib/json.rsn` (all 6 readers incl. `json_array_numbers` + RFC-8259-escaping writers incl. `json_copy_members_except`) + `tests/v101/` & `PLT-022.sh`
  - layer: L55
  - depends_on: [top#M-022]
  - owned_paths: platform/raisin_prove_opt/src/prover.rs, stdlib/crypto_tls13.rsn, stdlib/json.rsn, tests/v101/, verify/gates/PLT-022.sh
  - oracle: verify/gates/PLT-022.sh
  - tier: T2
  - budget: loc<1800
  - est_loc: 960
  - estimate_basis: prover.rs #52 FM-splice+#49-#51+#53+#56 (~280) + crypto_tls13.rsn #55 (~80) + stdlib/json.rsn #54 (~380) + tests/v101/ & PLT-022.sh (~220)
  - capability: raisin_v101_prover_tls_json_closure
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-023] Wave-22A `v1.1-mem` Compiler Core — `#8` `MirType::Array` Runtime Indexing + Strided `Table`, `ExtentPool`/`with_extent` & `ArenaFreeze` (`F02` Sibling-Alias & All-Mutation Prover): Execute Wave-22 compiler core per `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`: (1) Close `#8` frontend/MIR/RefEval/prover (`MirType::Array { elem: PrimType, len: u32 }`, `1 <= len <= 4096`, runtime-indexed `ArrayLoad`/`ArrayStore` with DBM `BoundsProof` `0 <= idx < len`, packed `align_up_8(len * elem.byte_size())`, strided `row * len + idx` `SoaColumn` in `Table<T>`, `SROA` exclusion for runtime-indexed arrays, C99 header ABI); (2) Add `MirType::ExtentPool(Option<String>)`, 5 MIR ops (`ExtentPoolInit/Destroy`, `ExtentMapRo`, `ExtentUnmap`, `ExtentSlice` bracketed by `LeaseEnter`/`LeaseExit` unwinding on early `return`/`break`), `ArenaFreeze`, and VM/UDS/`#25` `OsOp` variants (`rt_sigprocmask`, `signalfd`, `eventfd`, `timerfd_*`, `setsockopt`/`getsockopt`, `udp_gso_gro`, `unix_listen`/`unix_connect`, `sendmsg_scm_rights`/`recvmsg_scm_rights`, `mmap_ro_fd`, `munmap`, `mprotect`, `madvise`, `mseal_permanent`, `memfd_create`, `ftruncate`, `fallocate`) in `platform/raisin_core/`; (3) Extend `platform/raisin_prove_opt/src/` (unify `ExtentPool`/`ExtentUnmap` into `fn_resets`+`leased_regions`; track monotone `frozen_regions` + `fn_freezes`, **rejecting `F02` call-site overlap between `args[ri]` (`ri ∈ fn_freezes[cid]`) and ANY sibling `MutSlice`/`Table`/`Arena` arg** while keeping `Slice` legal, and guarding `Store`, `SimdStore`, `ByteStore*`, `Atomic` write/RMW, `MemCopy`, crypto `dst`s, `OsCall` `MutSlice`s, `ArenaAlloc*`, `ArenaReset`) + `tests/v110/compiler/` & `PLT-023.sh`
  - layer: L58
  - depends_on: [top#M-023]
  - owned_paths: platform/raisin_core/src/, platform/raisin_prove_opt/src/, tests/v110/compiler/, verify/gates/PLT-023.sh
  - oracle: verify/gates/PLT-023.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1150
  - estimate_basis: #8 MirType::Array + ArrayLoad/Store + SoA + SROA (~360) + ExtentPool/ArenaFreeze/OsOp/RefEval (~380) + prover.rs F02 freeze/lease checks (~220) + tests/v110/compiler/ & PLT-023.sh (~190)
  - capability: raisin_v110_compiler_array_extent_freeze
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-024] Wave-22B `v1.1-mem` Platform Stdlib — Complete `#25` Linux Daemon/GSO/GRO/UDS Syscalls (`stdlib/os.rsn`), Shared `SlabABI v1` (`stdlib/extent.rsn`) & `<= 6`-GPR C-ABI `stdlib/slab_kernel.rsn`: Execute Wave-22 stdlib platform per `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`: (1) Expose complete `#25` wrappers in `stdlib/os.rsn` (`rt_sigprocmask`, `signalfd`, `eventfd`, `timerfd_create/settime`, `setsockopt`/`getsockopt`, **`UDP_SEGMENT` (GSO) + `UDP_GRO`**, `unix_listen`/`unix_connect`, **`sendmsg_scm_rights` + `recvmsg_scm_rights`**, TCP `MSG_NOSIGNAL`, `mmap_ro_fd`, `munmap`, `mprotect`, `madvise`, `mseal_permanent` singleton-only, `memfd_create`, `fallocate`); (2) Implement byte-exact Little-Endian `SlabABI v1` codecs (`64B` `SlabHeaderV1`, `64B` `TurnFrameHeaderV1`, `16B` `ContentAtomV1`, `64B` `SpineHeaderV1`, **exact `32B` zero-padding `SpineEntryV1`**, `256B` `BranchManifestV1`, `CatalogROSlab v1`) in `stdlib/extent.rsn`; (3) Implement `@export` `<= 6`-GPR C-ABI `stdlib/slab_kernel.rsn` (`raisin_slab_verify_frame`, `raisin_slab_scan_spine`, `raisin_slab_crc32c`, `raisin_slab_scatter_plan`) matching `verify/conformance/slab_abi_v1.tsv` 100% + `tests/v110/stdlib/` & `PLT-024.sh`
  - layer: L59
  - depends_on: [PLT-023]
  - owned_paths: stdlib/os.rsn, stdlib/extent.rsn, stdlib/slab_kernel.rsn, tests/v110/stdlib/, verify/gates/PLT-024.sh
  - oracle: verify/gates/PLT-024.sh
  - tier: T2
  - budget: loc<1800
  - est_loc: 920
  - estimate_basis: stdlib/os.rsn complete #25+VM+UDS (~280) + stdlib/extent.rsn SlabABI v1 (~260) + stdlib/slab_kernel.rsn <=6-GPR C-ABI (~190) + tests/v110/stdlib/ & PLT-024.sh (~190)
  - capability: raisin_v110_stdlib_os_extent_slab_kernel
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-025] Wave-23A `v1.2-pi` Crypto & Net Platform — Complete `#7` (`AES-NI` + 4-Block `VAES` + `PCLMULQDQ`/`VPCLMULQDQ` GCM), Production TLS 1.3 (`16B`-Key `0x1301`, RSA-2048/P-256 + `.roslab` SPKI Pins, `tls13_seal_gather`), `stdlib/dns.rsn` & `stdlib/http1.rsn`: Execute Wave-23 crypto/net platform per `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`: (1) Add `AesEnc`/`AesEncLast`/`AesKeyGen`/`VaesEnc4`/`GhashMul` MIR intrinsics + `stdlib/crypto_aes.rsn` + `--cpu dispatch` scalar fallback (honestly closing `#7` incl. VAES!); (2) Upgrade `stdlib/crypto_tls13.rsn`: derive **16-byte** HKDF traffic key for `0x1301` (`TLS_AES_128_GCM_SHA256`) vs `32B` for `0x1303`, implement `RSA-2048` (`e=65537`) + `P-256` `CertificateVerify`, enforce fail-closed `.roslab` SPKI SHA-256 pin allowlist, handle post-handshake `NewSessionTicket` (`0x04`) + `16 KiB` multi-record HS buffer, and implement **`tls13_seal_gather`** streaming AEAD splicer (gathers `TurnFrame` `ContentAtomV1` slices + dynamic `cache_control` into a reusable `16 KiB` plaintext block -> AEAD seal -> `os::tcp_write`, NEVER plaintext `tcp_writev2` over TLS!); (3) Add zero-alloc `stdlib/dns.rsn` (`/etc/resolv.conf` UDP/TCP resolver) and `stdlib/http1.rsn` (chunked/SSE parser) + `tests/v120/net/` & `PLT-025.sh`
  - layer: L62
  - depends_on: [top#M-024]
  - owned_paths: platform/raisin_core/src/, stdlib/crypto_aes.rsn, stdlib/crypto_tls13.rsn, stdlib/dns.rsn, stdlib/http1.rsn, tests/v120/net/, verify/gates/PLT-025.sh
  - oracle: verify/gates/PLT-025.sh
  - tier: T3
  - budget: loc<2200
  - est_loc: 1180
  - estimate_basis: AES-NI/VAES MIR+stdlib (#7, ~380) + crypto_tls13.rsn 16B key/RSA-P256/SPKI/NewSessionTicket/tls13_seal_gather (~360) + dns.rsn & http1.rsn (~260) + tests/v120/net/ & PLT-025.sh (~180)
  - capability: raisin_v120_aes_vaes_tls13_http1_dns
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-026] Wave-23B `v1.2-pi` Freestanding Zygote `tools/raisin_pi/` Shared-Overhead Agent Runtime & `<= 96 KiB` UDS-PTY Attach Client: Execute Wave-23 application leaf per `docs/V11_ZENPI_SHARED_MEM_BLUEPRINT.md`: build freestanding pure-`.rsn` `tools/raisin_pi/{main,zygote,session_slab,attach}.rsn`: pre-load shared `~/.zenpi/catalog.roslab` (dynamic profiles, skills, provider SPKI SHA-256 pins) into `Arena.freeze()` + singleton `os::mseal_permanent`; support BOTH single-process `epoll` `/btw` fibers AND zero-CoW `os::fork()` Zygote sandboxes over Parent-Chained `ExtentPool` (`SlabABI v1`) with mandatory post-`fork()` teardown of inherited `epfd`/`sigfd`/`listen_fd`, fresh `epoll_create1(CLOEXEC)`, and `os::getrandom()` entropy reset (`0` FD races, `0` AES-GCM nonce reuse); add `<= 96 KiB` PSS UDS-PTY thin client (`attach.rsn`) + `tests/v120/raisin_pi/` & `PLT-026.sh`
  - layer: L63
  - depends_on: [PLT-025]
  - owned_paths: tools/raisin_pi/, tests/v120/raisin_pi/, verify/gates/PLT-026.sh
  - oracle: verify/gates/PLT-026.sh
  - tier: T3
  - budget: loc<2400
  - est_loc: 1320
  - estimate_basis: tools/raisin_pi/{main,zygote,session_slab,attach}.rsn (~1,080) + tests/v120/raisin_pi/ & PLT-026.sh (~240)
  - capability: raisin_v120_zygote_raisin_pi
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-027] Wave-24 Rule-of-Two Codegen Platform Promotion (`platform/raisin_core/src/codegen_common.rs`): promote target-neutral backend infrastructure into `platform/raisin_core/` so BOTH `x86` (`targets/x86_backend/`) and `arm` (`targets/arm64_backend/`) share ONE canonical implementation with **zero `x86 <-> arm` sibling leaf imports** (net saving `~1,400 LOC`): (1) C99 `--emit header` prototype generator (`emit_c_header`, arch-neutral SysV x86-64 / AAPCS64 flat C-ABI rules); (2) parameterized ELF64 `ET_EXEC`/`ET_REL` layout helpers (`EM_X86_64=62` | `EM_AARCH64=183`, `p_align=4K|64K`, 64B `.rodata`, `.note.GNU-stack`); (3) DWARF v4 `.debug_line` builder; (4) shared `ArenaFreeze` `compute_frozen_arena_exclusions` analysis (forbidding Tier-1 stack-arena promotion across BOTH x86-64 and ARM64); (5) `TargetArch` (`X86_64Linux | Arm64Linux | Arm64MacOS`) & `ArmCpuFeatures` metadata + `tests/v130/codegen_common/` & `PLT-027.sh`
  - layer: L67
  - depends_on: [top#M-026]
  - owned_paths: platform/raisin_core/src/codegen_common.rs, platform/raisin_core/src/lib.rs, tests/v130/codegen_common/, verify/gates/PLT-027.sh
  - oracle: verify/gates/PLT-027.sh
  - tier: T2
  - budget: loc<1800
  - est_loc: 860
  - estimate_basis: codegen_common.rs C99 header + parameterized ELF64 + DWARF + frozen-arena analysis (~580) + lib.rs wiring (~40) + tests/v130/codegen_common/ & PLT-027.sh (~240)
  - capability: raisin_v130_codegen_common_rule_of_two
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-028] Wave-25 Zero-Arena Pi-v3 Usage-Only Ledger Stdlib (`stdlib/usage_ledger.rsn`), `<= 5`-GPR C-ABI Exports (`stdlib/slab_kernel.rsn`) & `raisin-pi` CLI Integration (`tools/raisin_pi/main.rsn`): implement pure zero-libc, zero-heap, zero-arena `stdlib/usage_ledger.rsn` containing (1) `usage_normalize` (`input_non_cached = sat_sub(sat_sub(in, cache_r), cache_w)`, `out_total = max(out, reas)`, `out_non_reas = sat_sub(out_total, reas)`), (2) `usage_encode_turn` writing RFC-8259 JSON-escaped Pi-v3 session header + `user` + `assistant` JSONL entries directly into caller's `MutSlice<u8>` stack buffer (`0` heap allocs, zero secrets/prompts), and (3) single-sweep zero-DOM `usage_scan_jsonl` jumping directly to `"\"usage\":{"` on assistant lines and accumulating `[turns, input_non_cached, cache_read, cache_write, output_non_reasoning, reasoning]`; re-export `raisin_usage_normalize` (2 GPRs), `raisin_usage_encode_turn` (5 GPRs), and `raisin_usage_scan_jsonl` (3 GPRs) from `stdlib/slab_kernel.rsn`; integrate self-check & `--usage-scan` into `tools/raisin_pi/main.rsn`; lock `RefEval` tests in `tests/v140/usage_ledger/` and verify via `verify/gates/PLT-028.sh`
  - layer: L71
  - depends_on: [top#M-028]
  - owned_paths: stdlib/usage_ledger.rsn, stdlib/slab_kernel.rsn, tools/raisin_pi/main.rsn, tests/v140/usage_ledger/, verify/gates/PLT-028.sh
  - oracle: verify/gates/PLT-028.sh
  - tier: T2
  - budget: loc<1200
  - est_loc: 680
  - estimate_basis: stdlib/usage_ledger.rsn (~390) + stdlib/slab_kernel.rsn exports (~50) + tools/raisin_pi/main.rsn (~45) + tests/v140/usage_ledger/ (~120) + PLT-028.sh (~75)
  - capability: raisin_v140_usage_ledger_pi_v3
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-029] Wave-26 `v1.5-occam` Prover Precision & Soundness (`#57`, `#58`, `#59`) + Non-SSA Mid-End (`verify_mir`, Single-Def Dominator GVN, Kill-Safe Local DSE, Bit-Exact `ConstFloat`): add `ContractExpr::Float { ty, bits }` + `lower_contract` float/const lowering & flat `Vec<u64>` bitset non-SSA `verify_mir` in `mir.rs`/`lib.rs`/`diag.rs`; implement wrap-safe ternary `SubRel` (`FLAG_SUB_REL=1<<7`, distinguishing mathematical `requires(off+len<=buf.len)` from runtime wrapped `if`, `!fits` lower-bound override for `integers_u64`, all 6 `ProofEnv` lifecycle hooks, call-site entailment), native `f32`/`f64` 4-corner IEEE-754 `PrvFpBound` (`else` retains `can_be_nan=true`, `-0.0` distinct, `fp_le` partial order, `Cast(U64->F64)` exact `[0, 2^53]`), and disjunct pruning in `prover.rs`; implement single-def pure Dominator GVN (counting `f.params`+`len_vreg`+secondary `len_dst`+`extern` `inout`, `(PrimType, u64)` float bits, O(I) DFS undo stack), non-SSA kill-safe intra-block DSE, and bit-exact `ConstFloat` folding in `opt.rs`/`lib.rs`; clamp `shuffle_u64` & add `ensures` contracts in `stdlib/random.rsn`; verify via `tests/v150/prover_midend/` & `verify/gates/PLT-029.sh`
  - layer: L74
  - depends_on: [PLT-028, top#M-030]
  - owned_paths: platform/raisin_core/src/mir.rs, platform/raisin_core/src/lib.rs, platform/raisin_core/src/diag.rs, platform/raisin_prove_opt/src/prover.rs, platform/raisin_prove_opt/src/opt.rs, platform/raisin_prove_opt/src/lib.rs, stdlib/random.rsn, tests/v150/prover_midend/, verify/gates/PLT-029.sh
  - oracle: verify/gates/PLT-029.sh
  - tier: T2
  - budget: loc<2800
  - est_loc: 2090
  - estimate_basis: mir.rs/lib.rs/diag.rs ContractExpr::Float + lower_contract + bitset non-SSA verify_mir (~440) + prover.rs wrap-safe SubRel (FLAG_SUB_REL=1<<7, !fits override, 6 ProofEnv lifecycle hooks, call-site entailment) + native f32/f64 4-corner PrvFpBound + fp_le + U64->F64 cast + disjunct pruning (~860) + opt.rs/lib.rs single-def GVN (params/len_dst/extern inout, u64 raw float bits, O(I) undo stack) + non-SSA kill-safe local DSE + bit-exact ConstFloat (~500) + stdlib/random.rsn shuffle_u64 clamp & ensures (~70) + tests/v150/prover_midend/ & PLT-029.sh (~220)
  - capability: raisin_v150_occam_prover_midend
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]

- [x] [PLT-030] Wave-26 Rule-of-Two Codegen Verification (`check_alloc`, `verify_emitted_elf64`, `verify_emitted_macho_arm64` w/ Exact A64 GPR `x18` Decoder) & Hardened 8-Field `TestConeSpec` Canonical Cone Hasher: promote shared `InstRegContract` + independent backward non-SSA `check_alloc` RA validator and always-on `verify_emitted_elf64` (vaddr-page disjointness, `p_offset % p_align == p_vaddr % p_align`, `p_filesz==0` `.bss` safe, `!(PF_W && PF_X)`) + `verify_emitted_macho_arm64` (`MH_OBJECT` section flags, `0 svc #0`, exact A64 GPR-class `x18` decoder covering `Rd`/`Rt`/`Rn`/`Rt2`/`Ra`/`Rs`/`Rm` incl. `CBZ`/`ADR`/`LDR q`) into `platform/raisin_core/src/codegen_common.rs` & `lib.rs` (zero `x86 <-> arm` imports); implement `OnceLock` `sha256(current_exe())` fingerprint, env-toggle hashing (`RAISIN_NO_INLINE`/`RAISIN_LEGACY_PROVER`), 8-field `TestConeSpec`, and canonical SHA-256 cone hasher (inlining `rodata[rodata_id]` bytes, struct/enum/SoA layouts, contracts, and `has_os_call || has_extern` purity gate) in `platform/raisin_prove_opt/src/cache.rs` & `lib.rs`; verify via `tests/v150/codegen_verify/` & `verify/gates/PLT-030.sh`
  - layer: L75
  - depends_on: [PLT-029]
  - owned_paths: platform/raisin_core/src/codegen_common.rs, platform/raisin_core/src/lib.rs, platform/raisin_prove_opt/src/cache.rs, platform/raisin_prove_opt/src/lib.rs, tests/v150/codegen_verify/, verify/gates/PLT-030.sh
  - oracle: verify/gates/PLT-030.sh
  - tier: T2
  - budget: loc<1800
  - est_loc: 1120
  - estimate_basis: codegen_common.rs/lib.rs InstRegContract + backward non-SSA check_alloc + vaddr-page/p_filesz=0 verify_emitted_elf64 + MH_OBJECT/A64 GPR-class x18 decoder verify_emitted_macho_arm64 (~680) + cache.rs/lib.rs OnceLock current_exe() fingerprint + 8-field TestConeSpec + inlined rodata/layout/contract canonical SHA-256 cone hasher + pure-cone IO/extern gate (~240) + tests/v150/codegen_verify/ & PLT-030.sh (~200)
  - capability: raisin_v150_occam_codegen_verify_rule_of_two
  - canon: [C-VURO-CORE, C-LEARN-ELF, C-LEARN-OPT, C-NGP-EXP]

- [x] [PLT-031] Wave-27 Full `stdlib/blas.rsn` Level 1/2/3 Roofline Overhaul & Mid-End Constant-Trip Loop Unrolling + Small-Array SROA (`stdlib/blas.rsn`, `platform/raisin_prove_opt/src/opt.rs`): add `requires` bounds + 4-acc FMA unrolling on `sdot`/`ddot` & 2x unrolling on `saxpy`/`daxpy`; vectorize `snrm2`/`dnrm2` (AVX-512 sum-of-squares w/ overflow/underflow Blue fallback), `sscal`/`dscal`/`scopy`/`dcopy`/`sasum`/`dasum`, `sger`/`dger`, `strsv`/`dtrsv`, 4-row fused `sgemv`/`dgemv`; overhaul `sgemm`/`dgemm` with direct ZMM/YMM interior-tile `C` update (zero scalar `c_tile` unpack), 4x K-unrolled pointer-induction microkernels, vectorized `pack_b`/`pack_a`, `sgemm_ws`/`dgemm_ws` + clamped scratch + zero-pack small-GEMM fast path, AVX-512 `ssyrk`/`dsyrk`, and cache-friendly `i,p,j` AVX-512 `strsm`/`dtrsm`; add O3 constant-trip loop unrolling (`trip <= 16` full, `trip == 64` 8x) + non-escaping constant-index small `Array`/`ArenaAllocSlice(<=32)` SROA + `inout [T; N]` inlining in `opt.rs`, verified via `verify/gates/PLT-031.sh`
  - layer: L79
  - depends_on: [PLT-030, top#M-032]
  - owned_paths: stdlib/blas.rsn, platform/raisin_core/src/codegen_common.rs, platform/raisin_prove_opt/src/opt.rs, platform/raisin_prove_opt/src/lib.rs, tests/v160/blas_roofline/, verify/gates/PLT-031.sh
  - oracle: verify/gates/PLT-031.sh
  - tier: T2
  - budget: loc<2200
  - est_loc: 1180
  - estimate_basis: stdlib/blas.rsn Level 1/2/3 AVX-512/AVX2 overhaul & direct-C GEMM microkernels (~680) + opt.rs constant-trip loop unrolling + small-array/slice SROA + inout [T;N] inlining (~320) + tests/v160/blas_roofline/ & PLT-031.sh (~180)
  - capability: raisin_v160_blas_level123_roofline_and_unroll_sroa
  - canon: [C-VURO-CORE, C-LEARN-OPT, C-NGP-EXP, C-RATTLE-GAP]
