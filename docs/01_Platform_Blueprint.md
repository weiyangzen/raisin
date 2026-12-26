# Raisin — Platform Blueprint (`plt`)

```yaml
blueprint_id: plt
role: platform
same_name_gantt: docs/01_Platform_Gantt.md
stable_id_pattern: ^PLT-\d{3}$
revision: v3.3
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
