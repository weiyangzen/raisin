F01 [P0] `platform/raisin_prove_opt/src/prover.rs:219-231,508-513` performs one linear block pass. Facts from one branch leak into later blocks, while loop facts are restored without a CFG join. A fact established on `then` can certify an access on `else`.

Fix `ProofEnv` as a path-sensitive abstract state. Compute `in_state[bb]` from predecessor states using a sound meet operation, transfer each block, and iterate SCCs to a fixpoint. Encode branch guards as edge facts. Preserve separate reachable witnesses and reject states whose joins are inconsistent.

F02 [P0] Arena reset and lease state are global to the traversal at `prover.rs:207,336-355,495-505`. A reset in one branch poisons all later paths. A lease entered on one path remains active on unrelated paths. Returning arena-derived values is checked only at the current linear block.

Fix arena state as `(region, generation, live)` attached to every CFG edge. Model `LeaseEnter` and `LeaseExit` as a stack with balanced transitions. Require reset safety and escape safety on every reachable return path.

F03 [P0] External `inout` alias checks are absent. `fn_inout_counts` is built only from module functions at `prover.rs:115-118`. The external-call path at `443-447` only assigns return provenance. Two aliased `inout` extern arguments are accepted.

Fix `MirExternFn` metadata to include `is_inout` and slice/table provenance. Run the same pairwise and range-disjointness check for internal and external calls. Reject unknown external signatures.

F04 [P0] Interval multiplication is mathematically unsound at `prover.rs:293-296`. It evaluates only two corner products. `[-1,1] * [-1,1]` becomes `[1,1]`, although zero and negative values are possible.

Fix multiplication with all four endpoint products, sign-aware extrema, and checked arithmetic. Reject an interval when endpoint arithmetic exceeds the supported mathematical range.

F05 [P0] Strict mode does not enforce non-wrapping arithmetic. `prover.rs:263-323` propagates intervals for `Add`, `Sub`, and `Mul`, yet emits no overflow diagnostic. `no_overflow_proven` is set for a constant add when `hi <= 2 * MAX_CANONICAL_LEN`, which is unrelated to the actual type bound.

Fix strict proofs against the exact `PrimType` range. Check signed and unsigned add, subtract, multiply, shifts, and the `I32/I64 MIN / -1` division trap. Permit wrapping operators only for `AddWrap`, `SubWrap`, and `MulWrap`.

F06 [P1] `ProofEnv::proves_diff` only searches a direct edge or one intermediate node at `prover.rs:50-68`. `set_diff` and transitive arithmetic use saturating `i128` operations at `45-48,58,64,274-279`. Longer paths are missed, and underflow saturation can create an invalid mathematical bound.

Fix a full DBM closure or Bellman-Ford implementation with checked integer arithmetic. Reject bounds that overflow the proof representation. Emit a path witness for every accepted bound.

F07 [P1] Slice and `MutSlice` element types silently default to `u8` at `platform/raisin_core/src/mir.rs:457-464`. `Slice<Unknown>` therefore becomes a valid `Slice<u8>` after an error-free type object is constructed.

Fix type resolution to emit an error and return an explicit invalid type marker. Do not continue lowering a malformed slice type into executable MIR.

F08 [P1] User-call arity is never validated at `platform/raisin_core/src/mir.rs:1200-1225`. Missing and extra arguments are lowered into `MirInst::Call`. `RefEval` later rejects arity at `ref_eval.rs:70-74`, while x86 lowering can silently marshal a different signature.

Fix call lowering to require exact arity, parameter type compatibility, and `inout` compatibility before creating `MirInst::Call`.

F09 [P0] `RaisinTT` accepts unsupported bit-vector widths. `infer_type` maps every width other than `32` to `BitVec64` at `platform/raisin_tt/src/kernel.rs:414-426`. `mask_bv` and `eval_bv_op` at `606-624` also treat every non-32 width as 64-bit.

Fix `BvLit`, `BvBin`, `BvNormProof`, and builtin types to accept only widths 32 and 64, or implement generic finite-width masking and shift semantics. Reject width 0, 33, and all other widths before typing.

F10 [P1] Kernel natural-number reduction uses saturating `u64` arithmetic at `kernel.rs:279-288`. Lean `Nat.add` and `Nat.mul` are unbounded. A term above `u64::MAX` is reduced to the wrong value.

Fix the kernel representation to use arbitrary precision naturals, or reject reduction when an operation would overflow and keep it symbolic. A saturated result cannot be treated as definitional equality.

F11 [P1] Kernel WHNF caching is invalidated incorrectly. `whnf` caches constants at `kernel.rs:248-305`, while `check_decl` mutates `env` at `490-501`. A constant normalized before a later declaration is inserted can remain permanently cached as opaque.

Fix the cache with an environment generation number, or clear all dependent WHNF entries on every declaration insertion.

F12 [P1] `Let` typing does not verify that the annotation is itself a type at `kernel.rs:396-403`. It only checks the value against the annotation and substitutes the body.

Fix `infer_type` for `Let` to infer the annotation and require its WHNF to be a `Sort` before checking the value.

F13 [P0] Reference evaluation makes arena reset a no-op. `platform/raisin_core/src/ref_eval.rs:219-239` allocates buffers and records them in `arena_bufs`, while `ArenaReset` performs no invalidation. The evaluator can read a buffer after reset and can reuse an arena without generation tracking.

Fix `EvalHeap` with arena cursor, capacity, generation, and live allocation metadata. Reset must invalidate prior handles. Access must compare the handle generation with the arena generation.

F14 [P1] Reference evaluation has unchecked byte and column indexing. `ref_eval.rs:117-170,439-446` checks logical `idx < len` but does not check column existence or byte range. Malformed column metadata can panic through `unwrap`.

Fix all reads and writes to return `Err` after checking column bounds and `idx * byte_size + byte_size <= column.len()`. Use checked multiplication and addition.

F15 [P0] x86 SIMD memory operations ignore runtime bounds. `targets/x86_backend/raisin_x86/src/lower_x86.rs:1346-1367` emits unconditional vector loads and stores without inspecting `BoundsProof`. A `RuntimeChecked` SIMD operation therefore performs an unchecked `i + lanes` access.

Fix the lowering to emit a checked `index + lanes <= len` guard before every runtime-checked SIMD access. Reject lowering when the base has no length slot.

F16 [P0] Generic SIMD addressing is hard-coded to a four-byte scale. `lower_x86.rs:1348-1365` calls the SIB helpers, and `asm_x86.rs:586-590,723-731` hard-codes scale `4`. `v8f64`, `v8i64`, and other eight-byte vectors address the wrong rows.

Fix the helper signature to take `elem.byte_size()` and reject scales outside `{1,2,4,8}`. Prove the address formula for every supported SIMD element width.

F17 [P0] AVX2 integer SIMD operations silently become no-ops. The AVX2 branch at `lower_x86.rs:1399-1411` implements only F32 operations. Integer add, subtract, multiply, bitwise, and comparisons fall through to `_ => {}` and store the unchanged left operand.

Fix every `(SimdType, SimdOp, CpuTarget)` combination with an instruction sequence, or return a compilation error for unsupported combinations. Silent fallthrough is forbidden.

F18 [P0] SIMD reductions are incomplete and CPU-incorrect. `lower_x86.rs:1442-1457` emits a ZMM F32 horizontal sum regardless of CPU and type. `HMax` is not lowered and later matches the no-op arm at `1555-1559`. AVX2 can receive ZMM instructions.

Fix reductions by element type and target. Implement AVX2 and AVX-512 paths separately. Reject an unsupported `SimdReduce` instead of emitting no code.

F19 [P0] Arena initialization and table allocation are missing in the x86 backend. `ArenaAllocSlice` is partially lowered at `1469-1487`, while `ArenaInit`, `ArenaAllocTable`, and related operations are discarded at `1555-1559`. Any table allocation returns an uninitialized destination.

Fix all arena operations, including capacity checks, alignment, cursor updates, generation changes, table column allocation, and failure behavior. Compilation must fail when an operation lacks a lowering.

F20 [P0] x86 arena allocation has unchecked overflow and no capacity enforcement at `lower_x86.rs:1473-1486`. `cursor + 63`, byte-size multiplication, and `aligned_offset + size` can wrap. The stored cursor is accepted without comparing it to the arena capacity.

Fix checked arithmetic in the emitted sequence or prove a bounded allocation before lowering. Trap on overflow and capacity exhaustion.

F21 [P0] Extern calls can disappear. `lower_x86.rs:1502-1537` emits `call_label` only when `fn_labels.get(callee)` succeeds. Externs have no internal label, so the call is omitted and the return registers are consumed as if a call occurred.

Fix external symbol relocations or explicit ABI stubs. Reject an unresolved call target.

F22 [P1] The x86 call ABI is incomplete. `lower_x86.rs:1505-1533` ignores excess GPR/XMM arguments, does not marshal stack arguments, and mixes independent argument-class counters with no stack layout. The prologue at `669-718` likewise does not implement full SysV argument classification.

Fix one ABI lowering routine shared by prologue and call sites. Cover GPR, XMM, stack, aggregate, slice-plus-length, and return classification with an executable ABI state machine.

F23 [P1] Stack alignment before calls is wrong. The prologue pushes `rbp` and subtracts a frame size rounded to a multiple of 64 at `669-677`. On SysV AMD64 this leaves `rsp % 16 == 0` immediately before `call`, while the ABI requires the caller’s pre-call value to be 8 modulo 16.

Fix frame sizing and call-site alignment so every call observes the ABI alignment invariant. Add a proof over prologue, nested call, and epilogue traces.

F24 [P1] Floating-point comparison lowering always uses `ucomiss`. `lower_x86.rs:1170-1190` selects F32 and F64 arithmetic, then emits `ucomiss` for both. F64 comparisons read only the low 32-bit lane semantics.

Fix F64 comparisons to use `ucomisd`. Prove NaN flag behavior and map ordered/unordered predicates to MIR comparison semantics.

F25 [P1] `DisjointCheck` compares only slice base pointers at `lower_x86.rs:1493-1500`. Distinct subslices with different bases can overlap, and equal bases can be disjoint when ranges differ.

Fix the runtime check to compare `(base, length, element size)` ranges with overflow-safe interval arithmetic. Keep provenance roots in the proof state and require the emitted check to match the Rust alias contract.

F26 [P0] `formal/Specs/MirTV.lean:15-79` models only pure 32-bit expressions. It omits i64, signed overflow, floats, SIMD, calls, branches, loops, memory effects, alias classes, arena generations, and actual SoA layouts. `bounds_elision_sound` assumes `iv.toNat < len` instead of deriving it from MIR contracts.

Fix the model to include every `MirInst`, `MirTerm`, primitive width, memory event, and proof annotation. State bounds elision as a refinement theorem whose premises are the prover’s generated witness.

F27 [P0] `formal/Specs/LeanEquivSuperset.lean:24-167` is disconnected from `raisin_tt::Term`. The Lean model omits `Let`, `NatBin`, `BvLit`, `BvBin`, `Symm`, `Trans`, `DbmProof`, and `BvNormProof`. It duplicates two inductive typing relations instead of defining a translation from the Rust kernel.

Fix a complete Rust-term-to-Lean-term encoding. Prove translation preservation for every constructor, substitution, WHNF, definitional equality, typing, and declaration environment.

F28 [P0] `LeanEquivSuperset` has no subject-reduction or multi-step kernel theorem. There is no reduction relation, no `Star` closure, no preservation theorem, and no progress theorem. The comments claim β-reduction and subject reduction while the file proves neither.

Fix relations `Step`, `Star Step`, and `MultiStep`. Prove preservation for β, ζ, δ, Nat reduction, and BitVec reduction. Prove WHNF soundness and termination or an explicit fuel/partiality theorem.

F29 [P1] `formal/Specs/AntiCartesian.lean:22-81` does not model `Table<T>`. `FlatCols` has constructors for primitive and `structRef`, but no table constructor or column layout relation. The theorem therefore does not establish the Rust Auto-SoA flattening invariant.

Fix a table model with exact column paths, element widths, column count, alignment, and recursive-struct rejection matching `flatten_struct` at `mir.rs:391-431`.

F30 [P1] Anti-Cartesian Law 2 is only a sequential syntax theorem. `AntiCartesian.lean:87-130` has `nop`, `access`, `reset`, and `seq`, with no branches, loops, arena capacity, generation reuse, return escape, or nested leases.

Fix a small-step region machine with CFG transitions, reset generations, allocation handles, branch joins, loop backedges, lease stack transitions, and return states. Prove safety over `Star step`.

F31 [P1] Anti-Cartesian Law 3 models a Boolean pair certificate only. `AntiCartesian.lean:132-149` has no slice ranges, derived subslices, call signatures, external returns, lease transitions, or more than two arguments.

Fix provenance states with root, offset, length, mutability, and generation. Define `NoAlias` as non-overlap of ranges and prove preservation through `Copy`, `Call`, `ArenaAlloc`, `LeaseEnter`, `LeaseExit`, and `DisjointCheck`.

F32 [P1] Anti-Cartesian Law 4 proves one caller/callee comparison only. It does not model a call graph, recursive calls, unknown externs, or effect propagation through traces.

Fix an effect-labelled CFG machine. Prove that every reachable call edge satisfies `rank(callee) ≤ rank(caller)`, including recursive SCCs and extern declarations.

F33 [P0] The formal x86 state omits the machine components required for backend soundness. `formal/Specs/X86Refinement.lean:21-47` has no `pc`, instruction memory, stack pointer, stack memory, address arithmetic, call stack, return address, ABI argument state, alignment state, or general flags.

Fix the state to include `pc`, finite instruction memory, finite byte memory, `rsp/rbp`, call stack frames, all condition flags, and ABI entry/exit predicates. Define small-step instruction execution and CFG fetch semantics.

F34 [P0] `vmovMaskedZero` is modeled as a pure lane function at `X86Refinement.lean:45-61`. It has no address or memory-read event. The theorem at `89-96` therefore proves “no OOB” vacuously because no memory access exists.

Fix masked loads and stores to consume an address, lane width, memory, mask, and bounds predicate. Prove that inactive lanes generate no read event and active lanes stay within the object range.

F35 [P1] The formal `fast_min` result at `X86Refinement.lean:98-103` is a generic Boolean selector. It does not model IEEE NaNs, signed zero, MXCSR behavior, or the exact x86 `vminps` operand-order rule.

Fix the theorem over `BitVec 32` floating-point bit patterns with explicit NaN and signed-zero cases. Relate it to `RefEval::fast_min_f32` and the emitted instruction.

F36 [P0] `targets/formal_verify/raisin_verify/src/lib.rs:11-61` emits witnesses only for one-block scalar 32-bit functions. It rejects every CFG, memory operation, SIMD operation, call, arena event, and loop. The witness therefore cannot certify the optimizer or backend used by the repository.

Fix witness generation to encode the complete MIR transition system and the post-optimization relation. A witness must include path conditions, memory state, provenance state, and all target-specific assumptions.

F37 [P0] The formal verifier has no end-to-end composition theorem. There is no relation proving `MIR → optimized MIR → register allocation → x86 CFG → machine execution`. Per-program expression equality at `lib.rs:64-76` cannot establish backend refinement.

Fix compositional relations for each boundary and prove their `Star` transitive composition. The final theorem must quantify over initial MIR state, heap, registers, stack, ABI arguments, and all reachable machine traces.

F38 [P0] The required finite-width anti-Cartesian machines are absent. The exact executable machine set must include the following.

| Machine | Finite state classes | Event classes | Guard outcomes |
|---|---|---|---|
| `CFGProver[w]` for `w ∈ {8,32,64}` | block, interval class, DBM matrix, region generation, lease stack, provenance | every `MirInst`, `Goto`, `Branch`, `Return`, backedge | true, false, unknown, trap |
| `Arena[w]` | cursor class, capacity class, alignment residue `0..63`, generation, live-handle set | init, alloc slice, alloc table, access, reset, reuse, return | capacity-safe, overflow, after-reset, leased-reset |
| `ProvLease[w]` | root, offset, length, mutability, generation, nested lease depth | copy, sub-slice, extern return, inout call, disjoint check, lease enter/exit | disjoint, overlap, unchecked alias, balanced, unbalanced |
| `DBM[n,w]` with `n ≤ 128` | finite edge bounds, closure matrix, negative-cycle flag | add edge, relax, query, fixpoint, inconsistent hypothesis | entailed, not entailed, negative cycle, arithmetic overflow |
| `OptSSA[w]` | SSA defs, uses, constants, block path, memory effects | fold, strength reduction, copy propagation, coalescing, DCE | rewrite valid, rewrite invalid, dead, live |
| `TTKernel[w]` | term arena, context depth, WHNF cache generation, declaration environment | β, ζ, δ, Nat, BitVec, type inference, defeq | step succeeds, stuck, ill-typed, cache hit/miss |
| `X86CFG[w]` | `pc`, 16 GPRs, 32 ZMMs, masks, flags, finite memory, stack, call stack | every emitted instruction, branch, call, ret, trap | taken, fallthrough, aligned, misaligned, in-bounds, OOB |
| `Pipeline[w]` | product of all preceding states | compile, optimize, prove, allocate, lower, execute | accepted/refined, rejected, trap, mismatch |

For every tuple `(machine, state_class, event_class, guard_outcome)`, prove both forms:

`reachable = true` requires a concrete initial witness, a `Star step` reachability witness, and preservation of every safety invariant.

`reachable = false` requires an impossibility theorem showing that no initial state and no `Star step` trace can reach the tuple. Omitting an unreachable tuple is not a coverage argument.

F39 [P0] Multi-hop arena invariants are missing. The only Lean arena theorem is structural induction over `seq` at `AntiCartesian.lean:106-130`. It does not cover loops, branches, reset/reuse, capacity exhaustion, or generation changes.

Add `ArenaStep` and `ArenaStepStar`. Prove cursor alignment, capacity, generation monotonicity, live-handle validity, and non-alias preservation after arbitrary traces.

F40 [P0] Multi-hop provenance and lease invariants are missing. The Rust prover mutates a vector of active leases and a global reset set, while Lean proves only a single Boolean certificate. There is no arbitrary nested lease trace theorem.

Add `ProvStep` and `LeaseStep` with `Star` closure. Prove that every reachable inout call has either disjoint ranges or an explicit certified check, and that reset is unreachable while any affected lease is live.

F41 [P0] Multi-hop DBM closure is proved only for an inductive path witness in `LeanEquivSuperset.lean:205-243`. The Rust prover uses a two-hop heuristic at `prover.rs:60-67`, and there is no theorem connecting its mutable fact store to the Lean path relation or to a fixpoint.

Fix the Rust prover to produce a complete closure witness and prove `DBMStateStar` soundness and completeness for every accepted query.

F42 [P0] Multi-hop optimizer preservation is absent. `opt.rs:54-205` fuses constant folding, copy propagation, strength reduction, and terminator rewriting in one mutable pass. There is no semantic relation for a pass sequence, loop backedges, memory effects, or path-sensitive SSA.

Define a MIR small-step semantics and prove each rewrite as a local simulation. Lift each simulation over `Star` traces, then compose the pass relations.

F43 [P0] Multi-hop x86 CFG and ABI preservation is absent. `X86Refinement.lean:63-109` proves list append associativity and a few straight-line instruction facts. It has no theorem for emitted labels, loops, calls, returns, callee-saved registers, stack alignment, or trap behavior.

Add a CFG transition relation and prove simulation over arbitrary instruction traces. Include loop backedges, zero-trip and nonzero-trip cases, call/ret stack restoration, callee-saved preservation, and ABI-compatible return states.

F44 [P0] End-to-end MIR-to-machine multi-step refinement is absent. No theorem connects `RefEval` semantics, optimized MIR semantics, register allocation, and emitted x86 execution. Mutation tests in `lib.rs:87-556` are finite examples and cannot discharge universal trace obligations.

Fix the final theorem to quantify over every finite-width initial state and prove a `Star` simulation from source MIR execution to target machine execution, with explicit failure correspondence for rejected proofs and traps.