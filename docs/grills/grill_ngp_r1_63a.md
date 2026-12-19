# Turn 1 verdict — REJECT

**4 FIXED · 13 PARTIAL · 6 BROKEN** across the 23 requested findings. **F38 is independently BROKEN.** F23 from the baseline was my mistake and is retracted.

I inspected the working tree against `48087ea`. Lean 4.29 typechecked the six specification files directly. The existing Rust test executable passed both tests, including 36/36 mutations. The read-only sandbox prevented a fresh Cargo build and regeneration of the coverage oracle.

**Lean accepted three concrete counterexamples to the claimed semantics.** The theorem count and axiom audit do not establish implementation correspondence.

## 1. Rust compiler and kernel verdicts

Paths below use the requested filenames. Line numbers refer to the current working tree.

| ID | Verdict | Concrete defect and required correction |
|---|---|---|
| **F01 P0** | **BROKEN** | `prover.rs:554–616` silently discards changed incoming states after eight updates at line 610. This also affects forward joins. `si <= bi` is a block-order heuristic. Iterate to a genuine post-fixpoint, widen at validated loop headers, reject budget exhaustion, and verify every edge satisfies `transfer(in[p], edge) ⊑ in[q]`. |
| **F02 P0** | **BROKEN** | `prover.rs:128–132,155–160,737–763,768–775,883–896,904–915,1069–1075`. Different incoming regions disappear at joins, eliminating subsequent reset and escape checks. `rposition` permits non-LIFO exits. Leasing a slice does not protect its backing arena. Internal returns inherit the first tagged argument. Fresh allocations retain the region's sticky reset flag. Use sets of possible allocation origins with generation, exact lease-stack agreement, backing-root protection and instantiated callee reset/return summaries. |
| **F03 P0** | **PARTIAL** | `prover.rs:848–882,1030–1045,1076–1079`. External metadata is now consulted. Two different VRegs containing the same `Owned(r)` still pass because only VReg equality and `ExternMayAlias` are tested. Require distinct proven roots or a current range certificate. Invalidate certificates on rebind, reset and alias-changing calls. Reject missing signatures. |
| **F04 P0** | **PARTIAL** | `prover.rs:44–61`. Four corners are correct. `v.abs()` at 55 overflows for `i128::MIN`, including the representable product `(-2^64) × 2^63`. Replace with `!(-MAX_DBM_ABS..=MAX_DBM_ABS).contains(&v)`. Represent arithmetic failure explicitly and return a sound typed upper approximation. |
| **F05 P0** | **BROKEN** | `prover.rs:485–493,639–729,931–965,1055–1060`. Every `u64` parameter is capped at `2^48`. The language cap applies only to lengths (`docs/LANGUAGE_SPEC.md:24–25`). Wrapping operations propagate mathematical intervals and DBM edges across wraparound. Initialize scalar parameters from `prim_bounds`. On possible wrap, compute modular ranges or discard relations and use the full type range. |
| **F06 P1** | **PARTIAL** | `prover.rs:179–269,272–281,777–780,812–815`. Bellman–Ford exists. Direct and interval shortcuts bypass consistency checking. An interval-derived singleton edge need not occur in the hypotheses. The caller discards the witness and increments a counter. `kernel.rs:665–696` accepts negative cycles as entailment while the prover rejects them. Serialize and replay actual path or interval certificates. Distinguish `Entailed`, `NotEntailed`, `Inconsistent` and `UnknownOverflow`. |
| **F07 P1** | **FIXED** | `mir.rs:461–489` rejects missing, unknown and void slice elements. Separate residual defect at `1090–1091` still defaults malformed `alloc_slice<T>` to `u8` and missing length to the arena register. Require exactly one valid element type and one length expression. |
| **F08 P1** | **PARTIAL** | `mir.rs:1226–1265`. Internal and external arity diagnostics exist, but lowering still constructs the call. Type hints do not establish argument compatibility (`969–971`). Validate actual MIR types, regions, mutability and writable `inout` places before emission. |
| **F09 P0** | **FIXED** | `kernel.rs:77–83,310–321,446–457,506–514,541–547` rejects unsupported widths in the typing and normalization entry points. Public helpers at `642–649` still interpret arbitrary widths as 64. Make them private or accept a validated `Width` enum. |
| **F10 P1** | **FIXED** | `kernel.rs:291–308`. Addition and multiplication overflow remain symbolic. Truncated natural subtraction is correct. |
| **F11 P0** | **PARTIAL** | `kernel.rs:65–72,523–536`. Successful `check_decl` clears the cache, but public mutable `env` and `terms` bypass invalidation. Declaration replacement remains possible. Make both private, reject duplicate names and builtin replacement, and restrict insertion to checked environment extensions. |
| **F12 P1** | **FIXED** | `kernel.rs:422–435` now requires the annotation's inferred WHNF to be a `Sort` before checking the value. |
| **F13 P0** | **PARTIAL** | `ref_eval.rs:84–114,170–184,201–224,288–327`. Generation invalidation and allocation capacity checks work on memory accesses. `SliceLen` at `163–169`, calls and returns at `337–350` still accept stale handles. Lease instructions at `335–336` remain no-ops. Validate every handle-consuming operation and enforce backing-arena lease exclusion. |
| **F14 P1** | **PARTIAL** | `ref_eval.rs:201–240,535–590`. Scalar byte and column checks improved. SIMD stores still index `v[k]` and `v[..n]` without validating the source shape. The fallback load slices bytes directly. Reject mismatched element types, zero-width elements and incorrect lane counts before any write. |

### Remaining P0 counterexamples

**F01.a — stale facts survive assignment.** `mir.rs:823–826` reuses the destination VReg. `prover.rs:1017–1045` adds facts without killing previous ones.

```rust
let mut d: u32 = 1u32;
d = 0u32;
return x / d;
```

`nonzero[d]` survives the second assignment. Line 707 can therefore suppress the division-by-zero diagnostic.

On every definition, snapshot operands and invalidate the destination's interval, nonzero fact, incoming and outgoing DBM edges, dependent lengths, stride, alignment, provenance and disjointness certificates. Alternatively require verified SSA versioning. Apply identical transfer semantics during convergence and annotation.

**F01.b — fabricated alignment.** `prover.rs:565–570,622–628,285–302` uses the interval lower bound as the exact induction-variable residue. A dynamic start with lower bound zero, actual value one and step 16 over `f32` can receive `Aligned64`. Require a proven congruence on the actual start and a validated recurrence.

`mir.rs:726–731` additionally changes nonliteral steps to one. Lines 751–756 overwrite a direct loop-body `Return` with `Goto`. Reject unsupported steps and emit the latch only when `is_unterminated(cur_bb)`.

**F05.a — wrapping creates a false nonzero divisor.**

```rust
return x / (255u8 +% 1u8);
```

The abstract result is 256. The concrete result is zero. The same error contaminates subtraction, multiplication and derived difference constraints.

**F05.b — contracts are assumed without discharge.** `prover.rs:515–517,835–897` ingests callee preconditions without establishing them at call sites. `mir.rs:658–680` silently lowers unsupported contract expressions to `true` or `0`.

A helper requiring `s.len > 0` can certify `s[0]`, while its caller supplies an empty slice. Instantiate and prove `requires` at every call, establish `ensures` at every return and reject unsupported contract syntax.

**F11.a — declaration replacement invalidates existing proofs.** `kernel.rs:533` permits this sequence:

```text
x : Nat := 0
p : x = 0 := refl 0
x : Nat := 1
```

The existing `p` now has a type definitionally equal to `1 = 0`. Clearing WHNF caches cannot repair this. Require a monotonically extending, immutable declaration environment.

**F27.a — unchecked kernel arithmetic.** `kernel.rs:8,370,618–624` uses unchecked universe successor and nested shift-count addition. In release arithmetic, `u64::MAX + 1` wraps to zero during nested shift folding. Normalize each count modulo the supported width and use checked addition before applying the fold. Reject universe overflow.

## 2. Lean proof verdicts

All Lean filenames below are under `formal/Specs/`.

| ID | Verdict | Remaining proof failure |
|---|---|---|
| **F27 P0** | **BROKEN** | `LeanEquivSuperset.lean:74–93,266–353,415–426`. The two local inductive calculi are isomorphic. Neither establishes correspondence with `Arena::infer_type` or Lean's actual kernel. `dbmProof` omits `hyps`. Typing lacks declaration lookup, conversion and the decision-oracle rules. Bound-variable lookup at 279 omits the shift performed by `kernel.rs:376–377`. |
| **F28 P0** | **BROKEN** | `LeanEquivSuperset.lean:433–446,460–492`. **β-reduction is missing.** δ-unfolding and application-head congruence are also missing. `bvBinLit` accepts every result. The ζ typing rule at 295 assumes the substituted reduct is already typed. Subject reduction holds for this weakened relation. |
| **F29 P1** | **PARTIAL** | `AntiCartesian.lean:21–25,43–77,107–125`. `SoaColSpec` lacks field paths and byte offsets. Alignment is an assumed Boolean. Zero-width `void` remains admissible. Implement the DFS/visiting-set semantics of `mir.rs:395–435`, including enum representation. Prove path-to-column bijection, positive widths, checked placement, alignment and non-overlap. |
| **F30 P1** | **PARTIAL** | `StateMachines.lean:247–326`. Unbounded `Nat` cursor, capacity and generation. Lean rounds the resulting cursor up, while `ref_eval.rs:86–91` stores the raw end. Access ignores allocation membership. Return checks only an input Boolean. Model actual finite-width allocation, ownership, live handle membership and CFG reachability. |
| **F31 P1** | **PARTIAL** | `StateMachines.lean:436–464,486–500`. `ranges : Nat → SliceRange` is immutable and total. `ownedDisj` assumes the central alias invariant. No generation, mutability, rebind, subslice, allocation or extern-return transition. The external-callee flag is ignored. Derive disjointness from allocation and provenance transitions. |
| **F32 P1** | **PARTIAL** | `AntiCartesian.lean:208–232` genuinely proves recursive call-graph transitivity. Its `hgraph` premise assumes all edges have already passed validation. `prover.rs:835–840` defaults unknown internal callees to `Pure`. Prove successful module validation constructs exactly this graph, including resolved extern declarations. |
| **F39 P0** | **PARTIAL** | `StateMachines.lean:317–326,369–409`. Arbitrary-trace generation monotonicity and stale-generation exclusion are real. `ArenaStep` erases events and outcomes. No initialization witness, allocation freshness, pairwise live-range separation, finite-generation overflow or CFG simulation. |
| **F40 P0** | **PARTIAL** | `StateMachines.lean:501–514,548–588`. Accepted calls are disjoint under frozen ranges. `ProvLeaseWF` constrains only checked pairs. Prove stack balance, nested backing-root exclusion, certificate invalidation and reset impossibility in the same trace semantics as arena operations. |
| **F41 P0** | **PARTIAL** | `StateMachines.lean:608–668`. `DbmStep.relax` can prepend an identical redundant edge forever. `dbm_star_closure_sound` proves preservation under arbitrary relaxation. It establishes neither closure completion nor query completeness. Model bounded relaxation rounds, strict improvements, predecessor reconstruction, termination and the negative-cycle check. |

### F28 — mechanically confirmed semantic counterexample

Lean 4.29 accepted this exact proof:

```lean
example :
    TT1Step
      (.bvBin 32 .add (.bvLit 32 1) (.bvLit 32 1))
      (.bvLit 32 99) :=
  .bvBinLit 32 .add 1 1 99 (Or.inl rfl)
```

`1 + 1 → 99` preserves the type `BitVec32`. Consequently the existing subject-reduction theorem cannot establish arithmetic correctness.

Replace the constructor with a computed-result rule.

```lean
| bvBinLit (w : Nat) (op : BvOp) (a b : Nat)
    (hw : ValidBvWidth w) :
    TT1Step
      (.bvBin w op (.bvLit w a) (.bvLit w b))
      (.bvLit w
        (evalBvOp op (BitVec.ofNat w a)
                     (BitVec.ofNat w b)).toNat)
```

Move the evaluator before this declaration. Correct `evalBvOp` at `577–585` to use `b.toNat % w` for shifts, matching `kernel.rs:649–658`. Current Lean gives `1#32 <<< 32 = 0#32`; Rust gives one.

The missing β rule is:

```lean
| beta (A body arg : CoreTerm) :
    TT1Step (.app (.lam A body) arg)
      (substCore 0 arg body)
```

Add environment-indexed δ and application congruence. Prove weakening, substitution, conversion, typed multi-step preservation, and that successful fuelled WHNF returns a reachable weak-head normal form.

`LeanEquivSuperset.lean:502–515` proves cache soundness immediately after clearing an empty cache. Its predicate imposes no constraint on nonconstant cached terms. Require every cache entry to agree with uncached evaluation in the same environment, including opaque declarations.

### F30/F39 — mechanically confirmed arena counterexamples

Lean accepted both:

```lean
example :
    (arenaStepFn ⟨64, 0, 0, 0, []⟩
      (.access ⟨0, 4, 0, false⟩)).2 = .okAccess :=
  by decide

example :
    (arenaStepFn ⟨1, 0, 0, 0, []⟩
      (.alloc 1 true)).1.cursor = 64 :=
  by decide
```

The first accepts an unallocated handle from an empty arena. The second produces a cursor greater than capacity. `ArenaWF` excludes non-64-multiple capacities, while Rust accepts them.

Use checked `u64` arithmetic, store `cursor := next`, establish alignment for each **allocation base**, and require live allocation identity plus generation equality on access and return.

## 3. F38 P0 — BROKEN coverage oracle

**60 JSON rows, 42 distinct referenced theorem names, zero enforced typed cell obligations.**

`verify/check_coverage.py:37–56,71–76,118–141` checks IDs, theorem references, axiom output and counts. It never establishes the semantic relationship between a theorem and its state class, event class, guard outcome or reachability polarity.

`CoverageOracle.lean:11–96` contains `#check` and `#print axioms` commands. The advertised `master_round_soundness` at `formal/coverage_obligations.json:4` is absent.

| Cell | Concrete failure |
|---|---|
| C05, JSON:11 | `signedDiv` has no corresponding transition in `CfgStep`, `StateMachines.lean:186–197`. |
| A02, JSON:24 | Classified reachable from an unaligned cursor. `ArenaWF` explicitly requires `cursor % 64 = 0`. The current machine preserves that invariant. |
| A03, A06, A10, JSON:25,28,32 | Positive error cells reference exclusion lemmas. Excluding success does not construct a reachable error witness. |
| L01–L06, JSON:39–44 | Preservation and conditional soundness references supply no concrete reachable execution. |
| D02–D03, JSON:53–54 | No executable closure-to-query trace or replayed Rust certificate. |
| T06–T10, JSON:64–68 | The typing and cache lemmas do not establish the stated executable kernel events. |

The required proposition for each cell is structurally:

```lean
def Hit (c : Cell) : Prop :=
  ∃ s₀ s e s' o,
    Init s₀ ∧ Star Step s₀ s ∧
    run s e = (s', o) ∧
    classify s e o = c

def Obligation (c : Cell) (reachable : Bool) : Prop :=
  if reachable then
    Hit c ∧ PreservesInvariant c
  else
    ¬ Hit c
```

`PreservesInvariant` must quantify over **every** reachable matching transition, including error-state behavior. Multi-hop cells need an event-bearing trace with the required history.

Generate actual typed declarations of the form `example : Obligation c true := proof`. Prove classifier totality, disjointness, duplicate-free keys and exact equality against an independently defined finite cell universe.

`CfgState` at `StateMachines.lean:179–200` currently contains one interval and three Booleans. Its invariant only establishes interval ordering and absence of traps. There is no executable CFG worklist state, predecessor map, program counter, DBM, width parameter or lease/provenance product.

**The 36/36 mutation result is also weaker than claimed.** `raisin_verify/src/lib.rs:504–516` accepts rejection of both branch arms. M34 at `591–601` supplies a Let annotation already incompatible with its value. M36 at `617–628` manually tags a buffer and never executes malformed MIR column access. Require positive controls, exact failing instruction/diagnostic and execution through the relevant compiler or evaluator entry point.

## 4. Round 2 — concrete backend defects

`X` = `targets/x86_backend/raisin_x86/src/lower_x86.rs`  
`B` = `targets/x86_backend/raisin_x86/src/asm_x86.rs`

| ID | Severity | Exact required correction |
|---|---|---|
| **F15** | P0 | `X:1300–1369`. SIMD ignores `BoundsProof`. Scalar guards silently disappear without a length slot. Reject `Unproven` and missing metadata. For checked accesses emit `idx ≤ len ∧ lanes ≤ len - idx` before data access or pointer arithmetic. |
| **F16** | P0 | `X:1346–1368`, `B:586–596,723–731`. Replace fixed SIB scale four with validated `elem.byte_size()`. Select transfer width from `lanes × elem_size`. AVX-512 currently loads 64 bytes for a 32-byte `v8f32`. Split unsupported widths or reject. |
| **F17** | P0 | `X:1139–1143,1370–1441`, `mir.rs:997–1009`. AVX2 integer operations silently preserve the left operand. AVX-512 applies dword operations to other types. Unsupported MIR operations become addition. Dispatch exhaustively on CPU, element, lane count and operation. Unsupported combinations must return an error. |
| **F18** | P0 | `X:1442–1457,1556–1559`. `HSum` and `Select` always emit ZMM instructions. `HMax` disappears. Implement type-correct AVX2/AVX-512 reductions, mask widths and specified reduction order. Reject unsupported reductions. |
| **F19** | P0 | `X:1469–1492,1556–1559`. `ArenaInit` and `ArenaAllocTable` disappear. Initialize `(base,cursor,cap)`, construct column pointers, preserve lengths and implement reset semantics matching `ref_eval.rs:288–327`. |
| **F20** | P0 | `X:1473–1486`. Check carry on `cursor + 63`, multiplication overflow, aligned offset plus byte count, `next ≤ [arena+16]`, base alignment and pointer overflow. Commit the cursor and destination only after all checks succeed. |
| **F21** | P0 | `X:41–48,1535–1553`. An absent internal label suppresses the call while consuming return registers. Emit an external relocation or ABI stub. Reject unresolved symbols. |
| **F22** | P0 | `X:679–718,1050–1068,1502–1534`. Seventh integer and ninth FP arguments disappear. A two-register slice can disappear when one GPR remains. Use one shared SysV classifier for caller, callee, stack arguments, aggregate rollback, returns and outgoing stack padding. |
| **F23** | **RETRACTED** | `X:137,669–677,1076–1085`. My baseline reversed SysV AMD64 alignment. Ordinary pre-call `rsp % 16 = 0` and callee-entry `rsp % 16 = 8` are correct. Preserve this invariant when adding stack arguments. |
| **F24** | P0 | `X:1182–1191`, `B:500`. Implement `ucomisd` for F64. For unordered comparisons, emit `Eq = ZF ∧ ¬PF`, `Ne = ¬ZF ∨ PF`, `Lt = CF ∧ ¬PF`, `Le = (CF ∨ ZF) ∧ ¬PF`. |
| **F25** | P0 | `X:1493–1500`, `ref_eval.rs:328–334`. Pointer inequality and buffer-ID inequality cannot establish range disjointness. Compute checked half-open byte ranges, explicitly handle empty ranges, and test all affected table columns. |

### Additional P0 miscompilations

**F15.a — zero-trip and short-loop violations.** `X:1887–1897` subtracts `end - start` before establishing `start < end`. `X:2135–2156` tests `end ≥ 2×VL` instead of remaining iterations. With AVX-512, `start=31,end=32` can enter a 32-lane unrolled iteration. Guard `iv < end` followed by `end - iv ≥ 2×VL`.

**F17.a — register aliasing and unauthorized FMA.** `X:2098,2110` assigns column pointers modulo eight. A ninth distinct column overwrites the first. Spill or reject vectorization over budget. `X:1986–2000` contracts multiply/add without checking `fast_math` or single-use of the intermediate. Require both, plus target FMA support.

**F24.a — integer comparison width.** `X:974–982,1265–1275` uses `B:229`'s 64-bit comparison for signed i32 register operands. `X:1643–1646,1773` forces 32-bit CMOV comparisons even for u64. Carry operand width through comparison selection and emit width-correct `CMP`.

**F42 — optimizer.** `platform/raisin_prove_opt/src/opt.rs:63–110,192–204` must kill copy facts when either endpoint is redefined, or establish SSA dominance and uniqueness. Lines `216–235` remove unused division/remainder even when they can trap. Require `Pure ∧ Total` for DCE. Lines `241–257`, `ref_eval.rs:433–457` and `X:1219,1264` disagree on narrow shift masking. Use `count & (width - 1)` consistently.

## 5. Round 2 — remaining Lean machines

### F26/F42 P0 — `MirTV` and `OptSSA`

`MirTV.lean:15–79,90–110,163–183` proves normalization against a total BV32 evaluator that ignores bounds failures.

**Lean accepted this counterexample:**

```lean
def bad : MExpr :=
  .bin .mul (.colGet 0 (.const 0#32) false) (.const 0#32)

example : checkMirTv bad (.const 0#32) = true := by decide

example (e : Env) (t : TableState) :
    evalExprChecked e t 0 bad = none := by rfl

example (e : Env) (t : TableState) :
    evalExprChecked e t 0 (.const 0#32) = some 0#32 := by rfl
```

The checker certifies an expression that traps as equivalent to a successful zero.

Required executable semantics:

- Typed BV8/BV32/BV64, signed interpretation, wrapping and checked operations, FP bit patterns and SIMD lanes.
- `(function, block, instruction index, registers, byte heap, regions, leases, call frames, outcome)` with every `MirInst` and `MirTerm`.
- `OptSSA` transitions for folding, copy propagation, strength reduction, coalescing, DCE and terminator rewriting, carrying reaching definitions, dominance, liveness, effects and trap conditions.
- Rewrite simulation preserving returns, observable memory, external events and traps across arbitrary `Star` traces, including zero-trip loops and backedges.

Required cell distinctions include `dead × mayTrap × removed` as impossible, `dead × pureTotal × removed` as reachable, `redefinedSource × propagate × accepted` as impossible, and `wrappedConstant × fold × exactBV` as reachable.

### F33–F35/F43 P0 — `X86CFG`

`X86Refinement.lean:21–65,91–103,175–190,260–261,299–365` still models an instruction list, a supplied lane function and abstract loop functions.

The executable state must contain `pc : BitVec 64`, emitted instruction bytes, byte-addressed memory with permissions, 16 GPRs with subregister semantics, vector registers, mask registers, arithmetic flags, MXCSR, stack frames, return addresses and fault outcomes.

Required refinement theorems:

- Decode emitted bytes at `pc`, execute the decoded instruction and establish the next instruction boundary or trap.
- Prove branch destinations, fallthrough, backedges, zero-trip loops and unrolled-tail bounds.
- Prove active masked lanes read exactly their authorized bytes. Inactive lanes produce no memory event or fault and obey zeroing/merging semantics.
- Prove aligned instructions require a properly aligned effective address.
- Prove nested `Call`/`Ret` restores `rsp`, return PC, `rbx`, `rbp`, `r12–r15`, and caller-owned stack memory.
- Define `vminps` over raw `BitVec 32` operands with ordered IEEE comparison. Unordered operands and equal signed zeros select the second operand's bits under the specified MXCSR assumptions. Cover NaN payloads, signaling NaNs, infinities and both zero orders.

Required exclusions include `inactiveLane × maskedLoad × readEvent`, `misaligned × alignedMove × success`, `calleeSavedLive × ret × corrupted` and `unordered × vminps × firstOperandSelected` when the operand bits differ.

### F36/F37/F44 P0 — `Pipeline` and per-program witnesses

`raisin_verify/src/lib.rs:11–76` rejects multiblock programs and encodes `u8` as BV32. Lines `666–681` only assert that the generated text contains theorem and tactic names.

I reconstructed the existing `opt_kernel` witness. Lean 4.29 rejected its `bv_omega` proof. This replacement **typechecked** with only `propext` and `Quot.sound`:

```lean
theorem tv_opt_kernel (v_x v_y : BitVec 32) :
    ((v_x * 8#32) + (v_y ^^^ v_y)) + 0#32 =
      v_x <<< ((3#32).toNat % 32) := by
  rw [BitVec.xor_self, BitVec.add_zero, BitVec.add_zero]
  exact BitVec.mul_twoPow_eq_shiftLeft v_x 3
```

The emitter must serialize the actual pre/post MIR CFGs, instruction semantics, contracts, loop invariants, DBM certificates, allocation map, spill slots, emitted bytes and ABI assumptions. Run Lean on the generated artifact and reject failed elaboration.

The required composition is:

```text
RefEval MIR
  ⟶ optimized MIR
  ⟶ allocated MIR
  ⟶ encoded x86 CFG
  ⟶ concrete machine execution
```

Each boundary needs an initial-state relation, labeled step simulation, matching observable events, terminal-state correspondence and a well-founded measure for silent stuttering. Compose over arbitrary `Star` traces and separately establish divergence preservation.

The final theorem must exclude successful compilation followed by an unmatched trap, different return value, different observable memory, corrupted ABI state or unmatched external event.

**Round 1 establishes several useful local lemmas. It still admits incorrect arithmetic proofs, stale abstract facts, invalid provenance conclusions and semantically unrelated coverage certificates. The compiler-wide soundness claim remains unproved.**