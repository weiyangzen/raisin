# Turn 4 verdict — REJECT

**3 CLOSED · 15 PARTIAL · 2 OPEN**, counting the original 15 P0 findings and five P1 findings.

The original counterexamples have largely been addressed. New counterexamples still demonstrate unsound static certification, silent miscompilation, and insufficient Lean invariants.

## 1. Verification results

| Verification | Independently observed |
|---|---:|
| Lean 4.29 specification files | 8/8 PASS |
| Rust test executables | 20/20 PASS |
| Mutation suite | 64/64 PASS |
| Public / total Lean theorem declarations | 332 / 410 |
| Unique coverage tuples | 139 |
| Reachable / unreachable | 98 / 41 |
| Exact-set axiom audits | 208/208 PASS |
| Deleted manifest row | Rejected |
| Modified guard metadata | Rejected |
| String-valued Boolean | Rejected |
| `Nat.add_comm` master substitution | Rejected |

The generated in-memory oracle matched the checked-in oracle exactly.

**Verification limits:** Rust tests and compiler probes used existing executables. Lean checked source files against existing compiled dependencies. Native object emission through `/dev/stdout` was blocked by the read-only sandbox. Native behavior below is established through instruction-path inspection and arithmetic counterexamples. No repository files were modified.

## 2. F01–F15 verification table

References abbreviate the requested paths. `verify/lib.rs` denotes `targets/formal_verify/raisin_verify/src/lib.rs`.

| ID | Status | Exact evidence |
|---|---|---|
| **F01** | **PARTIAL** | `mir.rs:822–857`, `prover.rs:890–935,987–1008` close the original wrapping-IV counterexample. Dynamic step aliases remain mutable after the zero check. Literal steps bypass resolved-width validation at `mir.rs:797–809`. |
| **F02** | **PARTIAL** | `prover.rs:467–545,1363–1392,1423–1466,1521–1543` implement transitive summaries, extern invalidation and void postconditions. Direct reset still trusts static region names at `1072–1080,1492–1493`. **Confirmed stale-handle acceptance.** |
| **F03** | **PARTIAL** | `mir.rs:1090–1108,1140–1185`, `opt.rs:99–109,140–189` fix the original width issues. `parser.rs:621–627` silently converts overflowing U64 literals to zero. Store operand types remain unchecked at `mir.rs:992–1000,1011–1019`. |
| **F04** | **PARTIAL** | `mir.rs:636–672,904–949` correctly validates returns and reachable fallthrough. `581–586,633–635` still allows subsequent statements to overwrite terminated blocks. |
| **F05** | **PARTIAL** | `ref_eval.rs:531–551`, `lower_x86.rs:1387–1398,1401,1428,2478–2479` fix the named casts and FMA gating. Both benchmark annotations exist at line 6. Identity FP casts, I32→U64 and horizontal reduction semantics still diverge. |
| **F06** | **PARTIAL** | `lower_x86.rs:698–704,1616–1623,1720–1727,1752–1758,2276–2288,2378–2383` implement the requested checks. External SIMD arguments/results still fall through scalar ABI handling at `1887–1909,1920–1935`. Intrinsic operand types remain unchecked. |
| **F07** | **CLOSED** | `lower_x86.rs:1789–1824` correctly computes physical alignment, checks additions, multiplication and capacity, and commits after validation. Reference/model correspondence remains incomplete for unaligned input arenas. |
| **F08** | **CLOSED** | `kernel.rs:125–148,161–195,599–604`, `batch.rs:138–146`, `raisin_tt/src/lib.rs:52–63` reify the graph, endpoints, signed magnitude and bound. Cross-bound/cross-graph substitutions are rejected. |
| **F09** | **PARTIAL** | `verify/lib.rs:22–39,103–117,837–850` fixes positional binding and M45. M64 at `1142–1150` treats every Lean failure as successful rejection, including process failures at `143–169`. |
| **F10** | **PARTIAL** | `StateMachines.lean:924–942,1067–1070,1119–1124,1230–1251` genuinely executes the decision procedure and proves conditional entailment. Missing input-range correspondence and general satisfiability guarantee remain. |
| **F11** | **PARTIAL** | `TypedCoverage.lean:2225–2234,2273–2291,2566–2573` closes the original ordered-vminps and RBX cases. ABI matching checks only PC, RSP and RBX. R12 corruption and fabricated initial call logs still classify as success. |
| **F12** | **PARTIAL** | `X86Refinement.lean:259–262,317–322,480–505` fixes address overflow, carry, and inactive-byte preservation. SF/OF/PF remain stale. The lane bound also rejects the final representable four-byte interval. |
| **F13** | **PARTIAL** | `LeanEquivSuperset.lean:780–793,1184–1202,1239–1247`, `TypedCoverage.lean:1573–1589,1917–1919` close the original cases. Invalid-width cached results and proofless theorem declarations remain admissible. |
| **F14** | **PARTIAL** | `PipelineRefinement.lean:548–567,647–685,735–758,787–832` genuinely compares executions and detects the specified spill corruption. The comparison discards memory and events. A corrupted store can still produce `.okVerifiedMatch`. |
| **F15** | **CLOSED** | `check_coverage.py:43,106–110,235–261,296–331` correctly locks the canonical theorem, its complete type, and audited-name set. All four negative probes passed. |

## 3. Remaining P0 counterexamples

### F01 — Dynamic step changes after validation

**Confirmed accepted by `raisin check`.**

```rust
fn bad() -> u64 effect(pure) {
    let mut s: u64 = 1;
    for i in 0..4 step s {
        s = 0;
    }
    return 1;
}
```

`mir.rs:809,830,847,1129–1132` uses the original mutable VReg for both the entry check and latch addition.

The first body execution sets `s = 0`. The latch computes `next_iv = iv`, the wrap condition is false, and execution repeats indefinitely.

`step 256u8` and `step 1.0` also passed compiler checking.

**Fix:** Materialize an immutable U64 step snapshot before checking zero. Validate start, end and step types through ordinary expression lowering. Use the snapshot throughout the loop.

### F02 — Arena alias reset still permits use-after-reset

**Confirmed accepted by `raisin check`.**

```rust
fn bad(a: inout Arena) -> u32 effect(pure) {
    let s = a.alloc_slice::<u32>(1);
    let b: Arena = a;
    b.reset();
    let t = a.alloc_slice::<u32>(1);
    t[0] = 123u32;
    return s[0];
}
```

Actual compiler result:

```json
{
  "status": "ok",
  "total_mem_ops": 2,
  "static_proven_ops": 2,
  "aligned64_ops": 2
}
```

Root cause:

- `mir.rs:747–757` replaces the inferred arena region with the explicit annotation.
- `mir.rs:1345–1347` falls back to `"arena"`.
- `prover.rs:1602–1619` correctly copies dynamic origins.
- `prover.rs:1072–1080,1492–1493` ignores those origins during direct reset.

A second accepted counterexample uses `id(a) -> Arena`, followed by resetting the returned arena. `prover.rs:1394–1414` excludes arena-valued returns from inherited origins.

**Fix:** Resolve reset and allocation regions from `env.region_origins[arena]` in both passes. Propagate returned-arena aliases through call summaries. Preserve region identity through explicit type annotations.

### F03 — U64 overflow silently becomes zero

**Confirmed accepted by `raisin check`.**

```rust
fn f() -> u64 effect(pure) ensures(result < 1) {
    return 18446744073709551616u64;
}
```

The literal is `2⁶⁴`. Its postcondition is accepted.

```rust
// parser.rs:624
parse_u64_lit(num).unwrap_or(0)
```

The same defect exists for unsuffixed literals at `parser.rs:627`.

The MIR range check receives an already-corrupted zero.

**Fix:** Return a parsing diagnostic on numeric overflow. Preserve magnitude until signed-width resolution. Eliminate both `unwrap_or(0)` paths.

### F04 — A second return overwrites the first

**Confirmed with a differential compiler probe.**

```rust
fn f() -> u64 effect(pure) ensures(result >= 2) {
    return 1;
    return 2;
}
```

| Input | Compiler result |
|---|---|
| `return 1;` | `E_POSTCONDITION_UNPROVEN` |
| `return 1; return 2;` | **Accepted** |

`mir.rs:585–586` unconditionally replaces the current terminator. `633–635` continues lowering statements into the terminated block.

A store after a return was also accepted and counted as statically proven.

**Fix:** Never append instructions or replace terminators in terminated blocks. Lower subsequent unreachable statements into disconnected blocks or reject them.

### F03/F06 — Type hints still substitute for actual operand validation

All three inputs passed compiler checking:

```rust
return simd::hsum(1u64);
```

```rust
let w: v16f32 = simd::fma(v, 1u64, v);
```

```rust
s[0] = 1065353216u64;  // s: MutSlice<f32>
```

`mir.rs:1444–1491` fabricates `F32 × 16` for nonsimd operands and fails to validate remaining operands.

`lower_x86.rs:1685–1689,1731–1733` emits full ZMM loads from those scalar slots. `1137–1143` can omit initialization of immediate constant slots entirely.

For the scalar store, `ref_eval.rs:421,653–659` writes `0.0`, while `lower_x86.rs:1513–1515` stores raw bits `0x3f800000`, representing `1.0`.

**Fix:** Require complete operand-type equality for every intrinsic, store and column assignment. Reject malformed MIR again at backend entry.

### F05 — Three remaining numeric disagreements

| Witness | Reference | Native lowering |
|---|---|---|
| `(2.5f64 as f64) + 1.0` | `1.0` | `3.5` |
| I32 bits `0xffffffff` cast to U64 | `4294967295` | `18446744073709551615` |
| AVX2 HSum `[2²⁵,1,0,0,−2²⁵,0,0,0]` | `0.0` | `1.0` |

Evidence:

- `ref_eval.rs:539–551` sends same-type floating casts through integer conversion.
- `lower_x86.rs:1373–1376,1453` preserves floating identity and sign-extends I32→U64.
- `ref_eval.rs:278–285` performs sequential summation.
- `asm_x86.rs:944–949` sums vector halves before horizontal reduction.

The F32 reduction difference was independently reproduced using rounded arithmetic.

**Fix:** Handle identity casts first, unify signed widening, and define identical reduction order for strict floating-point semantics.

### F06 — External SIMD ABI remains silently incorrect

**Confirmed accepted by `raisin check`.**

```rust
extern "C" fn src() -> v16f32 effect(io);

fn f() -> f32 effect(io) {
    let v: v16f32 = src();
    return simd::hsum(v);
}
```

`lower_x86.rs:698–704` validates defined function signatures. The external call result falls through `1920–1935`, writing only RAX. The subsequent reduction reads 64 bytes.

The equivalent external SIMD argument case also passes compiler checking.

**Fix:** Reject SIMD arguments and returns in `MirInst::Call` before any scalar ABI marshaling.

### F11 — ABI success still admits callee-saved register corruption

**Confirmed by Lean 4.29.**

Starting with valid `x86Machine.Init`, zeroed registers, `rsp = 4096`, mapped memory:

```lean
def clob := do4 (do4 xx (.callTarget 100)) (.movRI 12 123)

example :
    lab4 clob .ret = .callRetAbiOk ∧
    (do4 clob .ret).gpr 12 ≠ xx.gpr 12 := by decide
```

Here `do4` executes `x86CfgExecInst`, and `lab4` applies `classifyX86` to the actual outcome.

Two additional kernel-confirmed cases:

- Caller `rsp = 4095` still produces `.callRetAbiOk`.
- Initial `abiLog = [(0,4104,0)]` with `rsp = 4096` permits successful ABI classification without a preceding call.

`X86Refinement.lean:116–118,407` records only three values. `TypedCoverage.lean:2230–2234,2405–2408` neither validates the complete callee-saved register file nor constrains initial ledger emptiness.

**Fix:** Record RBX, RBP, R12–R15, expected PC, RSP and call alignment. Require an empty initial ledger and prove matching over nested calls.

### F12 — Arithmetic flag semantics remain incomplete

**Confirmed by Lean evaluation.**

```text
0x7fffffffffffffff + 1
```

Observed:

```text
{ zf := false, cf := false, sf := false,
  of := false, pf := false }
```

Expected `SF = OF = PF = true`.

`X86Refinement.lean:317–331` updates only ZF and CF.

The boundary probe also confirmed:

```lean
example :
    lanePermOk (fun _ => true) (2^64 - 4) 0 = false := by
  decide
```

All four accessed bytes fit. The exclusive endpoint equals `2⁶⁴`.

**Fix:** Compute SF, OF and PF from operands and result. For byte-address validity, require `base + 4*lane + 4 ≤ 2^64`, or equivalently check the last accessed byte against `UINT64_MAX`.

### F13 — Invalid cached terms and proofless theorems remain admissible

**Both confirmed by Lean 4.29.**

With `Nat : Sort 1` installed:

```lean
.cacheBeta (.const "Nat") (.bvLit 7 1) (.natLit 7)
```

Result:

```text
okCacheAdded
```

Lean also proved that the resulting seven-bit literal has no `RaisinHasType` derivation.

`TypedCoverage.lean:1523–1525,1580–1588` checks the argument and syntactic WHNF shape. It accepts arbitrary literal result widths.

More seriously:

```lean
.extendDecl "absurd"
  ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1),
    none, true⟩
```

Result:

```text
okDeclExtended
```

I independently kernel-checked that `.const "absurd"` then inhabits the encoded proposition `0 = 1`.

This is an inconsistency in the modeled declaration-admission semantics. Rust `kernel.rs:625–639` requires a checked value. Lean's machine permits a proofless theorem through `TypedCoverage.lean:1532–1537`.

**Fix:** Separate trusted primitive seeding from user declaration admission. Require checked theorem bodies. Include input and output typing in cache invariants. Restrict `ttMachine.Init` to the actual seeded environment.

### F14 — Corrupted observable memory still receives verified success

**Confirmed by Lean 4.29.**

```lean
def p4 : List CInst := [.storeMem 1 0, .retVal 1]

def xp4 :=
  (p4.map optInst).map (lowerInstToX86 concreteAlloc)

def pc4 : PipeStepState :=
  ⟨3, p4, p4, xp4, 10, true, false, true, true⟩

example :
    (pipeStepFn pc4 .execVerified).2 = .okVerifiedMatch 0 :=
  by decide
```

Actual independently evaluated memory:

| Execution | `mem[0]` |
|---|---:|
| MIR | 0 |
| Corrupted X86 | 999 |

`PipelineRefinement.lean:548–567` discards memory and events. `752–758` compares only `Outcome`.

This state violates `PipeWF`, just as the supplied corruption sensitivity example does. The counterexample demonstrates incomplete corruption detection. It does not contradict the conditional theorem at `787–822`.

**Fix:** Compare complete observable executions, including memory writes, written values, traps, return values and ABI state. Prove that successful verification entails equality of those observations.

## 4. Original five P1 findings

The persisted audit at `docs/grills/grill_ngp_r3_63a.md:375–379` explicitly includes TT folding circularity and cross-machine theorem scope.

| Original P1 | Status | Evidence |
|---|---|---|
| **ProvLease overflow** | **PARTIAL** | `StateMachines.lean:572–578,829–830`, `TypedCoverage.lean:956–957` reject owned overflow. `externRet` and `rebind` remain unbounded at `579–581,597–604`. |
| **CFG event misclassification** | **CLOSED** | `TypedCoverage.lean:150,183,207,355–356` introduces a distinct overflowing-join predicate and executable C18 witness. |
| **TT folding circularity** | **OPEN** | `TypedCoverage.lean:1611,1761,1785,1793,1963` uses `evalBvOp` in execution, classification and correctness predicates. A shared evaluator defect remains invisible. |
| **Table layout correspondence** | **PARTIAL** | `AntiCartesian.lean:62,94–109,191` fixes padding and empty paths. `40–42,74–85` still erases field identity. Rust flattening accepts duplicate field paths. |
| **Cross-machine theorem scope** | **OPEN** | `TypedCoverage.lean:2799–2819` remains eight independent coverage propositions plus eight classifier equivalences. No inter-machine invariant transfer is asserted. |

### ProvLease counterexample

Lean evaluated the following trace successfully:

```text
externRet(UINT64_MAX, 2, 1)
externRet(0, 1, 1)
disjointCheck(0, 1)  → okDisjointCertified
inoutCall(0, 1, true) → okCallAccepted
```

`StateMachines.lean:523–529` calculates unbounded natural-number endpoints. Native `lower_x86.rs:1869–1872` traps on endpoint overflow.

### Table correspondence counterexample

Lean accepted this layout for a structure containing one U8 field:

```text
rowCap     = 1
totalBytes = 128
fieldPath  = "bogus"
byteOffset = 64
```

Reference allocation requires 64 bytes. The formal predicate allows arbitrary additional padding and unrelated field identifiers.

The Rust checker also accepted:

```rust
struct S { x: u32, x: u32 }
```

`mir.rs:406–410` emits duplicate paths. `151–152` resolves only the first matching column.

### OptSSA and pipeline scope

`MirTV.lean:475–505,632–639` retains genuine substitution and multi-step refinement.

`PipelineRefinement.lean:145–159,257–275,429–433` still uses a separate six-instruction target, globally injective allocation and Boolean `calleeOk`. The strengthened executable pipeline does not establish correspondence with `opt.rs`, the native register allocator, or `X86CfgState`.

## 5. Additional verification defects

**F09 — M64 fails open.** `verify/lib.rs:151–169,1148–1150` computes `binds_distinct && !lean_ok`. Failure to spawn Lean, stdin failure, elaboration failure and genuine counterexample rejection all satisfy the same negative condition. The current swapped-argument theorem genuinely failed live Lean, but the test cannot distinguish those failure classes.

**F10 — DBM input-domain mismatch.** Lean returned `.entailed` for:

```lean
dbmDecideQuery [] 0 0 (MAX_DBM_BOUND + 1)
```

Both `prover.rs:280–283` and `kernel.rs:775–783` reject this bound. `StateMachines.lean:1067–1070,1242–1245` proves entailment conditional on a satisfying assignment. It does not prove that an accepted graph has a satisfying assignment.

**F07 — Physical alignment correspondence.** With `base = 0x1004`, `cursor = 0`, `cap = 64`, and a 16-byte allocation, native lowering requires 76 bytes and traps. `ref_eval.rs:86–94` and `StateMachines.lean:315–324` consume 16 bytes. The native alignment fix is correct, but the other semantics need a physical-base parameter or an explicit aligned-base precondition.

## Final sign-off

**REJECT.**

The coverage gate and DBM proposition reification are substantially improved. The green test counts are reproducible.

The accepted arena use-after-reset, overwritten return, silently zeroed overflowing literal, malformed SIMD lowering, proofless theorem admission, incomplete ABI checks and undetected pipeline memory corruption independently prevent acceptance.