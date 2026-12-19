# Turn 5 verdict — **REJECT**

**11 CLOSED · 9 PARTIAL · 0 OPEN**, across the original fifteen findings and five P1s.

The original Turn-4 regression inputs now pass their intended checks. However, new counterexamples demonstrate unsound arena certification, silent vectorization miscompilation, invalid MIR acceptance, and an admissible false proposition in the Lean TT model.

## 1. Independently verified results

| Verification | Observed |
|---|---:|
| Lean 4.29 specification files | 8/8 PASS |
| Rust test executables | 20/20 PASS |
| Mutation-kill suite | 72/72 PASS |
| Public / total Lean theorems | 346 / 434 |
| Unique typed coverage tuples | 140 |
| Reachable / unreachable | 99 / 41 |
| Exact-set axiom audits | 216/216 PASS |
| Deleted manifest row | Rejected |
| Modified guard metadata | Rejected |
| String-valued Boolean | Rejected |
| `Nat.add_comm` substitution | Rejected |
| Replayed scoring formula | 100.0/100.0 |

The generated in-memory oracle matched the checked-in `CoverageOracle.lean` exactly.

**Verification limits.** I used existing Rust test executables and the rebuilt release CLI, checked Lean source against existing compiled dependencies, and replayed the coverage generator and scoring formula in memory. I did not perform fresh Cargo/Lake builds or emit native objects. Native discrepancies below follow from instruction-path inspection. No repository files were modified.

## 2. F01–F15 verification

References use the requested filenames. `verify/lib.rs` denotes `targets/formal_verify/raisin_verify/src/lib.rs`. Lean filenames are under `formal/Specs/`.

| ID | Status | Exact evidence |
|---|---|---|
| **F01** | **CLOSED** | `mir.rs:830–867,883–913` validates range operands, snapshots the step and uses that snapshot at the latch. `prover.rs:909–923,1006–1027` enforces convergence and conservative bounds. M65 at `verify/lib.rs:1183–1202` evaluates four iterations. Both malformed steps rejected live. |
| **F02** | **PARTIAL** | `mir.rs:791–798`, `prover.rs:470–535,1091–1104,1417–1442,1520–1525,1678–1688` close both original alias cases. `prover.rs:858–868,1354–1363,1387–1401` still permits aliases crossing formal parameters. **Confirmed stale access.** |
| **F03** | **PARTIAL** | `parser.rs:497–501,629–646`, `mir.rs:423–434,1049–1056,1075–1082` reject the original literals, duplicate fields and mismatched stores. `mir.rs:333–343,383–400,724–745,1294–1308` still admit duplicate declarations, invalid contract literals, fabricated casts and scalar `.len`. |
| **F04** | **PARTIAL** | `mir.rs:605–617,666–700,773–779,961–1004` fixes overwritten terminators and dead stores. `939–949` disconnects required `LeaseExit` cleanup following an early return. |
| **F05** | **CLOSED** | `ref_eval.rs:543–575,579–619`, `lower_x86.rs:1373–1376,1453,1748–1768,2506–2514`, `asm_x86.rs:897–906,920–949` agree on the named casts, F32 reduction trees and contraction gate. M69 at `verify/lib.rs:1248–1265` passes. |
| **F06** | **PARTIAL** | `mir.rs:356–368,1515–1530,1577–1615`, `lower_x86.rs:1624–1629,1690–1695,1741–1745,1903–1916` fix the named malformed intrinsics and external SIMD ABI. Broadcast, index validation, and vector-loop dependence handling remain unsound. |
| **F07** | **CLOSED** | `ref_eval.rs:95–106`, `lower_x86.rs:1799–1845`, `StateMachines.lean:331–341,395–398` agree on physical alignment. Live Lean produced `.errCapOverflow` at cap 64 and cursor 76 at cap 80. |
| **F08** | **CLOSED** | `kernel.rs:125–148,162–195,599–605`, `batch.rs:138–146`, `raisin_tt/src/lib.rs:51–64` bind the complete DBM proposition. Cross-graph and tighter-bound proof substitution tests pass. |
| **F09** | **PARTIAL** | `verify/lib.rs:136–192,1169–1180` distinguishes process failures. Lines `176–187` still classify ordinary tactic incompleteness as `KernelRejected`, including failure on a true equation. |
| **F10** | **PARTIAL** | `StateMachines.lean:968–987,1302–1323,1504–1515` genuinely establish satisfiability and entailment. Executable domain and overflow behavior still disagree with `kernel.rs:775–798` and `prover.rs:280–307`. |
| **F11** | **PARTIAL** | `X86Refinement.lean:109–133,446–465`, `TypedCoverage.lean:2314–2326,2497–2501,2663–2690` close the named clobber, misalignment and fabricated-log cases. Register 4 remains disconnected from architectural RSP. |
| **F12** | **CLOSED** | `X86Refinement.lean:102–104,275–309,364–375,549–561` computes all five requested flags and accepts the final representable four-byte interval. Independent Lean probes confirmed both boundary results and signed overflow flags. |
| **F13** | **PARTIAL** | `LeanEquivSuperset.lean:781–784,1285–1290,1334–1345`, `TypedCoverage.lean:1533–1545,1649–1652,1935–1942,1996–2001` close invalid-width caching and explicitly flagged proofless theorems. A false equality remains admissible with `isTheorem = false`. |
| **F14** | **CLOSED** | `PipelineRefinement.lean:27–40,557–582,674–681,778–789,858–877` compares complete observations for its modeled language. Live Lean reproduced `.errUnmatchedTrap` on the corrupted-store counterexample. |
| **F15** | **CLOSED** | `check_coverage.py:43,113–117,204–238,242–278,322–355` locks the canonical master, complete proposition and audited-name set. All four negative probes independently rejected. |

## 3. Five original P1 findings

| Finding | Status | Exact evidence |
|---|---|---|
| **ProvLease overflow** | **CLOSED** | `StateMachines.lean:596–609,625–632,646–652,865–870`, `TypedCoverage.lean:966–967`. Owned allocation, external return and rebinding enforce representable endpoints. Both overflow probes rejected. |
| **CFG C18** | **CLOSED** | `StateMachines.lean:174–179`, `TypedCoverage.lean:150,183,207,355–356`. An overflowing nontrapped join has a distinct executable witness. |
| **TT folding circularity** | **CLOSED** | `TypedCoverage.lean:1555–1574,1644–1647,1817–1823,1844–1853`. Bit-vector execution is compared against independently defined modular Nat arithmetic. |
| **Table layout correspondence** | **CLOSED** | `AntiCartesian.lean:40–50,65–71,84–126,231–235`. Named paths, packed offsets and exact total size close the original layout counterexamples. Reference padding matches `ref_eval.rs:340–346`. |
| **Cross-machine transfer** | **PARTIAL** | `TypedCoverage.lean:2926–2962,2985–3006` adds a genuine arithmetic alignment implication. The actual X86 instruction still accesses the original base register, ignoring the transferred column offset. The remaining three clauses are independent machine properties. |

## 4. Remaining P0 counterexamples

### P0-1 — F02 · Interprocedural arena reset invalidates a sibling argument

**Confirmed accepted by the rebuilt CLI.**

```rust
fn foo(a: inout Arena, s: MutSlice<u32>) -> u32
    effect(pure) requires(s.len >= 1) {
    a.reset();
    let t = a.alloc_slice::<u32>(1);
    t[0] = 123u32;
    return s[0];
}

fn bad(a: inout Arena) -> u32 effect(pure) {
    let s = a.alloc_slice::<u32>(1);
    s[0] = 1u32;
    return foo(a, s);
}
```

Actual result:

```json
{
  "status": "ok",
  "total_mem_ops": 3,
  "static_proven_ops": 3,
  "aligned64_ops": 2
}
```

`prover.rs:858–860` establishes origins from formal parameter annotations. Inside `foo`, the unannotated `s` has no recorded relationship to `a`.

`1354–1363` checks freshness before the call. `1387–1401` applies reset effects after callee verification. Neither establishes the missing relationship inside the callee.

RefEval increments the generation at `ref_eval.rs:111–130` and rejects the stale load at `192–196`. Native reset at `lower_x86.rs:1847–1851` rewinds the cursor, allowing the replacement allocation to reuse the address.

A second accepted input passes the same arena under two parameter names:

```rust
fn f(a: inout Arena, b: Arena) -> u32 effect(pure) {
    let s = a.alloc_slice::<u32>(1);
    s[0] = 1u32;
    b.reset();
    return s[0];
}

fn g(a: inout Arena) -> u32 effect(pure) {
    return f(a, a);
}
```

**Fix:** Instantiate reset summaries with actual argument origins. Reject overlapping reset-capable arena arguments and sibling buffer arguments unless a callee proof establishes all accesses precede reset. Model potential aliasing between arena formals themselves.

### P0-2 — F06 · Vectorizer silently destroys loop-carried dependencies

**Confirmed accepted with both memory operations statically proven.**

```rust
fn f(s: inout MutSlice<f32>) -> f32 effect(pure) {
    let mut y: f32 = 0.0f32;
    for i in 0..s.len {
        y = s[i] + y;
        s[i] = y;
    }
    return y;
}
```

Input: sixteen `1.0f32` elements, AVX-512, optimized compilation.

| Observation | Scalar semantics | Selected vector lowering |
|---|---:|---:|
| `s[0]` | 1 | 1 |
| `s[1]` | 2 | 1 |
| `s[15]` | 16 | 1 |
| Returned `y` | 16 | 0 |

The instruction path is unambiguous:

- `lower_x86.rs:2437–2446` treats incoming `y` as a scalar broadcast.
- `2448–2455` converts the assignment to `y` into a vector alias.
- `809–812,881–885` suppress the original scalar body.
- `2595–2605` broadcasts the initial value once.
- `2752–2770` performs independent lane additions.
- `2848–2850` writes back only the induction variable.
- `1079–1082` reads the untouched scalar `y` slot for the return.

The coalescing guard at `opt.rs:464–466` preserves the relevant copy because `y` is the right operand.

**Fix:** Reject vectorization when a body-defined VReg is live at loop entry or live after loop exit, unless its recurrence and scalar extraction are explicitly implemented. Broadcast operands must be proven loop-invariant.

### P0-3 — F06 · SIMD broadcast still accepts arbitrary scalar types

**Confirmed accepted.**

```rust
fn f(x: u64) -> f32 effect(pure) {
    let v: v16f32 = simd::broadcast(x);
    return simd::hsum(v);
}
```

Input: `x = 1065353216`, whose low 32 bits represent `1.0f32`.

- `mir.rs:1455–1459` supplies a floating-point hint without checking the resulting scalar type.
- `ref_eval.rs:212–219,434` converts `Val::Int` to `0.0f32`.
- `lower_x86.rs:1520–1536` loads the raw low 32 bits using `movss`.

Reference result is **0.0**. Native reduction produces **16.0**.

The literal variant `simd::broadcast(1u64)` is worse. `lower_x86.rs:195–197,497–502,1141–1143` can omit the constant's stack initialization, while `1530` unconditionally reads that slot.

The following also passes checking:

```rust
@verify(checked)
fn f(s: Slice<f32>) -> f32 effect(pure) {
    let v: v16f32 = simd::load(s, 1.0);
    return simd::hsum(v);
}
```

`mir.rs:1463–1465` accepts the F64 index. RefEval interprets it as zero. Native lowering compares its floating-point bit pattern against the length at `lower_x86.rs:1554–1568`.

**Fix:** Require `scalar.ty == Prim(st.elem)` and `index.ty == Prim(U64)` in MIR and backend validation. Reject malformed scalar representations before assigning stack slots.

### P0-4 — F03 · Scalar `.len` receives an invented proof bound and no native definition

**Confirmed accepted.**

```rust
fn f(x: u64) -> u64 effect(pure)
    ensures(result <= 281474976710656) {
    return x.len;
}
```

`281474976710656 = 2⁴⁸`.

- `mir.rs:1303–1308` emits `SliceLen` for any receiver.
- `prover.rs:1663–1672` installs `Interval::U64_CANON`, allowing the postcondition to pass.
- `ref_eval.rs:184–190` returns `"SliceLen on non-buffer"`.
- `lower_x86.rs:1468–1474` emits no defining instruction when `len_slot` is missing.

The compiler certifies a return bound for a nonexistent operation.

Two further accepted inputs expose the same class of missing operand checks:

```rust
fn f(s: Slice<u32>) -> u64 effect(pure) {
    return s as u64;
}
```

`mir.rs:1297–1298` fabricates U64 for nonprimitive casts. RefEval returns zero through `ref_eval.rs:433,545–552`. Native lowering preserves the slice base pointer at `lower_x86.rs:1370–1376`.

```rust
fn f(x: f64) -> u64 effect(pure) {
    if x { return 1; } else { return 2; }
}
```

For `x = 1.0`, RefEval returns 2 at `ref_eval.rs:403–405`. Native lowering tests nonzero raw bits at `lower_x86.rs:1062–1073` and returns 1. `mir.rs:804–809` never validates the Boolean condition.

**Fix:** Reject invalid `.len` receivers, nonprimitive cast endpoints and non-Boolean branch conditions. Make missing `SliceLen` metadata an unconditional backend error.

### P0-5 — F03 · Duplicate function declarations resolve differently

**Confirmed accepted.**

```rust
fn f() -> u64 effect(pure) { return 1; }
fn f() -> u64 effect(pure) { return 2; }
fn g() -> u64 effect(pure) { return f(); }
```

`mir.rs:383–400` overwrites the signature map while retaining both function bodies.

`ref_eval.rs:144` selects the first matching function, returning **1**.

`lower_x86.rs:46–58` binds both functions to the same final label. `asm_x86.rs:60–61,70–75` resolves the call using the last binding, returning **2**.

Duplicate struct declarations also bypass the new duplicate-field check:

```rust
struct S { x: u32, x: u32 }
struct S { y: u64 }
```

This passes because `mir.rs:333–343` collapses definitions before `flatten_struct` validates fields.

**Fix:** Reject duplicate declarations before constructing lookup maps. Reject repeated assembler label binding.

### P0-6 — F04 · Early return leaks a lease into the caller

**Confirmed accepted.**

```rust
fn h(a: inout Arena) -> u64 effect(pure) {
    lease(a) {
        return 1;
    }
}

fn g(a: inout Arena) -> u64 effect(pure) {
    let x = h(a);
    a.reset();
    return x;
}
```

`mir.rs:945–949` emits `LeaseExit` after lowering the body. The new dead-block routing at `605–609` places that exit in a disconnected block.

`prover.rs:1451–1496` checks return freshness and contracts without requiring an empty function-local lease stack.

`ref_eval.rs:368–388,390–398,407–410` leaves the lease frame on the shared heap. The caller's reset consequently fails at `112–114`. Native lowering ignores lease instructions at `lower_x86.rs:1969`.

**Fix:** Emit active lexical cleanup in reverse order before every return. Require balanced function-local lease depth at all reachable returns.

### P0-7 — F13 · A false equality becomes well-typed by changing one Boolean

**Confirmed by Lean 4.29, including reachability and typing.**

```lean
def lie : DeclEntry :=
  ⟨.eq (.const "Nat") (.natLit 0) (.natLit 1),
   none, false⟩

def opL := TtKernOp.extendDecl "absurd" lie
def badSt := (ttKernStepFn ttInitSt opL).1

example : Reachable ttMachine badSt :=
  ⟨ttInitSt, rfl,
   Star.tail (Star.refl _) ⟨opL, rfl⟩⟩

example :
    RaisinHasType badSt.ws.env []
      (.const "absurd")
      (.eq (.const "Nat") (.natLit 0) (.natLit 1)) :=
  RaisinHasType.const (d := lie) rfl
```

Observed classification:

```text
okDeclExtended
extendDeclFreshOk
```

Root cause:

```lean
-- LeanEquivSuperset.lean:1338–1340
let valOk := match d.val with
  | none => !d.isTheorem
  | some v => isValidDeclVal v d.ty
```

`EnvWF` at `781–784` repeats this distinction. `TypedCoverage.lean:1577–1580,1790–1796,1829` accepts the resulting declaration as T01.

Rust `kernel.rs:625–639` requires a concrete checked value for every `check_decl` call.

**Fix:** Reject every bodyless user declaration in `extendDeclChecked` and `declBodyValid`. Restrict bodyless declarations to the immutable builtin environment. Prove reachable user declarations have checked bodies independently of `isTheorem`.

This is an inconsistency in the modeled RaisinTT declaration discipline. Lean's own kernel remains sound.

### P0-8 — F11 · Architectural RSP can be destroyed while X14 reports success

**Confirmed by Lean 4.29.**

Starting from mapped memory, empty events and ledger, with both representations of RSP initialized to 4096:

```lean
def initSp :=
  { xx with gpr := fun r => if r == 4 then 4096 else 0 }

def spOff :=
  do5 (do5 initSp (.callTarget 100)) (.movRI 4 0)

example : x86Machine.Init initSp :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    lab5 spOff .ret = .callRetAbiOk ∧
    (do5 spOff .ret).gpr 4 ≠ (do5 spOff .ret).rsp :=
  by decide
```

Here `do5` executes `x86CfgExecInst` and `lab5` classifies its actual outcome.

Observed state:

```text
before RET   rsp = 4088   gpr[4] = 0
after RET    rsp = 4096   gpr[4] = 0
classification = callRetAbiOk
```

`asm_x86.rs:7–11` defines `Rsp = 4`.

`X86Refinement.lean:25,121–133,351–363` permits ordinary writes to register 4 without changing `rsp`. `446–465` reads the independent `rsp` field during call and return. `TypedCoverage.lean:2314–2326` consequently accepts the corrupted state.

**Fix:** Give RSP a single architectural representation. Route all register-4 reads and writes through it, including arithmetic, push, pop, call and return. Prove architectural register coherence across `Star`.

## 5. Remaining verification defects

### F09 — M64 still mistakes tactic failure for semantic rejection

I replayed the exact tactic sequence generated by `verify/lib.rs:122–131` against both equations.

| Proposition | Actual Lean diagnostic |
|---|---|
| `p0 = p1` | `simp made no progress` |
| `p0 + p1 = p1 + p0` | `unsolved goals` |

The second proposition is true and independently accepted using `BitVec.add_comm`.

`verify/lib.rs:176–187` classifies both results as `KernelRejected`. Thus M64 distinguishes infrastructure failure, but its negative proof criterion remains incomplete.

**Fix:** Require a successful, axiom-audited proof of an explicit distinguishing valuation for negative mutations. For M64, use `p0 = 0`, `p1 = 1` and prove the two lowered expressions differ by `decide`.

### F10 — DBM guarantees are stronger, executable correspondence remains incomplete

Two further Lean probes returned `.okEntailed`.

| Query | Lean | Rust TT |
|---|---|---|
| `[]`, goal `128 − 128 ≤ 0` | Entailed | UnknownOverflow |
| `[(1,2,2¹⁰⁰),(2,3,1)]`, goal `0 − 0 ≤ 0` | Entailed | UnknownOverflow |

`kernel.rs:776–778` limits maximum node ID. `prover.rs:284–307` instead limits the number of distinct nodes. Lean `StateMachines.lean:968–987` implements neither limit.

The second graph triggers intermediate Floyd–Warshall overflow at `kernel.rs:796–798`, while Lean's super-source relaxation leaves positive disconnected edges unchanged.

These examples do **not** invalidate `dbm_decide_entailed_has_sat`. They invalidate exact executable verdict correspondence.

**Fix:** Specify one node-domain policy and one intermediate overflow policy across all three implementations. Prove verdict correspondence under those explicit domains.

### P1 — The cross-machine theorem still executes the wrong address

`TypedCoverage.lean:2927–2931` establishes:

```lean
((st.gpr breg).toNat + tl.cols[i].byteOffset) % 64 = 0
```

The subsequent instruction is:

```lean
x86CfgExecInst st (.vmovapsLoad d breg)
```

`X86Refinement.lean:380–387` reads `st.gpr breg` directly.

For base 4096 and second-column offset 64, the arithmetic proposition concerns **4160**. The executed load accesses **4096**. Independent Lean evaluation confirmed its first event is `.read 4096 4`.

Lines `2945–2951` discharge the instruction property using the original base-alignment hypothesis alone.

**Fix:** Relate the actual descriptor-resolved column pointer to `base + byteOffset`, establish nonwrapping addition, execute the load through that pointer, and prove its emitted read addresses correspond to the selected column.

### Coverage fidelity

Two additional classifier discrepancies remain:

- `TypedCoverage.lean:1775,1798–1802,1835–1837` classifies rejected β and ζ operations under T07, whose manifest event is `cacheDelta`.
- `TypedCoverage.lean:2295,2374–2375,2427` classifies a misaligned successful call as X13, whose manifest event is `push_pop_reg`. Live Lean returned `.pushPopAbiOk` for `rsp = 4095`.

The manifest bijection and exact theorem audits genuinely pass. They do not establish semantic fidelity of those event labels.

Finally, `score_oracle.py:46–48,97–98,138–141` awards points from mutation ID counts and theorem-name presence. Its **100.0** score is reproducible despite the counterexamples above.

## Final sign-off

**REJECT.**

The strongest blockers are the statically certified cross-parameter arena use-after-reset, vectorized recurrence miscompilation, undefined native `SliceLen` result, proofless false equality admitted by the TT model, and architectural RSP corruption classified as ABI success. Each independently prevents soundness approval.