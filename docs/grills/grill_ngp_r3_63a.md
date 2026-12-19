# Turn 3 verdict — REJECT

**1 CLOSED · 10 PARTIAL · 0 OPEN.**

The Round 3 changes contain genuine fixes, including derived substitution, real stack memory operations, and typed coverage obligations. Remaining counterexamples invalidate compiler soundness and the claimed completeness of the eight-machine verification.

### Verification results

| Probe | Result |
|---|---|
| Lean 4.29, eight specification files | PASS |
| Existing Rust test executables | 20/20 PASS, including 56/56 mutations |
| Typed coverage manifest | 135 unique tuples, 95 reachable, 40 unreachable |
| Axiom audits | 192/192 allowed |
| Missing manifest row / altered guard / string Boolean | Correctly rejected |
| Substitute `Nat.add_comm` for master oracle | **Incorrectly accepted** |
| M48 with Lean unavailable | Correctly rejected |
| Additional Lean counterexamples | **Multiple confirmed** |

Read-only inspection at `48087ea`. Lean probes used existing compiled dependencies. Rust tests used existing test executables. No fresh Cargo build or native x86 execution was performed. Rust counterexamples below are source-derived. No repository files were modified.

## 1. R3-1 through R3-11

File references use the requested repository paths, abbreviated to filenames. `verify/lib.rs` denotes `targets/formal_verify/raisin_verify/src/lib.rs`.

| Item | Verdict | Exact evidence |
|---|---|---|
| **R3-1** | **PARTIAL** | `prover.rs:37–45,131–164,310–330,1248–1270` correctly implement widths, dependent invalidation, negative-cycle detection and internal preconditions. `819–892` uses widening after 12 visits, with no claimed `MAX_ITERS=256` mechanism. `466–480` misses transitive resets. `901–917` assumes nonwrapping induction. `1318–1357` skips void postconditions. |
| **R3-2** | **PARTIAL** | `mir.rs:762–774,1031–1039,1263–1310,1371–1415` improve literal-step, identifier, SIMD and call validation. `ref_eval.rs:424–438,480–485` fixes U8 masking. `mir.rs:630–636,850–852` lacks return validation. `999–1010` skips inferred-width literal overflow. `1054–1089` lacks binary operand compatibility checks. |
| **R3-3** | **PARTIAL** | `opt.rs:86–115,244–247` correctly invalidates copy dependencies and preserves `SliceLen`. `verify/lib.rs:909–916,1025–1045` genuinely checks live Lean. M45 at `826–850` fails to exercise its intended dependency. Witness generation at `21–35,100–110` permits positional argument mismatch. |
| **R3-4** | **PARTIAL** | `lower_x86.rs:19–23,1476–1495,1739–1840`, `asm_x86.rs:523–527`, `elf64.rs:15–19,113–135,175–185` implement the requested scratch exclusions, store checks, overflow checks and ELF relocations. Physical alignment remains unjustified at `lower_x86.rs:1752,1766–1783` versus `prover.rs:1530`. |
| **R3-5** | **PARTIAL** | `lower_x86.rs:986–989,1181–1194,1273–1284,2121,2753–2758`, `asm_x86.rs:566–570`, `main.rs:106–107` confirm width, masking, scalar FMA and cache changes. `1367–1377` disagrees with reference casts. `1595–1645,1691–1727` misses SIMD width checks. `2418–2435` contracts strict FP operations. |
| **R3-6** | **PARTIAL** | `kernel.rs:65–79,102–130,728–766` seeds primitives and rejects disconnected negative cycles through Floyd–Warshall. `LeanEquivSuperset.lean:815,1041–1047,1095–1108,1136–1141,1453–1466` genuinely derives substitution and closed-term subject reduction without `hsub`. DBM proposition identity remains unsound at `kernel.rs:143–149,554–559`. `EnvWF` remains insufficient at Lean `779–781`. |
| **R3-7** | **PARTIAL** | `StateMachines.lean:169–179,259,315–375,594–606,975–993` closes the listed CFG, arena, lease and individual DBM counterexamples. `571–578` permits unbounded allocation. `881–885` does not execute the decision procedure at `1041–1067`. |
| **R3-8** | **PARTIAL** | `check_coverage.py:118–140,179–213` implements strict Booleans and kernel-checked manifest correspondence. `TypedCoverage.lean:1087–1089,1111–1120,1228–1230` fixes D03/D09. X12/X14 semantics remain incorrect at `2204–2213,2251–2254`. Master selection remains replaceable at Python `164,216–220,277–280`. |
| **R3-9** | **CLOSED** | `MirTV.lean:284–324,431–454,475–505,632–639` implements actual trap semantics, guarded substitution, an observable rewrite witness and arbitrary-length refinement for the specified OptSSA subset. Whole-program Rust correspondence remains outside this theorem. |
| **R3-10** | **PARTIAL** | `X86Refinement.lean:364–407,455–472,521–530` genuinely models byte-stack operations and RBX sensitivity. `PipelineRefinement.lean:492–520` genuinely composes three instantiated refinements. Its target at `248–275` is a separate six-instruction abstraction. Coverage at `560–571` bypasses execution entirely. |
| **R3-11** | **PARTIAL** | `AntiCartesian.lean:89–102,134–178` proves the requested conditional uniqueness and disjointness properties. `40–45,70–81` erases field names during flattening. Arbitrary paths and incorrect padded allocation sizes remain admissible. |

## 2. Remaining P0 compiler and kernel defects

### F01 — P0 · Wrapping induction invalidates strict arithmetic proofs

`mir.rs:786–803`  
`prover.rs:830–846,901–917,941–972`  
`opt.rs:244–247`

Counterexample:

```rust
for i in 18446744073709551614u64..18446744073709551615u64 step 2 {
    let dead: u64 = 10u64 / i;
}
```

The prover installs `[MAX−1, MAX−1]` on every body entry.

The actual induction sequence starts at `MAX−1`, wraps to `0`, and re-enters because `0 < MAX`.

Lean confirmed the arithmetic:

```lean
example : (18446744073709551614#64 + 2#64) = 0#64 := by decide
```

The divisor is incorrectly certified nonzero. DCE can subsequently remove the trapping division.

**Required fix:** Establish nonwrapping progress before installing the lower bound and congruence. Exit using remaining-distance checks before the latch addition. Reject or dynamically guard nonliteral zero steps.

### F02 — P0 · Transitive arena reset escapes invalidation

`prover.rs:466–480,1271–1286,1410–1422,1523–1530`

```rust
fn reset1(a: inout Arena) -> void effect(pure) {
    a.reset();
}

fn reset2(a: inout Arena) -> void effect(pure) {
    reset1(a);
}

fn bad(a: inout Arena) -> u32 effect(pure) {
    let s = a.alloc_slice::<u32>(1);
    reset2(a);
    return s[0];
}
```

`fn_resets` examines direct `ArenaReset` instructions matching the original parameter VReg. `reset2` receives an empty reset summary.

The caller retains the original handle and length proof.

**Required fix:** Compute transitive may-reset effects through call arguments and arena aliases to a fixed point. Apply identical summaries in both analysis passes. Reject unknown reset effects on live leased regions.

Additionally, `prover.rs:1318–1357` places all `ensures` checks inside `Return(Some(rv))`. A void function with `ensures(false)` bypasses them.

### F03 — P0 · Mixed-width division breaks prover/reference agreement

`mir.rs:992–1010,1054–1089`  
`prover.rs:941–972,1460–1470`  
`ref_eval.rs:480–491`

```rust
return 10u8 / 256u64;
```

| Component | Interpretation |
|---|---|
| MIR | U8 division with U64 RHS |
| Prover | RHS interval `[256,256]`, nonzero |
| Reference evaluator | `256 & 255 = 0`, division trap |

A second counterexample is `let d: u8 = 256;`. Literal overflow is checked only when `suffix.is_some()`.

`opt.rs:99–104,166–176` additionally treats raw `256` as a power-of-two divisor. For `x / d`, the rewrite becomes `x >> 8`, whose U8 shift count is zero.

**Required fix:** Validate both operand types before MIR emission, validate the resolved literal width regardless of suffix, and normalize constants before every algebraic rewrite.

### F04 — P0 · Invalid return type can produce an unwritten native return value

`mir.rs:630–636,850–852`  
`lower_x86.rs:195–197,1056–1062,1117–1129`

```rust
fn bad() -> f64 effect(pure) {
    return 1u64;
}
```

The integer constant can be marked inline-only, so its stack slot is never initialized. The floating-point return path nevertheless loads that slot into `xmm0`.

Nonvoid fallthrough also becomes `Return(None)`.

**Required fix:** Check every reachable return against `f.ret_ty` and reject reachable nonvoid fallthrough before backend lowering.

### F05 — P0 · Native FP semantics still diverge

`lower_x86.rs:1367–1377,1406–1410,2418–2435`  
`ref_eval.rs:443–448,531–538`

| Input | Reference | Native |
|---|---:|---:|
| `NaN : f64 → i64` | `0` | `INT64_MIN` under masked invalid exceptions |
| I32 bits `0xffffffff → f64` | `4294967295.0` | `-1.0` |
| `(1+2⁻²³)*(1−2⁻²³)−1` in F32 | `0.0` | Fused `−2⁻⁴⁶` |

The rounding difference was independently reproduced numerically.

The vectorizer performs FMA contraction based solely on single-use multiplicity. `f.fast_math` is never consulted.

**Required fix:** Define and implement identical exceptional cast semantics, sign-extend I32 in the reference evaluator, and require explicit contraction permission before converting separate multiply/add instructions into FMA.

### F06 — P0 · SIMD width and ABI validation remains incomplete

`lower_x86.rs:698–724,1595–1645,1691–1727,1846–1870,1891–1894`

Concrete unsupported inputs currently reach native emission:

- AVX-512 `HSum` with eight F32 lanes reads sixteen lanes.
- AVX2 `SimdBin` with sixteen F32 lanes processes eight.
- `SimdSelect` ignores its declared lane shape.
- SIMD parameters and results fall through single-GPR ABI handling.

`lower_x86.rs:2327–2331,2377–2386` also accepts a loop based on branch topology without checking the actual header condition. A MIR header comparing `iv < other` alongside a hint declaring `end` is specialized using `end`.

**Required fix:** Validate every SIMD instruction and signature against the target, reject unsupported vector ABI crossings, and verify header comparison identity, operand identity and recurrence before specialization.

### F07 — P0 · Arena physical alignment is assumed

`prover.rs:397–404,1136–1140,1523–1530`  
`lower_x86.rs:1548–1550,1749–1773`  
`asm_x86.rs:641–647`

Take `arena.base = 0x1004`, `cursor = 0`, `cap = 4096`.

All allocation arithmetic checks pass. The returned pointer remains `0x1004`. The prover records `Aligned64`, permitting aligned AVX-512 loads.

The offset is aligned. The physical pointer is misaligned.

**Required fix:** Enforce and verify the arena base-alignment precondition, or align the checked physical address and derive the resulting cursor from it. Otherwise emit unaligned memory operations.

### F08 — P0 · DBM proof type erases the proposition being certified

`kernel.rs:121–130,143–149,554–559`  
`batch.rs:138–146`  
`raisin_tt/src/lib.rs:51–57`

The registered type is:

```text
DbmEntails : Nat → Nat → Prop
```

These distinct obligations receive exactly the same proposition:

```text
H = [(0,1,0)] ⊢ x₀ − x₁ ≤  0
H = [(0,1,0)] ⊢ x₀ − x₁ ≤ −1
```

A valid proof of the first has the declared target of the second. Both the hypothesis graph and requested bound disappear from `mk_dbm_goal_prop`.

The individual invalid-proof test succeeds because it constructs the invalid proof directly. It never attempts substitution of a valid proof for a different obligation.

**Required fix:** Reify the complete judgment `DbmEntails H a b c` in the proposition. Derive the proof's type from its exact payload and compare it against the independently constructed requested judgment.

### F09 — P0 · Translation witness can certify different argument semantics

`verify/lib.rs:21–35,100–110`

```text
pre(x, y)  = x
post(y, x) = x
```

Both translations generate `v_x`. The emitted theorem is reflexive.

With positional arguments `(1,2)`, the functions return `1` and `2`, respectively.

**Required fix:** Require identical ordered signatures and bind symbolic inputs by parameter position. Reject missing, reordered, incompatible or duplicated bindings.

M45 is independently inadequate. At `verify/lib.rs:835–837`, `t2 ← t1` becomes `t2 ← t0` through `opt.rs:73–75` before the redefinition of `t1`. Change the redefinition to `dst: 0` to exercise the actual dependent-copy invalidation.

## 3. Lean and coverage counterexamples

### F10 — P0 · DBM coverage executes the wrong decision procedure

**Confirmed by Lean 4.29.**

`StateMachines.lean:866–885,1041–1067`  
`TypedCoverage.lean:1030–1031,1116–1122,1174–1180`

```lean
def badDbm : DbmState := ⟨[⟨0,0,-1⟩], false, 0⟩

example : dbmMachine.Init badDbm := fun _ => rfl

example :
    (dbmMachine.run badDbm (.query 0 0 0)).2 = .okEntailed ∧
    dbmDecideQuery badDbm.edges 0 0 0 = .inconsistent := by
  decide
```

A second probe produced:

| Graph and query | Covered machine | `dbmDecideQuery` |
|---|---|---|
| `[(0,1,3),(1,2,4)]`, query `(0,2,7)` | `errNotEntailedOrInconsistent` | `entailed` |

`DbmInv` permits every inconsistent graph because its antecedent is false. Queries consume the manually maintained flag and direct edge lookup.

D03 and D09 are genuinely strengthened. They do not establish correctness of the query machine.

**Required fix:** Execute `dbmDecideQuery` inside the covered query transition and prove semantic entailment, inconsistency and overflow behavior for arbitrary graphs.

### F11 — P0 · X12 and X14 classify false semantic claims as success

**Confirmed by Lean 4.29.**

`TypedCoverage.lean:2155–2157,2204–2213,2251–2254,2303–2306,2416–2427`

| Cell | Concrete execution | Actual classifier |
|---|---|---|
| X12 | `vminps(1.0, 2.0)` returns first operand `0x3f800000` | `vminpsNanOk` |
| X14 | `call → mov rbx,123 → ret`, original RBX `UINT64_MAX` | `callRetAbiOk` |

Both executions start from admissible machine states.

The X12 predicate requires only successful `vminpsReg`. The X14 predicate requires only a successful return and mapped stack memory.

The valid existential witnesses at `2416–2427` cannot establish these stronger universal properties. The machine invariant is `X86MemPermWF`.

**Required fix:** X12 must constrain actual operand bits and resulting lane bits. X14 must compare return state against the saved call-entry register file, stack pointer, return PC and alignment obligations.

### F12 — P0 · X86 finite-width memory and flag semantics remain incomplete

**Confirmed by Lean evaluation.**

`X86Refinement.lean:255–260,312–323,350–359,427–429`

With all permissions enabled and base `UINT64_MAX`, masked store produces:

```text
write 18446744073709551615 4
write 18446744073709551619 4
```

The second address exceeds the entire 64-bit address space.

`addRR(UINT64_MAX, UINT64_MAX)` also leaves `cf = false`.

The inactive-store theorem proves exclusion from the generated event list. It does not establish preservation of each inactive memory byte in the successor state.

**Required fix:** Check address formation and final accessed byte against the physical width, prove inactive-byte memory equality, and derive arithmetic flags from the actual finite-width operands and result.

### F13 — P0 · TTKernel accepts ill-formed declarations

**Confirmed by Lean evaluation.**

`LeanEquivSuperset.lean:779–781,1156–1162`  
`TypedCoverage.lean:1497–1502,1538–1554,1579–1580`

Starting from an empty environment:

```lean
.extendDecl "bad" ⟨.natLit 42, none, false⟩
```

Result:

```text
okDeclExtended
```

The machine admits a declaration whose declared type is the numeral `42`.

Likewise:

```lean
.cacheBeta (.sort 1) (.bvar 0) (.natLit 7)
```

returns `okCacheAdded` despite the ill-typed application.

The derived substitution and subject-reduction proofs remain valid for their actual hypotheses. Those hypotheses do not establish validity of every admitted kernel declaration.

**Required fix:** Require `∃ u, RaisinHasType env [] d.ty (.sort u)` for every declaration. Require well-typed cache inputs and type-preserving outputs if cache coverage claims typed kernel execution.

### F14 — P0 · Pipeline coverage proves an echo operation

`PipelineRefinement.lean:145–159,248–275,492–509,536–571`  
`TypedCoverage.lean:2527–2546,2563–2571`

Lean accepts:

```lean
example (v : BitVec 64) :
    (pipeStepFn ⟨3,v,true,false,true⟩ .execVerified).2 =
      .okVerifiedMatch v := by rfl
```

No MIR program, allocation, spilled value, native instruction or execution trace participates.

`errUnmatchedTrap` has no producing branch. Its impossibility follows directly from the constructor implementation.

The separate `concrete_pipeline_e2e_soundness` theorem is substantive for its six-instruction language. It uses globally injective allocation, word-indexed memory and a Boolean `calleeOk`. Its target is `CX86State`, separate from the byte-addressed `X86CfgState`.

`X86Refinement.lean:556–569` still assumes the local simulation and concludes only existence of a related MIR state.

**Required fix:** Define verified execution using the actual instantiated refinement relations and matching observations. The spill-corruption counterexample must invalidate the covered verified-execution cell itself.

### F15 — P0 · Coverage oracle permits master theorem substitution

**Confirmed through an in-memory manifest mutation.**

`verify/check_coverage.py:164,216–220,255–280`

```python
data["oracle_theorem"] = "Nat.add_comm"
```

The generated oracle still passes all **192** axiom audits.

The checker counts successful audits and accepts a manifest-selected master theorem without enforcing its expected type or identity.

The per-cell proofs remain checked. This bypass specifically defeats mandatory master-theorem selection.

**Required fix:** Fix the canonical fully qualified master theorem name, kernel-check its complete expected proposition, and require exact equality between expected and observed audited theorem names.

## 4. Additional confirmed proof gaps

| Finding | Exact counterexample |
|---|---|
| **P1 · ProvLease overflow** | `StateMachines.lean:571–578`. Lean evaluation of `.allocOwned (2^63) 8` produces `nextBase = 73786976294838206464`, exceeding U64. |
| **P1 · CFG event misclassification** | `TypedCoverage.lean:167–183`. A nontrapped, overflowing `branchJoin` is classified as `addConstOverflowErr`. |
| **P1 · TT folding circularity** | `TypedCoverage.lean:1574–1577,1747–1756`. Both implementation and correctness predicate invoke the same `evalBvOp`. An incorrect evaluator can satisfy both. |
| **P1 · Table layout correspondence** | `AntiCartesian.lean:40–45,70–102`. Lean accepted a single-U8 layout with empty `fieldPath`, `rowCap=1`, `byteOffset=0`, `totalBytes=1`. `ref_eval.rs:327–333` allocates 64 padded bytes. |
| **P1 · Cross-machine theorem scope** | `TypedCoverage.lean:2662–2682`. The master theorem conjoins eight independent coverage families and classifier equivalences. It establishes no transfer of invariants across machine boundaries. |

## Final judgment

**REJECT.**

The 135 typed obligations and 192 allowed-axiom audits are genuine. Their semantic scope remains insufficient for the claimed compiler verification.

The wrapping-IV proof, transitive reset omission, mixed-width division, DBM proposition collision, positional translation witness, strict FP contraction and confirmed Lean classifier counterexamples independently block approval.