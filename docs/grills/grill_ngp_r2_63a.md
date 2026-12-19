# Turn 2 verdict — **REJECT**

Round 2 contains genuine fixes. The strongest are the arithmetic guards, explicit SIMD bounds checks, declaration-redefinition rejection, and typed Lean obligations.

**The compiler still accepts unsound proofs, the backend still silently miscompiles valid operations, and the Lean coverage percentage does not establish implementation coverage.** I also mechanically proved a new counterexample to the intended RaisinTT subject-reduction guarantee.

## Verification results

| Read-only probe | Result |
|---|---|
| Lean 4.29 checking all eight specification files | PASS |
| Existing Rust test executables | 19/19 PASS |
| Mutation suite | 48/48 PASS |
| Same mutation suite with Lean unavailable | **48/48 PASS — false positive** |
| Typed coverage inventory | 122 unique obligations, 84 reachable, 38 unreachable |
| In-memory corruption of coverage metadata | **Generated identical Lean** |
| In-memory reduction to one coverage row | **Generated oracle still typechecked** |
| New Lean subject-reduction counterexample | **PROVED** |
| New Lean machine counterexamples | **REPRODUCED** |

No repository files were modified. I used existing Rust test binaries and Lean stdin probes against available build artifacts. I did not perform a fresh Cargo build, execute generated x86 binaries, or run the write-producing coverage script directly. Native miscompilations below are established by source inspection unless explicitly identified as executed probes.

### File abbreviations

All line numbers refer to the current checkout.

| Abbreviation | File |
|---|---|
| P | `platform/raisin_prove_opt/src/prover.rs` |
| O | `platform/raisin_prove_opt/src/opt.rs` |
| M | `platform/raisin_core/src/mir.rs` |
| R | `platform/raisin_core/src/ref_eval.rs` |
| K | `platform/raisin_tt/src/kernel.rs` |
| X | `targets/x86_backend/raisin_x86/src/lower_x86.rs` |
| B | `targets/x86_backend/raisin_x86/src/asm_x86.rs` |
| V | `targets/formal_verify/raisin_verify/src/lib.rs` |
| A | `formal/Specs/AntiCartesian.lean` |
| L | `formal/Specs/LeanEquivSuperset.lean` |
| S | `formal/Specs/StateMachines.lean` |
| TV | `formal/Specs/MirTV.lean` |
| Z | `formal/Specs/X86Refinement.lean` |
| Q | `formal/Specs/PipelineRefinement.lean` |
| T | `formal/Specs/TypedCoverage.lean` |

## 1. Rust prover, core and kernel — F01–F14

| Finding | Grade | Evidence and remaining defect |
|---|---|---|
| F01 | **BROKEN · P0** | P:186–201,232–257,778–841,1215–1217. The old iteration cutoff is gone. Reset epochs still increase indefinitely around backedges. Neither widening operation stabilizes them. |
| F01.a | **PARTIAL · P0** | P:126–136,562–584,740–769,812–815,1303–1317. Ordinary stale `nonzero` is killed. Global `cmp_defs` remains unversioned. Copy/arithmetic transfer can also reinstall constraints referencing the overwritten destination's previous value. |
| F01.b | **PARTIAL · P0** | P:368–385,787–797,848–857. Exact-start congruence fixed. The loop body still receives an unconditional `iv ≤ 2^48`. M:723–769 preserves dynamic steps but permits zero progress and wrapping latches. |
| F02 | **BROKEN · P0** | P:224–227,921–950,1147–1192,1319–1348. Lease joins truncate stacks. Reset checks the arena VReg rather than all leased descendants. Missing stale-handle checks on length, calls, returns and disjointness. Missing callee reset summaries. |
| F03 | **PARTIAL · P0** | P:1111–1146, M:604–623. Direct duplicate roots are rejected. Every parameter receives an independent `Owned`/`NoAlias` identity without establishing that guarantee at all callers. |
| F04 | **FIXED** | P:16–18,67–85. Four checked corners and safe extreme-value handling. |
| F05 | **BROKEN · P0** | P:599–602,631–634,663–666,868–914,1272–1284. Scalar parameter bounds and signed division guard fixed. Checked-mode overflow still propagates a mathematical result outside the machine type. Unsigned literals remain unnormalized. |
| F05.a | **FIXED** | P:49–64,575–665. Explicit wrapping operations normalize exact values or conservatively widen. |
| F05.b | **BROKEN · P0** | P:435–446,736–738,1085–1192,1357–1410. Preconditions are assumed inside callees. No corresponding caller discharge or return-postcondition verification. M:658–680 silently substitutes `true` or `0` for unsupported expressions. |
| F06 | **PARTIAL · P0** | P:138–145,262–347. Bellman–Ford detects source-reachable negative cycles only. K:676–707 treats inconsistent hypotheses as successful entailment. Interval fallback produces an edge absent from the input DBM. |
| F07 | **PARTIAL · P1** | M:461–489,1102–1141. Invalid primitive elements and incorrect value-argument counts are diagnosed. `.first()` still accepts extra generic arguments. Length expressions receive hints without an actual type-equality check. |
| F08 | **PARTIAL · P0** | M:687–692,982–985,1193–1210,1265–1304. Call arity diagnosed. Argument types, mutable capabilities, SIMD element agreement and assignment compatibility remain unchecked. |
| F09 | **FIXED** | K:77–83,310–321,449–460,509–518. Kernel typing rejects unsupported widths. Raw public helpers at K:653–670 still need a validated-width API. |
| F10 | **FIXED** | K:291–308. Overflowing Nat addition/multiplication remains symbolic. Truncated Nat subtraction is correct. |
| F11 | **PARTIAL · P0** | K:65–72,526–544. Successful `check_decl` invalidates WHNF. Public mutable `env`, `terms` and `env_gen` bypass that invariant. |
| F11.a | **PARTIAL · P0** | K:65–99,526–544. Duplicate declarations rejected through `check_decl`. `Arena::default()` still creates an unseeded environment and direct public mutation permits replacement. |
| F12 | **FIXED** | K:425–438. Let annotation is checked against a sort. |
| F13 | **PARTIAL · P1** | R:84–114,163–165,296–360. Stale length/call/return checks fixed. An unknown buffer ID passes `check_buf_live`. Disjointness ignores generations and leases are no-ops. |
| F14 | **PARTIAL · P1** | R:201–256,278–283,506 onward. Store validation improved. Select indexes unequal vectors unchecked, binary `zip` can truncate, and load retains a raw fallback for unsupported elements. |

### P0 counterexamples

**F01 — the purported post-fixpoint need never converge.**

```text
entry → header
header → reset_block | exit
reset_block:
    ArenaReset(a)
    goto header
```

The header epoch evolves as `0 → 1 → 2 → 3 → …`.

`widen_to_top` calls `meet`, which takes the maximum epoch, and leaves that maximum intact. `visit_count` at P:778,838 is `u32`, so the analysis can eventually overflow its iteration counter before the abstract epoch stabilizes.

**F01.a — stale comparison guard.**

```text
c = x != 0
x = 0
branch c then bb1 else bb2
bb1:
    y = 10 / x
```

P:812–815 refines using the original operand identity. P:539–545 can restore `nonzero(x)` despite the intervening assignment.

A second defect is P:1303–1317. Given `src - dst ≤ -1`, executing `dst := src` can reinstall `dst - dst ≤ -1` from the pre-assignment snapshot.

**F01.b — fabricated loop bound.**

```text
for i in 281474976710657..281474976710658
```

The actual first induction value is `2^48 + 1`. P:790,851 replace its interval with `[0,2^48]`. Consequently, adding `u64::MAX - 2^48` can be certified as fitting even though the actual addition overflows.

**F05/F42 — trapping division can disappear.**

```rust
let d: u8 = 255u8 + 1u8;
let _dead: u8 = 10u8 / d;
return 7u8;
```

For checked-mode MIR:

- P:599–602 records `[256,256]`.
- P:885–913 considers the divisor nonzero.
- R:444–451 computes `d = 0` and traps.
- O:245–247 permits removal of the dead division carrying that erroneous proof.

The explicit `+%` regression is fixed. Ordinary `+` still exposes the same class of unsoundness.

**F05.b — unchecked precondition propagation.**

```text
callee(s, i) requires(i < s.len) = s[i]
caller(s) = callee(s, s.len)
```

The callee can obtain `StaticProven` from P:736–738,1371–1375. Its caller performs no equivalent discharge at P:1085–1192. The native load can consequently omit the bounds check.

**F06 — disconnected negative cycle.**

```text
edges = [(2,3,-1), (3,2,-1)]
query = (0,0,0)
```

P:293 initializes only `dist[src]`. The disconnected cycle never enters P:310–318. P:319–320 returns `Entailed([])`.

M43 at V:705 onward covers a cycle containing the query source. It misses this case.

**F08 — element-count proof becomes a byte-count miscompilation.**

```text
s : Slice<u8>
s.len = 16
v : v16f32 = simd::load(s, 0)
```

M:1196–1200 accepts the hinted vector element type. P:1029 checks 16 elements. X:1397–1421 emits a 64-byte load. The reference evaluator's byte check at R:211–213 rejects the same access.

This is a direct disagreement between proof, interpreter and backend.

## 2. Native backend — F15–F25

| Finding | Grade | Evidence and remaining defect |
|---|---|---|
| F15 | **PARTIAL · P0** | X:1342–1378,1391–1461. Explicit SIMD guards improved correctly. Scalar `Store` still allows `Unproven` and silently omits `RuntimeChecked` when `len_slot` is absent. |
| F15.a | **PARTIAL · P0** | X:2055–2063,2342–2354,2417–2423. Remainder arithmetic fixed. Specialized loops can load an uninitialized literal end bound from a stack slot. |
| F16 | **FIXED** | X:1397–1424,1433–1459, B:603–619,633–648,757–773. Parameterized SIB scale is correct for supported element widths. F08 remains independently blocking. |
| F17 | **PARTIAL · P0** | X:1141–1144,1380–1390,1462–1541. `SimdBin` dispatch improved. Copy always emits ZMM, FMA/sqrt always use packed F32, and several paths treat Scalar as AVX2. M:1022 still translates unsupported SIMD operators to addition. |
| F17.a | **PARTIAL · P0** | X:2046–2047,2144–2145,2156–2194,2509–2514. Eight-column and single-use checks fixed. FMA contraction ignores strict FP mode and CPU feature availability. Loop recognizers skip arbitrary `Binary` instructions with `lhs == iv`. |
| F18 | **PARTIAL · P1** | X:1542–1577. AVX2 select explicitly rejected. Reductions do not check lane count. B:859–912 reduction order disagrees with R:268–275. |
| F19 | **PARTIAL · P1** | X:1724–1725. Unsupported local arena and table operations now fail explicitly. Native semantics remain unimplemented. |
| F20 | **BROKEN · P0** | X:1590–1620. Length scaling overflows before the checked addition. Line 1602 is a comment with no corresponding check. Base-address addition is unchecked. |
| F21 | **BROKEN · P0** | X:34–39,73–74,1697–1704, B:70–77,516–520. External relocation information is discarded. External calls remain unresolved in emitted bytes. |
| F22 | **PARTIAL · P0** | X:679–720,1052–1069,1667–1695. Excess scalar call arguments rejected and incoming ninth FP argument fixed. Aggregate register exhaustion and SIMD argument/return classification remain incorrect or unsupported. |
| F23 | **FIXED — retracted** | X:137,669–677. Ordinary SysV stack alignment is correct. Entry `%rsp mod 16 = 8`, then `push rbp` and a multiple-of-64 frame produce the required pre-call alignment. |
| F24 | **FIXED** | X:1184–1224, B:359–368,509–514. Scalar F32/F64 comparison and unordered predicate handling corrected. |
| F24.a | **PARTIAL · P0** | X:1306–1308 fixed ordinary comparison. X:976–984 still emits 64-bit register comparison for fused 32-bit branches. X:1811–1813,1941 always compares 32 bits in CMOV chains. |
| F25 | **PARTIAL · P0** | X:1627–1665. Half-open overlap test improved. Multiplication overflow, missing-length pointer-only fallback, table descriptors and scratch-register conflicts remain. |

### P0 backend counterexamples

**F15.a — literal loop bounds disappear before native execution.**

X:192–194 identifies unnamed single-definition constants as inline immediates. X:1117–1118 consequently skips their stack stores.

The specialized-loop emitter then performs:

```rust
asm.mov_load64(Reg::Rsi, Reg::Rbp,
               layout.slot_off[info.end as usize]);
```

X:2059,2070,2329.

For a recognized vector or CRC loop with a literal upper bound, this reads a slot that may never have been initialized. `FnLayout::read_gpr` at X:560–568 already implements the necessary immediate materialization.

**F20 — capacity check bypass through scaling overflow.**

```text
cursor = 0
cap = 64
len = 2^62
elem = F32
```

X:1604 computes `(2^62 << 2) mod 2^64 = 0`. X:1607 adds zero and clears the relevant carry. The capacity comparison succeeds. The returned slice retains the enormous length.

The reference evaluator rejects the multiplication at R:298.

**F21 — external calls still fall through incorrectly.**

B:516–520 emits:

```text
E8 00 00 00 00
```

That instruction pushes the next instruction address and transfers control to the next instruction. `reloc_calls` is stored inside `X86Asm`, yet X:74 constructs `CompiledModule` without it.

`targets/x86_backend/raisin_x86/src/elf64.rs:14–36,76–95` emits neither external resolution nor `.rela.text`.

The external function is never invoked.

**F24.a — fused signed comparison.**

```text
lhs = i32(-1) represented as 0x00000000FFFFFFFF
rhs = i32(0)
```

A 32-bit signed comparison gives `lhs < rhs`. X:983's 64-bit comparison gives the opposite when operands are zero-extended.

For CMOV, `u64(0x1_0000_0001) == 1` can incorrectly evaluate true at X:1941.

**F25 — scratch register allocation conflicts.**

X:19–21,506–524 make R8, R9 and R11 allocatable in leaf functions. X:1609 and X:1631–1634 overwrite these registers unconditionally.

This can destroy a live VReg or overwrite the second disjointness operand before it is read.

### Additional silent miscompilations

**P0 — casts.** X:1323–1333 versus R:482–491.

`F32 → F64` falls through without conversion. `I32 → I64` falls through without sign extension. Several unsupported conversions preserve raw bits.

**P0 — U8 unary operations.** X:1163–1170 versus R:396–402.

`~0u8` produces an unmasked native all-ones register. The interpreter returns `255`. Subsequent comparison, division or widening can observe the difference.

**P0 — inconsistent shift semantics.**

| `1u8 << 8` | Result |
|---|---:|
| O:270–286 constant fold | 1 |
| R:444–465 reference execution | 0 |
| X:1250–1258 immediate shift | 0 |
| X:1296–1300 register shift | 1 |

**P1 — floating reduction order.** For AVX2 F32 lanes:

```text
[1e20, -1e20, 0, 0, 1, 0, 0, 0]
```

R:270's sequential sum gives `1`. B:906–911 first adds corresponding halves, losing the `1`, and gives `0`.

**P1 — stale compiled artifact reuse.** `targets/x86_backend/raisin_x86/src/main.rs:105–116` keys the cache using source, optimization level, CPU and object mode. Compiler semantics, prover version and ABI version are absent. A previous compiler's incorrect output can bypass the repaired prover entirely.

---

## 3. Lean specifications — F26–F44

| Finding | Grade | Evidence and remaining defect |
|---|---|---|
| F26 | **PARTIAL · P0** | TV:231–256 closes trapping multiplication-by-zero. TV:277–310 permits proof booleans to override actual division and storage semantics. No complete CFG, loop or call execution. |
| F27 | **BROKEN · P0** | L:77–95,276–319,334–439. Constructor correspondence improved. Typing equivalence compares two locally defined typing relations. No full conversion/DefEq correctness or typing rules for both proof-oracle constructors. |
| F27.a | **FIXED** | K:370–372,625–634, L:41–51,473–475. Universe increment checked and nested shift counts normalized. |
| F28 | **BROKEN · P0** | L:503–521,554–559. β exists, but substitution preservation is assumed. Current `EnvWF` admits a mechanically proved subject-reduction counterexample. |
| F29 | **PARTIAL · P1** | A:43–77 versus M:395–435. Column index and primitive order exist. Field paths, physical offsets, element widths, allocation sizes and address non-overlap are absent. |
| F30 | **PARTIAL · P1** | S:291–331. Original forged-handle and raw-cursor counterexamples fixed. `ArenaWF` accepts overlapping initial handles and lacks arena identity. |
| F31 | **PARTIAL · P0** | S:516–564. Dynamic ownership improved. Lease state does not constrain rebind, allocation identity or reset of a backing arena. |
| F32 | **PARTIAL · P1** | P:1085–1110 rejects unknown callees. A:208–232 proves graph transitivity under an assumed edge-safety hypothesis. No derivation from accepted Rust MIR. |
| F33 | **PARTIAL · P1** | Z:188–199,247–255. Alignment gate exists. No proof connecting actual effective addresses, allocated byte ranges and emitted encodings. |
| F34 | **PARTIAL · P1** | Z:200–209,226–245. Masked read events are meaningful. Address arithmetic uses unbounded `Nat`, with no complete object-bound, address-wrap or masked-store model. |
| F35 | **PARTIAL · P1** | Z:63–103. Correct isolated second-operand NaN/zero result. `vminps` is absent from the executable instruction machine and typed cell universe. |
| F36 | **PARTIAL · P0** | V:11–64,69–86,825–856. The repaired tactic works for the example. Witness generation remains single-block BV32 and translates signed right shift incorrectly. M48 passes without Lean. |
| F37 | **PARTIAL · P0** | Q:65–115. Generic finite-trace refinement composition is valid. The actual compiler's three boundary refinements are inputs to the theorem. |
| F38 | **BROKEN · P0** | T:40–68,1496–1506, `verify/check_coverage.py:29–103,121–146`. Typed proof references work. Semantic cell correspondence and manifest completeness remain unverified. |
| F39 | **PARTIAL · P1** | S:375–395,423–436. Genuine arbitrary-trace generation monotonicity and reset exclusion. Missing stronger pairwise state invariant and cross-arena ownership. |
| F40 | **PARTIAL · P0** | S:717–755. Genuine binary inout disjointness from empty initial state. Missing nested lease safety under rebind, aliases, subslices and arbitrary-arity calls. |
| F41 | **PARTIAL · P0** | S:804–824,896–904. Local strict relaxation preserves satisfiability. No verified closure algorithm, convergence criterion or complete negative-cycle detection. |
| F42 | **PARTIAL · P0** | O:86–96,228–247, TV:334–386,484–504. Copy invalidation improved. DCE still trusts unsound proof flags and removes potentially trapping `SliceLen`. Lean successful copy propagation is an identity transition. |
| F43 | **BROKEN · P0** | Z:210–222,261–303. RET restores registers by definition. The CFG theorem assumes instruction simulation and discards the constructed MIR step evidence. |
| F44 | **BROKEN · P0** | Q:156–196, T:1386–1407,1461–1469. Pipeline coverage advances a stage counter and echoes a stored value. It never executes the four compiler representations. |

## 4. Mechanically proved Lean counterexamples

### F28 — subject reduction genuinely fails under `EnvWF`

I proved the following statement using Lean 4.29.

```lean
theorem sr_counterexample :
    ∃ E t t' A,
      EnvWF E ∧
      RaisinHasType E [] t A ∧
      TT1Step E t t' ∧
      ¬ RaisinHasType E [] t' A
```

The proof uses only `propext` and `Quot.sound`.

The counterexample environment is:

```lean
def badEnv : DeclEnv :=
  fun _ => some ⟨.bvar 0, none, false⟩
```

L:503–504 checks declaration bodies only when a value exists. Therefore `EnvWF badEnv` holds.

Choose:

```lean
t  := .app (.lam (.sort 1) (.const "c")) (.sort 0)
t' := .const "c"
A  := .sort 0
```

The application receives type `.sort 0` through substitution into `.bvar 0`. β reduces it to `c`, whose declared type remains `.bvar 0`.

I also proved:

```lean
theorem hNoSub : ¬ SubstPreserves badEnv
```

This explains precisely why L:513–521 requires `hsub`. The existing conditional theorem remains logically valid. Its missing premise is false under the current environment invariant.

### F11/F28 — cache soundness admits non-WHNF results

Lean accepted this proof:

```lean
example : CacheSound
    ⟨0, badEnv,
      [(.natBin .add (.natLit 1) (.natLit 1),
        .natBin .add (.natLit 1) (.natLit 1))]⟩ := by
  intro p hp
  simp at hp
  subst p
  exact .refl _
```

L:572–573 requires reachability alone. Reflexivity permits caching a reducible term as its own WHNF.

Additionally, `extendDeclChecked` at L:576–582 accepts the invalid declaration `bad : Nat := Sort 0`. I evaluated this directly in Lean.

### F30/F39 — overlapping handles satisfy initialization

Lean accepted:

```lean
example : arenaMachine.Init
    ⟨64, 64, 0, 0,
      [⟨0,4,0,false⟩, ⟨0,8,0,false⟩]⟩ := by
  simp [arenaMachine, ArenaWF, U64_LIMIT]
```

S:322–326 checks each handle independently. T:289–292 uses that predicate as `Init`.

The theorem at S:379–393 correctly proves that a new allocation follows every old allocation. It cannot establish pairwise disjointness of arbitrary initial handles admitted by the coverage machine.

### F26 — proof booleans override executable semantics

With zero-valued registers and `len = 0`, both probes evaluated to `true`:

```lean
#eval (execStmt64 mZero (.assignDiv 0 0 0 true)).isSome
#eval (execStmt64 mZero (.store 0 0 true)).isSome
```

TV:299–306 authorizes division by zero and out-of-bounds storage whenever the supplied Boolean is true.

This prevents the model from detecting precisely the class of erroneous Rust proof annotations exposed by F05.

### F36 — Lean witness mistranslates signed shift

Both statements were kernel-checked:

```lean
example :
    ((0x80000000#32) >>> 1) = 0x40000000#32 := by
  decide

example :
    BitVec.sshiftRight (0x80000000#32) 1 =
      0xc0000000#32 := by
  decide
```

V:52 emits the former expression for both signed and unsigned MIR. R:467 implements the latter for `I32`.

A successfully checked generated witness can therefore prove equivalence of the wrong semantics.

---

## 5. Typed coverage oracle — adversarial audit

**The 122 Lean obligations are real typed theorems. The claimed semantic coverage is overstated.**

T:54–63 implements meaningful existential reachability and conditional invariant preservation. This closes the previous untyped-reference defect.

However, a verified classifier can assign the wrong cell to an execution, and an incomplete machine can make a forbidden outcome impossible by construction.

### Machine-by-machine audit

| Machine | Concrete defect |
|---|---|
| CFGProver | **PARTIAL.** T:122–132 labels a rejected trapped join as `addConstOverflowErr`. S:168–170 accepts `.redef ⟨2^80,2^80⟩`. Both reproduced. C14 tests a meaningful nonzero property, but no VReg dependency, predecessor map or DBM kill exists in `CfgState` at S:129–143. |
| Arena | **PARTIAL.** T:289–292 permits the overlapping initial state above. S:305–308 reports `errLeasedReset` for generation exhaustion even when `leaseDepth = 0`. T:276–279 merges the failures. |
| ProvLease | **BROKEN.** T:437 unconditionally returns `rebindOk`. Rebinding ID 0 in the empty state produced `(errAliasRejected, rebindOk)`. S:539–547 permits rebinding a leased allocation and leasing nonexistent IDs. L06 at T:517–518 explicitly witnesses the latter. |
| DBM | **BROKEN.** D03 does not exercise the overflow branch. D09 substitutes negative-self-edge membership for semantic satisfiability. D10–D12 cover local transition behavior without establishing complete closure. |
| OptSSA | **PARTIAL.** TV:379–385 returns the unchanged state for successful copy propagation. T:855–864 verifies a success label and Boolean redefinition flag. No actual use substitution occurs. |
| TTKernel | **BROKEN.** T:913–944 permits unchecked declaration extensions and caches arbitrary β/ζ results. T:1029–1033 compares the BV evaluator with itself. The forbidden wrong-result cell cannot detect an error shared by execution and classification. |
| X86CFG | **BROKEN.** T:1221–1254 groups CALL and HALT into `aluRegOk`. `callRetAbiOk` tests only that the frame stack was nonempty. Its invariant checks memory permissions. No `vminps` cell exists. |
| Pipeline | **BROKEN.** Q:179–190 never emits `errUnmatchedTrap`. T:1386–1387 consequently excludes an outcome the executor cannot produce. `Init := PipeWF` already permits compiled stage-3 states. |

### DBM D03 — false overflow witness

T:696–707 constructs a state containing weights `3` and `4`, then submits:

```lean
.relaxStrict 0 1 2 MAX_DBM_BOUND 1
```

S:806 checks membership before attempting addition. The supplied edges are absent.

My Lean probe returned:

```text
errNoImprovementOrOverflow
relaxOverflowErr
false
```

The third result is membership of the required first edge.

The classifier at T:643–646 recomputes overflow from the event arguments even though the executor rejected the operation before reaching checked addition.

**D03 witnesses the wrong branch.**

### DBM D09 — mismatched logical proposition

T:647–652 uses:

```lean
if st.edges.contains ⟨a,a,c⟩ && c < 0 then
  .checkNegCycleFlagged
else
  .satNegCycleFlagged
```

Absence of the submitted negative self-edge does not establish that all edges are satisfiable.

The relevant predicate is:

```lean
∃ ρ : Nat → Int, ∀ e ∈ st.edges, e.holds ρ
```

S:900–902 already proves a useful semantic theorem involving a satisfying valuation. The coverage row must reference that property directly.

Two further executed probes:

| State | Query | Result |
|---|---|---|
| `[(0,1,3),(1,2,4)]` before relaxation | `0−2 ≤ 7` | Rejected |
| `[(0,0,-1)]`, `negCycle=false` | `0−0 ≤ 0` | **Accepted** |

The existing machine exposes individual relaxation events. It does not implement the claimed completed DBM decision procedure.

### X86CFG — ABI correctness is built into RET

Z:210–222 stores the entire register function in a ghost frame. RET then restores callee-saved registers from that frame.

Consequently, a callee body that corrupts RBX while preserving the ghost frame still satisfies Z:261–274. Real hardware RET does not restore RBX.

Executed Lean probes:

| Probe | Result |
|---|---|
| CALL with `rsp = 1` and no memory permissions | `okNext` |
| `sub rax, rax` with initially false ZF | ZF remains `false` |
| Raw instruction execution after HALT | `okNext` |

Z:277–279 correctly restricts program-indexed stepping after HALT. T:1250–1254 bypasses that relation by using `x86CfgExecInst` directly.

The coverage invariant cannot detect the stale flags or ABI violation.

### Pipeline — four hops without a compiler

I proved this is an initial coverage state:

```lean
def ps : PipeStepState :=
  ⟨3, 77, true, false, true⟩

example : pipeMachine.Init ps :=
  ⟨by decide, fun _ => ⟨rfl, rfl⟩⟩
```

Evaluating `.execVerified` immediately gives:

```text
okVerifiedMatch 77
```

P07 at T:1461–1464 supplies an actual four-event witness. The machine nevertheless accepts the same success cell without executing any compiler boundary.

Q:101–115 is a valid generic composition result. Q:156–196 contains no relationship to its `LMir`, `LOpt`, `LReg`, `LX86` instances or refinement proofs.

### `check_coverage.py` — completeness bypasses

I evaluated its generation logic in memory without writing the oracle.

| Mutation | Observed result |
|---|---|
| Change C01 machine display name | Identical generated Lean |
| Change C01 `state_class` | Identical generated Lean |
| Change C01 `event_class` | Identical generated Lean |
| Change C01 `guard_outcome` | Identical generated Lean |
| Change Boolean `true` to string `"false"` | Identical generated Lean |
| Retain only C01 | Reduced generated oracle typechecks |

The causes are `verify/check_coverage.py:47–78,92–103,143–146`.

- `bool(row["reachable"])` treats `"false"` as true.
- The semantic classification fields are absent from the generated proposition.
- Expected audit count is derived from the submitted manifest length.
- `#check` of the master theorem does not establish equality between its enumerated universe and manifest rows.

T:1496–1506 proves eight independent exhaustive enumerations. It contains no theorem relating the machines' states or transitions to one another.

**122/122 means the declared constructor obligations typecheck. It establishes neither 100% Rust state-space coverage nor end-to-end refinement.**

---

## 6. Mutation suite — false assurance

### M48 passes with Lean unavailable

I reran the existing mutation test executable with both `HOME` and `PATH` pointing to nonexistent locations.

```text
mutation_kill_48_of_48 ... ok
```

V:825 initializes:

```rust
let mut lean_verified = has_valid_tactic;
```

V:835–854 updates it only when process spawning and waiting succeed. A missing executable leaves the textual tactic check marked successful.

### M45 misses its intended optimization

V:749–766 uses named variables `a` and `b`.

O:110 permits copy-map insertion only when both registers are unnamed. The example therefore does not guarantee execution of the copy-propagation path whose source-kill behavior it claims to test.

### Mutation requirements

A killed mutant must demonstrate execution of the mutated semantic branch and distinguish the mutant's observation from the original. M45 needs unnamed MIR temporaries with an actual propagated use. M48 must require successful Lean execution. D03 needs actual member edges reaching checked addition.

---

## 7. Round 3 — exact technical fixes, prioritized

### R3-1 · P0 — Eliminate incorrect arithmetic and contract proofs

**P:435–446,559–688,710–738,868–914,1085–1192,1272–1284,1357–1410. M:658–680,953–962.**

- Reject out-of-range typed literals before MIR construction.
- For ordinary arithmetic that can overflow, implement the defined runtime trap or use the entire machine-type interval for subsequent analysis when runtime semantics wrap.
- Derive `div_safe` from normalized machine values.
- Substitute actual arguments and length registers into each callee precondition. Require entailment or emit a runtime check.
- Prove every declared postcondition at every return.
- Reject unsupported contract expressions.
- Establish canonical-length and alignment assumptions at exported ABI boundaries.

**Acceptance criterion:** checked `255u8 + 1u8` followed by dead division preserves its trap through O3. Calling a function requiring `i < s.len` with `i = s.len` cannot reach an unchecked load.

### R3-2 · P0 — Make CFG analysis finite and definition-sensitive

**P:126–145,186–257,562–584,740–857,1215–1217,1303–1317. M:723–769.**

Replace numeric abstract reset epochs with a finite per-origin freshness domain. Reset marks affected existing handles stale, and fresh allocation establishes a new live handle fact.

Version comparison operands or invalidate dependent comparison facts whenever their definitions change. Never reinstall snapshot edges that reference the overwritten destination.

Derive IV bounds from actual header predicates, validated recurrences and machine widths. Guard dynamic step zero and prevent wrapping final increments.

Require the final solution to satisfy:

```text
∀ CFG edge b → c,
    transferEdge(b, c, In[b]) ⊑ In[c]
```

**Acceptance criterion:** reset loops reach a finite post-fixpoint, stale guard MIR rejects division, and induction variables above `2^48` retain sound bounds.

### R3-3 · P0 — Enforce actual ownership, lease and MIR typing

**M:604–623,687–692,793–818,1102–1141,1193–1210,1265–1304. P:921–950,1085–1192,1319–1348. R:105–114,201–283,332–350.**

Require compatible actual and formal MIR types, matching element widths, matching lane counts, mutable store capabilities and exact generic arity.

Establish noalias evidence at each call boundary. Track leases over storage roots and regions. Reject incompatible lease stacks at joins. Invalidate relevant disjointness certificates after mutation, rebind and resetting calls.

Validate liveness at every handle use, including metadata reads and returns.

**Acceptance criterion:** reject `Slice<u8> → v16f32`, aliased wrapper forwarding, reset of a leased descendant, stale `SliceLen`, unknown buffer IDs and unequal SIMD operand shapes.

### R3-4 · P0 — Repair native memory operations and relocation

**X:1342–1378,1590–1665,1697–1704,2055–2070,2328–2329. B:70–77,516–520. `elf64.rs:14–36,76–95`.**

Before scaling a length, enforce:

```text
len ≤ UINT64_MAX / elem_bytes
```

Check alignment addition, multiplication, cursor addition, physical base addition and capacity before committing allocation metadata.

Reject every unproven access and checked access lacking required length information. Represent table disjointness over column ranges.

Materialize specialized-loop bounds through `read_gpr`. Model every scratch register as a physical clobber excluded from live allocations.

Carry external relocations through `CompiledModule`. Emit undefined ELF symbols and `R_X86_64_PLT32` relocations with addend `-4`, or reject unresolved external emission. Reject unresolved static executables.

**Acceptance criterion:** `len=2^62, elem=F32` traps, literal-bound specialized loops preserve zero-trip behavior, and a linked external-call fixture invokes the actual symbol.

### R3-5 · P0 — Unify scalar and SIMD lowering semantics

**X:976–984,1141–1144,1163–1170,1250–1308,1323–1333,1380–1577,1811–1813,1941,2046–2047,2144–2194,2509–2514. O:270–286. R:444–491.**

Use one width-aware implementation for ordinary, fused-branch and CMOV comparisons. Mask U8 unary results and all shift counts consistently.

Implement exact cast conversions or reject unsupported pairs. Eliminate fallback operation selection at M:1022.

Validate `(cpu, feature_set, element, lanes, operation)` for every SIMD operation, including copies and reductions. Require explicit FP contraction permission and FMA support. Recognize only the exact IV recurrence.

Define reduction order and preserve it in strict mode.

**Acceptance criterion:** interpreter, optimized MIR and native execution agree on U8 shifts, signed high-bit comparisons, F32/F64 conversions, NaN payloads, signed zeros, nonassociative reductions and AVX2/AVX-512 tail results.

### R3-6 · P0 — Close RaisinTT substitution and WHNF soundness

**K:65–123,265–332,336–364,501–544. L:276–319,456–479,503–587. T:913–944.**

Make interned terms and environment mutation private. Seed all constructors consistently and check index arithmetic.

Strengthen `EnvWF` to require well-formed closed declaration types, properly typed bodies, valid builtin declarations and acyclic transparent definitions.

Prove weakening, substitution under binders, substitution composition and conversion compatibility. The final subject-reduction theorem must have this shape:

```lean
theorem tt_multistep_subject_reduction
    (henv : EnvWF env)
    (hctx : ContextWF env Γ)
    (ht : RaisinHasType env Γ t A)
    (hs : TTMultiStep env t t') :
    RaisinHasType env Γ t' A
```

`SubstPreserves` must be derived.

Strengthen cache entries to include reduction reachability, actual WHNF, valid environment identity and type preservation. Give `DbmProof` its represented proposition rather than returning `Sort 0` at K:503.

**Acceptance criterion:** the proved `badEnv` counterexample fails environment formation. Reducible `1+1` cannot be certified as its own WHNF. Arbitrary β/ζ/δ traces preserve typing without an assumed substitution theorem.

### R3-7 · P0 — Verify DBM closure and certificates

**P:138–145,262–365. K:676–707. S:804–904. T:587–588,632–659,696–723.**

Detect global inconsistency using a super-source or equivalent all-node initialization. Then compute query-specific shortest paths.

Separate `Inconsistent`, `UnknownOverflow`, `NotEntailed` and `Entailed` across both implementations. Represent interval-derived reasoning explicitly in certificates.

A path checker must establish input-edge membership, adjacency, endpoints, checked sum and comparison with the goal.

Prove closure termination, fixed-point completeness within the supported bounded domain, and negative-cycle correspondence. A query must require completed closure or execute the decision procedure itself.

**Acceptance criterion:** disconnected negative cycles are detected. D03 reaches the arithmetic-overflow branch using actual member edges. D09 establishes semantic unsatisfiability whenever a negative cycle is flagged.

### R3-8 · P0 — Bind coverage to semantic transitions

**T:40–68,108–138,258–292,425–453,632–659,785–805,1006–1039,1221–1254,1386–1407,1496–1506. `verify/check_coverage.py:29–103,121–146`.**

For every machine, define an independently meaningful transition predicate over prestate, event, actual outcome and poststate.

Require the classifier correctness theorem:

```lean
classify s e o s' = c ↔ CellSemantics c s e o s'
```

Require actual initialization, `Init → Inv`, terminal-state restrictions and labeled multi-hop reachability wherever the cell claims trace history.

Generate the manifest from a canonical typed universe or prove equality between its submitted keys and that universe. Validate exact JSON Boolean types and bind all four classification fields.

**Acceptance criterion:** deleting any row, changing any semantic field, substituting `"false"` for a Boolean, or relabeling an executor failure as success causes verification failure.

### R3-9 · P0 — Make MirTV and OptSSA preserve actual observations

**TV:277–310,334–386,484–504. O:86–96,154–189,228–247. V:11–86,735–767,825–856.**

Remove proof flags from the reference execution semantics. Derive check elimination separately from a verified state invariant.

Implement actual use substitution, definition invalidation, live-out analysis and CFG transformations. Preserve memory, observable effects, return values and trap outcomes through arbitrary pass sequences.

Generate signedness-correct BV8/BV32/BV64 per-program witnesses over multiple blocks, branches and loops.

Initialize M48 verification to `false` and require successful process creation, input delivery, completion, theorem checking and axiom inspection.

**Acceptance criterion:** the witness rejects a signed-to-logical shift mutation, stale-length DCE and trapping arithmetic elimination. The mutation suite cannot report 48 verified kills without Lean.

### R3-10 · P0 — Prove actual X86CFG and pipeline refinement

**Z:150–224,261–303. Q:65–115,156–196. T:1208–1254,1386–1407.**

Implement CALL as a checked stack write and RET as a checked return-address read. Remove automatic callee-saved restoration from RET. Prove restoration by executing the emitted prologue and epilogue.

Model instruction lengths, finite-width effective-address arithmetic, relevant flags, masked stores, `vminps`, stack permissions and the supported FP environment.

Instantiate all three boundary refinements using the actual MIR, optimized MIR, allocation map, spill slots and emitted instruction sequence. Establish initialization, trace correspondence, terminal outcomes and a well-founded measure for silent stuttering.

**Acceptance criterion:** corrupting an RBX restore, changing a branch predicate, changing a spill slot, introducing a trap or altering a masked lane causes the concrete refinement proof or per-program certificate to fail. A stage-3 state cannot initialize itself as verified.

### R3-11 · P1 — Complete layout and allocation correspondence

**A:43–77. M:395–435. R:296–326. S:291–326,375–395,516–564. X:1724–1725.**

Represent field paths, primitive widths, column offsets, alignment padding, checked total allocation size, arena identity and generation.

Prove that Rust flattening produces the represented layout, distinct columns occupy disjoint ranges, successful allocation preserves pairwise live-range disjointness, and reset invalidates all earlier-generation handles.

**Acceptance criterion:** overlapping initial handles, duplicate field paths, foreign-arena handles and overflowing column offsets are rejected. Native table allocation implements the same layout or remains explicitly unsupported.

---

## Final assessment

The original arbitrary BV reduction, forged empty-arena access, raw cursor advancement and trapping `mul 0` counterexamples are closed.

The new **kernel-proved subject-reduction counterexample**, **unchecked caller contracts**, **nonconverging reset analysis**, **native allocation multiplication overflow**, **discarded external relocations**, and **coverage oracle metadata bypasses** independently block approval.

**Turn 2 remains REJECT.** A genuine Turn 3 approval requires the concrete execution and refinement properties above to hold. Increasing the obligation count alone cannot establish them.