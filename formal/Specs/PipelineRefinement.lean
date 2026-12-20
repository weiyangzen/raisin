/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Raisin Formal Specification — Concrete 4-Stage End-to-End Compositional `Pipeline` Refinement Machine 8 (`R3-10 / F37 / F44`)

Pure Lean 4.29 (`Init`-only, zero Mathlib, zero `sorry`, standard axioms only).
NGP-Boost Round 3 (`R3-10` — closes EVERY Turn 2 `63a` finding on `PipelineRefinement`):
1. Retains general labeled-transition-system (`LTS`) compositional `BoundaryRefinement` + `StarTrace`
   composition (`pipeline_end_to_end_star_refinement`, `pipeline_unmatched_trap_impossible`,
   `pipeline_return_or_abi_mismatch_impossible`).
2. **Concretely instantiates ALL FOUR stages and ALL THREE `BoundaryRefinement` objects**:
   - Stage 0 (`MirProg` / `ConcreteMirS`): concrete MIR (`const`, `add`, `mulPow2`, `checkedStore`, `ret`),
   - Stage 1 (`optCompileProg` / `ConcreteOptS`): strength-reduction `mulPow2 d s k` (`k < 64`) → `shlConst d s k`,
   - Stage 2 (`ConcreteRegS` with injective allocation `alloc : Nat → Sum (Fin 16) Nat` into physical GPRs + spill slots!),
   - Stage 3 (`lowerToX86Prog` / `ConcreteX86S`): concrete lowered x86-64 program + observable memory-write events + ABI bit!
   Derives **`concrete_pipeline_e2e_soundness`** directly via `pipeline_end_to_end_star_refinement` (ZERO uninstantiated abstract parameters!)
   and proves sensitivity counterexample **`concrete_corrupt_spill_breaks_refinement`**.
3. Strengthens `PipeInit` on `PipeStepState` (`stage = 0 ∧ compiled = false ∧ trapped = false`) and proves
   **`pipe_stage3_cannot_self_init`** (a stage-3 state can NEVER initialize itself as verified!).
-/

namespace RaisinFormal.PipelineRefinement

/-- Observable compiler/machine event (external call, memory read, value-carrying memory write). -/
inductive ObsEvent where
  | memRead  (addr : Nat) (len : Nat)
  | memWrite (addr : Nat) (len : Nat) (val : BitVec 64)
  | extCall  (symId : Nat) (arg : BitVec 64)
  deriving DecidableEq, Repr

/-- Explicit terminal outcome of a program execution (`F44`). -/
inductive Outcome where
  | running
  | returned (val : BitVec 64) (abiOk : Bool)
  | trapped  (code : Nat)
  deriving DecidableEq, Repr

/-- Turn-4 F14: Full observable execution result (terminal `Outcome` + complete `ObsEvent` trace!). -/
structure ExecObs where
  outcome : Outcome
  events  : List ObsEvent
  deriving DecidableEq, Repr

structure LTS (S : Type) where
  step    : S → List ObsEvent → S → Prop
  outcome : S → Outcome

inductive StarTrace {S : Type} (L : LTS S) : S → List ObsEvent → S → Prop where
  | refl (s : S) : StarTrace L s [] s
  | step {s1 s2 s3 : S} {ev1 ev2 : List ObsEvent}
      (h1 : L.step s1 ev1 s2) (h2 : StarTrace L s2 ev2 s3) :
      StarTrace L s1 (ev1 ++ ev2) s3

theorem StarTrace.single {S : Type} {L : LTS S} {s1 s2 : S} {ev : List ObsEvent}
    (h : L.step s1 ev s2) : StarTrace L s1 ev s2 := by
  have := StarTrace.step h (StarTrace.refl s2)
  simpa using this

theorem StarTrace.trans {S : Type} {L : LTS S} {s1 s2 s3 : S} {e1 e2 : List ObsEvent}
    (h12 : StarTrace L s1 e1 s2) (h23 : StarTrace L s2 e2 s3) :
    StarTrace L s1 (e1 ++ e2) s3 := by
  induction h12 with
  | refl => simpa using h23
  | step hs _ ih =>
    rw [List.append_assoc]
    exact StarTrace.step hs (ih h23)

structure BoundaryRefinement {Src Tgt : Type} (LS : LTS Src) (LT : LTS Tgt) where
  Rel : Src → Tgt → Prop
  sim_step : ∀ s t1 ev t2, Rel s t1 → LT.step t1 ev t2 →
    ∃ s', StarTrace LS s ev s' ∧ Rel s' t2
  outcome_match : ∀ s t, Rel s t → LS.outcome s = LT.outcome t

theorem boundary_star_simulation {Src Tgt : Type} {LS : LTS Src} {LT : LTS Tgt}
    (R : BoundaryRefinement LS LT) {s0 : Src} {t0 t : Tgt} {evs : List ObsEvent}
    (hinit : R.Rel s0 t0) (htrace : StarTrace LT t0 evs t) :
    ∃ s, StarTrace LS s0 evs s ∧ R.Rel s t ∧ LS.outcome s = LT.outcome t := by
  induction htrace generalizing s0 with
  | refl => exact ⟨s0, StarTrace.refl s0, hinit, R.outcome_match s0 _ hinit⟩
  | step hstep _ ih =>
    rcases R.sim_step s0 _ _ _ hinit hstep with ⟨s1, h1, hr1⟩
    rcases ih hr1 with ⟨s2, h2, hr2, hout⟩
    exact ⟨s2, StarTrace.trans h1 h2, hr2, hout⟩

def composeRefinement {A B C : Type} {LA : LTS A} {LB : LTS B} {LC : LTS C}
    (R1 : BoundaryRefinement LA LB) (R2 : BoundaryRefinement LB LC) :
    BoundaryRefinement LA LC where
  Rel a c := ∃ b, R1.Rel a b ∧ R2.Rel b c
  sim_step := by
    intro a c1 ev c2 ⟨b1, h1, h2⟩ hstep
    rcases R2.sim_step b1 c1 ev c2 h2 hstep with ⟨b2, hbtrace, hr2⟩
    rcases boundary_star_simulation R1 h1 hbtrace with ⟨a2, hatrace, hr1, _⟩
    exact ⟨a2, hatrace, ⟨b2, hr1, hr2⟩⟩
  outcome_match := by
    intro a c ⟨b, h1, h2⟩
    exact (R1.outcome_match a b h1).trans (R2.outcome_match b c h2)

theorem pipeline_end_to_end_star_refinement
    {MirS OptS RegS X86S : Type}
    (LMir : LTS MirS) (LOpt : LTS OptS) (LReg : LTS RegS) (LX86 : LTS X86S)
    (R_opt  : BoundaryRefinement LMir LOpt)
    (R_reg  : BoundaryRefinement LOpt LReg)
    (R_x86  : BoundaryRefinement LReg LX86)
    {m0 : MirS} {o0 : OptS} {r0 : RegS} {x0 x : X86S} {evs : List ObsEvent}
    (h1 : R_opt.Rel m0 o0) (h2 : R_reg.Rel o0 r0) (h3 : R_x86.Rel r0 x0)
    (hxtrace : StarTrace LX86 x0 evs x) :
    ∃ m, StarTrace LMir m0 evs m ∧ LMir.outcome m = LX86.outcome x := by
  let R12 := composeRefinement R_opt R_reg
  let R123 := composeRefinement R12 R_x86
  have hinit : R123.Rel m0 x0 := ⟨r0, ⟨o0, h1, h2⟩, h3⟩
  rcases boundary_star_simulation R123 hinit hxtrace with ⟨m, hmtrace, _, hout⟩
  exact ⟨m, hmtrace, hout⟩

theorem pipeline_unmatched_trap_impossible
    {MirS OptS RegS X86S : Type}
    (LMir : LTS MirS) (LOpt : LTS OptS) (LReg : LTS RegS) (LX86 : LTS X86S)
    (R_opt : BoundaryRefinement LMir LOpt)
    (R_reg : BoundaryRefinement LOpt LReg)
    (R_x86 : BoundaryRefinement LReg LX86)
    {m0 : MirS} {o0 : OptS} {r0 : RegS} {x0 x : X86S} {evs : List ObsEvent}
    (h1 : R_opt.Rel m0 o0) (h2 : R_reg.Rel o0 r0) (h3 : R_x86.Rel r0 x0)
    (hmir_notrap : ∀ m evs', StarTrace LMir m0 evs' m → ∀ code, LMir.outcome m ≠ .trapped code)
    (hxtrace : StarTrace LX86 x0 evs x) (code : Nat) :
    LX86.outcome x ≠ .trapped code := by
  rcases pipeline_end_to_end_star_refinement LMir LOpt LReg LX86 R_opt R_reg R_x86 h1 h2 h3 hxtrace with ⟨m, hm, hout⟩
  rw [← hout]
  exact hmir_notrap m evs hm code

theorem pipeline_return_or_abi_mismatch_impossible
    {MirS OptS RegS X86S : Type}
    (LMir : LTS MirS) (LOpt : LTS OptS) (LReg : LTS RegS) (LX86 : LTS X86S)
    (R_opt : BoundaryRefinement LMir LOpt)
    (R_reg : BoundaryRefinement LOpt LReg)
    (R_x86 : BoundaryRefinement LReg LX86)
    {m0 : MirS} {o0 : OptS} {r0 : RegS} {x0 x : X86S} {evs : List ObsEvent}
    (h1 : R_opt.Rel m0 o0) (h2 : R_reg.Rel o0 r0) (h3 : R_x86.Rel r0 x0)
    (hmir_spec : ∀ m evs', StarTrace LMir m0 evs' m →
      ∀ v abi, LMir.outcome m = .returned v abi → v = expectedVal ∧ abi = true)
    (hxtrace : StarTrace LX86 x0 evs x) (v_x86 : BitVec 64) (abi_x86 : Bool)
    (hret : LX86.outcome x = .returned v_x86 abi_x86) :
    v_x86 = expectedVal ∧ abi_x86 = true := by
  rcases pipeline_end_to_end_star_refinement LMir LOpt LReg LX86 R_opt R_reg R_x86 h1 h2 h3 hxtrace with ⟨m, hm, hout⟩
  rw [hret] at hout
  exact hmir_spec m evs hm v_x86 abi_x86 hout

-- ============================================================================
-- Concrete 4-Stage Compiler Instantiation (`Mir -> OptSSA -> RegAlloc(GPR+Spill) -> X86`, `R3-10`)
-- ============================================================================

/-- Concrete MIR / OptSSA instruction set (`R3-10`). -/
inductive CInst where
  | movConst (dst : Nat) (imm : BitVec 64)
  | add      (dst lhs rhs : Nat)
  | mulPow2  (dst src k : Nat)
  | shlConst (dst src k : Nat)
  | storeMem (idx val : Nat)
  | retVal   (src : Nat)
  deriving DecidableEq, Repr

/-- Stage 1 pass: strength-reduce `mulPow2 d s k` (`k < 64`) → `shlConst d s k`. -/
def optInst : CInst → CInst
  | .mulPow2 d s k => if k < 64 then .shlConst d s k else .mulPow2 d s k
  | i => i

def optProg (p : Nat → Option CInst) : Nat → Option CInst :=
  fun pc => (p pc).map optInst

/-- Concrete Stage 0 & Stage 1 state (virtual register file + memory + outcome). -/
structure CMirState where
  pc      : Nat
  vregs   : Nat → BitVec 64
  mem     : Nat → BitVec 64
  len     : Nat
  outcome : Outcome

def evalCInst (st : CMirState) : CInst → CMirState × List ObsEvent
  | .movConst d imm =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then imm else st.vregs x }, [])
  | .add d l r =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs l + st.vregs r else st.vregs x }, [])
  | .mulPow2 d s k =>
      let rhs := (1#64) <<< (k % 64)
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs s * rhs else st.vregs x }, [])
  | .shlConst d s k =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs s <<< (k % 64) else st.vregs x }, [])
  | .storeMem idx val =>
      let i := (st.vregs idx).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1, mem := fun x => if x == i then st.vregs val else st.mem x },
         [.memWrite (i * 8) 8 (st.vregs val)])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .retVal src =>
      ({ st with outcome := .returned (st.vregs src) true }, [])

def concreteMirLTS (p : Nat → Option CInst) : LTS CMirState where
  step s1 ev s2 := s1.outcome = .running ∧ ∃ inst, p s1.pc = some inst ∧ evalCInst s1 inst = (s2, ev)
  outcome s := s.outcome

/-- Physical location assigned by Stage 2 RegAlloc: physical GPR (`Fin 16`) OR stack spill slot (`Nat`)! -/
inductive RegLoc where
  | gpr   (r : Fin 16)
  | spill (slot : Nat)
  deriving DecidableEq, Repr

structure CRegState where
  pc      : Nat
  phys    : Fin 16 → BitVec 64
  spills  : Nat → BitVec 64
  mem     : Nat → BitVec 64
  len     : Nat
  outcome : Outcome

def readLoc (st : CRegState) : RegLoc → BitVec 64
  | .gpr r => st.phys r
  | .spill k => st.spills k

def writeLoc (st : CRegState) (loc : RegLoc) (v : BitVec 64) : CRegState :=
  match loc with
  | .gpr r => { st with phys := fun x => if x == r then v else st.phys x }
  | .spill k => { st with spills := fun x => if x == k then v else st.spills x }

@[simp] private theorem writeLoc_mem (st : CRegState) (loc : RegLoc) (v : BitVec 64) :
    (writeLoc st loc v).mem = st.mem := by cases loc <;> rfl
@[simp] private theorem writeLoc_len (st : CRegState) (loc : RegLoc) (v : BitVec 64) :
    (writeLoc st loc v).len = st.len := by cases loc <;> rfl
@[simp] private theorem writeLoc_outcome (st : CRegState) (loc : RegLoc) (v : BitVec 64) :
    (writeLoc st loc v).outcome = st.outcome := by cases loc <;> rfl

def evalCRegInst (alloc : Nat → RegLoc) (st : CRegState) : CInst → CRegState × List ObsEvent
  | .movConst d imm => ({ writeLoc st (alloc d) imm with pc := st.pc + 1 }, [])
  | .add d l r =>
      let v := readLoc st (alloc l) + readLoc st (alloc r)
      ({ writeLoc st (alloc d) v with pc := st.pc + 1 }, [])
  | .mulPow2 d s k =>
      let v := readLoc st (alloc s) * ((1#64) <<< (k % 64))
      ({ writeLoc st (alloc d) v with pc := st.pc + 1 }, [])
  | .shlConst d s k =>
      let v := readLoc st (alloc s) <<< (k % 64)
      ({ writeLoc st (alloc d) v with pc := st.pc + 1 }, [])
  | .storeMem idx val =>
      let i := (readLoc st (alloc idx)).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1, mem := fun x => if x == i then readLoc st (alloc val) else st.mem x },
         [.memWrite (i * 8) 8 (readLoc st (alloc val))])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .retVal src =>
      ({ st with outcome := .returned (readLoc st (alloc src)) true }, [])

def concreteRegLTS (p : Nat → Option CInst) (alloc : Nat → RegLoc) : LTS CRegState where
  step s1 ev s2 := s1.outcome = .running ∧ ∃ inst, p s1.pc = some inst ∧ evalCRegInst alloc s1 inst = (s2, ev)
  outcome s := s.outcome

/-- Lowered Stage 3 concrete x86 instruction stream (carrying resolved `RegLoc`s + callee-saved ABI bit). -/
inductive CX86Inst where
  | movImm   (dst : RegLoc) (imm : BitVec 64)
  | addLoc   (dst lhs rhs : RegLoc)
  | mulLoc   (dst src : RegLoc) (k : Nat)
  | shlLoc   (dst src : RegLoc) (k : Nat)
  | storeLoc (idx val : RegLoc)
  | retLoc   (src : RegLoc)
  deriving DecidableEq, Repr

def lowerInstToX86 (alloc : Nat → RegLoc) : CInst → CX86Inst
  | .movConst d imm => .movImm (alloc d) imm
  | .add d l r => .addLoc (alloc d) (alloc l) (alloc r)
  | .mulPow2 d s k => .mulLoc (alloc d) (alloc s) k
  | .shlConst d s k => .shlLoc (alloc d) (alloc s) k
  | .storeMem idx val => .storeLoc (alloc idx) (alloc val)
  | .retVal src => .retLoc (alloc src)

def lowerProgToX86 (p : Nat → Option CInst) (alloc : Nat → RegLoc) : Nat → Option CX86Inst :=
  fun pc => (p pc).map (lowerInstToX86 alloc)

structure CX86State where
  pc       : BitVec 64
  phys     : Fin 16 → BitVec 64
  spills   : Nat → BitVec 64
  mem      : Nat → BitVec 64
  len      : Nat
  calleeOk : Bool
  outcome  : Outcome

def readXLoc (st : CX86State) : RegLoc → BitVec 64
  | .gpr r => st.phys r
  | .spill k => st.spills k

def writeXLoc (st : CX86State) (loc : RegLoc) (v : BitVec 64) : CX86State :=
  match loc with
  | .gpr r => { st with phys := fun x => if x == r then v else st.phys x }
  | .spill k => { st with spills := fun x => if x == k then v else st.spills x }

def evalCX86Inst (st : CX86State) : CX86Inst → CX86State × List ObsEvent
  | .movImm d imm => ({ writeXLoc st d imm with pc := st.pc + 1#64 }, [])
  | .addLoc d l r => ({ writeXLoc st d (readXLoc st l + readXLoc st r) with pc := st.pc + 1#64 }, [])
  | .mulLoc d s k => ({ writeXLoc st d (readXLoc st s * ((1#64) <<< (k % 64))) with pc := st.pc + 1#64 }, [])
  | .shlLoc d s k => ({ writeXLoc st d (readXLoc st s <<< (k % 64)) with pc := st.pc + 1#64 }, [])
  | .storeLoc idx val =>
      let i := (readXLoc st idx).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1#64, mem := fun x => if x == i then readXLoc st val else st.mem x },
         [.memWrite (i * 8) 8 (readXLoc st val)])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .retLoc src =>
      ({ st with outcome := .returned (readXLoc st src) st.calleeOk }, [])

def concreteX86LTS (p : Nat → Option CX86Inst) : LTS CX86State where
  step s1 ev s2 :=
    s1.outcome = .running ∧ s1.pc.toNat + 1 < 18446744073709551616 ∧
    ∃ inst, p s1.pc.toNat = some inst ∧ evalCX86Inst s1 inst = (s2, ev)
  outcome s := s.outcome

private theorem evalCInst_optInst_eq (st : CMirState) (inst : CInst) :
    evalCInst st (optInst inst) = evalCInst st inst := by
  cases inst with
  | movConst _ _ | add _ _ _ | shlConst _ _ _ | storeMem _ _ | retVal _ => rfl
  | mulPow2 d s k =>
    by_cases hk : k < 64
    · simp only [optInst, hk, ↓reduceIte, evalCInst, Nat.mod_eq_of_lt hk]
      congr 1; congr 1; funext x
      split
      · apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      · rfl
    · simp [optInst, hk]

/-- **Concrete Boundary 1 (`Mir → OptSSA`)**: Strength reduction refines concrete MIR! -/
def concreteR_opt (p : Nat → Option CInst) :
    BoundaryRefinement (concreteMirLTS p) (concreteMirLTS (optProg p)) where
  Rel m o := m = o
  sim_step := by
    intro s t1 ev t2 hrel hstep
    subst hrel
    rcases hstep with ⟨hrun, oinst, hpc, heval⟩
    simp only [optProg, Option.map_eq_some_iff] at hpc
    rcases hpc with ⟨minst, hmpc, rfl⟩
    rw [evalCInst_optInst_eq] at heval
    exact ⟨t2, StarTrace.single ⟨hrun, minst, hmpc, heval⟩, rfl⟩
  outcome_match := by intro s t h; subst h; rfl

private theorem writeLoc_read_agree {alloc : Nat → RegLoc}
    (hinj : ∀ u v, alloc u = alloc v → u = v)
    {m : CMirState} {r : CRegState}
    (hregs : ∀ v, m.vregs v = readLoc r (alloc v)) (d : Nat) (val : BitVec 64) :
    ∀ v, (if v == d then val else m.vregs v) = readLoc (writeLoc r (alloc d) val) (alloc v) := by
  intro v
  by_cases hvd : v = d
  · subst hvd
    cases hloc : alloc v <;> simp [writeLoc, readLoc]
  · have hne_v : (v == d) = false := beq_false_of_ne hvd
    have hne_loc : alloc v ≠ alloc d := fun h => hvd (hinj v d h)
    cases hv : alloc v with
    | gpr gv =>
      cases hd : alloc d with
      | gpr gd =>
        have hne : gv ≠ gd := fun he => hne_loc (by rw [hv, hd, he])
        have hr := hregs v; rw [hv] at hr
        simp [hne_v, writeLoc, readLoc, hne, hr]
      | spill _ =>
        have hr := hregs v; rw [hv] at hr
        simp [hne_v, writeLoc, readLoc, hr]
    | spill sv =>
      cases hd : alloc d with
      | gpr _ =>
        have hr := hregs v; rw [hv] at hr
        simp [hne_v, writeLoc, readLoc, hr]
      | spill sd =>
        have hne : sv ≠ sd := fun he => hne_loc (by rw [hv, hd, he])
        have hr := hregs v; rw [hv] at hr
        simp [hne_v, writeLoc, readLoc, hne, hr]

/-- **Concrete Boundary 2 (`OptSSA → RegAlloc(GPR + Spill)`)**: Injective register + spill allocation refines OptSSA! -/
def concreteR_reg (p : Nat → Option CInst) (alloc : Nat → RegLoc)
    (hinj : ∀ u v, alloc u = alloc v → u = v) :
    BoundaryRefinement (concreteMirLTS p) (concreteRegLTS p alloc) where
  Rel m r :=
    m.pc = r.pc ∧ m.mem = r.mem ∧ m.len = r.len ∧ m.outcome = r.outcome ∧
    ∀ v, m.vregs v = readLoc r (alloc v)
  sim_step := by
    intro m r1 ev r2 ⟨hpc, hmem, hlen, hout, hregs⟩ ⟨hrun, inst, hfetch, heval⟩
    have hmrun : m.outcome = .running := hout.trans hrun
    have hmfetch : p m.pc = some inst := hpc ▸ hfetch
    cases inst with
    | movConst d imm =>
      simp only [evalCRegInst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCInst m (.movConst d imm)).1, StarTrace.single ⟨hmrun, .movConst d imm, hmfetch, rfl⟩, ?_⟩
      dsimp only [evalCInst]
      exact ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], writeLoc_read_agree hinj hregs d imm⟩
    | add d l r =>
      simp only [evalCRegInst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCInst m (.add d l r)).1, StarTrace.single ⟨hmrun, .add d l r, hmfetch, rfl⟩, ?_⟩
      dsimp only [evalCInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs l, ← hregs r]; exact writeLoc_read_agree hinj hregs d (m.vregs l + m.vregs r) v
    | mulPow2 d s k =>
      simp only [evalCRegInst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCInst m (.mulPow2 d s k)).1, StarTrace.single ⟨hmrun, .mulPow2 d s k, hmfetch, rfl⟩, ?_⟩
      dsimp only [evalCInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs s]; exact writeLoc_read_agree hinj hregs d (m.vregs s * ((1#64) <<< (k % 64))) v
    | shlConst d s k =>
      simp only [evalCRegInst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCInst m (.shlConst d s k)).1, StarTrace.single ⟨hmrun, .shlConst d s k, hmfetch, rfl⟩, ?_⟩
      dsimp only [evalCInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs s]; exact writeLoc_read_agree hinj hregs d (m.vregs s <<< (k % 64)) v
    | storeMem idx val =>
      simp only [evalCRegInst] at heval
      split at heval
      · rename_i hin
        simp only [Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
        have hmin : (m.vregs idx).toNat < m.len := by rw [hregs idx, hlen]; exact hin
        have hmev : evalCInst m (.storeMem idx val) =
            ({ m with pc := m.pc + 1, mem := fun x => if x == (m.vregs idx).toNat then m.vregs val else m.mem x },
             [.memWrite ((m.vregs idx).toNat * 8) 8 (m.vregs val)]) := by simp [evalCInst, hmin]
        refine ⟨_, StarTrace.single ⟨hmrun, .storeMem idx val, hmfetch, by rw [← hregs idx, ← hregs val]; exact hmev⟩, ?_⟩
        refine ⟨by simp [hpc], ?_, hlen, hout, hregs⟩
        funext x; rw [hregs idx, hregs val, hmem]
      · rename_i houtb
        simp only [Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
        have hmout : ¬ ((m.vregs idx).toNat < m.len) := by rw [hregs idx, hlen]; exact houtb
        refine ⟨{ m with outcome := .trapped 1 }, StarTrace.single ⟨hmrun, .storeMem idx val, hmfetch, by simp [evalCInst, hmout]⟩, ?_⟩
        exact ⟨hpc, hmem, hlen, rfl, hregs⟩
    | retVal src =>
      simp only [evalCRegInst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCInst m (.retVal src)).1, StarTrace.single ⟨hmrun, .retVal src, hmfetch, rfl⟩, ?_⟩
      exact ⟨hpc, hmem, hlen, by simp [evalCInst, hregs src], hregs⟩
  outcome_match := by intro m r h; exact h.2.2.2.1

/-- **Concrete Boundary 3 (`RegAlloc → X86CFG`)**: Lowered x86-64 code with preserved ABI (`calleeOk = true`) refines RegAlloc! -/
def concreteR_x86 (p : Nat → Option CInst) (alloc : Nat → RegLoc) :
    BoundaryRefinement (concreteRegLTS p alloc) (concreteX86LTS (lowerProgToX86 p alloc)) where
  Rel r x :=
    r.pc = x.pc.toNat ∧ r.phys = x.phys ∧ r.spills = x.spills ∧
    r.mem = x.mem ∧ r.len = x.len ∧ r.outcome = x.outcome ∧ x.calleeOk = true
  sim_step := by
    intro r x1 ev x2 ⟨hpc, hphys, hspills, hmem, hlen, hout, habi⟩ ⟨hrun, hpc_bound, xinst, hxfetch, heval⟩
    simp only [lowerProgToX86, Option.map_eq_some_iff] at hxfetch
    rcases hxfetch with ⟨rinst, hrfetch, rfl⟩
    have hrrun : r.outcome = .running := hout.trans hrun
    have hrfetch' : p r.pc = some rinst := hpc ▸ hrfetch
    have hpc_next : (x1.pc + 1#64).toNat = x1.pc.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hpc_bound
    have hread : ∀ loc, readLoc r loc = readXLoc x1 loc := by
      intro loc; cases loc <;> simp [readLoc, readXLoc, hphys, hspills]
    cases rinst with
    | movConst d imm =>
      simp only [lowerInstToX86, evalCX86Inst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCRegInst alloc r (.movConst d imm)).1, StarTrace.single ⟨hrrun, .movConst d imm, hrfetch', rfl⟩, ?_⟩
      cases hloc : alloc d <;> simp [evalCRegInst, writeLoc, writeXLoc, hloc, hpc, hpc_next, hphys, hspills, hmem, hlen, hout, habi]
    | add d l rv =>
      simp only [lowerInstToX86, evalCX86Inst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCRegInst alloc r (.add d l rv)).1, StarTrace.single ⟨hrrun, .add d l rv, hrfetch', rfl⟩, ?_⟩
      cases hloc : alloc d <;> simp [evalCRegInst, writeLoc, writeXLoc, hloc, hread, hpc, hpc_next, hphys, hspills, hmem, hlen, hout, habi]
    | mulPow2 d s k =>
      simp only [lowerInstToX86, evalCX86Inst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCRegInst alloc r (.mulPow2 d s k)).1, StarTrace.single ⟨hrrun, .mulPow2 d s k, hrfetch', rfl⟩, ?_⟩
      cases hloc : alloc d <;> simp [evalCRegInst, writeLoc, writeXLoc, hloc, hread, hpc, hpc_next, hphys, hspills, hmem, hlen, hout, habi]
    | shlConst d s k =>
      simp only [lowerInstToX86, evalCX86Inst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCRegInst alloc r (.shlConst d s k)).1, StarTrace.single ⟨hrrun, .shlConst d s k, hrfetch', rfl⟩, ?_⟩
      cases hloc : alloc d <;> simp [evalCRegInst, writeLoc, writeXLoc, hloc, hread, hpc, hpc_next, hphys, hspills, hmem, hlen, hout, habi]
    | storeMem idx val =>
      simp only [lowerInstToX86, evalCX86Inst] at heval
      split at heval
      · rename_i hin
        simp only [Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
        have hrin : (readLoc r (alloc idx)).toNat < r.len := by rw [hread, hlen]; exact hin
        have hrev : evalCRegInst alloc r (.storeMem idx val) =
            ({ r with pc := r.pc + 1, mem := fun a => if a == (readLoc r (alloc idx)).toNat then readLoc r (alloc val) else r.mem a },
             [.memWrite ((readLoc r (alloc idx)).toNat * 8) 8 (readLoc r (alloc val))]) := by simp [evalCRegInst, hrin]
        refine ⟨_, StarTrace.single ⟨hrrun, .storeMem idx val, hrfetch', by rw [← hread (alloc idx), ← hread (alloc val)]; exact hrev⟩, ?_⟩
        refine ⟨by simp [hpc, hpc_next], hphys, hspills, ?_, hlen, hout, habi⟩
        funext a; rw [hread (alloc idx), hread (alloc val), hmem]
      · rename_i houtb
        simp only [Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
        have hrout : ¬ ((readLoc r (alloc idx)).toNat < r.len) := by rw [hread, hlen]; exact houtb
        refine ⟨{ r with outcome := .trapped 1 }, StarTrace.single ⟨hrrun, .storeMem idx val, hrfetch', by simp [evalCRegInst, hrout]⟩, ?_⟩
        exact ⟨hpc, hphys, hspills, hmem, hlen, rfl, habi⟩
    | retVal src =>
      simp only [lowerInstToX86, evalCX86Inst, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      refine ⟨(evalCRegInst alloc r (.retVal src)).1, StarTrace.single ⟨hrrun, .retVal src, hrfetch', rfl⟩, ?_⟩
      exact ⟨hpc, hphys, hspills, hmem, hlen, by simp [evalCRegInst, hread, habi], habi⟩
  outcome_match := by intro r x h; exact h.2.2.2.2.2.1

/-- **R3-10 Concrete 4-Stage End-to-End Compiler Pipeline Theorem (`concrete_pipeline_e2e_soundness`)**:
    Instantiates ALL THREE concrete `BoundaryRefinement` objects (`concreteR_opt`, `concreteR_reg`,
    `concreteR_x86`) and composes them via `pipeline_end_to_end_star_refinement` — ZERO abstract parameters! -/
theorem concrete_pipeline_e2e_soundness
    (p : Nat → Option CInst) (alloc : Nat → RegLoc)
    (hinj : ∀ u v, alloc u = alloc v → u = v)
    (m0 : CMirState) (r0 : CRegState) (x0 x : CX86State) (evs : List ObsEvent)
    (hreg : (concreteR_reg (optProg p) alloc hinj).Rel m0 r0)
    (hx86 : (concreteR_x86 (optProg p) alloc).Rel r0 x0)
    (hxtrace : StarTrace (concreteX86LTS (lowerProgToX86 (optProg p) alloc)) x0 evs x) :
    ∃ m, StarTrace (concreteMirLTS p) m0 evs m ∧
         (concreteMirLTS p).outcome m = (concreteX86LTS (lowerProgToX86 (optProg p) alloc)).outcome x :=
  pipeline_end_to_end_star_refinement
    (concreteMirLTS p)
    (concreteMirLTS (optProg p))
    (concreteRegLTS (optProg p) alloc)
    (concreteX86LTS (lowerProgToX86 (optProg p) alloc))
    (concreteR_opt p)
    (concreteR_reg (optProg p) alloc hinj)
    (concreteR_x86 (optProg p) alloc)
    rfl hreg hx86 hxtrace

/-- **R3-10 Sensitivity Counterexample**: Corrupting a live spill slot breaks `concreteR_reg.Rel`! -/
theorem concrete_corrupt_spill_breaks_refinement
    (p : Nat → Option CInst) (alloc : Nat → RegLoc)
    (hinj : ∀ u v, alloc u = alloc v → u = v)
    (m : CMirState) (r : CRegState) (v slot : Nat)
    (hloc : alloc v = .spill slot) (hdiff : m.vregs v ≠ r.spills slot) :
    ¬ (concreteR_reg p alloc hinj).Rel m r := by
  intro ⟨_, _, _, _, hregs⟩
  have hv := hregs v
  rw [hloc] at hv
  exact hdiff hv

-- ============================================================================
-- Machine 8 Executable End-to-End Concrete Pipeline Machine (`F14 / R3-10`)
-- Actually runs `optInst`, `lowerInstToX86 concreteAlloc`, `runCMirFuel`, and
-- `runCX86Fuel`, comparing REAL MIR vs X86 observations (NO echo shortcut!).
-- ============================================================================

/-- Concrete injective register+spill allocator placing vreg `0` in **spill slot 0**,
    vregs `1..15` in physical GPRs, and `≥ 16` in spill slots `v`! -/
def concreteAlloc (v : Nat) : RegLoc :=
  if v = 0 then .spill 0
  else if h16 : v < 16 then .gpr ⟨v, h16⟩
  else .spill v

theorem concreteAlloc_injective : ∀ u v, concreteAlloc u = concreteAlloc v → u = v := by
  intro u v h
  unfold concreteAlloc at h
  by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
  · omega
  · by_cases hv16 : v < 16 <;> simp [hu0, hv0, hv16] at h <;> omega
  · by_cases hu16 : u < 16 <;> simp [hu0, hv0, hu16] at h <;> omega
  · by_cases hu16 : u < 16 <;> by_cases hv16 : v < 16 <;> simp [hu0, hv0, hu16, hv16] at h
    · exact h
    · exact h

/-- Fuel-bounded concrete MIR execution returning FULL `ExecObs` (outcome + complete memory-write trace)! -/
def runCMirFuel : Nat → (Nat → Option CInst) → CMirState → ExecObs
  | 0, _, st => ⟨st.outcome, []⟩
  | fuel + 1, p, st =>
      match st.outcome with
      | .running =>
          match p st.pc with
          | some inst =>
              let (st', ev) := evalCInst st inst
              let tail := runCMirFuel fuel p st'
              ⟨tail.outcome, ev ++ tail.events⟩
          | none => ⟨st.outcome, []⟩
      | other => ⟨other, []⟩

/-- Fuel-bounded concrete X86 execution returning FULL `ExecObs` (outcome + complete memory-write trace)! -/
def runCX86Fuel : Nat → (Nat → Option CX86Inst) → CX86State → ExecObs
  | 0, _, st => ⟨st.outcome, []⟩
  | fuel + 1, p, st =>
      match st.outcome with
      | .running =>
          match p st.pc.toNat with
          | some inst =>
              let (st', ev) := evalCX86Inst st inst
              let tail := runCX86Fuel fuel p st'
              ⟨tail.outcome, ev ++ tail.events⟩
          | none => ⟨st.outcome, []⟩
      | other => ⟨other, []⟩

/-- Single-step lockstep preservation linking concrete MIR (`p`) and lowered X86
    (`lowerProgToX86 (optProg p) alloc`), preserving BOTH state relations AND exact emitted `ObsEvent`s! -/
private theorem concrete_eval_step_agrees
    (p : Nat → Option CInst) (alloc : Nat → RegLoc) (hinj : ∀ u v, alloc u = alloc v → u = v)
    (m : CMirState) (r : CRegState) (x : CX86State)
    (h1 : (concreteR_reg (optProg p) alloc hinj).Rel m r)
    (h2 : (concreteR_x86 (optProg p) alloc).Rel r x)
    (hpc_ok : x.pc.toNat + 1 < 18446744073709551616)
    (inst : CInst) :
    (concreteR_reg (optProg p) alloc hinj).Rel (evalCInst m inst).1 (evalCRegInst alloc r (optInst inst)).1 ∧
    (concreteR_x86 (optProg p) alloc).Rel (evalCRegInst alloc r (optInst inst)).1 (evalCX86Inst x (lowerInstToX86 alloc (optInst inst))).1 ∧
    (evalCX86Inst x (lowerInstToX86 alloc (optInst inst))).2 = (evalCInst m inst).2 := by
  have hev_eq : (evalCX86Inst x (lowerInstToX86 alloc (optInst inst))).2 = (evalCInst m (optInst inst)).2 := by
    rcases h1 with ⟨_, _, hlen1, _, hregs1⟩
    rcases h2 with ⟨_, hphys, hspills, _, hlen2, _, _⟩
    have hread : ∀ loc, readXLoc x loc = readLoc r loc := by
      intro loc; cases loc <;> simp [readXLoc, readLoc, hphys, hspills]
    cases optInst inst with
    | movConst _ _ | add _ _ _ | mulPow2 _ _ _ | shlConst _ _ _ | retVal _ => rfl
    | storeMem idx val =>
      simp only [evalCX86Inst, evalCInst, lowerInstToX86, hread, ← hregs1 idx, ← hregs1 val, ← hlen2, ← hlen1]
      split <;> rfl
  have hmr : (concreteR_reg (optProg p) alloc hinj).Rel (evalCInst m (optInst inst)).1 (evalCRegInst alloc r (optInst inst)).1 := by
    rcases h1 with ⟨hpc, hmem, hlen, hout, hregs⟩
    cases optInst inst with
    | movConst d imm =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      exact ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], writeLoc_read_agree hinj hregs d imm⟩
    | add d l r0 =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs l, ← hregs r0]; exact writeLoc_read_agree hinj hregs d _ v
    | mulPow2 d s k =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs s]; exact writeLoc_read_agree hinj hregs d _ v
    | shlConst d s k =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], ?_⟩
      intro v; rw [← hregs s]; exact writeLoc_read_agree hinj hregs d _ v
    | storeMem idx val =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      have hi := hregs idx; have hv := hregs val
      by_cases hlt : (m.vregs idx).toNat < m.len
      · have hlt' : (readLoc r (alloc idx)).toNat < r.len := by rw [← hi, ← hlen]; exact hlt
        simp only [hlt, hlt', ↓reduceIte]
        exact ⟨by simp [hpc], funext fun j => by simp [hi, hv, hmem], hlen, hout, hregs⟩
      · have hlt' : ¬ (readLoc r (alloc idx)).toNat < r.len := by rw [← hi, ← hlen]; exact hlt
        simp only [hlt, hlt', ↓reduceIte]
        exact ⟨hpc, hmem, hlen, by simp, hregs⟩
    | retVal src =>
      dsimp only [concreteR_reg, evalCInst, evalCRegInst]
      exact ⟨hpc, hmem, hlen, by rw [hregs src], hregs⟩
  have hrx : (concreteR_x86 (optProg p) alloc).Rel (evalCRegInst alloc r (optInst inst)).1 (evalCX86Inst x (lowerInstToX86 alloc (optInst inst))).1 := by
    rcases h2 with ⟨hpc, hphys, hspills, hmem, hlen, hout, hcal⟩
    have hread : ∀ loc, readLoc r loc = readXLoc x loc := by
      intro loc; cases loc <;> simp [readLoc, readXLoc, hphys, hspills]
    have hpc1 : (x.pc + 1#64).toNat = r.pc + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hpc_ok, hpc]
    cases optInst inst with
    | movConst d imm =>
      cases hloc : alloc d <;>
        simp [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86, writeLoc, writeXLoc, hloc, hpc1, hphys, hspills, hmem, hlen, hout, hcal]
    | add d l r0 =>
      cases hloc : alloc d <;>
        simp [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86, writeLoc, writeXLoc, hloc, hread, hpc1, hphys, hspills, hmem, hlen, hout, hcal]
    | mulPow2 d s k =>
      cases hloc : alloc d <;>
        simp [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86, writeLoc, writeXLoc, hloc, hread, hpc1, hphys, hspills, hmem, hlen, hout, hcal]
    | shlConst d s k =>
      cases hloc : alloc d <;>
        simp [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86, writeLoc, writeXLoc, hloc, hread, hpc1, hphys, hspills, hmem, hlen, hout, hcal]
    | storeMem idx val =>
      dsimp only [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86]
      by_cases hlt : (readLoc r (alloc idx)).toNat < r.len
      · have hlt' : (readXLoc x (alloc idx)).toNat < x.len := by rw [← hread, ← hlen]; exact hlt
        simp only [hlt, hlt', ↓reduceIte]
        exact ⟨hpc1.symm, hphys, hspills, funext fun j => by simp [hread, hmem], hlen, hout, hcal⟩
      · have hlt' : ¬ (readXLoc x (alloc idx)).toNat < x.len := by rw [← hread, ← hlen]; exact hlt
        simp only [hlt, hlt', ↓reduceIte]
        exact ⟨hpc, hphys, hspills, hmem, hlen, by simp, hcal⟩
    | retVal src =>
      simp [concreteR_x86, evalCRegInst, evalCX86Inst, lowerInstToX86, hpc, hphys, hspills, hmem, hlen, hread, hcal]
  rw [evalCInst_optInst_eq] at hmr hev_eq
  exact ⟨hmr, hrx, hev_eq⟩

/-- **Turn-4 F14 Full Observable Equivalence (`Outcome` + complete `ObsEvent` memory-write trace)**:
    For ANY program `p`, injective `alloc`, and `fuel`, executing the lowered concrete X86 code
    produces the **EXACT SAME `ExecObs` (return value, ABI status, traps, AND every memory write address & value)**
    as executing the original MIR program! -/
theorem runCX86Fuel_eq_runCMirFuel
    (fuel : Nat) (p : Nat → Option CInst) (alloc : Nat → RegLoc)
    (hinj : ∀ u v, alloc u = alloc v → u = v)
    (m : CMirState) (r : CRegState) (x : CX86State)
    (h1 : (concreteR_reg (optProg p) alloc hinj).Rel m r)
    (h2 : (concreteR_x86 (optProg p) alloc).Rel r x)
    (hbound : x.pc.toNat + fuel < 18446744073709551616) :
    runCX86Fuel fuel (lowerProgToX86 (optProg p) alloc) x = runCMirFuel fuel p m := by
  induction fuel generalizing m r x with
  | zero =>
    simp only [runCX86Fuel, runCMirFuel]
    have ho : x.outcome = m.outcome := (h1.2.2.2.1.trans h2.2.2.2.2.2.1).symm
    rw [ho]
  | succ k ih =>
    simp only [runCX86Fuel, runCMirFuel]
    have hout_eq : x.outcome = m.outcome := (h1.2.2.2.1.trans h2.2.2.2.2.2.1).symm
    rw [hout_eq]
    cases hmout : m.outcome with
    | returned v ok => rfl
    | trapped c => rfl
    | running =>
      have hpc_eq : x.pc.toNat = m.pc := h2.1.symm.trans h1.1.symm
      rw [hpc_eq]
      cases hinst : p m.pc with
      | none =>
        simp only [lowerProgToX86, optProg, hinst, Option.map_none]
      | some inst =>
        simp only [lowerProgToX86, optProg, hinst, Option.map_some]
        have hstep := concrete_eval_step_agrees p alloc hinj m r x h1 h2 (by omega) inst
        have hpc_next : (evalCX86Inst x (lowerInstToX86 alloc (optInst inst))).1.pc.toNat ≤ x.pc.toNat + 1 := by
          cases optInst inst with
          | movConst d _ | add d _ _ | mulPow2 d _ _ | shlConst d _ _ =>
            cases alloc d <;> (simp only [evalCX86Inst, lowerInstToX86, writeXLoc]; rw [BitVec.toNat_add]; simp; omega)
          | storeMem idx val =>
            simp only [evalCX86Inst, lowerInstToX86]
            split
            · rw [BitVec.toNat_add]; simp; omega
            · exact Nat.le_succ _
          | retVal _ => simp [evalCX86Inst, lowerInstToX86]
        have htail := ih _ _ _ hstep.1 hstep.2.1 (by omega)
        have hev := hstep.2.2
        simp only [htail, hev]

def pipeMirInit : CMirState := ⟨0, fun _ => 0#64, fun _ => 0#64, 4, .running⟩
def pipeRegInit : CRegState := ⟨0, fun _ => 0#64, fun _ => 0#64, fun _ => 0#64, 4, .running⟩
def pipeX86Init (abiOk corruptSpill : Bool) : CX86State :=
  ⟨0#64, fun _ => 0#64,
   if corruptSpill then (fun k => if k == 0 then 999#64 else 0#64) else (fun _ => 0#64),
   fun _ => 0#64, 4, abiOk, .running⟩

def progAt {α : Type} (l : List α) (pc : Nat) : Option α := l[pc]?

/-- **F14 Concrete Pipeline Machine State**: Carries real MIR program, optimized MIR, lowered X86,
    and executes BOTH concrete evaluators on `.execVerified` (ZERO echo shortcut!). -/
structure PipeStepState where
  stage        : Nat -- 0=Mir, 1=Opt, 2=Reg, 3=X86
  origProg     : List CInst
  optProgL     : List CInst
  x86ProgL     : List CX86Inst
  fuel         : Nat
  abiOk        : Bool
  trapped      : Bool
  compiled     : Bool
  corruptSpill : Bool := false
  deriving DecidableEq, Repr

/-- **R3-10 / F14 Genuine Initial State Predicate**: Stage 0 ONLY (`compiled = false`, `trapped = false`, `corruptSpill = false`)! -/
def PipeInit (st : PipeStepState) : Prop :=
  st.stage = 0 ∧ st.compiled = false ∧ st.trapped = false ∧ st.corruptSpill = false ∧ st.fuel < 1000

/-- **R3-10 Acceptance Criterion**: A stage-3 state CANNOT initialize itself as verified! -/
theorem pipe_stage3_cannot_self_init (p : List CInst) :
    ¬ PipeInit ⟨3, p, p, [], 10, true, false, true, false⟩ := by
  intro ⟨hs, _, _, _, _⟩
  cases hs

inductive PipeOp where
  | runOpt
  | runRegAlloc
  | runLowerX86
  | execVerified
  | rejectMalformed
  deriving DecidableEq, Repr

inductive PipeOutcome where
  | okStageDone
  | okVerifiedMatch (v : BitVec 64)
  | errRejected
  | errUnmatchedTrap
  deriving DecidableEq, Repr

def pipeStepFn (st : PipeStepState) : PipeOp → PipeStepState × PipeOutcome
  | .runOpt =>
      if st.stage == 0 && !st.trapped then
        ({ st with stage := 1, optProgL := st.origProg.map optInst }, .okStageDone)
      else (st, .errRejected)
  | .runRegAlloc =>
      if st.stage == 1 && !st.trapped then
        ({ st with stage := 2 }, .okStageDone)
      else (st, .errRejected)
  | .runLowerX86 =>
      if st.stage == 2 && !st.trapped && st.abiOk then
        ({ st with stage := 3, compiled := true, x86ProgL := st.optProgL.map (lowerInstToX86 concreteAlloc) }, .okStageDone)
      else (st, .errRejected)
  | .execVerified =>
      -- Turn-4 F14: Actually execute BOTH concrete MIR & concrete lowered X86 and compare FULL `ExecObs`
      -- (terminal Outcome + ABI bit + EVERY written memory address & written value)!
      if st.stage == 3 && st.compiled && !st.trapped && st.abiOk then
        let mirObs := runCMirFuel st.fuel (progAt st.origProg) pipeMirInit
        let x86Obs := runCX86Fuel st.fuel (progAt st.x86ProgL) (pipeX86Init st.abiOk st.corruptSpill)
        if mirObs != x86Obs then
          ({ st with trapped := true }, .errUnmatchedTrap)
        else match mirObs.outcome with
          | .returned v true => (st, .okVerifiedMatch v)
          | _ => (st, .errRejected)
      else (st, .errRejected)
  | .rejectMalformed =>
      ({ st with compiled := false, trapped := true }, .errRejected)

def PipeStep (s1 s2 : PipeStepState) : Prop :=
  ∃ op, (pipeStepFn s1 op).1 = s2

def PipeWF (st : PipeStepState) : Prop :=
  st.stage ≤ 3 ∧
  st.corruptSpill = false ∧
  st.fuel < 1000 ∧
  (st.stage ≥ 1 → st.optProgL = st.origProg.map optInst) ∧
  (st.compiled = true →
    st.stage = 3 ∧ st.trapped = false ∧ st.abiOk = true ∧
    st.x86ProgL = st.optProgL.map (lowerInstToX86 concreteAlloc))

theorem pipe_init_implies_wf (st : PipeStepState) (hi : PipeInit st) : PipeWF st := by
  rcases hi with ⟨hs, hc, _, hcs, hf⟩
  exact ⟨by omega, hcs, hf, fun h => by omega, fun h => by rw [hc] at h; cases h⟩

private theorem progAt_map {α β : Type} (l : List α) (f : α → β) :
    progAt (l.map f) = fun pc => (progAt l pc).map f := by
  funext pc
  simp [progAt]

/-- **F14 Genuine End-to-End Pipeline Observation Match**:
    Under `PipeWF st`, `execVerified` NEVER emits `.errUnmatchedTrap` — proved directly from
    `runCX86Fuel_eq_runCMirFuel` (the 3-boundary concrete pipeline refinement), NOT by constructor absence! -/
theorem pipe_compiled_never_unmatched_trap (st : PipeStepState) (hwf : PipeWF st) (op : PipeOp) :
    (pipeStepFn st op).2 ≠ .errUnmatchedTrap := by
  rcases hwf with ⟨_, hcs, hfuel, hopt, hcomp⟩
  cases op with
  | runOpt | runRegAlloc | runLowerX86 =>
    simp only [pipeStepFn]; split <;> simp
  | rejectMalformed =>
    simp [pipeStepFn]
  | execVerified =>
    simp only [pipeStepFn]
    by_cases hc : (st.stage == 3 && st.compiled && !st.trapped && st.abiOk) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      rcases hcomp hc.1.1.2 with ⟨hst3, _, habi, hx86⟩
      have hoptEq : st.optProgL = st.origProg.map optInst := hopt (by omega)
      have hxprog : progAt st.x86ProgL = lowerProgToX86 (optProg (progAt st.origProg)) concreteAlloc := by
        rw [hx86, hoptEq, progAt_map, progAt_map]
        rfl
      have hrel1 : (concreteR_reg (optProg (progAt st.origProg)) concreteAlloc concreteAlloc_injective).Rel
          pipeMirInit pipeRegInit := by
        refine ⟨rfl, rfl, rfl, rfl, fun v => ?_⟩
        cases concreteAlloc v <;> rfl
      have hrel2 : (concreteR_x86 (optProg (progAt st.origProg)) concreteAlloc).Rel
          pipeRegInit (pipeX86Init st.abiOk st.corruptSpill) := by
        refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, habi⟩
        funext k; simp [pipeRegInit, pipeX86Init, hcs]
      have hmatch := runCX86Fuel_eq_runCMirFuel st.fuel (progAt st.origProg) concreteAlloc
        concreteAlloc_injective pipeMirInit pipeRegInit (pipeX86Init st.abiOk st.corruptSpill)
        hrel1 hrel2 (by simp [pipeX86Init]; omega)
      rw [hxprog, hmatch]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases (runCMirFuel st.fuel (progAt st.origProg) pipeMirInit).outcome with
      | running => simp
      | trapped _ => simp
      | returned v ok => cases ok <;> simp
    · simp [hc]

/-- **Turn-3 & Turn-4 F14 Sensitivity Counterexamples**:
    1. Corrupting spill slot 0 on a live return register triggers `.errUnmatchedTrap`, AND
    2. Corrupting spill slot 0 on `63a`'s memory-store program `p4 = [.storeMem 1 0, .retVal 1]`
       (where return value is `0` in BOTH, but `mem[0]` is `0` vs `999`!) ALSO triggers `.errUnmatchedTrap`! -/
theorem pipe_corrupt_spill_triggers_unmatched_trap :
    let prog1 : List CInst := [.add 0 0 0, .retVal 0]
    let optP1 := prog1.map optInst
    let x86P1 := optP1.map (lowerInstToX86 concreteAlloc)
    let st1 : PipeStepState := ⟨3, prog1, optP1, x86P1, 10, true, false, true, true⟩
    let prog4 : List CInst := [.storeMem 1 0, .retVal 1]
    let optP4 := prog4.map optInst
    let x86P4 := optP4.map (lowerInstToX86 concreteAlloc)
    let st4 : PipeStepState := ⟨3, prog4, optP4, x86P4, 10, true, false, true, true⟩
    (pipeStepFn st1 .execVerified).2 = .errUnmatchedTrap ∧
    (pipeStepFn st4 .execVerified).2 = .errUnmatchedTrap := by
  decide

/-- **Turn-4 F14 Verification Soundness**: Whenever `pipeStepFn st .execVerified` returns `.okVerifiedMatch v`,
    MIR and lowered X86 agreed on FULL `ExecObs` (exact memory writes, values, traps, return value `v`, and `abiOk = true`)! -/
theorem pipe_exec_verified_implies_obs_eq (st : PipeStepState) (v : BitVec 64)
    (hok : (pipeStepFn st .execVerified).2 = .okVerifiedMatch v) :
    let mirObs := runCMirFuel st.fuel (progAt st.origProg) pipeMirInit
    let x86Obs := runCX86Fuel st.fuel (progAt st.x86ProgL) (pipeX86Init st.abiOk st.corruptSpill)
    mirObs = x86Obs ∧ mirObs.outcome = .returned v true := by
  simp only [pipeStepFn] at hok
  split at hok
  · split at hok
    · cases hok
    · rename_i _ hnotne
      have heq : runCMirFuel st.fuel (progAt st.origProg) pipeMirInit =
          runCX86Fuel st.fuel (progAt st.x86ProgL) (pipeX86Init st.abiOk st.corruptSpill) := by
        cases hcmp : (runCMirFuel st.fuel (progAt st.origProg) pipeMirInit ==
            runCX86Fuel st.fuel (progAt st.x86ProgL) (pipeX86Init st.abiOk st.corruptSpill))
        · simp [bne, hcmp] at hnotne
        · exact beq_iff_eq.mp hcmp
      cases hout : (runCMirFuel st.fuel (progAt st.origProg) pipeMirInit).outcome with
      | running => simp [hout] at hok
      | trapped _ => simp [hout] at hok
      | returned rv ok =>
        cases ok
        · simp [hout] at hok
        · simp [hout] at hok; subst hok; exact ⟨heq, hout⟩
  · cases hok

theorem pipe_step_preserves_wf (s1 s2 : PipeStepState) (hwf : PipeWF s1) (hs : PipeStep s1 s2) :
    PipeWF s2 := by
  rcases hs with ⟨op, heq⟩
  rcases hwf with ⟨hstg, hcs, hfuel, hopt, hcomp⟩
  cases op with
  | runOpt =>
    simp only [pipeStepFn] at heq
    split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      dsimp only at heq; subst heq
      exact ⟨by dsimp only; omega, hcs, hfuel, fun _ => rfl, fun h => by have := (hcomp h).1; omega⟩
    · dsimp only at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
  | runRegAlloc =>
    simp only [pipeStepFn] at heq
    split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      dsimp only at heq; subst heq
      exact ⟨by dsimp only; omega, hcs, hfuel, fun _ => hopt (by omega), fun h => by have := (hcomp h).1; omega⟩
    · dsimp only at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
  | runLowerX86 =>
    simp only [pipeStepFn] at heq
    split at heq
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      dsimp only at heq; subst heq
      exact ⟨by dsimp only; omega, hcs, hfuel, fun _ => hopt (by omega),
        fun _ => ⟨rfl, hc.1.2, hc.2, rfl⟩⟩
    · dsimp only at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
  | execVerified =>
    have hno := pipe_compiled_never_unmatched_trap s1 ⟨hstg, hcs, hfuel, hopt, hcomp⟩ .execVerified
    simp only [pipeStepFn] at heq hno
    split at heq
    · rename_i hc
      simp only [hc, ↓reduceIte] at hno
      split at heq
      · rename_i hne; simp [hne] at hno
      · cases hm : (runCMirFuel s1.fuel (progAt s1.origProg) pipeMirInit).outcome with
        | running => simp [hm] at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
        | trapped _ => simp [hm] at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
        | returned v ok =>
          cases ok <;> (simp [hm] at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩)
    · dsimp only at heq; subst heq; exact ⟨hstg, hcs, hfuel, hopt, hcomp⟩
  | rejectMalformed =>
    simp only [pipeStepFn] at heq; subst heq
    exact ⟨hstg, hcs, hfuel, hopt, fun h => by cases h⟩

#print axioms boundary_star_simulation
-- ============================================================================
-- VER-001 / P1-09 Addition: Multi-Block Branching & Bounded Loop + Memory
-- Concrete 4-Stage End-to-End Compositional Pipeline Refinement (`0 sorry`)
-- ============================================================================

/-- Multi-block CFG instruction set with loads, stores, conditional branches, and backward-edge jumps. -/
inductive CfgMirInst where
  | movConst (dst : Nat) (imm : BitVec 64)
  | add      (dst lhs rhs : Nat)
  | mulPow2  (dst src k : Nat)
  | shlConst (dst src k : Nat)
  | loadMem  (dst idx : Nat)
  | storeMem (idx val : Nat)
  | branchLt (lhs rhs targetPc : Nat)
  | jmp      (targetPc : Nat)
  | retVal   (src : Nat)
  deriving DecidableEq, Repr

def optCfgInst : CfgMirInst → CfgMirInst
  | .mulPow2 d s k => if k < 64 then .shlConst d s k else .mulPow2 d s k
  | i => i

def optCfgProg (p : Nat → Option CfgMirInst) : Nat → Option CfgMirInst :=
  fun pc => (p pc).map optCfgInst

def evalCfgMirInst (st : CMirState) : CfgMirInst → CMirState × List ObsEvent
  | .movConst d imm =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then imm else st.vregs x }, [])
  | .add d l r =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs l + st.vregs r else st.vregs x }, [])
  | .mulPow2 d s k =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs s * ((1#64) <<< (k % 64)) else st.vregs x }, [])
  | .shlConst d s k =>
      ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.vregs s <<< (k % 64) else st.vregs x }, [])
  | .loadMem d idx =>
      let i := (st.vregs idx).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1, vregs := fun x => if x == d then st.mem i else st.vregs x },
         [.memRead (i * 8) 8])
      else
        ({ st with outcome := .trapped 2 }, [])
  | .storeMem idx val =>
      let i := (st.vregs idx).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1, mem := fun x => if x == i then st.vregs val else st.mem x },
         [.memWrite (i * 8) 8 (st.vregs val)])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .branchLt l r tgt =>
      let nextPc := if (st.vregs l).toNat < (st.vregs r).toNat then tgt else st.pc + 1
      ({ st with pc := nextPc }, [])
  | .jmp tgt =>
      ({ st with pc := tgt }, [])
  | .retVal src =>
      ({ st with outcome := .returned (st.vregs src) true }, [])

def cfgMirLTS (p : Nat → Option CfgMirInst) : LTS CMirState where
  step s1 ev s2 := s1.outcome = .running ∧ ∃ inst, p s1.pc = some inst ∧ evalCfgMirInst s1 inst = (s2, ev)
  outcome s := s.outcome

def evalCfgRegInst (alloc : Nat → RegLoc) (st : CRegState) : CfgMirInst → CRegState × List ObsEvent
  | .movConst d imm => ({ writeLoc st (alloc d) imm with pc := st.pc + 1 }, [])
  | .add d l r => ({ writeLoc st (alloc d) (readLoc st (alloc l) + readLoc st (alloc r)) with pc := st.pc + 1 }, [])
  | .mulPow2 d s k => ({ writeLoc st (alloc d) (readLoc st (alloc s) * ((1#64) <<< (k % 64))) with pc := st.pc + 1 }, [])
  | .shlConst d s k => ({ writeLoc st (alloc d) (readLoc st (alloc s) <<< (k % 64)) with pc := st.pc + 1 }, [])
  | .loadMem d idx =>
      let i := (readLoc st (alloc idx)).toNat
      if i < st.len then
        ({ writeLoc st (alloc d) (st.mem i) with pc := st.pc + 1 }, [.memRead (i * 8) 8])
      else
        ({ st with outcome := .trapped 2 }, [])
  | .storeMem idx val =>
      let i := (readLoc st (alloc idx)).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1, mem := fun x => if x == i then readLoc st (alloc val) else st.mem x },
         [.memWrite (i * 8) 8 (readLoc st (alloc val))])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .branchLt l r tgt =>
      let nextPc := if (readLoc st (alloc l)).toNat < (readLoc st (alloc r)).toNat then tgt else st.pc + 1
      ({ st with pc := nextPc }, [])
  | .jmp tgt => ({ st with pc := tgt }, [])
  | .retVal src => ({ st with outcome := .returned (readLoc st (alloc src)) true }, [])

def cfgRegLTS (p : Nat → Option CfgMirInst) (alloc : Nat → RegLoc) : LTS CRegState where
  step s1 ev s2 := s1.outcome = .running ∧ ∃ inst, p s1.pc = some inst ∧ evalCfgRegInst alloc s1 inst = (s2, ev)
  outcome s := s.outcome

inductive CfgX86Inst where
  | movImm   (dst : RegLoc) (imm : BitVec 64)
  | addLoc   (dst lhs rhs : RegLoc)
  | mulLoc   (dst src : RegLoc) (k : Nat)
  | shlLoc   (dst src : RegLoc) (k : Nat)
  | loadLoc  (dst idx : RegLoc)
  | storeLoc (idx val : RegLoc)
  | jltLoc   (lhs rhs : RegLoc) (targetPc : BitVec 64)
  | jmpPc    (targetPc : BitVec 64)
  | retLoc   (src : RegLoc)
  deriving DecidableEq, Repr

def lowerCfgInstToX86 (alloc : Nat → RegLoc) : CfgMirInst → CfgX86Inst
  | .movConst d imm => .movImm (alloc d) imm
  | .add d l r => .addLoc (alloc d) (alloc l) (alloc r)
  | .mulPow2 d s k => .mulLoc (alloc d) (alloc s) k
  | .shlConst d s k => .shlLoc (alloc d) (alloc s) k
  | .loadMem d idx => .loadLoc (alloc d) (alloc idx)
  | .storeMem idx val => .storeLoc (alloc idx) (alloc val)
  | .branchLt l r tgt => .jltLoc (alloc l) (alloc r) (BitVec.ofNat 64 tgt)
  | .jmp tgt => .jmpPc (BitVec.ofNat 64 tgt)
  | .retVal src => .retLoc (alloc src)

def lowerCfgProgToX86 (p : Nat → Option CfgMirInst) (alloc : Nat → RegLoc) : Nat → Option CfgX86Inst :=
  fun pc => (p pc).map (lowerCfgInstToX86 alloc)

def evalCfgX86Inst (st : CX86State) : CfgX86Inst → CX86State × List ObsEvent
  | .movImm d imm => ({ writeXLoc st d imm with pc := st.pc + 1#64 }, [])
  | .addLoc d l r => ({ writeXLoc st d (readXLoc st l + readXLoc st r) with pc := st.pc + 1#64 }, [])
  | .mulLoc d s k => ({ writeXLoc st d (readXLoc st s * ((1#64) <<< (k % 64))) with pc := st.pc + 1#64 }, [])
  | .shlLoc d s k => ({ writeXLoc st d (readXLoc st s <<< (k % 64)) with pc := st.pc + 1#64 }, [])
  | .loadLoc d idx =>
      let i := (readXLoc st idx).toNat
      if i < st.len then
        ({ writeXLoc st d (st.mem i) with pc := st.pc + 1#64 }, [.memRead (i * 8) 8])
      else
        ({ st with outcome := .trapped 2 }, [])
  | .storeLoc idx val =>
      let i := (readXLoc st idx).toNat
      if i < st.len then
        ({ st with pc := st.pc + 1#64, mem := fun x => if x == i then readXLoc st val else st.mem x },
         [.memWrite (i * 8) 8 (readXLoc st val)])
      else
        ({ st with outcome := .trapped 1 }, [])
  | .jltLoc l r tgt =>
      let nextPc := if (readXLoc st l).toNat < (readXLoc st r).toNat then tgt else st.pc + 1#64
      ({ st with pc := nextPc }, [])
  | .jmpPc tgt => ({ st with pc := tgt }, [])
  | .retLoc src => ({ st with outcome := .returned (readXLoc st src) st.calleeOk }, [])

def cfgX86LTS (p : Nat → Option CfgX86Inst) : LTS CX86State where
  step s1 ev s2 :=
    s1.outcome = .running ∧ s1.pc.toNat + 1 < 18446744073709551616 ∧
    ∃ inst, p s1.pc.toNat = some inst ∧ evalCfgX86Inst s1 inst = (s2, ev)
  outcome s := s.outcome

private theorem evalCfgMirInst_opt_eq (st : CMirState) (inst : CfgMirInst) :
    evalCfgMirInst st (optCfgInst inst) = evalCfgMirInst st inst := by
  cases inst with
  | movConst _ _ | add _ _ _ | shlConst _ _ _ | loadMem _ _ | storeMem _ _
  | branchLt _ _ _ | jmp _ | retVal _ => rfl
  | mulPow2 d s k =>
    by_cases hk : k < 64
    · simp only [optCfgInst, hk, ↓reduceIte, evalCfgMirInst, Nat.mod_eq_of_lt hk]
      congr 1; congr 1; funext x
      split
      · apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      · rfl
    · simp [optCfgInst, hk]

def cfgR_opt (p : Nat → Option CfgMirInst) :
    BoundaryRefinement (cfgMirLTS p) (cfgMirLTS (optCfgProg p)) where
  Rel m o := m = o
  sim_step := by
    intro s t1 ev t2 hrel hstep; subst hrel
    rcases hstep with ⟨hrun, oinst, hpc, heval⟩
    simp only [optCfgProg, Option.map_eq_some_iff] at hpc
    rcases hpc with ⟨minst, hmpc, rfl⟩
    rw [evalCfgMirInst_opt_eq] at heval
    exact ⟨t2, StarTrace.single ⟨hrun, minst, hmpc, heval⟩, rfl⟩
  outcome_match := by intro s t h; subst h; rfl

def cfgR_reg (p : Nat → Option CfgMirInst) (alloc : Nat → RegLoc)
    (hinj : ∀ u v, alloc u = alloc v → u = v) :
    BoundaryRefinement (cfgMirLTS p) (cfgRegLTS p alloc) where
  Rel m r := m.pc = r.pc ∧ m.mem = r.mem ∧ m.len = r.len ∧ m.outcome = r.outcome ∧
             ∀ v, m.vregs v = readLoc r (alloc v)
  sim_step := by
    intro m r1 ev r2 ⟨hpc, hmem, hlen, hout, hregs⟩ ⟨hrun, inst, hfetch, heval⟩
    have hmrun : m.outcome = .running := hout.trans hrun
    have hmfetch : p m.pc = some inst := hpc.symm ▸ hfetch
    cases inst with
    | movConst d imm =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.movConst d imm)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      refine ⟨by simp [evalCfgMirInst, hpc], by simp [evalCfgMirInst, hmem], by simp [evalCfgMirInst, hlen],
              by simp [evalCfgMirInst, hout], fun v => by simpa [evalCfgMirInst] using writeLoc_read_agree hinj hregs d imm v⟩
    | add d l r =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.add d l r)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      refine ⟨by simp [evalCfgMirInst, hpc], by simp [evalCfgMirInst, hmem], by simp [evalCfgMirInst, hlen],
              by simp [evalCfgMirInst, hout], fun v => by
                simpa [evalCfgMirInst, hregs l, hregs r] using writeLoc_read_agree hinj hregs d (readLoc r1 (alloc l) + readLoc r1 (alloc r)) v⟩
    | mulPow2 d s k =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.mulPow2 d s k)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      refine ⟨by simp [evalCfgMirInst, hpc], by simp [evalCfgMirInst, hmem], by simp [evalCfgMirInst, hlen],
              by simp [evalCfgMirInst, hout], fun v => by
                simpa [evalCfgMirInst, hregs s] using writeLoc_read_agree hinj hregs d (readLoc r1 (alloc s) * ((1#64) <<< (k % 64))) v⟩
    | shlConst d s k =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.shlConst d s k)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      refine ⟨by simp [evalCfgMirInst, hpc], by simp [evalCfgMirInst, hmem], by simp [evalCfgMirInst, hlen],
              by simp [evalCfgMirInst, hout], fun v => by
                simpa [evalCfgMirInst, hregs s] using writeLoc_read_agree hinj hregs d (readLoc r1 (alloc s) <<< (k % 64)) v⟩
    | loadMem d idx =>
      simp only [evalCfgRegInst] at heval
      by_cases hlt : (readLoc r1 (alloc idx)).toNat < r1.len
      · simp only [hlt, ↓reduceIte] at heval; injection heval with hr2 hev; subst hr2 hev
        have hltm : (m.vregs idx).toNat < m.len := by rw [hregs idx, hlen]; exact hlt
        have hmir : evalCfgMirInst m (.loadMem d idx) =
            ({ m with pc := m.pc + 1, vregs := fun x => if x == d then m.mem (m.vregs idx).toNat else m.vregs x },
             [.memRead ((m.vregs idx).toNat * 8) 8]) := by simp [evalCfgMirInst, hltm]
        refine ⟨_, StarTrace.single ⟨hmrun, _, hmfetch, by rw [hmir, hregs idx]⟩, ?_⟩
        refine ⟨by simp [hpc], by simp [hmem], by simp [hlen], by simp [hout], fun v => ?_⟩
        simpa [hmem, hregs idx] using writeLoc_read_agree hinj hregs d (r1.mem (readLoc r1 (alloc idx)).toNat) v
      · simp only [hlt, ↓reduceIte] at heval; injection heval with hr2 hev; subst hr2 hev
        have hltm : ¬ (m.vregs idx).toNat < m.len := by rw [hregs idx, hlen]; exact hlt
        have hmir : evalCfgMirInst m (.loadMem d idx) = ({ m with outcome := .trapped 2 }, []) := by
          simp [evalCfgMirInst, hltm]
        refine ⟨_, StarTrace.single ⟨hmrun, _, hmfetch, hmir⟩, ?_⟩
        exact ⟨hpc, hmem, hlen, rfl, hregs⟩
    | storeMem idx val =>
      simp only [evalCfgRegInst] at heval
      by_cases hlt : (readLoc r1 (alloc idx)).toNat < r1.len
      · simp only [hlt, ↓reduceIte] at heval; injection heval with hr2 hev; subst hr2 hev
        have hltm : (m.vregs idx).toNat < m.len := by rw [hregs idx, hlen]; exact hlt
        have hmir : evalCfgMirInst m (.storeMem idx val) =
            ({ m with pc := m.pc + 1, mem := fun x => if x == (m.vregs idx).toNat then m.vregs val else m.mem x },
             [.memWrite ((m.vregs idx).toNat * 8) 8 (m.vregs val)]) := by simp [evalCfgMirInst, hltm]
        refine ⟨_, StarTrace.single ⟨hmrun, _, hmfetch, by rw [hmir, hregs idx, hregs val]⟩, ?_⟩
        refine ⟨by simp [hpc], by funext x; simp [hmem, hregs idx, hregs val], hlen, hout, hregs⟩
      · simp only [hlt, ↓reduceIte] at heval; injection heval with hr2 hev; subst hr2 hev
        have hltm : ¬ (m.vregs idx).toNat < m.len := by rw [hregs idx, hlen]; exact hlt
        have hmir : evalCfgMirInst m (.storeMem idx val) = ({ m with outcome := .trapped 1 }, []) := by
          simp [evalCfgMirInst, hltm]
        refine ⟨_, StarTrace.single ⟨hmrun, _, hmfetch, hmir⟩, ?_⟩
        exact ⟨hpc, hmem, hlen, rfl, hregs⟩
    | branchLt l r tgt =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.branchLt l r tgt)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      refine ⟨by dsimp [evalCfgMirInst]; rw [hregs l, hregs r, hpc], hmem, hlen, hout, hregs⟩
    | jmp tgt =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.jmp tgt)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      exact ⟨rfl, hmem, hlen, hout, hregs⟩
    | retVal src =>
      simp only [evalCfgRegInst] at heval; injection heval with hr2 hev; subst hr2 hev
      refine ⟨(evalCfgMirInst m (.retVal src)).1, StarTrace.single ⟨hmrun, _, hmfetch, rfl⟩, ?_⟩
      exact ⟨hpc, hmem, hlen, by dsimp [evalCfgMirInst]; rw [hregs src], hregs⟩
  outcome_match := by intro m r h; exact h.2.2.2.1

private theorem optCfgProg_branchLt_bound (p : Nat → Option CfgMirInst)
    (hb : ∀ pc l r tgt, p pc = some (.branchLt l r tgt) → tgt < 18446744073709551616) :
    ∀ pc l r tgt, optCfgProg p pc = some (.branchLt l r tgt) → tgt < 18446744073709551616 := by
  intro pc l r tgt h
  simp only [optCfgProg, Option.map_eq_some_iff] at h
  rcases h with ⟨i, hi, heq⟩
  cases i with
  | mulPow2 _ _ k =>
    by_cases hk : k < 64 <;> simp [optCfgInst, hk] at heq
  | branchLt l' r' tgt' =>
    simp only [optCfgInst] at heq; injection heq with _ _ ht; subst ht; exact hb pc l' r' tgt' hi
  | movConst _ _ | add _ _ _ | shlConst _ _ _ | loadMem _ _ | storeMem _ _ | jmp _ | retVal _ =>
    simp only [optCfgInst] at heq; cases heq

private theorem optCfgProg_jmp_bound (p : Nat → Option CfgMirInst)
    (hb : ∀ pc tgt, p pc = some (.jmp tgt) → tgt < 18446744073709551616) :
    ∀ pc tgt, optCfgProg p pc = some (.jmp tgt) → tgt < 18446744073709551616 := by
  intro pc tgt h
  simp only [optCfgProg, Option.map_eq_some_iff] at h
  rcases h with ⟨i, hi, heq⟩
  cases i with
  | mulPow2 _ _ k =>
    by_cases hk : k < 64 <;> simp [optCfgInst, hk] at heq
  | jmp tgt' =>
    simp only [optCfgInst] at heq; injection heq with ht; subst ht; exact hb pc tgt' hi
  | movConst _ _ | add _ _ _ | shlConst _ _ _ | loadMem _ _ | storeMem _ _ | branchLt _ _ _ | retVal _ =>
    simp only [optCfgInst] at heq; cases heq

def cfgR_x86 (p : Nat → Option CfgMirInst) (alloc : Nat → RegLoc)
    (htgt_bound : ∀ pc l r tgt, p pc = some (.branchLt l r tgt) → tgt < 18446744073709551616)
    (hjmp_bound : ∀ pc tgt, p pc = some (.jmp tgt) → tgt < 18446744073709551616) :
    BoundaryRefinement (cfgRegLTS p alloc) (cfgX86LTS (lowerCfgProgToX86 p alloc)) where
  Rel r x := r.pc = x.pc.toNat ∧ r.phys = x.phys ∧ r.spills = x.spills ∧
             r.mem = x.mem ∧ r.len = x.len ∧ r.outcome = x.outcome ∧ x.calleeOk = true
  sim_step := by
    intro r x1 ev x2 ⟨hpc, hph, hsp, hmem, hlen, hout, hcal⟩ ⟨hrun, hpc_ov, xinst, xfetch, xeval⟩
    simp only [lowerCfgProgToX86, Option.map_eq_some_iff] at xfetch
    rcases xfetch with ⟨inst, rfetch, rfl⟩
    have hr_run : r.outcome = .running := hout.trans hrun
    have hr_fetch : p r.pc = some inst := hpc.symm ▸ rfetch
    have hrl : ∀ loc, readLoc r loc = readXLoc x1 loc := fun loc => by cases loc <;> simp [readLoc, readXLoc, hph, hsp]
    have hpc1 : (x1.pc + 1#64).toNat = x1.pc.toNat + 1 := by
      simp [BitVec.toNat_add]; omega
    cases inst with
    | movConst d imm =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.movConst d imm)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      simp only [evalCfgRegInst]; cases alloc d <;> simp [writeLoc, writeXLoc, hpc, hpc1, hph, hsp, hmem, hlen, hout, hcal]
    | add d l r' =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.add d l r')).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      have hv : readLoc r (alloc l) + readLoc r (alloc r') = readXLoc x1 (alloc l) + readXLoc x1 (alloc r') := by rw [hrl, hrl]
      simp only [evalCfgRegInst, hv]; cases alloc d <;> simp [writeLoc, writeXLoc, hpc, hpc1, hph, hsp, hmem, hlen, hout, hcal]
    | mulPow2 d s k =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.mulPow2 d s k)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      have hv : readLoc r (alloc s) * ((1#64) <<< (k % 64)) = readXLoc x1 (alloc s) * ((1#64) <<< (k % 64)) := by rw [hrl]
      simp only [evalCfgRegInst, hv]; cases alloc d <;> simp [writeLoc, writeXLoc, hpc, hpc1, hph, hsp, hmem, hlen, hout, hcal]
    | shlConst d s k =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.shlConst d s k)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      have hv : readLoc r (alloc s) <<< (k % 64) = readXLoc x1 (alloc s) <<< (k % 64) := by rw [hrl]
      simp only [evalCfgRegInst, hv]; cases alloc d <;> simp [writeLoc, writeXLoc, hpc, hpc1, hph, hsp, hmem, hlen, hout, hcal]
    | loadMem d idx =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval
      by_cases hlt : (readXLoc x1 (alloc idx)).toNat < x1.len
      · simp only [hlt, ↓reduceIte] at xeval; injection xeval with hx2 hev; subst hx2 hev
        have hltr : (readLoc r (alloc idx)).toNat < r.len := by rw [hrl, hlen]; exact hlt
        have hreg : evalCfgRegInst alloc r (.loadMem d idx) =
            ({ writeLoc r (alloc d) (r.mem (readLoc r (alloc idx)).toNat) with pc := r.pc + 1 },
             [.memRead ((readLoc r (alloc idx)).toNat * 8) 8]) := by simp [evalCfgRegInst, hltr]
        refine ⟨_, StarTrace.single ⟨hr_run, _, hr_fetch, by rw [hreg, hrl]⟩, ?_⟩
        rw [hmem]
        cases alloc d <;> simp [writeLoc, writeXLoc, hpc, hpc1, hph, hsp, hmem, hlen, hout, hcal]
      · simp only [hlt, ↓reduceIte] at xeval; injection xeval with hx2 hev; subst hx2 hev
        have hltr : ¬ (readLoc r (alloc idx)).toNat < r.len := by rw [hrl, hlen]; exact hlt
        have hreg : evalCfgRegInst alloc r (.loadMem d idx) = ({ r with outcome := .trapped 2 }, []) := by
          simp [evalCfgRegInst, hltr]
        refine ⟨_, StarTrace.single ⟨hr_run, _, hr_fetch, hreg⟩, ?_⟩
        exact ⟨hpc, hph, hsp, hmem, hlen, rfl, hcal⟩
    | storeMem idx val =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval
      by_cases hlt : (readXLoc x1 (alloc idx)).toNat < x1.len
      · simp only [hlt, ↓reduceIte] at xeval; injection xeval with hx2 hev; subst hx2 hev
        have hltr : (readLoc r (alloc idx)).toNat < r.len := by rw [hrl, hlen]; exact hlt
        have hreg : evalCfgRegInst alloc r (.storeMem idx val) =
            ({ r with pc := r.pc + 1, mem := fun x => if x == (readLoc r (alloc idx)).toNat then readLoc r (alloc val) else r.mem x },
             [.memWrite ((readLoc r (alloc idx)).toNat * 8) 8 (readLoc r (alloc val))]) := by simp [evalCfgRegInst, hltr]
        refine ⟨_, StarTrace.single ⟨hr_run, _, hr_fetch, by rw [hreg, hrl, hrl]⟩, ?_⟩
        refine ⟨by rw [hpc, hpc1], hph, hsp, by funext x; simp [hmem, hrl], hlen, hout, hcal⟩
      · simp only [hlt, ↓reduceIte] at xeval; injection xeval with hx2 hev; subst hx2 hev
        have hltr : ¬ (readLoc r (alloc idx)).toNat < r.len := by rw [hrl, hlen]; exact hlt
        have hreg : evalCfgRegInst alloc r (.storeMem idx val) = ({ r with outcome := .trapped 1 }, []) := by
          simp [evalCfgRegInst, hltr]
        refine ⟨_, StarTrace.single ⟨hr_run, _, hr_fetch, hreg⟩, ?_⟩
        exact ⟨hpc, hph, hsp, hmem, hlen, rfl, hcal⟩
    | branchLt l r' tgt =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.branchLt l r' tgt)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      have hb := htgt_bound x1.pc.toNat l r' tgt rfetch
      have htb : (BitVec.ofNat 64 tgt).toNat = tgt := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      by_cases hcmp : (readXLoc x1 (alloc l)).toNat < (readXLoc x1 (alloc r')).toNat
      · refine ⟨by dsimp [evalCfgRegInst]; rw [hrl, hrl]; simp [hcmp, htb], hph, hsp, hmem, hlen, hout, hcal⟩
      · refine ⟨by dsimp [evalCfgRegInst]; rw [hrl, hrl]; simp [hcmp, hpc, hpc1], hph, hsp, hmem, hlen, hout, hcal⟩
    | jmp tgt =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.jmp tgt)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      have hb := hjmp_bound x1.pc.toNat tgt rfetch
      have htb : (BitVec.ofNat 64 tgt).toNat = tgt := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact ⟨by dsimp [evalCfgRegInst]; exact htb.symm, hph, hsp, hmem, hlen, hout, hcal⟩
    | retVal src =>
      simp only [lowerCfgInstToX86, evalCfgX86Inst] at xeval; injection xeval with hx2 hev; subst hx2 hev
      refine ⟨(evalCfgRegInst alloc r (.retVal src)).1, StarTrace.single ⟨hr_run, _, hr_fetch, rfl⟩, ?_⟩
      exact ⟨hpc, hph, hsp, hmem, hlen, by dsimp [evalCfgRegInst]; rw [hrl, hcal], hcal⟩
  outcome_match := by intro r x h; exact h.2.2.2.2.2.1

/-- **P1-09 Multi-Block Loop & Memory End-to-End 4-Stage Compositional Pipeline Soundness**:
    Extends `concrete_pipeline_e2e_soundness` to multi-block CFG programs with conditional branches,
    backward-edge loops, memory loads & stores, strength reduction inside loop bodies, and spill-aware RegAlloc! -/
theorem concrete_multiblock_loop_pipeline_soundness
    (p : Nat → Option CfgMirInst)
    (alloc : Nat → RegLoc) (hinj : ∀ u v, alloc u = alloc v → u = v)
    (htgt_bound : ∀ pc l r tgt, p pc = some (.branchLt l r tgt) → tgt < 18446744073709551616)
    (hjmp_bound : ∀ pc tgt, p pc = some (.jmp tgt) → tgt < 18446744073709551616)
    (m0 : CMirState) (r0 : CRegState) (x0 x : CX86State) (evs : List ObsEvent)
    (hr : (cfgR_reg (optCfgProg p) alloc hinj).Rel m0 r0)
    (hx : (cfgR_x86 (optCfgProg p) alloc (optCfgProg_branchLt_bound p htgt_bound) (optCfgProg_jmp_bound p hjmp_bound)).Rel r0 x0)
    (hxtrace : StarTrace (cfgX86LTS (lowerCfgProgToX86 (optCfgProg p) alloc)) x0 evs x) :
    ∃ m, StarTrace (cfgMirLTS p) m0 evs m ∧ (cfgMirLTS p).outcome m = (cfgX86LTS (lowerCfgProgToX86 (optCfgProg p) alloc)).outcome x :=
  pipeline_end_to_end_star_refinement
    (cfgMirLTS p) (cfgMirLTS (optCfgProg p)) (cfgRegLTS (optCfgProg p) alloc)
    (cfgX86LTS (lowerCfgProgToX86 (optCfgProg p) alloc))
    (cfgR_opt p) (cfgR_reg (optCfgProg p) alloc hinj)
    (cfgR_x86 (optCfgProg p) alloc (optCfgProg_branchLt_bound p htgt_bound) (optCfgProg_jmp_bound p hjmp_bound))
    rfl hr hx hxtrace

#print axioms concrete_multiblock_loop_pipeline_soundness

#print axioms pipeline_end_to_end_star_refinement
#print axioms pipeline_unmatched_trap_impossible
#print axioms pipeline_return_or_abi_mismatch_impossible
#print axioms concrete_pipeline_e2e_soundness
#print axioms concrete_corrupt_spill_breaks_refinement
#print axioms runCX86Fuel_eq_runCMirFuel
#print axioms pipe_stage3_cannot_self_init
#print axioms pipe_init_implies_wf
#print axioms pipe_step_preserves_wf
#print axioms pipe_compiled_never_unmatched_trap
#print axioms pipe_corrupt_spill_triggers_unmatched_trap

end RaisinFormal.PipelineRefinement
