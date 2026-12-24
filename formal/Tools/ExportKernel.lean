-- SPDX-License-Identifier: LicenseRef-MITNC-1.0
import Lean

/-!
# Lean 4.29 Kernel Environment Exporter (`formal/Tools/ExportKernel.lean`)

Dumps the exact safe topological transitive closure of any compiled Lean 4.29 module
(e.g., `Specs.V07Soundness`) in standard `lean4export` DAG format (`0.1.0`) for
independent verification by the pure-`.rsn` freestanding kernel checker `raisin-lean`.
-/

open Lean

namespace RaisinExport

structure ExpState where
  env       : Environment
  nameIds   : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity 16384
  nextName  : Nat := 1
  levelIds  : Std.HashMap Level Nat := Std.HashMap.emptyWithCapacity 256
  nextLevel : Nat := 1
  exprIds   : Std.HashMap Expr Nat := Std.HashMap.emptyWithCapacity 262144
  nextExpr  : Nat := 0
  emitted   : NameHashSet := {}
  inStack   : NameHashSet := {}
  lines     : Array String := #[]
  declCount : Nat := 0

abbrev ExpM := StateT ExpState IO

def isSafeConst (ci : ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo v  => !v.isUnsafe
  | .defnInfo v   => v.safety == .safe
  | .thmInfo _    => true
  | .opaqueInfo v => !v.isUnsafe
  | .quotInfo _   => true
  | .inductInfo v => !v.isUnsafe
  | .ctorInfo v   => !v.isUnsafe
  | .recInfo v    => !v.isUnsafe

def emitLine (s : String) : ExpM Unit :=
  modify fun st => { st with lines := st.lines.push s }

partial def internName (n : Name) : ExpM Nat := do
  match n with
  | .anonymous => return 0
  | _ =>
    if let some id := (← get).nameIds[n]? then return id
    match n with
    | .str p s =>
      if s.contains '\n' || s.contains '\r' then
        throw (IO.userError s!"line-injection newline in Name.str: {n}")
      let pid ← internName p
      let id := (← get).nextName
      modify fun st => { st with nextName := id + 1, nameIds := st.nameIds.insert n id }
      emitLine s!"{id} #NS {pid} {s}"
      return id
    | .num p k =>
      let pid ← internName p
      let id := (← get).nextName
      modify fun st => { st with nextName := id + 1, nameIds := st.nameIds.insert n id }
      emitLine s!"{id} #NI {pid} {k}"
      return id
    | .anonymous => return 0

partial def internLevel (l : Level) : ExpM Nat := do
  match l with
  | .zero => return 0
  | _ =>
    if let some id := (← get).levelIds[l]? then return id
    match l with
    | .succ u =>
      let uid ← internLevel u
      let id := (← get).nextLevel
      modify fun st => { st with nextLevel := id + 1, levelIds := st.levelIds.insert l id }
      emitLine s!"{id} #US {uid}"
      return id
    | .max u v =>
      let uid ← internLevel u
      let vid ← internLevel v
      let id := (← get).nextLevel
      modify fun st => { st with nextLevel := id + 1, levelIds := st.levelIds.insert l id }
      emitLine s!"{id} #UM {uid} {vid}"
      return id
    | .imax u v =>
      let uid ← internLevel u
      let vid ← internLevel v
      let id := (← get).nextLevel
      modify fun st => { st with nextLevel := id + 1, levelIds := st.levelIds.insert l id }
      emitLine s!"{id} #UIM {uid} {vid}"
      return id
    | .param n =>
      let nid ← internName n
      let id := (← get).nextLevel
      modify fun st => { st with nextLevel := id + 1, levelIds := st.levelIds.insert l id }
      emitLine s!"{id} #UP {nid}"
      return id
    | _ => throw (IO.userError s!"unsupported level mvar in kernel export: {l}")

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def bytesToHexSpaced (bs : ByteArray) : String := Id.run do
  let mut out := ""
  for i in [0:bs.size] do
    let b := bs[i]!
    let hi := hexDigit (b >>> 4)
    let lo := hexDigit (b &&& 0x0F)
    if i > 0 then out := out.push ' '
    out := (out.push hi).push lo
  return out

def biStr : BinderInfo → String
  | .default        => "#BD"
  | .implicit       => "#BI"
  | .strictImplicit => "#BS"
  | .instImplicit   => "#BC"

partial def internExpr (e : Expr) : ExpM Nat := do
  -- Strip transparent MData wrappers so expr DAG stays compact
  let e := e.consumeMData
  if let some id := (← get).exprIds[e]? then return id
  let id ← match e with
    | .bvar idx =>
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EV {idx}"
      pure id
    | .sort u =>
      let uid ← internLevel u
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #ES {uid}"
      pure id
    | .const n ls =>
      let nid ← internName n
      let lids ← ls.mapM internLevel
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      let lstr := String.intercalate " " (lids.map toString)
      if lids.isEmpty then emitLine s!"{id} #EC {nid}"
      else emitLine s!"{id} #EC {nid} {lstr}"
      pure id
    | .app f a =>
      let fid ← internExpr f
      let aid ← internExpr a
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EA {fid} {aid}"
      pure id
    | .lam n d b bi =>
      let nid ← internName n
      let did ← internExpr d
      let bid ← internExpr b
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EL {biStr bi} {nid} {did} {bid}"
      pure id
    | .forallE n d b bi =>
      let nid ← internName n
      let did ← internExpr d
      let bid ← internExpr b
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EP {biStr bi} {nid} {did} {bid}"
      pure id
    | .letE n ty val body _ =>
      let nid ← internName n
      let tid ← internExpr ty
      let vid ← internExpr val
      let bid ← internExpr body
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EZ {nid} {tid} {vid} {bid}"
      pure id
    | .proj s idx inner =>
      let sid ← internName s
      let iid ← internExpr inner
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #EJ {sid} {idx} {iid}"
      pure id
    | .lit (.natVal k) =>
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      emitLine s!"{id} #ELN {k}"
      pure id
    | .lit (.strVal s) =>
      let id := (← get).nextExpr
      modify fun st => { st with nextExpr := id + 1, exprIds := st.exprIds.insert e id }
      let hex := bytesToHexSpaced s.toUTF8
      if hex.isEmpty then emitLine s!"{id} #ELS"
      else emitLine s!"{id} #ELS {hex}"
      pure id
    | _ => throw (IO.userError s!"unsupported expr node in kernel export: {e}")
  return id

def collectExprConsts (e : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut stack : Array Expr := #[e]
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    let cur := cur.consumeMData
    if seen.contains cur then continue
    seen := seen.insert cur
    match cur with
    | .const n _ => out := out.push n
    | .app f a => stack := stack.push a; stack := stack.push f
    | .lam _ d b _ => stack := stack.push b; stack := stack.push d
    | .forallE _ d b _ => stack := stack.push b; stack := stack.push d
    | .letE _ t v b _ => stack := stack.push b; stack := stack.push v; stack := stack.push t
    | .proj s _ inner => out := out.push s; stack := stack.push inner
    | _ => pure ()
  return out

def familyRecs (env : Environment) (headInd : Name) (all : List Name) (m : Name) (numNested : Nat) : Array Name := Id.run do
  let mut recs : Array Name := #[]
  let r0 := mkRecName m
  if let some (.recInfo rv) := env.find? r0 then
    if rv.all == all then recs := recs.push r0
  if m == headInd then
    for i in [1 : numNested + 1] do
      let ri := Name.mkStr headInd s!"rec_{i}"
      if let some (.recInfo rv) := env.find? ri then
        if rv.all == all then recs := recs.push ri
  return recs

def familyMembers (env : Environment) (indName : Name) : Array Name := Id.run do
  let some (.inductInfo iv) := env.find? indName | return #[indName]
  let headInd := iv.all.headD indName
  let mut mem : Array Name := #[]
  for m in iv.all do mem := mem.push m
  for m in iv.all do
    if let some (.inductInfo miv) := env.find? m then
      for c in miv.ctors do mem := mem.push c
  for m in iv.all do
    if let some (.inductInfo miv) := env.find? m then
      for r in familyRecs env headInd iv.all m miv.numNested do mem := mem.push r
  return mem

def joinNats (xs : List Nat) : String :=
  String.intercalate " " (xs.map toString)

def emitUpSuffix (upIds : List Nat) : String :=
  if upIds.isEmpty then "" else " " ++ joinNats upIds

partial def exportDecl (n : Name) : ExpM Unit := do
  if (← get).emitted.contains n then return
  if (← get).inStack.contains n then return
  let env := (← get).env
  let some ci := env.find? n | throw (IO.userError s!"missing constant {n}")
  if !isSafeConst ci then
    throw (IO.userError s!"unsafe/partial constant reached in safe export: {n}")

  -- Inductive / Ctor / Rec are emitted together as one atomic sealed family block!
  match ci with
  | .ctorInfo cv => exportDecl cv.induct; return
  | .recInfo rv  =>
    match rv.all with
    | head :: _ => exportDecl head; return
    | [] => throw (IO.userError s!"empty rec.all on {n}")
  | .inductInfo iv =>
    let headInd := iv.all.headD n
    if headInd != n then exportDecl headInd; return
    let fam := familyMembers env headInd
    let mut famSet : NameHashSet := {}
    for m in fam do famSet := famSet.insert m
    modify fun st => { st with inStack := fam.foldl (fun s x => s.insert x) st.inStack }
    -- Export all external dependencies outside this inductive family first
    for m in fam do
      if let some mci := env.find? m then
        for dep in collectExprConsts mci.type do
          if !famSet.contains dep then exportDecl dep
        if let .recInfo mrv := mci then
          for rule in mrv.rules do
            if !famSet.contains rule.ctor then exportDecl rule.ctor
            for dep in collectExprConsts rule.rhs do
              if !famSet.contains dep then exportDecl dep
    -- Emit #IND_BEGIN <num_ind> <num_ctor> <num_rec>, then all #IND, #CTOR, #REC, then #IND_END
    let mut indList : Array (Name × InductiveVal) := #[]
    let mut ctorList : Array (Name × ConstructorVal) := #[]
    let mut recList : Array (Name × RecursorVal) := #[]
    for m in fam do
      match env.find? m with
      | some (.inductInfo x) => indList := indList.push (m, x)
      | some (.ctorInfo x)   => ctorList := ctorList.push (m, x)
      | some (.recInfo x)    => recList := recList.push (m, x)
      | _ => pure ()
    emitLine s!"#IND_BEGIN {indList.size} {ctorList.size} {recList.size}"
    for (mn, x) in indList do
      let nid ← internName mn
      let tid ← internExpr x.type
      let allIds ← x.all.mapM internName
      let ctorIds ← x.ctors.mapM internName
      let upIds ← x.levelParams.mapM internName
      let isRec := if x.isRec then 1 else 0
      let isNested := if x.isNested then 1 else 0
      let isRefl := if x.isReflexive then 1 else 0
      emitLine s!"#IND {nid} {tid} {x.numParams} {x.numIndices} {isRec} {isNested} {isRefl} {allIds.length}{emitUpSuffix allIds} {ctorIds.length}{emitUpSuffix ctorIds}{emitUpSuffix upIds}"
    for (mn, x) in ctorList do
      let nid ← internName mn
      let tid ← internExpr x.type
      let indId ← internName x.induct
      let upIds ← x.levelParams.mapM internName
      emitLine s!"#CTOR {nid} {tid} {indId} {x.cidx} {x.numParams} {x.numFields}{emitUpSuffix upIds}"
    for (mn, x) in recList do
      let nid ← internName mn
      let tid ← internExpr x.type
      let allIds ← x.all.mapM internName
      let upIds ← x.levelParams.mapM internName
      let isK := if x.k then 1 else 0
      let mut ruleParts : List String := []
      for r in x.rules do
        let cnid ← internName r.ctor
        let rhsid ← internExpr r.rhs
        ruleParts := ruleParts ++ [s!"{cnid} {r.nfields} {rhsid}"]
      let rStr := if ruleParts.isEmpty then "" else " " ++ String.intercalate " " ruleParts
      emitLine s!"#REC {nid} {tid} {x.numParams} {x.numIndices} {x.numMotives} {x.numMinors} {isK} {allIds.length}{emitUpSuffix allIds} {x.rules.length}{rStr}{emitUpSuffix upIds}"
    emitLine "#IND_END"
    modify fun st => {
      st with
      emitted := fam.foldl (fun s x => s.insert x) st.emitted
      declCount := st.declCount + fam.size
    }
    return
  | _ => pure ()

  modify fun st => { st with inStack := st.inStack.insert n }
  for dep in collectExprConsts ci.type do exportDecl dep
  match ci with
  | .defnInfo v   => for dep in collectExprConsts v.value do exportDecl dep
  | .thmInfo v    => for dep in collectExprConsts v.value do exportDecl dep
  | .opaqueInfo v => for dep in collectExprConsts v.value do exportDecl dep
  | .quotInfo _   =>
    -- Ensure all 4 Quot decls are emitted cleanly once `Quot` is needed; `Eq` is required for `Quot.lift`!
    exportDecl `Eq
  | _ => pure ()

  if (← get).emitted.contains n then return
  let nid ← internName n
  let tid ← internExpr ci.type
  let upIds ← ci.levelParams.mapM internName
  match ci with
  | .axiomInfo _ =>
    emitLine s!"#AX {nid} {tid}{emitUpSuffix upIds}"
  | .defnInfo v =>
    let vid ← internExpr v.value
    let hStr := match v.hints with
      | .opaque => "O"
      | .abbrev => "A"
      | .regular h => s!"R {h}"
    emitLine s!"#DEF {nid} {tid} {vid} {hStr}{emitUpSuffix upIds}"
  | .thmInfo v =>
    let vid ← internExpr v.value
    emitLine s!"#THM {nid} {tid} {vid}{emitUpSuffix upIds}"
  | .opaqueInfo v =>
    let vid ← internExpr v.value
    emitLine s!"#OPQ {nid} {tid} {vid}{emitUpSuffix upIds}"
  | .quotInfo v =>
    let qk : Nat := match v.kind with
      | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3
    emitLine s!"#QUOT {nid} {tid} {qk}{emitUpSuffix upIds}"
  | _ => pure ()
  modify fun st => { st with emitted := st.emitted.insert n, declCount := st.declCount + 1 }

end RaisinExport

def main (args : List String) : IO UInt32 := do
  match args with
  | [modStr, outPath, prefixFilter] =>
    initSearchPath (← findSysroot)
    let modName := modStr.toName
    let env ← importModules #[{ module := modName }] {}
    let mut roots : Array Name := #[]
    -- Pre-seed canonical literal & kernel primitives first
    for prim in [`Nat, `Bool, `List, `Char, `String, `String.ofList, `Char.ofNat, `Eq, `Iff, `Nonempty] do
      if (env.find? prim).isSome then roots := roots.push prim
    roots := env.constants.fold (init := roots) fun acc n ci =>
      if n.toString.startsWith prefixFilter && RaisinExport.isSafeConst ci then acc.push n else acc
    let st0 : RaisinExport.ExpState := { env := env, lines := #["0.1.0"] }
    let act : RaisinExport.ExpM Unit := do
      for r in roots do RaisinExport.exportDecl r
    let (_, st1) ← act.run st0
    let content := String.intercalate "\n" st1.lines.toList ++ "\n"
    IO.FS.writeFile outPath content
    IO.println s!"EXPORT_OK mod={modStr} decls={st1.declCount} names={st1.nextName} levels={st1.nextLevel} exprs={st1.nextExpr} bytes={content.utf8ByteSize}"
    return 0
  | _ =>
    IO.eprintln "Usage: lake env lean --run Tools/ExportKernel.lean <ModuleName> <out.export> <NamePrefix>"
    return 2
