import Specs.StateMachines
import Specs.LeanEquivSuperset
import Specs.X86Refinement
import Specs.TypedCoverage
import Specs.V03Soundness
import Specs.V04Soundness
import Specs.V05Soundness

/-!
SPDX-License-Identifier: LicenseRef-MITNC-1.0

# Executable Lean 4.29 Shared-Corpus Conformance Runner (`VER-003`)

Invoked via `lake env lean --run Specs/ConformanceRunner.lean` by native Rust
`raisin-verify conformance`. Reads line-oriented TSV fixtures from stdin and executes
the EXACT Lean 4.29 specification functions (`dbmDecideQuery`, `evalBvOp`, `checkedNatBin`,
`shiftCore`/`substCore`, `cfgStepFn`, `arenaStepFn`, `arenaResetThroughAlias`,
`checkArenaInoutExcl`, `provLeaseStepFn`, `rangesOverlap`, `guardedVecCopy`), printing
one canonical `RESULT\t<id>\t<verdict>` line per input so Rust verifies 100% bit-for-bit
equivalence across Rust and Lean.
-/

open RaisinFormal.StateMachines
open RaisinFormal.LeanEquivSuperset
open RaisinFormal.X86Refinement
open RaisinFormal.V03Soundness
open RaisinFormal.V04Soundness
open RaisinFormal.V05Soundness

private def parseIntStr (s : String) : Option Int :=
  s.trimAscii.toString.toInt?

private def parseNatStr (s : String) : Option Nat :=
  s.trimAscii.toString.toNat?

private def parseEdges (s : String) : Option (List RaisinFormal.StateMachines.DbmEdge) := do
  let t := s.trimAscii.toString
  if t.isEmpty || t == "-" then return []
  let parts := t.splitOn ";"
  let mut acc : List RaisinFormal.StateMachines.DbmEdge := []
  for p in parts do
    let q := p.trimAscii.toString
    if q.isEmpty then continue
    let fs := q.splitOn ","
    match fs with
    | [su, sv, sc] =>
        let u ← parseNatStr su
        let v ← parseNatStr sv
        let c ← parseIntStr sc
        acc := acc ++ [⟨u, v, c⟩]
    | _ => failure
  return acc

private def verdictStr : DbmVerdict → String
  | .entailed => "entailed"
  | .notEntailed => "not_entailed"
  | .inconsistent => "inconsistent"
  | .unknownOverflow => "unknown_overflow"

private def parseBvOp : String → Option BvOp
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "and" => some .and
  | "or"  => some .or
  | "xor" => some .xor
  | "shl" => some .shl
  | "shr" => some .shr
  | _     => none

/-- One-step β/ζ/Nat/BV head reduction mirroring `raisin_tt::kernel.rs` WHNF on closed test terms. -/
private def whnfFuel : Nat → CoreTerm → CoreTerm
  | 0, t => t
  | fuel + 1, t =>
      match t with
      | .app f a =>
          match whnfFuel fuel f with
          | .lam _ body => whnfFuel fuel (substCore 0 a body)
          | f' => .app f' a
      | .letE _ v body => whnfFuel fuel (substCore 0 v body)
      | .natBin op l r =>
          let l' := whnfFuel fuel l
          let r' := whnfFuel fuel r
          match l', r' with
          | .natLit a, .natLit b =>
              match checkedNatBin op a b with
              | some res => .natLit res
              | none => .natBin op l' r'
          | _, _ => .natBin op l' r'
      | .bvBin w op l r =>
          let l' := whnfFuel fuel l
          let r' := whnfFuel fuel r
          match l', r' with
          | .bvLit w1 a, .bvLit w2 b =>
              if w1 == w && w2 == w && (w == 32 || w == 64) then
                let res :=
                  if w == 32 then (evalBvOp op (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)).toNat
                  else (evalBvOp op (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat
                .bvLit w res
              else .bvBin w op l' r'
          | _, _ => .bvBin w op l' r'
      | other => other

private def coreTermKey : CoreTerm → String
  | .sort u => s!"sort:{u}"
  | .bvar i => s!"bvar:{i}"
  | .const s => s!"const:{s}"
  | .natLit n => s!"nat:{n}"
  | .bvLit w v => s!"bv{w}:{v}"
  | .natBin _ _ _ => "natbin_sym"
  | .lam _ b => s!"lam({coreTermKey b})"
  | .pi d b => s!"pi({coreTermKey d},{coreTermKey b})"
  | .app f a => s!"app({coreTermKey f},{coreTermKey a})"
  | _ => "other"

/-- Evaluate named nested-binder shift/subst/WHNF/closedness conformance cases identically to Rust. -/
private def runTtCase (name : String) : String :=
  match name with
  | "beta_id_nat" =>
      -- (λ x. x) 42 ~> 42
      coreTermKey (whnfFuel 16 (.app (.lam (.const "Nat") (.bvar 0)) (.natLit 42)))
  | "beta_nested_const_k" =>
      -- ((λ x. λ y. x) 7) 99 ~> 7 (tests shiftCore inside substCore under binder!)
      let kTerm := CoreTerm.lam (.const "Nat") (.lam (.const "Nat") (.bvar 1))
      coreTermKey (whnfFuel 16 (.app (.app kTerm (.natLit 7)) (.natLit 99)))
  | "beta_nested_capture_avoid" =>
      -- (λ x. λ y. x + y) (bvar 0) under depth 1: subst 0 (bvar 0) into (λ y. (bvar 1) + (bvar 0))
      -- must shift replacement (bvar 0) -> (bvar 1) under λ y, producing λ y. (bvar 1) + (bvar 0)
      let inner := CoreTerm.lam (.const "Nat") (.natBin .add (.bvar 1) (.bvar 0))
      let res := substCore 0 (.bvar 0) inner
      match res with
      | .lam _ (.natBin .add (.bvar 1) (.bvar 0)) => "capture_avoid_ok"
      | _ => "capture_avoid_bad"
  | "let_nested_add" =>
      -- let x = 13 in let y = x + 5 in y * 2 ~> 36
      let t := CoreTerm.letE (.const "Nat") (.natLit 13)
        (.letE (.const "Nat") (.natBin .add (.bvar 0) (.natLit 5))
          (.natBin .mul (.bvar 0) (.natLit 2)))
      coreTermKey (whnfFuel 16 t)
  | "nat_overflow_symbolic" =>
      -- U64_MAX + 1 must NOT saturate; stays symbolic `natbin_sym`!
      coreTermKey (whnfFuel 16 (.natBin .add (.natLit U64_MAX) (.natLit 1)))
  | "nat_sub_saturating" =>
      -- 3 - 10 in Nat = 0
      coreTermKey (whnfFuel 16 (.natBin .sub (.natLit 3) (.natLit 10)))
  | "bv32_beta_xor_self" =>
      -- (λ x : BV32. x ^ x) 0xDEADBEEF ~> bv32:0
      let f := CoreTerm.lam (.const "BitVec32") (.bvBin 32 .xor (.bvar 0) (.bvar 0))
      coreTermKey (whnfFuel 16 (.app f (.bvLit 32 0xDEADBEEF)))
  | "bv64_beta_shl_mask" =>
      -- (λ x : BV64. x <<< 65) 3 ~> bv64:6
      let f := CoreTerm.lam (.const "BitVec64") (.bvBin 64 .shl (.bvar 0) (.bvLit 64 65))
      coreTermKey (whnfFuel 16 (.app f (.bvLit 64 3)))
  | "closed_bvar_rejected" =>
      if isClosedAt 0 (.bvar 0) then "closed" else "open_rejected"
  | "closed_lam_accepted" =>
      if isClosedAt 0 (.lam (.sort 0) (.bvar 0)) then "closed_ok" else "open_rejected"
  | "closed_nested_free_rejected" =>
      if isClosedAt 0 (.lam (.sort 0) (.bvar 1)) then "closed" else "open_rejected"
  | "shift_cutoff_preserves_bound" =>
      -- shiftCore 2 1 (λ. (bvar 0) (bvar 1)) = λ. (bvar 0) (bvar 3)
      match shiftCore 2 1 (.lam (.sort 0) (.app (.bvar 0) (.bvar 1))) with
      | .lam _ (.app (.bvar 0) (.bvar 1)) => "bound_1_stays_under_cutoff2"
      | _ => "unexpected"
  | _ => "unknown_tt_case"

private def runCfgCase (fields : List String) : String :=
  match fields with
  | ["mul4", lo1, hi1, lo2, hi2] =>
      match parseIntStr lo1, parseIntStr hi1, parseIntStr lo2, parseIntStr hi2 with
      | some a1, some b1, some a2, some b2 =>
          let st : CfgState := ⟨⟨a1, b1⟩, (0 < a1 || b1 < 0), true, false, false⟩
          let (st', out) := cfgStepFn st (.mul4 ⟨a2, b2⟩)
          match out with
          | .okStep => s!"ok:{st'.iv.lo}:{st'.iv.hi}:{st'.nonzero}"
          | .errOverflow => "err_overflow"
          | _ => "err_other"
      | _, _, _, _ => "parse_err"
  | ["div", lo1, hi1, dlo, dhi] =>
      match parseIntStr lo1, parseIntStr hi1, parseIntStr dlo, parseIntStr dhi with
      | some a1, some b1, some d1, some d2 =>
          let st : CfgState := ⟨⟨a1, b1⟩, (0 < a1 || b1 < 0), true, false, false⟩
          match (cfgStepFn st (.signedDiv ⟨d1, d2⟩)).2 with
          | .okStep => "ok"
          | .errDivTrap => "err_div_trap"
          | _ => "err_other"
      | _, _, _, _ => "parse_err"
  | _ => "unknown_cfg"

private def runArenaCase (fields : List String) : String :=
  match fields with
  | ["phys_alloc", baseS, capS, bytesS] =>
      match parseNatStr baseS, parseNatStr capS, parseNatStr bytesS with
      | some base, some cap, some bytes =>
          let st : ArenaState := ⟨1, cap, 0, 0, 0, [], base⟩
          let (st', out) := arenaStepFn st (.alloc bytes false)
          match out with
          | .okAlloc h => s!"ok:{h.base}:{st'.cursor}:{(base + h.base) % 64}"
          | .errCapOverflow => "err_cap_overflow"
          | _ => "err_other"
      | _, _, _ => "parse_err"
  | ["alias_reset", aidS, aliasIdS] =>
      match parseNatStr aidS, parseNatStr aliasIdS with
      | some aid, some alId =>
          let st0 : ArenaState := ⟨aid, 4096, 0, 0, 0, [], 0⟩
          match arenaStepFn st0 (.alloc 64 false) with
          | (st1, .okAlloc h) =>
              let (st2, _) := arenaResetThroughAlias st1 [alId]
              match (arenaStepFn st2 (.access h)).2 with
              | .okAccess => "ok_access"
              | .errInvalidOrStaleHandle => "err_uaf"
              | _ => "err_other"
          | _ => "alloc_fail"
      | _, _ => "parse_err"
  | ["inout_excl", aS, bS, aiS, biS] =>
      match parseNatStr aS, parseNatStr bS with
      | some a, some b =>
          let ok := checkArenaInoutExcl a b (aiS == "1") (biS == "1")
          if ok then "ok" else "err_dup_inout"
      | _, _ => "parse_err"
  | _ => "unknown_arena"

private def runOverlapCase (fields : List String) : String :=
  match fields with
  | [srcS, dstS, nS] =>
      match parseNatStr srcS, parseNatStr dstS, parseNatStr nS with
      | some src, some dst, some n =>
          let ov := rangesOverlap src dst n
          let init : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (i * 7 + 3)
          let mGuarded := guardedVecCopy src dst n init
          let mSeq := seqCopyLoop src dst n init
          let allMatch := (List.range 64).all (fun k => mGuarded k == mSeq k)
          let checksum := (List.range 64).foldl (fun acc k => acc ^^^ (mGuarded k).toNat) 0
          s!"ov={ov}:match={allMatch}:xor={checksum}"
      | _, _, _ => "parse_err"
  | _ => "unknown_overlap"

private def runV03Case (fields : List String) : String :=
  match fields with
  | ["subslice", genS, parGenS, parLoS, parLenS, ebS, parMutS, parAlS, loS, hiS, wantMutS] =>
      match parseNatStr genS, parseNatStr parGenS, parseNatStr parLoS, parseNatStr parLenS,
            parseNatStr ebS, parseNatStr loS, parseNatStr hiS with
      | some ag, some pg, some plo, some plen, some eb, some lo, some hi =>
          let parent : SubSliceView := ⟨1, plo, plen, eb, pg, parMutS == "1", parAlS == "1"⟩
          match v03MkSubSlice ag parent lo hi (wantMutS == "1") with
          | .ok sub => s!"ok:{sub.lo}:{sub.len}:{sub.aligned64}:{sub.isMut}"
          | .errOob => "err_oob"
          | .errStale => "err_stale"
          | .errImmut => "err_immut"
      | _, _, _, _, _, _, _ => "parse_err"
  | ["alias", r1S, lo1S, len1S, r2S, lo2S, len2S, in1S, in2S] =>
      match parseNatStr r1S, parseNatStr lo1S, parseNatStr len1S,
            parseNatStr r2S, parseNatStr lo2S, parseNatStr len2S with
      | some r1, some lo1, some len1, some r2, some lo2, some len2 =>
          let a : SubSliceView := ⟨r1, lo1, len1, 4, 0, in1S == "1", false⟩
          let b : SubSliceView := ⟨r2, lo2, len2, 4, 0, in2S == "1", false⟩
          if v03CheckCallAlias a b (in1S == "1") (in2S == "1") then "ok" else "err_alias"
      | _, _, _, _, _, _ => "parse_err"
  | ["enum_match", numVS, hasWildS, tagS, payloadS, armsS] =>
      match parseNatStr numVS, parseNatStr tagS, parseIntStr payloadS with
      | some numV, some tag, some pay =>
          let arms : List MatchArm :=
            (armsS.splitOn ";").filterMap (fun s =>
              match s.splitOn "," with
              | [ts, ks] =>
                  match parseNatStr ts, parseIntStr ks with
                  | some t, some k => some ⟨t, k⟩
                  | _, _ => none
              | _ => none)
          let wild : Option Int := if hasWildS == "1" then some 0 else none
          let exh := v03IsExhaustiveMatch numV arms wild
          let res := match v03EvalMatch arms wild ⟨tag, pay⟩ with
                     | some r => toString r
                     | none => "none"
          s!"exh={exh}:res={res}"
      | _, _, _ => "parse_err"
  | ["regalloc", caseName] =>
      match caseName with
      | "valid_spill_syscall" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 4⟩, .reg regRbx), (⟨1, 1, 4⟩, .spill 0), (⟨2, 2, 4⟩, .spill 1)]
            [(2, syscallClobbers)]
          if ok then "ok" else "err"
      | "overlap_same_reg" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 3⟩, .reg regRbx), (⟨1, 1, 3⟩, .reg regRbx)] []
          if ok then "ok" else "err"
      | "overlap_same_spill" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 3⟩, .spill 0), (⟨1, 1, 3⟩, .spill 0)] []
          if ok then "ok" else "err"
      | "rcx_across_syscall" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 3⟩, .reg regRcx), (⟨1, 1, 3⟩, .reg regRax)] [(1, syscallClobbers)]
          if ok then "ok" else "err"
      | "r11_across_syscall" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 3⟩, .reg regR11)] [(1, syscallClobbers)]
          if ok then "ok" else "err"
      | "rdx_across_call" =>
          let ok := v03CheckLinearScan
            [(⟨0, 0, 3⟩, .reg regRdx)] [(1, callClobbers)]
          if ok then "ok" else "err"
      | _ => "unknown_regalloc"
  | ["boot_perm", cpuS, symsS] =>
      match parseNatStr cpuS with
      | some cpu =>
          let syms := (symsS.splitOn ",").filterMap parseNatStr
          let out := v03CanonEmitElf syms cpu
          String.intercalate "," (out.map toString)
      | none => "parse_err"
  | _ => "unknown_v03"

private def runV04Case (fields : List String) : String :=
  match fields with
  | ["inout_check", argsS] =>
      let args : List InoutArg :=
        (argsS.splitOn ";").filterMap (fun s =>
          match s.splitOn "," with
          | [vidS, mutS, lvS, inS] =>
              match parseNatStr vidS with
              | some vid => some ⟨vid, mutS == "1", lvS == "1", inS == "1"⟩
              | none => none
          | _ => none)
      match v04CheckInoutCall args with
      | .ok => "ok"
      | .errNotLvalue => "err_not_lvalue"
      | .errImmut => "err_immut"
      | .errDupAlias => "err_dup_alias"
  | ["inout_kill", vidS, targetsS] =>
      match parseNatStr vidS with
      | some vid =>
          let targets := (targetsS.splitOn ",").filterMap parseNatStr
          let f0 : CallerBoundsFact := ⟨vid, 0, 4, true⟩
          let f1 := v04KillFactAcrossInout f0 targets
          if f1.valid then "valid" else "killed"
      | none => "parse_err"
  | ["hygiene", curModS, qualS, name, symsS] =>
      match parseNatStr curModS with
      | some curMod =>
          let qualMod : Option Nat := if qualS == "-" then none else parseNatStr qualS
          let tbl : List ModSym :=
            (symsS.splitOn ";").filterMap (fun s =>
              match s.splitOn "," with
              | [mS, nS, vS] =>
                  match parseNatStr mS, parseIntStr vS with
                  | some m, some v => some ⟨m, nS, v⟩
                  | _, _ => none
              | _ => none)
          let coll := v04HasScopedCollision tbl
          let res := match v04ResolveScoped curMod tbl qualMod name with
                     | some v => toString v
                     | none => "none"
          s!"coll={coll}:val={res}"
      | none => "parse_err"
  | ["or_match", numVS, hasWildS, tagS, payloadS, armsS] =>
      match parseNatStr numVS, parseNatStr tagS, parseIntStr payloadS with
      | some numV, some tag, some pay =>
          let arms : List OrArm :=
            (armsS.splitOn ";").filterMap (fun s =>
              match s.splitOn ":" with
              | [tagsS, kS] =>
                  match parseIntStr kS with
                  | some k =>
                      let tags := (tagsS.splitOn ",").filterMap parseNatStr
                      some ⟨tags, k⟩
                  | none => none
              | _ => none)
          let wild : Option Int := if hasWildS == "1" then some 0 else none
          let exh := v04IsOrExhaustive numV arms wild
          let res := match v04EvalOrMatch arms wild tag pay with
                     | some r => toString r
                     | none => "none"
          s!"exh={exh}:res={res}"
      | _, _, _ => "parse_err"
  | ["os_tui", effS, opS, agS, bgS, mutS] =>
      match parseNatStr agS, parseNatStr bgS with
      | some ag, some bg =>
          let eff : V04Effect := if effS == "io" then .io else .pure
          let op : V04OsOp :=
            match opS with
            | "monotonic_ms" => .monotonicMs
            | "sleep_ms" => .sleepMs
            | "stdin_read_timeout" => .stdinReadTimeout
            | _ => .stdinRaw
          match v04CheckOsCall eff op ag bg (mutS == "1") with
          | .ok => "ok"
          | .errEffect => "err_effect"
          | .errStaleBuf => "err_stale_buf"
          | .errImmutBuf => "err_immut_buf"
      | _, _ => "parse_err"
  | _ => "unknown_v04"

private def runV05Case (fields : List String) : String :=
  match fields with
  | ["byte_rt", wS, offS, valS] =>
      match parseNatStr wS, parseNatStr offS, parseNatStr valS with
      | some 2, some off, some v =>
          let m0 : Nat → BitVec 8 := fun _ => 0#8
          let m1 := writeU16LEFromU32 m0 off (BitVec.ofNat 32 v)
          toString (readU16LEAsU32 m1 off).toNat
      | some 4, some off, some v =>
          let m0 : Nat → BitVec 8 := fun _ => 0#8
          let m1 := writeU32LE m0 off (BitVec.ofNat 32 v)
          toString (readU32LE m1 off).toNat
      | some 8, some off, some v =>
          let m0 : Nat → BitVec 8 := fun _ => 0#8
          let m1 := writeU64LE m0 off (BitVec.ofNat 64 v)
          toString (readU64LE m1 off).toNat
      | _, _, _ => "parse_err"
  | ["byte_disj", w1S, off1S, v1S, w2S, off2S, v2S] =>
      let parseBw : String → Option ByteWidth
        | "2" => some .w2
        | "4" => some .w4
        | "8" => some .w8
        | _   => none
      match parseBw w1S, parseNatStr off1S, parseNatStr v1S,
            parseBw w2S, parseNatStr off2S, parseNatStr v2S with
      | some bw1, some o1, some v1, some bw2, some o2, some v2 =>
          let m0 : Nat → BitVec 8 := fun _ => 0#8
          let m1 := writeLEWidth bw1 m0 o1 (BitVec.ofNat 64 v1)
          let m2 := writeLEWidth bw2 m1 o2 (BitVec.ofNat 64 v2)
          let got := (readLEWidth bw1 m2 o1).toNat
          let exp := (readLEWidth bw1 m1 o1).toNat
          s!"preserved={got == exp}:val={got}"
      | _, _, _, _, _, _ => "parse_err"
  | ["byte_bounds", offS, lenS, widthS] =>
      match parseNatStr offS, parseNatStr lenS, parseNatStr widthS with
      | some off, some len, some width =>
          let safe := v05CheckByteBounds off len width
          let naive := v05NaiveWrapBoundsU64 off len width
          s!"safe={safe}:naive={naive}"
      | _, _, _ => "parse_err"
  | ["bitrot", dirS, bitsS, valS, kS] =>
      match parseNatStr bitsS, parseNatStr valS, parseNatStr kS with
      | some 32, some v, some k =>
          let x := BitVec.ofNat 32 v
          if dirS == "l" then
            let hw := rotl32 x k
            let sw := swRotl32 x k
            s!"{hw.toNat}:sw_match={hw == sw}"
          else
            let hw := rotr32 x k
            let sw := swRotr32 x k
            s!"{hw.toNat}:sw_match={hw == sw}"
      | some 64, some v, some k =>
          let x := BitVec.ofNat 64 v
          if dirS == "l" then
            let hw := rotl64 x k
            let sw := swRotl64 x k
            s!"{hw.toNat}:sw_match={hw == sw}"
          else
            let hw := rotr64 x k
            let sw := swRotr64 x k
            s!"{hw.toNat}:sw_match={hw == sw}"
      | _, _, _ => "parse_err"
  | ["mmsg_batch", bufS, strideS, cntS, lensLenS, peersLenS, pktsS] =>
      match parseNatStr bufS, parseNatStr strideS, parseNatStr cntS,
            parseNatStr lensLenS, parseNatStr peersLenS with
      | some bufLen, some stride, some cnt, some lensLen, some peersLen =>
          let pkts := if pktsS == "-" then [] else (pktsS.splitOn ",").filterMap parseNatStr
          if v05CheckMmsgBatch bufLen stride cnt lensLen peersLen pkts then "ok" else "err_einval"
      | _, _, _, _, _ => "parse_err"
  | ["op_check", effS, opS, agS, bgS, mutS, bndS] =>
      let parseOp : String → Option V05Op
        | "byte_load_le"  => some .byteLoadLe
        | "byte_store_le" => some .byteStoreLe
        | "bit_rot"       => some .bitRot
        | "monotonic_ns"  => some .monotonicNs
        | "udp_bind"      => some .udpBind
        | "udp_local_port"=> some .udpLocalPort
        | "udp_sendto"    => some .udpSendTo
        | "udp_recvfrom"  => some .udpRecvFrom
        | "udp_sendmmsg"  => some .udpSendMmsg
        | "udp_recvmmsg"  => some .udpRecvMmsg
        | "udp_poll"      => some .udpPoll
        | "fd_close"      => some .fdClose
        | "fork"          => some .fork
        | "waitpid"       => some .waitPid
        | _               => none
      match parseOp opS, parseNatStr agS, parseNatStr bgS with
      | some op, some ag, some bg =>
          let eff : V05Effect := if effS == "io" then .io else .pure
          match v05CheckOp eff op ag bg (mutS == "1") (bndS == "1") with
          | .ok => "ok"
          | .errEffect => "err_effect"
          | .errImmutSlice => "err_immut_slice"
          | .errStaleBuf => "err_stale_buf"
          | .errBounds => "err_bounds"
      | _, _, _ => "parse_err"
  | _ => "unknown_v05"

private def processLine (line : String) : String :=
  let fs := line.splitOn "\t"
  match fs with
  | "DBM" :: id :: aS :: bS :: limS :: edgeS :: _ =>
      match parseNatStr aS, parseNatStr bS, parseIntStr limS, parseEdges edgeS with
      | some a, some b, some lim, some es =>
          s!"RESULT\t{id}\t{verdictStr (dbmDecideQuery es a b lim)}"
      | _, _, _, _ => s!"RESULT\t{id}\tparse_err"
  | "BV" :: id :: wS :: opS :: aS :: bS :: _ =>
      match parseNatStr wS, parseBvOp opS, parseNatStr aS, parseNatStr bS with
      | some 32, some op, some a, some b =>
          let r := (evalBvOp op (BitVec.ofNat 32 a) (BitVec.ofNat 32 b)).toNat
          s!"RESULT\t{id}\t{r}"
      | some 64, some op, some a, some b =>
          let r := (evalBvOp op (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat
          s!"RESULT\t{id}\t{r}"
      | _, _, _, _ => s!"RESULT\t{id}\tparse_err"
  | "TT" :: id :: caseName :: _ =>
      s!"RESULT\t{id}\t{runTtCase caseName}"
  | "SM_CFG" :: id :: rest =>
      s!"RESULT\t{id}\t{runCfgCase rest}"
  | "SM_ARENA" :: id :: rest =>
      s!"RESULT\t{id}\t{runArenaCase rest}"
  | "SM_OVF" :: id :: rest =>
      s!"RESULT\t{id}\t{runOverlapCase rest}"
  | "V03" :: id :: rest =>
      s!"RESULT\t{id}\t{runV03Case rest}"
  | "V04" :: id :: rest =>
      s!"RESULT\t{id}\t{runV04Case rest}"
  | "V05" :: id :: rest =>
      s!"RESULT\t{id}\t{runV05Case rest}"
  | _ => ""

def main : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty then continue
    let out := processLine line
    if !out.isEmpty then
      IO.println out
