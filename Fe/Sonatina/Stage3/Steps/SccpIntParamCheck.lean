import Fe.Sonatina.Stage3.Steps.SccpAliasCheck

/-!
# Lightweight `SccpIntParam` checker definitions

Pure executable definitions for interprocedural integer-parameter + integer-phi propagation in
`sccp_fold`: proves that `i256` parameters (and `i256` phis) that only ever receive non-pointer
integers are in the integer class `StoFwd.IntEnv`, justifying `i256` algebraic identities
(`mul x 1`, `shl 0 x`, `shr 0 x`, `sar 0 x`, `evm_udiv x 1`) via `SccpAlias.identityInt`.

Zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.SccpIntParam

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp aliasOpM mapFunc mapFuncM)
open Fe.Sonatina.Stage3.Place.SccpAlias (identityInt intIdR dropLost)

/-- Per-function boolean mask of parameter positions guaranteed to hold `.int 256 _` (non-pointer). -/
abbrev IntParamTable := List (String × List Bool)

/-- Whether parameter `i` of function `g` is required by `IP` to be a 256-bit integer. -/
def ipAt (IP : IntParamTable) (g : String) (i : Nat) : Bool :=
  match IP.lookup g with
  | some bs => (bs[i]?).getD false
  | none => false

/-- A phi whose result is guaranteed to be a 256-bit integer: declared `i256` and every incoming
    operand is an immediate or in `C`. -/
def intPhiOk (C : Nat → Bool) (φ : Phi) : Bool :=
  decide (φ.ty = .int 256) && φ.incoming.all fun (o, _) => StoFwd.intOp C o

/-- Closure check for an integer class `C` on `f` seeded by parameter predicate `ip` (no `narrowCast`
    needed: `StoFwd.intInst` already covers `zext`/`sext`/`trunc` without requiring `hPre`). -/
def intOkP (ip : Nat → Bool) (C : Nat → Bool) (f : HFunc) : Bool :=
  f.params.zipIdx.all (fun (p, i) => !C p.1 || (ip i && decide (p.2 = .int 256))) &&
  f.blocks.all fun b =>
    b.phis.all (fun φ => !C φ.dst || intPhiOk C φ) &&
    b.body.all fun s =>
      s.dsts.all (fun d => !C d.1) ||
        (s.dsts.length == 1 && s.dsts.all (·.2 == .int 256) && StoFwd.intInst C s.inst)

/-- One fixpoint pass growing the integer class `C` on `f` over phis and `StoFwd.intInst` statements. -/
def classStepP (f : HFunc) (C : Steps.NatMap Unit) : Steps.NatMap Unit × Bool :=
  let stepPhi (acc : Steps.NatMap Unit × Bool) (φ : Phi) : Steps.NatMap Unit × Bool :=
    if (acc.1.find? φ.dst).isNone && intPhiOk (fun y => (acc.1.find? y).isSome) φ then
      (acc.1.insert φ.dst (), true)
    else acc
  let stepStmt (acc : Steps.NatMap Unit × Bool) (s : HStmt) : Steps.NatMap Unit × Bool :=
    match s.dsts with
    | [(x, .int 256)] =>
      if (acc.1.find? x).isNone && StoFwd.intInst (fun y => (acc.1.find? y).isSome) s.inst then
        (acc.1.insert x (), true)
      else acc
    | _ => acc
  f.blocks.foldl (fun acc b => b.body.foldl stepStmt (b.phis.foldl stepPhi acc)) (C, false)

/-- Iterate `classStepP` up to `n` rounds. -/
def classFixP (f : HFunc) : Nat → Steps.NatMap Unit → Steps.NatMap Unit
  | 0, C => C
  | n + 1, C => match classStepP f C with
    | (C', true) => classFixP f n C'
    | (_, false) => C

/-- Seed map of `i256` parameters of `f` accepted by `ip`. -/
def seedParams (ip : Nat → Bool) (f : HFunc) : Steps.NatMap Unit :=
  f.params.zipIdx.foldl (fun m (p, i) =>
    if ip i && decide (p.2 = .int 256) then m.insert p.1 () else m) .empty

/-- Computed integer class `C` for `f` given parameter predicate `ip` (guaranteed closed by `intOkP`). -/
def classOfP (ip : Nat → Bool) (f : HFunc) : Nat → Bool :=
  let fuel := f.blocks.foldl (fun n b => n + b.phis.length + b.body.length) 1
  let M := classFixP f fuel (seedParams ip f)
  let C : Nat → Bool := fun x => (M.find? x).isSome
  if intOkP ip C f then C else fun _ => false

theorem intOkP_none (ip : Nat → Bool) (f : HFunc) : intOkP ip (fun _ => false) f = true := by
  unfold intOkP
  simp

theorem intOkP_classOfP (ip : Nat → Bool) (f : HFunc) : intOkP ip (classOfP ip f) f = true := by
  unfold classOfP
  dsimp only
  split
  · assumption
  · exact intOkP_none ip f

/-- An operand guaranteed to evaluate to `.int 256 _` under `StoFwd.IntEnv C`: a 256-bit
    immediate or a variable in `C`. -/
def intOp256 (C : Nat → Bool) : Operand → Bool
  | .var x => C x
  | .imm 256 _ => true
  | .imm _ _ => false

/-- Every `call callee args` in `f` passes an `intOp256 C` argument at every position required by `IP`. -/
def callsOkP (IP : IntParamTable) (C : Nat → Bool) (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.all fun s =>
    match s.inst with
    | .base (.call callee args) =>
      match IP.lookup callee with
      | none => true
      | some bs => bs.zipIdx.all fun (req, i) => !req || (args[i]?).any (intOp256 C)
    | _ => true

/-- Fast check of `callsOkP`: first tries the empty class `fun _ => false` (zero fixpoint work for
    callers that only pass immediates or never call a function in `IP`), falling back to `classOfP`. -/
def callsOkAny (IP : IntParamTable) (f : HFunc) : Bool :=
  callsOkP IP (fun _ => false) f || callsOkP IP (classOfP (ipAt IP f.name) f) f

/-- `v ↦ o` is an `identityInt C` alias at a binary statement of `f`, using precomputed maps. -/
def intEntryOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (C : Nat → Bool) (LM : Steps.NatMap Operand) (v : Nat) (o : Operand) : Bool :=
  match dm.find? v with
  | some (bid, k, s) =>
    match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a b) =>
      v' == v &&
      identityInt C op (aliasOpM LM a) (aliasOpM LM b) == some o &&
      useOk D Tr bid k o
    | _, _ => false
  | none => false

/-- List-backed `intEntryOk` for proof clarity. -/
def intEntryOk (f : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (C : Nat → Bool) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun (s, k) =>
    match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a bOp) =>
      v' == v &&
      identityInt C op (aliasOp L a) (aliasOp L bOp) == some o &&
      useOk D Tr b.id k o
    | _, _ => false

theorem intEntryOk_of_M {f : HFunc} {D : Steps.NatMap Steps.Def} {Tr : Steps.DomTree}
    {C : Nat → Bool} {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : intEntryOkM f.defMap D Tr C (Steps.NatMap.ofList L) v o = true) :
    intEntryOk f D Tr C L v o = true := by
  unfold intEntryOkM at h
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at h; cases h
  | some q =>
    obtain ⟨bid, k, s⟩ := q
    rw [hdm] at h
    dsimp only at h
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold intEntryOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, k), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    rcases s with ⟨ds, i⟩
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · simp at h
    · cases i with
      | base bi =>
        cases bi with
        | bin op a b => simpa only [ImmFold.aliasOpM_eq] using h
        | _ => simp at h
      | _ => simp at h
    · simp at h

/-- Infer `identityInt C` aliases for lost binary statements of `f` (untrusted). -/
def inferIntLAux (C : Nat → Bool) (lost : List HStmt) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let LM := Steps.NatMap.ofList L
    let L' := lost.filterMap fun s => match s.dsts, s.inst with
      | [(v, _)], .base (.bin op a b) => (identityInt C op (aliasOpM LM a) (aliasOpM LM b)).map (v, ·)
      | _, _ => none
    if L' == L then L else inferIntLAux C lost n L'

def inferIntL (f f' : HFunc) (C : Nat → Bool) : List (Nat × Operand) :=
  let ids' := f'.idSet
  let lost := f.blocks.flatMap fun b => b.body.filter fun s =>
    match s.dsts, s.inst with
    | [(v, _)], .base (.bin ..) => (ids'.find? v).isNone
    | _, _ => false
  inferIntLAux C lost (lost.length + 1) []

/-- Tail witness after `IntAlias` + `AdceH`: equality, `GepFold`, or `SccpAlias.checkWitness`. -/
inductive TailWit where
  | eq
  | gepFold
  | sccpW (useIntCls : Bool) (L : List (Nat × Operand)) (dom? : Option Steps.DomTree := none)

/-- Check the tail `g → f'` using `TailWit` (pure, zero `SccpAlias.lean` dependency). -/
def checkTailWit (structs : List (String × List Ty)) (globals : List HGlobal)
    (g f' : HFunc) : TailWit → Bool
  | .eq => decide (f' = g)
  | .gepFold => GepFold.checkFunc structs g f'
  | .sccpW useInt L none => SccpAlias.checkWitness structs globals g f' useInt L
  | .sccpW useInt L (some TD) => SccpAlias.checkWitnessWithDom structs globals TD g f' useInt L

/-- Check one function pair `f → f'` under integer class `C` with supplied `L`, `DomTree` `Tr`, and `TailWit`. -/
def checkFuncIntWith (structs : List (String × List Ty)) (globals : List HGlobal)
    (C : Nat → Bool) (Tr : Steps.DomTree) (f f' : HFunc)
    (L : List (Nat × Operand)) (tw : TailWit) : Bool :=
  if L.isEmpty then
    checkTailWit structs globals f f' tw
  else
    let sk := f.skel
    if !hPreWith sk Tr then false
    else
      let D := Steps.defsOf sk
      let dm := f.defMap
      let LM := Steps.NatMap.ofList L
      let f₁ := mapFuncM L f
      let f₂ := dropLost f₁ f'
      L.all (fun (v, o) => intEntryOkM dm D Tr C LM v o) &&
      AdceH.checkFuncNoPre structs globals f₁ f₂ &&
      checkTailWit structs globals f₂ f' tw

/-- Untrusted fixpoint inference of `IP` for section `S = S'.update pre`. -/
def inferIPAux (fs : List HFunc) : Nat → IntParamTable → IntParamTable
  | 0, IP => IP
  | n + 1, IP =>
    let classes : List (String × (Nat → Bool)) :=
      fs.map fun f => (f.name, classOfP (ipAt IP f.name) f)
    let bad : List (String × Nat) :=
      (fs.zip classes).flatMap fun (f, (_, Cf)) =>
        f.blocks.flatMap fun b => b.body.flatMap fun s =>
          match s.inst with
          | .base (.call callee args) =>
            match IP.lookup callee with
            | none => []
            | some bs =>
              bs.zipIdx.filterMap fun (req, i) =>
                if req && !(args[i]?).any (intOp256 Cf) then some (callee, i) else none
          | _ => []
    if bad.isEmpty then IP
    else
      let IP' := IP.map fun (g, bs) =>
        (g, bs.zipIdx.map fun (req, i) => req && !bad.contains (g, i))
      inferIPAux fs n IP'

/-- Infer an `IntParamTable` for `S = S'.update pre` (only seeding non-entry functions). -/
def inferIP (S' : HSection) (pre : List HFunc) : IntParamTable :=
  let S := S'.update pre
  let init : IntParamTable := S.module.funcs.filterMap fun f =>
    if f.name == S'.entry then none
    else
      let bs := f.params.map fun (_, ty) => decide (ty = .int 256)
      if bs.any id then some (f.name, bs) else none
  let totalParams := init.foldl (fun n (_, bs) => n + bs.length) 1
  let raw := inferIPAux S.module.funcs totalParams init
  raw.filter fun (_, bs) => bs.any id

/-- Whether `IP` imposes no requirements on `entry`. -/
def entryOk (IP : IntParamTable) (entry : String) : Bool :=
  match IP.lookup entry with
  | none => true
  | some bs => bs.all (!·)

/-- Witness entry for one changed function in `SccpIntParam`: function name, inferred alias list `L`,
    optional precomputed `DomTree` `Tr` for `f`, and `TailWit`. -/
structure FuncWit where
  name : String
  L : List (Nat × Operand)
  dom? : Option Steps.DomTree := none
  tail : TailWit := .eq

/-- Witness-passing section check for kernel leaves (pure, zero `SccpAlias.lean` dependency). -/
def secCheckWitness (IP : IntParamTable) (wits : List FuncWit) (S' : HSection) (pre : List HFunc) : Bool :=
  entryOk IP S'.entry &&
  let S := S'.update pre
  (S.module.funcs.all (callsOkAny IP)) &&
  (pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' =>
      decide (f' = f) ||
      match wits.find? (·.name == f.name) with
      | some w =>
        let C := classOfP (ipAt IP f.name) f
        checkFuncIntWith S'.module.structs S'.module.globals C (w.dom?.getD f.dom) f f' w.L w.tail
      | none => false)

end Fe.Sonatina.Stage3.Place.SccpIntParam
