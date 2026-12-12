import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.AggAliasCheck
import Fe.Sonatina.Stage3.Steps.AliasGenCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck
import Fe.Sonatina.Stage3.Steps.S11aCheck
import Fe.Sonatina.Stage3.Steps.StoFwd

/-!
# Lightweight `SccpAlias` checker definitions

Pure executable definitions for `FoldRules` (`valImm`, `foldLoad`, `identityBin`, `truncZextOf`,
`truncSextOf`), `GepFold`, `SccpLoad` (`hasConstLoad`, `rewriteLoadsPure`), and `SccpAlias`
(`zextsOf`, `sextsOf`, `intCls`, `dropLost`, `wfAXBMPure`, `checkWitness`), with no dependency on
`H.Sem`, `H.Interp`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.FoldRules

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- An integer value as the immediate that evaluates to it. -/
def valImm : H.Val → Option Operand
  | .int b n => some (.imm b n)
  | _ => none

/-- The immediate a `const.load` of the static reference `x` at the type `ty` reads: the leaf of the global's initializer at the
    path, an integer.  `none` if `x` is no static reference, at another type, `ty` is not constant data (`const.load` is stuck
    there), the global is not there, the path runs out of an array (`ub` in H) or does not fit the initializer, or the leaf is no
    integer. -/
def foldLoad (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (x : Nat) (ty : Ty) :
    Option Operand :=
  match S.find? (·.x == x) with
  | some q =>
    if q.r.ty = ty ∧ Ty.constData structs H.sizeFuel ty = true then
      match globals.find? (·.name == q.r.g) with
      | some gl =>
        match H.evalConstPath structs gl.ty gl.init q.r.path with
        | .ok leafTy leafInit =>
          if leafTy = ty then (H.ginitToVal structs H.sizeFuel leafTy leafInit).bind valImm else none
        | _ => none
      | none => none
    else none
  | none => none

/-- The operand a binary operation of `a` and `b` equals, whatever the operands hold, when each variable operand is declared an integer
    of the width of the immediate beside it.  At 256 bits a variable may hold a pointer (`Val.fitsIn (.ptr ..) (.int 256)`), and
    `binVal` keeps its origin only in the forms of `ptrBin` (`add` of anything, `sub` of an integer from the pointer, `or` and `xor`
    of `0`, `and` with all ones): the others give the integer of its word, which is not the pointer.  So `mul x 0` (the integer 0 in
    either case), `add x 0`, `sub x 0`, `or x 0`, `xor x 0` and `and x (2^n - 1)` (a pointer stays a pointer) are exact at every
    width, and `mul x 1`, `shl 0 x`, `shr 0 x`, `sar 0 x` and `evm_udiv x 1` only below 256 bits, where a value is an integer. -/
def identityBin (tys : Nat → Option Ty) (op : BinOp) (a b : Operand) : Option Operand :=
  match op, a, b with
  | .mul, .var x, .imm n 1 => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .mul, .imm n 1, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .mul, .var x, .imm n 0 => if tys x = some (.int n) then some (.imm n 0) else none
  | .mul, .imm n 0, .var x => if tys x = some (.int n) then some (.imm n 0) else none
  | .add, .var x, .imm n 0 => if tys x = some (.int n) then some (.var x) else none
  | .add, .imm n 0, .var x => if tys x = some (.int n) then some (.var x) else none
  | .shl, .imm n 0, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .sub, .var x, .imm n 0 => if tys x = some (.int n) then some (.var x) else none
  | .or, .var x, .imm n 0 => if tys x = some (.int n) then some (.var x) else none
  | .or, .imm n 0, .var x => if tys x = some (.int n) then some (.var x) else none
  | .xor, .var x, .imm n 0 => if tys x = some (.int n) then some (.var x) else none
  | .xor, .imm n 0, .var x => if tys x = some (.int n) then some (.var x) else none
  | .and, .var x, .imm n m => if tys x = some (.int n) ∧ m = 2 ^ n - 1 then some (.var x) else none
  | .and, .imm n m, .var x => if tys x = some (.int n) ∧ m = 2 ^ n - 1 then some (.var x) else none
  | .shr, .imm n 0, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .sar, .imm n 0, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .evmUdiv, .var x, .imm n 1 => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | _, _, _ => none

/-- The operand `trunc u iM` equals, when `u` is defined by `sext y iK` (the table `sdefs`: `u ↦ (y, K)`) and `y` is declared `iM`
    below 256 bits, `M ≤ K`: `y`. -/
def truncSextOf (tys : Nat → Option Ty) (sdefs : Nat → Option (Nat × Nat)) (a : Operand) (M : Nat) : Option Operand :=
  match a with
  | .var u =>
    match sdefs u with
    | some (y, K) => if tys y = some (.int M) ∧ M ≠ 256 ∧ M ≤ K then some (.var y) else none
    | none => none
  | .imm .. => none

/-- The operand `trunc u iM` equals, when `u` is defined by `zext y iK` (the table `zdefs`: `u ↦ (y, K)`) and `y` is declared `iM`
    below 256 bits: `y`. -/
def truncZextOf (tys : Nat → Option Ty) (zdefs : Nat → Option (Nat × Nat)) (a : Operand) (M : Nat) : Option Operand :=
  match a with
  | .var u =>
    match zdefs u with
    | some (y, K) => if tys y = some (.int M) ∧ M ≠ 256 ∧ M ≤ K then some (.var y) else none
    | none => none
  | .imm .. => none

end Fe.Sonatina.Stage3.Place.FoldRules

namespace Fe.Sonatina.Stage3.Place.GepFold

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (dstOf)

/-- An immediate zero. -/
def zeroIdx : Operand → Bool
  | .imm _ 0 => true
  | _ => false

/-- The value an index that `zeroIdx` accepts evaluates to. -/
def zv : Operand → H.Val
  | .imm bits _ => .int bits 0
  | .var _ => .int 0 0

/-- `d.*T = gep ty b 0 … 0` with the offset defined: it adds `0`. -/
def eligible (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, .ptr _)], .gep (.ptr p) _ idxs =>
    idxs.all zeroIdx && decide (gepOffset structs (fun _ => 0) (.ptr p) (idxs.map zv) = some 0)
  | _, _ => false

/-- The `bitcast` of the base of a `gep`, to its result's type. -/
def bitcastOf (s : HStmt) : HStmt :=
  match s.dsts, s.inst with
  | [(d, T)], .gep _ b _ => ⟨[(d, T)], .base (.cast .bitcast b T)⟩
  | _, _ => s

/-- The statement rewritten if it is eligible and its result is among `G`. -/
def mapStmt (structs : List (String × List Ty)) (G : List Nat) (s : HStmt) : HStmt :=
  if eligible structs s && G.contains (dstOf s) then bitcastOf s else s

def mapBlock (structs : List (String × List Ty)) (G : List Nat) (b : HBlock) : HBlock :=
  { b with body := b.body.map (mapStmt structs G) }

/-- `f` with the statements of `G` rewritten. -/
def mapFunc (structs : List (String × List Ty)) (G : List Nat) (f : HFunc) : HFunc :=
  { f with blocks := f.blocks.map (mapBlock structs G) }

/-- The results the output defines by a `bitcast`: the guess of which statements were rewritten. -/
def guess (f' : HFunc) : List Nat :=
  f'.blocks.flatMap fun b => b.body.filterMap fun s => match s.inst with
    | .base (.cast .bitcast _ _) => some (dstOf s)
    | _ => none

/-- `f'` is `f` with some `gep v 0 … 0` rewritten to `bitcast v`. -/
def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  decide (mapFunc structs (guess f') f = f')

end Fe.Sonatina.Stage3.Place.GepFold

namespace Fe.Sonatina.Stage3.Place.SccpLoad

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.FoldRules (SEntry foldLoad)

/-- Whether `f` contains any `const.load` statement. -/
def hasConstLoad (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with | .constLoad .. => true | _ => false

/-- Pure version of `loadRw` using `BranchPrune.foldOfPure` and a precomputed `NatMap` set `ids₂`
    for `f₂.idSet` (`loadRwPureM_eq`). -/
def loadRwPureM (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry)
    (ids₂ : Steps.NatMap Unit) (s : HStmt) : Option HStmt :=
  match s.dsts, s.inst with
  | [(v, t)], .constLoad ty (.var x) =>
    match foldLoad structs globals S x ty with
    | some (.imm w n) =>
      let s' : HStmt := ⟨[(v, t)], .base (.cast .bitcast (.imm w n) ty)⟩
      if !inSet ids₂ v && BranchPrune.foldOfPure s' == some (v, w, n) then some s' else none
    | _ => none
  | _, _ => none

/-- Pure version of `loadRw` using `BranchPrune.foldOfPure` (agrees identically with `loadRw` on `bitcast`). -/
def loadRwPure (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (f₂ : HFunc) (s : HStmt) :
    Option HStmt :=
  loadRwPureM structs globals S f₂.idSet s

/-- Pure version of `rwBlock` reusing precomputed `ids₂ := f₂.idSet`. -/
def rwBlockPureM (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry)
    (ids₂ : Steps.NatMap Unit) (b : HBlock) : HBlock :=
  { b with body := b.body.map fun s => (loadRwPureM structs globals S ids₂ s).getD s }

/-- Pure version of `rwBlock`. -/
def rwBlockPure (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (f₂ : HFunc) (b : HBlock) : HBlock :=
  rwBlockPureM structs globals S f₂.idSet b

/-- Pure version of `rewriteLoads` (`rewriteLoadsPure_eq`). -/
def rewriteLoadsPure (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : HFunc :=
  let S := refsOf structs f
  let ids₂ := f₂.idSet
  { f with blocks := f.blocks.map (rwBlockPureM structs globals S ids₂) }

end Fe.Sonatina.Stage3.Place.SccpLoad

namespace Fe.Sonatina.Stage3.Place.SccpAlias

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.FoldRules (identityBin truncZextOf truncSextOf)

/-- The type each variable of `f` is declared at. -/
def tysOf (f : HFunc) (x : Nat) : Option Ty := (Cfg.declsOf f).lookup x

/-- `u = zext y iK`, `iK` a type of H and `y` declared an integer below 256 bits (so it holds an integer, never a pointer):
    `(u, y, K)`. -/
def zextOf (f : HFunc) (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, _)], .base (.cast .zext (.var y) (.int K)) =>
    match tysOf f y with
    | some (.int M) => if Ty.value (.int K) = true ∧ M ≠ 256 then some (u, y, K) else none
    | _ => none
  | _, _ => none

/-- `zextOf` backed by a precomputed type lookup `tys`. -/
def zextOfT (tys : Nat → Option Ty) (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, _)], .base (.cast .zext (.var y) (.int K)) =>
    match tys y with
    | some (.int M) => if Ty.value (.int K) = true ∧ M ≠ 256 then some (u, y, K) else none
    | _ => none
  | _, _ => none

/-- The `zext`s of `f`, `u ↦ (y, K)` (`zextOf`). -/
def zextsOf (f : HFunc) : List (Nat × Nat × Nat) :=
  let T := f.tyMap
  (f.blocks.flatMap (·.body)).filterMap (zextOfT T.find?)

/-- `u = sext y iK`, `iK` a type of H and `y` declared an integer below 256 bits: `(u, y, K)`. -/
def sextOf (f : HFunc) (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, _)], .base (.cast .sext (.var y) (.int K)) =>
    match tysOf f y with
    | some (.int M) => if Ty.value (.int K) = true ∧ M ≠ 256 then some (u, y, K) else none
    | _ => none
  | _, _ => none

/-- `sextOf` backed by a precomputed type lookup `tys`. -/
def sextOfT (tys : Nat → Option Ty) (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, _)], .base (.cast .sext (.var y) (.int K)) =>
    match tys y with
    | some (.int M) => if Ty.value (.int K) = true ∧ M ≠ 256 then some (u, y, K) else none
    | _ => none
  | _, _ => none

/-- The `sext`s of `f`, `u ↦ (y, K)` (`sextOf`). -/
def sextsOf (f : HFunc) : List (Nat × Nat × Nat) :=
  let T := f.tyMap
  (f.blocks.flatMap (·.body)).filterMap (sextOfT T.find?)

/-- R3: `v = op a b` is the operand `identityBin` gives for `a` and `b` read through `L`. -/
def identR (tys : Nat → Option Ty) (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op a b) => (identityBin tys op (aliasOp L a) (aliasOp L b)).map (v, ·)
  | _, _ => none

/-- R3: `v = trunc a iM` is the operand `truncZextOf` gives for `a` read through `L`. -/
def truncR (tys : Nat → Option Ty) (zdefs : Nat → Option (Nat × Nat)) (L : List (Nat × Operand)) (s : HStmt) :
    Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cast .trunc a (.int M)) => (truncZextOf tys zdefs (aliasOp L a) M).map (v, ·)
  | _, _ => none

/-- R3: `v = trunc a iM` is the operand `truncSextOf` gives for `a` read through `L`. -/
def sextR (tys : Nat → Option Ty) (sdefs : Nat → Option (Nat × Nat)) (L : List (Nat × Operand)) (s : HStmt) :
    Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cast .trunc a (.int M)) => (truncSextOf tys sdefs (aliasOp L a) M).map (v, ·)
  | _, _ => none

/-- `v = not a` is the complement, at its width, of the immediate `a` reads through `L` (`H.stepInst`'s `not`). -/
def notR (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.not a) =>
    match aliasOp L a with
    | .imm w n => some (v, .imm w (2 ^ w - 1 - n))
    | .var _ => none
  | _, _ => none

/-- `v = and a (imm _ m)` is the value `u` that `a` reads through `L`, when `u = zext y iK` (the table `zdefs`: `u ↦ (y, K)`), `y` is
    declared `iM` and `m` is all ones below bit `M`: `u` is below `2^M`, so the mask keeps it. -/
def maskR (tys : Nat → Option Ty) (zdefs : Nat → Option (Nat × Nat)) (L : List (Nat × Operand)) (s : HStmt) :
    Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and a (.imm _ m)) =>
    match aliasOp L a with
    | .var u =>
      match zdefs u with
      | some (y, _) =>
        match tys y with
        | some (.int M) => if m % 2 ^ M = 2 ^ M - 1 then some (v, .var u) else none
        | _ => none
      | none => none
    | .imm .. => none
  | _, _ => none

/-- `v = extract_value u j` is the field `j`, read through `L`, of the make `u` reads through `L` (`AggAlias.resolve`). -/
def extractR (M : List (Nat × List AggArg)) (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  (AggAlias.extractOf s).bind (AggAlias.resolve M L)

/-- The identities `FoldRules.identityBin` leaves out at 256 bits, of a variable of the class `C`, which holds no pointer
    (`StoFwd.IntEnv`): `mul x 1`, `mul 1 x`, `shl 0 x`, `shr 0 x`, `sar 0 x` and `evm_udiv x 1` are `x`. -/
def identityInt (C : Nat → Bool) (op : BinOp) (a b : Operand) : Option Operand :=
  match op, a, b with
  | .mul, .var x, .imm 256 1 | .mul, .imm 256 1, .var x | .shl, .imm 256 0, .var x | .shr, .imm 256 0, .var x
  | .sar, .imm 256 0, .var x | .evmUdiv, .var x, .imm 256 1 => if C x then some (.var x) else none
  | _, _, _ => none

/-- `v = op a b` is the operand `identityInt` gives for `a` and `b` read through `L`. -/
def intIdR (C : Nat → Bool) (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op a b) => (identityInt C op (aliasOp L a) (aliasOp L b)).map (v, ·)
  | _, _ => none

/-- The integer class of `f` (`StoFwd.intClass`) where it is closed (`StoFwd.intOk`), else no variable. -/
def intCls (f : HFunc) : Nat → Bool :=
  let tys := f.tyMap
  let M := StoFwd.classFixM tys f (f.blocks.foldl (fun n b => n + b.body.length) 1) .empty
  let C : Nat → Bool := fun x => (M.find? x).isSome
  if StoFwd.intOkM C tys f then C else fun _ => false

/-- The blocks of `f` in reverse postorder from the entry (`Steps.postAux`, as `Steps.domTree` walks them), then the blocks it does not
    reach: a reachable statement comes after the definitions of the values it reads. -/
def orderOf (f : HFunc) : List HBlock :=
  match f.blocks.head? with
  | none => []
  | some e =>
    let n := f.blocks.length
    let rpo := Steps.postAux (Steps.succMapOnce f.skel) (4 * n * (n + 1) + 4) [(e.id, false)] .empty []
    let B := Steps.NatMap.ofListBy (·.id) f.blocks
    let R := natSet rpo
    rpo.filterMap B.find? ++ f.blocks.filter fun b => !inSet R b.id

/-- `g` without the statements that define a value of `ks`. -/
def dropDefs (g : HFunc) (ks : List Nat) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.filter fun s => !(s.dsts.any fun d => ks.contains d.1) } }

/-- `g` without the phis and the statements that define a value `f₂` does not name (`AdceH` checks that each is removable and that
    nothing left names it). -/
def dropLost (g f₂ : HFunc) : HFunc :=
  let ids := f₂.idSet
  { g with blocks := g.blocks.map fun b => { b with
      phis := b.phis.filter fun φ => inSet ids φ.dst
      body := b.body.filter fun s => s.dsts.all fun d => inSet ids d.1 } }

/-- Pure overflow operation evaluator (agrees identically with `OvfOp.eval`). -/
def ovfEvalPure (op : OvfOp) (bits x y : Nat) : Nat × Bool :=
  let sx := signed bits x
  let sy := signed bits y
  match op with
  | .uaddo => (wrap bits (x + y), x + y ≥ 2 ^ bits)
  | .usubo => (wrap bits (x - y : Int), x < y)
  | .umulo => (wrap bits (x * y), x * y ≥ 2 ^ bits)
  | .saddo => (wrap bits (sx + sy), !fitsSigned bits (sx + sy))
  | .ssubo => (wrap bits (sx - sy), !fitsSigned bits (sx - sy))
  | .smulo => (wrap bits (sx * sy), !fitsSigned bits (sx * sy))

/-- Pure overflow value evaluator (agrees identically with `ImmFold.ovfVal`). -/
def ovfValPure (op : OvfOp) (w a b : Nat) : Nat :=
  match op with
  | .uaddo | .saddo => wrap w (a + b)
  | .usubo | .ssubo => wrap w (a - b : Int)
  | .umulo | .smulo => (ovfEvalPure op w a b).1

/-- Pure overflow-op constant folder (agrees identically with `ImmFold.ovfOf`). -/
def ovfOfPure (s : HStmt) : Option ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  match s.dsts, s.inst with
  | [(v, _), (o, _)], .base (.ovf op (.imm w a) (.imm w' b)) =>
    if w == w' then some ((v, w, ovfValPure op w a b), (o, 1, if (ovfEvalPure op w a b).2 then 1 else 0)) else none
  | _, _ => none

/-- Pure-fold version of `ruleXCBWith` using `BranchPrune.foldOfPure` and `ovfOfPure`. -/
def ruleXCBWithPure (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (aop : Operand → Operand) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  let foldOk : Bool :=
    decide (((BranchPrune.foldOfPure (s.mapOps aop)).or (BranchPrune.selfOf s)).map (fun p => (p.1, .imm p.2.1 p.2.2)) = some (v, o))
  let identOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a b) => (identityBin tys op (aop a) (aop b)).map (v', ·)
    | _, _ => none) = some (v, o))
  let truncOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.cast .trunc a (.int M)) => (truncZextOf tys zdefs (aop a) M).map (v', ·)
    | _, _ => none) = some (v, o))
  let sextOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.cast .trunc a (.int M)) => (truncSextOf tys sdefs (aop a) M).map (v', ·)
    | _, _ => none) = some (v, o))
  let notOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.not a) => match aop a with
      | .imm w n => some (v', .imm w (2 ^ w - 1 - n))
      | .var _ => none
    | _, _ => none) = some (v, o))
  let maskOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin .and a (.imm _ m)) => match aop a with
      | .var u => match zdefs u with
        | some (y, _) => match tys y with
          | some (.int M) => if m % 2 ^ M = 2 ^ M - 1 then some (v', Operand.var u) else none
          | _ => none
        | none => none
      | .imm .. => none
    | _, _ => none) = some (v, o))
  let ovfOk : Bool := match ovfOfPure (s.mapOps aop) with
    | some (r₁, r₂) => (v == r₁.1 && o == .imm r₁.2.1 r₁.2.2) || (v == r₂.1 && o == .imm r₂.2.1 r₂.2.2)
    | none => false
  let intIdOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a b) => (identityInt C op (aop a) (aop b)).map (v', ·)
    | _, _ => none) = some (v, o))
  foldOk || identOk || truncOk || sextOk || notOk || maskOk || ovfOk || intIdOk

/-- Pure-fold map-based `ruleXCBM`. -/
def ruleXCBMPure (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (LM : Steps.NatMap Operand) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  ruleXCBWithPure tys zdefs sdefs C (ImmFold.aliasOpM LM) s v o

/-- Pure-fold version of `wfAXBM`. -/
def wfAXBMPure (Sc : DomScope) (bm : Steps.NatMap HBlock) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (phiM : Steps.NatMap (HBlock × Phi)) (T : Steps.NatMap Ty) (Z Sx : Steps.NatMap (Nat × Nat))
    (MM : Steps.NatMap (List AggArg)) (C : Nat → Bool) (L : List (Nat × Operand)) : Bool :=
  let LM := Steps.NatMap.ofList L
  L.all fun p =>
    (match dm.find? p.1 with
     | some (bId, k, s) =>
       (ruleXCBMPure T.find? Z.find? Sx.find? C LM s p.1 p.2 && useOk Sc.defs Sc.dom bId k p.2) ||
         AggAlias.entryOkM dm Sc.defs Sc.dom MM LM p.1 p.2
     | none => false) ||
    AliasGen.atEnterBM bm phiM Sc.defs Sc.dom LM p.1 p.2

/-- Witness-verified `SccpAlias` check: verifies precomputed alias table `L` (skipping
    `aliasesOfWith` inference, and skipping `intClass` fixpoint when `useIntCls = false`,
    and reusing `Sc.dom` in `AdceH.checkFuncWithDom`) using pure constant folding
    (`SccpAlias.checkWitness_sound`). -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal)
    (f f₂ : HFunc) (useIntCls : Bool) (L : List (Nat × Operand)) : Bool :=
  let Sc₀ := DomScope.of f
  hPreWith Sc₀.skel Sc₀.dom &&
    let hasCL := SccpLoad.hasConstLoad f
    let f₁ := if hasCL then SccpLoad.rewriteLoadsPure structs globals f f₂ else f
    let Sc := if hasCL then DomScope.of f₁ else Sc₀
    (!hasCL || hPreWith Sc.skel Sc.dom) &&
      let okW := if L.isEmpty then true else
        let bm := f₁.blockMap
        let dm := f₁.defMap
        let phiM := AliasGen.phiMap f₁
        let T := f₁.tyMap
        let Z := Steps.NatMap.ofList (zextsOf f₁)
        let Sx := Steps.NatMap.ofList (sextsOf f₁)
        let MM := Steps.NatMap.ofList (AggAlias.makesOf f₁)
        let C := if useIntCls then intCls f₁ else fun _ => false
        wfAXBMPure Sc bm dm phiM T Z Sx MM C L
      okW &&
        let g := ImmFold.mapFuncM L f₁
        let fa := dropLost g f₂
        AdceH.checkFuncNoPre structs globals g fa && ((fa == f₂) || GepFold.checkFunc structs fa f₂)

/-- Same as `checkWitness`, verifying an explicit dominator tree `TD` for `f` (and `f₁`) instead of computing `f.dom`. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (TD : Steps.DomTree) (f f₂ : HFunc) (useIntCls : Bool) (L : List (Nat × Operand)) : Bool :=
  let Sc₀ := DomScope.ofWithDom f TD
  hPreWith Sc₀.skel Sc₀.dom &&
    let hasCL := SccpLoad.hasConstLoad f
    let f₁ := if hasCL then SccpLoad.rewriteLoadsPure structs globals f f₂ else f
    let Sc := if hasCL then DomScope.ofWithDom f₁ TD else Sc₀
    (!hasCL || hPreWith Sc.skel Sc.dom) &&
      let okW := if L.isEmpty then true else
        let bm := f₁.blockMap
        let dm := f₁.defMap
        let phiM := AliasGen.phiMap f₁
        let T := f₁.tyMap
        let Z := Steps.NatMap.ofList (zextsOf f₁)
        let Sx := Steps.NatMap.ofList (sextsOf f₁)
        let MM := Steps.NatMap.ofList (AggAlias.makesOf f₁)
        let C := if useIntCls then intCls f₁ else fun _ => false
        wfAXBMPure Sc bm dm phiM T Z Sx MM C L
      okW &&
        let g := ImmFold.mapFuncM L f₁
        let fa := dropLost g f₂
        AdceH.checkFuncNoPre structs globals g fa && ((fa == f₂) || GepFold.checkFunc structs fa f₂)

end Fe.Sonatina.Stage3.Place.SccpAlias
