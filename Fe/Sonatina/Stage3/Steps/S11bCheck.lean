import Fe.Sonatina.Stage3.Steps.S11aCheck

/-!
# S11b (`promote_mallocs`) checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/S11b.lean` so `PreCheck`
runs without importing `Cfg.PadRel` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S11b

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (renId dstOf idSet)

/-- The statements for a site of `32 k` bytes: the scratch block `vA` and the pointer `vB` of type
    `T` that stands for the malloc's result. -/
def winStmts (k vA vB : Nat) (T : Ty) : List HStmt :=
  [⟨[(vA, .ptr (.array (.int 256) k))], .base (.alloca (.array (.int 256) k))⟩,
   ⟨[(vB, T)], .base (.cast .bitcast (.var vA) T)⟩]

/-- A pointer type. -/
def isPtrTy : Ty → Bool
  | .ptr _ => true
  | _ => false

/-- The ids of the site at the head of `body`, read off it: if the first two statements are the
    site's window for a request of `C` bytes (`⌈C / 32⌉` words) whose result has the pointer type
    `T`, the ids and the statements that follow. -/
def winOk (T : Ty) (C : Nat) (body : List HStmt) : Option (Nat × Nat × List HStmt) :=
  let vA := dstOf (body.getD 0 default)
  let vB := dstOf (body.getD 1 default)
  if isPtrTy T = true ∧ body.take 2 = winStmts ((C + 31) / 32) vA vB T then
    some (vA, vB, body.drop 2)
  else none

/-- The `(vR, vB)` pairs of the sites the output has where the input mallocs: where the input has
    an `evm_malloc` and the output an `alloca`, the pair of the malloc's result and the id the next
    statement defines (`bodyOk` checks the site against it).  Read off the statements, not
    trusted. -/
private def usedOps (f : HFunc) : Steps.NatMap Unit :=
  let ops : List Operand := f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.incoming.map (·.1)) ++
    b.body.flatMap (fun s => s.inst.ops) ++
    b.term.ops
  .ofList (ops.filterMap fun o => match o with | .var v => some (v, ()) | .imm .. => none)

def pairsBody (usedF usedF' : Steps.NatMap Unit) : List HStmt → List HStmt → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | s :: rest, s' :: rest' =>
    match s.dsts, s.inst, s'.inst, rest' with
    | [(vR, T)], .base (.malloc (.imm _ _)), .base (.alloca _), s'' :: rest'' =>
      let vB := dstOf s''
      if isPtrTy T && (usedF.find? vR).isNone && (usedF'.find? vB).isSome then
        pairsBody usedF usedF' rest (s' :: rest')
      else (vR, vB) :: pairsBody usedF usedF' rest rest''
    | [(vR, T)], .base (.malloc (.imm _ _)), _, _ =>
      if isPtrTy T && s'.dsts.map (·.1) != [vR] then pairsBody usedF usedF' rest (s' :: rest')
      else pairsBody usedF usedF' rest rest'
    | [(vR, _)], .base (.malloc _), .base (.alloca _), s'' :: rest'' =>
      (vR, dstOf s'') :: pairsBody usedF usedF' rest rest''
    | _, _, _, _ => pairsBody usedF usedF' rest rest'

/-- Collect `(vR, vB)` pairs across all blocks of `f` and `f'`. -/
def pairsOf (f f' : HFunc) : List (Nat × Nat) :=
  let usedF := usedOps f
  let usedF' := usedOps f'
  (f.blocks.zip f'.blocks).flatMap fun p => pairsBody usedF usedF' p.1.body p.2.body

/-- A block's statements against the output's: each is the input's with its operands renamed, or
    `vR.T = evm_malloc C.i256` is the site's window for `C` and `T` (a pointer type), whose `vB` the
    renaming pairs with `vR`, or `vR.T = evm_malloc C.i256` (pointer type, dead / not renamed) is
    deleted.  Returns `(sc, dr)`: the scratch `vA` ids and the deleted malloc result ids `vR`. -/
def bodyOk (ps : List (Nat × Nat)) : List HStmt → List HStmt → Except String (List Nat × List Nat)
  | [], [] => .ok ([], [])
  | [], _ :: _ => .error "statements differ"
  | s :: rest, [] =>
    match s.dsts, s.inst with
    | [(vR, T)], .base (.malloc (.imm _ _)) =>
      if isPtrTy T && (ps.lookup vR).isNone then
        Except.map (fun (sc, dr) => (sc, vR :: dr)) (bodyOk ps rest [])
      else .error "statements differ"
    | _, _ => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s.mapOps (renOp (renId ps)) then bodyOk ps rest rest'
    else match s.dsts, s.inst with
      | [(vR, T)], .base (.malloc (.imm _ C)) =>
        match winOk T C (s' :: rest') with
        | some (vA, vB, rest'') =>
          if ps.lookup vR = some vB then
            Except.map (fun (sc, dr) => (vA :: sc, dr)) (bodyOk ps rest rest'')
          else if isPtrTy T && (ps.lookup vR).isNone then
            Except.map (fun (sc, dr) => (sc, vR :: dr)) (bodyOk ps rest (s' :: rest'))
          else .error "pointer is not the malloc's result renamed"
        | none =>
          if isPtrTy T && (ps.lookup vR).isNone then
            Except.map (fun (sc, dr) => (sc, vR :: dr)) (bodyOk ps rest (s' :: rest'))
          else .error "site differs"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, their phis and terminators renamed, their statements
    (`bodyOk`).  Returns `(sc, dr)`. -/
def blocksOk (ps : List (Nat × Nat)) : List HBlock → List HBlock → Except String (List Nat × List Nat)
  | [], [] => .ok ([], [])
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis.map (mapPhi (renOp (renId ps))) then .error "phis differ"
    else if b'.term ≠ b.term.mapOps (renOp (renId ps)) then .error "terminator differs"
    else
      match bodyOk ps b.body b'.body with
      | .error e => .error e
      | .ok (sc, dr) =>
        match blocksOk ps bs bs' with
        | .error e => .error e
        | .ok (sc', dr') => .ok (sc ++ sc', dr ++ dr')
  | _, _ => .error "blocks differ"

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (f f' : HFunc) : Option String :=
  let ps := pairsOf f f'
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else match blocksOk ps f.blocks f'.blocks with
    | .error e => some e
    | .ok (sc, dr) =>
      let K := idSet f
      let K' := idSet f'
      if ¬ (ps.map (·.2) ++ sc).Nodup then some "a new id is defined twice"
      else if !(ps.map (·.2) ++ sc).all (fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !ps.all (fun p => (K'.find? p.1).isNone) then
        some "a replaced result is named in the output"
      else if !dr.all (fun x => (K'.find? x).isNone) then
        some "a deleted malloc result is named in the output"
      else none

/-- `f'` is `f` with some mallocs promoted to scratch blocks and their results renamed. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its promotion. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.S11b
