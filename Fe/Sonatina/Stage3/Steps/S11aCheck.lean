import Fe.Sonatina.Cfg.RenOp
import Fe.Sonatina.H.Layout
import Fe.Sonatina.H.Skel
import Fe.Sonatina.Steps.NatMap

/-!
# S11a (`keccak_words`) checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/S11aWin.lean` and
`Fe/Sonatina/Stage3/Steps/S11a.lean` so `PreCheck`, `MemLeg`, and `CodeLoadCheck` run
without importing `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S11a

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The stores of the words `ws` from index `i`: `vA = add vB (32 i)`, then `mstore vA w`. -/
def storeStmts (vB : Nat) : Nat → List Operand → List Nat → List HStmt
  | i, w :: ws, vA :: vAs =>
    ⟨[(vA, .int 256)], .base (.bin .add (.var vB) (.imm 256 (32 * i)))⟩ ::
      ⟨[], .base (.mstore (.var vA) w (.int 256))⟩ :: storeStmts vB (i + 1) ws vAs
  | _, _, _ => []

/-- The window for the words `ws` (not empty): scratch block `vP`, its address `vB`, the other
    stores' addresses `vAs`, the digest `vD`. -/
def winStmts (ws : List Operand) (vP vB : Nat) (vAs : List Nat) (vD : Nat) : List HStmt :=
  match ws with
  | [] => []
  | w₀ :: ws' =>
    ⟨[(vP, .ptr (.array (.int 256) ws.length))], .base (.alloca (.array (.int 256) ws.length))⟩ ::
    ⟨[(vB, .int 256)], .base (.cast .ptrToInt (.var vP) (.int 256))⟩ ::
    ⟨[], .base (.mstore (.var vB) w₀ (.int 256))⟩ :: (storeStmts vB 1 ws' vAs ++
      [⟨[(vD, .int 256)], .base (.evm .keccak256 [.var vB, .imm 256 (32 * ws.length)])⟩])

/-- The id a statement defines (0 if none). -/
def dstOf (s : HStmt) : Nat := (s.dsts.headD (0, .unit)).1

/-- The ids of the window at the head of `body`, read off it: if the first `2 k + 2` statements
    are the window for `ws` with them, the ids and the statements that follow. -/
def winOk (ws : List Operand) (body : List HStmt) :
    Option (Nat × Nat × List Nat × Nat × List HStmt) :=
  let n := ws.length
  let vP := dstOf (body.getD 0 default)
  let vB := dstOf (body.getD 1 default)
  let vAs := (List.range (n - 1)).map fun j => dstOf (body.getD (3 + 2 * j) default)
  let vD := dstOf (body.getD (2 * n + 1) default)
  if n ≠ 0 ∧ body.take (2 * n + 2) = winStmts ws vP vB vAs vD then
    some (vP, vB, vAs, vD, body.drop (2 * n + 2))
  else none

/-- The renaming of results to digests: `ps` pairs each replaced result `vR` with its digest
    `vD`. -/
def renId (ps : List (Nat × Nat)) (x : Nat) : Nat := (ps.lookup x).getD x

/-- A statement `evm_keccak256`. -/
def isKeccak (s : HStmt) : Bool :=
  match s.inst with
  | .base (.evm .keccak256 _) => true
  | _ => false

/-- The `(vR, vD)` pairs of the windows the output has where the input hashes: where the input
    has a hash and the output an `alloca`, the pair of the hash's result and the digest of the
    first `evm_keccak256` that follows (`bodyOk` checks the window against it).  Read off the
    statements, not trusted. -/
def pairsBody : List HStmt → List HStmt → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | s :: rest, s' :: rest' =>
    match s.dsts, s.inst, s'.inst with
    | [(vR, _)], .base (.keccakWords _), .base (.alloca _) =>
      match (s' :: rest').findIdx? isKeccak with
      | some j =>
        (vR, dstOf ((s' :: rest').getD j default)) :: pairsBody rest ((s' :: rest').drop (j + 1))
      | none => pairsBody rest rest'
    | _, _, _ => pairsBody rest rest'

/-- Collect `(vR, vD)` pairs across all blocks of `f` and `f'`. -/
def pairsOf (f f' : HFunc) : List (Nat × Nat) :=
  (f.blocks.zip f'.blocks).flatMap fun p => pairsBody p.1.body p.2.body

/-- A block's statements against the output's: each is the input's with its operands renamed, or a
    hash `vR.i256 = evm_keccak256_words ws` (`ws` not empty) is the window for the renamed words
    whose digest `vD` the renaming pairs with `vR`.  The ids the windows define besides the
    digests. -/
def bodyOk (ps : List (Nat × Nat)) : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "statements differ"
  | _ :: _, [] => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s.mapOps (renOp (renId ps)) then bodyOk ps rest rest'
    else match s.dsts, s.inst with
      | [(vR, .int 256)], .base (.keccakWords ws) =>
        match winOk (ws.map (renOp (renId ps))) (s' :: rest') with
        | some (vP, vB, vAs, vD, rest'') =>
          if ps.lookup vR = some vD then
            Except.map (fun sc => (vP :: vB :: vAs) ++ sc) (bodyOk ps rest rest'')
          else .error "digest is not the hash's result renamed"
        | none => .error "window differs"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, their phis and terminators renamed, their statements
    (`bodyOk`).  The ids the windows define besides the digests. -/
def blocksOk (ps : List (Nat × Nat)) : List HBlock → List HBlock → Except String (List Nat)
  | [], [] => .ok []
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis.map (mapPhi (renOp (renId ps))) then .error "phis differ"
    else if b'.term ≠ b.term.mapOps (renOp (renId ps)) then .error "terminator differs"
    else
      match bodyOk ps b.body b'.body with
      | .error e => .error e
      | .ok sc =>
        match blocksOk ps bs bs' with
        | .error e => .error e
        | .ok sc' => .ok (sc ++ sc')
  | _, _ => .error "blocks differ"

/-- The ids a function names, as a set. -/
def idSet (f : HFunc) : Steps.NatMap Unit := Steps.NatMap.ofList (f.ids.map fun x => (x, ()))

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (f f' : HFunc) : Option String :=
  let ps := pairsOf f f'
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else match blocksOk ps f.blocks f'.blocks with
    | .error e => some e
    | .ok sc =>
      let K := idSet f
      let K' := idSet f'
      if ¬ (ps.map (·.2) ++ sc).Nodup then some "a new id is defined twice"
      else if !(ps.map (·.2) ++ sc).all (fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !ps.all (fun p => (K'.find? p.1).isNone) then
        some "a replaced result is named in the output"
      else none

/-- `f'` is `f` with some hashes lowered to windows and their results renamed to the digests. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-- Section `S'` is section `S` with each function kept or lowered as `checkFunc` accepts: the
    same entry, symbols, struct types, fixed memory limit and constant globals, and the same
    functions' names in the same order. -/
def secCheck (S S' : HSection) : Bool :=
  S'.entry == S.entry && S'.symbols == S.symbols && S'.module.structs == S.module.structs &&
    S'.module.fixedLimit == S.module.fixedLimit && S'.module.globals == S.module.globals &&
    S'.module.funcs.map (·.name) == S.module.funcs.map (·.name) &&
    (S.module.funcs.zip S'.module.funcs).all fun p => decide (p.2 = p.1) || checkFunc p.1 p.2

/-- Both sections of `h'` are those of `h`, with some words hashed through memory. -/
def check (h h' : H.Object) : Bool := secCheck h.init h'.init && secCheck h.runtime h'.runtime

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its lowering. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.S11a
