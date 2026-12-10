import Fe.Sonatina.Stage3.Steps.S11aCheck
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# CodeLoad checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/CodeLoadWin.lean` and
`Fe/Sonatina/Stage3/Steps/CodeLoad.lean` so `EvmLegSecCheck` and `EarlyHeadCheck` run
without importing `Cfg.AdceHEvm` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.CodeLoad

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S11a

/-- The window for the offset `off`: scratch block `vP`, result `vD`. -/
def win (vP : Nat) (off : Operand) (vD : Nat) : List HStmt :=
  [⟨[(vP, .ptr (.int 256))], .base (.alloca (.int 256))⟩,
   ⟨[], .base (.evm .codeCopy [.var vP, off, .imm 256 32])⟩,
   ⟨[(vD, .int 256)], .base (.mload (.var vP) (.int 256))⟩]

/-- The statement the window replaces. -/
def cl (vD : Nat) (off : Operand) : HStmt := ⟨[(vD, .int 256)], .base (.evm .codeLoad [off])⟩

/-- An immediate offset below `2 ^ 256`; a variable's value is `WB`'s. -/
def immOk : Operand → Bool
  | .imm _ c => decide (c < 2 ^ 256)
  | .var _ => true

/-- A declared type that holds no integer above 256 bits. -/
def tyWB : Ty → Bool
  | .int k => decide (k ≤ 256)
  | _ => true

/-- The window at the head of `body` for the offset `off` and result `vD`, with the scratch id `vP`
    read off it (not trusted), and the statements that follow. -/
def winOk (off : Operand) (vD : Nat) (body : List HStmt) : Option (Nat × List HStmt) :=
  let vP := dstOf (body.getD 0 default)
  if body.take 3 = win vP off vD then some (vP, body.drop 3) else none

/-- A block's statements against the output's: each is the input's, or an `evm_code_load off` whose
    offset is a word is the window for it.  The scratch ids the windows define. -/
def bodyOk : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "statements differ"
  | _ :: _, [] => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s then bodyOk rest rest'
    else match s.dsts, s.inst with
      | [(vD, .int 256)], .base (.evm .codeLoad [off]) =>
        if immOk off then
          match winOk off vD (s' :: rest') with
          | some (vP, rest'') => Except.map (vP :: ·) (bodyOk rest rest'')
          | none => .error "window differs"
        else .error "an immediate offset is not below 2^256"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, phis and terminator, statements (`bodyOk`).  The scratch ids
    the windows define. -/
def blocksOk : List HBlock → List HBlock → Except String (List Nat)
  | [], [] => .ok []
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis then .error "phis differ"
    else if b'.term ≠ b.term then .error "terminator differs"
    else
      match bodyOk b.body b'.body with
      | .error e => .error e
      | .ok sc =>
        match blocksOk bs bs' with
        | .error e => .error e
        | .ok sc' => .ok (sc ++ sc')
  | _, _ => .error "blocks differ"

/-- No declaration of the function binds an integer of more than 256 bits. -/
def declsWB (f : HFunc) : Bool :=
  f.params.all (fun d => tyWB d.2) &&
    f.blocks.all fun b => b.phis.all (fun φ => tyWB φ.ty) &&
      b.body.all fun s => s.dsts.all fun d => tyWB d.2

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (f f' : HFunc) : Option String :=
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else if !declsWB f' then some "a declaration binds an integer of more than 256 bits"
  else match blocksOk f.blocks f'.blocks with
    | .error e => some e
    | .ok sc =>
      let K := idSet f
      if !sc.all (fun x => (K.find? x).isNone) then some "a scratch id is in the input"
      else none

/-- `f'` is `f` with some `evm_code_load`s expanded to windows. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-- Why `S'` is not `S` with some `evm_code_load`s expanded: the first function of `S'` that is
    neither the input's of its name nor accepted by `checkFunc`, and the reason. -/
def secWhy (S S' : HSection) : Option (String × String) :=
  S'.module.funcs.findSome? fun f' =>
    match S.module.funcN f'.name with
    | none => some (f'.name, "a function the input does not have")
    | some f => if decide (f' = f) then none else (whyFunc f f').map (f'.name, ·)

/-- The statements with each window of ids outside `K` collapsed to the `evm_code_load` it expands. -/
def unfoldBody (K : List Nat) : List HStmt → List HStmt
  | s₀ :: s₁ :: s₂ :: rest =>
    match s₁.inst with
    | .base (.evm .codeCopy [_, off, _]) =>
      if [s₀, s₁, s₂] = win (dstOf s₀) off (dstOf s₂) && !K.contains (dstOf s₀) &&
          !K.contains (dstOf s₂) then
        cl (dstOf s₂) off :: unfoldBody K rest
      else s₀ :: unfoldBody K (s₁ :: s₂ :: rest)
    | _ => s₀ :: unfoldBody K (s₁ :: s₂ :: rest)
  | body => body

/-- Whether a function contains any `evm_code_copy` instruction that could belong to a code-load window. -/
private def hasCodeCopy (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with
    | .base (.evm .codeCopy _) => true
    | _ => false

/-- Fast `NatMap`-backed `unfoldBody` (untrusted). -/
private def unfoldBodyM (K : Steps.NatMap Unit) : List HStmt → List HStmt
  | s₀ :: s₁ :: s₂ :: rest =>
    match s₁.inst with
    | .base (.evm .codeCopy [_, off, _]) =>
      if [s₀, s₁, s₂] = win (dstOf s₀) off (dstOf s₂) && (K.find? (dstOf s₀)).isNone &&
          (K.find? (dstOf s₂)).isNone then
        cl (dstOf s₂) off :: unfoldBodyM K rest
      else s₀ :: unfoldBodyM K (s₁ :: s₂ :: rest)
    | _ => s₀ :: unfoldBodyM K (s₁ :: s₂ :: rest)
  | body => body

/-- The function `f'` with the windows that are not the input `f`'s collapsed. -/
def unfoldFunc (f f' : HFunc) : HFunc :=
  if !hasCodeCopy f' then f'
  else
    let K := idSet f
    { f' with blocks := f'.blocks.map fun b => { b with body := unfoldBodyM K b.body } }

/-- The section `S'` with each function's windows that are not the input's collapsed. -/
def unfoldSec (S S' : HSection) : HSection :=
  ⟨{ S'.module with funcs := S'.module.funcs.map fun g =>
      (S.module.funcN g.name).elim g fun f => unfoldFunc f g }, S'.entry, S'.symbols⟩

end Fe.Sonatina.Stage3.Place.CodeLoad
