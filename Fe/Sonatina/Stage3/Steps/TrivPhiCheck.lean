import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.AliasGenCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Trivial phis pure executable checker (`TrivPhi.lean` split)

Pure executable definitions for `TrivPhi.checkFunc`, `TrivPhi.secCheckUpdate`, and
`TrivPhi.checkUpdate`, split out from `TrivPhi.lean` so `GroupCheck` does not import `H.Sem`,
`EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.TrivPhi

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The phis of `f` that `f'` lacks. -/
def lostPhis (f f' : HFunc) : List Phi :=
  let ids := f'.idSet
  f.blocks.flatMap fun b => b.phis.filter fun φ => !inSet ids φ.dst

/-- Resolve an operand through an alias map `M`. -/
def aliasOpM (M : Steps.NatMap Operand) : Operand → Operand
  | .var x => (M.find? x).getD (.var x)
  | o => o

/-- The entries `(v, o)` of the lost phis whose operands, read through the entries `L` and apart from the phi itself, are one operand
    `o` (untrusted). -/
def inferStep (lost : List Phi) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let M := Steps.NatMap.ofList L
  lost.filterMap fun φ =>
    match (φ.incoming.map fun q => aliasOpM M q.1).filter (· != .var φ.dst) with
    | o :: rest => if rest.all (· == o) then some (φ.dst, o) else none
    | [] => none

/-- Fixpoint rounds of `inferStep`, stopping as soon as the list stabilizes. -/
def inferLoop (lost : List Phi) : Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := inferStep lost L
    if L' == L then L else inferLoop lost n L'

/-- The entries, from rounds of `inferStep` (a phi that takes another's alias has it once that is known). -/
def infer (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostPhis f f'
  inferLoop lost (lost.length + 1) []

/-- `f'` is `f` with the trivial phis aliased to their operands, located at their blocks' entries, and removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  if f'.name != f.name || f'.blocks.length != f.blocks.length then false else
  let L := infer f f'
  let S := DomScope.of f
  hPreWith S.skel S.dom && L.all (fun p => AliasGen.atEnterB f S.defs S.dom L p.1 p.2) &&
    AdceH.checkFunc structs globals (ImmFold.mapFunc L f) f'

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its trivial phis substituted and
    removed (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun S => checkFunc S.module.structs S.module.globals) S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun S => checkFunc S.module.structs S.module.globals) h' init runtime

end Fe.Sonatina.Stage3.Place.TrivPhi
