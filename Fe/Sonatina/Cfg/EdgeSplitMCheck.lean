import Fe.Sonatina.Cfg.EdgeSplitCheck
import Fe.Sonatina.Steps.Wf

/-!
# Executable machine-IR edge-split syntax and pre-check (`Cfg/EdgeSplitM.lean` split)

Pure executable `mSyn` and `mPre`, split out from `Cfg/MInst.lean` and `Cfg/EdgeSplitM.lean` so
`Steps/ValidateCheck.lean` does not import `Cfg.Sem`, `Steps.Oracle`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.Steps

/-- The machine IR's control-flow syntax. -/
def mSyn : Syn Func Block Stmt Term where
  name := Func.name
  params := Func.params
  blocks := Func.blocks
  bid := Block.id
  phis := Block.phis
  body := Block.body
  term := Block.term
  dsts := Stmt.dsts
  call? := fun s => match s.inst with
    | .call g as => some (g, as)
    | _ => none
  succs := Term.succs
  jumpTo := fun t k => match t with
    | .jump d => k d
    | _ => false
  termRel := termRel

theorem mSyn_block? (f : Func) (id : Nat) : mSyn.block? f id = f.block? id := rfl

/-- The machine IR's check of the input alone: its dominator tree valid, and strict SSA on it. -/
def mPre (f : Func) : Bool :=
  let T := domTree f
  T.valid f && ssa f T

end Fe.Sonatina.Cfg
