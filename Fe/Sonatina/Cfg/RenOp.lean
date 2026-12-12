import Fe.Sonatina.H.Syntax

/-!
# Pure operand renaming helper

Split from `Fe/Sonatina/Cfg/Rename.lean` so pure checker modules can use `renOp` without
importing `Cfg.InjH` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

/-- `ren` applied to the variables of an operand. -/
def renOp (ren : Nat → Nat) : Operand → Operand
  | .var x => .var (ren x)
  | .imm b v => .imm b v

end Fe.Sonatina.Cfg
