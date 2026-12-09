import Fe.Sonatina.H.Layout

/-!
# Lightweight `ImmFold` substitution helpers

Pure executable definitions for `ImmFold.aliasOp`, `ImmFold.mapBlock`, and `ImmFold.mapFunc`,
with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ImmFold

open Fe.Sonatina Fe.Sonatina.H

/-- The operand through the aliases `L`: a value `v ↦ t` of `L` is `t`, a value or an immediate. -/
def aliasOp (L : List (Nat × Operand)) : Operand → Operand
  | .var v => (L.lookup v).getD (.var v)
  | .imm w n => .imm w n

def mapBlock (L : List (Nat × Operand)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ t` of `L` replaced by `t`. -/
def mapFunc (L : List (Nat × Operand)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

end Fe.Sonatina.Stage3.Place.ImmFold
