import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# FoldConst checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/FoldConst.lean` so
`EvmLegSecCheck` and `EarlyHeadCheck` run without importing `Cfg.AdceHSim` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.FoldConst

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The statement `z.i1 = ne 0.i256 0.i256`: the constant `0.i1`. -/
def zStmt (z : Nat) : HStmt :=
  ⟨[(z, .int 1)], .base (.cmp .ne (.imm 256 0) (.imm 256 0))⟩

/-- The variable a statement of the form `zStmt z` defines. -/
def isZ (s : HStmt) : Option Nat :=
  match s.dsts with
  | [(z, .int 1)] => if s.inst = (zStmt z).inst then some z else none
  | _ => none

/-- The operand with the flags `Z` replaced by `0.i1`. -/
def substZ (Z : List Nat) : Operand → Operand
  | .var x => if x ∈ Z then .imm 1 0 else .var x
  | o => o

/-- The flags known to be `0.i1` after the statement: those before it that it does not redefine, and its
    own if it is a `zStmt`. -/
def stepZ (Z : List Nat) (s : HStmt) : List Nat :=
  let Z' := Z.filter fun z => !(s.dsts.any (·.1 == z))
  match isZ s with
  | some z => z :: Z'
  | none => Z'

/-- The statements with the flags known at each substituted. -/
def mapBody : List Nat → List HStmt → List HStmt
  | _, [] => []
  | Z, s :: rest => s.mapOps (substZ Z) :: mapBody (stepZ Z s) rest

/-- The flags known at the end of the statements. -/
def endZ (Z : List Nat) (ss : List HStmt) : List Nat := ss.foldl stepZ Z

/-- Substitute constant flags in one block. -/
def mapBlock (b : HBlock) : HBlock :=
  { b with body := mapBody [] b.body, term := b.term.mapOps (substZ (endZ [] b.body)) }

/-- `f` with the constant flags of each block substituted (hop A). -/
def mapFunc (f : HFunc) : HFunc := { f with blocks := f.blocks.map mapBlock }

/-- `f₂` is `f₁` with the constant flags substituted and the dead statements removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  AdceH.checkFunc structs globals (mapFunc f₁) f₂

/-- Why a function of the output section is not the input's with its flags folded: each is the input's
    function of its name, or the substitution and the removal of the dead statements (`checkFunc`). -/
def secWhy (S₁ S₂ : HSection) : Option (String × String) :=
  S₂.module.funcs.findSome? fun f₂ =>
    match S₁.module.funcN f₂.name with
    | none => some (f₂.name, "a function the input does not have")
    | some f₁ =>
      if decide (f₁ = f₂) || checkFunc S₂.module.structs S₂.module.globals f₁ f₂ then none
      else some (f₂.name, (AdceH.whyFunc S₂.module.structs S₂.module.globals (mapFunc f₁) f₂).getD "the flags differ")

end Fe.Sonatina.Stage3.Place.FoldConst
