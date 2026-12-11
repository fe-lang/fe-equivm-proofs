import Fe.Sonatina.Steps.SchemasWordCheck

/-!
# The constant evaluator (pure subset)

Pure executable `Op`, `evalConst`, `PureInst.op`, and `evalConst_lt`, split out from `EvalConst.lean`
so `SchemasTerm` and `Steps/ValidateCheck` do not import `Fe.Sonatina.Interp`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Steps.Schemas

/-- A pure operation of the machine IR, of any arity. -/
inductive Op where
  | op1 (o : Op1)
  | op2 (o : Op2)
  | op3 (o : Op3)
  deriving DecidableEq, Repr, Inhabited

def evalConst : Op → List Nat → Option Nat
  | .op1 o, [x] => if x < W then some (o.eval x) else none
  | .op2 o, [x, y] => if x < W ∧ y < W then some (o.eval x y) else none
  | .op3 o, [x, y, z] => if x < W ∧ y < W ∧ z < W then some (o.eval x y z) else none
  | _, _ => none

def PureInst.op : PureInst → Op
  | .op1 o _ => .op1 o
  | .op2 o _ _ => .op2 o
  | .op3 o _ _ _ => .op3 o

theorem evalConst_lt {op : Op} {ws : List Nat} {r : Nat} (h : evalConst op ws = some r) :
    r < W := by
  unfold evalConst at h
  split at h <;> (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h
  · exact Op1.eval_lt _ ‹_›
  · exact Op2.eval_lt _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
  · exact Op3.eval_lt _ ‹_ ∧ _ ∧ _›.2.2

end Fe.Sonatina.Steps.Schemas
