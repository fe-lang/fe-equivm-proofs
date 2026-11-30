import Fe.Sonatina.Syntax
import Fe.Sonatina.Plan
import Fe.Sonatina.Steps.Eq

/-!
# The control-flow syntax both stages share (`s3/slice2/SHARED.md` §1.3)

A function is blocks with an id, phis (the shared `Phi`), statements and a terminator, in the
machine IR (`Func`) and in the handover dialect (`HFunc`) alike.  `Syn F B S T` says how to read
that shape off a syntax: it is a structure passed explicitly, not a class, so that no instance
search runs and the kernel unfolds a field as one projection of a constant.

`termRel P t' t` is the syntax's own slot-by-slot terminator relation (the machine IR's allows a
`br`/`br_table` to collapse to a `jump`, the handover dialect's does not); the step checkers that
compare terminators read it, and each semantics proves what it means (`Cfg/Sem.lean`).
-/

namespace Fe.Sonatina.Cfg

/-- How to read the control-flow shape off a syntax of functions `F`, blocks `B`, statements `S`
    and terminators `T`. -/
structure Syn (F B S T : Type) where
  name : F → String
  params : F → List (Nat × Ty)
  blocks : F → List B
  bid : B → Nat
  phis : B → List Phi
  body : B → List S
  term : B → T
  /-- The values a statement defines. -/
  dsts : S → List (Nat × Ty)
  /-- A call's callee and arguments. -/
  call? : S → Option (String × List Operand)
  succs : T → List Nat
  /-- `jumpTo t k`: `t` is a `jump` to a target `d` with `k d`.  In continuation form, so that a
      checker written with it is, at a syntax, the checker that matches on the `jump`
      constructor (`Cfg/EdgeSplitM.lean`). -/
  jumpTo : T → (Nat → Bool) → Bool
  /-- Terminators slot by slot, output first, targets related by the predicate. -/
  termRel : (Nat → Nat → Bool) → T → T → Bool

variable {F B S T : Type}

/-- The block of id `id`. -/
def Syn.block? (Y : Syn F B S T) (f : F) (id : Nat) : Option B :=
  (Y.blocks f).find? (Y.bid · == id)

end Fe.Sonatina.Cfg
