import Fe.Sonatina.H.Layout

/-!
# The control-flow syntax both stages share (`s3/slice2/SHARED.md` §1.3)

A function is blocks with an id, phis (the shared `Phi`), statements and a terminator, in the
machine IR (`Func`) and in the handover dialect (`HFunc`) alike.  `Syn F B S T` says how to read
that shape off a syntax: it is a structure passed explicitly, not a class, so that no instance
search runs and the kernel unfolds a field as one projection of a constant.
-/

namespace Fe.Sonatina.H

/-- `t'` is `t` slot by slot: the same kind and operands, each target of `t'` related by `P` to
    `t`'s in the same slot.  A terminator without targets must be the same. -/
def termRelH (P : Nat → Nat → Bool) : HTerm → HTerm → Bool
  | .base (.jump d'), .base (.jump d) => P d' d
  | .base (.br c' nz' z'), .base (.br c nz z) => decide (c' = c) && P nz' nz && P z' z
  | .base (.brTable s' d' cs'), .base (.brTable s d cs) =>
    decide (s' = s) && Steps.optRel P d' d && cs'.length == cs.length &&
      (cs'.zip cs).all fun (c', c) => decide (c'.1 = c.1) && P c'.2 c.2
  | t', t => t.succs.isEmpty && decide (t' = t)

end Fe.Sonatina.H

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
      checker written with it matches on the `jump` constructor at each syntax. -/
  jumpTo : T → (Nat → Bool) → Bool
  /-- Terminators slot by slot, output first, targets related by the predicate. -/
  termRel : (Nat → Nat → Bool) → T → T → Bool

variable {F B S T : Type}

/-- The block of id `id`. -/
def Syn.block? (Y : Syn F B S T) (f : F) (id : Nat) : Option B :=
  (Y.blocks f).find? (Y.bid · == id)

/-- H's control-flow syntax. -/
def hSyn : Syn H.HFunc H.HBlock H.HStmt H.HTerm where
  name := H.HFunc.name
  params := H.HFunc.params
  blocks := H.HFunc.blocks
  bid := H.HBlock.id
  phis := H.HBlock.phis
  body := H.HBlock.body
  term := H.HBlock.term
  dsts := H.HStmt.dsts
  call? := fun s => match s.inst with
    | .base (.call g as) => some (g, as)
    | _ => none
  succs := H.HTerm.succs
  jumpTo := fun t k => match t with
    | .base (.jump d) => k d
    | _ => false
  termRel := H.termRelH

end Fe.Sonatina.Cfg
