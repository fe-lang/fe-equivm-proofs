import Fe.Sonatina.Link2.EntryTests
import Fe.Sonatina.Link2.FoldTests

/-!
# Comparisons against hazards (tip T4c5)

C3 (`cmpOk`, `Link2/Ops.lean`) on Holder's program (corpus v23-l2 `top265-O0/WETH9/Holder`, `EntryTests.lean`'s
fixtures): `checked_frame_end`, whose statement 2 is `define 5 = binary (comp gt) 3 4` of two `u256`s, which the plan
holds in U values 0 and 2, and which U computes as `v5 = cmp gt v0 v2`.  The body branches on it, so the checker refuses
the whole plan (more than one block); the statement is decided alone, through the dispatcher (`stmtOk`), from the
checker's state with its operands defined.

- Accepted: the comparison, the result a `bool` held in the fresh `v5`.
- Refused, each a change to one thing the check reads: another U comparison (another order, the signed one, the
  operands swapped); operands of a signed class, of two classes, of the `bool` class for an order; an operand not yet
  defined; the result in a U value already bound, in one the plan does not hold it in, or of another width.
-/

namespace Fe.Link2.Holder

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H

/-- `checked_frame_end`'s plan. -/
def cfeRec : FnRec := records.checked_frame_end

/-- `checked_frame_end`'s body. -/
def cfeBody : Body := Reader.bodyOf P (cfeRec.func?.getD 0)

/-- U's comparison (by default the one U has: `v5 = cmp gt v0 v2`). -/
def cfeCmp (op : Fe.Sonatina.CmpOp := .gt) (x : Fe.Sonatina.Operand := .var 0) (y : Fe.Sonatina.Operand := .var 2)
    (dst : Nat × Fe.Sonatina.Ty := (5, .int 1)) : HStmt :=
  ⟨[dst], .base (.cmp op x y)⟩

/-- The checker's state at the comparison: its operands defined, `u256`s (by default), their U values bound. -/
def atCmp (c : Class := .word 256 false) (c' : Class := c) : Abs := ⟨[(3, c), (4, c')], [0, 2], {}⟩

/-- The comparison statement from the state `a`, against `i`, through the dispatcher. -/
def cfeCmpOk (a : Abs := atCmp) (i : HStmt := cfeCmp) : Option Abs :=
  stmtOk P [] cfeBody cfeRec a (Reader.stmtAt cfeBody 2) [i]

/-! ## Accepted -/

/-- The comparison: the result defined, a `bool`, its U value bound. -/
theorem accept_cmp :
    cfeCmpOk = some ⟨[(5, .word 1 false), (3, .word 256 false), (4, .word 256 false)], [5, 0, 2], {}⟩ := by
  decide +kernel

/-! ## Hazards -/

/-- U compares the other way (`lt`): refused. -/
theorem reject_otherOrder : cfeCmpOk (i := cfeCmp .lt) = none := by
  decide +kernel

/-- U compares as signed (`sgt`) operands of an unsigned class: refused. -/
theorem reject_signedCmp : cfeCmpOk (i := cfeCmp .sgt) = none := by
  decide +kernel

/-- U swaps the operands: refused. -/
theorem reject_swapped : cfeCmpOk (i := cfeCmp (x := .var 2) (y := .var 0)) = none := by
  decide +kernel

/-- The operands are of a signed class, which U compares unsigned (`gt`): refused. -/
theorem reject_signedClass : cfeCmpOk (a := atCmp (.word 256 true)) = none := by
  decide +kernel

/-- The operands are of two classes: refused. -/
theorem reject_twoClasses : cfeCmpOk (a := atCmp (.word 256 false) (.word 128 false)) = none := by
  decide +kernel

/-- The operands are `bool`s, which have no order: refused. -/
theorem reject_boolOrder : cfeCmpOk (a := atCmp (.word 1 false)) = none := by
  decide +kernel

/-- An operand is not defined yet: refused. -/
theorem reject_undefined : cfeCmpOk (a := ⟨[(3, .word 256 false)], [0, 2], {}⟩) = none := by
  decide +kernel

/-- The result is bound to a U value already bound (an operand's): refused. -/
theorem reject_rebound : cfeCmpOk (i := cfeCmp (dst := (0, .int 1))) = none := by
  decide +kernel

/-- The result is bound to a U value the plan does not hold it in: refused. -/
theorem reject_otherResult : cfeCmpOk (i := cfeCmp (dst := (6, .int 1))) = none := by
  decide +kernel

/-- The result is a word, not an `i1`: refused. -/
theorem reject_wideResult : cfeCmpOk (i := cfeCmp (dst := (5, .int 256))) = none := by
  decide +kernel

end Fe.Link2.Holder
