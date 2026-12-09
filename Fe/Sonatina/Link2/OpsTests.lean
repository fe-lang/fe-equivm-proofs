import Fe.Sonatina.Link2.EntryTests
import Fe.Sonatina.Link2.FoldTests

/-!
# Comparisons and aggregates against hazards (tips T4c5, T4c6)

C3 (`cmpOk`, `Link2/Ops.lean`) on Holder's program (corpus v23-l2 `top265-O0/WETH9/Holder`, `EntryTests.lean`'s
fixtures): `checked_frame_end`, whose statement 2 is `define 5 = binary (comp gt) 3 4` of two `u256`s, which the plan
holds in U values 0 and 2, and which U computes as `v5 = cmp gt v0 v2`.  The body branches on it, so the checker refuses
the whole plan (more than one block); the statement is decided alone, through the dispatcher (`stmtOk`), from the
checker's state with its operands defined.

- Accepted: the comparison, the result a `bool` held in the fresh `v5`.
- Refused, each a change to one thing the check reads: another U comparison (another order, the signed one, the
  operands swapped); operands of a signed class, of two classes, of the `bool` class for an order; an operand not yet
  defined; the result in a U value already bound, in one the plan does not hold it in, or of another width.

C7 (`aggOk`) on `impl_CallData__new`, whose statement 1 is `define 1 = aggregateMake CallData [v0]`, `v0 = 0` held as the
immediate `0`, carried by U's `v1 = agg.make T [0]`:

- Accepted: the whole plan (`checkFns`, so `FuncSim`), and the statement alone, the aggregate of its type's class.
- Refused: U's field another value, the field of another class or not defined, fewer or more fields, a `zero.T` field,
  the aggregate in a U value already bound or one the plan does not hold it in.

The aggregate fold (`aggFoldOk`) on `input`, whose statement 0 is `define 1 = call impl_CallData__new()`, which the
evaluator computes; U calls the function, so the fold is a synthetic instruction, `v0 = agg.make T [0]`:

- Accepted: the value defined, of its type's class.
- Refused: another constant, an immediate of another width, a U value for the field, the aggregate in a U value already
  bound or one the plan does not hold it in.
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

/-! ## C7: aggregates -/

/-- `impl_CallData__new`'s plan: statement 0 `define 0 = 0` (a fold, held as the immediate `0`), statement 1 `define 1 =
    aggregateMake CallData [v0]`, carried by U's `v1 = agg.make T [0]`. -/
def cdnRec : FnRec := records.impl_CallData__new

/-- `impl_CallData__new`'s body. -/
def cdnBody : Body := Reader.bodyOf P (cdnRec.func?.getD 0)

/-- U's instruction for statement 1, as U has it. -/
def cdnU : HStmt := (((irU.module.func? cdnRec.symbol).bind fun f => f.block? 1).bind (·.body.head?)).getD default

/-- The aggregate type of U's `agg.make`. -/
def cdnT : Fe.Sonatina.Ty :=
  match cdnU.inst with
  | .aggMake T _ => T
  | _ => .int 1

/-- An `agg.make` of `cdnT` (by default U's: `v1 = agg.make T [0]`). -/
def cdnAgg (args : List AggArg := [.op (.imm 256 0)]) (dst : Nat := 1) : HStmt := ⟨[(dst, cdnT)], .aggMake cdnT args⟩

/-- The checker's state at statement 1: the field defined (a `u256` by default), no U value bound. -/
def atAgg (c : Class := .word 256 false) (dU : List Nat := []) : Abs := ⟨[(0, c)], dU, {}⟩

/-- Statement 1 from the state `a`, against `i`, through the dispatcher. -/
def cdnAggOk (a : Abs := atAgg) (i : HStmt := cdnAgg) : Option Abs :=
  stmtOk P [] cdnBody cdnRec a (Reader.stmtAt cdnBody 1) [i]

/-- `cdnAgg`'s default is U's instruction. -/
theorem cdnU_eq : (cdnU == cdnAgg) = true := by
  decide +kernel

/-- The whole plan is accepted, so it simulates its body. -/
theorem accept_newCallData : checkFns P irU.module [cdnRec] = true := by
  decide +kernel

theorem newCallData_sim : FuncSim P irU.module cdnRec :=
  checkFn_sound accept_newCallData List.mem_cons_self

/-- The aggregate: defined, of its type's class, its U value bound. -/
theorem accept_agg :
    cdnAggOk = some ⟨[(1, .agg (.cons (.word 256 false) .nil)), (0, .word 256 false)], [1], {}⟩ := by
  decide +kernel

/-- U builds the aggregate of another value than the field's: refused. -/
theorem reject_otherField : cdnAggOk (i := cdnAgg [.op (.imm 256 1)]) = none := by
  decide +kernel

/-- The field is of another class than the aggregate's field: refused. -/
theorem reject_fieldClass : cdnAggOk (a := atAgg (.word 128 false)) = none := by
  decide +kernel

/-- The field is not defined yet: refused. -/
theorem reject_fieldUndefined : cdnAggOk (a := ⟨[], [], {}⟩) = none := by
  decide +kernel

/-- U builds an aggregate of no field, or of two: refused. -/
theorem reject_fieldCount :
    cdnAggOk (i := cdnAgg []) = none ∧ cdnAggOk (i := cdnAgg [.op (.imm 256 0), .op (.imm 256 0)]) = none := by
  decide +kernel

/-- U's field is a `zero.T`, not the field's operand: refused. -/
theorem reject_zeroField : cdnAggOk (i := cdnAgg [.zero cdnT]) = none := by
  decide +kernel

/-- The aggregate is bound to a U value already bound: refused. -/
theorem reject_aggRebound : cdnAggOk (a := atAgg (dU := [1])) = none := by
  decide +kernel

/-- The aggregate is bound to a U value the plan does not hold it in: refused. -/
theorem reject_aggOtherResult : cdnAggOk (i := cdnAgg (dst := 2)) = none := by
  decide +kernel

/-! ## The aggregate fold -/

/-- `input`'s plan: statement 0 `define 1 = call impl_CallData__new()`, which the evaluator computes (the aggregate of
    `0`); U calls the function, `v0 = call impl_CallData__new()`. -/
def inRec : FnRec := records.input

/-- `input`'s body. -/
def inBody : Body := Reader.bodyOf P (inRec.func?.getD 0)

/-- Statement 0 from the state `a`, against `i` (by default the fold: `v0 = agg.make T [0]`), through the dispatcher. -/
def inFoldOk (a : Abs := ⟨[], [], {}⟩) (i : HStmt := cdnAgg (dst := 0)) : Option Abs :=
  stmtOk P [] inBody inRec a (Reader.stmtAt inBody 0) [i]

/-- The call computed, carried by the aggregate of its value's immediate: defined, its U value bound. -/
theorem accept_aggFold : inFoldOk = some ⟨[(1, .agg (.cons (.word 256 false) .nil))], [0], {}⟩ := by
  decide +kernel

/-- U builds the aggregate of another constant: refused. -/
theorem reject_foldOtherConst : inFoldOk (i := cdnAgg [.op (.imm 256 1)] 0) = none := by
  decide +kernel

/-- U's field is an immediate of another width: refused. -/
theorem reject_foldWidth : inFoldOk (i := cdnAgg [.op (.imm 128 0)] 0) = none := by
  decide +kernel

/-- U's field is a U value, not an immediate: refused. -/
theorem reject_foldVar : inFoldOk (a := ⟨[], [3], {}⟩) (i := cdnAgg [.op (.var 3)] 0) = none := by
  decide +kernel

/-- The aggregate is bound to a U value already bound: refused. -/
theorem reject_foldRebound : inFoldOk (a := ⟨[], [0], {}⟩) = none := by
  decide +kernel

/-- The aggregate is bound to a U value the plan does not hold it in: refused. -/
theorem reject_foldOtherResult : inFoldOk (i := cdnAgg (dst := 1)) = none := by
  decide +kernel

end Fe.Link2.Holder
