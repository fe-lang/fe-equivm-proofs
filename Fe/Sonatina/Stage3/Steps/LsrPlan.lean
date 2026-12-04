import Fe.Sonatina.Cfg.AddArith
import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# The intermediate function of a `loop_strength_reduce` step (`s3/loops`)

`loop_strength_reduce` adds, for each address recurrence, a phi `p` at the header of the loop (taking the address of the first
iteration from the preheader and `p + step` from the latch), the statements that compute those two values, and offset adds before
the accesses that need one; and the accesses read `p` (or the offset add) instead of the old address.  The old address stays.

The checker reads the pair `f`, `f'` as two hops: `mid f f'`, the function `f₁` = `f` with the output's new phis and statements added,
refines `f` (`AddFresh`); and `f'` is `f₁` with the uses of each old address replaced by its new one (`aliasesOf`, an `AliasGen`
client).  This file builds `f₁` and the replacements from the pair; it is the untrusted half (the checks decide whether they are right).

* `isNew`: a statement of `f'` that defines results, none of which `f` names.
* `mid f f'`: `f'` with each statement that is not new read back from the body of `f` (the new ones stay), block by block.
* `aliasesOf f₁ f'`: for each statement of a block of `f₁` and the statement of the output at the same place, the operands that differ.
-/

namespace Fe.Sonatina.Stage3.Place.LsrPlan

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-- A statement the output has and the input lacks: it defines results, and none of them is an id of the input. -/
def isNew (ids : List Nat) (s : HStmt) : Bool := !s.dsts.isEmpty && s.dsts.all fun d => !ids.contains d.1

/-- The body of the output with each statement that is not new read back from `fb`, the body of the input, in order. -/
def unmodBody (ids : List Nat) : List HStmt → List HStmt → List HStmt
  | _, [] => []
  | fb, s' :: rest =>
    if isNew ids s' then s' :: unmodBody ids fb rest
    else match fb with
      | s :: fb' => s :: unmodBody ids fb' rest
      | [] => s' :: unmodBody ids [] rest

/-- The input with the output's new phis and statements added: the output with the statements it did not add read back from the
    input.  A block the input lacks stays as the output has it. -/
def mid (f f' : HFunc) : HFunc :=
  let ids := f.ids
  { f' with blocks := f'.blocks.map fun b' => match f.block? b'.id with
      | some b => { b' with body := unmodBody ids b.body b'.body }
      | none => b' }

/-- The aliases the pair shows: where a statement of `f₁` and the statement of `f'` at its place read different variables. -/
def aliasesOf (f₁ f' : HFunc) : List (Nat × Operand) :=
  (f₁.blocks.zip f'.blocks).flatMap fun (b, b') => (b.body.zip b'.body).flatMap fun (s, s') =>
    (s.inst.ops.zip s'.inst.ops).filterMap fun (o, o') => match o, o' with
      | .var x, .var y => if x != y then some (x, .var y) else none
      | _, _ => none

/-- The pair's intermediate checks: `f₁` is `f` with fresh additions, it is in strict SSA form, and `f'` is `f₁` with the aliases
    substituted. -/
def planOk (f f' : HFunc) : Bool × Bool × Bool :=
  let f₁ := mid f f'
  (AddFresh.addOkWithB AddFresh.arithInst f f₁, hPre f₁, decide (mapFunc (aliasesOf f₁ f') f₁ = f'))

end Fe.Sonatina.Stage3.Place.LsrPlan
