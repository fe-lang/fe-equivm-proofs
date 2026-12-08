import Fe.Sonatina.Cfg.HopCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConst

/-!
# The branches a threaded hop decides (`s4/passes/DESIGN-CFG.md` §3.3, tip T4)

`jump_thread` moves a slot of a predecessor `P` past a block `B` whose branch `P` knows: the copies of `B`'s statements at the end
of `P` fold to the condition's value, or the condition is compared with zero in a way that is always false, or `P`'s own branch is
on the condition.  `hopKb` is the knowledge `Cfg.Hop.checkFunc` decides those branches by:

- an immediate is its word;
- a copy of the output block (`poolConsts`) whose operands are immediates or earlier such copies folds to a constant (`foldK`,
  `ImmFold.foldOf`, and a comparison of a value with itself, `selfOf`), or is `gt 0 x` or `lt x 0` (false whatever `x` is);
- on the slot the output block's `br` on `r` takes, `r` is not zero (the first slot) or zero (the second).
-/

namespace Fe.Sonatina.Stage3.Place.HopDecide

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop
open Fe.Sonatina.Stage3.Place.BranchPrune (Konst foldK)
open Fe.Sonatina.Stage3.Place (ImmFold.aliasOp)

/-- `v = gt 0 x` or `v = lt x 0`: false, whatever `x` is. -/
def zeroCmp (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.cmp .gt (.imm _ 0) _) => some (v, 1, 0)
  | [(v, _)], .base (.cmp .lt _ (.imm _ 0)) => some (v, 1, 0)
  | _, _ => none

/-- The constant a copy computes from the constants `K` of the copies before it: a fold, or a comparison with zero that is
    false once the constants are substituted. -/
def knownOf (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldK K s).or (zeroCmp (s.mapOps (ImmFold.aliasOp K.alias)))

/-- The constants of the copies, the last copy first. -/
def poolConsts (pool : List HStmt) : Konst :=
  pool.foldl (fun K s => match knownOf K s with
    | some e => e :: K
    | none => K) []

/-- What the output block's own branch says of its condition on the slot `i` it takes. -/
def pinOf (t' : HTerm) (i y : Nat) : Option Fact :=
  match t' with
  | .base (.br (.var r) _ _) => if r == y then some (if i == 0 then .nonzero else .word 0) else none
  | _ => none

/-- The knowledge of `jump_thread`'s branches: immediates, the constants of the copies, the output block's own branch. -/
def hopKb : KB := fun pool t' i o => match o with
  | .imm _ n => some (.word n)
  | .var y => (pinOf t' i y).or (((poolConsts pool).find? (·.1 == y)).map fun (_, _, n) => .word n)

end Fe.Sonatina.Stage3.Place.HopDecide
