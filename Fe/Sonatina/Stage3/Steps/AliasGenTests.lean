import Fe.Sonatina.Stage3.Steps.Gvn

/-!
# Tests of the block-entry location `AliasGen.AtEnter` with an alias that is another phi of the block (`s3/gvn`, G3)

`AtEnter f L ba v o`: `v` is a phi of `ba`, and from each real predecessor its operand is the operand the alias takes (`o` itself, or
`o`'s own operand when `o` is another phi of `ba`), or aliased to it by `L`.  The alias's justification may go around a loop: the
simulation reads, at each block entry, the aliases at the end of the predecessor, which held earlier in the same run.

* `pair`: two loop-invariant phis of a loop header, `v1 = phi (0 block0) (v1 block2)` and `v2 = phi (0 block0) (v2 block2)`; the entry
  `v1 ↦ v2` is justified on the back edge by itself (`v1` aliased to `v2` at the end of `block2`, established at the previous entry).
  Decided by the kernel (`pair_check`), and the substituted function simulates the input (`pair_sim`, `AliasGen.enterSim`).
* `ind`: two induction phis (`v1 = phi (0) (v4)`, `v2 = phi (0) (v5)`, `v4 = add v1 1`, `v5 = add v2 1`), the shape of `from_slice`:
  `v1 ↦ v2` at the header's entry needs `v4 ↦ v5` at the latch's end, and `v4 ↦ v5` (the same instruction read through the aliases)
  needs `v1 ↦ v2` at `v4`'s statement.  `AtEnter` holds of `v1 ↦ v2` given `L`; the client's check of `v4 ↦ v5` (G2's
  `LicmHoist.entryOkBy Gvn.pureOne`) accepts it.
* Refused: the non-congruent cyclic pair (`v5 = add v2 2`: the values are 0, 1, 2 … and 0, 2, 4 …), where `AtEnter` of `v1 ↦ v2` still
  holds because it trusts `L`'s entry `v4 ↦ v5`, and the client's check of that entry refuses it; operands from the preheader that differ
  (0 and 1); a predecessor listed twice with another operand (`enter` reads the first; the check asks every one); an alias that is no phi
  of the block and not in scope at its entry (`v5`, defined in the loop body).
-/

namespace Fe.Sonatina.Stage3.Place.AliasGen.Tests

open Ethereum Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-- A loop: `block0` enters the header `block1`, whose phis are `phis`; `block1` holds `v3 = lt v0 10` and branches to the latch
    `block2` (which holds `latch`) or the exit `block3` (`return v1`). -/
def loop (phis : List Phi) (latch : List HStmt) : HFunc :=
  { name := "loop", params := [(0, .int 256)], rets := [.int 256],
    blocks := [
      { id := 0, phis := [], body := [], term := .base (.jump 1) },
      { id := 1, phis := phis, body := [⟨[(3, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 10))⟩],
        term := .base (.br (.var 3) 2 3) },
      { id := 2, phis := [], body := latch, term := .base (.jump 1) },
      { id := 3, phis := [], body := [], term := .base (.ret [.var 1]) }] }

/-- `v<d>.i256 = phi (0.i256 block0) (v<x> block2)`. -/
def phiOf (d : Nat) (init : Nat) (x : Nat) : Phi := ⟨d, .int 256, [(.imm 256 init, 0), (.var x, 2)]⟩

/-- `v<d>.i256 = add v<x> k.i256`. -/
def addOf (d x k : Nat) : HStmt := ⟨[(d, .int 256)], .base (.bin .add (.var x) (.imm 256 k))⟩

/-! ## Two loop-invariant phis, justified around the loop by their own entry -/

def pair : HFunc := loop [phiOf 1 0 1, phiOf 2 0 2] []

def pairL : List (Nat × Operand) := [(1, .var 2)]

theorem pair_check : (hPre pair && pairL.all fun p => atEnterB pair (Steps.defsOf pair.skel) pair.dom pairL p.1 p.2) = true := by decide +kernel

/-- `return v1` read as `return v2`: the same behaviour, for any calls. -/
theorem pair_sim (c : H.Ctx) (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc pairL pair) pair := by
  have h := pair_check
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact enterSim h.1 fun v o hl => atEnter_of_B h.1 (h.2 (v, o) (Steps.mem_of_lookup hl))

private def atEnter (f : HFunc) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Bool :=
  atEnterB f (Steps.defsOf f.skel) f.dom L v o

-- the preheader's operands differ (0 and 1): refused
#guard !atEnter (loop [phiOf 1 0 1, phiOf 2 1 2] []) pairL 1 (.var 2)
-- `v2` lists `block0` twice, the second with another operand: `enter` reads the first, the check asks every one
#guard !atEnter (loop [phiOf 1 0 1, ⟨2, .int 256, [(.imm 256 0, 0), (.imm 256 1, 0), (.var 2, 2)]⟩] []) pairL 1 (.var 2)
-- without the entry on the back edge: `v1` and `v2` read from `block2` are neither one operand nor aliased
#guard !atEnter pair [(1, .var 2), (2, .var 1)] 1 (.imm 256 0)

/-! ## Two induction phis: the header's entry and the latch's statement justify each other -/

/-- `v1 = phi (0) (v4)`, `v2 = phi (0) (v5)`; the latch `v5 = add v2 k`, `v4 = add v1 1`. -/
def ind (k : Nat) : HFunc := loop [phiOf 1 0 4, phiOf 2 0 5] [addOf 5 2 k, addOf 4 1 1]

def indL : List (Nat × Operand) := [(1, .var 2), (4, .var 5)]

#guard hPre (ind 1) && hPre (ind 2)
-- congruent: `v1 ↦ v2` located at the header's entry (through `v4 ↦ v5` at the latch's end), `v4 ↦ v5` the same instruction
#guard atEnter (ind 1) indL 1 (.var 2)
#guard LicmHoist.entryOkBy Gvn.pureOne (ind 1).defMap (Steps.defsOf (ind 1).skel) (ind 1).dom indL 4 5
-- not congruent (`v5 = add v2 2`): `AtEnter` of `v1 ↦ v2` trusts `L`'s entry `v4 ↦ v5`, which the client's check refuses
#guard atEnter (ind 2) indL 1 (.var 2)
#guard !LicmHoist.entryOkBy Gvn.pureOne (ind 2).defMap (Steps.defsOf (ind 2).skel) (ind 2).dom indL 4 5
-- an alias that is no phi of the header and not in scope at its entry: refused
#guard !atEnter (ind 1) [(1, .var 5)] 1 (.var 5)

end Fe.Sonatina.Stage3.Place.AliasGen.Tests
