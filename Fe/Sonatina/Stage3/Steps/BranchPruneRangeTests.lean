import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.BranchPruneTests

/-!
# Tests of the check of the branches the ranges decide (`Stage3/Steps/BranchPruneRange.lean`, `s3/prune`)

`BranchPrune.checkFuncR [] [] f f'` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by `checkFuncR` and by
`whyFuncR`, each rejected one rejected by both, for the reason `whyFuncR` names.  A text that does not parse is a failed test.

Accepted: a comparison of a masked value (`and x 255`, in `[0, 255]`) with immediates, each of `lt`, `le`, `gt`, `ge`, true and false;
`is_zero` of a value with a lower bound (`add (and x 255) 1`) and of one with a zero upper bound (`and x 0`); the false edge of a
comparison, which bounds the compared word in the block it goes to (the shape of the ABI decoding of a narrow integer); the size
of the calldata against `2 ^ 64`; nothing decided.

Rejected: a comparison the intervals overlap on (`lt (and x 255) 255`); a word nothing bounds; the true edge of a comparison used as
the false edge; a branch made the jump to the target the condition does not take; a parameter (no claim is made of a parameter); a
changed statement in the block that stays; an input that is not strict SSA.

The claims of CAE (`BranchPruneZ.lean`), where the integer claims of the `.int` transfer decide nothing (`byInt` is false): a
`zext` of an `i8` against immediates and under `is_zero` (`ivDecided`), the same plus one against it (`decidedRel`), a value against
itself (`selfDecided`), the overflow flag of `uaddo` on it (`Cae.FlagAt`).  Refused there: an overlap, the jump the condition does not
take, a signed comparison (`Iv.decideU` decides only the unsigned ones, `eq` and `ne`), two different values, a word plus one against
it, the flag of `uaddo` on a word nothing bounds.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.RangeTests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read blocks terms has)
open Fe.Sonatina.Cfg.RangeH (Hint)

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFuncR [] [] [] f f', whyFuncR [] [] [] f f')

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- A function whose first block makes a word `v0`, its low byte `v5` (in `[0, 255]`), a condition `v1` and a branch on it. -/
def input (cond br : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        @C@
        @B@

    block1:
        v2.i256 = add v5 1.i256;
        return v2;

    block2:
        return v5;
}
".replace "@C@" cond |>.replace "@B@" br

/-- The same with the branch made the jump to `t` and the other block removed. -/
def pruned (cond t keep : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        @C@
        jump @T@;

    @K@
}
".replace "@C@" cond |>.replace "@T@" t |>.replace "@K@" keep

def b1 : String := "block1:
        v2.i256 = add v5 1.i256;
        return v2;"

def b2 : String := "block2:
        return v5;"

def live (t : String) : String := if t == "block1" then b1 else b2

/-! ## The texts are what they say -/

#guard blocks (input "v1.i1 = lt v5 256.i256;" "br v1 block1 block2;") == some [0, 1, 2]
#guard blocks (pruned "v1.i1 = lt v5 256.i256;" "block1" b1) == some [0, 1]
#guard terms (pruned "v1.i1 = lt v5 256.i256;" "block1" b1) ==
  some [.base (.jump 1), .base (.ret [.var 2])]

/-! ## A masked value against immediates -/

-- `v5 ∈ [0, 255]`: each comparison with an immediate outside or at the end of the interval
#guard accepts (input "v1.i1 = lt v5 256.i256;" "br v1 block1 block2;") (pruned "v1.i1 = lt v5 256.i256;" "block1" b1)
#guard accepts (input "v1.i1 = le v5 255.i256;" "br v1 block1 block2;") (pruned "v1.i1 = le v5 255.i256;" "block1" b1)
#guard accepts (input "v1.i1 = ge v5 0.i256;" "br v1 block1 block2;") (pruned "v1.i1 = ge v5 0.i256;" "block1" b1)
#guard accepts (input "v1.i1 = gt v5 255.i256;" "br v1 block1 block2;") (pruned "v1.i1 = gt v5 255.i256;" "block2" b2)
#guard accepts (input "v1.i1 = gt v5 255.i256;" "br v1 block2 block1;") (pruned "v1.i1 = gt v5 255.i256;" "block1" b1)
#guard accepts (input "v1.i1 = ge v5 256.i256;" "br v1 block1 block2;") (pruned "v1.i1 = ge v5 256.i256;" "block2" b2)
#guard accepts (input "v1.i1 = lt 255.i256 v5;" "br v1 block1 block2;") (pruned "v1.i1 = lt 255.i256 v5;" "block2" b2)

/-! ## `is_zero` -/

-- a value with a lower bound is not zero; one with a zero upper bound is
#guard accepts (input "v6.i256 = add v5 1.i256;\n        v1.i1 = is_zero v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = add v5 1.i256;\n        v1.i1 = is_zero v6;" "block2" b2)
#guard accepts (input "v6.i256 = and v0 0.i256;\n        v1.i1 = is_zero v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = and v0 0.i256;\n        v1.i1 = is_zero v6;" "block1" b1)

/-! ## Nothing decided -/

#guard accepts (input "v1.i1 = lt v5 255.i256;" "br v1 block1 block2;") (input "v1.i1 = lt v5 255.i256;" "br v1 block1 block2;")

/-! ## Refused -/

-- the intervals overlap (`v5 = 255` and `v5 < 255` is false there, `v5 = 0` it is true)
#guard rejects "not decided by the range claims" (input "v1.i1 = lt v5 255.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = lt v5 255.i256;" "block1" b1)
#guard rejects "not decided by the range claims" (input "v1.i1 = lt v5 255.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = lt v5 255.i256;" "block2" b2)
-- a bound inside the interval decides nothing, in either direction
#guard rejects "not decided by the range claims" (input "v1.i1 = ge v5 100.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = ge v5 100.i256;" "block1" b1)
#guard rejects "not decided by the range claims" (input "v1.i1 = ge v5 100.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = ge v5 100.i256;" "block2" b2)
-- two claimed values whose intervals overlap
#guard rejects "not decided by the range claims"
  (input "v6.i256 = and v0 255.i256;\n        v1.i1 = gt v5 v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = and v0 255.i256;\n        v1.i1 = gt v5 v6;" "block2" b2)
#guard rejects "not decided by the range claims"
  (input "v6.i256 = and v0 255.i256;\n        v1.i1 = lt v5 v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = and v0 255.i256;\n        v1.i1 = lt v5 v6;" "block1" b1)
-- `is_zero` of a value in `[0, 1]`
#guard rejects "not decided by the range claims"
  (input "v6.i256 = and v0 1.i256;\n        v1.i1 = is_zero v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = and v0 1.i256;\n        v1.i1 = is_zero v6;" "block1" b1)
#guard rejects "not decided by the range claims"
  (input "v6.i256 = and v0 1.i256;\n        v1.i1 = is_zero v6;" "br v1 block1 block2;")
  (pruned "v6.i256 = and v0 1.i256;\n        v1.i1 = is_zero v6;" "block2" b2)
-- a word nothing bounds
#guard rejects "not decided by the range claims" (input "v1.i1 = lt v0 256.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = lt v0 256.i256;" "block1" b1)
-- the jump to the target the decided condition does not take
#guard refuses (input "v1.i1 = lt v5 256.i256;" "br v1 block1 block2;") (pruned "v1.i1 = lt v5 256.i256;" "block2" b2)
#guard refuses (input "v1.i1 = gt v5 255.i256;" "br v1 block1 block2;") (pruned "v1.i1 = gt v5 255.i256;" "block1" b1)
-- a changed statement in the block that stays
#guard refuses (input "v1.i1 = lt v5 256.i256;" "br v1 block1 block2;")
  ((pruned "v1.i1 = lt v5 256.i256;" "block1" b1).replace "and v0 255.i256" "and v0 127.i256")
-- a parameter has no claim
#guard rejects "not decided by the range claims"
  ((input "v1.i1 = lt v7 256.i256;" "br v1 block1 block2;").replace "%f()" "%f(v7.i256)")
  ((pruned "v1.i1 = lt v7 256.i256;" "block1" b1).replace "%f()" "%f(v7.i256)")

/-! ## The false edge of a comparison bounds the word -/

def edge : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v1.i1 = gt v0 255.i256;
        br v1 block3 block1;

    block1:
        v3.i1 = lt v0 256.i256;
        br v3 block2 block3;

    block2:
        return 1.i256;

    block3:
        return 0.i256;
}
"

def edgePruned : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v1.i1 = gt v0 255.i256;
        br v1 block3 block1;

    block1:
        v3.i1 = lt v0 256.i256;
        jump block2;

    block2:
        return 1.i256;

    block3:
        return 0.i256;
}
"

#guard blocks edge == some [0, 1, 2, 3]
#guard terms edgePruned == some [.base (.br (.var 1) 3 1), .base (.jump 2), .base (.ret [.imm 256 1]), .base (.ret [.imm 256 0])]
#guard accepts edge edgePruned
-- the same on the other edge: on the true edge of `gt v0 255` the word is at least 256, so `lt v0 256` is false there
#guard accepts (edge.replace "br v1 block3 block1;" "br v1 block1 block3;")
  (edgePruned.replace "br v1 block3 block1;" "br v1 block1 block3;" |>.replace "jump block2;" "jump block3;")
#guard refuses (edge.replace "br v1 block3 block1;" "br v1 block1 block3;")
  (edgePruned.replace "br v1 block3 block1;" "br v1 block1 block3;")
-- without the comparison on the edge the word is unbounded
#guard refuses (edge.replace "gt v0 255.i256" "gt v0 256.i256") (edgePruned.replace "gt v0 255.i256" "gt v0 256.i256")

/-! ## The size of the calldata (under `CalldataFits`) -/

def size (c : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_size;
        @C@
        br v1 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 0.i256;
}
".replace "@C@" c

def sizePruned (c t keep : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_size;
        @C@
        jump @T@;

    @K@
}
".replace "@C@" c |>.replace "@T@" t |>.replace "@K@" keep

#guard accepts (size "v1.i1 = lt v0 18446744073709551616.i256;")
  (sizePruned "v1.i1 = lt v0 18446744073709551616.i256;" "block1" "block1:\n        return 1.i256;")
-- one less is not decided
#guard refuses (size "v1.i1 = lt v0 18446744073709551615.i256;")
  (sizePruned "v1.i1 = lt v0 18446744073709551615.i256;" "block1" "block1:\n        return 1.i256;")

/-! ## An input that is not in strict SSA form -/

#guard rejects "strict SSA" (input "v1.i1 = lt v5 256.i256;\n        v1.i1 = lt v5 256.i256;" "br v1 block1 block2;")
  (pruned "v1.i1 = lt v5 256.i256;" "block1" b1)

/-! ## The claims of CAE -/

/-- The pair's conditions decided by the integer claims of the `.int` transfer (`wfRB`, without a record). -/
def byInt (f f' : String) : Bool :=
  match read f, read f' with
  | .ok f, .ok f' =>
    let pre := Cfg.RangeH.hintPre f
    let R := Cfg.RangeH.deriveHintT .int f pre []
    Cfg.RangeH.hintOk f R && match decideOf f f' with
      | some L => wfRB f R (Cfg.RangeH.wordHint f pre []) L
      | none => false
  | _, _ => false

/-- A function whose first block makes a word `v0`, the `zext` `v5` of its low byte (in `[0, 255]` by CAE's `zext` rule and by the
    declared width of `v3`), a condition `v1` and a branch on it. -/
def zin (cond br : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v3.i8 = trunc v0 i8;
        v5.i256 = zext v3 i256;
        @C@
        @B@

    block1:
        v2.i256 = add v5 1.i256;
        return v2;

    block2:
        return v5;
}
".replace "@C@" cond |>.replace "@B@" br

/-- The same with the branch made the jump to `t` and the other block removed. -/
def zout (cond t keep : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v3.i8 = trunc v0 i8;
        v5.i256 = zext v3 i256;
        @C@
        jump @T@;

    @K@
}
".replace "@C@" cond |>.replace "@T@" t |>.replace "@K@" keep

def zpair (cond t : String) : String × String :=
  (zin cond "br v1 block1 block2;", zout cond t (live t))

-- the intervals of the operands' words
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v1.i1 = lt v5 256.i256;" "block1")
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v1.i1 = gt v5 255.i256;" "block2")
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v6.i256 = add v5 1.i256;\n        v1.i1 = is_zero v6;" "block2")
#guard (fun (a, b) => refuses a b) (zpair "v1.i1 = lt v5 256.i256;" "block2")
#guard (fun (a, b) => rejects "not decided by the range claims" a b) (zpair "v1.i1 = lt v5 255.i256;" "block1")
#guard (fun (a, b) => rejects "not decided by the range claims" a b) (zpair "v1.i1 = slt v5 0.i256;" "block2")
-- one operand the other plus an immediate, the wrap excluded by the claims
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v6.i256 = add v5 1.i256;\n        v1.i1 = lt v6 v5;" "block2")
#guard (fun (a, b) => rejects "not decided by the range claims" a b)
  (zpair "v6.i256 = add v0 1.i256;\n        v1.i1 = lt v6 v0;" "block2")
-- a value against itself
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v1.i1 = lt v0 v0;" "block2")
#guard (fun (a, b) => accepts a b && !byInt a b) (zpair "v1.i1 = eq v0 v0;" "block1")
#guard (fun (a, b) => rejects "not decided by the range claims" a b)
  (zpair "v6.i256 = evm_calldata_load 36.i256;\n        v1.i1 = lt v0 v6;" "block2")
-- the flag of a checked statement
#guard (fun (a, b) => accepts a b && !byInt a b)
  ((zpair "(v6.i256, v1.i1) = uaddo v5 1.i256;" "block2"))
#guard (fun (a, b) => rejects "not decided by the range claims" a b)
  (zpair "(v6.i256, v1.i1) = uaddo v0 1.i256;" "block2")

/-! ## A loop header's claim

A counter `v1 = phi (0, v6)` with `v6 = and (add v1 1) 7` and the guard `lt v1 8`.  The forward claims start from the entry edge
(`v1 ∈ [0, 0]`), which the back edge (`v6 ∈ [0, 7]`) breaks; the claims around loops (`RangeH.loopHintT`: every edge, back edges included)
find `v1 ∈ [0, 7]` at the header, `hintOk` checks it, and the guard is true, with no record.  The compiler's claim `v1 ∈ [0, 7]` is inductive
and agrees; a recorded claim that is not inductive (`[0, 6]`, `[0, 0]`) is dropped, one that does not decide the guard (`[0, 8]`) is met with
the derived one: none of them changes the verdict.  The record is a seed, never trusted.  A loop whose claim only the record gives:
`RangeLoopTests`.
-/

def runR (record : Hint) (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFuncR [] [] record f f', whyFuncR [] [] record f f')

def acceptsR (record : Hint) (f f' : String) : Bool :=
  match runR record f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refusesR (record : Hint) (f f' : String) : Bool :=
  match runR record f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def counter (br : String) : String := "
func private %f() -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v6 block2);
        v2.i1 = lt v1 8.i256;
        @B@

    block2:
        v4.i256 = add v1 1.i256;
        v6.i256 = and v4 7.i256;
        jump block1;

    block3:
        return v1;
}
".replace "@B@" br

def counterPruned : String := "
func private %f() -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v6 block2);
        v2.i1 = lt v1 8.i256;
        jump block2;

    block2:
        v4.i256 = add v1 1.i256;
        v6.i256 = and v4 7.i256;
        jump block1;
}
"

#guard blocks (counter "br v2 block2 block3;") == some [0, 1, 2, 3]
#guard blocks counterPruned == some [0, 1, 2]
-- the claim at the header without the record
#guard acceptsR [] (counter "br v2 block2 block3;") counterPruned
-- the compiler's claim is inductive and decides the guard
#guard acceptsR [(1, [(1, ⟨0, 7⟩)])] (counter "br v2 block2 block3;") counterPruned
-- the guard decided true: the jump to the other target is refused
#guard refusesR [(1, [(1, ⟨0, 7⟩)])] (counter "br v2 block2 block3;")
  (counterPruned.replace "jump block2;\n\n    block2:" "jump block3;\n\n    block2:")
#guard refusesR [] (counter "br v2 block2 block3;")
  (counterPruned.replace "jump block2;\n\n    block2:" "jump block3;\n\n    block2:")
-- a claim that is not inductive is dropped, one that does not decide the guard is met with the derived one
#guard acceptsR [(1, [(1, ⟨0, 6⟩)])] (counter "br v2 block2 block3;") counterPruned
#guard acceptsR [(1, [(1, ⟨0, 0⟩)])] (counter "br v2 block2 block3;") counterPruned
#guard acceptsR [(1, [(1, ⟨0, 8⟩)])] (counter "br v2 block2 block3;") counterPruned
-- a claim about another block or value claims nothing at the header
#guard acceptsR [(2, [(1, ⟨0, 7⟩)])] (counter "br v2 block2 block3;") counterPruned
#guard acceptsR [(1, [(4, ⟨0, 7⟩)])] (counter "br v2 block2 block3;") counterPruned

/-! ## A recorded claim the check cannot keep does not hide a derived one

`v5 = and v0 255` has the derived claim `[0, 255]` at the next block.  A recorded claim `[0, 1]` for it is stronger and not inductive: it is
dropped, and the derived claim stays, so `lt v5 256` is still decided.  (The record replaces the derived claims of the blocks it names
unless the derived ones are kept behind it: the first version of the seed lost 93 of the 95 branches of the corpus.) -/

def next (cond br : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        @C@
        @B@

    block2:
        return v5;

    block3:
        return 0.i256;
}
".replace "@C@" cond |>.replace "@B@" br

def nextPruned (cond : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        @C@
        jump block2;

    block2:
        return v5;
}
".replace "@C@" cond

#guard acceptsR [] (next "v1.i1 = lt v5 256.i256;" "br v1 block2 block3;") (nextPruned "v1.i1 = lt v5 256.i256;")
#guard acceptsR [(1, [(5, ⟨0, 1⟩)])] (next "v1.i1 = lt v5 256.i256;" "br v1 block2 block3;") (nextPruned "v1.i1 = lt v5 256.i256;")
#guard acceptsR [(1, [(5, ⟨0, 255⟩)])] (next "v1.i1 = lt v5 256.i256;" "br v1 block2 block3;") (nextPruned "v1.i1 = lt v5 256.i256;")
-- a recorded claim does not decide what the check cannot derive: `v5 ∈ [0, 1]` is not inductive, so `lt v5 2` stays open
#guard refusesR [(1, [(5, ⟨0, 1⟩)])] (next "v1.i1 = lt v5 2.i256;" "br v1 block2 block3;") (nextPruned "v1.i1 = lt v5 2.i256;")

/-! ## The record cannot make the check worse (`deriveHint` meets the derivation with and without it)

`v7 = add v5 1` has the derived claim `[1, 256]` at block 2, resting on `v5 ∈ [0, 255]` at block 1.  A wrong recorded claim `v5 ∈ [0, 1]` at
block 1 is dropped by `prune`; a seed that mixed the record into the one derivation took the claim for `v7` down with it, and `lt v7 300`
was no longer decided (the regression of the first seed: 25 branches of the corpus lost, none gained). -/

def chain (cond br : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v7.i256 = add v5 1.i256;
        jump block2;

    block2:
        @C@
        @B@

    block3:
        return v7;

    block4:
        return 0.i256;
}
".replace "@C@" cond |>.replace "@B@" br

def chainPruned (cond : String) : String := "
func private %f() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v7.i256 = add v5 1.i256;
        jump block2;

    block2:
        @C@
        jump block3;

    block3:
        return v7;
}
".replace "@C@" cond

#guard acceptsR [] (chain "v1.i1 = lt v7 300.i256;" "br v1 block3 block4;") (chainPruned "v1.i1 = lt v7 300.i256;")
#guard acceptsR [(1, [(5, ⟨0, 1⟩)])] (chain "v1.i1 = lt v7 300.i256;" "br v1 block3 block4;") (chainPruned "v1.i1 = lt v7 300.i256;")
#guard acceptsR [(1, [(5, ⟨0, 1⟩)]), (2, [(7, ⟨1, 2⟩)])] (chain "v1.i1 = lt v7 300.i256;" "br v1 block3 block4;")
  (chainPruned "v1.i1 = lt v7 300.i256;")
-- a valid recorded claim weaker than the derived one does not hide it
#guard acceptsR [(1, [(5, ⟨0, 65535⟩)])] (next "v1.i1 = lt v5 256.i256;" "br v1 block2 block3;") (nextPruned "v1.i1 = lt v5 256.i256;")
-- what the claims do not decide stays open, with any record
#guard refusesR [(1, [(5, ⟨0, 1⟩)])] (chain "v1.i1 = lt v7 100.i256;" "br v1 block3 block4;") (chainPruned "v1.i1 = lt v7 100.i256;")

end Fe.Sonatina.Stage3.Place.BranchPrune.RangeTests
