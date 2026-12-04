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
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.RangeTests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read blocks terms has)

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

end Fe.Sonatina.Stage3.Place.BranchPrune.RangeTests
