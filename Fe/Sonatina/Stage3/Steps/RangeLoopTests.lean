import Fe.Sonatina.Stage3.Steps.RangeRelTests
import Fe.Sonatina.Stage3.Steps.BranchPruneRangeTests

/-!
# Tests of the claims around loops (`Cfg/RangeHint.lean` `loopHintT`, `s3/rangerel` class A)

The checker finds the claim of a loop header's phi itself: rounds over every edge to a fixpoint, widening a header's claim that still grows,
then narrowing sweeps that give back the bound of the loop's exit test (`loopHintT`), met with the forward claims and kept only if the meet
claims at least what they do (`deriveHintT`).  Nothing of it is trusted: `hintOk` checks the result.

The shape of `Ecrecover`'s loop (corpus v21 `-Os`): `v1 = phi (0, v4)` at the header, the exit test `lt v1 @K@` there, `v4 = add v1 1` on
the back edge; the body decides `@C@`.  Accepted: `lt v1 5` in a loop to 3 (`v1 ∈ [0, 2]` in the body), and `lt v1 100` in a loop to 100
(the bound does not depend on the trip count).  Refused: `lt v1 99` in a loop to 100 (`v1 = 99`), and the wrong edge.  A loop that exits
on `ne v1 8`: no edge gives a bound back (`8` is no end of the widened claim), so only the compiler's claim `v1 ∈ [0, 8]` at the header,
inductive (the edge where `v1 ≠ 8` drops the end `8`), decides `lt v1 8` in the body; a claim that is not inductive does not.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.LoopTests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.BranchPrune.RelTests (accepts refuses)
open Fe.Sonatina.Stage3.Place.BranchPrune.RangeTests (acceptsR refusesR)

def loop (k c b : String) : String := "
func private %f() -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v4 block3);
        v2.i1 = lt v1 @K@;
        br v2 block2 block5;

    block2:
        v3.i1 = @C@;
        @B@

    block3:
        v4.i256 = add v1 1.i256;
        jump block1;

    block4:
        evm_revert_word 1.i256 1.i256;

    block5:
        return v1;
}
".replace "@K@" k |>.replace "@C@" c |>.replace "@B@" b

def br : String := "br v3 block3 block4;"

-- a loop to 3: `v1 ∈ [0, 3]` at the header, `[0, 2]` in the body, `lt v1 5` is true
#guard accepts (loop "3.i256" "lt v1 5.i256" br) (loop "3.i256" "lt v1 5.i256" "jump block3;")
-- a loop to 100: `v1 ∈ [0, 99]` in the body whatever the number of rounds, `lt v1 100` is true
#guard accepts (loop "100.i256" "lt v1 100.i256" br) (loop "100.i256" "lt v1 100.i256" "jump block3;")
-- `lt v1 99` is not: `v1 = 99`
#guard refuses (loop "100.i256" "lt v1 99.i256" br) (loop "100.i256" "lt v1 99.i256" "jump block3;")
-- the wrong edge: `lt v1 5` is true in a loop to 3
#guard refuses (loop "3.i256" "lt v1 5.i256" br) (loop "3.i256" "lt v1 5.i256" "jump block4;")
-- the bound comes from the exit test only: `ge v1 3` false at the header is the same test
#guard accepts ((loop "3.i256" "lt v1 5.i256" br).replace "v2.i1 = lt v1 3.i256;\n        br v2 block2 block5;"
    "v2.i1 = ge v1 3.i256;\n        br v2 block5 block2;")
  ((loop "3.i256" "lt v1 5.i256" "jump block3;").replace "v2.i1 = lt v1 3.i256;\n        br v2 block2 block5;"
    "v2.i1 = ge v1 3.i256;\n        br v2 block5 block2;")

/-- A loop exiting on `ne v1 8`, whose body branches on a parameter `v0` to the latch directly or through `block6`, which decides `@C@`
    by `@B@` (so the decided comparison does not bound the back edge). -/
def neLoop (b : String) : String := "
func private %f(v0.i1) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v4 block3);
        v2.i1 = ne v1 8.i256;
        br v2 block2 block5;

    block2:
        br v0 block6 block3;

    block6:
        v3.i1 = lt v1 8.i256;
        @B@

    block3:
        v4.i256 = add v1 1.i256;
        jump block1;

    block4:
        evm_revert_word 1.i256 1.i256;

    block5:
        return v1;
}
".replace "@B@" b

#guard refusesR [] (neLoop br) (neLoop "jump block3;")
#guard acceptsR [(1, [(1, ⟨0, 8⟩)])] (neLoop br) (neLoop "jump block3;")
-- not inductive: the back edge gives `[1, 8]`
#guard refusesR [(1, [(1, ⟨0, 7⟩)])] (neLoop br) (neLoop "jump block3;")
-- the wrong edge, with the record: `v1 ∈ [0, 7]` in the body, `lt v1 8` is true
#guard refusesR [(1, [(1, ⟨0, 8⟩)])] (neLoop br) (neLoop "jump block4;")

end Fe.Sonatina.Stage3.Place.BranchPrune.LoopTests
