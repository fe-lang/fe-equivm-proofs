import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.BranchPruneTests
import Fe.Sonatina.Stage3.Steps.KbAliasTests

/-!
# Tests of the comparisons decided by a definition, `shl` by an immediate, `eq`/`ne` at an end of an interval, alignment (`s3/rangerel`)

`BranchPrune.checkFuncR [] [] [] f f'` on hand-written pairs in the IR text syntax: each accepted pair is accepted by the checker and by
`whyFuncR`, each refused one by both.  Each refused pair is one the checker must refuse: the comment gives the values at which the
branch goes the way the step did not take.

* `lt (x + c) x` and `lt x (x - c)` (`RangeRel.decidedRel`): accepted where a branch bounds `x`'s word; refused where nothing bounds it
  (`x = 2 ^ 256 - 1`), where `c` exceeds the room the bound leaves, for a pointer with no bound, the comparison the other way round, and
  the `sub` form with no lower bound.
* `shl 1 y` is at most `2 ^ 256 - 2` (`shlTop`, an INTEGER claim whatever `y` is): `lt (shl 1 y + 1) (shl 1 y)` is false; `shl 0 y` and a
  step of 2 leave no room.
* `eq`/`ne` (`resultCond`, `Facts.refine`): `x ∈ [1, 255]` and `eq x 1` false give `x ∈ [2, 255]`; an inner point refines nothing; on the
  edge where `eq x 1` is TRUE, `lt x 2` is true; `eq` of disjoint intervals is decided by the claims (also for `known_bits_simplify`).
* `is_zero (and x m)` with `x` a multiple of `2 ^ t` by its definitions and `m < 2 ^ t` (`RangeRel.decidedAlign`): accepted for
  `add 32 (shl 5 y)` and `31`, also of a pointer `y`; refused for `add 31`, `m = 32`, `shl 4`, and an address with nothing known.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.RelTests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read)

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

/-! ## `lt (x + c) x`: the shape of `OffsetProbe`'s `copy_dynamic_payload_from_with_input_len` (corpus v21) -/

/-- `x = v1`, a parameter, bounded by `@B0@`; `v3 = @S@`, `v4 = @C@`; `@B1@` the branch on `v4`. -/
def off (b0 s c b1 : String) : String := "
func private %f(v1.i256) -> i256 {
    block0:
        v2.i1 = gt v1 160.i256;
        @B0@

    block9:
        evm_revert_word 1.i256 17.i256;

    block1:
        v3.i256 = @S@;
        v4.i1 = @C@;
        @B1@

    block2:
        evm_revert_word 1.i256 18.i256;

    block3:
        return v3;
}
".replace "@B0@" b0 |>.replace "@S@" s |>.replace "@C@" c |>.replace "@B1@" b1

def bounded : String := "br v2 block9 block1;"
def unbounded : String := "jump block1;"

-- `v1 ≤ 160`: `v3 = v1 + 32` does not wrap, so `lt v3 v1` is false
#guard accepts (off bounded "add v1 32.i256" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 32.i256" "lt v3 v1" "jump block3;")
-- the immediate first
#guard accepts (off bounded "add 32.i256 v1" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add 32.i256 v1" "lt v3 v1" "jump block3;")
-- `gt`, `ge`, `ne` decided true, `le`, `eq` false
#guard accepts (off bounded "add v1 32.i256" "gt v3 v1" "br v4 block3 block2;")
  (off bounded "add v1 32.i256" "gt v3 v1" "jump block3;")
#guard accepts (off bounded "add v1 32.i256" "ge v3 v1" "br v4 block3 block2;")
  (off bounded "add v1 32.i256" "ge v3 v1" "jump block3;")
#guard accepts (off bounded "add v1 32.i256" "ne v3 v1" "br v4 block3 block2;")
  (off bounded "add v1 32.i256" "ne v3 v1" "jump block3;")
#guard accepts (off bounded "add v1 32.i256" "le v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 32.i256" "le v3 v1" "jump block3;")
#guard accepts (off bounded "add v1 32.i256" "eq v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 32.i256" "eq v3 v1" "jump block3;")
-- the comparison the other way round: `lt v1 v3` is TRUE for `v1 ≤ 160`
#guard accepts (off bounded "add v1 32.i256" "lt v1 v3" "br v4 block3 block2;")
  (off bounded "add v1 32.i256" "lt v1 v3" "jump block3;")
-- the step that takes the wrong edge of it: `v1 = 0`, `v3 = 32`, `lt 0 32` is true, not false
#guard refuses (off bounded "add v1 32.i256" "lt v1 v3" "br v4 block2 block3;")
  (off bounded "add v1 32.i256" "lt v1 v3" "jump block3;")
-- the wrong edge: `lt v3 v1` is false, the step may not jump to `block2`
#guard refuses (off bounded "add v1 32.i256" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 32.i256" "lt v3 v1" "jump block2;")
-- no bound: `v1 = 2 ^ 256 - 1`, `v3 = v1 + 1 = 0`, `lt 0 v1` is TRUE
#guard refuses (off unbounded "add v1 1.i256" "lt v3 v1" "br v4 block2 block3;")
  (off unbounded "add v1 1.i256" "lt v3 v1" "jump block3;")
-- `c` beyond the room: `v1 = 160`, `c = 2 ^ 256 - 100`, `v3 = 60`, `lt 60 160` is TRUE
#guard refuses (off bounded "add v1 -100.i256" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 -100.i256" "lt v3 v1" "jump block3;")
-- the room exactly: `v1 ≤ 160` and `c = 2 ^ 256 - 161`: `v1 + c ≤ 2 ^ 256 - 1`, no wrap
#guard accepts (off bounded "add v1 -161.i256" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 -161.i256" "lt v3 v1" "jump block3;")
-- one more: `v1 = 160`, `c = 2 ^ 256 - 160`: `v3 = 0`, `lt 0 160` is TRUE
#guard refuses (off bounded "add v1 -160.i256" "lt v3 v1" "br v4 block2 block3;")
  (off bounded "add v1 -160.i256" "lt v3 v1" "jump block3;")

/-! ## A pointer: `ptr_to_int` keeps it in H, and `add` keeps its origin -/

def ptr (b0 : String) : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        v1.i256 = ptr_to_int v0 i256;
        v2.i1 = gt v1 160.i256;
        @B0@

    block9:
        evm_revert_word 1.i256 17.i256;

    block1:
        v3.i256 = add v1 1.i256;
        v4.i1 = lt v3 v1;
        @B1@

    block2:
        evm_revert_word 1.i256 18.i256;

    block3:
        return v3;
}
".replace "@B0@" b0

-- a pointer whose WORD is at most 160: `add` keeps the origin, the word is `word v1 + 1`, `lt` is false
#guard accepts ((ptr bounded).replace "@B1@" "br v4 block2 block3;") ((ptr bounded).replace "@B1@" "jump block3;")
-- with no bound: `v0 = ptr 0 (2 ^ 256 - 65)` at address 64 has the word `2 ^ 256 - 1`; `v3 = ptr 0 (2 ^ 256 - 64)`, word 0: `lt` TRUE
#guard refuses ((ptr unbounded).replace "@B1@" "br v4 block2 block3;") ((ptr unbounded).replace "@B1@" "jump block3;")

/-! ## `lt x (x - c)`: the shape of `Decoder`'s `tail_input` (the definition in another block) -/

def sub (b0 : String) (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 0.i256;
        v2.i256 = sub v1 32.i256;
        v3.i1 = lt v1 32.i256;
        @B0@

    block6:
        evm_revert_word 1.i256 17.i256;

    block8:
        v4.i1 = lt v1 v2;
        @B@

    block9:
        return v2;
}
".replace "@B0@" b0 |>.replace "@B@" br

-- `v1 ≥ 32` on the false edge of `lt v1 32`: `v2 = v1 - 32` does not wrap, `lt v1 v2` is false
#guard accepts (sub "br v3 block6 block8;" "br v4 block6 block9;") (sub "br v3 block6 block8;" "jump block9;")
-- no lower bound: `v1 = 0`, `v2 = 2 ^ 256 - 32`, `lt 0 v2` is TRUE
#guard refuses (sub "jump block8;" "br v4 block6 block9;") (sub "jump block8;" "jump block9;")

/-! ## `shl (imm k) y`: at most `2 ^ 256 - 2 ^ k` (the shape of `Heaps` and `Modexp`'s `large_power`) -/

def shl (s c : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = @S@;
        v2.i256 = @C@;
        v3.i1 = lt v2 v1;
        @B@

    block1:
        evm_revert_word 1.i256 17.i256;

    block2:
        return v2;
}
".replace "@S@" s |>.replace "@C@" c

-- `shl 1 v0 ≤ 2 ^ 256 - 2`: `add 1` does not wrap
#guard accepts ((shl "shl 1.i256 v0" "add v1 1.i256").replace "@B@" "br v3 block1 block2;")
  ((shl "shl 1.i256 v0" "add v1 1.i256").replace "@B@" "jump block2;")
-- `shl 0 v0` is `v0`'s word: `v0 = 2 ^ 256 - 1`, `v2 = 0`, `lt 0 v1` is TRUE
#guard refuses ((shl "shl 0.i256 v0" "add v1 1.i256").replace "@B@" "br v3 block1 block2;")
  ((shl "shl 0.i256 v0" "add v1 1.i256").replace "@B@" "jump block2;")
-- a step of 2: `v0 = 2 ^ 255 - 1`, `v1 = 2 ^ 256 - 2`, `v2 = 0`, `lt 0 v1` is TRUE
#guard refuses ((shl "shl 1.i256 v0" "add v1 2.i256").replace "@B@" "br v3 block1 block2;")
  ((shl "shl 1.i256 v0" "add v1 2.i256").replace "@B@" "jump block2;")
-- `shl 8 v0 ≤ 2 ^ 256 - 256`: a step of 255 has room
#guard accepts ((shl "shl 8.i256 v0" "add v1 255.i256").replace "@B@" "br v3 block1 block2;")
  ((shl "shl 8.i256 v0" "add v1 255.i256").replace "@B@" "jump block2;")
-- a shift by 256 or more is 0: `add 7` of it is 7, `lt 7 0` is false
#guard accepts ((shl "shl 300.i256 v0" "add v1 7.i256").replace "@B@" "br v3 block1 block2;")
  ((shl "shl 300.i256 v0" "add v1 7.i256").replace "@B@" "jump block2;")

/-! ## `eq`/`ne` at an end of an interval (the shape of `Modexp`'s root, `odd_power`) -/

/-- `v1 = and v0 255` in `[0, 255]`, nonzero on the edge to `block1`; `v3 = @E@`; the branch `@B1@` on it; `lt v1 2` and `@B2@`. -/
def eqEnd (e b1 b2 : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = and v0 255.i256;
        v2.i1 = is_zero v1;
        br v2 block9 block1;

    block9:
        evm_revert_word 1.i256 1.i256;

    block1:
        v3.i1 = @E@;
        @B1@

    block2:
        v4.i1 = lt v1 2.i256;
        @B2@

    block3:
        evm_revert_word 1.i256 2.i256;

    block4:
        return v1;
}
".replace "@E@" e |>.replace "@B1@" b1 |>.replace "@B2@" b2

-- `v1 ∈ [1, 255]`, `eq v1 1` false: `v1 ∈ [2, 255]`, `lt v1 2` false
#guard accepts (eqEnd "eq v1 1.i256" "br v3 block9 block2;" "br v4 block3 block4;")
  (eqEnd "eq v1 1.i256" "br v3 block9 block2;" "jump block4;")
-- `ne v1 1` true: the same
#guard accepts (eqEnd "ne v1 1.i256" "br v3 block2 block9;" "br v4 block3 block4;")
  (eqEnd "ne v1 1.i256" "br v3 block2 block9;" "jump block4;")
-- the immediate first
#guard accepts (eqEnd "eq 1.i256 v1" "br v3 block9 block2;" "br v4 block3 block4;")
  (eqEnd "eq 1.i256 v1" "br v3 block9 block2;" "jump block4;")
-- an inner point: `eq v1 5` false leaves `[1, 255]`; `v1 = 1`, `lt 1 2` is TRUE
#guard refuses (eqEnd "eq v1 5.i256" "br v3 block9 block2;" "br v4 block3 block4;")
  (eqEnd "eq v1 5.i256" "br v3 block9 block2;" "jump block4;")
-- the edge where `eq v1 1` is TRUE: `v1 = 1`, `lt 1 2` is TRUE, not false
#guard refuses (eqEnd "eq v1 1.i256" "br v3 block2 block9;" "br v4 block3 block4;")
  (eqEnd "eq v1 1.i256" "br v3 block2 block9;" "jump block4;")
-- ... and the step that takes it is accepted: `v1 ∈ [1, 1]`
#guard accepts (eqEnd "eq v1 1.i256" "br v3 block2 block9;" "br v4 block4 block3;")
  (eqEnd "eq v1 1.i256" "br v3 block2 block9;" "jump block4;")
-- the upper end: `eq v1 255` false gives `[1, 254]`; `lt v1 255` is true
#guard accepts ((eqEnd "eq v1 255.i256" "br v3 block9 block2;" "br v4 block4 block3;").replace "lt v1 2.i256" "lt v1 255.i256")
  ((eqEnd "eq v1 255.i256" "br v3 block9 block2;" "jump block4;").replace "lt v1 2.i256" "lt v1 255.i256")
-- `eq` of disjoint intervals is decided: `v1 ≤ 255 < 300`
#guard accepts (eqEnd "eq v1 300.i256" "br v3 block9 block2;" "jump block4;")
  (eqEnd "eq v1 300.i256" "jump block2;" "jump block4;")
-- ... and not the other way: `eq v1 300` is false, the step may not jump to `block9` (it is no refinement)
#guard refuses (eqEnd "eq v1 300.i256" "br v3 block9 block2;" "jump block4;")
  (eqEnd "eq v1 300.i256" "jump block9;" "jump block4;")

/-! ## `known_bits_simplify`: an `eq` or `ne` the claims decide is replaced by its constant (`KbAlias.Tests.preDec`: `v6` is the size of
the calldata, in `[0, 2 ^ 64 - 1]`) -/

open Fe.Sonatina.Stage3.Place.KbAlias.Tests (preDec postDec)

#guard KbAlias.Tests.accepts [] (preDec "v9.i1 = eq v6 18446744073709551616.i256;") (postDec "" "0.i1")
#guard KbAlias.Tests.accepts [] (preDec "v9.i1 = ne v6 18446744073709551616.i256;") (postDec "" "1.i1")
-- not decided: `v6 = 5`
#guard KbAlias.Tests.rejects "the terminator differs" [] (preDec "v9.i1 = eq v6 5.i256;") (postDec "" "0.i1")
-- decided, and replaced by the other constant: `eq v6 2 ^ 64` is false for every size
#guard KbAlias.Tests.rejects "the terminator differs" [] (preDec "v9.i1 = eq v6 18446744073709551616.i256;") (postDec "" "1.i1")

/-! ## Alignment: `is_zero (and (add 32 (shl 5 y)) 31)` (the shape of `VecContract`'s `from_slice`, corpus v21) -/

/-- `v1 = shl 5 v0`, `v2 = @X@` in `block0`; `v3 = and v2 @M@` and `v4 = is_zero v3` in `block5`, which `block0` dominates. -/
def align (x m b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = shl 5.i256 v0;
        v2.i256 = @X@;
        jump block5;

    block5:
        v3.i256 = and v2 @M@;
        v4.i1 = is_zero v3;
        @B@

    block1:
        evm_revert_word 1.i256 1.i256;

    block2:
        return v2;
}
".replace "@X@" x |>.replace "@M@" m |>.replace "@B@" b

def brA : String := "br v4 block2 block1;"

-- `v2 = 32 + 32 v0` is a multiple of 32: `and v2 31` is 0, `is_zero` true
#guard accepts (align "add 32.i256 v1" "31.i256" brA) (align "add 32.i256 v1" "31.i256" "jump block2;")
-- the immediate second, the mask first
#guard accepts (align "add v1 64.i256" "31.i256" brA) (align "add v1 64.i256" "31.i256" "jump block2;")
#guard accepts ((align "add 32.i256 v1" "31.i256" brA).replace "and v2 31.i256" "and 31.i256 v2")
  ((align "add 32.i256 v1" "31.i256" "jump block2;").replace "and v2 31.i256" "and 31.i256 v2")
-- the wrong edge
#guard refuses (align "add 32.i256 v1" "31.i256" brA) (align "add 32.i256 v1" "31.i256" "jump block1;")
-- `add 31`: `v0 = 0`, `v2 = 31`, `and 31 31 = 31`, `is_zero` false
#guard refuses (align "add 31.i256 v1" "31.i256" brA) (align "add 31.i256 v1" "31.i256" "jump block2;")
-- `m = 32` is not below `2 ^ 5`: `v0 = 0`, `v2 = 32`, `and 32 32 = 32`
#guard refuses (align "add 32.i256 v1" "32.i256" brA) (align "add 32.i256 v1" "32.i256" "jump block2;")
-- `shl 4`: `v0 = 1`, `v2 = 32 + 16 = 48`, `and 48 31 = 16`
#guard refuses ((align "add 32.i256 v1" "31.i256" brA).replace "shl 5.i256" "shl 4.i256")
  ((align "add 32.i256 v1" "31.i256" "jump block2;").replace "shl 5.i256" "shl 4.i256")

/-- A pointer: `v1 = ptr_to_int v0` keeps it in H; `@X@` defines `v2` from it. -/
def alignPtr (x : String) (b : String) : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        v1.i256 = ptr_to_int v0 i256;
        v2.i256 = @X@;
        v3.i256 = and v2 31.i256;
        v4.i1 = is_zero v3;
        @B@

    block1:
        evm_revert_word 1.i256 1.i256;

    block2:
        return v2;
}
".replace "@X@" x |>.replace "@B@" b

-- nothing is known of an address: `v0 = ptr 0 1` at address 64 has the word 65, `v2 = 97`, `and 97 31 = 1`
#guard refuses (alignPtr "add 32.i256 v1" brA) (alignPtr "add 32.i256 v1" "jump block2;")
-- `shl 5` of a pointer is the integer `32 · word`, a multiple of 32 whatever the address
#guard accepts (alignPtr "shl 5.i256 v1" brA) (alignPtr "shl 5.i256 v1" "jump block2;")

end Fe.Sonatina.Stage3.Place.BranchPrune.RelTests
