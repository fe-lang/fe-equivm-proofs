import Fe.Sonatina.Stage3.Steps.BranchPruneRange
import Fe.Sonatina.Stage3.Steps.BranchPruneTests

/-!
# Tests of the claims about the words (`Cfg/RangeWord.lean`, `s3/wordclaims`)

`BranchPrune.checkFuncR [] [] [] f f'` (and `KbAlias.checkFunc` where a mask is at stake) on hand-written pairs in the IR text syntax, of
values that may hold a pointer: an `i256` parameter, a call's result, an `add` of them.  Each accepted pair is accepted by the checker and
by `whyFuncR`; each refused one is refused by both.

Accepted (only the claims about the words decide them): `add 32 p` of a parameter compared with `32` and `2 ^ 64 − 1`, then the same
comparison again after an `evm_malloc` (the word of a pointer does not change when the state extends); a call's result; the false edge of
a comparison of a parameter with the calldata size (an integer claim and a word claim together); a comparison of two parameters with a
constant bound on one (the refinement of both sides).

Refused, one per unsound shortcut of `PLAN.md` §4: the comparison `lt (add 32 p) 32` decided false on the first test (the sum may wrap:
`p`'s word may be `2 ^ 256 − 1`); `is_zero p` decided false (a pointer's word may be 0); the edge of a comparison used the other way, and
the operands swapped; a claim of a loop's first iteration kept after the phi is bound again; a comparison of `i64` values (no claim is made
of a value narrower than 256 bits); and a mask `and v m` of a value whose WORD is below `m` removed by `known_bits_simplify` (`v` may be a
pointer, and `and` of a pointer is the integer of its word), while the same mask of an integer is removed.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.WordTests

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

/-- `known_bits_simplify`'s check of a pair. -/
def kb (f f' : String) : Except String Bool := do
  let f ← read f
  let f' ← read f'
  return KbAlias.checkFunc false [] [] [] f f'

/-! ## The word of `add 32 p`, across an allocation (the shape of `return_value` in WETH9, corpus v21) -/

def alloc (br0 br3 : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add 32.i256 v0;
        v2.i1 = lt v1 32.i256;
        @B0@

    block1:
        evm_revert_word 1.i256 17.i256;

    block2:
        v3.i1 = gt v1 18446744073709551615.i256;
        br v3 block1 block3;

    block3:
        v4.*i256 = evm_malloc v1;
        v5.i1 = gt 32.i256 v1;
        @B3@

    block4:
        return v1;
}
".replace "@B0@" br0 |>.replace "@B3@" br3

-- `gt 32 v1` is false: the false edge of `lt v1 32` bounds the word below by 32, and the malloc keeps it
#guard accepts (alloc "br v2 block1 block2;" "br v5 block1 block4;") (alloc "br v2 block1 block2;" "jump block4;")
-- the other way is no refinement
#guard refuses (alloc "br v2 block1 block2;" "br v5 block1 block4;") (alloc "br v2 block1 block2;" "jump block1;")
-- a wrapping add: `lt (add 32 p) 32` is true when `p`'s word is `2 ^ 256 − 1`; nothing decides it
#guard refuses (alloc "br v2 block1 block2;" "br v5 block1 block4;") (alloc "jump block2;" "br v5 block1 block4;")

/-! ## A call's result -/

def callR (br : String) : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        v2.i256 = add 64.i256 v1;
        v3.i1 = lt v2 64.i256;
        br v3 block1 block2;

    block1:
        evm_revert_word 1.i256 1.i256;

    block2:
        v4.i1 = gt 64.i256 v2;
        @B@

    block3:
        return v2;
}
".replace "@B@" br

#guard accepts (callR "br v4 block1 block3;") (callR "jump block3;")
#guard refuses (callR "br v4 block1 block3;") (callR "jump block1;")

/-! ## A parameter against the calldata size, an integer -/

def cds (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = gt v0 v1;
        br v2 block9 block1;

    block1:
        v3.i1 = gt v0 18446744073709551615.i256;
        @B@

    block2:
        return v0;

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" br

#guard accepts (cds "br v3 block9 block2;") (cds "jump block2;")
#guard refuses (cds "br v3 block9 block2;") (cds "jump block9;")

/-! ## Two parameters: the refinement of both sides -/

def two (br : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = gt v1 100.i256;
        br v2 block9 block1;

    block1:
        v3.i1 = lt v0 v1;
        br v3 block2 block9;

    block2:
        v4.i1 = lt v0 100.i256;
        @B@

    block3:
        return v0;

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" br

-- `v1 ≤ 100` and `v0 < v1` give `v0 ≤ 99`
#guard accepts (two "br v4 block3 block9;") (two "jump block3;")
#guard refuses (two "br v4 block3 block9;") (two "jump block9;")

/-! ## The edge and the operands of a comparison the right way round -/

def edge (cond : String) (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @C@
        br v2 block1 block2;

    block1:
        v3.i1 = lt v0 50.i256;
        @B@

    block2:
        return v0;

    block3:
        return v0;

    block4:
        evm_revert_word 1.i256 1.i256;
}
".replace "@C@" cond |>.replace "@B@" br

-- `gt v0 100` true: `v0 ≥ 101`, so `lt v0 50` is false
#guard accepts (edge "v2.i1 = gt v0 100.i256;" "br v3 block3 block4;") (edge "v2.i1 = gt v0 100.i256;" "jump block4;")
#guard refuses (edge "v2.i1 = gt v0 100.i256;" "br v3 block3 block4;") (edge "v2.i1 = gt v0 100.i256;" "jump block3;")
-- the operands swapped, `gt 100 v0` true: `v0 ≤ 99`, which does not decide `lt v0 50`
#guard refuses (edge "v2.i1 = gt 100.i256 v0;" "br v3 block3 block4;") (edge "v2.i1 = gt 100.i256 v0;" "jump block4;")
#guard refuses (edge "v2.i1 = gt 100.i256 v0;" "br v3 block3 block4;") (edge "v2.i1 = gt 100.i256 v0;" "jump block3;")
-- `gt 100 v0` true and then `lt v0 100`: true
#guard accepts (edge "v2.i1 = gt 100.i256 v0;" "br v3 block3 block4;" |>.replace "lt v0 50.i256" "lt v0 100.i256")
  (edge "v2.i1 = gt 100.i256 v0;" "jump block3;" |>.replace "lt v0 50.i256" "lt v0 100.i256")

/-! ## A pointer's word may be 0 -/

def isz (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        @B@

    block1:
        return v0;

    block2:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" br

#guard refuses (isz "br v1 block2 block1;") (isz "jump block1;")

/-! ## A loop: the phi is bound again -/

def loop (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 10.i256;
        br v1 block1 block9;

    block1:
        v2.i256 = phi (v0 block0) (v4 block2);
        v3.i1 = lt v2 10.i256;
        @B@

    block2:
        v4.i256 = add v2 100.i256;
        jump block1;

    block9:
        return v0;
}
".replace "@B@" br

-- on the first iteration `v2 < 10`, on the next ones `v2 ≥ 100`
#guard refuses (loop "br v3 block2 block9;") (loop "jump block2;")
#guard refuses (loop "br v3 block2 block9;") (loop "jump block9;")

/-! ## A value narrower than 256 bits wraps at its width -/

def narrow (br : String) : String := "
func private %f(v0.i256) -> i64 {
    block0:
        v1.i64 = trunc v0 i64;
        v2.i64 = add v1 1.i64;
        v3.i1 = lt v2 1.i64;
        @B@

    block1:
        return v2;

    block2:
        return v1;
}
".replace "@B@" br

#guard refuses (narrow "br v3 block1 block2;") (narrow "jump block2;")

/-! ## A mask of a value whose word, not value, is bounded: `known_bits_simplify` keeps it -/

def mask (def0 body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @D@
        v1.i256 = add 32.i256 v9;
        v2.i1 = gt v1 255.i256;
        br v2 block9 block1;

    block1:
        @K@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@D@" def0 |>.replace "@K@" body

-- `v9` an integer (`evm_calldata_load`): `and v1 255` is `v1`
#guard kb (mask "v9.i256 = evm_calldata_load v0;" "v3.i256 = and v1 255.i256;\n        return v3;")
  (mask "v9.i256 = evm_calldata_load v0;" "return v1;") == .ok true
-- `v9` a parameter, which may be a pointer: `and v1 255` is the integer of `v1`'s word, not `v1`
#guard kb (mask "v9.i256 = add v0 0.i256;" "v3.i256 = and v1 255.i256;\n        return v3;")
  (mask "v9.i256 = add v0 0.i256;" "return v1;") == .ok false

end Fe.Sonatina.Stage3.Place.BranchPrune.WordTests
