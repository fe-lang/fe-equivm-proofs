import Fe.Sonatina.Cfg.AdceAllocVia
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the dead `alloca` checks (`Cfg/AdceAlloc.lean`, `Cfg/AdceAllocVia.lean`, `s3/adce2`)

`AdceAlloc.checkFunc`, the hop that removes only `alloca`s, and `AdceAlloc.Via.checkFunc`, the dead code
check through the injection, on hand-written pairs in the IR text syntax.

Accepted: a dead `alloca` of a struct, of an array, of a scalar; two of them, with a kept statement
between; one in a loop body; with a dead `agg.make` and the empty block the step removes, as the corpus
has them.  Rejected: an `alloca` whose result a kept statement names; an `alloca` declared at
another type than a pointer or a word; an `alloca` of a type too large for any address word; a removed
call; a changed terminator or phi; a kept `alloca` that is not the output's.
-/

namespace Fe.Sonatina.Cfg.AdceAlloc.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH.Tests

def hop (types : List String) (pre post : String) : Option String :=
  let (s, f) := readFn types pre
  AdceAlloc.whyFunc s f (readFn types post).2

def hopAgree (types : List String) (pre post : String) : Bool :=
  let (s, f) := readFn types pre
  AdceAlloc.checkFunc s f (readFn types post).2 == (hop types pre post).isNone

def hopAccepts (types : List String) (pre post : String) : Bool :=
  (hopAgree types pre post && (hop types pre post).isNone) ||
    dbgTrace s!"rejected: {repr (hop types pre post)}" fun _ => false

def hopRejects (r : String) (types : List String) (pre post : String) : Bool :=
  (hopAgree types pre post && (hop types pre post).any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr (hop types pre post)}" fun _ => false

def via (types : List String) (pre post : String) : Bool :=
  let (s, f) := readFn types pre
  Via.checkFunc s f (readFn types post).2

def allocPre (stmts : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @STMTS@
        v9.i256 = call %g;
        return v9;
}
".replace "@STMTS@" stmts

def allocPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v9.i256 = call %g;
        return v9;
}
"

/-! ## The hop that removes `alloca`s -/

#guard hopAccepts l1 (allocPre "v1.*@layout_1 = alloca @layout_1;") allocPost
#guard hopAccepts [] (allocPre "v1.*[i256; 4] = alloca [i256; 4];") allocPost
#guard hopAccepts [] (allocPre "v1.*i256 = alloca i256;") allocPost
#guard hopAccepts [] (allocPre "v1.*i256 = alloca i256;\n        v2.*i256 = alloca i256;") allocPost
-- a kept statement between two dead allocas
#guard hopAccepts [] (allocPre "v1.*i256 = alloca i256;\n        v3.i256 = call %h;\n        v2.*i256 = alloca i256;")
  (allocPre "v3.i256 = call %h;")
-- one of two allocas stays (its result is used)
#guard hopAccepts [] (allocPre "v1.*i256 = alloca i256;\n        v2.*i256 = alloca i256;\n        mstore v2 v0 i256;")
  (allocPre "v2.*i256 = alloca i256;\n        mstore v2 v0 i256;")
-- an alloca in a loop body: each iteration allocates, and no one reads the block
def loopAllocPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.*i256 = alloca i256;
        v3.i256 = call %g;
        br v3 block1 block2;

    block2:
        return v3;
}
"
def loopAllocPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v3.i256 = call %g;
        br v3 block1 block2;

    block2:
        return v3;
}
"
#guard hopAccepts [] loopAllocPre loopAllocPost
-- nothing removed
#guard hopAccepts [] (allocPre "v1.*i256 = alloca i256;") (allocPre "v1.*i256 = alloca i256;")

-- rejected: the output names the result
#guard hopRejects "the result of a removed alloca is named in the output" []
  (allocPre "v1.*i256 = alloca i256;\n        mstore v1 v0 i256;")
  (allocPre "mstore v1 v0 i256;")
-- rejected: a result declared at another type than a pointer or a word
#guard hopRejects "a statement that is not an alloca the check can remove" []
  (allocPre "v1.i8 = alloca i256;") allocPost
-- rejected: a type whose size leaves no address word
#guard hopRejects "a statement that is not an alloca the check can remove" []
  (allocPre "v1.*[i256; 3618502788666131106986593281521497120414687020801267626233049500247285301248] = alloca [i256; 3618502788666131106986593281521497120414687020801267626233049500247285301248];")
  allocPost
-- rejected: other statements removed or changed
#guard hopRejects "a statement that is not an alloca the check can remove" []
  (allocPre "v1.i256 = call %h;") allocPost
#guard hopRejects "a statement that is not an alloca the check can remove" []
  (allocPre "v1.*i256 = alloca i256;\n        mstore v1 v0 i256;") allocPost
-- rejected: the terminator or the phis changed, a statement added
#guard hopRejects "the terminator differs" [] loopAllocPre (loopAllocPost.replace "br v3 block1 block2" "jump block2")
#guard hopRejects "a statement that is not an alloca the check can remove" [] allocPost (allocPre "v1.*i256 = alloca i256;")

/-! ## Through the injection: dead statements, dead `alloca`s and the blocks emptied -/

def viaPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*@layout_1 = alloca @layout_1;
        v2.@layout_1 = agg.make @layout_1 v0;
        jump block1;

    block1:
        jump block2;

    block2:
        return v0;
}
"
def viaPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block2;

    block2:
        return v0;
}
"
-- the dead `alloca` and `agg.make`, and the empty block between
#guard via l1 viaPre viaPost
-- the blocks kept
#guard via l1 (viaPre.replace "jump block1;\n\n    block1:\n        jump block2;" "jump block2;") viaPost
-- the same pair with no alloca: the pair `AdceVia` accepts
#guard via l1 (viaPre.replace "v1.*@layout_1 = alloca @layout_1;\n" "") viaPost
-- an `alloca` whose result a kept statement uses
#guard !via l1 (viaPre.replace "return v0;" "mstore v1 v0 i256;\n        return v0;") viaPost
-- a block the output lacks that holds a statement the check cannot remove
#guard !via l1 (viaPre.replace "block1:\n        jump block2;" "block1:\n        v5.i256 = call %h;\n        jump block2;") viaPost

end Fe.Sonatina.Cfg.AdceAlloc.Tests
