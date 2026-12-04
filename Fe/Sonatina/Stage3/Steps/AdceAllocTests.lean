import Fe.Sonatina.Cfg.AdceAllocTests
import Fe.Sonatina.Stage3.Steps.AdceAlloc

/-!
# Tests of the section and object checks of dead code elimination with dead allocations (`s3/adce2`, `s3/adcex`)

`secCheckUpdate` and `checkUpdate` on sections built from the pairs of `Cfg/AdceAllocTests.lean`: a
function the pass changed is the dead code elimination of its output's, with a dead `alloca` and an
emptied block too, one it did not change is the section's own, and a function that is none of these is
refused; `whyFunc` names the hop that refuses.  A pair with a dead `alloca` decided by the kernel.
-/

namespace Fe.Sonatina.Stage3.Place.AdceAllocTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Cfg.AdceAlloc.Tests

def secOf (types : List String) (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (types : List String) (fn : String) : HFunc := (readFn types fn).2

def pre1 : HFunc := funcOf l1 viaPre
def pre2 : HFunc := funcOf l1 ((allocPre "v1.*i256 = alloca i256;").replace "%f" "%h")
def post2 : String := allocPost.replace "%f" "%h"

#guard AdceAlloc.secCheckUpdate (secOf l1 [viaPost, post2]) [pre1]
#guard AdceAlloc.secCheckUpdate (secOf l1 [viaPost, post2]) [pre1, pre2]
#guard AdceAlloc.secCheckUpdate (secOf l1 [viaPost, post2]) []
-- a function the pass did not change is the section's own
#guard AdceAlloc.secCheckUpdate (secOf l1 [viaPre, post2]) [pre1, pre2]
-- a function the section does not have; one that is not a dead code elimination of the recorded one
#guard !AdceAlloc.secCheckUpdate (secOf l1 [post2]) [pre1]
#guard !AdceAlloc.secCheckUpdate (secOf l1 [viaPost.replace "return v0;" "return 0.i256;", post2]) [pre1]
def objOf (S : HSection) : H.Object := ⟨S, S⟩
#guard AdceAlloc.checkUpdate (objOf (secOf l1 [viaPost, post2])) [pre1, pre2] [pre1, pre2]
#guard AdceAlloc.checkUpdate (objOf (secOf l1 [viaPost, post2])) [] []
#guard !AdceAlloc.checkUpdate (objOf (secOf l1 [viaPost.replace "return v0;" "return 0.i256;", post2]))
  [pre1, pre2] [pre2]

-- the reason names the hop
#guard (let (s, g, f) := readMod l1 (viaPre.replace "return v0;" "mstore v1 v0 i256;\n        return v0;")
  (AdceAlloc.whyFunc s g f (readFn l1 viaPost).2).any (has · "statements: "))

/-- A function with a dead `alloca` and its output, as terms: the kernel decides the pair, and the
    section pair. -/
def kPre : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(1, .ptr (.int 256))], .base (.alloca (.int 256))⟩,
       ⟨[(9, .int 256)], .base (.call "g" [])⟩],
      .base (.ret [.var 9])⟩]⟩

def kPost : HFunc := { kPre with blocks := [⟨0, [], [kPre.blocks.head!.body.getD 1 default],
  .base (.ret [.var 9])⟩] }

example : Cfg.AdceAlloc.Via.checkFunc [] [] kPre kPost = true := by decide +kernel

example : AdceAlloc.secCheckUpdate ⟨⟨[], [kPost], none, []⟩, "f", []⟩ [kPre] = true := by
  decide +kernel

/-- The other way round: an `alloca` the output has and the input lacks. -/
example : Cfg.AdceAlloc.Via.checkFunc [] [] kPost kPre = false := by decide +kernel

/-- A dead `evm_malloc` of an immediate size, as the `load_store` step at place 65 of the corpus removes it
    (`s3/adcex`): the kernel decides the pair, the section pair and the object. -/
def mPre : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(1, .ptr (.int 256))], .base (.malloc (.imm 256 32))⟩,
       ⟨[(9, .int 256)], .base (.call "g" [])⟩],
      .base (.ret [.var 9])⟩]⟩

def mPost : HFunc := { mPre with blocks := [⟨0, [], [mPre.blocks.head!.body.getD 1 default],
  .base (.ret [.var 9])⟩] }

example : Cfg.AdceAlloc.Via.checkFunc [] [] mPre mPost = true := by decide +kernel
example : Cfg.AdceAlloc.Via.checkFunc [] [] mPost mPre = false := by decide +kernel
def mSec : HSection := ⟨⟨[], [mPost], none, []⟩, "f", []⟩

example : AdceAlloc.secCheckUpdate mSec [mPre] = true := by decide +kernel
example : AdceAlloc.checkUpdate ⟨mSec, mSec⟩ [mPre] [mPre] = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.AdceAllocTests
