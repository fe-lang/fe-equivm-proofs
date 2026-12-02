import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.Stage3.Steps.AdceHUpdate

/-!
# Tests of the section and object checks of dead code elimination (`s3/adceh`)

`secCheckUpdate` and `checkUpdate` on sections built from the pairs of `Cfg/AdceHTests.lean`: a
function the pass changed is its output's dead code elimination, one it did not change is the
section's own, a function the section does not have or that is not a dead code elimination of the
recorded one is refused, and the struct table is the section's.  One section pair decided by the
kernel.
-/

namespace Fe.Sonatina.Cfg.AdceH.Tests

open Fe.Sonatina Fe.Sonatina.H

def secOf (types : List String) (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (types : List String) (fn : String) : HFunc := (readFn types fn).2

def pre1 : HFunc := funcOf l1 chainPre
def pre2 : HFunc := funcOf l1 (chainPre.replace "%f" "%h")
def post2 : String := chainPost.replace "%f" "%h"

#guard secCheckUpdate (secOf l1 [chainPost, post2]) [pre1]
#guard secCheckUpdate (secOf l1 [chainPost, post2]) [pre1, pre2]
#guard secCheckUpdate (secOf l1 [chainPost, post2]) []
-- a function the pass did not change is the section's own
#guard secCheckUpdate (secOf l1 [chainPre, post2]) [pre1, pre2]
-- a function the section does not have
#guard !secCheckUpdate (secOf l1 [post2]) [pre1]
-- a function of the section that is not a dead code elimination of the recorded one
#guard !secCheckUpdate (secOf l1 [chainPost.replace "return v1;" "return 0.i256;", post2]) [pre1]
-- the struct table is the section's: without it the `agg.make` has no fields
#guard !secCheckUpdate (secOf [] [chainPost, post2]) [pre1, pre2]
def objOf (S : HSection) : H.Object := ⟨S, S⟩
#guard checkUpdate (objOf (secOf l1 [chainPost, post2])) [pre1, pre2] [pre1, pre2]
#guard checkUpdate (objOf (secOf l1 [chainPost, post2])) [] []
#guard !checkUpdate (objOf (secOf l1 [chainPost.replace "return v1;" "return 0.i256;", post2]))
  [pre1, pre2] [pre2]

/-- The same pair as the function of a section, decided by the kernel. -/
example : secCheckUpdate ⟨⟨[("layout_1", [.int 256])], [kPost], none, []⟩, "input", []⟩ [kPre] =
    true := by decide +kernel

end Fe.Sonatina.Cfg.AdceH.Tests
