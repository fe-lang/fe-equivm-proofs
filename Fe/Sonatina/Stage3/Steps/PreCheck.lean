import Fe.Sonatina.Stage3.Steps.PipeData
import Fe.Sonatina.Stage3.Steps.S11aCheck
import Fe.Sonatina.Stage3.Steps.S11bCheck

/-!
# Pre-edge-split (`Pre`) checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Pre.lean` so generated
`PreCheck` leaf modules run without importing `S11a` / `S11b` soundness proofs.
-/

namespace Fe.Sonatina.Stage3.Place.Pre

open Fe.Sonatina Fe.Sonatina.H

/-- `fold_fresh` (S10, `fold_fresh_aggregates_in`) is accepted only if it changed no function.  The
    first argument is the object after the pass. -/
def checkFoldFresh (_h : H.Object) (c : Changed) : Bool := c.isEmpty

/-- `keccak_words` (S11a, `lower_keccak256_words`) is accepted if each function it lists is the
    function of its name in the object after the pass (the first argument), or `S11a.checkFunc`
    accepts that function as its rewrite.  A pass that changed nothing is accepted. -/
def checkKeccakWords (h : H.Object) (c : Changed) : Bool := S11a.checkUpdate h c.init c.runtime

/-- `promote_mallocs` (S11b, `promote_local_mallocs`) is accepted if each function it lists is the
    function of its name in the object after the pass (the first argument), or `S11b.checkFunc`
    accepts that function as its rewrite.  A pass that changed nothing is accepted. -/
def checkPromoteMallocs (h : H.Object) (c : Changed) : Bool := S11b.checkUpdate h c.init c.runtime

/-- `unit_erasure` (S12, `erase_unit_values`) is accepted only if it changed no function.  The
    first argument is the object after the pass. -/
def checkUnitErasure (_h : H.Object) (c : Changed) : Bool := c.isEmpty

/-- Each of the four passes is accepted, `h` being the object before the edge split: the object
    after a pass is the object before the next. -/
def check (r : Rec) (h : H.Object) : Bool :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  checkFoldFresh h₁ r.foldFresh && checkKeccakWords h₂ r.keccakWords &&
    checkPromoteMallocs h₃ r.promoteMallocs && checkUnitErasure h r.unitErasure

end Fe.Sonatina.Stage3.Place.Pre
