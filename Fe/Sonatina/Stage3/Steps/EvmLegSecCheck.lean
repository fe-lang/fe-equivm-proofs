import Fe.Sonatina.Stage3.Steps.CodeLoadCheck
import Fe.Sonatina.Stage3.Steps.EvmLeg
import Fe.Sonatina.Stage3.Steps.FoldConstCheck
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# EvmLeg section checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/EvmLegSec.lean` so
`EarlyHeadCheck` runs without importing `EvmLegFunc` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Fe.Sonatina Fe.Sonatina.H

/-- The output section `S'` as `EvmLeg` reads it against `S`: with the statements of the folded flags put
    back in each function (`foldFunc`). -/
def foldSec (S S' : HSection) : HSection :=
  ⟨{ S'.module with funcs := S'.module.funcs.map fun g =>
      (S.module.funcN g.name).elim g fun f => foldFunc S.module.structs f g }, S'.entry, S'.symbols⟩

/-- Why `S'` is not `S` legalized: the first hop that refuses, with the function and the reason. -/
def secWhy (S S' : HSection) : Option (String × String) :=
  legSecWhy S (foldSec S (CodeLoad.unfoldSec S S')) <|>
    FoldConst.secWhy (foldSec S (CodeLoad.unfoldSec S S')) (CodeLoad.unfoldSec S S') <|>
    CodeLoad.secWhy (CodeLoad.unfoldSec S S') S'

/-- `S'` is `S` legalized. -/
def secCheck (S S' : HSection) : Bool := (secWhy S S').isNone

/-- Both sections of `h'` are the legalization of those of `h`. -/
def check (h h' : H.Object) : Bool := secCheck h.init h'.init && secCheck h.runtime h'.runtime

/-- Why the function `f'` is not `f` legalized by the hops, in the module `M` of the input, the output's
    struct types `structs'` read by the second hop's dead code check (for the tests and the corpus counts). -/
def whyFuncFull (M : HModule) (structs' : List (String × List Ty)) (f f' : HFunc) : Option String :=
  let g := CodeLoad.unfoldFunc f f'
  whyFunc M f (foldFunc M.structs f g) <|>
    (if decide (foldFunc M.structs f g = g) || FoldConst.checkFunc structs' M.globals (foldFunc M.structs f g) g
      then none else some "a folded flag differs") <|>
    (if decide (f' = g) then none else CodeLoad.whyFunc g f')

/-- `f'` is `f` legalized by the hops. -/
def checkFuncFull (M : HModule) (structs' : List (String × List Ty)) (f f' : HFunc) : Bool :=
  (whyFuncFull M structs' f f').isNone

/-- The section `S'`, with the functions `pre` put back (the section before the step), is checked
    against `S'`. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := secCheck (S'.updateF pre) S'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.EvmLeg
