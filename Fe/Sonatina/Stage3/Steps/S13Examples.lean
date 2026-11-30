import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.S13Read

/-!
# S13 in the kernel

`s13_fixture name "sidecar"` defines `name.before` and `name.after : H.Object`, the object before
the last edge split (`S13.objectBefore`) and the handover object `source_ir` gives, from a sidecar
file of version 7 (path from the project root).  `FeConstant.s13_runtime`: the kernel decides
`S13.secCheck` of FeConstant's runtime section (corpus v14, `-O0`; 52 functions, 5 of them split),
and `FeERC20.s13_runtime` of FeERC20's (125 functions, 11 of them split): the kernel's type
checking takes about 0.6 s and 2.4 s (`s3/slice2/HANDOFF.md`, "Review 38 follow-ups", has the
measurements).
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Lean Elab Command Fe.Sonatina Fe.Sonatina.H

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- `s13_fixture name "sidecar"`. -/
elab "s13_fixture " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match objectBefore text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok (h, h') =>
    let n := (← getCurrNamespace) ++ name.getId
    defConst (n ++ `before) (mkConst ``H.Object) (toExpr h)
    defConst (n ++ `after) (mkConst ``H.Object) (toExpr h')

-- The kernel checks the fixtures' terms, deep lists, by recursion.
set_option maxRecDepth 1000000

s13_fixture FeConstant "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json"

theorem FeConstant.s13_runtime :
    secCheck FeConstant.before.runtime FeConstant.after.runtime = true := by
  decide +kernel

s13_fixture FeERC20 "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"

theorem FeERC20.s13_runtime :
    secCheck FeERC20.before.runtime FeERC20.after.runtime = true := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.S13.Examples
