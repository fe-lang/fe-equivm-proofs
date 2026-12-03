import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The module `ir` of a sidecar as a constant (`s3/select`)

`select_fixture name "sidecar"` defines `name : Select.Handover`, the module `ir` of a sidecar file of version 12 (path from the
project root) and the entries of the `object` declaration it names, read by `Select.moduleOf`: what `Select.check` and
`slice3f_sound` take.
-/

namespace Fe.Sonatina.Stage3.Place

open Lean Elab Command Fe.Sonatina.H

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

deriving instance Lean.ToExpr for Select.Handover

/-- `select_fixture name "sidecar"`. -/
elab "select_fixture " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match Select.moduleOf text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok hov => defConst ((← getCurrNamespace) ++ name.getId) (mkConst ``Select.Handover) (toExpr hov)

/-- `select_unoptimized name "sidecar"` defines `name : Select.Handover`, the module `ir_unoptimized` of the sidecar and the
entries of its object declaration (`Select.moduleOfUnoptimized`), when `S13.irIsUnoptimized` holds for the file (the two
texts are equal, as at `-O0`), and fails otherwise.  `Select.moduleOfUnoptimized_eq` is why the module is then the one
`select_fixture` defines (`name = ir` is `rfl`). -/
elab "select_unoptimized " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  unless S13.irIsUnoptimized text do throwError "{path.getString}: ir and ir_unoptimized are not the same text"
  match Select.moduleOfUnoptimized text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok hov => defConst ((← getCurrNamespace) ++ name.getId) (mkConst ``Select.Handover) (toExpr hov)

end Fe.Sonatina.Stage3.Place
