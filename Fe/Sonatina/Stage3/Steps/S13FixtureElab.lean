import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.S13Read

/-!
# Lightweight `s13_fixture` command elaborator

Provides `ToExpr` instances for `PipeData` records and the `s13_fixture` command with no
dependency on `H.Sem`, `EVMLean`, or `Mathlib` (~0.83 GB import RSS).
-/

namespace Fe.Sonatina.Stage3.Place.S13.Examples

open Lean Elab Command Fe.Sonatina Fe.Sonatina.H

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl
    { name, levelParams := [], type := ty, value := Fe.Sonatina.Stage3.Place.balanceLists val,
      hints := .abbrev, safety := .safe }

deriving instance Lean.ToExpr for Pre.Changed
deriving instance Lean.ToExpr for Pre.Rec
deriving instance Lean.ToExpr for Prune.Dropped
deriving instance Lean.ToExpr for Clone.Fn
deriving instance Lean.ToExpr for Clone.Added
deriving instance Lean.ToExpr for Group.Sub
deriving instance Lean.ToExpr for Group.Changed
deriving instance Lean.ToExpr for Early.Head.Slot
deriving instance Lean.ToExpr for Mem.Rec
deriving instance Lean.ToExpr for Early.Rec
deriving instance Lean.ToExpr for Early.Head.Decls
deriving instance Lean.ToExpr for Early.Head.DChanged
deriving instance Lean.ToExpr for Early.Head.Rec
deriving instance Lean.ToExpr for Early.Front.Rec

/-- `s13_fixture name "sidecar"`. -/
elab "s13_fixture " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match objectsOf text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok (f, d, e, m, r, h, h') =>
    let n := (← getCurrNamespace) ++ name.getId
    defConst (n ++ `front) (mkConst ``Early.Front.Rec) (toExpr f)
    defConst (n ++ `head) (mkConst ``Early.Head.Rec) (toExpr d)
    defConst (n ++ `early) (mkConst ``Early.Rec) (toExpr e)
    defConst (n ++ `mem) (mkConst ``Mem.Rec) (toExpr m)
    defConst (n ++ `pre) (mkConst ``Pre.Rec) (toExpr r)
    defConst (n ++ `before) (mkConst ``H.Object) (toExpr h)
    defConst (n ++ `after) (mkConst ``H.Object) (toExpr h')

end Fe.Sonatina.Stage3.Place.S13.Examples
