import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.OrElseTests

/-!
# A step whose functions need different checkers, in the kernel (`s3/smallfix`)

`Mixed.step` is the `cfg_cleanup` step of two functions: `f`, three blocks merged into one (`Merge` accepts it, `TrivPhi` does not), and
`g`, a loop whose header's phi has one operand, replaced by it (`TrivPhi` accepts it, `Merge` does not); `Mixed.after` is the object after
the step, with the two functions as the step left them (`OrElseTests.cleanX`, `cleanY`).  `Mixed.check` is `cleanupAs`'s `check` decided
by the kernel; `Mixed.merge_refuses` and `Mixed.trivPhi_refuses` are the two checkers each refusing the step as a whole, which is what the
whole-step `orElse` did with it; `Mixed.refines` is what `cleanupAs`'s soundness gives from `Mixed.check`, under the conditions of
the frame for any bytes.
-/

namespace Fe.Sonatina.Stage3.Place.Group.Kernel

open Lean Elab Command Fe.Sonatina Fe.Sonatina.H

deriving instance Lean.ToExpr for Pre.Changed
deriving instance Lean.ToExpr for Group.Sub

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- `mixed_cleanup name` defines `name.step : Group.Sub` and `name.after : H.Object` from the two functions of `OrElseTests`. -/
elab "mixed_cleanup " name:ident : command => do
  let ps := [OrElseTests.cleanX "f", OrElseTests.cleanY "g"]
  let n := (← getCurrNamespace) ++ name.getId
  defConst (n ++ `step) (mkConst ``Fe.Sonatina.Stage3.Place.Group.Sub) (toExpr (OrElseTests.stepOf "cfg_cleanup" [] ps))
  defConst (n ++ `after) (mkConst ``Fe.Sonatina.H.Object) (toExpr (OrElseTests.objOf [] ps))

mixed_cleanup Mixed

theorem Mixed.check : (cleanupAs "cfg_cleanup").check Mixed.after Mixed.step = true := by decide +kernel

theorem Mixed.merge_refuses : (mergeAs "cfg_cleanup").check Mixed.after Mixed.step = false := by decide +kernel

theorem Mixed.trivPhi_refuses : (trivPhiAs "cfg_cleanup").check Mixed.after Mixed.step = false := by decide +kernel

/-- The step before refines the step after, for any bytes: `f` and `g` put back into the object after the step. -/
theorem Mixed.refines (rc ic : ByteArray) : ObjRefinesQ rc ic (Mixed.step.changed.before Mixed.after) Mixed.after :=
  (cleanupAs "cfg_cleanup").soundIf rc ic Mixed.check

end Fe.Sonatina.Stage3.Place.Group.Kernel
