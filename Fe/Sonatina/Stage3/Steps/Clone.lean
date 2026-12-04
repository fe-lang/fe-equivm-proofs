import Fe.Sonatina.Stage3.Steps.Prune

/-!
# The functions a pass added (`s3/constref`)

`constref_specialize` clones a private function whose `constref` parameter every call of some callers fixes to one static
`const.ref $g`, and the callers call the clone.  The step lists the callers (as they stood before it, `Pre.Changed`) and the
clone is a function the object after the step has and the object before it has not: `Added` names the clones, in the
constructor section and in the runtime, each by its name, the function it clones and the index of the parameter it fixes.

The object before the pass, from the object `h` after it, is `h` without the added functions (`Added.before`).  The reader
reads `orig` and `arg` off the name `<orig>__constref_a<arg>_g<global>` and a checker never trusts them: it checks the
clone against the function `orig` that the object has.

The statement of no theorem depends on this: a pass that adds nothing has `Added.isEmpty` and `Added.before` is the
identity (`Added.before_of_isEmpty`), and `Group.PassCheck.ofSubs` refuses a step with an added function.
-/

namespace Fe.Sonatina.Stage3.Place.Clone

open Fe.Sonatina Fe.Sonatina.H

/-- A function a pass added: the clone `name` of the function `orig`, fixing its parameter number `arg`. -/
structure Fn where
  name : String
  orig : String
  arg : Nat
  deriving Repr, DecidableEq

/-- The functions a pass added in the constructor section and in the runtime. -/
structure Added where
  init : List Fn
  runtime : List Fn
  deriving Repr, DecidableEq

/-- The pass added no function. -/
def Added.isEmpty (a : Added) : Bool := a.init.isEmpty && a.runtime.isEmpty

/-- The section without the functions named in `cs`. -/
def removeFuncs (S : HSection) (cs : List Fn) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.filter fun f => !cs.any (·.name == f.name) } }

@[simp] theorem removeFuncs_nil (S : HSection) : removeFuncs S [] = S := by
  simp [removeFuncs]

/-- The object before the pass, from the object `h` after it: the added functions removed. -/
def Added.before (a : Added) (h : H.Object) : H.Object :=
  ⟨removeFuncs h.init a.init, removeFuncs h.runtime a.runtime⟩

/-- A pass that added nothing leaves the object as it was. -/
theorem Added.before_of_isEmpty {a : Added} (ha : a.isEmpty = true) (h : H.Object) : a.before h = h := by
  simp only [Added.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at ha
  obtain ⟨h₁, h₂⟩ := ha
  simp [Added.before, h₁, h₂]

/-- The name `<orig>__constref_a<arg>_g<global>` of a clone, read: the original and the index.  An error says what the
    name is not. -/
def parseFn (name : String) : Except String Fn :=
  match name.splitOn "__constref_a" with
  | [orig, rest] =>
    match rest.splitOn "_g" with
    | [k, g] =>
      match k.toNat?, g.toNat? with
      | some arg, some _ => .ok ⟨name, orig, arg⟩
      | _, _ => .error s!"{name}: not a constref clone name"
    | _ => .error s!"{name}: not a constref clone name"
  | _ => .error s!"{name}: not a constref clone name"

end Fe.Sonatina.Stage3.Place.Clone
