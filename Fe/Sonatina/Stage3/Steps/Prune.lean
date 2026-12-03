import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Stage3.Place.Globals

/-!
# Dropping unreachable functions as a step (`s3/slice3c`)

`prune_funcs` and `post_validate_prune` (`refresh_section_funcs`) drop the functions of a section that its
entry no longer reaches.  `Dropped` is what such a pass dropped: the functions, in the constructor section
and in the runtime section, each as it stood before the pass.  The object before the pass, from the
object `h` after it, is `h` with the dropped functions added (`Dropped.before`: appended to the module's
functions, after the ones `h` has; the entry, symbols, struct types, fixed limit and globals are `h`'s).

**Why nothing is checked of a run.**  The object after the pass refines the object before it
(`checkUpdate_sound`) because every function of `h` is, by name, the same function of the object before
(`func?` finds the first of its name, and the dropped ones come last), so a run of `h` is a run of the object
before: `FuncSim.refl` at equality for each function, composed by `ExecFunc.of_funcs_at`.  A call in `h`'s
functions to a dropped function has no run in `h` (`h.module.func?` finds nothing, `ExecFunc` needs it) and
so is never one to match: no reachability is proved or checked.  What the check tests is only that the
object before is a well-formed module: no dropped function has the name of one `h` still has (a later
step puts functions back by name, `HSection.update`).
-/

namespace Fe.Sonatina.Stage3.Place.Prune

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The functions a pruning pass dropped in the constructor section and in the runtime section, each as
    it stood before the pass. -/
structure Dropped where
  init : List HFunc
  runtime : List HFunc
  deriving Repr, DecidableEq

/-- The pass dropped no function. -/
def Dropped.isEmpty (d : Dropped) : Bool := d.init.isEmpty && d.runtime.isEmpty

/-- The section with the functions `fs` added after its own. -/
def addFuncs (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs ++ fs } }

@[simp] theorem addFuncs_nil (S : HSection) : addFuncs S [] = S := by
  simp [addFuncs]

/-- The object before the pass, from the object `h` after it: the dropped functions added. -/
def Dropped.before (d : Dropped) (h : H.Object) : H.Object :=
  ⟨addFuncs h.init d.init, addFuncs h.runtime d.runtime⟩

/-- No dropped function has the name of a function the section still has. -/
def secCheck (S' : HSection) (fs : List HFunc) : Bool :=
  fs.all fun f => (S'.module.func? f.name).isNone

/-- Both sections of `h` (the object after the pass) are checked by `secCheck`. -/
def checkUpdate (h : H.Object) (d : Dropped) : Bool :=
  secCheck h.init d.init && secCheck h.runtime d.runtime

/-- A section with functions added after its own is refined by the section: its functions are the added
    section's, by name. -/
theorem addFuncs_refines (S' : HSection) (fs : List HFunc) : H.SecRefines (addFuncs S' fs) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang (addFuncs S' fs).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  refine ⟨f', ?_, fun I => FuncSim.refl (Rel.eq_fund _) f' _⟩
  unfold HModule.func? at hg ⊢
  simp only [addFuncs, List.find?_append, hg, Option.some_or]

theorem checkUpdate_sound {h : H.Object} {d : Dropped} (_hc : checkUpdate h d = true) :
    ObjRefines (d.before h) h :=
  ObjRefines.of_secs (addFuncs_refines h.init d.init) (addFuncs_refines h.runtime d.runtime)

/-- A pass that dropped nothing leaves the object as it was. -/
theorem Dropped.before_of_isEmpty {d : Dropped} (hd : d.isEmpty = true) (h : H.Object) :
    d.before h = h := by
  simp only [Dropped.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at hd
  obtain ⟨h₁, h₂⟩ := hd
  simp [Dropped.before, h₁, h₂]

/-- The code reads each global of `h`'s sections at its symbol, so it does those of the object before the
    pass: adding functions keeps the globals, struct types and symbols. -/
theorem globalsRead_before (d : Dropped) {h : H.Object} {rc ic : ByteArray}
    (hr : h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic) :
    (d.before h).runtime.GlobalsRead rc ∧ (d.before h).init.GlobalsRead ic := hr

/-! ## Why a pass is refused (a diagnostic) -/

/-- The first dropped function that has a namesake in `S'`. -/
def whySec (S' : HSection) (fs : List HFunc) : Option String :=
  fs.findSome? fun f =>
    if (S'.module.func? f.name).isSome then some s!"{f.name}: still in the object after the pass"
    else none

/-- Why `checkUpdate h d` fails: the section and the function. -/
def whyUpdate (h : H.Object) (d : Dropped) : Option (String × String) :=
  ((whySec h.init d.init).map fun r => ("init", r)) <|>
    ((whySec h.runtime d.runtime).map fun r => ("runtime", r))

end Fe.Sonatina.Stage3.Place.Prune
