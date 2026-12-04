import Fe.Sonatina.Cfg.AdceVia
import Fe.Sonatina.Stage3.Steps.PairStep
import Fe.Sonatina.Stage3.Steps.Tunnel

/-!
# Dead code elimination that also removes blocks, as a step (`s3/merge`)

`Cfg.AdceVia.checkFunc` (the dead code check and the removal of the blocks it empties, through an inferred
function) as a step, in the shape of `AdceHUpdate`: `secCheckUpdate S' pre`, `checkUpdate h' init runtime`,
`checkUpdate_sound`, `checkUpdate_globalsRead`; `whyFunc` for the tests and the corpus counts.
-/

namespace Fe.Sonatina.Stage3.Place.AdceVia

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is a dead code step of it that
    removes the blocks it empties. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun S => AdceVia.checkFunc S.module.structs S.module.globals) S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun S => AdceVia.checkFunc S.module.structs S.module.globals) h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => AdceVia.checkFunc_sound hc _ I rfl rfl) h

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => AdceVia.checkFunc_sound hc _ I rfl rfl) he

theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

/-- Why a pair is refused: the first hop's reason, or the second's. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) :
    Option String :=
  match AdceVia.infer f f' with
  | none => some "no intermediate function"
  | some g =>
    ((AdceH.whyFunc structs globals f g).map fun w => s!"statements: {w}") <|>
      ((Tunnel.whyFunc g f').map fun (c, d) => s!"blocks: {c} ({d})")

end Fe.Sonatina.Stage3.Place.AdceVia
