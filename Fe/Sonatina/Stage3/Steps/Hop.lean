import Fe.Sonatina.Stage3.Steps.PairStep
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Stage3.Steps.HopDecide

/-!
# Block duplication as a step of the module optimizer (`s4/passes/DESIGN-CFG.md` §2.4)

`Cfg/HopCheck.lean` checks one function pair of `jump_thread` or `loop_rotate` (`Cfg.Hop.checkFunc kb`; its `FuncSim` at
`Rel.eqSub` is `Cfg.Hop.checkFunc_sound`, for a knowledge `kb` of branch facts that is sound, `KbOk kb`).  This file is the step
in the shape of `Merge.checkUpdate` (through `PairStep`): the functions a step lists, each as it was before the step, against the
function of its name in the object after it; and the checker of a step kind for `ModOpt.table` (`hopAs`, a `SubCheck.ofUpdate`).

- `secCheckUpdate kb S' pre`, `checkUpdate kb h' init runtime`, `checkUpdate_sound`, `checkUpdate_globalsRead`: as `Merge`'s.
- `whyUpdate kb h' init runtime`: why a step is refused, the section and the reason (`Cfg.Hop.whyFunc`).
- `jumpThreadPass`, `loopRotatePass`: the entries `jump_thread` and `loop_rotate` of `ModOpt.table`, one checker with the
  branch knowledge `HopDecide.hopKb` (sound by `HopDecide.hopKb_ok`); a rotated loop decides no branch.
-/

namespace Fe.Sonatina.Stage3.Place.Hop

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place.Group

/-- Each function of `pre` is the function of its name in `S'`, or the check accepts the pair. -/
def secCheckUpdate (kb : KB) (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun _ => checkFunc kb) S' pre

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (kb : KB) (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun _ => checkFunc kb) h' init runtime

theorem secCheckUpdate_sound {kb : KB} (hkb : KbOk kb) {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate kb S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hkb hc _ I) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them with a sound knowledge. -/
theorem checkUpdate_sound {kb : KB} (hkb : KbOk kb) {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate kb h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hkb hc _ I) he

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

/-- Why `secCheckUpdate kb S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair the check refuses. -/
def whySec (kb : KB) (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc kb f f').map fun r => s!"{f.name}: {r}"

/-- Why `checkUpdate kb h' init runtime` fails: the section and the reason. -/
def whyUpdate (kb : KB) (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec kb h'.init init).map fun d => ("init", d)) <|> ((whySec kb h'.runtime runtime).map fun d => ("runtime", d))

/-- The checker of the step kind `kind` with the knowledge `kb`. -/
def hopAs (kind : String) (kb : KB) (hkb : KbOk kb) : SubCheck :=
  .ofUpdate kind (checkUpdate kb) (checkUpdate_sound hkb) (whyUpdate kb)

/-- Function pair check with `HopDecide.hopKb`, evaluating `HopKbCtx.of f'` once per function. -/
private def checkFuncHopKb (f f' : HFunc) : Bool :=
  let ctx := HopDecide.HopKbCtx.of f'
  checkFuncWith ctx.query f f'

private theorem checkFuncHopKb_eq (f f' : HFunc) : checkFuncHopKb f f' = checkFunc HopDecide.hopKb f f' := rfl

/-- Soundness of `checkPairHopKb`. -/
theorem checkPairHopKb_sound {f f' : HFunc} {W : Witness} (h : checkPairHopKb f f' W = true)
    (c : H.Ctx) (I : Ethereum.ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkPair_sound HopDecide.hopKb_ok h c I

/-- Soundness of `checkPairHopKbWithDom`. -/
theorem checkPairHopKbWithDom_sound {T : Steps.DomTree} {f f' : HFunc} {W : Witness}
    (h : checkPairHopKbWithDom T f f' W = true)
    (c : H.Ctx) (I : Ethereum.ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkPairWithDom_sound HopDecide.hopKb_ok h c I

/-- Diagnostic with `HopDecide.hopKb`, evaluating `HopKbCtx.of f'` once per function. -/
private def whyFuncHopKb (f f' : HFunc) : Option String :=
  let ctx := HopDecide.HopKbCtx.of f'
  whyFuncWith ctx.query f f'

/-- Fast `SubCheck` for `HopDecide.hopKb` that builds `HopKbCtx.of f'` once per function. -/
private def hopAsKb (kind : String) : SubCheck :=
  .ofUpdate kind
    (PairStep.checkUpdateWith (fun _ => checkFuncHopKb))
    (fun he => PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
      (fun _ _ _ hc I => checkFunc_sound HopDecide.hopKb_ok (by rw [← checkFuncHopKb_eq]; exact hc) _ I) he)
    (fun h' init runtime =>
      let whySec (S' : HSection) (pre : List HFunc) : Option String :=
        pre.findSome? fun f => match S'.module.func? f.name with
          | none => some s!"{f.name}: not in the object after the step"
          | some f' =>
            if decide (f' = f) then none
            else (whyFuncHopKb f f').map fun r => s!"{f.name}: {r}"
      ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d)))

/-- The entry `jump_thread` of `ModOpt.table`. -/
def jumpThreadPass : PassCheck := .ofSubs "jump_thread" [hopAsKb "jump_thread"]

/-- The entry `loop_rotate` of `ModOpt.table`. -/
def loopRotatePass : PassCheck := .ofSubs "loop_rotate" [hopAsKb "loop_rotate"]

end Fe.Sonatina.Stage3.Place.Hop
