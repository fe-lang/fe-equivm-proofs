import Fe.Sonatina.Stage3.Steps.ConstData
import Fe.Sonatina.Stage3.Steps.EarlyHeadCheck
import Fe.Sonatina.Stage3.Steps.ObjByval
import Fe.Sonatina.Stage3.Steps.ObjLower

/-!
# Early.Front pure core checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/EarlyFront.lean`. When
`constref` is empty (as in `-O0` sidecars), `Early.Front.checkCore` checks all seven
non-group passes without importing `Group.lean` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Front

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- `const_data` is accepted if it changed nothing, or if `ConstData.check` accepts the object before it against the one after,
    and the declarations before the pass agree with the section's on the globals it emits (`c.globalsOk h`, which
    `DChanged.globalsRead_before` carries the code's reads of the globals through). -/
def checkConstData (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c || match c with
    | .step c => ConstData.check (c.before h) h && c.globalsOk h
    | .unread _ => false

/-- `object_combine` is accepted if it changed no function (until its checker lands). -/
def checkObjectCombine (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

/-- `obj_out_param` is accepted if it changed no function (until its checker lands). -/
def checkObjOutParam (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

/-- `obj_abi_elide` is accepted if it changed no function (until its checker lands). -/
def checkObjAbiElide (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

/-- `obj_load_store` is accepted if it changed no function (until its checker lands). -/
def checkObjLoadStore (_h : H.Object) (c : Head.Slot Pre.Changed) : Bool := emptyP c

/-- `obj_byval_abi` is accepted if it changed no function (nothing to check), or if `ObjByval.checkUpdate h' init runtime` accepts the
    functions it lists: by-value parameters loaded or unused, hidden outputs stored, the windows of a rewritten call; a fold of a
    copy-root or of a return root is refused. -/
def checkObjByvalAbi (h : H.Object) (c : Head.Slot Pre.Changed) : Bool :=
  emptyP c || match c with
    | .step c => ObjByval.checkUpdate h c.init c.runtime
    | .unread _ => false

/-- `obj_lower` is accepted if it changed no function and no declaration (nothing to check), or if its checker `ck`
    (`ObjLower.checkUpdate h' c`: the object after the pass, and the step: the functions and the declarations before it)
    accepts the step. -/
def checkObjLowerOf (ck : H.Object → DChanged → Bool) (h : H.Object) (c : Head.Slot DChanged) : Bool :=
  emptyD c || match c with
    | .step c => ck h c
    | .unread _ => false

/-- `obj_lower` is accepted if it changed nothing, or if `ObjLower.checkUpdate` accepts its step. -/
def checkObjLower (h : H.Object) (c : Head.Slot DChanged) : Bool := checkObjLowerOf ObjLower.checkUpdate h c

/-- The object immediately after `f.constref`, obtained by unwinding `const_data` through `obj_lower`. -/
def constrefAfter (f : Rec) (h : H.Object) : H.Object :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  f.constData.apply DChanged.before h2

/-- Pure core check of the seven non-constref passes of `Early.Front` (`const_data` through
    `obj_lower`), omitting `Group.check Group.constrefPasses` so leaf proof files do not import
    `Group.lean` when `constref` is empty. -/
def checkCore (f : Rec) (h : H.Object) : Bool :=
  let h7 := f.objLower.apply DChanged.before h
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  checkObjLower h f.objLower && checkObjLoadStore h7 f.objLoadStore &&
    checkObjAbiElide h6 f.objAbiElide && checkObjByvalAbi h5 f.objByvalAbi &&
    checkObjOutParam h4 f.objOutParam && checkObjectCombine h3 f.objectCombine &&
    checkConstData h2 f.constData

end Fe.Sonatina.Stage3.Place.Early.Front
