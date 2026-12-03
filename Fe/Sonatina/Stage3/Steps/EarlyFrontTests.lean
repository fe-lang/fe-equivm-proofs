import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Slice3e

/-!
# Tests of the early passes 1 to 8 as objects (`s3/early5`)

`Early.Front.check` (through `Early.Front.verdicts`, one verdict per pass) on

- the real records of corpus v18 at `-O0`: `const_data`, `obj_byval_abi` and `obj_lower` list functions (and
  `const_data` and `obj_lower` change declarations in some sections), the other five passes list none; the number of
  functions each lists is pinned; `StorageOther` has no step at all and is accepted; a function whose text before a
  pass H cannot read (`enum.*`, `const.*`, `enumtag`) makes that pass's step unread, with the reason;
- the reader on the record: a text H cannot read, a pass that adds a function or changes the declarations where its
  step type has none, unreadable `start_decls`, and the boundary check (`S13.checkFrontEnd`): the object the front
  record ends at has the functions of `lowered` and the declarations of `start_decls`;
- the plug-in point for `obj_lower`: `Early.Front.checkObjLowerOf` with a stand-in of exactly the shape of
  `ObjLower.checkUpdate` and its soundness theorem (with a hypothesis, as `ObjLower.checkUpdate_sound (hMat : MatInt)` has
  one), through the frame's `checkWith_sound` and `checkWith_globalsRead`.
-/

namespace Fe.Sonatina.Stage3.Place.Early.Front.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.Stage3.Place.S13.Tests

/-- The records of passes 1 to 8, 9 to 11, and the object just before `expand_abi`, of a sidecar file. -/
def loadFront (file : String) : IO (Early.Front.Rec × H.Object) := do
  let text ← IO.FS.readFile file
  match objectsOf text with
  | .ok (f, d, e, m, r, h, _) => pure (f, d.before (e.before (m.before (r.before h))))
  | .error err => fail s!"{file}: {err}"

/-- The names of the passes whose checker refuses. -/
def refusals (f : Early.Front.Rec) (h : H.Object) : List String :=
  (Early.Front.verdicts f h).filterMap (·.map (·.1))

/-- The functions each pass lists, in both sections (the eight passes), and the sections whose declarations
    `const_data` and `obj_lower` changed. -/
def listed (f : Early.Front.Rec) : List Nat :=
  let lp (x : Early.Head.Slot Pre.Changed) : Nat := match x with | .step c => c.init.length + c.runtime.length | .unread _ => 0
  let ld (x : Early.Head.Slot Early.Head.DChanged) : Nat :=
    match x with | .step c => c.changed.init.length + c.changed.runtime.length | .unread _ => 0
  let dd (x : Early.Head.Slot Early.Head.DChanged) : Nat :=
    match x with
    | .step c => (if c.declsInit.isSome then 1 else 0) + (if c.declsRuntime.isSome then 1 else 0)
    | .unread _ => 0
  [lp f.constrefSpecialize, ld f.constData, lp f.objectCombine, lp f.objOutParam, lp f.objByvalAbi, lp f.objAbiElide,
    lp f.objLoadStore, ld f.objLower, dd f.constData, dd f.objLower]

def slotReason {α : Type} (x : Early.Head.Slot α) : String :=
  match x with | .step _ => "" | .unread r => r

/-! ## The real records -/

#eval show IO Unit from do
  -- readable steps: `obj_lower` is the only pass that lists functions (the empty check refuses it with the function)
  for (n, file, counts) in [
      ("FeCodeScalar", "Fe/Sonatina/Stage3/Place/Tests/FeCodeScalar.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 22, 0, 0]),
      ("FeConstant", path "FeConstant", [0, 0, 0, 0, 0, 0, 0, 7, 0, 0]),
      ("FeScalarStore", path "FeScalarStore", [0, 0, 0, 0, 0, 0, 0, 23, 0, 0]),
      ("FeERC20", path "FeERC20", [0, 0, 0, 0, 0, 0, 0, 49, 0, 0]),
      ("Aborter", path "Aborter", [0, 0, 0, 0, 0, 0, 0, 13, 0, 0]),
      ("NestedMsgReceiver", "Fe/Sonatina/Stage3/Place/Tests/NestedMsgReceiver.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 9, 0, 0]),
      ("Store", "Fe/Sonatina/Stage3/Place/Tests/Store.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 22, 0, 1]),
      ("WETH9", wethPath, [0, 0, 0, 0, 0, 0, 0, 62, 0, 0])] do
    let (f, h) ← loadFront file
    unless listed f == counts do fail s!"{n}: the functions the passes list: {listed f}"
    unless refusals f h == ["obj_lower"] do fail s!"{n}: refused by {refusals f h}"
    if Early.Front.check f h then fail s!"{n}: accepted"
    match Early.Front.why f h with
    | some ("obj_lower", s, r) =>
      unless (s == "init" || s == "runtime") && (r.splitOn "a function the pass changed").length > 1 do fail s!"{n}: {s}: {r}"
    | w => fail s!"{n}: why {repr w}"
  -- `const_data` and `obj_byval_abi` list functions in `MultiToken` (Place/Tests): `obj_byval_abi` first
  let (f, h) ← loadFront "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
  unless listed f == [0, 0, 0, 0, 8, 0, 0, 23, 0, 0] do fail s!"MultiToken: {listed f}"
  unless refusals f h == ["obj_byval_abi", "obj_lower"] do fail s!"MultiToken: {refusals f h}"
  -- a text H cannot read: an enum, a constant region: that pass's step is unread, with the reason; the others are
  -- as they are
  for (n, file, pass, sub) in [
      ("Response", path "Response", "obj_lower", "unsupported instruction enum.make"),
      ("ZeroOptionC", path "ZeroOptionC", "obj_lower", "unsupported instruction enum.assert_variant"),
      ("Identity", "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json", "obj_byval_abi", "the enum layout_4 is not declared"),
      ("Probe", "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json", "const_data", "unsupported instruction const.ref")] do
    let (f, h) ← loadFront file
    match (Early.Front.verdicts f h).findSome? id with
    | some (p, "", r) => unless p == pass && (r.splitOn sub).length > 1 do fail s!"{n}: {p}: {r}"
    | w => fail s!"{n}: why {repr w}"
  -- no step at all: accepted
  let (f, h) ← loadFront (path "StorageOther")
  unless Early.Front.check f h && (Early.Front.why f h).isNone && refusals f h == [] && listed f == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] do
    fail "StorageOther: refused"
  unless decide (f.before h = h) do fail "StorageOther: the object before the front passes"
  -- the object before the front passes of a real record has the functions `obj_lower` lists as they stood before it
  let (f, h) ← loadFront (path "FeConstant")
  let .step c := f.objLower | fail "FeConstant: obj_lower unread"
  let hb := f.before h
  for g in c.changed.runtime do
    unless hb.runtime.module.func? g.name == some g do fail s!"FeConstant: {g.name} is not the function before the pass"
  if decide (hb = h) then fail "FeConstant: the object before the front passes is the object after"

/-! ## The reader -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let record := recordOf json "runtime"
  let .ok (f₀, _, _, _, _, _, _) := read id | fail "FeConstant: not read"
  let .step cl := f₀.objLower | fail "FeConstant: obj_lower unread"
  let nLower := (cl.changed.runtime.head?.map (·.name)).getD ""
  let badText := fun (t : String) => t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  -- the text of a function before `obj_lower` that H cannot read: `obj_lower` is unread, with the reason; the rest of
  -- the record is read
  let editLowered (n : String) (g : String → String) : Json → Json :=
    let snap (j : Json) : Json := if j.getObjValAs? String "func" == .ok n then modObj "text" (modStr g) j else j
    let arr (k : Json → Json) : Json → Json := fun | .arr xs => .arr (xs.map k) | j => j
    let pass (p : Json) : Json := modObj "added" (arr snap) (modObj "steps" (arr (modObj "funcs" (arr (modObj "out" snap)))) p)
    fun rec => modObj "lowered" (arr snap) (modObj "passes" (fun
      | .arr ps => .arr ((ps.toList.zipIdx.map fun (p, i) => if i < 7 then pass p else p).toArray)
      | j => j) rec)
  match read (editLowered nLower badText) with
  | .error err => fail s!"an unreadable text before obj_lower: the sidecar is not read: {err}"
  | .ok (f, d, e, m, r, h, _) =>
    let r1 := slotReason f.objLower
    unless (r1.splitOn "the text before obj_lower, from ").length > 1 && (r1.splitOn "unsupported instruction frobnicate").length > 1 &&
        (r1.splitOn s!"function {nLower}").length > 1 do fail s!"an unreadable text before obj_lower: `{r1}`"
    unless (slotReason f.constData).isEmpty && (slotReason f.objByvalAbi).isEmpty do fail "the other steps are read"
    -- the other records are as they were
    let hh := e.before (m.before (r.before h))
    unless Early.Head.check d hh do fail "Early.Head.check changed"
    match Early.Front.why f (d.before hh) with
    | some ("obj_lower", "", r2) => unless r2 == r1 do fail "the reason differs"
    | w => fail s!"why: {repr w}"
  -- a function added by `constref_specialize` and dropped by `post_validate_prune`: the step is unread; `decls` of a
  -- pass whose step has none: unread
  let snap := loweredSnap record "contract_runtime_root_FeConstant"
  let other := snap.setObjVal! "func" (.str "other") |> modObj "text"
    (modStr (·.replace "%contract_runtime_root_FeConstant(" "%other("))
  let addEffects (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str "other"))) | x => x)
  match read (fun j => editEarly 15 (modObj "removed" fun _ => .arr #[.str "other"])
      (addEffects 13 (addEffects 12 (editEarly 0 (modObj "added" fun _ => .arr #[other]) j)))) with
  | .error err => fail s!"added in constref_specialize: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason f.constrefSpecialize).splitOn "the pass constref_specialize adds a function").length > 1 do
      fail s!"added in constref_specialize: `{slotReason f.constrefSpecialize}`"
  match read (editEarly 3 (modObj "decls" fun _ => .str "x")) with
  | .error err => fail s!"decls in obj_out_param: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason f.objOutParam).splitOn "the pass obj_out_param changes the declarations").length > 1 do
      fail s!"decls in obj_out_param: `{slotReason f.objOutParam}`"
  -- `const_data` may change the declarations: the ones before it are `start_decls`; a `decls` text of it is read as
  -- the declarations after, and an unreadable `start_decls` makes the step unread
  match read (fun j => modObj "start_decls" (fun _ => .str "garbage") (editEarly 1 (modObj "decls" fun _ => .str "x") j)) with
  | .error err => fail s!"unreadable start_decls: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason f.constData).splitOn "runtime: ").length > 1 do fail s!"unreadable start_decls: `{slotReason f.constData}`"
  -- the boundary: `start_decls` that are not the declarations the record ends at (no pass changes them in FeConstant's
  -- runtime) are a reader error, found by the check of the declarations after `evm_legalize` first; `checkFrontEnd`
  -- itself is tested below
  let startDecls := (record.getObjValAs? String "start_decls").toOption.getD ""
  errorsWith "start_decls with another global" "the declarations after evm_legalize are not the section's"
    (read (modObj "start_decls" fun _ => .str (startDecls ++ "\nglobal private const [i64; 1] $zz = [1];")))
  -- a function a pass lists that `lowered` lacks is an error, as it always was
  errorsWith "a function `lowered` lacks" "with no `lowered` text"
    (read (modObj "lowered" fun | .arr xs => .arr (xs.extract 1 xs.size) | j => j))
  -- `checkFrontEnd` itself: the functions, their texts, the declarations
  let some (_, S') := (preOf text "runtime").toOption | fail "FeConstant: no record"
  let .ok (f, d, e, m, r, h, _) := objectsOf text | fail "FeConstant: not read"
  let S := (f.before (d.before (e.before (m.before (r.before h))))).runtime
  let some pre := (preOf text "runtime").toOption.map (·.1) | fail "FeConstant: no record"
  let _ := S'
  unless (checkFrontEnd "runtime" S pre.early.lowered pre.early.startDecls).isOk do fail "the front record's end: refused"
  errorsWith "a function fewer" "the early record" (checkFrontEnd "runtime" S pre.early.lowered.tail pre.early.startDecls)
  match pre.early.lowered.findIdx? (·.text.contains "0.i256") with
  | some k =>
    errorsWith "another text" "is not the object's function before the memory legalization"
      (checkFrontEnd "runtime" S (modAt k (fun t => { t with text := t.text.replace "0.i256" "7.i256" }) pre.early.lowered)
        pre.early.startDecls)
  | none => fail "no text with a constant"
  errorsWith "other declarations" "the declarations of start_decls are not"
    (checkFrontEnd "runtime" S pre.early.lowered (pre.early.startDecls ++ "\nglobal private const [i64; 1] $zz = [1];"))

/-! ## Plug-in point: `obj_lower` with a stand-in of `ObjLower.checkUpdate`'s shape -/

/-- A stand-in of the shape of `ObjLower.checkUpdate`: the object after the pass and the functions the step lists as
    before it, a `Bool`; accepts when putting the functions back changes nothing.  Its soundness has a hypothesis
    `MatInt` in `ObjLower.checkUpdate_sound`'s place (`hMat : MatInt`, the one fact about `obj.materialize.stack`). -/
def standIn (h' : H.Object) (init runtime : List HFunc) : Bool :=
  decide (h'.init.update init = h'.init) && decide (h'.runtime.update runtime = h'.runtime)

theorem standIn_sound {MatInt : Prop} (_hMat : MatInt) {h' : H.Object} {init runtime : List HFunc}
    (he : standIn h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [standIn, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hi, hr⟩ := he
  rw [hi, hr]
  exact ObjRefines.refl _

/-- The frame's soundness with that checker in place of the empty one, the hypothesis passed through. -/
theorem standIn_front_sound {MatInt : Prop} (hMat : MatInt) {f : Early.Front.Rec} {h : H.Object}
    (hc : Early.Front.checkWith Early.Front.checkConstrefSpecialize Early.Front.checkConstData
      Early.Front.checkObjectCombine Early.Front.checkObjOutParam Early.Front.checkObjByvalAbi
      Early.Front.checkObjAbiElide Early.Front.checkObjLoadStore (Early.Front.checkObjLowerOf standIn) f h = true) :
    ObjRefines (f.before h) h :=
  Early.Front.checkWith_sound Early.Front.checkConstrefSpecialize_sound Early.Front.checkConstData_sound
    Early.Front.checkObjectCombine_sound Early.Front.checkObjOutParam_sound Early.Front.checkObjByvalAbi_sound
    Early.Front.checkObjAbiElide_sound Early.Front.checkObjLoadStore_sound
    (fun hc => Early.Front.checkObjLowerOf_sound (fun he => standIn_sound hMat he) hc) hc

theorem standIn_front_globalsRead {f : Early.Front.Rec} {h : H.Object} {rc ic : ByteArray}
    (hc : Early.Front.checkWith Early.Front.checkConstrefSpecialize Early.Front.checkConstData
      Early.Front.checkObjectCombine Early.Front.checkObjOutParam Early.Front.checkObjByvalAbi
      Early.Front.checkObjAbiElide Early.Front.checkObjLoadStore (Early.Front.checkObjLowerOf standIn) f h = true)
    (hr : Early.Head.GlobalsReadBoth h rc ic) : Early.Head.GlobalsReadBoth (f.before h) rc ic :=
  Early.Front.checkWith_globalsRead Early.Front.checkConstrefSpecialize_globalsRead Early.Front.checkConstData_globalsRead
    Early.Front.checkObjectCombine_globalsRead Early.Front.checkObjOutParam_globalsRead
    Early.Front.checkObjByvalAbi_globalsRead Early.Front.checkObjAbiElide_globalsRead
    Early.Front.checkObjLoadStore_globalsRead (fun hc hr => Early.Front.checkObjLowerOf_globalsRead hc hr) hc hr

def modOf (items : List String) : HModule :=
  match H.Parse.parseModule ("target = \"evm-ethereum-osaka\"\n" ++ "\n".intercalate items) with
  | .ok m => m
  | .error e => panic! e

def fnText : String := "func private %main() {
    block0:
        evm_stop;
}"

#eval show IO Unit from do
  -- a step that lists a function the object has, unchanged: the empty check refuses it, the stand-in accepts it
  let m := modOf [fnText]
  let S : HSection := { module := m, entry := "main", symbols := [] }
  let h : H.Object := ⟨S, S⟩
  let g := m.funcs.head!
  let empty : Early.Head.Slot Pre.Changed := .step ⟨[], []⟩
  let emptyD : Early.Head.Slot Early.Head.DChanged := .step ⟨⟨[], []⟩, none, none⟩
  let f : Early.Front.Rec := ⟨empty, emptyD, empty, empty, empty, empty, empty, .step ⟨⟨[], [g]⟩, none, none⟩⟩
  if Early.Front.check f h then fail "the empty check accepts a step that lists a function"
  unless refusals f h == ["obj_lower"] do fail s!"{refusals f h}"
  let ck := Early.Front.checkWith Early.Front.checkConstrefSpecialize Early.Front.checkConstData
      Early.Front.checkObjectCombine Early.Front.checkObjOutParam Early.Front.checkObjByvalAbi
      Early.Front.checkObjAbiElide Early.Front.checkObjLoadStore (Early.Front.checkObjLowerOf standIn)
  unless ck f h do fail "the stand-in refuses"
  -- the stand-in refuses a function that differs from the one the object has, and a step that changed declarations
  let g' : HFunc := { g with blocks := [] }
  let f' : Early.Front.Rec := { f with objLower := .step ⟨⟨[], [g']⟩, none, none⟩ }
  if ck f' h then fail "the stand-in accepts a function that differs"
  let db := some (Early.Head.Decls.ofModule m)
  let f'' : Early.Front.Rec := { f with objLower := .step ⟨⟨[], [g]⟩, db, none⟩ }
  if ck f'' h then fail "the stand-in accepts a step that changed declarations"
  -- an all-empty record is accepted by the real definitions on any object
  let none' : Early.Front.Rec := ⟨empty, emptyD, empty, empty, empty, empty, empty, emptyD⟩
  unless Early.Front.check none' h && (Early.Front.why none' h).isNone && decide (none'.before h = h) do fail "the empty record"
  -- the declarations: `const_data` adds a global, so the declarations before lack it; the check asks only that the
  -- globals before are among the section's
  let before := modOf ["global private const [i64; 2] $g = [1, 2];", fnText]
  let after := modOf ["global private const [i64; 2] $g = [1, 2];", "global private const [i64; 1] $k = [3];", fnText]
  let hA : H.Object := ⟨{ S with module := after }, { S with module := after }⟩
  let dbB := some (Early.Head.Decls.ofModule before)
  let cD : Early.Head.DChanged := ⟨⟨[], []⟩, dbB, dbB⟩
  unless cD.globalsOk hA do fail "a global added by the pass: refused"
  if Early.Front.checkConstData hA (.step cD) then fail "the step changes the declarations: the empty check accepts"
  unless (Early.Front.whyEmptyD "const_data" hA (.step cD)).map (·.1) == some "const_data" do fail "why"
  unless (cD.before hA).init.module.globals.length == 1 do fail "DChanged.before"

end Fe.Sonatina.Stage3.Place.Early.Front.Tests
