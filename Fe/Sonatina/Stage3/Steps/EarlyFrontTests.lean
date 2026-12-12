import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Slice3e

/-!
# Tests of the early passes 1 to 8 as objects (`s3/early5`, `s3/front1`)

`Early.Front.check` (through `Early.Front.verdicts`, one verdict per pass) on

- the real records of corpus v22 at `-O0`: `obj_lower` is accepted where `ObjLower.checkUpdate` accepts the functions it lists
  (FeCodeScalar, FeConstant, FeScalarStore, FeERC20, Aborter, WETH9, NestedMsgReceiver: 22, 7, 23, 49, 13, 62 and 9 functions)
  and refused with its reason where it does not (`Snapshot` in its constructor, `Store`: an object allocated in the heap); a text with enums (`Response`,
  `ZeroOptionC`, `Identity`) is accepted, the checker taking the struct table before the pass from the step's declarations;
  `obj_byval_abi` is accepted where `ObjByval.checkUpdate` accepts the
  functions it lists (`MultiToken`: 8 functions) and refused with its reason where it does not (`Probe`: a fold of an entry
  copy-root or of a return root, which the checker refuses); `const_data` lists functions (its constant references are read) and has the empty
  check only; a function whose text before a pass H cannot read makes that pass's step unread, with the reason;
  `StorageOther` has no step at all and is accepted;
- mutants of FeConstant's accepted `obj_lower` step: a listed function that differs from the one before the pass, and a
  step with declarations before it that lists a struct the pass would drop, are refused with the checker's reason (the
  section's own declarations are accepted); mutants of MultiToken's accepted `obj_byval_abi`
  step: a listed function that differs, a function whose rewritten call site is lost;
- the reader on the record: a text H cannot read, a pass that adds a function or changes the declarations where its step
  type has none, an unreadable `decls` text of `const_data`, `obj_lower` or `evm_legalize` (the step is unread, with the
  parse error: it is never skipped), unreadable `start_decls`, and the boundary check (`S13.checkFrontEnd`): the object the
  front record ends at has the functions of `lowered` and the declarations of `start_decls`.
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
  let lg (cs : List Group.Step) : Nat :=
    (cs.map fun
      | .step c => (c.steps.map fun s => s.changed.init.length + s.changed.runtime.length).foldl (· + ·) 0 +
          c.dropped.init.length + c.dropped.runtime.length
      | .unread _ => 0).foldl (· + ·) 0
  let dd (x : Early.Head.Slot Early.Head.DChanged) : Nat :=
    match x with
    | .step c => (if c.declsInit.isSome then 1 else 0) + (if c.declsRuntime.isSome then 1 else 0)
    | .unread _ => 0
  [lg f.constref, ld f.constData, lp f.objectCombine, lp f.objOutParam, lp f.objByvalAbi, lp f.objAbiElide,
    lp f.objLoadStore, ld f.objLower, dd f.constData, dd f.objLower]

def slotReason {α : Type} (x : Early.Head.Slot α) : String :=
  match x with | .step _ => "" | .unread r => r

/-! ## The real records -/

#eval show IO Unit from do
  -- accepted: `obj_lower` is the only pass that lists functions, and `ObjLower.checkUpdate` accepts them
  for (n, file, counts) in [
      ("FeCodeScalar", "Fe/Sonatina/Stage3/Place/Tests/FeCodeScalar.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 22, 0, 0]),
      ("FeConstant", path "FeConstant", [0, 0, 0, 0, 0, 0, 0, 7, 0, 0]),
      ("FeScalarStore", path "FeScalarStore", [0, 0, 0, 0, 0, 0, 0, 16, 0, 0]),
      ("FeERC20", path "FeERC20", [0, 0, 0, 0, 0, 0, 0, 49, 0, 0]),
      ("Aborter", path "Aborter", [0, 0, 0, 0, 0, 0, 0, 13, 0, 0]),
      ("MultiToken", "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json", [0, 0, 0, 0, 8, 0, 0, 23, 0, 0]),
      ("WETH9", wethPath, [0, 0, 0, 0, 0, 0, 0, 62, 0, 0]),
      -- corpus v22 puts its one object on the stack (in v21 it was refused below, allocated in the heap)
      ("NestedMsgReceiver", "Fe/Sonatina/Stage3/Place/Tests/NestedMsgReceiver.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 9, 0, 0])] do
    let (f, h) ← loadFront file
    unless listed f == counts do fail s!"{n}: the functions the passes list: {listed f}"
    unless Early.Front.check f h && (Early.Front.why f h).isNone && refusals f h == [] do
      fail s!"{n}: refused by {refusals f h}: {repr (Early.Front.why f h)}"
  -- refused by `obj_lower` alone, with the checker's reason: an object allocated in the heap (`Store` also changed the
  -- declarations, which the checker takes from the step; `Snapshot`'s object is in its constructor)
  for (n, file, counts, sec, sub) in [
      ("Snapshot", "Fe/Sonatina/Stage3/Place/Tests/Snapshot.O0.sidecar.json", [0, 1, 0, 0, 5, 0, 0, 20, 1, 0],
        "init", "an object allocated in the heap"),
      ("Store", "Fe/Sonatina/Stage3/Place/Tests/Store.O0.sidecar.json", [0, 0, 0, 0, 0, 0, 0, 22, 0, 1], "runtime",
        "an object allocated in the heap")] do
    let (f, h) ← loadFront file
    unless listed f == counts do fail s!"{n}: the functions the passes list: {listed f}"
    unless refusals f h == ["obj_lower"] do fail s!"{n}: refused by {refusals f h}"
    if Early.Front.check f h then fail s!"{n}: accepted"
    match Early.Front.why f h with
    | some ("obj_lower", s, r) => unless s == sec && (r.splitOn sub).length > 1 do fail s!"{n}: {s}: {r}"
    | w => fail s!"{n}: why {repr w}"
  -- `obj_byval_abi` lists 23 functions in `Probe` (Place/Tests): four fold a by-value parameter or a return root, and
  -- `ObjByval.checkUpdate` accepts them all; `const_data` lists one function (it is read: `const.ref`) and is refused there by its empty checker
  let (f, h) ← loadFront "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"
  unless listed f == [0, 1, 0, 0, 23, 0, 0, 52, 0, 0] do fail s!"Probe: {listed f}"
  unless (Early.Front.verdicts f h)[9]? == some none do
    fail s!"Probe: obj_byval_abi: {repr (Early.Front.verdicts f h)[9]?}"
  -- the step with the first `obj.store` of a listed function deleted from its text before the pass (for a fold, the
  -- store the pass deletes): refused, with the function in the reason; none of the listed functions with a store passes
  let .step c := f.objByvalAbi | fail "Probe: obj_byval_abi unread"
  let isStore (s : HStmt) : Bool := match s.inst with | .objStore .. => true | _ => false
  let mut mutated := 0
  for g in c.runtime do
    unless g.blocks.any (·.body.any isStore) do continue
    let k := g.blocks.findIdx (·.body.any isStore)
    let g' : HFunc := { g with blocks := g.blocks.zipIdx.map fun (b, i) =>
      if i == k then { b with body := b.body.eraseIdx (b.body.findIdx isStore) } else b }
    let f' : Early.Front.Rec := { f with objByvalAbi := .step { c with runtime := c.runtime.map fun x => if x.name == g.name then g' else x } }
    match (Early.Front.verdicts f' h)[9]? with
    | some (some ("obj_byval_abi", "runtime", r)) =>
      unless (r.splitOn g.name).length > 1 do fail s!"Probe: {g.name}: the reason `{r}`"
    | w => fail s!"Probe: {g.name} without its first store: {repr w}"
    mutated := mutated + 1
  unless mutated ≥ 4 do fail s!"Probe: {mutated} mutants"
  -- a text with enum instructions is read, and `obj_lower` accepts it: the checker takes the struct table before the pass,
  -- with the enums, from the step's declarations (Identity's `obj_byval_abi` step lists functions with enums too)
  for (n, file) in [
      ("Response", path "Response"),
      ("ZeroOptionC", path "ZeroOptionC"),
      ("Identity", "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json")] do
    let (f, h) ← loadFront file
    unless Early.Front.check f h && (Early.Front.why f h).isNone && refusals f h == [] do
      fail s!"{n}: refused by {refusals f h}: {repr (Early.Front.why f h)}"
    let .step c := f.objLower | fail s!"{n}: obj_lower unread"
    unless c.declsInit.isSome || c.declsRuntime.isSome do fail s!"{n}: obj_lower changed no declarations"
  -- a constant region: `const_data` lists one function (it is read: `const.ref`, `const.load`) and `ConstData.check` accepts it; the
  -- function before the pass with its first constant statement deleted is refused by `const_data`, with the function in the reason
  let (f, h) ← loadFront "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"
  unless Early.Front.check f h && (Early.Front.why f h).isNone && refusals f h == [] do
    fail s!"Probe: refused by {refusals f h}: {repr (Early.Front.why f h)}"
  let .step c := f.constData | fail "Probe: const_data unread"
  let some g := c.changed.runtime.head? | fail "Probe: const_data lists no runtime function"
  let isConst (s : HStmt) : Bool := s.inst.isConst
  unless g.blocks.any (·.body.any isConst) do fail "Probe: the listed function has no constant statement"
  let k := g.blocks.findIdx (·.body.any isConst)
  let g' : HFunc := { g with blocks := g.blocks.zipIdx.map fun (b, i) =>
    if i == k then { b with body := b.body.eraseIdx (b.body.findIdx isConst) } else b }
  let f' : Early.Front.Rec := { f with constData := .step { c with changed := { c.changed with runtime := g' :: c.changed.runtime.drop 1 } } }
  if Early.Front.check f' h then fail "Probe: a const_data step with a statement deleted: accepted"
  match Early.Front.why f' h with
  | some ("const_data", "runtime", r) => unless (r.splitOn g.name).length > 1 do fail s!"Probe: const_data: {r}"
  | w => fail s!"Probe: const_data mutant: why {repr w}"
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

/-! ## Mutants of an accepted `obj_lower` step -/

#eval show IO Unit from do
  let (f, h) ← loadFront (path "FeConstant")
  let .step c := f.objLower | fail "FeConstant: obj_lower unread"
  unless Early.Front.check f h do fail "FeConstant: refused"
  let some g := c.changed.runtime.head? | fail "FeConstant: no function listed"
  -- a listed function that differs from the one before the pass (no block): `ObjLower.checkUpdate` refuses it, with the
  -- function in the reason
  let g' : HFunc := { g with blocks := [] }
  let f₁ : Early.Front.Rec := { f with objLower := .step { c with changed := { c.changed with runtime := g' :: c.changed.runtime.drop 1 } } }
  if Early.Front.check f₁ h then fail "a function that differs: accepted"
  match Early.Front.why f₁ h with
  | some ("obj_lower", "runtime", r) => unless (r.splitOn g.name).length > 1 do fail s!"a function that differs: {r}"
  | w => fail s!"a function that differs: why {repr w}"
  -- a step with the declarations before it that are the section's own: accepted (no enum, the same table); with a struct
  -- the pass would have dropped: refused, by the table check
  let d := Early.Head.Decls.ofModule h.runtime.module
  let f₂ : Early.Front.Rec := { f with objLower := .step { c with declsRuntime := some d } }
  unless Early.Front.check f₂ h && (Early.Front.why f₂ h).isNone do fail "a step with the section's declarations: refused"
  let f₅ : Early.Front.Rec := { f with objLower := .step { c with
    declsRuntime := some { d with structs := ("Dropped", [.int 256]) :: d.structs } } }
  if Early.Front.check f₅ h then fail "a step with a struct the pass would drop: accepted"
  match Early.Front.why f₅ h with
  | some ("obj_lower", "runtime", r) => unless (r.splitOn "Dropped").length > 1 do fail s!"a dropped struct: {r}"
  | w => fail s!"a dropped struct: why {repr w}"
  -- an unread step is refused with its reason
  let f₃ : Early.Front.Rec := { f with objLower := .unread "x" }
  if Early.Front.check f₃ h || (Early.Front.why f₃ h) != some ("obj_lower", "", "x") then fail "an unread step"
  -- the step that lists nothing is accepted (nothing to check), even on a section the checker refuses
  let f₄ : Early.Front.Rec := { f with objLower := .step ⟨⟨[], []⟩, none, none⟩ }
  unless Early.Front.check f₄ h do fail "an empty step: refused"

/-! ## Mutants of an accepted `obj_byval_abi` step -/

#eval show IO Unit from do
  let (f, h) ← loadFront "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"
  let .step c := f.objByvalAbi | fail "MultiToken: obj_byval_abi unread"
  unless Early.Front.check f h do fail "MultiToken: refused"
  let some g := c.runtime.head? | fail "MultiToken: no function listed"
  -- a listed function that differs from the one before the pass (no block): refused, with the function in the reason
  let g' : HFunc := { g with blocks := [] }
  let f₁ : Early.Front.Rec := { f with objByvalAbi := .step { c with runtime := g' :: c.runtime.drop 1 } }
  if Early.Front.check f₁ h then fail "a function that differs: accepted"
  match (Early.Front.verdicts f₁ h)[9]? with
  | some (some ("obj_byval_abi", "runtime", r)) => unless (r.splitOn g.name).length > 1 do fail s!"a function that differs: {r}"
  | w => fail s!"a function that differs: {repr w}"
  -- a listed function the step lost (so the object before has the function after the pass): the calls of the caller that
  -- the pass rewrote are not matched: refused
  let some g₂ := c.runtime.getLast? | fail "MultiToken: no function listed"
  let f₂ : Early.Front.Rec := { f with objByvalAbi := .step { c with runtime := c.runtime.filter (·.name != g₂.name) } }
  unless (Early.Front.verdicts f₂ h)[9]?.isSome do fail "a function lost: no verdict"
  -- an unread step is refused with its reason; an empty step is accepted
  let f₃ : Early.Front.Rec := { f with objByvalAbi := .unread "x" }
  if Early.Front.check f₃ h || (Early.Front.verdicts f₃ h)[9]? != some (some ("obj_byval_abi", "", "x")) then fail "an unread step"
  let f₄ : Early.Front.Rec := { f with objByvalAbi := .step ⟨[], []⟩ }
  unless (Early.Front.verdicts f₄ h)[9]? == some none do fail "an empty step: refused"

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
      | .arr ps => .arr ((ps.toList.zipIdx.map fun (p, i) => if i < plObjLower then pass p else p).toArray)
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
  -- a function added by `constref_specialize` (a clone, named as the compiler names it) and dropped by `post_validate_prune`:
  -- the step is read, lists the clone in `added`, and the object before the pass lacks it; a name that is no clone's, or a
  -- function added by another pass, is an unread step; `decls` of a pass whose step has none: unread
  let snap := loweredSnap record "contract_runtime_root_FeConstant"
  let cloneName := "contract_runtime_root_FeConstant__constref_a0_g1"
  let cloneOf (n : String) := snap.setObjVal! "func" (.str n) |> modObj "text"
    (modStr (·.replace "%contract_runtime_root_FeConstant(" s!"%{n}("))
  let addEffects (n : String) (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str n))) | x => x)
  let withAddedAt (i : Nat) (n : String) (j : Json) : Json :=
    editEarly plPostPrune (modObj "removed" fun _ => .arr #[.str n])
      (addEffects n (plAdce + 2) (addEffects n (plAdce + 1) (editEarly i (modObj "added" fun _ => .arr #[cloneOf n]) j)))
  match read (withAddedAt 0 cloneName) with
  | .error err => fail s!"added in constref_specialize: not read: {err}"
  | .ok (f, d, e, m, r, h, _) =>
    let .step c := f.constref.headD (.unread "") | fail s!"added in constref_specialize: `{slotReason (f.constref.headD (.unread ""))}`"
    unless c.added.init.isEmpty && c.added.runtime == [⟨cloneName, "contract_runtime_root_FeConstant", 0⟩] && c.steps.isEmpty &&
        c.dropped.init.isEmpty && c.dropped.runtime.isEmpty do
      fail "added in constref_specialize: the step"
    -- the object after the pass has the clone (the record puts back what `post_validate_prune` dropped), the object before it
    -- has not, and the group's other passes keep it
    let hF := d.before (e.before (m.before (r.before h)))
    unless (hF.runtime.module.func? cloneName).isSome && (hF.init.module.func? cloneName).isNone do
      fail "added in constref_specialize: the object after the front passes"
    let hClone := Group.before (f.constref.drop 1) hF
    unless (hClone.runtime.module.func? cloneName).isSome do fail "added in constref_specialize: the object after the pass"
    unless (Early.Front.Rec.before f hF).runtime.module.func? cloneName == none do
      fail "added in constref_specialize: the object before the pass has the clone"
    -- the pass is refused by its checker, alone: a verdict, not a reader error
    match (Early.Front.verdicts f hF)[0]? with
    | some (some ("constref_specialize", "runtime", r)) =>
      unless (r.splitOn s!"{cloneName}: not the clone of contract_runtime_root_FeConstant").length > 1 do
        fail s!"added: the reason `{r}`"
    | w => fail s!"added in constref_specialize: the verdict {repr w}"
  -- a function the pass adds that is no clone's name: unread, with the name; any other pass that adds one: unread
  match read (withAddedAt 0 "other") with
  | .error err => fail s!"an added function that is no clone: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason (f.constref.headD (.unread ""))).splitOn "other: not a constref clone name").length > 1 do
      fail s!"an added function that is no clone: `{slotReason (f.constref.headD (.unread ""))}`"
  match read (withAddedAt 1 cloneName) with
  | .error err => fail s!"added in dead_arg_elim: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason (f.constref.getD 1 (.unread ""))).splitOn "the pass dead_arg_elim adds a function").length > 1 do
      fail s!"added in dead_arg_elim: `{slotReason (f.constref.getD 1 (.unread ""))}`"
  match read (editEarly (plConstData + 2) (modObj "decls" fun _ => .str "x")) with
  | .error err => fail s!"decls in obj_out_param: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason f.objOutParam).splitOn "the pass obj_out_param changes the declarations").length > 1 do
      fail s!"decls in obj_out_param: `{slotReason f.objOutParam}`"
  -- `const_data` may change the declarations: the ones before it are `start_decls`; a `decls` text of it is read as
  -- the declarations after, and an unreadable `start_decls` makes the step unread
  match read (fun j => modObj "start_decls" (fun _ => .str "garbage") (editEarly plConstData (modObj "decls" fun _ => .str "x") j)) with
  | .error err => fail s!"unreadable start_decls: not read: {err}"
  | .ok (f, _, _, _, _, _, _) =>
    unless ((slotReason f.constData).splitOn "runtime: ").length > 1 do fail s!"unreadable start_decls: `{slotReason f.constData}`"
  -- the `decls` of `const_data` or `obj_lower` unreadable: the step is unread, with the parse error (not skipped)
  for (i, pass, slotOf) in [(plConstData, "const_data", fun (f : Early.Front.Rec) => slotReason f.constData),
      (plObjLower, "obj_lower", fun (f : Early.Front.Rec) => slotReason f.objLower)] do
    match read (editEarly i (modObj "decls" fun _ => .str "garbage")) with
    | .error err => fail s!"unreadable declarations after {pass}: not read: {err}"
    | .ok (f, d, _, _, _, _, _) =>
      unless ((slotOf f).splitOn s!"the declarations after {pass}").length > 1 do
        fail s!"unreadable declarations after {pass}: `{slotOf f}`"
      -- the sidecar's other steps are read, and the record is no object that the frame accepts
      unless (slotReason f.objectCombine).isEmpty && (match d.expandAbi with | .step _ => true | .unread _ => false) do
        fail s!"unreadable declarations after {pass}: the other steps"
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
  errorsWith "a function fewer" "the object the front record starts from has"
    (checkFrontEnd "runtime" S pre.early.lowered.tail pre.early.startDecls)
  -- a text twice, the length the same
  errorsWith "a text twice" "`lowered`: a function twice"
    (checkFrontEnd "runtime" S (pre.early.lowered.dropLast ++ pre.early.lowered.take 1) pre.early.startDecls)
  match pre.early.lowered.findIdx? (·.text.contains "0.i256") with
  | some k =>
    errorsWith "another text" "its text in `lowered` is not the function the object the front record starts from has"
      (checkFrontEnd "runtime" S (modAt k (fun t => { t with text := t.text.replace "0.i256" "7.i256" }) pre.early.lowered)
        pre.early.startDecls)
  | none => fail "no text with a constant"
  errorsWith "other declarations" "the declarations of start_decls are not"
    (checkFrontEnd "runtime" S pre.early.lowered (pre.early.startDecls ++ "\nglobal private const [i64; 1] $zz = [1];"))

/-! ## Hand-written records -/

def modOf (items : List String) : HModule :=
  match H.Parse.parseModule ("target = \"evm-ethereum-osaka\"\n" ++ "\n".intercalate items) with
  | .ok m => m
  | .error e => panic! e

def fnText : String := "func private %main() {
    block0:
        evm_stop;
}"

#eval show IO Unit from do
  -- a step that lists a function the object has, unchanged: the empty check of a pass refuses it, `obj_lower`'s
  -- checker accepts it (the lowering of a function with no object is the function)
  let m := modOf [fnText]
  let S : HSection := { module := m, entry := "main", symbols := [] }
  let h : H.Object := ⟨S, S⟩
  let g := m.funcs.head!
  let empty : Early.Head.Slot Pre.Changed := .step ⟨[], []⟩
  let emptyD : Early.Head.Slot Early.Head.DChanged := .step ⟨⟨[], []⟩, none, none⟩
  let lists : Early.Head.Slot Pre.Changed := .step ⟨[], [g]⟩
  let g0 := Group.empty Group.constrefPasses
  let f : Early.Front.Rec := ⟨g0, emptyD, empty, empty, empty, lists, empty, emptyD⟩
  unless refusals f h == ["obj_abi_elide"] do fail s!"{refusals f h}"
  let f' : Early.Front.Rec := ⟨g0, emptyD, empty, empty, empty, empty, empty, .step ⟨⟨[], [g]⟩, none, none⟩⟩
  unless Early.Front.check f' h && (Early.Front.why f' h).isNone do fail "obj_lower: a function listed unchanged"
  -- an all-empty record is accepted on any object
  let none' : Early.Front.Rec := ⟨g0, emptyD, empty, empty, empty, empty, empty, emptyD⟩
  unless Early.Front.check none' h && (Early.Front.why none' h).isNone && decide (none'.before h = h) do fail "the empty record"
  -- the declarations: `const_data` adds a global, so the declarations before lack it; its empty check refuses the step,
  -- and `globalsAgree` (what the checker will ask besides the refinement) accepts it
  let before := modOf ["global private const [i64; 2] $g = [1, 2];", fnText]
  let after := modOf ["global private const [i64; 2] $g = [1, 2];", "global private const [i64; 1] $k = [3];", fnText]
  let hA : H.Object := ⟨{ S with module := after }, { S with module := after }⟩
  let dbB := some (Early.Head.Decls.ofModule before)
  let cD : Early.Head.DChanged := ⟨⟨[], []⟩, dbB, dbB⟩
  unless cD.globalsOk hA do fail "a global added by the pass: refused"
  if Early.Front.checkConstData hA (.step cD) then fail "the step changes the declarations: the empty check accepts"
  unless (Early.Front.whyEmptyD "const_data" (.step cD)).map (·.1) == some "const_data" do fail "why"
  unless (cD.before hA).init.module.globals.length == 1 do fail "DChanged.before"

end Fe.Sonatina.Stage3.Place.Early.Front.Tests
