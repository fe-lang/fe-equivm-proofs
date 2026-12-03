import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Slice3d

/-!
# Tests of the early passes 9 to 11 as objects (`s3/early2`)

`Early.Head.check` (through `Early.Head.verdicts`, one verdict per pass) on

- the real records of corpus v18 at `-O0`: `expand_abi` and `evm_legalize` list functions in every fixture but
  `StorageOther` (the one sidecar of the 285 whose `expand_abi` is empty), `prune_funcs` is empty, and the
  declarations change in `Response`, `ZeroOptionC` and `Store`; the number of functions each pass lists is pinned;
  `Early.check` (passes 12 to 16) is not affected by what the three before it say;
- the reader on the record: a function H cannot read in the text before a pass makes that pass's step unread (with
  the reason) and leaves the sidecar read and `Early.check` as it was; a pass that adds a function, drops one
  (but `prune_funcs`) or changes the declarations (but `evm_legalize`), declarations the reader cannot read, a
  `prune_funcs` that drops a function, and the declarations after `evm_legalize` that are not the section's (a
  reader error);
- a step that changes the declarations: `DChanged.before` and `globalsAgree`, on real fixtures and on
  hand-written modules in the text syntax (a global that names a widened struct is refused, one that does not is
  accepted);
- the plug-in points: `Early.Head.checkWith` instantiated with stand-in checkers, which accept a step whose
  functions are the object's, with the statements the real checkers must prove (`checkWith_sound`,
  `checkWith_globalsRead`).
-/

namespace Fe.Sonatina.Stage3.Place.Early.Head.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.Stage3.Place.S13.Tests

/-- The records of passes 9 to 11 and 12 to 16, and the object just after `evm_legalize`, of a sidecar file. -/
def loadHead (file : String) : IO (Early.Head.Rec × Early.Rec × H.Object) := do
  let text ← IO.FS.readFile file
  match objectsOf text with
  | .ok (_, d, e, m, r, h, _) => pure (d, e, e.before (m.before (r.before h)))
  | .error err => fail s!"{file}: {err}"

/-- The names of the passes whose checker refuses. -/
def refusals (d : Early.Head.Rec) (h : H.Object) : List String :=
  (Early.Head.verdicts d h).filterMap (·.map (·.1))

/-- The number of functions each pass lists: `(expand_abi, prune_funcs, evm_legalize)`, in both sections, and the
    number of sections whose declarations `evm_legalize` changed. -/
def listed (d : Early.Head.Rec) : List Nat :=
  [match d.expandAbi with | .step c => c.init.length + c.runtime.length | .unread _ => 0,
   match d.pruneFuncs with | .step c => c.init.length + c.runtime.length | .unread _ => 0,
   match d.evmLegalize with | .step c => c.changed.init.length + c.changed.runtime.length | .unread _ => 0,
   match d.evmLegalize with
   | .step c => (if c.declsInit.isSome then 1 else 0) + (if c.declsRuntime.isSome then 1 else 0)
   | .unread _ => 0]

/-! ## The real records -/

def placeTest (n : String) : String := s!"Fe/Sonatina/Stage3/Place/Tests/{n}.O0.sidecar.json"

/-- A record whose three passes are accepted: every verdict and `why` agree; the object before `expand_abi` has
    each function `expand_abi` lists as it stood before it. -/
def acceptsHead (n : String) (d : Early.Head.Rec) (h₀ : H.Object) : IO Unit := do
  unless Early.Head.check d h₀ do fail s!"{n}: refused: {repr (Early.Head.why d h₀)}"
  unless (Early.Head.why d h₀).isNone && refusals d h₀ == [] do fail s!"{n}: accepted, but the verdicts are {repr (Early.Head.verdicts d h₀)}"
  let h₁ := d.before h₀
  if let .step c := d.expandAbi then
    for f in c.runtime do
      unless h₁.runtime.module.func? f.name == some f do fail s!"{n}: {f.name} is not the function before the pass"

#eval show IO Unit from do
  -- accepted: `expand_abi` by `ExpandAbi.checkUpdate`, `prune_funcs` empty, `evm_legalize` by `EvmLeg.check` (with a changed
  -- struct table in `Response` and `ZeroOptionC`; narrow typed loads in `Identity` and `Store`, an overflow-reporting
  -- division in `WETH9`), and `StorageOther`, whose `expand_abi` is empty
  for (n, file, counts) in [
      ("FeConstant", path "FeConstant", [27, 0, 11, 0]),
      ("FeScalarStore", path "FeScalarStore", [41, 0, 23, 0]),
      ("FeERC20", path "FeERC20", [111, 0, 42, 0]),
      ("Aborter", path "Aborter", [44, 0, 12, 0]),
      ("Response", path "Response", [42, 0, 20, 1]),
      ("ZeroOptionC", path "ZeroOptionC", [35, 0, 15, 1]),
      ("StorageOther", path "StorageOther", [0, 0, 1, 0]),
      ("NestedMsgReceiver", placeTest "NestedMsgReceiver", [53, 0, 18, 0]),
      ("Identity", placeTest "Identity", [15, 0, 23, 1]),
      ("Store", placeTest "Store", [42, 0, 28, 1]),
      ("WETH9", wethPath, [182, 0, 70, 1])] do
    let (d, _, h₀) ← loadHead file
    unless listed d == counts do fail s!"{n}: the functions the passes list: {listed d}"
    acceptsHead n d h₀
  -- refused by `evm_legalize` alone, with the checker's reason: the function and why (the corpus' reason: a window)
  for (n, file, counts, sec, fn, why) in [
      ("FeCodeScalar", placeTest "FeCodeScalar", [31, 0, 25, 0], "init", "contract_init_abi_FeCodeScalar",
        "a rewritten statement's window differs")] do
    let (d, _, h₀) ← loadHead file
    unless listed d == counts do fail s!"{n}: the functions the passes list: {listed d}"
    unless refusals d h₀ == ["evm_legalize"] do fail s!"{n}: refused by {refusals d h₀}"
    match Early.Head.why d h₀ with
    | some ("evm_legalize", s, r) =>
      unless s == sec && (r.splitOn s!"{fn}: ").length > 1 && (r.splitOn why).length > 1 do fail s!"{n}: {s}: {r}"
    | w => fail s!"{n}: why {repr w}"
  -- mutants: the first function a pass lists, with its first statement dropped, is refused by that pass alone
  -- (`ExpandAbi.whySec`, `EvmLeg.secWhy`: the function and the reason)
  let (d, _, h₀) ← loadHead (path "FeConstant")
  let .step ce := d.expandAbi | fail "FeConstant: expand_abi unread"
  let .step cv := d.evmLegalize | fail "FeConstant: evm_legalize unread"
  let dropFirst (f : HFunc) : HFunc := (editBlock f dropStmt).getD f
  let (f₁, f₂) := (ce.runtime.head!, cv.changed.runtime.head!)
  if dropFirst f₁ == f₁ || dropFirst f₂ == f₂ then fail "no statement to drop"
  let dE : Early.Head.Rec := { d with expandAbi := .step ⟨ce.init, dropFirst f₁ :: ce.runtime.tail⟩ }
  unless refusals dE h₀ == ["expand_abi"] do fail s!"expand_abi mutant: refused by {refusals dE h₀}"
  match Early.Head.why dE h₀ with
  | some ("expand_abi", "runtime", r) => unless (r.splitOn s!"{f₁.name}: ").length > 1 do fail s!"expand_abi mutant: {r}"
  | w => fail s!"expand_abi mutant: why {repr w}"
  let dV : Early.Head.Rec := { d with evmLegalize := .step { cv with changed := ⟨cv.changed.init, dropFirst f₂ :: cv.changed.runtime.tail⟩ } }
  match (Early.Head.verdicts dV h₀)[2]! with
  | some ("evm_legalize", "runtime", r) => unless (r.splitOn s!"{f₂.name}: ").length > 1 do fail s!"evm_legalize mutant: {r}"
  | w => fail s!"evm_legalize mutant: {repr w}"
  if Early.Head.check dV h₀ then fail "evm_legalize mutant: accepted"
  -- a changed table: `Response`'s table before with the last member of its first struct dropped is not the table
  -- the pass widened, and `EvmLeg` refuses the section
  let (dR, _, h₀R) ← loadHead (path "Response")
  let .step cR := dR.evmLegalize | fail "Response: evm_legalize unread"
  let dropMember (db : Early.Head.Decls) : Early.Head.Decls :=
    { db with structs := db.structs.map fun (n, fs) => (n, fs.dropLast) }
  let cR' : Early.Head.DChanged :=
    { cR with declsInit := cR.declsInit.map dropMember, declsRuntime := cR.declsRuntime.map dropMember }
  let dR' : Early.Head.Rec := { dR with evmLegalize := .step cR' }
  -- (`expand_abi`'s object before it has the same declarations, so it may refuse that object too)
  unless refusals dR h₀R == [] && (refusals dR' h₀R).contains "evm_legalize" do
    fail s!"Response, a table that is not the widened one: {refusals dR' h₀R}"
  -- the object before `expand_abi` of the real record is not the object after `evm_legalize`
  if decide (d.before h₀ = h₀) then fail "the object before expand_abi is the one after evm_legalize"
  -- the three passes that change nothing, in one record, on an object they accept
  let (_, _, h₀) ← loadHead (path "StorageOther")
  let none' : Early.Head.Rec := ⟨.step ⟨[], []⟩, .step ⟨[], []⟩, .step ⟨⟨[], []⟩, none, none⟩⟩
  unless Early.Head.check none' h₀ && (Early.Head.why none' h₀).isNone && decide (none'.before h₀ = h₀) do
    fail "the empty record"

/-! ## The declarations a step changes -/

#eval show IO Unit from do
  for (n, file) in [("Response", path "Response"), ("ZeroOptionC", path "ZeroOptionC"),
      ("Store", "Fe/Sonatina/Stage3/Place/Tests/Store.O0.sidecar.json")] do
    let (d, e, h₀) ← loadHead file
    let h₁ := e.before h₀
    let .step c := d.evmLegalize | fail s!"{n}: `evm_legalize` is not read"
    -- one section's table changes (the pass widens narrow and `i1` members of struct types in place)
    let (sec, db, S) ← match c.declsInit, c.declsRuntime with
      | some db, none => pure ("init", db, h₁.init)
      | none, some db => pure ("runtime", db, h₁.runtime)
      | _, _ => fail s!"{n}: the declarations change in {c.declsInit.isSome}, {c.declsRuntime.isSome}"
    unless db.structs.map (·.1) == S.module.structs.map (·.1) && db.structs != S.module.structs do
      fail s!"{n} {sec}: the struct table before is not the table after with other members"
    unless db.fixedLimit == S.module.fixedLimit && db.globals == S.module.globals do
      fail s!"{n} {sec}: the limit or the globals differ"
    -- no global names a widened struct (the corpus' finding, which the checker asserts)
    unless c.globalsOk h₁ do fail s!"{n} {sec}: a global does not encode as before"
    -- the object before the pass has the table before in that section and the functions before
    let hb := c.before h₁
    let Sb := if sec == "init" then hb.init else hb.runtime
    unless Sb.module.structs == db.structs && Sb.module.funcs.map (·.name) == S.module.funcs.map (·.name) do
      fail s!"{n} {sec}: the object before the pass"
    let other := if sec == "init" then hb.runtime else hb.init
    let otherAfter := if sec == "init" then h₁.runtime else h₁.init
    unless other.module.structs == otherAfter.module.structs do fail s!"{n}: the other section's table changed"
    -- the passes before it keep the table before
    unless (d.before h₀).runtime.module.structs == (hb.runtime.module.structs) &&
        (d.before h₀).init.module.structs == hb.init.module.structs do
      fail s!"{n}: the object before expand_abi has another table"

/-! ## The reader -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let record := recordOf json "runtime"
  let .ok (_, d₀, e₀, m₀, r₀, h₀', _) := read id | fail "FeConstant: not read"
  let hAfter₀ := e₀.before (m₀.before (r₀.before h₀'))
  let slot {α : Type} (x : Early.Head.Slot α) : String := match x with | .step _ => "" | .unread r => r
  let .step ec := d₀.expandAbi | fail "FeConstant: expand_abi unread"
  let .step ev := d₀.evmLegalize | fail "FeConstant: evm_legalize unread"
  let nExpand := (ec.runtime.head?.map (·.name)).getD ""
  let nEvm := (ev.changed.runtime.head?.map (·.name)).getD ""
  -- a text H cannot read before `expand_abi`: that step is unread, with the reason; the sidecar is read and
  -- `Early.check` is as it was
  let badText := fun (t : String) => t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  let editTextsOf (k : Nat) (n : String) (f : String → String) : Json → Json :=
    let snap (j : Json) : Json := if j.getObjValAs? String "func" == .ok n then modObj "text" (modStr f) j else j
    let arr (g : Json → Json) : Json → Json := fun | .arr xs => .arr (xs.map g) | j => j
    let pass (p : Json) : Json :=
      modObj "added" (arr snap) (modObj "steps" (arr (modObj "funcs" (arr (modObj "out" snap)))) p)
    fun rec => modObj "lowered" (arr snap) (modObj "passes" (fun
      | .arr ps => .arr ((ps.toList.zipIdx.map fun (p, i) => if i < k then pass p else p).toArray)
      | j => j) rec)
  match read (editTextsOf 8 nExpand badText) with
  | .error err => fail s!"an unreadable text before expand_abi: the sidecar is not read: {err}"
  | .ok (_, d, e, m, r, h, _) =>
    let r1 := slot d.expandAbi
    unless (r1.splitOn "the text before expand_abi, from ").length > 1 &&
        (r1.splitOn "unsupported instruction frobnicate").length > 1 && (r1.splitOn s!"function {nExpand}").length > 1 do
      fail s!"an unreadable text before expand_abi: the reason `{r1}`"
    unless (slot d.evmLegalize).isEmpty && (slot d.pruneFuncs).isEmpty do fail "the other steps are read"
    let h₀ := m.before (r.before h)
    unless Early.check e h₀ do fail "Early.check changed"
    let hh := e.before h₀
    unless refusals d hh == ["expand_abi"] do fail s!"{refusals d hh}"
    match Early.Head.why d hh with
    | some ("expand_abi", "", r2) => unless r2 == r1 do fail "the reason differs"
    | w => fail s!"why: {repr w}"
    -- an unread step is the identity for `before`, and no checker accepts it
    let u : Early.Head.Rec := ⟨.unread "x", .unread "y", .unread "z"⟩
    unless decide (u.before hh = hh) && !Early.Head.check u hh do fail "unread steps"
  -- the same before `evm_legalize`: a function it lists whose text H cannot read
  match read (editTextsOf 10 nEvm badText) with
  | .error err => fail s!"an unreadable text before evm_legalize: not read: {err}"
  | .ok (_, d, _, _, _, _, _) =>
    unless ((slot d.evmLegalize).splitOn "the text before evm_legalize, from ").length > 1 do
      fail s!"an unreadable text before evm_legalize: `{slot d.evmLegalize}`"
  -- passes 9 to 11 that add, drop or change the declarations: the step is unread
  let snap := loweredSnap record "contract_runtime_root_FeConstant"
  let other := snap.setObjVal! "func" (.str "other") |> modObj "text"
    (modStr (·.replace "%contract_runtime_root_FeConstant(" "%other("))
  let addEffects (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str "other"))) | x => x)
  -- a function added at pass `i` and dropped by `post_validate_prune`, so that the section is as it was
  for (i, k) in [(8, "expand_abi"), (10, "evm_legalize")] do
    let f := editEarly 15 (modObj "removed" fun _ => .arr #[.str "other"]) ∘ addEffects 13 ∘ addEffects 12 ∘
      editEarly i (modObj "added" fun _ => .arr #[other])
    match read f with
    | .error err => fail s!"added in {k}: not read: {err}"
    | .ok (_, d, _, _, _, _, _) =>
      let r := if i == 8 then slot d.expandAbi else slot d.evmLegalize
      unless (r.splitOn s!"the pass {k} adds a function").length > 1 do fail s!"added in {k}: `{r}`"
  -- a function added at the first pass and dropped by `expand_abi`: unread; dropped by `prune_funcs`: read, and
  -- `Prune.checkUpdate` accepts it
  let added0 := editEarly 0 (modObj "added" fun _ => .arr #[other])
  match read (fun j => editEarly 8 (modObj "removed" fun _ => .arr #[.str "other"]) (added0 j)) with
  | .error err => fail s!"dropped by expand_abi: not read: {err}"
  | .ok (_, d, _, _, _, _, _) =>
    unless ((slot d.expandAbi).splitOn "the pass expand_abi drops a function").length > 1 do
      fail s!"dropped by expand_abi: `{slot d.expandAbi}`"
  match read (fun j => editEarly 9 (modObj "removed" fun _ => .arr #[.str "other"]) (added0 j)) with
  | .error err => fail s!"dropped by prune_funcs: not read: {err}"
  | .ok (_, d, e, m, r, h, _) =>
    let .step dr := d.pruneFuncs | fail s!"dropped by prune_funcs: unread: {slot d.pruneFuncs}"
    unless dr.init.isEmpty && dr.runtime.map (·.name) == ["other"] do fail "dropped by prune_funcs: the record"
    let hh := e.before (m.before (r.before h))
    unless Early.Head.checkPruneFuncs hh d.pruneFuncs do fail "prune_funcs: refused"
    unless (Early.Head.whyPruneFuncs hh d.pruneFuncs).isNone do fail "prune_funcs: why disagrees"
    -- the object before it has the dropped function
    unless (d.pruneFuncs.apply Prune.Dropped.before hh).runtime.module.func? "other" == some dr.runtime.head! do
      fail "prune_funcs: the object before the pass"
  -- `decls` of `expand_abi` or `prune_funcs`
  for (i, k) in [(8, "expand_abi"), (9, "prune_funcs")] do
    match read (editEarly i (modObj "decls" fun _ => .str "x")) with
    | .error err => fail s!"decls in {k}: not read: {err}"
    | .ok (_, d, _, _, _, _, _) =>
      let r := if i == 8 then slot d.expandAbi else slot d.pruneFuncs
      unless (r.splitOn s!"the pass {k} changes the declarations").length > 1 do fail s!"decls in {k}: `{r}`"

/- A sidecar whose `evm_legalize` changes the declarations: those before it unreadable, and the ones after it not the
   section's. -/
#eval show IO Unit from do
  let text ← IO.FS.readFile (path "Response")
  let .ok json := Json.parse text | fail "Response: not JSON"
  let (d, _, _) ← loadHead (path "Response")
  let .step c := d.evmLegalize | fail "Response: unread"
  let sec := if c.declsRuntime.isSome then "runtime" else "init"
  let read (f : Json → Json) := objectsOf (editRecord sec f json).compress
  let record := recordOf json sec
  let passes := (record.getObjValD "passes").getArr?.toOption.getD #[]
  let declsOf (p : Json) : Option String := match p.getObjValD "decls" with | .str s => some s | _ => none
  let lastBefore := ((passes.toList.take 10).zipIdx.filterMap fun (p, i) => (declsOf p).map fun _ => i).getLast?
  let startDecls := (record.getObjValAs? String "start_decls").toOption.getD ""
  -- the declarations before the pass are unreadable: the step is unread, the sidecar is read
  let f : Json → Json := match lastBefore with
    | some i => editEarly i (modObj "decls" fun _ => .str "garbage")
    | none => modObj "start_decls" fun _ => .str "garbage"
  match read f with
  | .error err => fail s!"unreadable declarations before evm_legalize: not read: {err}"
  | .ok (_, d', _, _, _, _, _) =>
    match d'.evmLegalize with
    | .unread r => unless (r.splitOn (sec ++ ": ")).length > 1 do fail s!"the reason `{r}`"
    | .step _ => fail "unreadable declarations before evm_legalize: read"
  -- the declarations after the pass that are not the section's: a reader error
  errorsWith "the declarations after evm_legalize are another's" "the declarations after evm_legalize are not the section's"
    (read (editEarly 10 (modObj "decls" fun _ => .str startDecls)))
  -- the declarations after it unreadable: the sidecar is read and the step is unread, with the parse error (they are
  -- not skipped, as the record would then read as if it had changed nothing)
  match read (editEarly 10 (modObj "decls" fun _ => .str "garbage")) with
  | .error err => fail s!"unreadable declarations after evm_legalize: not read: {err}"
  | .ok (_, d', _, _, _, _, _) =>
    match d'.evmLegalize with
    | .unread r => unless (r.splitOn "the declarations after evm_legalize").length > 1 do fail s!"the reason `{r}`"
    | .step _ => fail "unreadable declarations after evm_legalize: read"

/-! ## `globalsAgree`: a global that names a widened struct -/

def modOf (items : List String) : HModule :=
  match H.Parse.parseModule ("target = \"evm-ethereum-osaka\"\n" ++ "\n".intercalate items) with
  | .ok m => m
  | .error e => panic! e

def sectionOf (m : HModule) : HSection := { module := m, entry := "main", symbols := [] }

/-- The section whose symbol table emits `$k`. -/
def emitted (m : HModule) : HSection := { sectionOf m with symbols := [("$k", 0, 64)] }

def fnText : String := "func private %main() {
    block0:
        evm_stop;
}"

#eval show IO Unit from do
  -- the table before: `@s` has narrow members; after: widened.  `$g` does not name `@s`, `$k` does.
  let g : String := "global private const [i64; 2] $g = [1, 2];"
  let k : String := "global private const @s $k = {1, 0};"
  let before := modOf ["type @s = {i8, i1};", g, k, fnText]
  let after := modOf ["type @s = {i256, i256};", g, k, fnText]
  let withoutK := modOf ["type @s = {i256, i256};", g, fnText]
  let withoutKBefore := modOf ["type @s = {i8, i1};", g, fnText]
  let db (m : HModule) := some (Early.Head.Decls.ofModule m)
  -- `$k` encodes differently under the two tables: refused when the section emits it (it has a symbol), and not asked
  -- when it has none (a dead declaration: `const_data` leaves its `$const_region_K` behind); without it, accepted
  if Early.Head.globalsAgree (emitted after) (db before) then fail "an emitted global that names a widened struct: agrees"
  unless Early.Head.globalsAgree (sectionOf after) (db before) do fail "a dead global that names a widened struct: refused"
  unless Early.Head.globalsAgree (sectionOf withoutK) (db withoutKBefore) do fail "no global names it: refused"
  -- the same table: accepted; no declarations before: accepted
  unless Early.Head.globalsAgree (sectionOf after) (db after) && Early.Head.globalsAgree (sectionOf after) none do
    fail "the same declarations: refused"
  -- globals before that the section has (a pass may add globals, as `const_data` does) agree; one it lacks does not
  unless Early.Head.globalsAgree (sectionOf after) (db withoutKBefore) do fail "a global the pass added: refused"
  if Early.Head.globalsAgree (emitted withoutK) (db before) then fail "an emitted global the section lacks: agrees"
  unless Early.Head.globalsAgree (sectionOf withoutK) (db before) do fail "a dead global the section lacks: refused"
  -- `DChanged.before`: the table before in that section, the functions put back, the other section as it is
  let h : H.Object := ⟨sectionOf after, sectionOf withoutK⟩
  let c : Early.Head.DChanged := ⟨⟨[], []⟩, db before, none⟩
  let hb := c.before h
  unless hb.init.module.structs == before.structs && hb.runtime.module.structs == withoutK.structs &&
      hb.init.module.funcs == after.funcs && hb.init.entry == "main" do fail "DChanged.before"
  -- the check of the pass: the table before widened to the table after, but a global that the symbol table emits names
  -- the struct: `EvmLeg` refuses (and `globalsOk` too)
  let hS : H.Object := ⟨{ sectionOf after with symbols := [("$k", 0, 64)] }, sectionOf withoutK⟩
  if Early.Head.checkEvmLegalize hS (.step c) then fail "the step that changes the declarations: accepted"
  match Early.Head.whyEvmLegalize hS (.step c) with
  | some ("evm_legalize", "init", r) =>
    unless (r.splitOn "a global's bytes depend on a widened struct field").length > 1 do fail r
  | w => fail s!"why: {repr w}"
  -- a global with no symbol is a dead declaration (`const_data` leaves them), so `EvmLeg` accepts the change of table
  unless EvmLeg.check (c.before h) h do fail "a dead global that names the widened struct: refused by EvmLeg"
  -- without that global the same change of table is accepted, in each section: `EvmLeg.check` and the frame's `globalsOk`
  let h₂ : H.Object := ⟨sectionOf withoutK, sectionOf withoutK⟩
  let c₂ : Early.Head.DChanged := ⟨⟨[], []⟩, db withoutKBefore, db withoutKBefore⟩
  unless Early.Head.checkEvmLegalize h₂ (.step c₂) && (Early.Head.whyEvmLegalize h₂ (.step c₂)).isNone do
    fail s!"a widened table no global names: refused: {repr (Early.Head.whyEvmLegalize h₂ (.step c₂))}"
  unless (c₂.before h₂).init.module.structs == withoutKBefore.structs do fail "DChanged.before: the table before"
  -- the globals part alone: the section whose global names the widened struct
  unless !(c.globalsOk hS) do fail "globalsOk, an emitted global names it"
  unless c.globalsOk h do fail "globalsOk, a dead global names it"
  unless (Early.Head.DChanged.globalsOk ⟨⟨[], []⟩, db withoutKBefore, none⟩ ⟨sectionOf withoutK, sectionOf withoutK⟩) do
    fail "globalsOk, no global names it"

/-! ## Plug-in points: the frame with stand-in checkers -/

/-- A stand-in for the checker of `expand_abi`: accepts a step whose functions are the object's (so `before h = h`),
    which the real stub refuses.  It has the statement the real checker must prove. -/
def standInExpand (h : H.Object) : Early.Head.Slot Pre.Changed → Bool
  | .step c => decide (c.before h = h)
  | .unread _ => false

def standInPrune (h : H.Object) : Early.Head.Slot Prune.Dropped → Bool
  | .step d => decide (d.before h = h)
  | .unread _ => false

def standInEvm (h : H.Object) : Early.Head.Slot Early.Head.DChanged → Bool
  | .step c => decide (c.before h = h)
  | .unread _ => false

theorem standInExpand_sound {h : H.Object} {c : Early.Head.Slot Pre.Changed} (hc : standInExpand h c = true) :
    ObjRefines (c.apply Pre.Changed.before h) h := by
  cases c with
  | step c => simp only [standInExpand, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact ObjRefines.refl h
  | unread _ => simp [standInExpand] at hc

theorem standInPrune_sound {h : H.Object} {c : Early.Head.Slot Prune.Dropped} (hc : standInPrune h c = true) :
    ObjRefines (c.apply Prune.Dropped.before h) h := by
  cases c with
  | step c => simp only [standInPrune, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact ObjRefines.refl h
  | unread _ => simp [standInPrune] at hc

theorem standInEvm_sound {h : H.Object} {c : Early.Head.Slot Early.Head.DChanged} (hc : standInEvm h c = true) :
    ObjRefines (c.apply Early.Head.DChanged.before h) h := by
  cases c with
  | step c => simp only [standInEvm, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact ObjRefines.refl h
  | unread _ => simp [standInEvm] at hc

/-- The frame's soundness for any three checkers, at the stand-ins: the statements line up. -/
theorem standIn_sound {d : Early.Head.Rec} {h : H.Object}
    (hc : Early.Head.checkWith standInExpand standInPrune standInEvm d h = true) : ObjRefines (d.before h) h :=
  Early.Head.checkWith_sound standInExpand_sound standInPrune_sound standInEvm_sound hc

/-- ... and for the globals the code reads (a stand-in that accepts only a step that changes nothing keeps them). -/
theorem standIn_globalsRead {d : Early.Head.Rec} {h : H.Object} {rc ic : ByteArray}
    (hc : Early.Head.checkWith standInExpand standInPrune standInEvm d h = true)
    (hr : Early.Head.GlobalsReadBoth h rc ic) : Early.Head.GlobalsReadBoth (d.before h) rc ic :=
  Early.Head.checkWith_globalsRead
    (fun {h c rc ic} hc hr => by
      cases c with
      | step c => simp only [standInExpand, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact hr
      | unread _ => simp [standInExpand] at hc)
    (fun {h c rc ic} hc hr => by
      cases c with
      | step c => simp only [standInPrune, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact hr
      | unread _ => simp [standInPrune] at hc)
    (fun {h c rc ic} hc hr => by
      cases c with
      | step c => simp only [standInEvm, decide_eq_true_eq] at hc; simp only [Early.Head.Slot.apply]; rw [hc]; exact hr
      | unread _ => simp [standInEvm] at hc)
    hc hr

#eval show IO Unit from do
  -- a step that lists a function the object has, unchanged: the real checkers and the stand-ins accept it
  let m := modOf [fnText]
  let h : H.Object := ⟨sectionOf m, sectionOf m⟩
  let f := m.funcs.head!
  let listedOne : Pre.Changed := ⟨[], [f]⟩
  let d : Early.Head.Rec := ⟨.step listedOne, .step ⟨[], []⟩, .step ⟨listedOne, none, none⟩⟩
  acceptsHead "a function listed unchanged" d h
  unless Early.Head.checkWith standInExpand standInPrune standInEvm d h do fail "the stand-ins refuse"
  -- a step that lists a function that differs (no block): refused by the stand-ins and by the real checkers
  let g : HFunc := { f with name := "main", blocks := [] }
  let d' : Early.Head.Rec := ⟨.step ⟨[], [g]⟩, .step ⟨[], []⟩, .step ⟨⟨[], []⟩, none, none⟩⟩
  if Early.Head.checkWith standInExpand standInPrune standInEvm d' h then fail "the stand-in accepts a function that differs"
  unless refusals d' h == ["expand_abi"] do fail s!"the real checker, a function that differs: {refusals d' h}"
  -- `prune_funcs` is the real check: a dropped function the object still has is refused, with the reason (and `expand_abi`
  -- refuses the object before the pass, which has two functions of one name)
  let dp : Early.Head.Rec := ⟨.step ⟨[], []⟩, .step ⟨[], [f]⟩, .step ⟨⟨[], []⟩, none, none⟩⟩
  match (Early.Head.verdicts dp h)[1]! with
  | some ("prune_funcs", "runtime", r) => unless (r.splitOn "main: still in the object after the pass").length > 1 do fail r
  | w => fail s!"prune_funcs: {repr w}"

end Fe.Sonatina.Stage3.Place.Early.Head.Tests
