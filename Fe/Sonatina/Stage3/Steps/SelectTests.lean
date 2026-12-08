import Fe.Sonatina.Stage3.Steps.S13Tests
import Fe.Sonatina.Stage3.Steps.Slice3f
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# Tests of section selection (`s3/select`)

`Select.moduleOf` (the handover module `ir` and the entries of its object) and `Select.check` on real sidecars and
mutants of them.

- Real sidecars: the module of each fixture is read, and the object `B` just before `constref_specialize` is accepted
  as a selection from it, for the entries of the object declaration (`Select.why` is `none`); FeConstant's module has
  55 functions of which the sections keep 2 and 53.
- The reader reads an enum type declared (a dead one: nothing names it) into the struct table, and the enum
  instructions of fixtures (`enum.make`, `enum.tag`), and refuses, with a
  reason: an unsupported instruction (a fixture's `const.ref`), a section the object does not declare, an entry that is not a
  function of the module, a function of the same name twice, an `embed` symbol that is not a symbol of the section, a
  sidecar whose `object` is not declared.
- The checker rejects, with a reason: a section function whose body differs from the module's, a wrong entry (a
  function that is not the section's, and a name that is none), a changed global, a changed struct table, a changed
  fixed memory limit, a section function the module lacks.  It accepts the same objects with the function lists
  reversed (conditions go through names, not the order).  `Select.lint` refuses, with a reason, what the checker
  accepts: a callee missing from the section, the entry dropped from the section.
-/

namespace Fe.Sonatina.Stage3.Place.Select.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.S13 Fe.Sonatina.Stage3.Place.S13.Tests

/-- The module of a sidecar file (with its entries) and the object just before `constref_specialize`. -/
def load (file : String) : IO (Handover × H.Object) := do
  let text ← IO.FS.readFile file
  match moduleOf text, objectsOf text with
  | .ok hov, .ok (f, d, e, m, r, h, _) => pure (hov, f.before (d.before (e.before (m.before (r.before h)))))
  | .error err, _ => fail s!"{file}: module: {err}"
  | _, .error err => fail s!"{file}: records: {err}"

/-- The sidecar text of a file with its `ir` edited by `f`. -/
def withIr (file : String) (f : String → String) : IO String := do
  let .ok json := Json.parse (← IO.FS.readFile file) | fail s!"{file}: not JSON"
  return (modObj "ir" (modStr f) json).compress

/-- The section `S` with the function `n` edited by `g`. -/
def modFunc (S : HSection) (n : String) (g : HFunc → HFunc) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.map fun f => if f.name == n then g f else f } }

/-- The section `S` without the function `n`. -/
def dropFunc (S : HSection) (n : String) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.filter (·.name != n) } }

/-- The object `B` with each section's functions in the opposite order. -/
def reverseFuncs (B : H.Object) : H.Object :=
  { init := { B.init with module := { B.init.module with funcs := B.init.module.funcs.reverse } },
    runtime := { B.runtime with module := { B.runtime.module with funcs := B.runtime.module.funcs.reverse } } }

/-- A lint refusal: `Select.check` accepts, `Select.lint` is false and `Select.lintWhy` names `sec` and a reason with `sub`. -/
def lintRefused (what : String) (M : HModule) (ei er : String) (B : H.Object) (sec sub : String) : IO Unit := do
  unless Select.check M ei er B do fail s!"{what}: refused by check"
  if Select.lint ei er B then fail s!"{what}: lint accepted"
  match Select.lintWhy ei er B with
  | some (s, r) => unless s == sec && (r.splitOn sub).length > 1 do fail s!"{what}: lint refused in {s} as `{r}`, expected {sec} with `{sub}`"
  | none => fail s!"{what}: lint refused but `lintWhy` is none"

/-- A refusal: `Select.check` is false and `Select.why` names `sec` and a reason with `sub`. -/
def refused (what : String) (M : HModule) (ei er : String) (B : H.Object) (sec sub : String) : IO Unit := do
  if Select.check M ei er B then fail s!"{what}: accepted"
  match Select.why M ei er B with
  | some (s, r) => unless s == sec && (r.splitOn sub).length > 1 do fail s!"{what}: refused in {s} as `{r}`, expected {sec} with `{sub}`"
  | none => fail s!"{what}: refused but `why` is none"

/-! ## Real sidecars -/

#eval show IO Unit from do
  for (n, file) in [("FeConstant", path "FeConstant"), ("FeERC20", path "FeERC20"), ("Aborter", path "Aborter"),
      ("FeScalarStore", path "FeScalarStore"), ("StorageOther", path "StorageOther"), ("WETH9", wethPath),
      ("MultiToken", "Fe/Sonatina/Stage3/Place/Tests/MultiToken.O0.sidecar.json"),
      ("Store", "Fe/Sonatina/Stage3/Place/Tests/Store.O0.sidecar.json"),
      ("Probe", "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json")] do
    let (hov, B) ← load file
    unless Select.check hov.module hov.initEntry hov.runtimeEntry B do fail s!"{n}: refused"
    unless (Select.why hov.module hov.initEntry hov.runtimeEntry B).isNone do fail s!"{n}: why"
    unless Select.lint hov.initEntry hov.runtimeEntry B do fail s!"{n}: lint refused"
    unless (Select.lintWhy hov.initEntry hov.runtimeEntry B).isNone do fail s!"{n}: lintWhy"
  -- FeConstant: the module has 55 functions, the sections keep 2 and 53 of them, from the entries of the object declaration
  let (hov, B) ← load (path "FeConstant")
  unless hov.initEntry == "contract_init_root_FeConstant" && hov.runtimeEntry == "contract_runtime_root_FeConstant" do
    fail s!"FeConstant: entries {hov.initEntry} {hov.runtimeEntry}"
  unless hov.module.funcs.length == 55 && B.init.module.funcs.length == 2 && B.runtime.module.funcs.length == 53 do
    fail s!"FeConstant: {hov.module.funcs.length} functions, sections {B.init.module.funcs.length} and {B.runtime.module.funcs.length}"
  -- the object the module denotes holds all of the module's functions, from the entries, with the sections' symbols
  let O := Object.ofModule hov.module hov.initEntry hov.runtimeEntry B.init.symbols B.runtime.symbols
  unless O.init.module.funcs.length == 55 && O.runtime.module.funcs.length == 55 && O.init.entry == hov.initEntry &&
      O.runtime.symbols == B.runtime.symbols do fail "FeConstant: the denoted object"

/-! ## The reader -/

#eval show IO Unit from do
  let file := path "FeConstant"
  -- an enum type declared and unused: read, and in the module's struct table (`H.Value.enumEntry`)
  let enumDecl := "\ntype @layout_5 = {i256, i256, i256};\ntype @layout_9 = enum {\n    #variant_0,\n    #variant_1(i256),\n};\n"
  match moduleOf (← withIr file (·.replace "\ntype @layout_5 = {i256, i256, i256};\n" enumDecl)) with
  | .error e => fail s!"an unused enum type: {e}"
  | .ok h => unless (H.enumEntry h.module.structs "layout_9").isSome do fail "an unused enum type: no entry"
  -- fixtures with enum instructions (`enum.make`, `enum.tag`) and with constant references (`const.ref`) are read
  match moduleOf (← IO.FS.readFile (path "Response")) with
  | .error e => fail s!"enum.make: {e}"
  | .ok _ => pure ()
  match moduleOf (← IO.FS.readFile "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json") with
  | .error e => fail s!"const.ref: {e}"
  | .ok _ => pure ()
  match moduleOf (← IO.FS.readFile "Fe/Sonatina/Stage3/Place/Tests/Identity.O0.sidecar.json") with
  | .error e => fail s!"enumtag: {e}"
  | .ok _ => pure ()
  -- the object declaration: a section it does not declare, an entry that is not a function, an object it does not have
  errorsWith "a section the object does not declare" "no section runtime"
    (moduleOf (← withIr file (·.replace "section runtime {" "section other {")))
  errorsWith "an entry that is not a function" "the entry nothing of section runtime is not a function of the module"
    (moduleOf (← withIr file (·.replace "entry %contract_runtime_root_FeConstant;" "entry %nothing;")))
  errorsWith "an embed that is no symbol" "the embed &Bogus of section init is not a symbol of the section"
    (moduleOf (← withIr file (·.replace "embed .runtime as &FeConstant_runtime;" "embed .runtime as &Bogus;")))
  let .ok json := Json.parse (← IO.FS.readFile file) | fail "FeConstant: not JSON"
  errorsWith "an object the sidecar does not name" "no object Nope"
    (moduleOf (json.setObjVal! "object" (.str "Nope")).compress)
  -- a function of the same name twice: the first function of the module, once more after itself
  errorsWith "a function twice" "functions"
    (moduleOf (← withIr file fun ir =>
      let ls := ir.splitOn "\n"
      let i := (ls.findIdx? (·.startsWith "func ")).getD 0
      let n := ((ls.drop i).findIdx? (· == "}")).getD 0
      "\n".intercalate (ls.take (i + n + 1) ++ (ls.drop i).take (n + 1) ++ ls.drop (i + n + 1))))

/-! ## The checker -/

#eval show IO Unit from do
  let (hov, B) ← load (path "FeConstant")
  let M := hov.module
  let ei := hov.initEntry
  let er := hov.runtimeEntry
  -- a section function whose body differs from the module's
  let some g := B.runtime.module.funcs.head? | fail "FeConstant: no function"
  refused "a function whose body differs" M ei er { B with runtime := modFunc B.runtime g.name fun f => { f with blocks := [] } }
    "runtime" s!"{g.name}: not the function the module has of that name"
  -- a callee missing from the section: the first function the entry calls
  let some entryFn := B.runtime.module.func? er | fail "FeConstant: no entry"
  let some callee := (Select.callees entryFn).head? | fail "FeConstant: the entry calls nothing"
  lintRefused "a callee missing" M ei er { B with runtime := dropFunc B.runtime callee } "runtime" "calls a function the section lacks"
  -- a wrong entry: a function of the module that is not the section's, and a name that is none
  refused "an entry that is another function" M er er B "init" "the section's entry"
  refused "an entry that is no function" M ei "nothing" B "runtime" "the section's entry"
  -- an entry the section lacks: the section without it
  lintRefused "the entry dropped from the section" M ei er { B with runtime := dropFunc B.runtime er } "runtime"
    s!"the entry {er} is not a function of the section"
  -- a section function the module lacks
  refused "a function the module lacks" { M with funcs := M.funcs.filter (·.name != g.name) } ei er B
    (if (B.init.module.func? g.name).isSome then "init" else "runtime")
    s!"{g.name}: not the function the module has of that name"
  -- a changed struct table, fixed memory limit
  refused "a changed struct table" { M with structs := M.structs.drop 1 } ei er B "init" "the declarations are not the module's"
  refused "a changed fixed memory limit" { M with fixedLimit := some 99 } ei er B "init" "the declarations are not the module's"
  -- the list order is not asked: both sections with their functions reversed are accepted, and so is a module with them reversed
  unless Select.check M ei er (reverseFuncs B) do fail "the function lists reversed: refused"
  unless Select.check { M with funcs := M.funcs.reverse } ei er B do fail "the module's functions reversed: refused"
  -- globals (no fixture's module that is read has one): a global the module has and the sections lack, one the sections
  -- have and the module lacks, a global changed, and the same globals on both sides (accepted)
  let .ok gm := H.Parse.parseModule
      "target = \"evm-ethereum-osaka\"\n\nglobal private const [i64; 2] $g = [1, 2];\nglobal private const [i64; 2] $k = [3, 4];"
    | fail "the globals' text: not read"
  let withGlobals (B : H.Object) (gs : List HGlobal) : H.Object :=
    { init := { B.init with module := { B.init.module with globals := gs } },
      runtime := { B.runtime with module := { B.runtime.module with globals := gs } } }
  refused "a global only the module has" { M with globals := gm.globals } ei er B "init" "the declarations are not the module's"
  refused "a global only the sections have" M ei er (withGlobals B gm.globals) "init" "the declarations are not the module's"
  refused "a changed global" { M with globals := gm.globals } ei er (withGlobals B (gm.globals.drop 1)) "init"
    "the declarations are not the module's"
  unless Select.check { M with globals := gm.globals } ei er (withGlobals B gm.globals) do fail "the same globals: refused"

end Fe.Sonatina.Stage3.Place.Select.Tests
