import Fe.Sonatina.Link2.Plan
import Fe.Sonatina.Steps.SchemasFacts
import Fe.IR.Load

/-!
# Reading the compiler's lowering record (`<Contract>.link2.json`, tip T4a)

`fe build --emit link2` writes, beside a contract's spec IR, one plan per function of the handover module
(`ir_unoptimized`), in module order (`s4/link2/HANDOFF-T1.md`, "The exact JSON shape", version 1).  `planOf keyOf text`
reads each plan into a `FnRec`, strictly: every object has exactly the keys the writer writes, every number is a JSON
natural number (an immediate's word a decimal string), every tag is one of the writer's.

- A plan the compiler marks incomplete (`gaps` not empty: a class `Plan.lean` has no constructor for, an unsited
  instruction, …) is not read: its symbol and the reason are kept, its record left out.
- `elided` and `coercions`, what the compiler records of its own choices, are checked to be lists and not read.
- The bodies (N2, `bodies`) are not read here (R1, tip T4d).
- `keyOf` resolves a body's spec-ir key to its index in the program (`fe_program` names it `P.fn.«key».id`, or
  `lib.fn.«key».id` for a library body).

Nothing read is trusted: the checker verifies each field it uses (`Link2/FuncSim.lean`, `Link2/Check.lean`).

`link2_plan name from "path" for P using lib` reads the file at elaboration time and adds each record read as a
constant `name.«symbol» : FnRec`, and `name : List FnRec`, the records in the file's order; the keys resolve against the
program `P` loaded by `fe_program P … using lib`.
-/

namespace Fe.Link2.Read

open Lean Fe.IR
open Fe.Sonatina.Steps.Schemas (exactKeys)

/-- What the reader returns: a value, or why the text is not one. -/
abbrev R := Except String

/-- A JSON natural number. -/
def nat (what : String) (j : Json) : R Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"{what}: not a natural number: {j.compress}"

/-- The natural number at key `k` of the object `j`. -/
def natAt (j : Json) (k : String) : R Nat := do nat k (← j.getObjVal? k)

/-- The array at key `k` of the object `j`, as a list. -/
def listAt (j : Json) (k : String) : R (List Json) := do
  match ← j.getObjVal? k with
  | .arr xs => pure xs.toList
  | x => throw s!"{k}: not an array: {x.compress}"

/-- An object with one key: the key and its value. -/
def tagged (what : String) (j : Json) : R (String × Json) := do
  match j with
  | .obj kvs =>
    match kvs.toList with
    | [(k, v)] => pure (k, v)
    | _ => throw s!"{what}: not an object of one key: {j.compress}"
  | _ => throw s!"{what}: not an object: {j.compress}"

/-- A value class (`Class`): `{"word": {"bits", "signed"}}`, `"erased"` or `{"stateRef": space}`.  The classes the
    record marks `{"unsupported": …}` come with a `class` gap, so a plan that has one is not read. -/
def cls (j : Json) : R Class := do
  if j == .str "erased" then return .erased
  match ← tagged "a class" j with
  | ("word", w) =>
    exactKeys "a word class" ["bits", "signed"] w
    return .word (← natAt w "bits") (← w.getObjValAs? Bool "signed")
  | ("stateRef", .str "storage") => return .stateRef .storage
  | ("stateRef", .str "transient") => return .stateRef .transient
  | _ => throw s!"not a class: {j.compress}"

/-- U instructions `start ≤ i < stop` of a U block: `{"block", "start", "stop"}`. -/
def range (j : Json) : R URange := do
  exactKeys "a range" ["block", "start", "stop"] j
  return ⟨← natAt j "block", ← natAt j "start", ← natAt j "stop"⟩

/-- The ranges at key `k`. -/
def rangesAt (j : Json) (k : String) : R (List URange) := do (← listAt j k).mapM range

/-- A statement or a terminator: `{"stmt": s}` or `{"term": i}`. -/
def site (j : Json) : R SiteSrc := do
  match ← tagged "a site" j with
  | ("stmt", s) => return .stmt (← nat "stmt" s)
  | ("term", i) => return .term (← nat "term" i)
  | _ => throw s!"not a site: {j.compress}"

/-- What a U parameter carries: `{"param": i}` or `{"effect": p}` (the record writes `null` for a product parameter's
    part, with a `paramPart` gap). -/
def inputSrc (j : Json) : R InputSrc := do
  match ← tagged "an input" j with
  | ("param", i) => return .param (← nat "param" i)
  | ("effect", p) => return .effect (← nat "effect" p)
  | _ => throw s!"not an input: {j.compress}"

/-- An entry function: `"initRoot"`, `{"initAbi": {"userInit"}}`, `"runtimeRoot"`, `{"recvAbi": {"arm"}}`. -/
def synthetic (j : Json) : R Synthetic := do
  if j == .str "initRoot" then return .initRoot
  if j == .str "runtimeRoot" then return .runtimeRoot
  match ← tagged "an entry function" j with
  | ("initAbi", a) =>
    exactKeys "initAbi" ["userInit"] a
    return .initAbi (← a.getObjValAs? Bool "userInit")
  | ("recvAbi", a) =>
    exactKeys "recvAbi" ["arm"] a
    return .recvAbi (← natAt a "arm")
  | _ => throw s!"not an entry function: {j.compress}"

/-- What a function lowers: `{"body": {"key", "params", "unwinds"}}`, the key resolved by `keyOf`, or
    `{"synthetic": …}`. -/
def origin (keyOf : String → Option FuncId) (j : Json) : R Origin := do
  match ← tagged "an origin" j with
  | ("body", b) =>
    exactKeys "a body origin" ["key", "params", "unwinds"] b
    let key ← b.getObjValAs? String "key"
    let some f := keyOf key | throw s!"no body {key} in the program"
    return .body f (← (← listAt b "params").mapM cls) (← b.getObjValAs? Bool "unwinds")
  | ("synthetic", s) => return .synthetic (← synthetic s)
  | _ => throw s!"not an origin: {j.compress}"

/-- A helper block's kind: `{"panic": c}` or `"emptyRevert"`. -/
def helper (j : Json) : R Helper := do
  if j == .str "emptyRevert" then return .emptyRevert
  match ← tagged "a helper" j with
  | ("panic", c) => return .panic (← nat "panic" c)
  | _ => throw s!"not a helper: {j.compress}"

/-- Where U holds an N value: `{"value": k}`, `{"imm": {"bits", "word"}}` (the word in decimal) or `"erased"`. -/
def valSrc (j : Json) : R ValSrc := do
  if j == .str "erased" then return .erased
  match ← tagged "a value's place" j with
  | ("value", k) => return .value (← nat "value" k)
  | ("imm", i) =>
    exactKeys "an immediate" ["bits", "word"] i
    let word ← i.getObjValAs? String "word"
    let some w := Fe.Sonatina.Parse.decimal? word | throw s!"an immediate's word: not a decimal: {word}"
    return .imm (← natAt i "bits") w
  | _ => throw s!"not a value's place: {j.compress}"

/-- Where U holds an N root: `{"param": k}`, `"ssa"`, `{"obj": k}` or `"erased"`. -/
def rootSrc (j : Json) : R RootSrc := do
  if j == .str "ssa" then return .ssa
  if j == .str "erased" then return .erased
  match ← tagged "a root's place" j with
  | ("param", k) => return .param (← nat "param" k)
  | ("obj", k) => return .obj (← nat "obj" k)
  | _ => throw s!"not a root's place: {j.compress}"

/-- What a U phi carries: `{"blockParam": {"block", "param"}}`, `{"slot": r}` or `{"built": site}`. -/
def phiSrc (j : Json) : R PhiSrc := do
  match ← tagged "a phi's source" j with
  | ("blockParam", p) =>
    exactKeys "blockParam" ["block", "param"] p
    return .blockParam (← natAt p "block") (← natAt p "param")
  | ("slot", r) => return .slot (← nat "slot" r)
  | ("built", s) => return .built (← site s)
  | _ => throw s!"not a phi's source: {j.compress}"

/-- The keys of a plan. -/
def planKeys : List String :=
  ["symbol", "origin", "params", "ret", "prologue", "blocks", "helpers", "values", "roots", "stmts", "phis",
    "paramStores", "edges", "sides", "terms", "elided", "coercions", "gaps"]

/-- The kinds of a plan's gaps (`gaps[].kind`, with the class of a `class` gap). -/
def gapKinds (p : Json) : R (List String) := do
  (← listAt p "gaps").mapM fun g => do
    let kind ← g.getObjValAs? String "kind"
    if kind == "class" then return s!"class {(g.getObjValD "class").compress}" else return kind

/-- One plan, a plan with no gap. -/
def fnRec (keyOf : String → Option FuncId) (p : Json) : R FnRec := do
  exactKeys "a plan" planKeys p
  let gaps ← gapKinds p
  unless gaps.isEmpty do throw s!"gaps: {", ".intercalate gaps}"
  discard <| listAt p "elided"
  discard <| listAt p "coercions"
  return {
    symbol := ← p.getObjValAs? String "symbol"
    origin := ← origin keyOf (← p.getObjVal? "origin")
    params := ← (← listAt p "params").mapM fun q => do
      exactKeys "a parameter" ["input", "class"] q
      return ⟨← inputSrc (← q.getObjVal? "input"), ← cls (← q.getObjVal? "class")⟩
    ret := ← cls (← p.getObjVal? "ret")
    prologue := ← (← listAt p "prologue").mapM fun x => do
      exactKeys "a prologue object" ["root", "value"] x
      return (← natAt x "root", ← natAt x "value")
    blocks := ← (← listAt p "blocks").mapM fun x => do
      exactKeys "a block chain" ["n", "u"] x
      return (← natAt x "n", ← (← listAt x "u").mapM (nat "u"))
    helpers := ← (← listAt p "helpers").mapM fun x => do
      exactKeys "a helper" ["u", "kind"] x
      return (← natAt x "u", ← helper (← x.getObjVal? "kind"))
    values := ← (← listAt p "values").mapM fun x => do
      exactKeys "a value" ["n", "u"] x
      return (← natAt x "n", ← valSrc (← x.getObjVal? "u"))
    roots := ← (← listAt p "roots").mapM fun x => do
      exactKeys "a root" ["n", "u"] x
      return (← natAt x "n", ← rootSrc (← x.getObjVal? "u"))
    stmts := ← (← listAt p "stmts").mapM fun x => do
      exactKeys "a statement" ["n", "at"] x
      return (← natAt x "n", ← rangesAt x "at")
    phis := ← (← listAt p "phis").mapM fun x => do
      exactKeys "a phi" ["u", "n"] x
      let u ← x.getObjVal? "u"
      exactKeys "a phi's place" ["block", "index"] u
      return ((← natAt u "block", ← natAt u "index"), ← phiSrc (← x.getObjVal? "n"))
    paramStores := ← (← listAt p "paramStores").mapM fun x => do
      exactKeys "a parameter's stores" ["param", "at"] x
      return (← natAt x "param", ← rangesAt x "at")
    edges := ← (← listAt p "edges").mapM fun x => do
      exactKeys "an edge" ["n", "u"] x
      let n ← x.getObjVal? "n"
      exactKeys "an edge's successor" ["block", "successor"] n
      return ((← natAt n "block", ← natAt n "successor"), ← (← listAt x "u").mapM (nat "u"))
    sides := ← (← listAt p "sides").mapM fun x => do
      exactKeys "a side block" ["u", "n"] x
      return (← natAt x "u", ← site (← x.getObjVal? "n"))
    terms := ← (← listAt p "terms").mapM fun x => do
      exactKeys "a terminator's code" ["n", "at"] x
      return (← natAt x "n", ← rangesAt x "at") }

/-- The plans of a lowering record (`version` 1, no spec-ir error), each with its symbol: its record, or why it is not
    read. -/
def planOf (keyOf : String → Option FuncId) (text : String) : R (List (String × R FnRec)) := do
  let j ← Json.parse text
  exactKeys "a lowering record" ["version", "object", "specIrError", "bodies", "plans"] j
  let version ← natAt j "version"
  unless version == 1 do throw s!"lowering record version {version}, this reader reads 1"
  discard <| j.getObjValAs? String "object"
  unless j.getObjValD "specIrError" == .null do
    throw s!"the spec-ir export failed: {(j.getObjValD "specIrError").compress}"
  discard <| listAt j "bodies"
  (← listAt j "plans").mapM fun p => do return (← p.getObjValAs? String "symbol", fnRec keyOf p)

/-- The records of a lowering record that read. -/
def recordsOf (keyOf : String → Option FuncId) (text : String) : R (List FnRec) := do
  return (← planOf keyOf text).filterMap fun (_, r) => r.toOption

end Fe.Link2.Read

namespace Fe.Link2

open Lean Elab Command Fe.IR

deriving instance Lean.ToExpr for Class
deriving instance Lean.ToExpr for InputSrc
deriving instance Lean.ToExpr for ParamRec
deriving instance Lean.ToExpr for Synthetic
deriving instance Lean.ToExpr for Origin
deriving instance Lean.ToExpr for Helper
deriving instance Lean.ToExpr for ValSrc
deriving instance Lean.ToExpr for RootSrc
deriving instance Lean.ToExpr for SiteSrc
deriving instance Lean.ToExpr for PhiSrc
deriving instance Lean.ToExpr for URange
deriving instance Lean.ToExpr for FnRec

/-- `link2_plan name from "path" for P using lib`: the records of the lowering record at `path` (relative to the
    package root) that read, each as a constant `name.«symbol» : FnRec`, and `name : List FnRec`, in the file's order;
    each body's key is resolved to `P.fn.«key».id` or `lib.fn.«key».id`, as `fe_program P … using lib` defines them. -/
syntax (name := link2Plan) "link2_plan " ident " from " str " for " ident " using " ident : command

@[command_elab link2Plan] def elabLink2Plan : CommandElab := fun stx => do
  let `(link2_plan $id:ident from $path:str for $prog:ident using $lib:ident) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ id.getId
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo prog
  let libName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo lib
  let env ← getEnv
  let idOf := fun (ns : Name) (key : String) =>
    match env.find? (ns ++ `fn ++ Name.mkSimple key ++ `id) with
    | some (.defnInfo d) => d.value.nat?
    | _ => none
  let keyOf := fun key => (idOf progName key).orElse fun _ => idOf libName key
  let full ← Load.resolvePath path
  let recs ← match Read.recordsOf keyOf (← IO.FS.readFile full) with
    | .ok recs => pure recs
    | .error e => throwErrorAt path "link2_plan: {full}: {e}"
  let names := recs.map fun r => base ++ Name.mkSimple r.symbol
  liftTermElabM do
    for (r, n) in recs.zip names do
      Load.addDefn n (mkConst ``FnRec) (toExpr r)
    Load.addDefn base (mkApp (mkConst ``List [0]) (mkConst ``FnRec))
      (names.foldr (fun n acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``FnRec) (mkConst n) acc)
        (mkApp (mkConst ``List.nil [0]) (mkConst ``FnRec)))

end Fe.Link2
