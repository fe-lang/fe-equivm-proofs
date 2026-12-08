import Fe.Sonatina.Link2.Rel
import Fe.Sonatina.Steps.SchemasFacts
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.H.Wf
import Fe.IR.Load

/-!
# Reading the compiler's lowering record (`<Contract>.link2.json`, tip T4a)

`fe build --emit link2` writes, beside a contract's spec IR, one plan per function of the handover module U
(`ir_unoptimized`), in module order (`s4/link2/HANDOFF-T1.md`, "The exact JSON shape", and its section "Version 2": the
reader reads version 2 only).  `planOf P keyOf U text` reads each plan into a `FnRec`, strictly: every object has
exactly the keys the writer writes, every number is a JSON natural number (an immediate's word a decimal string), every
tag is one of the writer's.

- Classes (tip T4b): the record writes the compiler's runtime class of each U parameter, of each argument of the body
  and of the result; the classes it has no `Class` for it marks `{"unsupported": kind}`, with a `class` gap.  The
  reader takes each such class from the N type (`classOf`, as the checker does), and keeps it when the compiler's class
  is that class's (`agrees`: a view passed by value is what it reaches; `aggregate` an aggregate, `scalar` a fixed
  string, `providerRef` a reference to a zero-sized place); else the plan is not read, with the reason (a class that
  needs memory is T5's).  A class the record writes as one `Class` has is read as written (a view of a value of that
  class as the view's): the checker compares it with the value's (`valClass`) where it uses it.
- Gaps the compiler locates in U (version 2: `unsited` code, an `unsitedBlock`, a `slotWithoutRoot` object, the
  statements of a `projectionCall`) do not keep a plan from being read when they all lie in U blocks that no run
  reaches when a branch on an immediate takes its one side (`gapsWhy`).  A plan with a located gap in live code, or
  with a gap of another kind, is not read: its symbol and the reasons are kept, its record left out.
- `elided` and `coercions`, what the compiler records of its own choices, are checked to be lists and not read.
- The bodies (N2, `bodies`) are not read here (R1, tip T4c1).
- `keyOf` resolves a body's spec-ir key to its index in the program `P` (`fe_program` names it `P.fn.«key».id`, or
  `lib.fn.«key».id` for a library body).

Nothing read is trusted: the checker verifies each field it uses (`Link2/FuncSim.lean`, `Link2/Check.lean`).

`link2_plan name from "path" for P from "spec-ir" using lib on ir from "sidecar"` reads the file at elaboration time
and adds each record read as a constant `name.«symbol» : FnRec`, and `name : List FnRec`, the records in the file's
order; the keys resolve against the program `P` loaded by `fe_program P from "spec-ir" using lib`, the classes against
the program that file links to, and the gaps against the module `ir_unoptimized` of the sidecar, which must be the
value of `ir` (`select_unoptimized`): both files are read again, nothing is evaluated.
-/

namespace Fe.Link2.Read

open Lean Fe.IR
open Fe.Sonatina.H (HBlock HFunc HModule HTerm)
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

/-- A class as the record writes it: one `Class` has, or the kind of a compiler class it has none for. -/
inductive RecClass where
  | known (c : Class)
  | kind (k : String)
  deriving Repr, Inhabited

/-- The record's class, for a refusal. -/
def RecClass.name : RecClass → String
  | .known c => reprStr c
  | .kind k => k

/-- A class as the record writes it: `{"word": {"bits", "signed"}}`, `"erased"`, `{"stateRef": space}`, or
    `{"unsupported": kind}`. -/
def cls (j : Json) : R RecClass := do
  if j == .str "erased" then return .known .erased
  match ← tagged "a class" j with
  | ("word", w) =>
    exactKeys "a word class" ["bits", "signed"] w
    return .known (.word (← natAt w "bits") (← w.getObjValAs? Bool "signed"))
  | ("stateRef", .str "storage") => return .known (.stateRef .storage)
  | ("stateRef", .str "transient") => return .known (.stateRef .transient)
  | ("unsupported", .str k) =>
    if ["aggregate", "objectRef", "providerRef", "nativeRef", "constRef", "rawAddr", "scalar"].contains k then
      return .kind k
    else throw s!"not a class kind: {k}"
  | _ => throw s!"not a class: {j.compress}"

/-- The compiler's class of kind `k` is that of the class `c`: a view passed by value is what it reaches (the compiler
    strips views); an aggregate is `aggregate`, a fixed string `scalar`, a reference to a zero-sized place
    `providerRef`. -/
def agrees : Class → String → Bool
  | .snap c, k => agrees c k
  | .agg _, k => k == "aggregate"
  | .str, k => k == "scalar"
  | .zeroRef, k => k == "providerRef"
  | _, _ => false

/-- Why the N type `ty` has no class: what the first part of it that has none is, then (in parentheses) its name. -/
def noClassWhy (P : Program) : Nat → TypeId → String
  | 0, ty => s!"too deep (type {ty})"
  | n + 1, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .ptr .. => s!"T5: a memory address ({info.name})"
      | .capability .view t => noClassWhy P n t
      | .capability .. => s!"T5: a reference into memory ({info.name})"
      | .array .. => s!"an array by value ({info.name})"
      | .enum .. => s!"an enum by value ({info.name})"
      | .tuple fields =>
        match fields.toList.find? (fun f => (fieldClass P n f).isNone) with
        | some f => noClassWhy P n f
        | none => s!"no class ({info.name})"
      | .struct fields =>
        match fields.toList.find? (fun f => (fieldClass P n f.ty).isNone) with
        | some f => noClassWhy P n f.ty
        | none => s!"no class ({info.name})"
      | .never => s!"never as a part ({info.name})"
      | .item => s!"an item by value ({info.name})"
      | .constArg => s!"a const argument by value ({info.name})"
      | .closure .. => s!"a closure by value ({info.name})"
      | _ => s!"no class ({info.name})"
    | none => s!"no type (type {ty})"

/-- The name of the N type `ty`. -/
def tyName (P : Program) (ty : TypeId) : String := ((P.types[ty]?).map (·.name)).getD s!"type {ty}"

/-- The compiler's kinds of reference, which a value the plan's classes carry by value is not passed as: the
    compiler passes the value by reference, into memory (T5). -/
def refKinds : List String := ["objectRef", "providerRef", "constRef", "nativeRef", "rawAddr"]

/-- The class of a value of the N type `ty` the record writes as `rc`: as written (a view of a value of that class as
    the view's), or the type's if the compiler's class of kind `k` is its. -/
def resolve (P : Program) (ty : TypeId) : RecClass → R Class
  | .known c =>
    match classOf P ty with
    | some (.snap t) => pure (if t == c then .snap t else c)
    | _ => pure c
  | .kind k =>
    match classOf P ty with
    | some c =>
      if agrees c k then pure c
      else if refKinds.contains k then throw s!"class {k}: T5: a reference into memory ({tyName P ty})"
      else throw s!"class {k}: another class ({tyName P ty}: {reprStr c})"
    | none => throw s!"class {k}: {noClassWhy P P.types.size ty}"

/-- A class that needs no N type: as written. -/
def known (what : String) : RecClass → R Class
  | .known c => pure c
  | .kind k => throw s!"class {k}: no N type ({what})"

/-- The N type of the body's argument `i`, as its input defines it. -/
def argTy (b : Body) (i : Nat) : Option TypeId :=
  b.inputs.toList.findSome? fun input => match input.input, input.target with
    | .param j _ _, .value v => if i = j then (b.values[v]?).map (·.ty) else none
    | .param j _ _, .root k => if i = j then (b.roots[k]?).map (·.ty) else none
    | _, _ => none

/-- The class of the body's argument `i` the record writes as `rc`: its type's, or nothing for an argument no input
    takes. -/
def argClass (P : Program) (b : Body) (i : Nat) (rc : RecClass) : R Class :=
  match argTy b i with
  | some ty => resolve P ty rc
  | none => known s!"argument {i}, which no input takes" rc

/-- The class of the caller's effect argument of provider `p` the record writes as `rc`: as written, a reference to a
    zero-sized provider (a root of it), or an effect taken by value as its type's. -/
def effectClass (P : Program) (b : Body) (p : Nat) : RecClass → R Class
  | .known c => pure c
  | .kind k =>
    let root? := b.roots.toList.find? fun info => match info.kind with
      | .provider bd => bd.provider == p
      | _ => false
    match root? with
    | some info =>
      if k != "providerRef" then
        if refKinds.contains k then throw s!"class {k}: T5: a provider in memory ({tyName P info.ty})"
        else throw s!"class {k}: another class (the provider {tyName P info.ty})"
      else if zeroSized P P.types.size info.ty then pure .zeroRef
      else throw s!"class {k}: T5: a provider in memory ({tyName P info.ty})"
    | none =>
      let byValue := b.inputs.toList.findSome? fun input => match input.input, input.target with
        | .effect q, .value v => if q = p then (b.values[v]?).map (·.ty) else none
        | _, _ => none
      match byValue with
      | some ty => resolve P ty (.kind k)
      | none => throw s!"class {k}: no N type (provider {p}, which the body does not take)"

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

/-- What a function lowers: `{"body": {"key", "params", "unwinds"}}`, the key resolved by `keyOf` to a body of `P`
    (with its result type), each argument's class taken from its type; or `{"synthetic": …}`. -/
def origin (P : Program) (keyOf : String → Option FuncId) (j : Json) : R (Origin × Option (TypeId × Body)) := do
  match ← tagged "an origin" j with
  | ("body", o) =>
    exactKeys "a body origin" ["key", "params", "unwinds"] o
    let key ← o.getObjValAs? String "key"
    let some f := keyOf key | throw s!"no body {key} in the program"
    let some (FuncKind.body _ _ _ res b) := (P.funcs[f]?).map (·.kind) | throw s!"{key}: no body"
    let params ← (← listAt o "params").mapIdxM fun i c => do argClass P b i (← cls c)
    return (.body f params (← o.getObjValAs? Bool "unwinds"), some (res, b))
  | ("synthetic", s) => return (.synthetic (← synthetic s), none)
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

/-- The U blocks a terminator goes to when a branch on an immediate takes its one side (a `br_table` on an immediate
    whose cases are all immediates). -/
def liveSuccs : HTerm → List Nat
  | .base (.br (.imm _ x) nz z) => [if x != 0 then nz else z]
  | .base (.brTable (.imm _ x) d cases) =>
    let imm := fun (o : Fe.Sonatina.Operand) => match o with
      | .imm _ y => some y
      | .var _ => none
    if cases.all (imm ·.1 |>.isSome) then (((cases.find? (imm ·.1 == some x)).map (·.2)) <|> d).toList
    else d.toList ++ cases.map (·.2)
  | t => t.succs

/-- The U blocks of `f` reachable from its first block when a branch on an immediate takes its one side
    (`liveSuccs`). -/
def liveUBlocks (f : HFunc) : List Nat := Id.run do
  let mut seen := (f.blocks.head?.map (·.id)).toList
  let mut todo := seen
  for _ in f.blocks do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      for d in ((f.block? x).map (liveSuccs ·.term)).getD [] do
        if !seen.contains d && (f.block? d).isSome then
          seen := seen ++ [d]
          todo := todo ++ [d]
  return seen

/-- Whether U block `b` reads the value `vk`: in a phi, an instruction or its terminator. -/
def readsVar (b : HBlock) (k : Nat) : Bool :=
  b.phis.any (·.incoming.any (·.1 == .var k)) || b.body.any (·.inst.args.contains (.var k)) ||
    b.term.skel.args.contains (.var k)

/-- Why the gaps of the plan `p` of the U function `f` keep it from being read: each located gap (`version` 2) that
    lies in a U block of `liveUBlocks f` (an `unsited` instruction range or terminator, an `unsitedBlock`, a use of a
    `slotWithoutRoot` object, a range of a `projectionCall` statement), as `live <kind>`, and the kind of every other gap
    but a class (read where it occurs).  None: the plan is read.  Nothing here is trusted: the checker verifies the
    record it is given, wherever the compiler's gaps lie. -/
def gapsWhy (f : HFunc) (p : Json) : R (List String) := do
  let live := liveUBlocks f
  let isLive := fun (b : Nat) => live.contains b
  let stmts ← (← listAt p "stmts").mapM fun x => do return (← natAt x "n", ← rangesAt x "at")
  let why ← (← listAt p "gaps").mapM fun g => do
    match ← g.getObjValAs? String "kind" with
    | "class" =>
      exactKeys "a class gap" ["kind", "class"] g
      return []
    | "unsited" =>
      exactKeys "an unsited gap" ["kind", "at", "terms"] g
      let terms ← (← listAt g "terms").mapM (nat "terms")
      return (if (← rangesAt g "at").any (isLive ·.block) then ["live unsited"] else []) ++
        (if terms.any isLive then ["live unsitedTerm"] else [])
    | "unsitedBlock" =>
      exactKeys "an unsited block gap" ["kind", "u"] g
      return if (← (← listAt g "u").mapM (nat "u")).any isLive then ["live unsitedBlock"] else []
    | "slotWithoutRoot" =>
      exactKeys "a slot gap" ["kind", "u"] g
      let u ← g.getObjVal? "u"
      exactKeys "a slot's object" ["value"] u
      let k ← natAt u "value"
      return if live.any fun b => ((f.block? b).map (readsVar · k)).getD false then ["live slotUse"] else []
    | "projectionCall" =>
      exactKeys "a projection call gap" ["kind", "n"] g
      let ns ← (← listAt g "n").mapM (nat "n")
      return if ns.any fun s => ((stmts.lookup s).getD []).any (isLive ·.block) then ["live projectionCall"] else []
    | kind => return [kind]
  return why.flatten.eraseDups

/-- One plan of the U module `U`, a plan with no gap `gapsWhy` names, each class taken from its N type. -/
def fnRec (P : Program) (keyOf : String → Option FuncId) (U : HModule) (p : Json) : R FnRec := do
  exactKeys "a plan" planKeys p
  let symbol ← p.getObjValAs? String "symbol"
  let some f := U.func? symbol | throw s!"no U function {symbol}"
  let gaps ← gapsWhy f p
  unless gaps.isEmpty do throw s!"gaps: {", ".intercalate gaps}"
  discard <| listAt p "elided"
  discard <| listAt p "coercions"
  let (o, body?) ← origin P keyOf (← p.getObjVal? "origin")
  return {
    symbol
    origin := o
    params := ← (← listAt p "params").mapM fun q => do
      exactKeys "a parameter" ["input", "class"] q
      let input ← inputSrc (← q.getObjVal? "input")
      let rc ← cls (← q.getObjVal? "class")
      let c ← match body?, input with
        | some (_, b), .param i => argClass P b i rc
        | some (_, b), .effect q => effectClass P b q rc
        | none, _ => known "a parameter of an entry function" rc
      return ⟨input, c⟩
    ret := ← match body? with
      | some (res, _) => do resolve P res (← cls (← p.getObjVal? "ret"))
      | none => do known "an entry function's result" (← cls (← p.getObjVal? "ret"))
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

/-- The plans of a lowering record (`version` 2, no spec-ir error) of the U module `U`, each with its symbol: its record,
    or why it is not read. -/
def planOf (P : Program) (keyOf : String → Option FuncId) (U : HModule) (text : String) :
    R (List (String × R FnRec)) := do
  let j ← Json.parse text
  exactKeys "a lowering record" ["version", "object", "specIrError", "bodies", "plans"] j
  let version ← natAt j "version"
  unless version == 2 do throw s!"lowering record version {version}, this reader reads 2"
  discard <| j.getObjValAs? String "object"
  unless j.getObjValD "specIrError" == .null do
    throw s!"the spec-ir export failed: {(j.getObjValD "specIrError").compress}"
  discard <| listAt j "bodies"
  (← listAt j "plans").mapM fun p => do return (← p.getObjValAs? String "symbol", fnRec P keyOf U p)

/-- The records of a lowering record of the U module `U` that read. -/
def recordsOf (P : Program) (keyOf : String → Option FuncId) (U : HModule) (text : String) : R (List FnRec) := do
  return (← planOf P keyOf U text).filterMap fun (_, r) => r.toOption

end Fe.Link2.Read

namespace Fe.Link2

open Lean Elab Command Fe.IR
open Fe.Sonatina.Stage3.Place.Select (moduleOfUnoptimized)

deriving instance Lean.ToExpr for Class, Fields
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

/-- `link2_plan name from "path" for P from "spec-ir" using lib on ir from "sidecar"`: the records of the lowering
    record at `path` (relative to the package root) that read, each as a constant `name.«symbol» : FnRec`, and
    `name : List FnRec`, in the file's order; each body's key is resolved to `P.fn.«key».id` or `lib.fn.«key».id`, as
    `fe_program P from "spec-ir" using lib` defines them.  The classes are taken from the types of the program the file
    `spec-ir` links to against `lib`'s file (`Program.link`, what `fe_program` defines `P` as), and the gaps are placed
    in the module `ir_unoptimized` of the file `sidecar` (`Select.moduleOfUnoptimized`, what `select_unoptimized`
    reads), both read again here: nothing is evaluated.  The spec-ir file must record the provenance `fe_program`
    recorded for `P` (`P.provenance`: the compiler, the sources, the settings, and the hashes of the code the compile
    made), and the module read must be the value of `ir`.  The reader is a hint all the same: the checker reads `P`
    and the module of `ir`. -/
syntax (name := link2Plan) "link2_plan " ident " from " str " for " ident " from " str " using " ident " on " ident
  " from " str : command

@[command_elab link2Plan] def elabLink2Plan : CommandElab := fun stx => do
  let `(link2_plan $id:ident from $path:str for $prog:ident from $progPath:str using $lib:ident on $ir:ident
      from $irPath:str) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ id.getId
  let progName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo prog
  let libName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo lib
  let irName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ir
  let env ← getEnv
  -- `lib`'s file, as `fe_program` reads it: where `fe_library` recorded it, with the text it recorded.
  let string := fun (field : Name) => do
    match env.find? (libName ++ field) with
    | some (.defnInfo { value := .lit (.strVal value), .. }) => pure value
    | _ => throwErrorAt lib "link2_plan: {libName} is no library loaded by `fe_library`"
  let libPath := (← Load.declaringRoot (libName ++ `file)) / (← string `file)
  let libText ← IO.FS.readFile libPath
  unless Load.textDigest libText == (← string `digest) do
    throwErrorAt lib "link2_plan: {libPath} is not the file {libName} was loaded from: it changed since"
  let progFull ← Load.resolvePath progPath
  let linked ← match Program.link libText (← IO.FS.readFile progFull) with
    | .ok linked => pure linked
    | .error e => throwErrorAt progPath "link2_plan: {progPath.getString} does not link against {libName}: {e}"
  -- The file is of the compile `P` is: the same provenance (compiler, sources, settings, and the hashes of the code
  -- the compile made) as `fe_program` recorded for `P`.
  let recorded ← match env.find? (progName ++ `provenance) with
    | some (.defnInfo d) => pure d.value
    | _ => throwErrorAt prog "link2_plan: {progName} is no program loaded by `fe_program`"
  let prov ← match Provenance.ofJson linked.provenance with
    | .ok prov => pure prov
    | .error e => throwErrorAt progPath "link2_plan: {progPath.getString}: no provenance: {e}"
  unless (← liftTermElabM (Load.provenanceExpr prov)) == recorded do
    throwErrorAt progPath "link2_plan: {progPath.getString} is not of the compile {progName} was loaded from"
  let P := linked.program
  -- The module: the sidecar's `ir_unoptimized` as `select_unoptimized` reads it, which must be the value of `ir`, found
  -- through the constants `ir` names in turn (`select_unoptimized` defines its name as the constant it compared with).
  let hov ← match moduleOfUnoptimized (← IO.FS.readFile (← Load.resolvePath irPath)) with
    | .ok hov => pure hov
    | .error e => throwErrorAt irPath "link2_plan: {irPath.getString}: {e}"
  let rec value (fuel : Nat) (n : Name) : Option Lean.Expr := do
    let .defnInfo d ← env.find? n | none
    match d.value, fuel with
    | .const m _, fuel + 1 => value fuel m
    | v, _ => some v
  unless value 8 irName == some (toExpr hov) do
    throwErrorAt irPath "link2_plan: the module of {irPath.getString} is not the value of {irName}"
  let idOf := fun (ns : Name) (key : String) =>
    match env.find? (ns ++ `fn ++ Name.mkSimple key ++ `id) with
    | some (.defnInfo d) => d.value.nat?
    | _ => none
  let keyOf := fun key => (idOf progName key).orElse fun _ => idOf libName key
  let full ← Load.resolvePath path
  let recs ← match Read.recordsOf P keyOf hov.module (← IO.FS.readFile full) with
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
