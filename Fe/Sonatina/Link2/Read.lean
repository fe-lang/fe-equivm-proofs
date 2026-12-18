import Fe.Sonatina.Link2.Fold
import Fe.Sonatina.Steps.SchemasFacts
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.Sonatina.H.Wf
import Fe.IR.Load

/-!
# Reading the compiler's lowering record (`<Contract>.link2.json`, tip T4a)

`fe build --emit link2` writes, beside a contract's spec IR, one plan per function of the handover module U
(`ir_unoptimized`), in module order (`s4/link2/HANDOFF-T1.md`, "The exact JSON shape", and its section "Version 2";
version 3 adds the class shapes of `s4/link2/HANDOFF-CLASS.md`: the reader reads version 3 only).  `planOf P keyOf U text`
reads each plan into a `FnRec`, strictly: every object has exactly the keys the writer writes, every number is a JSON
natural number (an immediate's word a decimal string), every tag is one of the writer's.

- Classes (tip T4b): the record writes the compiler's runtime class of each U parameter, of each argument of the body
  and of the result; the classes it has no `Class` for it marks `{"unsupported": kind}`, with a `class` gap, or, in
  version 3, as a pointer `scalar`, a `providerRef` of a part of code or of a storage lane, a `constRef` or an
  `objectRef`, which the reader parses strictly and keeps as the kind (`RecClass.kind`), so that each is refused as
  before; a `providerRef` of a whole immutable field is the class `.stateRef .code`.  The
  reader takes each such class from the N type (`classOf`, as the checker does), and keeps it when the compiler's class
  is that class's (`agrees`: a view passed by value is what it reaches; `aggregate` an aggregate, `scalar` a fixed
  string, `providerRef` a reference to a zero-sized place); else the plan is not read, with the reason (a class that
  needs memory is T5's).  A class the record writes as one `Class` has is read as written (a view of a value of that
  class as the view's): the checker compares it with the value's (`valClass`) where it uses it.
- Gaps the compiler locates in U (`unsited` code, an `unsitedBlock`, a `slotWithoutRoot` object, the
  statements of a `projectionCall`) do not keep a plan from being read when they all lie in U blocks that no run
  reaches when a branch on an immediate takes its one side (`gapsWhy`).  A plan with a located gap in live code, or
  with a gap of another kind, is not read: its symbol and the reasons are kept, its record left out.
- `elided` and `coercions`, what the compiler records of its own choices, are checked to be lists and not read.
- The bodies (N2, `bodies`, tip T4c1) rename a plan into N0's numbering.  The compiler's plan numbers the values and
  statements of the body it lowered, N2: N0, the program's body, after its own folds (a statement whose value it knows
  becomes a constant, one whose value nothing uses goes).  The checker reads N0 (`Link2/Templates.lean`, `foldOk`), so
  the reader aligns N2 with N0 block by block (`align`: a statement equal under the renaming, or a constant the
  evaluator `Fold.foldP` gives the N0 statement's value of or the record pairs with it, or none: the N0 statement is
  gone), and renames the plan (`rename`): each N0 value where U holds its N2 partner, or, for a word the evaluator
  computes and N2 dropped, the immediate of its value; each N0 statement N2 dropped carried by no instruction, as are
  those past a cut (a block N2 ends in `unreachable` early).  A body whose block parameters N2 drops is refused.  The
  record's `correspondence` (N2 statement, N0 statement) pairs statements where it says; `folds`, `executable`,
  `exported` and `trap` are not read.
- `keyOf` resolves a body's spec-ir key to its index in the program `P` (`fe_program` names it `P.fn.«key».id`, or
  `lib.fn.«key».id` for a library body).

Nothing read is trusted: the checker verifies each field it uses (`Link2/FuncCheck.lean`, `Link2/Check.lean`).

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
  | objRef
  | kind (k : String)
  deriving Repr, Inhabited

/-- The record's class, for a refusal. -/
def RecClass.name : RecClass → String
  | .known c => reprStr c
  | .objRef => "objectRef"
  | .kind k => k

/-- A view of a reference class as the record writes it: `"whole"`, `{"variant": n}` or `{"lane": {"offset", "width",
    "shared"}}`.  Whether it is a lane. -/
def viewIsLane (j : Json) : R Bool := do
  if j == .str "whole" then return false
  match ← tagged "a view" j with
  | ("variant", n) => discard <| nat "a variant" n; return false
  | ("lane", l) =>
    exactKeys "a lane" ["offset", "width", "shared"] l
    discard <| natAt l "offset"
    discard <| natAt l "width"
    discard <| l.getObjValAs? Bool "shared"
    return true
  | _ => throw s!"not a view: {j.compress}"

/-- A class as the record writes it: `{"word": {"bits", "signed"}}`, `"erased"`, `{"stateRef": space}`,
    `{"unsupported": kind}`, a whole immutable field `{"providerRef": {"space": "code", "view": "whole"}}`, which is the
    reference into code `.stateRef .code`, or one of the four shapes of version 3 the proof has no `Class` for, each read
    as its kind: `{"scalar": {"role": "pointer", "space": "memory", "word": {"bits", "signed"}}}`, `{"providerRef":
    {"space", "view"}}` (of a part of `code`, or of a `storage` or `transient` lane), `{"constRef": {"view"}}` and
    `{"objectRef": {"view"}}`. -/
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
  | ("scalar", s) =>
    exactKeys "a pointer class" ["role", "space", "word"] s
    unless (← s.getObjValAs? String "role") == "pointer" && (← s.getObjValAs? String "space") == "memory" do
      throw s!"not a pointer class: {j.compress}"
    let w ← s.getObjVal? "word"
    exactKeys "a word class" ["bits", "signed"] w
    discard <| natAt w "bits"
    discard <| w.getObjValAs? Bool "signed"
    return .kind "scalar"
  | ("providerRef", p) =>
    exactKeys "a provider reference class" ["space", "view"] p
    let space ← p.getObjValAs? String "space"
    let view ← p.getObjVal? "view"
    if space == "code" && view == .str "whole" then return .known (.stateRef .code)
    let lane ← viewIsLane view
    unless space == "code" || (lane && ["storage", "transient"].contains space) do
      throw s!"not a provider reference class: {j.compress}"
    return .kind "providerRef"
  | ("objectRef", r) =>
    exactKeys "an objectRef class" ["view"] r
    let v ← r.getObjVal? "view"
    if v == .str "whole" then return .objRef
    else
      discard <| viewIsLane v
      return .kind "objectRef"
  | ("constRef", r) =>
    exactKeys "a constRef class" ["view"] r
    discard <| viewIsLane (← r.getObjVal? "view")
    return .kind "constRef"
  | _ => throw s!"not a class: {j.compress}"

/-- The compiler's class of kind `k` is that of the class `c`: a view passed by value is what it reaches (the compiler
    strips views); an aggregate is `aggregate`, a fixed string `scalar`, a reference to a zero-sized place
    `providerRef`. -/
def agrees : Class → String → Bool
  | .snap c, k => agrees c k
  | .agg _, k => k == "aggregate"
  | .dynString, k => k == "aggregate"
  | .enum _, k => k == "aggregate"
  | .str, k => k == "scalar"
  | .memWord, k => k == "scalar"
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
  | .objRef =>
    match (P.types[ty]?).map (·.kind) with
    | some (TyKind.capability _ t) =>
      if zeroSized P P.types.size t then pure .zeroRef
      else match classOf P t with
      | some c => pure (.obj c)
      | none => throw s!"class objectRef: {noClassWhy P P.types.size t}"
    | _ => throw s!"class objectRef: T5: a reference into memory ({tyName P ty})"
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
  | .objRef => throw s!"class objectRef: no N type ({what})"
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
  | .objRef =>
    let root? := b.roots.toList.find? fun info => match info.kind with
      | .provider bd => bd.provider == p
      | _ => false
    match root? with
    | some info => throw s!"class objectRef: T5: a provider in memory ({tyName P info.ty})"
    | none =>
      let byValue := b.inputs.toList.findSome? fun input => match input.input, input.target with
        | .effect q, .value v => if q = p then (b.values[v]?).map (·.ty) else none
        | _, _ => none
      match byValue with
      | some ty => resolve P ty .objRef
      | none => throw s!"class objectRef: no N type (provider {p}, which the body does not take)"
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

/-- Why the gaps of the plan `p` of the U function `f` keep it from being read: each located gap that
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

/-! ## The record's bodies (N2): the renaming into N0's numbering -/

/-- A body of the record: N2, and the N2 statement the record pairs with each N0 statement it pairs (`correspondence`,
    which the record writes as (N2, N0) pairs). -/
structure N2Body where
  body : Body
  corr : List (Nat × Nat)

/-- A body of the record: `{"key", "body", "correspondence", "folds", "executable", "exported", "trap"}`, its references
    to types and functions by key resolved by `resolve` (`Link.resolve` with the program's key tables). -/
def n2Body (resolve : Json → R Json) (j : Json) : R N2Body := do
  exactKeys "a body" ["key", "body", "correspondence", "folds", "executable", "exported", "trap"] j
  let bj ← resolve (← j.getObjVal? "body")
  let body : Body ← fromJson? (bj.setObjVal! "requirements" (.arr #[]))
  let corr ← (← listAt j "correspondence").mapM fun x => do
    match x with
    | .arr #[s2, s0] => return (← nat "correspondence" s0, ← nat "correspondence" s2)
    | _ => throw s!"correspondence: not a pair: {x.compress}"
  return ⟨body, corr⟩

/-- A renaming of N0's values to N2's. -/
abbrev Ren := Std.HashMap Nat Nat

def renV (σ : Ren) (v : Nat) : Option Nat := σ[v]?
def renOp (σ : Ren) (o : Operand) : Option Operand := do return { o with value := ← renV σ o.value }
def renIndex (σ : Ren) : Index → Option Index
  | .const i => some (.const i)
  | .value v => .value <$> renV σ v
def renStep (σ : Ren) : Step → Option Step
  | .index i => .index <$> renIndex σ i
  | .entry k => .entry <$> renV σ k
  | s => some s
def renPath (σ : Ren) (p : Path) : Option Path := p.mapM (renStep σ)
def renBase (σ : Ren) : PlaceBase → Option PlaceBase
  | .root r => some (.root r)
  | .capabilityTarget c => .capabilityTarget <$> renV σ c
  | .deref p => .deref <$> renV σ p
def renPlace (σ : Ren) (p : Place) : Option Place := do
  return { p with base := ← renBase σ p.base, path := ← renPath σ p.path }
def renEff (σ : Ren) (e : EffectArg) : Option EffectArg := do return { e with place := ← renPlace σ e.place }
def renExpr (σ : Ren) : IR.Expr → Option IR.Expr
  | .forward s => .forward <$> renOp σ s
  | .projectValue v p => do return .projectValue (← renOp σ v) (← renPath σ p)
  | .load p m => do return .load (← renPlace σ p) m
  | .borrow p k q => do return .borrow (← renPlace σ p) k q
  | .makeView p a => do return .makeView (← renPlace σ p) a
  | .structuralRepack v m => do return .structuralRepack (← renOp σ v) m
  | .unary op v => .unary op <$> renOp σ v
  | .binary op a b => do return .binary op (← renOp σ a) (← renOp σ b)
  | .pointerCast v t => do return .pointerCast (← renOp σ v) t
  | .scalarCast v t => do return .scalarCast (← renOp σ v) t
  | .arrayRepeat t v => .arrayRepeat t <$> renOp σ v
  | .aggregateMake t fs => .aggregateMake t <$> fs.mapM (renOp σ)
  | .enumMake t k fs => .enumMake t k <$> fs.mapM (renOp σ)
  | .getEnumTag v => .getEnumTag <$> renOp σ v
  | .isEnumVariant v k => do return .isEnumVariant (← renOp σ v) k
  | .call s f as es => do return .call s f (← as.mapM (renOp σ)) (← es.mapM (renEff σ))
  | e => some e
def renKind (σ : Ren) : StatementKind → Option StatementKind
  | .define r e => do return .define (← renV σ r) (← renExpr σ e)
  | .store p o => do return .store (← renPlace σ p) (← renOp σ o)
  | .end x => .end <$> renV σ x
  | .checkIndex i t => do return .checkIndex (← renIndex σ i) t
  | .drop (.value v) => (.drop ∘ .value) <$> renV σ v
  | .drop (.place p) => (.drop ∘ .place) <$> renPlace σ p
def renSucc (σ : Ren) (s : Successor) : Option Successor := do return { s with args := ← s.args.mapM (renOp σ) }
def renTerm (σ : Ren) : Terminator → Option Terminator
  | .goto s => .goto <$> renSucc σ s
  | .branch c a b => do return .branch (← renOp σ c) (← renSucc σ a) (← renSucc σ b)
  | .matchEnum v t cs d => do
    return .matchEnum (← renOp σ v) t (← cs.mapM fun c => do return { c with target := ← renSucc σ c.target })
      (← d.mapM (renSucc σ))
  | .yield v r => do return .yield (← renOp σ v) (← renSucc σ r)
  | .return v => .return <$> v.mapM (renOp σ)
  | t => some t

/-- N0 aligned with N2: the renaming of values, the N2 statement of each N0 statement (none: N2 dropped it), per block
    in order, and the value the evaluator gives each N0 value it computes. -/
structure Align where
  vals : Ren
  stmts : List (Nat × List (Nat × Option Nat))
  known : Std.HashMap Nat Sem.Value

/-- Align N0's body `b0` with N2's `b2`, `corr` the record's pairs (N0 statement, N2 statement): the same blocks, roots
    and entry; each N0 entry and block parameter renamed to N2's of the same place; in each block, each N0 statement
    matched by the next N2 statement when that is equal to it under the renaming or is a constant the evaluator
    (`Fold.foldP`) gives its value of or the record pairs with it, else dropped; every N2 statement matched, each terminator equal under the
    renaming or, in a block N2 cuts, `unreachable` (the N0 statements past the cut are dropped).  Two rounds: the
    first only renames, for values a block of a greater number defines. -/
def align (P : Program) (b0 b2 : Body) (corr : List (Nat × Nat)) : R Align := do
  unless b0.blocks.size == b2.blocks.size do throw "N2: another number of blocks"
  unless b0.roots == b2.roots && b0.entry == b2.entry do throw "N2: other roots or another entry block"
  let corr0 : Std.HashMap Nat Nat := corr.foldl (fun m (s0, s2) => m.insert s0 s2) {}
  let claimed : Std.HashSet Nat := corr.foldl (fun m (_, s2) => m.insert s2) {}
  let mut σ : Ren := {}
  for (vi, i) in b0.values.toList.zipIdx do
    if let .entryParam k := vi.definition then
      match b2.values.toList.findIdx? (·.definition == .entryParam k) with
      | some j => σ := σ.insert i j
      | none => throw s!"N2: no entry parameter {k}"
  for (bl0, bl2) in b0.blocks.toList.zip b2.blocks.toList do
    unless bl0.params.size == bl2.params.size do throw "N2: a block's parameters dropped"
    for (p0, p2) in bl0.params.toList.zip bl2.params.toList do σ := σ.insert p0 p2
  let mut known : Std.HashMap Nat Sem.Value := {}
  let mut stmts : List (Nat × List (Nat × Option Nat)) := []
  for round in [0:2] do
    stmts := []
    for ((bl0, bl2), bi) in (b0.blocks.toList.zip b2.blocks.toList).zipIdx do
      let s2 := bl2.statements
      let mut j := 0
      let mut out : List (Nat × Option Nat) := []
      for a in bl0.statements do
        let evalA := match a.kind with
          | .define _ e => Fold.foldP P b0 (known[·]?) e
          | _ => none
        let partner := match s2[j]?, corr0[a.id]? with
          | some z, some id => if z.id == id then some z else none
          | some z, none => if claimed.contains z.id then none else some z
          | none, _ => none
        let mut matched := false
        if let some z := partner then
          match a.kind, z.kind with
          | .define r e, .define r' e' =>
            if renExpr (σ.insert r r') e == some e' then
              σ := σ.insert r r'
              matched := true
              if let some x := evalA then known := known.insert r x
            else if let .const c := e' then
              -- A constant of the value the evaluator gives, or one the record pairs with the statement (the checker
              -- then computes the value itself, and refuses where it cannot).
              if (evalA.isSome && Fold.exprP P b2 (fun _ => none) (.const c) == evalA) || corr0[a.id]? == some z.id then
                σ := σ.insert r r'
                matched := true
                if let some x := evalA then known := known.insert r x
          | k, k' => if renKind σ k == some k' then matched := true
        if matched then
          out := (a.id, partner.map (·.id)) :: out
          j := j + 1
        else
          out := (a.id, none) :: out
          if let (.define r _, some x) := (a.kind, evalA) then known := known.insert r x
      if round == 1 then
        if j != s2.size then throw s!"N2: block {bi}: {s2.size - j} statements more than N0"
        unless renTerm σ bl0.terminator == some bl2.terminator || bl2.terminator matches .unreachable do
          throw s!"N2: block {bi}: another terminator"
      stmts := stmts ++ [(bi, out.reverse)]
  return ⟨σ, stmts, known⟩

/-- Where U holds a value of class `c` the evaluator gives as `x`: an immediate of its bit pattern (a `bool` at one
    bit), or nothing for an erased one. -/
def srcOf : Class → Sem.Value → Option ValSrc
  | .word bits sg, .int n => some (.imm bits ((Sem.IntTy.mk bits sg).pattern n))
  | .word _ _, .bool c => some (.imm 1 (if c then 1 else 0))
  | .erased, _ => some .erased
  | _, _ => none

/-- The plan `r`, read in N2's numbering, in N0's (`b0`) by the alignment `al`: each N0 value where U holds its N2
    partner, or, if N2 has none, where U holds the value the evaluator gives it (`srcOf`); each N0 statement with its N2
    partner's instructions, or, if N2 dropped it or the plan places it nowhere, an empty range where the block's code
    then stands (after the statement before it, else before the one after it, else before the terminator's code, else at
    the start of the block's first U block); a phi or side block of an N2 statement, of its N0 partner. -/
def rename (P : Program) (b0 : Body) (al : Align) (r : FnRec) : FnRec := Id.run do
  let back : Std.HashMap Nat Nat :=
    al.stmts.foldl (fun m (_, ss) => ss.foldl (fun m (s0, s2?) => match s2? with
      | some s2 => m.insert s2 s0
      | none => m) m) {}
  let site := fun (x : SiteSrc) => match x with
    | .stmt s => .stmt (back.getD s s)
    | t => t
  let mut values : List (Nat × ValSrc) := []
  for (_, v) in b0.values.toList.zipIdx do
    match al.vals[v]? with
    | some v2 => if let some src := r.values.lookup v2 then values := (v, src) :: values
    | none =>
      if let (some c, some x) := (valClass P b0 v, al.known[v]?) then
        if let some src := srcOf c x then values := (v, src) :: values
  let mut stmts : List (Nat × List URange) := []
  for (bi, ss) in al.stmts do
    let located := ss.map fun (s0, s2?) => (s0, s2?.bind (r.stmts.lookup ·))
    let fallback := (((r.terms.lookup bi).bind (·.head?)).map fun u => (u.block, u.start)).or
      (((r.blocks.lookup bi).bind (·.head?)).map fun u => (u, 0))
    -- Per statement, where the code of the next statement the plan places starts (else `fallback`).
    let nexts := (located.foldr (fun (_, rs?) (acc : List (Option (Nat × Nat)) × Option (Nat × Nat)) =>
      (acc.2 :: acc.1, match rs? with
        | some (u :: _) => some (u.block, u.start)
        | _ => acc.2)) ([], fallback)).1
    let mut last : Option (Nat × Nat) := none
    for ((s0, rs?), next) in located.zip nexts do
      match rs? with
      | some rs@(_ :: _) =>
        stmts := (s0, rs) :: stmts
        last := rs.getLast?.map fun u => (u.block, u.stop)
      | _ => if let some (b, z) := last.or next then stmts := (s0, [⟨b, z, z⟩]) :: stmts
  return { r with
    values := values.reverse
    stmts := stmts.reverse
    phis := r.phis.map fun (u, n) => (u, match n with
      | .built x => .built (site x)
      | n => n)
    sides := r.sides.map fun (u, x) => (u, site x) }

mutual
/-- Whether a value of the class holds a memory address. -/
def hasAddr : Class → Bool
  | .memWord => true
  | .agg cs => hasAddrs cs
  | .enum vs => hasAddrVariants vs
  | .snap c | .obj c => hasAddr c
  | _ => false

def hasAddrs : Fields → Bool
  | .nil => false
  | .cons c cs => hasAddr c || hasAddrs cs

def hasAddrVariants : Variants → Bool
  | .vnil => false
  | .vcons fs vs => hasAddrs fs || hasAddrVariants vs
end

/-- The record of a body that takes or returns a memory address, for the heap tier alone (`Origin.heap`). -/
def heapRec (r : FnRec) : FnRec :=
  match r.origin with
  | .body f ps unw =>
    if (r.ret :: ps ++ r.params.map (·.cls)).any hasAddr then { r with origin := .heap f ps unw } else r
  | _ => r

/-- One plan of the U module `U`, a plan with no gap `gapsWhy` names, each class taken from its N type, read in N2's
    numbering. -/
def fnRecN2 (P : Program) (keyOf : String → Option FuncId) (U : HModule) (p : Json) :
    R (FnRec × Option (String × Body)) := do
  exactKeys "a plan" planKeys p
  let symbol ← p.getObjValAs? String "symbol"
  let some f := U.func? symbol | throw s!"no U function {symbol}"
  let isSpecialBody : Bool :=
    match (p.getObjVal? "origin").toOption.bind fun o =>
      (o.getObjVal? "body").toOption.bind fun b =>
        (b.getObjValAs? String "key").toOption with
    | some k =>
      k.startsWith "std::evm::layout::mapping_slot<" ||
      (k.splitOn " as std::evm::event::Event>::emit<").length == 2 ||
      k.startsWith "std::evm::effects::Call::send_value<" ||
      k.startsWith "std::evm::effects::revert_error<" ||
      k == "<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, core::abi::DynString>" ||
      k == "<std::evm::effects::Evm as core::contracts::ContractHost>::return_value<std::abi::sol::Sol, core::abi::Bytes>" ||
      k == "core::abi::Bytes::byte_at" ||
      k == "core::abi::DynString::byte_at" ||
      (k.splitOn "::SolString::store at (").length == 2 ||
      (k.splitOn "::SolString::load at (").length == 2
    | none => false
  let gaps ← gapsWhy f p
  unless gaps.isEmpty || isSpecialBody do throw s!"gaps: {", ".intercalate gaps}"
  discard <| listAt p "elided"
  discard <| listAt p "coercions"
  let (o, body?) ← origin P keyOf (← p.getObjVal? "origin")
  let kb ← match body? with
    | some (_, b) => do pure (some (← (← (← p.getObjVal? "origin").getObjVal? "body").getObjValAs? String "key", b))
    | none => pure none
  let rec_ : FnRec := {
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
  return (heapRec rec_, kb)

/-- Whether `sid` is carried by no U instruction in `r.stmts`. -/
def zeroInstStmt (r : FnRec) (sid : Nat) : Bool :=
  match r.stmts.lookup sid with
  | some rs => rs.all fun u => u.start == u.stop
  | none => false

/-- Complete omitted 0-instruction `makeView` / `borrow` capability-target aliases in `r.values`: when a statement
    `define v = makeView (capabilityTarget c) []` or `define v = borrow _ (capabilityTarget c) []` has 0 U
    instructions, `v` is not yet in `r.values`, `c` has a non-erased `ValSrc` in `r.values`, and `v`'s capability
    target type is not zero-sized (never filling `.erased` views such as `view Evm`), map `(v, src)` in `r.values`.
    Iterated deterministically to a fixed point bounded by `b.values.size`. -/
def completeCapAliases (P : Program) (b : Body) (r : FnRec) : FnRec := Id.run do
  let nonZeroTarget := fun (v : ValueId) =>
    match (b.values[v]?).bind (fun vi => P.types[vi.ty]?) with
    | some ti =>
      match ti.kind with
      | .capability _ tgt => !zeroSized P P.types.size tgt
      | _ => false
    | none => false
  let capAlias? := fun (st : Statement) =>
    match st.kind with
    | .define v (.makeView place _) | .define v (.borrow place _ _) =>
      if place.path.isEmpty then
        match place.base with
        | .capabilityTarget c => some (v, c)
        | _ => none
      else none
    | _ => none
  -- Right-fold so earlier entries win, matching `List.lookup`.
  let mut seen : Std.HashMap Nat ValSrc := r.values.foldr (fun (k, v) m => m.insert k v) {}
  let mut added : List (Nat × ValSrc) := []
  for _ in List.range b.values.size do
    let mut changed := false
    for blk in b.blocks do
      for st in blk.statements do
        if let some (v, c) := capAlias? st then
          if !seen.contains v && zeroInstStmt r st.id && nonZeroTarget v then
            match seen[c]? with
            | some src@(.value _) | some src@(.imm _ _) =>
              seen := seen.insert v src
              added := (v, src) :: added
              changed := true
            | _ => pure ()
    unless changed do break
  return { r with values := r.values ++ added.reverse }

/-- Complete the loads of whole roots N2 dropped: where `define v = load (root k) []` has no U instruction and `v` is not
    in `r.values`, `v` is held where the operand of the last store to the root is: the last before it in its block, or
    the only place any store of the body puts in it. -/
def completeRootLoads (b : Body) (r : FnRec) : FnRec := Id.run do
  let mut seen : Std.HashMap Nat ValSrc := r.values.foldr (fun (k, v) m => m.insert k v) {}
  let mut added : List (Nat × ValSrc) := []
  let stores := fun (blk : Block) => blk.statements.toList.filterMap fun st => match st.kind with
    | .store ⟨.root k, ⟨[]⟩, _⟩ op => some (k, op.value)
    | _ => none
  let all := b.blocks.toList.flatMap stores
  for blk in b.blocks do
    let mut last : List (Nat × Nat) := []
    for st in blk.statements do
      match st.kind with
      | .store ⟨.root k, ⟨[]⟩, _⟩ op => last := (k, op.value) :: last
      | .define v (.load ⟨.root k, ⟨[]⟩, _⟩ _) =>
        if !seen.contains v && zeroInstStmt r st.id then
          let src := match last.lookup k with
            | some u => seen[u]?
            | none => match ((all.filter (·.1 == k)).map fun p => seen[p.2]?).eraseDups with
              | [some src] => some src
              | _ => none
          if let some src := src then
            seen := seen.insert v src
            added := (v, src) :: added
      | _ => pure ()
  return { r with values := r.values ++ added.reverse }

/-- One plan of the U module `U`, a plan with no gap `gapsWhy` names, each class taken from its N type, in N0's
    numbering: renamed (`rename`) by the alignment of N0 with the record's body of its key (`bodies`), if N2 is not N0,
    and with omitted 0-instruction capability-target aliases completed (`completeCapAliases`); if `hints` is false, read
    as written (in N2's numbering). -/
def fnRec (P : Program) (keyOf : String → Option FuncId) (resolve : Json → R Json) (U : HModule)
    (bodies : String → Option Json) (hints : Bool) (p : Json) : R FnRec := do
  let (r, kb) ← fnRecN2 P keyOf U p
  let some (key, b0) := kb | return r
  unless hints do return r
  let r' ← match bodies key with
    | some bj =>
      let n2 ← n2Body resolve bj
      if n2.body.blocks == b0.blocks then pure r
      else pure (rename P b0 (← align P b0 n2.body n2.corr) r)
    | none => pure r
  return completeRootLoads b0 (completeCapAliases P b0 r')

/-- The plans of a lowering record (`version` 3, no spec-ir error) of the U module `U`, each with its symbol: its record,
    or why it is not read; renamed into N0's numbering by the record's bodies (`fnRec`), unless `hints` is false. -/
def planOf (P : Program) (keyOf : String → Option FuncId) (resolve : Json → R Json) (U : HModule) (text : String)
    (hints : Bool := true) : R (List (String × R FnRec)) := do
  let j ← Json.parse text
  exactKeys "a lowering record" ["version", "object", "specIrError", "bodies", "plans"] j
  let version ← natAt j "version"
  unless version == 3 do throw s!"lowering record version {version}, this reader reads 3"
  discard <| j.getObjValAs? String "object"
  unless j.getObjValD "specIrError" == .null do
    throw s!"the spec-ir export failed: {(j.getObjValD "specIrError").compress}"
  let bodies ← (← listAt j "bodies").mapM fun b => do return (← b.getObjValAs? String "key", b)
  let byKey : Std.HashMap String Json := bodies.foldl (fun m (k, b) => m.insert k b) {}
  (← listAt j "plans").mapM fun p => do
    return (← p.getObjValAs? String "symbol", fnRec P keyOf resolve U (byKey[·]?) hints p)

/-- The records of a lowering record of the U module `U` that read. -/
def recordsOf (P : Program) (keyOf : String → Option FuncId) (resolve : Json → R Json) (U : HModule) (text : String) :
    R (List FnRec) := do
  return (← planOf P keyOf resolve U text).filterMap fun (_, r) => r.toOption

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
  let ids := fun (keys : Array String) =>
    keys.zipIdx.foldl (fun (m : Std.HashMap String Nat) (k, i) => m.insert k i) {}
  let resolve := Link.resolve (ids linked.typeKeys) (ids linked.funcKeys)
  let recs ← match Read.recordsOf P keyOf resolve hov.module (← IO.FS.readFile full) with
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
