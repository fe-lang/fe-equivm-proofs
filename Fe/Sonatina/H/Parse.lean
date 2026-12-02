import Fe.Sonatina.H.Syntax
import Fe.Sonatina.Parse

/-!
# Reading the handover dialect

`parseModule` reads a section's `source_ir` in the text form Sonatina's `ModuleWriter` prints,
with the machine IR's reader (`Fe/Sonatina/Parse.lean`) for every line that reader knows and
the instructions of `H/Syntax.lean` it does not.  An instruction outside both is an error.
Global declarations (constant data, which `sym_addr $g` locates in the code by the section's
symbol table) are read in full, the type and the initializer, checked to be of its type, and kept
in `HModule.globals`; H's semantics does not read them (`Sidecar.embedsGlobals` ties them to the
code).  Enum type declarations (lowered before this dialect) are read for their form and names, as
the machine IR's reader reads them, and kept in no other way.  A `declare` is an error.  The header
is the machine IR's (`Fe.Sonatina.Parse.header`): the `target` line, if there is one, is the
corpus's, and the fixed memory limit is kept (`HModule.fixedLimit`).  A function, type or global
named twice is an error, and so are a block twice in a function and, in a section's text, a struct
field of a type the text does not declare, a function that names an enum, a struct that holds one,
or a name that is not a struct of the text, the type of a global that names an enum, a struct that
holds one or a name that is not a struct of the text, and an enum variant's payload that names a
type the text does not declare (`Fe.Sonatina.Parse.checkStructUses`).  Statements, immediates,
numbers, names and an enum's variants are read as the machine IR's reader reads them.

Each `gep` is given the type its base operand is declared with, from the function's parameters,
phis and statement results; each `obj.proj`, `obj.index`, `obj.load` and `obj.store` the type its
object operand points to (an operand not declared `objref<T>` is an error).  The handover readers
then read every `objref<T>` as `*T` (`eraseObj`): H has no type of its own for an object reference.

`objectOfSidecar` reads the handover object of a sidecar's JSON: each section's `source_ir`, its
entry function from the object declarations, and its symbol table.  The machine IR's reader
keeps a section's IR only where it is in its own subset (`Lowering.source`), which `source_ir`
never is (it has `gep`), so this reader reads the JSON itself.
-/

namespace Fe.Sonatina.H.Parse

open Lean Fe.Sonatina Fe.Sonatina.Parse

/-- A field of `agg.make`: an operand, or `zero.T` of a struct or array type, as Sonatina's writer
    prints a zero aggregate.  `zero.` of any other type (a scalar, a pointer, `unit`) is an
    error, and so is `zero.` anywhere but here (`parseOperand` reads no such word). -/
def parseAggArg (w : String) : P AggArg := do
  if let some t := w.dropPrefix? "zero." then
    let ty ← parseTy t.toString
    unless ty matches .struct _ | .array _ _ do
      throw s!"zero. of a type that is not a struct or an array: {w}"
    return .zero ty
  return .op (← parseOperand w)

/-- An instruction from its name and the words after it: one of this dialect's own, else the
    machine IR reader's.  A `gep`'s base type is filled in later (`annotate`).  An
    `extract_value` with an immediate index is `HInst.extractConst`; one with a value index stays
    the machine IR's. -/
def parseInst (name : String) (args : List String) : P HInst := do
  match name, args with
  | "agg.make", ty :: fields => return .aggMake (← parseTy ty) (← fields.mapM parseAggArg)
  | "extract_value", [agg, idx] =>
    match ← parseOperand idx with
    | .imm _ k => return .extractConst (← parseOperand agg) k
    | i => return .base (.extractValue (← parseOperand agg) i)
  | "gep", base :: idxs@(_ :: _) =>
    return .gep .unit (← parseOperand base) (← operands idxs)
  | "evm_mload_bytes", [a, l] => return .mloadBytes (← parseOperand a) (← parseOperand l)
  | "trunc_nuw", [a, ty] => return .truncNuw (← parseOperand a) (← parseTy ty)
  | "evm_udivo", [a, b] => return .divOvf .udivo (← parseOperand a) (← parseOperand b)
  | "evm_sdivo", [a, b] => return .divOvf .sdivo (← parseOperand a) (← parseOperand b)
  | "bswap", [a] => return .bswap (← parseOperand a)
  | "obj.alloc", [ty] => return .objAlloc (← parseTy ty)
  | "obj.proj", base :: idxs@(_ :: _) =>
    return .objProj .unit (← parseOperand base) (← operands idxs)
  | "obj.index", [base, idx] => return .objIndex .unit (← parseOperand base) (← parseOperand idx)
  | "obj.load", [o] => return .objLoad .unit (← parseOperand o)
  | "obj.store", [o, v] => return .objStore .unit (← parseOperand o) (← parseOperand v)
  | _, _ => return .base (← Fe.Sonatina.Parse.parseInst name args)

/-- A terminator from its name and the words after it, or `none` if the name is not one. -/
def parseTerm? (name : String) (args : List String) : P (Option HTerm) := do
  match name, args with
  | "evm_return_code", [o, l] => return some (.returnCode (← parseOperand o) (← parseOperand l))
  | "evm_revert_word", [s, w] => return some (.revertWord (← parseOperand s) (← parseOperand w))
  | _, _ => return (← Fe.Sonatina.Parse.parseTerm? name args).map .base

/-- A block in the making: its phis and statements so far, last first. -/
structure OpenBlock where
  id : Nat
  phis : List Phi := []
  body : List HStmt := []

/-- Add a statement line to the block; a terminator closes it. -/
def statement (b : OpenBlock) (line : String) : P (OpenBlock ⊕ HBlock) := do
  let (dsts, rest) ← splitStatement line
  let name :: args := rest | throw s!"empty statement: {line}"
  if name == "phi" then
    let [(dst, ty)] := dsts | throw s!"phi defines one value: {line}"
    unless b.body.isEmpty do throw s!"phi after a statement: {line}"
    return .inl { b with phis := ⟨dst, ty, ← pairs args⟩ :: b.phis }
  if dsts.isEmpty then
    if let some term ← parseTerm? name args then
      return .inr ⟨b.id, b.phis.reverse, b.body.reverse, term⟩
  return .inl { b with body := ⟨dsts, ← parseInst name args⟩ :: b.body }

/-- The declared type of each value of the function: parameters, phis, statement results. -/
def declTypes (params : List (Nat × Ty)) (blocks : List HBlock) : List (Nat × Ty) :=
  params ++ blocks.flatMap fun b =>
    b.phis.map (fun p => (p.dst, p.ty)) ++ b.body.flatMap (·.dsts)

/-- The type an object operand points to: the `T` of its declared type `objref<T>`.  The text names
    the operand by its value only, and an operand that is not declared as an object reference is not
    what Sonatina's verifier admits. -/
def objPointee (decls : List (Nat × Ty)) (name : String) : Operand → P Ty
  | .var id => match decls.lookup id with
    | some (.objRef t) => pure t
    | some _ => throw s!"{name} of v{id}, which is not declared as an object reference"
    | none => throw s!"{name} of the undeclared value v{id}"
  | .imm bits n => throw s!"{name} of the immediate {n}.i{bits}"

/-- Give each `gep` the type its base is declared with; an immediate base has its integer
    type, which no `gep` accepts.  Each `obj.proj`, `obj.index`, `obj.load` and `obj.store` is given
    the type its object operand points to (`objPointee`). -/
def annotate (params : List (Nat × Ty)) (blocks : List HBlock) : P (List HBlock) := do
  let decls := declTypes params blocks
  blocks.mapM fun b => do
    let body ← b.body.mapM fun s => match s.inst with
      | .objProj _ base idxs => do
        return { s with inst := .objProj (← objPointee decls "obj.proj" base) base idxs }
      | .objIndex _ base idx => do
        return { s with inst := .objIndex (← objPointee decls "obj.index" base) base idx }
      | .objLoad _ o => do
        return { s with inst := .objLoad (← objPointee decls "obj.load" o) o }
      | .objStore _ o val => do
        return { s with inst := .objStore (← objPointee decls "obj.store" o) o val }
      | .gep _ base idxs => do
        let ty ← match base with
          | .var id => match decls.lookup id with
            | some ty => pure ty
            | none => throw s!"gep of the undeclared value v{id}"
          | .imm bits _ => pure (.int bits)
        return { s with inst := .gep ty base idxs }
      | _ => pure s
    return { b with body }

/-- `objref<T>` as `*T`.  H has no type of its own for an object reference: a `Val.ptr` into an
    object block stands at pointer types (§3.2), and `ObjectLowerToMemory` lowers `objref<T>` to
    `*T`.  So the handover readers (`parseHandoverModule`, `parseHandoverSnapshot`) read the type as
    the pointer type wherever it can occur, after `annotate` has used it to find what an object
    operand points to; the semantics (`Val.fitsIn`, `Ty.hType`, `Val.zeroOf`, `State.loadTy`) is then
    that of pointers and needs no `objref` case.  The other readers (`source_ir`, snapshots of the
    steps after S4d) keep the types as written: their struct tables still name `objref` fields. -/
def eraseObj : Ty → Ty
  | .objRef t => .ptr (eraseObj t)
  | .ptr t => .ptr (eraseObj t)
  | .array t n => .array (eraseObj t) n
  | t => t

/-- The instruction with `eraseObj` applied to each type it names. -/
def eraseInst : HInst → HInst
  | .base (.sat op a b t) => .base (.sat op a b (eraseObj t))
  | .base (.cast op a t) => .base (.cast op a (eraseObj t))
  | .base (.mload a t) => .base (.mload a (eraseObj t))
  | .base (.mstore a v t) => .base (.mstore a v (eraseObj t))
  | .base (.alloca t) => .base (.alloca (eraseObj t))
  | .gep t b is => .gep (eraseObj t) b is
  | .truncNuw a t => .truncNuw a (eraseObj t)
  | .aggMake t args => .aggMake (eraseObj t) (args.map fun
      | .zero z => .zero (eraseObj z)
      | a => a)
  | .objAlloc t => .objAlloc (eraseObj t)
  | .objProj t b is => .objProj (eraseObj t) b is
  | .objIndex t b i => .objIndex (eraseObj t) b i
  | .objLoad t o => .objLoad (eraseObj t) o
  | .objStore t o v => .objStore (eraseObj t) o v
  | i => i

/-- The module with `eraseObj` applied to every type of its structs and functions. -/
def eraseModule (m : HModule) : HModule :=
  { m with
    structs := m.structs.map fun (n, fs) => (n, fs.map eraseObj)
    funcs := m.funcs.map fun f =>
      { f with
        params := f.params.map fun (x, t) => (x, eraseObj t)
        rets := f.rets.map eraseObj
        blocks := f.blocks.map fun b =>
          { b with
            phis := b.phis.map fun p => { p with ty := eraseObj p.ty }
            body := b.body.map fun s => ⟨s.dsts.map fun (x, t) => (x, eraseObj t), eraseInst s.inst⟩ } } }

/-- A module and what it names from the lines of a section's `source_ir`, with the fixed memory
    limit its header declares (`Fe.Sonatina.Parse.header`).  Enums are read for their form and
    kept in no other way; globals are kept (`HModule.globals`); see `Fe.Sonatina.Parse.parseDecls`,
    whose rules for a name twice (here also a block of a function) and for a `snapshot` this
    reader keeps. -/
def parseDecls (lines : List String) (snapshot := false) (objects := false) :
    P (HModule × Names) := do
  let (fixedLimit, lines) ← if snapshot then pure (none, lines) else Fe.Sonatina.Parse.header lines
  let mut structs : List (String × List Ty) := []
  let mut funcs : List HFunc := []
  let mut globals : List (String × Ty × GInit) := []
  let mut types : List String := []
  let mut enums : List String := []
  let mut used : List String := []
  let mut payloads : List String := []
  let mut func : Option (String × List (Nat × Ty) × List Ty × List HBlock) := none
  let mut block : Option OpenBlock := none
  let mut openEnum : Option (String × List String) := none
  for line in lines do
    if let some (ename, variants) := openEnum then
      if line == "};" then
        if variants.isEmpty then throw s!"enum {ename} has no variant"
        distinctNames s!"enum {ename}" variants "a variant"
        openEnum := none
      else
        let (variant, names) ← enumVariant line
        payloads := payloads ++ names
        openEnum := some (ename, variant :: variants)
    else if let some (name, params, rets, blocks) := func then
      used := used ++ typeNames line
      if line == "}" then
        if block.isSome then throw s!"block of {name} has no terminator"
        distinctNames s!"function {name}" (blocks.map fun b => toString b.id) "a block"
        funcs := ⟨name, params, rets, ← annotate params blocks.reverse⟩ :: funcs
        func := none
      else if line.endsWith ":" then
        if block.isSome then throw s!"block of {name} has no terminator"
        block := some { id := ← blockId (line.dropEnd 1).toString }
      else
        let some b := block | throw s!"statement outside a block: {line}"
        match ← statement b line with
        | .inl b => block := some b
        | .inr done =>
          func := some (name, params, rets, done :: blocks)
          block := none
    else if snapshot && !line.startsWith "func " then
      throw s!"a snapshot declares functions only: {line}"
    else if line.startsWith "target" then
      throw s!"a target line that is not the module's first: {line}"
    else if line.startsWith "declare" then
      throw s!"declare is not supported: {line}"
    else if line.startsWith "global " then
      globals := (← parseGlobal line) :: globals
    else if line.startsWith "type " && (line.splitOn "= enum {").length == 2 then
      let name ← enumName line
      types := name :: types
      enums := name :: enums
      openEnum := some (name, [])
    else if line.startsWith "type " then
      let (name, fields) ← structDecl line
      structs := (name, fields) :: structs
      types := name :: types
    else if line.startsWith "func " then
      let (name, params, rets) ← funcHeader line
      used := used ++ typeNames line
      func := some (name, params, rets, [])
    else throw s!"unsupported declaration: {line}"
  if openEnum.isSome then throw "unterminated enum"
  if func.isSome then throw "unterminated function"
  distinctNames "functions" (funcs.map (·.name))
  distinctNames "types" types "a type"
  distinctNames "globals" (globals.map (·.1)) "a global"
  checkGlobals structs globals
  let kept := globals.reverse.map fun (name, ty, init) => ⟨name, ty, init⟩
  let m : HModule := ⟨structs.reverse, funcs.reverse, fixedLimit, kept⟩
  return (if objects then eraseModule m else m,
    ⟨globals.map (·.1), enums, used, globals.flatMap (structNames ·.2.1), payloads⟩)

/-- A module from the lines of a section's `source_ir`. -/
def parseLines (lines : List String) : P HModule := (·.1) <$> parseDecls lines

/-- A module from the text of a section's `source_ir`. -/
def parseModule (text : String) : P HModule := parseLines (Fe.Sonatina.Parse.lines text)

/-- The module of the text of a snapshot, one function: functions only
    (`Fe.Sonatina.Parse.parseSnapshot`). -/
def parseSnapshot (text : String) : P HModule := do
  let (m, _) ← parseDecls (Fe.Sonatina.Parse.lines text) (snapshot := true)
  return m

/-- A module from the text of the handover IR (the module Fe hands over, before any Sonatina step),
    its functions, struct types and globals, with each `objref<T>` read as `*T` (`eraseObj`).  Not
    the `object` declarations (`objectOfSidecar` reads them from `ir` separately). -/
def parseHandoverModule (text : String) : P HModule :=
  (·.1) <$> parseDecls (Fe.Sonatina.Parse.lines text) (objects := true)

/-- The module of the text of a snapshot of the handover IR (one function), as `parseSnapshot`
    reads it, with each `objref<T>` read as `*T` (`eraseObj`). -/
def parseHandoverSnapshot (text : String) : P HModule := do
  let (m, _) ← parseDecls (Fe.Sonatina.Parse.lines text) (snapshot := true) (objects := true)
  return m

/-- A section's module from the text of its `source_ir`: the text starts with its target line
    (`Fe.Sonatina.Parse.hasTarget`), its types are its own (`Fe.Sonatina.Parse.checkStructUses`),
    and each `$name` that a `sym_addr` or `sym_size` names is a global it declares, which the text
    of one function, a snapshot's, cannot be asked (`parseSnapshot`). -/
def parseSectionModule (text : String) : P HModule := do
  unless hasTarget text do throw "the text does not start with a target line"
  let (m, names) ← parseDecls (Fe.Sonatina.Parse.lines text)
  checkStructUses names m.structs
  for f in m.funcs do
    for b in f.blocks do
      for s in b.body do
        match s.inst with
        | .base (.symAddr n) | .base (.symSize n) =>
          if n.startsWith "$" && !names.globals.contains n then
            throw s!"{f.name}: {n} is not a global of the module"
        | _ => pure ()
  return m

/-- The handover object of a sidecar, from the JSON `fe build --emit sidecar` writes: for each
    of `init` and `runtime`, its `source_ir`, its entry from the object declarations of `ir`,
    and its symbols.  No object, section of an object, section of the sidecar or symbol of a
    section is named twice (each is found by its name), and the sidecar, its sections, their
    symbols and the lowerings it reads have no keys but the writer's (`sidecarSections`,
    `symbolKeys`, `loweringKeys`). -/
def objectOfSidecar (text : String) : P Object := do
  let json ← Json.parse text
  let (version, sections) ← sidecarSections json
  let objectName ← json.getObjValAs? String "object"
  let (objectLines, _) := splitObjects (Fe.Sonatina.Parse.lines (← json.getObjValAs? String "ir"))
  let (_, objects) ← Fe.Sonatina.Parse.parseLines objectLines
  let some obj := objects.find? (·.name == objectName) | throw s!"no object {objectName}"
  let sectionOf (name : String) : P HSection := do
    let some sec := obj.sections.find? (·.name == name) | throw s!"no section {name}"
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let symbols ← parseSymbols s
    let lowering ← s.getObjVal? "lowering"
    Steps.Schemas.exactKeys "lowering" (loweringKeys version) lowering
    let module ← (parseSectionModule (← lowering.getObjValAs? String "source_ir")).mapError
      (s!"{name}: " ++ ·)
    return ⟨module, sec.entry, symbols⟩
  return ⟨← sectionOf "init", ← sectionOf "runtime"⟩

end Fe.Sonatina.H.Parse
