import Fe.Sonatina.H.Syntax
import Fe.Sonatina.H.Value
import Fe.Sonatina.H.Memory
import Fe.Sonatina.Parse

/-!
# Reading the handover dialect

`parseModule` reads a section's `source_ir` in the text form Sonatina's `ModuleWriter` prints,
with the machine IR's reader (`Fe/Sonatina/Parse.lean`) for every line that reader knows and
the instructions of `H/Syntax.lean` it does not.  An instruction outside both is an error.
Global declarations (constant data, which `sym_addr $g` locates in the code by the section's
symbol table) are read in full, the type and the initializer, checked to be of its type, and kept
in `HModule.globals`; H's semantics reads them only through `const.ref` and `const.load`
(`Sidecar.embedsGlobals` ties them to the code).  Enum type declarations (lowered before this dialect) are read for their form and names, as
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
object operand points to (an operand not declared `objref<T>` is an error).  `objref<T>` is read as
`Ty.objRef T` everywhere, by every reader: one text has one meaning.

`objectOfSidecar` reads the handover object of a sidecar's JSON: each section's `source_ir`, its
entry function from the object declarations, and its symbol table.  The machine IR's reader
keeps a section's IR only where it is in its own subset (`Lowering.source`), which `source_ir`
never is (it has `gep`), so this reader reads the JSON itself.
-/

namespace Fe.Sonatina.H.Parse

open Lean Fe.Sonatina Fe.Sonatina.Parse

/-- The enum tag types and immediates of a line, made integers: `enumtag(@E)` is `iW`, `W` the bits
    of `E`'s tags (`bitsOf`), as it is after Sonatina's `EnumTagLower`; the immediate `0.enumtag(@E)`
    is `0.iW`.  Also the tags `(E, N)` the line has as immediates, for the check of a `br_table`.
    The parentheses of the type would be tokens of their own to the machine IR's reader. -/
def normTags (bitsOf : String → Option Nat) (line : String) : P (String × List (String × Nat)) := do
  match line.splitOn "enumtag(@" with
  | [] => pure (line, [])
  | first :: rest =>
    let mut out := first
    let mut found : List (String × Nat) := []
    for piece in rest do
      let name := (piece.takeWhile fun c => c.isAlphanum || c == '_').toString
      let some tail := (piece.drop name.length).dropPrefix? ")"
        | throw s!"bad enum tag type in {line}"
      let some bits := bitsOf name | throw s!"the enum {name} is not declared: {line}"
      -- An immediate has digits before the `.` that no `v` precedes; a type is `v<id>.` or follows
      -- a space.
      let (digits, before) := match out.toList.reverse with
        | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
        | _ => ([], [])
      if !digits.isEmpty && before.head? != some 'v' then
        let some n := (String.ofList digits.reverse).toNat? | throw s!"bad enum tag in {line}"
        found := found ++ [(name, n)]
      out := out ++ s!"i{bits}" ++ tail.toString
    return (out, found)

/-- The names of the enums a text declares. -/
def enumNamesOf (lines : List String) : List String :=
  lines.filterMap fun l =>
    if l.startsWith "type " && (l.splitOn "= enum {").length == 2 then (enumName l).toOption else none

/-- `@E` of an enum `E` (`names`) is `enum.E`, the form `parseTy` reads as `Ty.enum E`: the type of
    an enum is its name in the text, which only the declarations tell from a struct's. -/
def normEnumNames (names : List String) (line : String) : String :=
  match line.splitOn "@" with
  | [] => line
  | first :: rest => rest.foldl (init := first) fun acc piece =>
    let name := (piece.takeWhile fun c => c.isAlphanum || c == '_').toString
    -- (A name that goes on with another character, `@e-1`, is not the enum's: the reader says so.)
    let ends := match (piece.drop name.length).toString.toList.head? with
      | some c => c == ',' || c == ')' || c == ';' || c == '}' || c == ']' || c == '>' || c == ' '
      | none => true
    if names.contains name && ends && !acc.endsWith "enumtag(" then acc ++ "enum." ++ piece
    else acc ++ "@" ++ piece

/-- The payload types of an enum variant `#name,` or `#name(T, …),`: its name and its fields. -/
def enumVariantTys (line : String) : P (String × List Ty) := do
  let some body := (line.dropPrefix? "#").bind (·.toString.dropSuffix? ",")
    | throw s!"bad enum variant: {line}"
  let body := body.toString
  let name := (body.takeWhile (· != '(')).toString
  unless isIdent name do throw s!"bad enum variant: {line}"
  let payload := (body.dropWhile (· != '(')).toString
  if payload.isEmpty then return (name, [])
  let some inner := (payload.dropPrefix? "(").bind (·.toString.dropSuffix? ")")
    | throw s!"bad enum variant: {line}"
  -- The commas of the payload at depth 0 separate its fields.
  let (fields, last, _) := inner.toString.toList.foldl (init := (([] : List String), "", 0)) fun
    (fields, cur, depth) c =>
      if c == ',' && depth == 0 then (fields ++ [cur], "", depth)
      else (fields, cur.push c, if c == '(' || c == '<' || c == '[' then depth + 1
        else if c == ')' || c == '>' || c == ']' then depth - 1 else depth)
  return (name, ← (fields ++ [last]).mapM fun t => parseTy t.trimAscii.toString)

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

/-- The name of a variant in the text: `#name`. -/
def variantTok (w : String) : P String := do
  let some n := w.dropPrefix? "#" | throw s!"bad enum variant: {w}"
  unless isIdent n.toString do throw s!"bad enum variant: {w}"
  return n.toString

/-- A variant named without its enum (`enum.extract v #some k`) is read to its place among the
    names of the variants of all the enums (`allVariantNames`) until `annotate` gives the enum of
    its operand and makes it the variant's index there. -/
def variantId (structs : List (String × List Ty)) (w : String) : P Nat := do
  let n ← variantTok w
  let some i := (allVariantNames structs).idxOf? n | throw s!"no enum has the variant {w}"
  return i

/-- An instruction from its name and the words after it: one of this dialect's own, else the
    machine IR reader's.  A `gep`'s base type is filled in later (`annotate`).  An
    `extract_value` with an immediate index is `HInst.extractConst`; one with a value index stays
    the machine IR's. -/
def parseInst (structs : List (String × List Ty)) (name : String) (args : List String) : P HInst := do
  match name, args with
  | "agg.make", ty :: fields => return .aggMake (← parseTy ty) (← fields.mapM parseAggArg)
  | "enum.make", ty :: v :: fields =>
    let .enum e ← parseTy ty | throw s!"enum.make of {ty}, which is no enum"
    let some i := enumVariantIndex structs e (← variantTok v)
      | throw s!"enum.make: the enum {e} has no variant {v}"
    return .enumMake e i (← fields.mapM parseAggArg)
  | "enum.tag", [a] => return .enumTag (← parseOperand a)
  | "enum.get_tag", [o] => return .enumGetTag "" (← parseOperand o)
  | "enum.assert_variant_ref", [o, v] =>
    return .enumAssertVariantRef "" (← parseOperand o) (← variantId structs v)
  | "enum.proj", [o, v, k] =>
    match ← parseOperand k with
    | .imm _ k => return .enumProj "" (← parseOperand o) (← variantId structs v) k
    | _ => throw s!"enum.proj with an index that is no immediate: {k}"
  | "enum.is_variant", [a, v] => return .enumIsVariant (← parseOperand a) (← variantId structs v)
  | "enum.assert_variant", [a, v] =>
    return .enumAssertVariant (← parseOperand a) (← variantId structs v)
  | "enum.extract", [a, v, k] =>
    match ← parseOperand k with
    | .imm _ k => return .enumExtract (← parseOperand a) (← variantId structs v) k
    | _ => throw s!"enum.extract with an index that is no immediate: {k}"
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
  | "obj.materialize.stack", [o] => return .objMaterializeStack .unit (← parseOperand o)
  | "const.ref", [g] => do
    let _ ← Fe.Sonatina.Parse.sigilName "$" g
    return .constRef .unit g
  | "const.proj", base :: idxs@(_ :: _) =>
    return .constProj .unit (← parseOperand base) (← operands idxs)
  | "const.index", [base, idx] =>
    return .constIndex .unit (← parseOperand base) (← parseOperand idx)
  | "const.load", [r] => return .constLoad .unit (← parseOperand r)
  | _, _ => return .base (← Fe.Sonatina.Parse.parseInst name args)

/-- A terminator from its name and the words after it, or `none` if the name is not one. -/
def parseTerm? (name : String) (args : List String) : P (Option HTerm) := do
  match name, args with
  | "evm_return_code", [o, l] => return some (.returnCode (← parseOperand o) (← parseOperand l))
  | "evm_revert_word", [s, w] => return some (.revertWord (← parseOperand s) (← parseOperand w))
  | "evm_return_word", [w] => return some (.returnWord (← parseOperand w))
  | "evm_revert_bare_word", [w] => return some (.revertBareWord (← parseOperand w))
  | _, _ => return (← Fe.Sonatina.Parse.parseTerm? name args).map .base

/-- A block in the making: its phis and statements so far, last first. -/
structure OpenBlock where
  id : Nat
  phis : List Phi := []
  body : List HStmt := []

/-- Add a statement line to the block; a terminator closes it. -/
def statement (structs : List (String × List Ty)) (b : OpenBlock) (line : String) :
    P (OpenBlock ⊕ HBlock) := do
  let (dsts, rest) ← splitStatement line
  let name :: args := rest | throw s!"empty statement: {line}"
  if name == "phi" then
    let [(dst, ty)] := dsts | throw s!"phi defines one value: {line}"
    unless b.body.isEmpty do throw s!"phi after a statement: {line}"
    return .inl { b with phis := ⟨dst, ty, ← pairs args⟩ :: b.phis }
  if dsts.isEmpty then
    if let some term ← parseTerm? name args then
      return .inr ⟨b.id, b.phis.reverse, b.body.reverse, term⟩
  return .inl { b with body := ⟨dsts, ← parseInst structs name args⟩ :: b.body }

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

/-- The type a constant reference operand points to: the `T` of its declared type `constref<T>`
    (the twin of `objPointee`). -/
def constPointee (decls : List (Nat × Ty)) (name : String) : Operand → P Ty
  | .var id => match decls.lookup id with
    | some (.constRef t) => pure t
    | some _ => throw s!"{name} of v{id}, which is not declared as a constant reference"
    | none => throw s!"{name} of the undeclared value v{id}"
  | .imm bits n => throw s!"{name} of the immediate {n}.i{bits}"

/-- Give each `gep` the type its base is declared with; an immediate base has its integer
    type, which no `gep` accepts.  Each `obj.proj`, `obj.index`, `obj.load` and `obj.store` is given
    the type its object operand points to (`objPointee`), and each `const.ref` the type of the
    `constref<T>` it defines, each `const.proj`, `const.index` and `const.load` the type its
    reference operand points to (`constPointee`). -/
def annotate (structs : List (String × List Ty)) (params : List (Nat × Ty)) (blocks : List HBlock) :
    P (List HBlock) := do
  let decls := declTypes params blocks
  -- The index, among the variants of the enum `e`, of the variant read to `g`.
  let variantIn (what : String) (e : String) (g : Nat) : P Nat := do
    let some v := (allVariantNames structs)[g]? | throw s!"{what}: no variant {g}"
    let some i := enumVariantIndex structs e v | throw s!"{what}: the enum {e} has no variant {v}"
    return i
  -- The same, for the enum the value `a` is declared with.
  let variantOf (what : String) (a : Operand) (g : Nat) : P Nat := do
    match a with
    | .var id => match decls.lookup id with
      | some (.enum e) => variantIn what e g
      | some _ => throw s!"{what} of v{id}, which is not declared as an enum"
      | none => throw s!"{what} of the undeclared value v{id}"
    | .imm bits n => throw s!"{what} of the immediate {n}.i{bits}"
  -- The enum an object operand points to, and the index of the variant read to `g` in it.
  let enumOf (what : String) (o : Operand) (g : Nat) : P (String × Nat) := do
    let .enum e ← objPointee decls what o | throw s!"{what} of an object that is not an enum's"
    return (e, ← variantIn what e g)
  blocks.mapM fun b => do
    let body ← b.body.mapM fun s => match s.inst with
      | .enumGetTag _ o => do
        let .enum e ← objPointee decls "enum.get_tag" o | throw "enum.get_tag of an object that is not an enum's"
        return { s with inst := .enumGetTag e o }
      | .enumAssertVariantRef _ o g => do
        let (e, i) ← enumOf "enum.assert_variant_ref" o g
        return { s with inst := .enumAssertVariantRef e o i }
      | .enumProj _ o g k => do
        let (e, i) ← enumOf "enum.proj" o g
        return { s with inst := .enumProj e o i k }
      | .enumIsVariant a g => do
        return { s with inst := .enumIsVariant a (← variantOf "enum.is_variant" a g) }
      | .enumAssertVariant a g => do
        return { s with inst := .enumAssertVariant a (← variantOf "enum.assert_variant" a g) }
      | .enumExtract a g k => do
        return { s with inst := .enumExtract a (← variantOf "enum.extract" a g) k }
      | .objProj _ base idxs => do
        return { s with inst := .objProj (← objPointee decls "obj.proj" base) base idxs }
      | .objIndex _ base idx => do
        return { s with inst := .objIndex (← objPointee decls "obj.index" base) base idx }
      | .objLoad _ o => do
        return { s with inst := .objLoad (← objPointee decls "obj.load" o) o }
      | .objStore _ o val => do
        let ty ← objPointee decls "obj.store" o
        -- at a type that holds an enum the store is `objStoreV`, whose padding is poison
        if !Ty.hType structs sizeFuel ty && Ty.vType structs sizeFuel ty then
          return { s with inst := .objStoreV ty o val }
        return { s with inst := .objStore ty o val }
      | .objMaterializeStack _ o => do
        let ty ← objPointee decls "obj.materialize.stack" o
        unless s.dsts.map (·.2) == [.ptr ty] do
          throw s!"obj.materialize.stack must define one value of type *{repr ty}"
        return { s with inst := .objMaterializeStack ty o }
      | .constRef _ g => do
        let [(_, .constRef ty)] := s.dsts
          | throw s!"const.ref {g} must define one value of type constref<T>"
        return { s with inst := .constRef ty g }
      | .constProj _ base idxs => do
        return { s with inst := .constProj (← constPointee decls "const.proj" base) base idxs }
      | .constIndex _ base idx => do
        return { s with inst := .constIndex (← constPointee decls "const.index" base) base idx }
      | .constLoad _ r => do
        return { s with inst := .constLoad (← constPointee decls "const.load" r) r }
      | .gep _ base idxs => do
        let ty ← match base with
          | .var id => match decls.lookup id with
            | some ty => pure ty
            | none => throw s!"gep of the undeclared value v{id}"
          | .imm bits _ => pure (.int bits)
        return { s with inst := .gep ty base idxs }
      | _ => pure s
    return { b with body }

/-- A module and what it names from the lines of a section's `source_ir`, with the fixed memory
    limit its header declares (`Fe.Sonatina.Parse.header`).  Enums are read for their form and
    kept in no other way; globals are kept (`HModule.globals`); see `Fe.Sonatina.Parse.parseDecls`,
    whose rules for a name twice (here also a block of a function) and for a `snapshot` this
    reader keeps. -/
def parseDecls (lines : List String) (table : Option (List (String × List Ty)) := none) :
    P (HModule × Names) := do
  let snapshot := table.isSome
  let known := table.getD []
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
  let mut openEnum : Option (String × List (String × List Ty)) := none
  let enumNames := enumNamesOf lines ++ known.filterMap fun (n, _) => (enumEntry known n).map fun _ => n
  for rawLine in lines do
    -- The name a `type` line declares is not a use of it.
    let line := if rawLine.startsWith "type " then
        match rawLine.splitOn " = " with
        | head :: rest => if rest.isEmpty || (rawLine.splitOn "= enum {").length == 2 then rawLine
            else head ++ " = " ++ normEnumNames enumNames (" = ".intercalate rest)
        | [] => rawLine
      else normEnumNames enumNames rawLine
    if let some (ename, variants) := openEnum then
      if line == "};" then
        if variants.isEmpty then throw s!"enum {ename} has no variant"
        distinctNames s!"enum {ename}" (variants.map (·.1)) "a variant"
        let vs := variants.reverse
        -- The enum and its variants are entries of the struct table (`H/Value.lean`, `enumDecl`).
        structs := (enumDecl ename vs).reverse ++ structs
        openEnum := none
      else
        let (variant, tys) ← enumVariantTys line
        payloads := payloads ++ tys.flatMap structNames
        openEnum := some (ename, (variant, tys) :: variants)
    else if let some (name, params, rets, blocks) := func then
      used := used ++ typeNames rawLine
      let (line, tags) ← normTags (enumTagBits (structs ++ known)) line
      if line == "}" then
        if block.isSome then throw s!"block of {name} has no terminator"
        distinctNames s!"function {name}" (blocks.map fun b => toString b.id) "a block"
        funcs := ⟨name, params, rets, ← annotate (structs ++ known) params blocks.reverse⟩ :: funcs
        func := none
      else if line.endsWith ":" then
        if block.isSome then throw s!"block of {name} has no terminator"
        block := some { id := ← blockId (line.dropEnd 1).toString }
      else
        let some b := block | throw s!"statement outside a block: {line}"
        -- A table over enum tags without a default has an arm for every variant (Sonatina's rule).
        if let some (e, _) := tags.head? then
          if (tokens line).head? == some "br_table" then
            unless ((tokens line).getD 2 "").startsWith "block" do
              let n := (enumEntry (structs ++ known) e).map (·.2.length)
              -- The arms' tags: an immediate scrutinee's tag comes first and is no arm's.
              let arms := if ((tokens rawLine).getD 1 "").endsWith ".enumtag" then tags.drop 1 else tags
              let sorted := (arms.map (·.2)).mergeSort fun a b => decide (a ≤ b)
              unless n.isSome && tags.all (·.1 == e) && sorted == List.range (n.getD 0) do
                throw s!"a br_table over enumtag(@{e}) without a default must have one arm for each variant: {line}"
        match ← statement (structs ++ known) b line with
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
      let (line, _) ← normTags (enumTagBits (structs ++ known)) line
      let (name, params, rets) ← funcHeader line
      used := used ++ typeNames rawLine
      func := some (name, params, rets, [])
    else throw s!"unsupported declaration: {line}"
  if openEnum.isSome then throw "unterminated enum"
  if func.isSome then throw "unterminated function"
  distinctNames "functions" (funcs.map (·.name))
  distinctNames "types" types "a type"
  distinctNames "globals" (globals.map (·.1)) "a global"
  checkGlobals structs globals
  let kept := globals.reverse.map fun (name, ty, init) => ⟨name, ty, init⟩
  return (⟨structs.reverse, funcs.reverse, fixedLimit, kept⟩,
    ⟨globals.map (·.1), enums, used, globals.flatMap (structNames ·.2.1), payloads⟩)

/-- A module from the lines of a section's `source_ir`. -/
def parseLines (lines : List String) : P HModule := (·.1) <$> parseDecls lines

/-- A module from the text of a section's `source_ir`. -/
def parseModule (text : String) : P HModule := parseLines (Fe.Sonatina.Parse.lines text)

/-- The module of the text of a snapshot, one function: functions only
    (`Fe.Sonatina.Parse.parseSnapshot`).  `table` is the struct table of the text it was taken from
    (`HModule.structs`), whose enums the function's text names: their tag widths and the names of their
    variants; `[]` for a text that names none. -/
def parseSnapshot (text : String) (table : List (String × List Ty) := []) : P HModule := do
  let (m, _) ← parseDecls (Fe.Sonatina.Parse.lines text) (table := some table)
  return m

/-- The types of a section's text are the text's own: a field of a struct is a struct or an enum
    it declares, a function names a struct or an enum it declares, the type of a global is a struct
    it declares that holds no enum (`encodeGlobal` has no encoding for one), and a variant's payload
    names a struct or an enum the text declares.  (`Fe.Sonatina.Parse.checkStructUses` of the
    machine IR's reader, which has no enum in a function.) -/
def checkUses (names : Names) (structs : List (String × List Ty)) : P Unit := do
  let holders := enumHolders names.enums structs
  let declared := structs.map (·.1)
  for (s, fields) in structs do
    -- (The variants of an enum are entries of the table too: `names.payloads` checks their types.)
    if !s.contains '#' then
      if let some n := (fields.flatMap structNames).find? (!declared.contains ·) then
        throw s!"the struct {s} has a field of the type @{n}, which the text does not declare"
  for n in names.used do
    unless declared.contains n do
      throw s!"a function names @{n}, which is not a struct of the text"
  for n in names.globalTypes do
    if holders.contains n then throw s!"the type of a global names @{n}, which holds an enum"
    unless declared.contains n do
      throw s!"the type of a global names @{n}, which is not a struct of the text"
  for n in names.payloads do
    unless declared.contains n do
      throw s!"an enum variant's payload names @{n}, which the text does not declare"

/-- A section's module from the text of its `source_ir`: the text starts with its target line
    (`Fe.Sonatina.Parse.hasTarget`), its types are its own (`checkUses`),
    and each `$name` that a `sym_addr` or `sym_size` names is a global it declares, which the text
    of one function, a snapshot's, cannot be asked (`parseSnapshot`). -/
def parseSectionModule (text : String) : P HModule := do
  unless hasTarget text do throw "the text does not start with a target line"
  let (m, names) ← parseDecls (Fe.Sonatina.Parse.lines text)
  checkUses names m.structs
  for f in m.funcs do
    for b in f.blocks do
      for s in b.body do
        match s.inst with
        | .base (.symAddr n) | .base (.symSize n) =>
          if n.startsWith "$" && !names.globals.contains n then
            throw s!"{f.name}: {n} is not a global of the module"
        | .constRef ty g =>
          match m.globals.find? (·.name == g) with
          | some gl => unless gl.ty == ty do
              throw s!"{f.name}: const.ref {g} is declared at a type other than the global's"
          | none => throw s!"{f.name}: const.ref {g} is not a global of the module"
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
