import Fe.Sonatina.Decimal
import Fe.Sonatina.Global
import Fe.Sonatina.Sidecar
import Lean.Data.Json
import Lean.Elab.Command

/-!
# Reading Sonatina IR

`parseModule` reads a module in the text form Sonatina's `ModuleWriter` prints, a statement a
line, and `parseSidecar` the JSON `fe build --emit sidecar` writes: that text, and the bytes and
symbols of each section compiled from it.  An instruction outside the subset of `Syntax.lean` is
an error, not skipped.  A module's header is its `target` line, which is the corpus's one
(`targetLine`), and, when the module declares one, its EVM fixed memory limit on the next line
(`header`), read strictly.  A line is read whole or it is an error: a `declare` is an error, and so
are a function header with hints, linkage or parameter attributes the corpus does not have
(`funcHeader`), a struct type that is not `type @name = {T, …};`, an enum or a global that is not
in the form the corpus has, an enum left open, with no variant or a variant twice, an object section
with an `include`, a second or no `entry`, and a function, type, global, object, section, embed or
symbol named twice, or a block twice in a function; an enum is read for its form and name and kept
in no other way.  A global is read in full (`parseGlobal`, `checkGlobals`): its type and its
initializer, which must be of the type (an array of its length, a struct with its fields, integers
in range), as the writer prints it; this reader keeps none of it (`H.Parse` keeps them in
`HModule.globals`).  A statement ends in exactly one `;` and, with an `=`, declares a
value before it (`splitStatement`); an immediate is `n.iN` as Sonatina's writer prints it, in the
range of `iN` (`parseOperand`); a name after `@`, `%`, `$` or `&` is an identifier (`sigilName`,
`parseTy`, `symbol`).  Every number the readers read from IR text (a value id, a block id, an
array length, a fixed memory limit, an immediate or an initializer's leaf) is decimal as the writer
prints it, not as `String.toNat?` reads it (`decimal?`), and an array type is `[T; n]` as the
writer prints it, with no space around its parts but the one after the `;` (`parseTy`).  A
section's text (`parseSectionModule`) must name a global it declares in each `sym_addr` or `sym_size` of a `$name`, declare no object,
have only struct fields and function types that name types it declares, have no function that
names an enum or a struct that holds one, no global whose type does, and no enum variant whose
payload names a type it does not declare (`checkStructUses`).  In a sidecar, what the checker
reads (the object declarations, and per section the bytes, symbols, machine IR, hints and record of
machine steps) must be read, and the sidecar, its sections, their lowerings and symbols have exactly
the keys the writer writes (`sidecarSections`, `loweringKeys`, `parseSymbols`); the module after
optimization and a section's IR before machine lowering are `none` where they are outside the
subset, and a model of either level is then stuck.

`parseMachineSteps` reads a section lowering's record of machine steps (`machine_steps`, design
§3.1), which versions 5 and 13 have in every section's lowering and version 4 in none.  It reads
the record strictly: every key the writer (`SidecarMachineSteps` of Fe's `sidecar.rs`) writes must
be there, a key it does not write is an error, and so are a step kind outside `StepKind.all`, a
`profile` outside `profiles` and a function twice in the lowered functions or in one step.  Each
snapshot's text is one function as `FuncWriter` prints it, and nothing else, read by
`parseSnapshot`.

`sonatina_sidecar name "path"` reads a sidecar when it elaborates and defines `name` as the
`Sidecar` it holds, so that the IR is a term of its own.  The parser runs only then; nothing
about it needs to be proved, since a misread module is a different module, which the bytecode
then fails to implement, and a misread record a different record, which then fails to validate
against the machine IR or is about other IR than the bytes.
-/

namespace Fe.Sonatina.Parse

open Lean

abbrev P := Except String

/-- The tokens of a statement: words, and the punctuation `(`, `)`, `,` and `=`.  An array type
    `[T; n]` is one word. -/
def tokens (line : String) : List String :=
  let flush (acc : List String) (word : List Char) :=
    if word.isEmpty then acc else String.ofList word.reverse :: acc
  let (acc, word, _) := line.toList.foldl (init := ([], [], 0)) fun (acc, word, depth) c =>
    if c == '[' then (acc, c :: word, depth + 1)
    else if c == ']' then (acc, c :: word, depth - 1)
    else if depth > 0 then (acc, c :: word, depth)
    else if c == ' ' || c == '\t' then (flush acc word, [], depth)
    else if c == '(' || c == ')' || c == ',' || c == '=' then
      (String.singleton c :: flush acc word, [], depth)
    else (acc, c :: word, depth)
  (flush acc word).reverse

/-- `s` is an identifier of Sonatina's grammar: a letter or `_`, then letters, digits and `_`. -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

/-- The identifier of the word `<sigil>name`, `%` of a function or an entry, `@` of a type or an
    object, `&` of an embedded section's symbol and `.` of a section. -/
def sigilName (sigil word : String) : P String := do
  let some name := word.dropPrefix? sigil | throw s!"expected {sigil}name, got {word}"
  unless isIdent name.toString do throw s!"expected {sigil}name, got {word}"
  return name.toString

/-- The widths of the integer types `i1` to `i256`. -/
def intWidths : List Nat := [1, 8, 16, 32, 64, 128, 256]

/-- The width of the integer type `s` names, spelled as Sonatina's writer prints it. -/
def intWidth? (s : String) : Option Nat := intWidths.find? fun w => s == s!"i{w}"

partial def parseTy (s : String) : P Ty :=
  match s.toList with
  | '*' :: rest => return .ptr (← parseTy (String.ofList rest))
  | '@' :: rest => do
    unless isIdent (String.ofList rest) do throw s!"bad struct type {s}"
    return .struct (String.ofList rest)
  | '[' :: rest => do
    let some body := (String.ofList rest).dropSuffix? "]" | throw s!"bad array type {s}"
    -- The length follows the last `;`: the element type may be an array.  The writer prints
    -- `[T; n]`: one space after the `;`, none around the parts (`parseTy` reads no other).
    match body.toString.splitOn ";" |>.reverse with
    | len :: elem@(_ :: _) =>
      let some len := (len.dropPrefix? " ").bind (decimal? ·.toString) | throw s!"bad array type {s}"
      return .array (← parseTy (";".intercalate elem.reverse)) len
    | _ => throw s!"bad array type {s}"
  | 'i' :: _ => do
    let some bits := intWidth? s | throw s!"unknown type {s}"
    pure (.int bits)
  | _ =>
    if s == "unit" then pure .unit
    else if let some t := (s.dropPrefix? "objref<").bind (·.toString.dropSuffix? ">") then
      return .objRef (← parseTy t.toString)
    else if let some t := (s.dropPrefix? "constref<").bind (·.toString.dropSuffix? ">") then
      return .constRef (← parseTy t.toString)
    else if let some t := s.dropPrefix? "enum." then do
      unless isIdent t.toString do throw s!"bad enum type {s}"
      return .enum t.toString
    else throw s!"unsupported type {s}"

/-- `word` split at its first `.`. -/
def splitDot (word : String) : String × String :=
  match word.splitOn "." with
  | head :: rest => (head, ".".intercalate rest)
  | [] => (word, "")

/-- An integer as Sonatina's writer prints one: `decimal?`, with a `-` before a nonzero value. -/
def signedDecimal? (s : String) : Option Int :=
  match s.toList with
  | '-' :: ds => (decimal? (String.ofList ds)).bind fun n => if n == 0 then none else some (-n)
  | _ => (decimal? s).map Int.ofNat

/-- The id of `v<id>`. -/
def valueId? (s : String) : Option Nat :=
  match s.toList with
  | 'v' :: digits => decimal? (String.ofList digits)
  | _ => none

/-- `v<id>.T`, a value a statement or a parameter declares. -/
def parseDecl (word : String) : P (Nat × Ty) := do
  let (name, ty) := splitDot word
  let some id := valueId? name | throw s!"expected a value declaration, got {word}"
  return (id, ← parseTy ty)

/-- A decimal natural number (`decimal?`) or a `0x` hexadecimal one. -/
def parseNat (cs : List Char) : Option Nat :=
  match cs with
  | '0' :: 'x' :: hex@(_ :: _) =>
    hex.foldlM (init := 0) fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c && c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10))
      else none
  | _ => decimal? (String.ofList cs)

/-- An operand: `v<id>` or an immediate `n.iN`, as Sonatina's writer prints one: `N` one of
    `intWidths`, `n` in decimal, no leading zero, `-` before a nonzero value only, and in the range
    of `iN` read as signed (`i1`: `0` or `1`).  Its value is `n` modulo `2 ^ N`, the bits the
    compiler's `iN` immediate holds (`-1.i256` is every bit set).  The writer prints no other form
    (not hex, not an unsigned value above the signed range, not another type), and nothing is
    reduced modulo `2 ^ N` that does not fit. -/
def parseOperand (word : String) : P Operand := do
  if let some id := valueId? word then return .var id
  let (head, ty) := splitDot word
  let some bits := intWidth? ty | throw s!"expected an operand, got {word}"
  let some n := signedDecimal? head | throw s!"expected an operand, got {word}"
  let (lo, hi) : Int × Int :=
    if bits == 1 then (0, 1) else (-(2 ^ (bits - 1) : Int), 2 ^ (bits - 1) - 1)
  unless lo ≤ n && n ≤ hi do throw s!"immediate out of range for {ty}: {word}"
  return .imm bits (n % (2 ^ bits : Int)).toNat

/-- The id of `block<id>`. -/
def blockId (word : String) : P Nat := do
  let some id := (word.dropPrefix? "block").bind (decimal? ·.toString)
    | throw s!"expected a block, got {word}"
  return id

/-- The `(operand block)` pairs of a `phi` or a `br_table`. -/
def pairs : List String → P (List (Operand × Nat))
  | [] => pure []
  | "(" :: value :: block :: ")" :: rest =>
    return (← parseOperand value, ← blockId block) :: (← pairs rest)
  | ws => throw s!"expected (value block), got {ws}"

/-- The name of a symbol: `&embed`, `%func` or `$global`, the sigil and an identifier, or `.`. -/
def symbol (word : String) : P String := do
  unless word == "." || ["&", "%", "$"].any fun sigil => (sigilName sigil word).toOption.isSome do
    throw s!"expected a symbol, got {word}"
  pure word

def binOps : List (String × BinOp) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("udiv", .udiv), ("sdiv", .sdiv),
   ("umod", .umod), ("smod", .smod), ("shl", .shl), ("shr", .shr), ("sar", .sar), ("and", .and),
   ("or", .or), ("xor", .xor), ("evm_udiv", .evmUdiv), ("evm_sdiv", .evmSdiv),
   ("evm_umod", .evmUmod), ("evm_smod", .evmSmod), ("evm_exp", .evmExp), ("evm_byte", .evmByte),
   ("evm_signextend", .evmSignExtend)]

def cmpOps : List (String × CmpOp) :=
  [("lt", .lt), ("gt", .gt), ("le", .le), ("ge", .ge), ("slt", .slt), ("sgt", .sgt),
   ("sle", .sle), ("sge", .sge), ("eq", .eq), ("ne", .ne)]

def ovfOps : List (String × OvfOp) :=
  [("uaddo", .uaddo), ("saddo", .saddo), ("usubo", .usubo), ("ssubo", .ssubo),
   ("umulo", .umulo), ("smulo", .smulo)]

def satOps : List (String × SatOp) :=
  [("evm_uaddsat", .uadd), ("evm_saddsat", .sadd), ("evm_usubsat", .usub),
   ("evm_ssubsat", .ssub), ("evm_umulsat", .umul), ("evm_smulsat", .smul)]

def castOps : List (String × CastOp) :=
  [("zext", .zext), ("sext", .sext), ("trunc", .trunc), ("ptr_to_int", .ptrToInt),
   ("int_to_ptr", .intToPtr), ("bitcast", .bitcast)]

/-- The EVM instructions, with the number of operands each takes. -/
def evmOps : List (String × EvmOp × Nat) :=
  [("evm_address", .address, 0), ("evm_balance", .balance, 1), ("evm_origin", .origin, 0),
   ("evm_caller", .caller, 0), ("evm_call_value", .callValue, 0),
   ("evm_calldata_load", .calldataLoad, 1), ("evm_calldata_size", .calldataSize, 0),
   ("evm_calldata_copy", .calldataCopy, 3), ("evm_code_size", .codeSize, 0),
   ("evm_code_copy", .codeCopy, 3), ("evm_gas_price", .gasPrice, 0),
   ("evm_ext_code_size", .extCodeSize, 1), ("evm_ext_code_hash", .extCodeHash, 1),
   ("evm_ext_code_copy", .extCodeCopy, 4), ("evm_return_data_size", .returnDataSize, 0),
   ("evm_return_data_copy", .returnDataCopy, 3), ("evm_block_hash", .blockHash, 1),
   ("evm_coin_base", .coinbase, 0), ("evm_timestamp", .timestamp, 0),
   ("evm_number", .number, 0), ("evm_prev_randao", .prevRandao, 0),
   ("evm_gas_limit", .gasLimit, 0), ("evm_chain_id", .chainId, 0),
   ("evm_self_balance", .selfBalance, 0), ("evm_base_fee", .baseFee, 0),
   ("evm_blob_hash", .blobHash, 1), ("evm_blob_base_fee", .blobBaseFee, 0),
   ("evm_gas", .gas, 0), ("evm_code_load", .codeLoad, 1), ("evm_mload", .mload, 1),
   ("evm_mstore", .mstore, 2), ("evm_sload", .sload, 1),
   ("evm_sstore", .sstore, 2),
   ("evm_tload", .tload, 1), ("evm_tstore", .tstore, 2), ("evm_keccak256", .keccak256, 2),
   ("evm_mcopy", .mcopy, 3), ("evm_mstore8", .mstore8, 2), ("evm_log0", .log 0, 2),
   ("evm_log1", .log 1, 3), ("evm_log2", .log 2, 4), ("evm_log3", .log 3, 5),
   ("evm_log4", .log 4, 6), ("evm_create", .create, 3), ("evm_create2", .create2, 4),
   ("evm_call", .call, 7), ("evm_static_call", .staticCall, 6),
   ("evm_delegate_call", .delegateCall, 6), ("evm_call_code", .callCode, 7),
   ("evm_add_mod", .addMod, 3), ("evm_mul_mod", .mulMod, 3), ("evm_msize", .msize, 0)]

/-- The words of a statement after its name, without parentheses or commas, as operands. -/
def operands (args : List String) : P (List Operand) :=
  (args.filter fun w => w != "(" && w != ")" && w != ",").mapM parseOperand

/-- An instruction from its name and the words after it. -/
def parseInst (name : String) (args : List String) : P Inst := do
  let ops := fun () => operands args
  if let some op := binOps.lookup name then
    let [a, b] ← ops () | throw s!"{name} takes two operands"
    return .bin op a b
  if let some op := cmpOps.lookup name then
    let [a, b] ← ops () | throw s!"{name} takes two operands"
    return .cmp op a b
  if let some op := ovfOps.lookup name then
    let [a, b] ← ops () | throw s!"{name} takes two operands"
    return .ovf op a b
  if let some op := satOps.lookup name then
    let [a, b, ty] := args | throw s!"{name} takes two operands and a type"
    return .sat op (← parseOperand a) (← parseOperand b) (← parseTy ty)
  if let some op := castOps.lookup name then
    let [a, ty] := args | throw s!"{name} takes an operand and a type"
    return .cast op (← parseOperand a) (← parseTy ty)
  if let some (op, arity) := evmOps.lookup name then
    let args ← ops ()
    unless args.length == arity do throw s!"{name} takes {arity} operands"
    return .evm op args
  match name, args with
  | "is_zero", [a] => return .isZero (← parseOperand a)
  | "not", [a] => return .not (← parseOperand a)
  | "neg", [a] => return .neg (← parseOperand a)
  | "clz", [a] => return .clz (← parseOperand a)
  | "ctz", [a] => return .ctz (← parseOperand a)
  | "select", [c, a, b] =>
    return .select (← parseOperand c) (← parseOperand a) (← parseOperand b)
  | "mload", [addr, ty] => return .mload (← parseOperand addr) (← parseTy ty)
  | "mstore", [addr, value, ty] =>
    return .mstore (← parseOperand addr) (← parseOperand value) (← parseTy ty)
  | "memzero", [dest, len] => return .memzero (← parseOperand dest) (← parseOperand len)
  | "evm_malloc", [size] => return .malloc (← parseOperand size)
  | "alloca", [ty] => return .alloca (← parseTy ty)
  | "sym_addr", [s] => return .symAddr (← symbol s)
  | "sym_size", [s] => return .symSize (← symbol s)
  | "get_function_ptr", [f] => return .funcPtr (← sigilName "%" f)
  | "black_box", [a] => return .blackBox (← parseOperand a)
  | "insert_value", [agg, index, value] =>
    return .insertValue (← parseOperand agg) (← parseOperand index) (← parseOperand value)
  | "extract_value", [agg, index] =>
    return .extractValue (← parseOperand agg) (← parseOperand index)
  | "evm_keccak256_words", _ => return .keccakWords (← ops ())
  | "call", callee :: rest => return .call (← sigilName "%" callee) (← operands rest)
  | _, _ => throw s!"unsupported instruction {name} {args}"

/-- A terminator from its name and the words after it, or `none` if the name is not one. -/
def parseTerm? (name : String) (args : List String) : P (Option Term) := do
  match name, args with
  | "jump", [dest] => return some (.jump (← blockId dest))
  | "br", [c, nz, z] => return some (.br (← parseOperand c) (← blockId nz) (← blockId z))
  | "br_table", scrutinee :: rest =>
    let (default, cases) := match rest with
      | w :: rest' => if w.startsWith "block" then (some w, rest') else (none, rest)
      | [] => (none, [])
    let default ← default.mapM blockId
    return some (.brTable (← parseOperand scrutinee) default (← pairs cases))
  | "return", rest => return some (.ret (← operands rest))
  | "evm_return", [a, l] => return some (.evmReturn (← parseOperand a) (← parseOperand l))
  | "evm_revert", [a, l] => return some (.evmRevert (← parseOperand a) (← parseOperand l))
  | "evm_stop", [] => return some .evmStop
  | "evm_invalid", [] => return some .evmInvalid
  | "evm_self_destruct", [a] => return some (.evmSelfDestruct (← parseOperand a))
  | "unreachable", [] => return some .unreachable
  | _, _ => return none

/-- A block in the making: its phis and statements so far, last first. -/
structure OpenBlock where
  id : Nat
  phis : List Phi := []
  body : List Stmt := []

/-- The values a statement line declares and the words of what it does: the line ends in one `;`,
    and when it has an `=` the values before it are at least one. -/
def splitStatement (line : String) : P (List (Nat × Ty) × List String) := do
  let some body := line.dropSuffix? ";" | throw s!"statement without a `;`: {line}"
  let body := body.toString
  if body.endsWith ";" then throw s!"statement with more than one `;`: {line}"
  let ws := tokens body
  match ws.span (· != "=") with
  | (_, []) => pure ([], ws)
  | (lhs, _ :: rhs) =>
    let dsts ← (lhs.filter fun w => w != "(" && w != ")" && w != ",").mapM parseDecl
    if dsts.isEmpty then throw s!"statement with `=` and no value before it: {line}"
    pure (dsts, rhs)

/-- Add a statement line to the block; a terminator closes it. -/
def statement (b : OpenBlock) (line : String) : P (OpenBlock ⊕ Block) := do
  let (dsts, rest) ← splitStatement line
  let name :: args := rest | throw s!"empty statement: {line}"
  if name == "phi" then
    let [(dst, ty)] := dsts | throw s!"phi defines one value: {line}"
    -- Phis lead their block: a later one would be read out of its line's place.
    unless b.body.isEmpty do throw s!"phi after a statement: {line}"
    return .inl { b with phis := ⟨dst, ty, ← pairs args⟩ :: b.phis }
  if dsts.isEmpty then
    if let some term ← parseTerm? name args then
      return .inr ⟨b.id, b.phis.reverse, b.body.reverse, term⟩
  return .inl { b with body := ⟨dsts, ← parseInst name args⟩ :: b.body }

/-- The hints and linkage a function header may carry, as `tokens`: every function of the corpus
    is `private`, some `inline(always)` or `inline(never)`.  The reader keeps none of them
    (`Func` has no place), so a word it does not know is an error, not skipped. -/
def funcPrefixes : List (List String) :=
  [["private"], ["inline", "(", "always", ")", "private"], ["inline", "(", "never", ")", "private"]]

/-- The attributes a parameter may carry before its `v<id>.T`, in the order the writer prints
    them (`function_param` of Sonatina's grammar); the corpus has `noalias`, `nocapture` and
    `readonly`.  The reader keeps none of them. -/
def paramAttrs : List String := ["noalias", "nocapture", "readonly"]

/-- `func`, the hints and linkage (`funcPrefixes`), `%name(`, the parameters `v0.T`, each with
    its attributes (`paramAttrs`), `)`, the return types, none, `-> T` or `-> (T, T, …)` of two
    or more, and the `{` that opens the body, which ends the line. -/
def funcHeader (line : String) : P (String × List (Nat × Ty) × List Ty) := do
  let "func" :: ws := tokens line | throw s!"bad function header: {line}"
  let some pre := funcPrefixes.find? (·.isPrefixOf ws)
    | throw s!"unsupported function hints or linkage: {line}"
  let name :: "(" :: ws := ws.drop pre.length | throw s!"bad function header: {line}"
  let name ← sigilName "%" name
  let (params, ws) := ws.span (· != ")")
  let ")" :: ws := ws | throw s!"bad function header: {line}"
  let params ← (if params.isEmpty then [] else params.splitOn ",").mapM fun p => do
    let some decl := p.getLast? | throw s!"empty parameter: {line}"
    unless p.dropLast.isSublist paramAttrs do throw s!"unsupported parameter attributes: {line}"
    parseDecl decl
  let rets ← match ws with
    | ["{"] => pure []
    | ["->", ty, "{"] => pure [← parseTy ty]
    | "->" :: "(" :: ws =>
      let (tys, ws) := ws.span (· != ")")
      let tys := tys.splitOn ","
      unless ws == [")", "{"] && tys.length ≥ 2 do throw s!"bad return types: {line}"
      tys.mapM fun | [ty] => parseTy ty | _ => throw s!"bad return types: {line}"
    | _ => throw s!"bad return types: {line}"
  return (name, params, rets)

/-- The lines of a text, trimmed, without empty ones. -/
def lines (text : String) : List String :=
  (text.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- The limit a header line `evm_fixed_memory_limit = L` declares: the end of the module's EVM
    fixed memory region `[0, L)` (Sonatina's `docs/memory.md` E2), `L` in `0x` hexadecimal or in
    decimal, as Sonatina's grammar reads it. -/
def fixedLimit (line : String) : P Nat :=
  match tokens line with
  | ["evm_fixed_memory_limit", "=", v] =>
    match parseNat v.toList with
    | some n => pure n
    | none => throw s!"bad fixed memory limit: {line}"
  | _ => throw s!"bad fixed memory limit: {line}"

/-- No name of `names` is there twice; `noun` is what the names are of, as the error says it. -/
def distinctNames (what : String) (names : List String) (noun := "a function") : P Unit := do
  unless names.eraseDups.length == names.length do throw s!"{what}: {noun} twice"

/-- The target line of every module the compiler writes: the only target the semantics models
    (Osaka).  Corpus v14 has no other; the older fixtures end it with a `;`. -/
def targetLine : String := "target = \"evm-ethereum-osaka\""

/-- A `target` line the readers read: `targetLine`, with or without the `;` of older writers. -/
def isTarget (line : String) : Bool := line == targetLine || line == targetLine ++ ";"

/-- The text starts with a `target` line, as the module `ModuleWriter` prints does (`header`
    reads the line).  A section's `source_ir` and `machine_ir` do; a snapshot of one function
    does not. -/
def hasTarget (text : String) : Bool := (lines text).head?.any (·.startsWith "target")

/-- The fixed memory limit a module's header declares, `none` if it declares none, and the
    module's lines without the header.  `ModuleWriter` (`ir_writer.rs`) prints the `target`
    line first, if the module has one (a text of a function alone has not), and the limit on
    the line after it, when the module declares one; Sonatina's grammar admits both only there:
    anywhere else they are unsupported declarations.  The target is `targetLine`, the only one
    the corpus has. -/
def header (lines : List String) : P (Option Nat × List String) := do
  let t :: rest := lines | pure (none, lines)
  unless t.startsWith "target" do return (none, lines)
  unless isTarget t do throw s!"unsupported target: {t}"
  match rest with
  | l :: rest' =>
    if l.startsWith "evm_fixed_memory_limit" then return (some (← fixedLimit l), rest')
    else pure (none, rest)
  | [] => pure (none, rest)

/-- The names of the structs `T` mentions, through pointers, arrays and references. -/
def structNames : Ty → List String
  | .struct n | .enum n => [n]
  | .ptr t | .array t _ | .objRef t | .constRef t => structNames t
  | _ => []

/-- The name `@name` of the enum a line `type @name = enum {` opens. -/
def enumName (line : String) : P String := do
  let ["type", name, "=", "enum", "{"] := tokens line
    | throw s!"unsupported enum declaration: {line}"
  (sigilName "@" name).mapError fun _ => s!"bad enum name: {line}"

/-- A line of an enum's body: a variant `#name,` or `#name(T),`, whose name it gives, and the
    names of the types its payload `T` mentions (`structNames`).  The subset does not use enums, and
    the readers keep nothing of one, but its lines must be variants and nothing else, named once
    each, and an enum has one. -/
def enumVariant (line : String) : P (String × List String) := do
  let some body := (line.dropPrefix? "#").bind (·.toString.dropSuffix? ",")
    | throw s!"bad enum variant: {line}"
  let body := body.toString
  let name := (body.takeWhile (· != '(')).toString
  unless isIdent name do throw s!"bad enum variant: {line}"
  let payload := (body.dropWhile (· != '(')).toString
  if payload.isEmpty then return (name, [])
  let some ty := (payload.dropPrefix? "(").bind (·.toString.dropSuffix? ")")
    | throw s!"bad enum variant: {line}"
  return (name, structNames (← parseTy ty.toString))

mutual
/-- An initializer as `GInit` has it, from the start of `cs`, and what follows it: an integer
    (`signedDecimal?`; the number is whatever the writer prints for a leaf, up to a comma, a space
    or a bracket), `[` elements `]` or `{` elements `}`. -/
partial def parseInit : List Char → P (GInit × List Char)
  | '[' :: cs => do
    let (es, cs) ← parseItems ']' cs
    return (.array es, cs)
  | '{' :: cs => do
    let (fs, cs) ← parseItems '}' cs
    return (.struct fs, cs)
  | cs => do
    let (tok, rest) := cs.span fun c => c == '-' || c.isAlphanum || c == '_'
    let some n := signedDecimal? (String.ofList tok) | throw s!"bad number {String.ofList tok}"
    return (.int n, rest)

/-- The elements of an array or a struct after its opening bracket, up to the `close` that
    ends it: none, or one initializer and then each further one after `, `. -/
partial def parseItems (close : Char) : List Char → P (List GInit × List Char)
  | c :: cs =>
    if c == close then pure ([], cs)
    else do
      let (g, cs) ← parseInit (c :: cs)
      let (gs, cs) ← parseMore close cs
      return (g :: gs, cs)
  | [] => throw "an initializer that is not closed"

/-- The elements after one: the `close` that ends the list, or `, ` and one more. -/
partial def parseMore (close : Char) : List Char → P (List GInit × List Char)
  | c :: cs =>
    if c == close then pure ([], cs)
    else match c :: cs with
      | ',' :: ' ' :: cs => do
        let (g, cs) ← parseInit cs
        let (gs, cs) ← parseMore close cs
        return (g :: gs, cs)
      | _ => throw "an initializer that is not `, `-separated"
  | [] => throw "an initializer that is not closed"
end

/-- The name `$name` of the global a line `global private const T $name = init;` declares, its
    type and its initializer: the only form the corpus has, a constant, private, of a type the
    reader knows, with an initializer as `ModuleWriter` prints one (`parseInit`): an integer,
    `[a, b]` or `{a, b}` with `, ` between elements and no trailing comma.  That the initializer
    is of the type needs the module's struct types (`checkGlobals`). -/
def parseGlobal (line : String) : P (String × Ty × GInit) := do
  let some rest := (line.dropSuffix? ";").bind (·.toString.dropPrefix? "global private const ")
    | throw s!"unsupported global: {line}"
  let ty :: decl@(_ :: _) := rest.toString.splitOn " $" | throw s!"unsupported global: {line}"
  let ty ← parseTy ty
  let decl := " $".intercalate decl
  let name ← sigilName "$" ("$" ++ (decl.takeWhile (· != ' ')).toString)
  let init := (decl.dropWhile (· != ' ')).toString
  let some init := init.dropPrefix? " = " | throw s!"unsupported global: {line}"
  match parseInit init.toString.toList with
  | .ok (init, []) => return ("$" ++ name, ty, init)
  | .ok _ => throw s!"unsupported global: {line}"
  | .error e => throw s!"unsupported global: {line} ({e})"

/-- Each global's initializer is of its type, with the module's struct types
    (`GInit.fits`): an array of its length, a struct with the fields of its declaration, an integer
    leaf in the range of its type. -/
def checkGlobals (structs : List (String × List Ty)) (globals : List (String × Ty × GInit)) :
    P Unit := do
  for (name, ty, init) in globals do
    unless init.fits structs ty do
      throw s!"unsupported global: the initializer of {name} is not of its type"

/-- A struct declaration `type @name = {T, …};`, the form `ModuleWriter` prints (a packed struct,
    `<{…}>`, is not read): its name and its field types. -/
def structDecl (line : String) : P (String × List Ty) := do
  let [head, body] := line.splitOn " = " | throw s!"unsupported type declaration: {line}"
  let ["type", name] := tokens head | throw s!"unsupported type declaration: {line}"
  let some fields := (body.dropPrefix? "{").bind (·.toString.dropSuffix? "};")
    | throw s!"unsupported type declaration: {line}"
  let fields := fields.toString
  let tys ← if fields.trimAscii.isEmpty then pure []
    else (fields.splitOn ",").mapM fun f => parseTy f.trimAscii.toString
  return (← sigilName "@" name, tys)

/-- The names `@name` a line mentions: each struct or enum it uses as a type. -/
def typeNames (line : String) : List String :=
  (line.splitOn "@").tail.map fun s => (s.takeWhile fun c => c.isAlphanum || c == '_').toString

/-- What a text names, besides its functions and its struct types: its globals and enums, every
    type name `@name` its functions mention (headers and statements), those its globals' types
    mention and those its enum variants' payloads mention. -/
structure Names where
  globals : List String
  enums : List String
  used : List String
  globalTypes : List String
  payloads : List String

/-- A module, its objects and what it names from the lines of the text `ModuleWriter` prints.
    The header (`header`) is read; its fixed memory limit is not kept: the machine IR's memory is
    the EVM's, and the limit is about the IR machine lowering reads, which H models (`H.Parse`).
    An enum declaration is read for its form and its name and kept in no other way, and so is
    a global (its type and initializer are checked, `checkGlobals`; `H.Parse` keeps them); a
    `declare` is an error, as is a name twice (a function, a type, a global, an object, a
    section of an object, a block of a function, an embed of a section).  A `snapshot`, the text
    of one function as the record of machine steps has it, declares nothing but functions: no
    header, and any other top-level line is an error. -/
def parseDecls (lines : List String) (snapshot := false) :
    P (Module × List Object × Names) := do
  let (_, lines) ← if snapshot then pure (none, lines) else header lines
  let mut structs : List (String × List Ty) := []
  let mut funcs : List Func := []
  let mut objects : List Object := []
  let mut globals : List (String × Ty × GInit) := []
  let mut types : List String := []
  let mut enums : List String := []
  let mut used : List String := []
  let mut payloads : List String := []
  -- The function, block and object being read, if any.
  let mut func : Option (String × List (Nat × Ty) × List Ty × List Block) := none
  let mut block : Option OpenBlock := none
  let mut object : Option (String × List Section) := none
  let mut sect : Option Section := none
  -- Inside an enum declaration, which the subset does not use: its name and variants so far.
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
        funcs := ⟨name, params, rets, blocks.reverse⟩ :: funcs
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
    else if let some (oname, sections) := object then
      if let some s := sect then
        if line == "}" then
          if s.entry.isEmpty then throw s!"section {s.name} of {oname} has no entry"
          distinctNames s!"section {s.name} of {oname}" (s.embeds.map (·.1)) "an embed"
          sect := none
          object := some (oname, { s with embeds := s.embeds.reverse } :: sections)
        else
          let some directive := line.dropSuffix? ";" | throw s!"section directive without `;`: {line}"
          match tokens directive.toString with
          | ["entry", f] =>
            unless s.entry.isEmpty do throw s!"section {s.name} of {oname} has a second entry: {line}"
            sect := some { s with entry := ← sigilName "%" f }
          | ["include", _] => throw s!"include is not supported: {line}"
          | ["embed", source, "as", sym] =>
            -- The symbol keeps its `&`, as the section's symbol table has it.
            discard <| sigilName "&" sym
            sect := some { s with embeds := (sym, ← sigilName "." source) :: s.embeds }
          | _ => throw s!"unsupported section directive {line}"
      else if line == "}" then
        distinctNames s!"object {oname}" (sections.map (·.name)) "a section"
        objects := ⟨oname, sections.reverse⟩ :: objects
        object := none
      else
        match tokens line with
        | ["section", name, "{"] =>
          unless isIdent name do throw s!"bad section name: {line}"
          sect := some ⟨name, "", []⟩
        | _ => throw s!"expected a section: {line}"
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
    else if line.startsWith "object " then
      match tokens line with
      | ["object", name, "{"] => object := some (← sigilName "@" name, [])
      | _ => throw s!"bad object: {line}"
    else throw s!"unsupported declaration: {line}"
  if openEnum.isSome then throw "unterminated enum"
  if func.isSome || object.isSome then throw "unterminated function or object"
  distinctNames "functions" (funcs.map (·.name))
  distinctNames "types" types "a type"
  distinctNames "globals" (globals.map (·.1)) "a global"
  checkGlobals structs globals
  distinctNames "objects" (objects.map (·.name)) "an object"
  return (⟨structs.reverse, funcs.reverse⟩, objects.reverse,
    ⟨globals.map (·.1), enums, used, globals.flatMap (structNames ·.2.1), payloads⟩)

/-- A module and its objects from the lines of the text `ModuleWriter` prints. -/
def parseLines (lines : List String) : P (Module × List Object) := do
  let (m, objects, _) ← parseDecls lines
  return (m, objects)

/-- A module from the text `ModuleWriter` prints. -/
def parseModule (text : String) : P Module := (·.1) <$> parseLines (lines text)

/-- The module of the text of a snapshot, one function as `FuncWriter` prints it: functions only
    (`parseDecls`). -/
def parseSnapshot (text : String) : P Module := do
  let (m, _, _) ← parseDecls (lines text) (snapshot := true)
  return m

/-- The names of the types whose values hold an enum, which neither semantics models: the enums,
    and each struct with a field that mentions one (a pointer to one, or an array of them, holds
    one too) or a struct that holds one. -/
def enumHolders (enums : List String) (structs : List (String × List Ty)) : List String :=
  -- One round adds each struct that reaches a holder, so as many rounds as structs suffice.
  structs.foldl (init := enums) fun holders _ =>
    holders ++ structs.filterMap fun (name, fields) =>
      if !holders.contains name && fields.any (fun t => (structNames t).any holders.contains) then
        some name
      else none

/-- The types of a section's text are the text's own: a field of a struct is a struct or an enum
    it declares, and a function names only a struct it declares that holds no enum
    (`enumHolders`): in a parameter, a return, a phi, a result or an instruction of one, however
    deep.  The check is on the type names `@name` of the functions' lines, so it covers every place
    a type is written; `wfH` rejects only a use at the type itself, not one under a pointer, and
    takes an undeclared struct for a type of no size.  The type of a global is a struct the text
    declares that holds no enum (`encodeGlobal` has no encoding for one), and a variant's payload
    names a struct or an enum the text declares. -/
def checkStructUses (names : Names) (structs : List (String × List Ty)) : P Unit := do
  let holders := enumHolders names.enums structs
  let declared := structs.map (·.1) ++ names.enums
  for (s, fields) in structs do
    if let some n := (fields.flatMap structNames).find? (!declared.contains ·) then
      throw s!"the struct {s} has a field of the type @{n}, which the text does not declare"
  for n in names.used do
    if holders.contains n then throw s!"a function names @{n}, which holds an enum"
    unless structs.any (·.1 == n) do
      throw s!"a function names @{n}, which is not a struct of the text"
  for n in names.globalTypes do
    if holders.contains n then throw s!"the type of a global names @{n}, which holds an enum"
    unless structs.any (·.1 == n) do
      throw s!"the type of a global names @{n}, which is not a struct of the text"
  for n in names.payloads do
    unless declared.contains n do
      throw s!"an enum variant's payload names @{n}, which the text does not declare"

/-- The lines of the text's object declarations, and the other lines.  An object is declared
    at the top level, from `object @name {` to the `}` that closes it. -/
def splitObjects (lines : List String) : List String × List String :=
  let (objs, rest, _) := lines.foldl (init := ([], [], 0)) fun (objs, rest, depth) line =>
    if depth == 0 && !line.startsWith "object " then (objs, line :: rest, depth)
    else
      let depth := if line.endsWith "{" then depth + 1 else if line == "}" then depth - 1
        else depth
      (line :: objs, rest, depth)
  (objs.reverse, rest.reverse)

/-- The bytes a string of hex digits spells. -/
def hexBytes (digits : String) : P ByteArray := do
  let digit (c : Char) : P Nat :=
    if c.isDigit then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"not a hex digit: {c}"
  let rec go : List Char → ByteArray → P ByteArray
    | hi :: lo :: rest, acc => do
      go rest (acc.push (UInt8.ofNat (16 * (← digit hi) + (← digit lo))))
    | [], acc => pure acc
    | _, _ => throw "odd number of hex digits"
  go digits.toList ByteArray.empty

/-- The variant of an enum as serde writes it: a string for a variant without data, else an
    object of one field, the variant's name. -/
def variant (json : Json) : P (String × Json) :=
  match json with
  | .str name => pure (name, .null)
  | .obj fields =>
    match fields.toList with
    | [(name, value)] => pure (name, value)
    | _ => throw s!"expected one variant, got {json.compress}"
  | _ => throw s!"expected a variant, got {json.compress}"

def parseSlot (json : Json) : P Slot := do
  match ← variant json with
  | ("value", v) => return .value (← v.getNat?)
  | ("imm", v) => match decimal? (← v.getStr?) with
    | some n => return .imm n
    | none => throw s!"bad immediate {v.compress}"
  | ("func_return", _) => return .funcReturn
  | ("call_return", _) => return .callReturn
  | (name, _) => throw s!"unknown stack slot {name}"

def parseLocation (json : Json) : P SpillLocation := do
  match ← variant json with
  | ("memory", v) => return .memory (← v.getNat?)
  | ("frame", v) => return .frame (← v.getNat?)
  | ("rematerialized", _) => return .rematerialized
  | (name, _) => throw s!"unknown spill location {name}"

def parsePoint (json : Json) : P CodePoint := do
  match ← variant json with
  | ("entry", _) => return .entry
  | ("before", v) => return .before (← v.getObjValAs? Nat "block") (← v.getObjValAs? Nat "index")
  | ("after", v) => return .after (← v.getObjValAs? Nat "block") (← v.getObjValAs? Nat "index")
  | ("case", v) =>
    return .case (← v.getObjValAs? Nat "block") (← v.getObjValAs? Nat "index")
      (← v.getObjValAs? Nat "case")
  | (name, _) => throw s!"unknown code point {name}"

def parseLabel (json : Json) : P CodeLabel := do
  match ← variant json with
  | ("block", v) =>
    return .block (← v.getObjValAs? String "func") (← v.getObjValAs? Nat "block")
  | ("func", v) => return .func (← v.getStr?)
  | ("unit", v) => return .unit (← v.getStr?)
  | ("inst", _) => return .inst
  | (name, _) => throw s!"unknown code label {name}"

/-! ## The record of machine steps -/

section Record

open Steps

/-- A function snapshot: its text, of exactly one function of the name given, and the
    instruction ids of each block's lines, as many as the block has lines. -/
def parseFuncSnap (j : Json) : P FuncSnap := do
  Schemas.exactKeys "snapshot" ["func", "func_ref", "text", "insts"] j
  let name ← j.getObjValAs? String "func"
  let m ← parseSnapshot (← j.getObjValAs? String "text")
  let [f] := m.funcs | throw s!"snapshot of {name}: not one function"
  unless f.name == name do throw s!"snapshot of {name} holds {f.name}"
  let insts ← j.getObjValAs? (List (List Nat)) "insts"
  unless insts.length == f.blocks.length &&
      (insts.zip f.blocks).all (fun (ids, b) => ids.length == b.phis.length + b.body.length + 1) do
    throw s!"snapshot of {name}: instruction ids do not match its lines"
  return ⟨f, ← j.getObjValAs? Nat "func_ref", insts⟩

def parseStepKind (s : String) : P StepKind :=
  match StepKind.all.find? (·.name == s) with
  | some k => pure k
  | none => throw s!"unknown step kind {s}"

/-- The sidecar version the chain's Stage 3 reads (`sidecarVersions` has the machine IR's older ones as well). -/
def chainVersion : Nat := 16

/-- The Stage 3 sidecar versions accepted (version 16 for `corpus-v25` and version 17 for `sonatina` `origin/main`). -/
def chainVersions : List Nat := [16, 17]

def isChainVersion (version : Nat) : Bool := chainVersions.contains version

/-- The keys of a function step's facts in a sidecar of `version` (`SidecarStepFacts`): version 13 adds `hoists`
    (`licm`), `strength` (`loop_strength_reduce`) and `load_store` (`load_store`) to the six of version 5, and
    version 17 adds `const_args` (`const_call_args`), empty (`[]`, `[]`, `null`, `[]`) in every step that has no
    such fact. -/
def factKeys (version : Nat) : List String :=
  ["known_bits", "demanded_bits", "sccp", "finite_loops", "gvn", "ranges"] ++
    (if version ≥ 13 then ["hoists", "strength", "load_store"] else []) ++
    (if version ≥ 17 then ["const_args"] else [])

/-- A step's facts in a sidecar of `version`, each kept as its key and its JSON, for `Schemas.readFacts` and
    `Stage3.Place.OptFacts.read`; keys whose value
    is empty (`[]` or `null`, as every key of a step without facts is) are dropped, but for
    `demanded_bits`, where `[]` is a demand round in which no value has a demanded bit. -/
def parseFacts (version : Nat) (j : Json) : P (List (String × String)) := do
  Schemas.exactKeys "facts" (factKeys version) j
  return (← j.getObj?).toList.filterMap fun (k, v) => match v with
    | .null => none
    | .arr a => if a.isEmpty && k != "demanded_bits" then none else some (k, v.compress)
    | v => some (k, v.compress)

def parseSummary (j : Json) : P Summary := do
  Schemas.exactKeys "func_behavior"
    ["func", "noreturn", "will_return", "reads", "writes", "mutates"] j
  return { func := ← j.getObjValAs? String "func"
           noreturn := ← j.getObjValAs? Bool "noreturn"
           willReturn := ← j.getObjValAs? Bool "will_return"
           reads := ← j.getObjValAs? Bool "reads"
           writes := ← j.getObjValAs? Bool "writes"
           mutates := ← j.getObjValAs? Bool "mutates" }

/-- The names of the compiler's late cleanup profile (Sonatina's `LateCleanupProfile`: `off` at
    `-O0`, `speed` at `-O1` and `-O2`, `size` at `-Os`), which a record's `profile` is. -/
def profiles : List String := ["off", "size", "speed"]

/-- The `profile` of a record `j`, which is one of `profiles`; `what` names the record in the
    error. -/
def parseProfile (what : String) (j : Json) : P String := do
  let profile ← j.getObjValAs? String "profile"
  unless profiles.contains profile do throw s!"{what}: the profile is {profile}"
  return profile

/-- The record, as a sidecar of `version` writes it (`SidecarMachineSteps`): a pass's `kind`, a
    function step named by its `out`.  The hand-written records of the machine IR's tests are version 5's. -/
def parseMachineSteps (version : Nat) (j : Json) : P MachineSteps := do
  Schemas.exactKeys "machine_steps" ["profile", "lowered", "passes"] j
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM parseFuncSnap
  distinctNames "lowered" (lowered.map (·.func.name))
  let passes ← (← j.getObjValAs? (Array Json) "passes").toList.mapM fun p => do
    Schemas.exactKeys "pass" ["kind", "func_behavior", "steps"] p
    let name ← p.getObjValAs? String "kind"
    let funcBehavior ← match ← p.getObjVal? "func_behavior" with
      | .null => pure none
      | b => some <$> ((← b.getArr?).toList.mapM parseSummary)
    let steps ← (← p.getObjValAs? (Array Json) "steps").toList.mapM fun st => do
      Schemas.exactKeys "step" ["kind", "funcs"] st
      let kind ← parseStepKind (← st.getObjValAs? String "kind")
      let funcs ← (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
        Schemas.exactKeys "function step" ["out", "facts"] fs
        let out ← parseFuncSnap (← fs.getObjVal? "out")
        return ({ func := out.func.name
                  out
                  facts := ← Schemas.readFacts (← parseFacts version (← fs.getObjVal? "facts")) } :
                FuncStep)
      distinctNames s!"{kind.name} step of pass {name}" (funcs.map (·.func))
      return ({ kind, funcs } : Step)
    return ({ name, funcBehavior, steps } : Pass)
  return { profile := ← parseProfile "machine_steps" j, lowered, passes }

end Record

/-- A module from the text of a section's `source_ir` or `machine_ir`: the text starts with its
    target line (`hasTarget`), declares no object (those are the object declarations of `ir`),
    its types are its own (`checkStructUses`), and each `$name` that a `sym_addr` or `sym_size`
    names is a global it declares.  None can be asked of the text of one function, a snapshot's,
    which is read by `parseSnapshot`. -/
def parseSectionModule (text : String) : P Module := do
  unless hasTarget text do throw "the text does not start with a target line"
  let (m, objects, names) ← parseDecls (lines text)
  if let o :: _ := objects then throw s!"the text declares the object {o.name}"
  checkStructUses names m.structs
  for f in m.funcs do
    for b in f.blocks do
      for s in b.body do
        match s.inst with
        | .symAddr n | .symSize n =>
          if n.startsWith "$" && !names.globals.contains n then
            throw s!"{f.name}: {n} is not a global of the module"
        | _ => pure ()
  return m

/-- The sidecar versions this reader reads: 5 adds `machine_steps` to a section's lowering
    (`parseMachineSteps`), 6 the placement record (`Place.readPlacement`), 7 the record of the
    steps before the last edge split (`pre_machine_steps`), 8 makes that record five passes: the
    four before the split as well as the split, and 9 nine passes: the four of the memory
    legalization in front (`Stage3/Steps/S13Read.lean`), and 10 makes the `CfgCleanup` that ends each
    run of the dead code elimination in the memory legalization (`mem_cleanup`) a step of its own,
    `mem_cfg_cleanup`, and 11 starts the record when the section's functions are selected and puts the
    sixteen passes of the EVM pipeline before the memory legalization in front (`start_decls`, a new
    `lowered`, the keys `decls`, `added` and `removed` of every pass), and 12 splits `constref_specialize`,
    `aggregate_cleanup` and `raw_memory_cleanup` into the passes they run (seventy-one in all, a step per round of
    the dead code eliminations, the facts and effects of the passes that run in rounds) and adds the module before the
    optimizer (`ir_unoptimized`), and 13 adds `hoists`, `strength` and `load_store` to the facts of every function step
    (`factKeys`) and the `ranges` of the `range_branch_simplify` steps, and 14 adds the compile's profile (`profile`) and the
    record of the module optimizer (`module_steps`, `Stage3/Steps/ModRead.lean`), and 15 changes the profile's pass gates
    (`ModRead.readProfile`), 16 adds six more (`gvn_merges_object_reads`, `object_noalias_roots` and the four byte length
    bounds).  Versions 6 to 15 are no longer read: the chain's Stage 3 reads version 16 only
    (`chainVersion`); 4 and 5 are the machine IR's old test inputs. -/
def sidecarVersions : List Nat := [4, 5] ++ chainVersions

/-- The keys of a sidecar's JSON object in a sidecar of `version` (one of `sidecarVersions`), as `fe build --emit sidecar`
    writes them (`sidecar.rs`): every sidecar of corpus v24 and every fixture has exactly these, and the readers reject
    any other (`Steps.Schemas.exactKeys`), as they do for the record of machine steps.  Version 12 adds `ir_unoptimized`,
    14 `profile` and `module_steps`. -/
def sidecarKeys (version : Nat) : List String :=
  ["version", "object"] ++ (if version ≥ 14 then ["profile"] else []) ++ ["ir"] ++
    (if version ≥ 12 then ["ir_unoptimized"] else []) ++ ["sections"] ++ (if version ≥ 14 then ["module_steps"] else [])

/-- The keys of a section of a sidecar. -/
def sectionKeys : List String := ["name", "bytecode", "symbols", "lowering"]

/-- The keys of an entry of a section's symbol table. -/
def symbolKeys : List String := ["symbol", "offset", "size"]

/-- The keys of a section's `lowering` in a sidecar of `version` (one of `sidecarVersions`): version
    5 adds `machine_steps` to version 4's, and 12 adds the placement record's `fixed_slot_spills`
    and `pre_machine_steps` (13 adds no key here). -/
def loweringKeys (version : Nat) : List String :=
  ["code_size", "arena_base", "dyn_base", "entry_free_ptr", "funcs", "units", "redirects",
   "source_ir", "machine_ir"] ++ (if version ≥ 5 then ["machine_steps"] else [])
    ++ (if version ≥ 12 then ["fixed_slot_spills", "pre_machine_steps"] else [])
    ++ (if version ≥ 17 then ["roots"] else [])

/-- The symbol table of a sidecar's section `s`, as `(symbol, offset, size)`: each entry has the
    keys of `symbolKeys`, and no symbol is there twice (`lookup` finds the first). -/
def parseSymbols (s : Json) : P (List (String × Nat × Nat)) := do
  let symbols ← (← s.getObjValAs? (Array Json) "symbols").toList.mapM fun sym => do
    Steps.Schemas.exactKeys "symbol" symbolKeys sym
    return (← sym.getObjValAs? String "symbol", ← sym.getObjValAs? Nat "offset",
      ← sym.getObjValAs? Nat "size")
  distinctNames s!"the symbols of section {← s.getObjValAs? String "name"}" (symbols.map (·.1))
    "a symbol"
  return symbols

/-- The version and the sections of a sidecar's JSON, for both readers: the version is one of
    `sidecarVersions`, the sidecar and each section have exactly the keys of `sidecarKeys version` and
    `sectionKeys`, and no two sections have one name (a section is found by its name). -/
def sidecarSections (json : Json) : P (Nat × Array Json) := do
  let version ← json.getObjValAs? Nat "version"
  unless sidecarVersions.contains version do
    throw s!"sidecar version {version}, not one of {sidecarVersions}"
  Steps.Schemas.exactKeys "sidecar" (sidecarKeys version) json
  let sections ← json.getObjValAs? (Array Json) "sections"
  for s in sections do Steps.Schemas.exactKeys "section" sectionKeys s
  distinctNames "the sidecar's sections" (← sections.toList.mapM (·.getObjValAs? String "name"))
    "a section"
  return (version, sections)

/-- A section's lowering, in a sidecar of version `version`: versions 5 and 13 have a record of
    machine steps (`machine_steps`), which must be there and be read, version 4 none, whose
    lowering then has the empty record.  The lowering has exactly the keys of `loweringKeys`.
    Version 13's placement record is read by
    `Place.readPlacement` (`Stage3/Place/Read.lean`), and its record of the 71 passes before the
    section's `source_ir` (`pre_machine_steps`) by `Stage3/Steps/S13Read.lean`, not here. -/
def parseLowering (version : Nat) (json : Json) : P Lowering := do
  let funcs ← (← json.getObjValAs? (Array Json) "funcs").toList.mapM fun f => do
    let blocks ← (← f.getObjValAs? (Array Json) "blocks").toList.mapM fun b => do
      return ({ block := ← b.getObjValAs? Nat "block"
                sources := ← b.getObjValAs? (List Nat) "sources"
                offset := ← b.getObjValAs? (Option Nat) "offset"
                aliasOf := ← b.getObjValAs? (Option Nat) "alias"
                entryStack := ← (← b.getObjValAs? (Array Json) "entry_stack").toList.mapM
                  parseSlot } : BlockHint)
    let spills ← (← f.getObjValAs? (Array Json) "spills").toList.mapM fun s => do
      let points (key : String) : P (List CodePoint) := do
        (← s.getObjValAs? (Array Json) key).toList.mapM parsePoint
      return ({ value := ← s.getObjValAs? Nat "value"
                location := ← parseLocation (← s.getObjVal? "location")
                stores := ← points "stores"
                reloads := ← points "reloads" } : SpillHint)
    let frame ← f.getObjVal? "frame"
    let (stable, _) ← variant (← frame.getObjVal? "stable")
    let frame : FrameHint :=
      { dynamicFrame := stable == "dynamic_frame"
        lazyFrame := ← frame.getObjValAs? Bool "lazy_frame"
        dynSpInit := (← frame.getObjValAs? (Option String) "dyn_sp_entry_init").isSome
          || (← frame.getObjValAs? Nat "dyn_sp_init_calls") != 0
        callPreserves := (← frame.getObjValAs? (Array Json) "call_preserves").size }
    return ({ name := ← f.getObjValAs? String "name"
              offset := ← f.getObjValAs? (Option Nat) "offset"
              blocks, spills, frame } : FuncHint)
  let units ← (← json.getObjValAs? (Array Json) "units").toList.mapM fun u => do
    return (← u.getObjValAs? String "name", ← u.getObjValAs? Nat "offset",
      ← u.getObjValAs? Nat "size")
  let redirects ← (← json.getObjValAs? (Array Json) "redirects").toList.mapM fun r => do
    return (← parseLabel (← r.getObjVal? "from"), ← parseLabel (← r.getObjVal? "to"))
  let roots ← if version ≥ 17 then json.getObjValAs? (List String) "roots" else pure []
  let machineSteps ← match version, json.getObjVal? "machine_steps" with
    | 4, .error _ => pure default
    | 4, .ok _ => throw "machine_steps in a version 4 sidecar"
    | _, r => do
      let ms ← parseMachineSteps version (← r)
      pure { ms with roots }
  Steps.Schemas.exactKeys "lowering" (loweringKeys version) json
  return { source := (parseSectionModule (← json.getObjValAs? String "source_ir")).toOption
           machine := ← parseSectionModule (← json.getObjValAs? String "machine_ir")
           codeSize := ← json.getObjValAs? Nat "code_size"
           arenaBase := ← json.getObjValAs? Nat "arena_base"
           dynBase := ← json.getObjValAs? Nat "dyn_base"
           entryFreePtr := ← json.getObjValAs? (Option Nat) "entry_free_ptr"
           funcs, units, redirects, machineSteps }

/-- A sidecar from the JSON `fe build --emit sidecar` writes. -/
def parseSidecar (text : String) : P Sidecar := do
  let json ← Json.parse text
  let (version, sectionJsons) ← sidecarSections json
  -- The objects are read strictly, since the checker reads each section's entry from them; the
  -- rest of the module only where it is in the subset, as no check needs it.
  let (objectLines, moduleLines) := splitObjects (lines (← json.getObjValAs? String "ir"))
  let (_, objects) ← parseLines objectLines
  let module := (parseLines moduleLines).toOption.map (·.1)
  let sections ← sectionJsons.toList.mapM fun s => do
    let symbols ← parseSymbols s
    let bytecode ← hexBytes (← s.getObjValAs? String "bytecode")
    let lowering ← match ← s.getObjVal? "lowering" with
      | .null => pure none
      | l => some <$> parseLowering version l
    return (⟨← s.getObjValAs? String "name", bytecode, symbols, lowering⟩ : CodeSection)
  return ⟨← json.getObjValAs? String "object", objects, module, sections⟩

end Fe.Sonatina.Parse

namespace Fe.Sonatina

open Lean Elab Command

instance : ToExpr ByteArray where
  toExpr b := mkApp (mkConst ``ByteArray.mk) (toExpr b.data)
  toTypeExpr := mkConst ``ByteArray

deriving instance Lean.ToExpr for CodeSection
deriving instance Lean.ToExpr for Sidecar

/-- `sonatina_sidecar name "path"`: define `name : Sidecar` from the sidecar at `path`, relative
    to the project root. -/
elab "sonatina_sidecar " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match Parse.parseSidecar text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok sidecar =>
    let decl := Declaration.defnDecl {
      name := (← getCurrNamespace) ++ name.getId
      levelParams := []
      type := mkConst ``Sidecar
      value := toExpr sidecar
      hints := .abbrev
      safety := .safe }
    liftCoreM (addAndCompile decl)

/-- `sonatina_func name "path" "section" "entry"`: define `name : Func` as the machine IR's
    function `entry` of section `section` of the sidecar at `path`, for proofs that run it, and
    for each block `b` of it a `simp` lemma `name.block_b : name.block? b = some …`, so that a run
    finds its blocks without unfolding the whole function, a `simp` lemma
    `name.params_eq : name.params = […]`, so that a call binds its arguments, and for each value
    `k` a `br_table` case of the function tests a `simp` lemma
    `name.caseBlock_k : name.caseBlock k = b`, so that a proof names a dispatcher's arm by its
    selector, not by its block's number. -/
elab "sonatina_func " name:ident path:str sec:str fn:str : command => do
  let text ← IO.FS.readFile path.getString
  match Parse.parseSidecar text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok sidecar =>
    let some f := ((sidecar.section? sec.getString).bind (·.lowering)).bind
        (·.machine.func? fn.getString)
      | throwError "{path.getString}: no machine function {fn.getString} in {sec.getString}"
    let declName := (← getCurrNamespace) ++ name.getId
    let decl := Declaration.defnDecl {
      name := declName
      levelParams := []
      type := mkConst ``Func
      value := toExpr f
      hints := .abbrev
      safety := .safe }
    liftCoreM do
      addAndCompile decl
      enableRealizationsForConst declName
    let blockTy := mkApp (mkConst ``Option [0]) (mkConst ``Block)
    for b in f.blocks do
      let lhs := mkApp2 (mkConst ``Func.block?) (mkConst declName) (toExpr b.id)
      let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Block) (toExpr b)
      let thm := declName ++ Name.mkSimple s!"block_{b.id}"
      liftCoreM do
        addDecl (.thmDecl {
          name := thm
          levelParams := []
          type := mkApp3 (mkConst ``Eq [1]) blockTy lhs rhs
          value := mkApp2 (mkConst ``Eq.refl [1]) blockTy rhs })
      liftTermElabM do
        Lean.Meta.addSimpTheorem Lean.Meta.simpExtension thm (post := true) (inv := false)
          .global (eval_prio default)
    let paramsTy := toTypeExpr (List (Nat × Ty))
    let params := toExpr f.params
    let thm := declName ++ `params_eq
    liftCoreM do
      addDecl (.thmDecl {
        name := thm
        levelParams := []
        type := mkApp3 (mkConst ``Eq [1]) paramsTy
          (mkApp (mkConst ``Func.params) (mkConst declName)) params
        value := mkApp2 (mkConst ``Eq.refl [1]) paramsTy params })
    liftTermElabM do
      Lean.Meta.addSimpTheorem Lean.Meta.simpExtension thm (post := true) (inv := false)
        .global (eval_prio default)
    -- The block each `br_table` case value goes to, as `Func.caseBlock` finds it.
    let keys := (f.blocks.flatMap fun b => match b.term with
      | .brTable _ _ cases => cases.filterMap fun (o, _) => match o with
        | .imm _ v => some v
        | _ => none
      | _ => []).eraseDups
    for k in keys do
      let lhs := mkApp2 (mkConst ``Func.caseBlock) (mkConst declName) (toExpr k)
      let rhs := toExpr (f.caseBlock k)
      let thm := declName ++ Name.mkSimple s!"caseBlock_{k}"
      liftCoreM do
        addDecl (.thmDecl {
          name := thm
          levelParams := []
          type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs rhs
          value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) rhs })
      liftTermElabM do
        Lean.Meta.addSimpTheorem Lean.Meta.simpExtension thm (post := true) (inv := false)
          .global (eval_prio default)

end Fe.Sonatina
