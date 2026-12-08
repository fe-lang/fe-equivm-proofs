import Fe.Sonatina.Steps.Eq
import Fe.Sonatina.Steps.SchemasFacts

/-!
# The optimization facts of a function step (sidecar version 13)

Version 13 of the sidecar adds to the `facts` of every function step of `pre_machine_steps` the keys `hoists` (`[]`),
`strength` (`[]`) and `load_store` (`null`), non-empty only on the steps of the passes that make them, and writes the `ranges`
of the passes that decide a branch by the range analysis (`known_bits_simplify`, `range_branch_simplify`).  This module is their
typed records and the reader of each, from the JSON that `Parse.parseFacts` keeps (a key and its JSON text):

| key | step kind | record | what it claims |
|---|---|---|---|
| `ranges` | `known_bits_simplify`, `range_branch_simplify` | `RangeFacts` | the range analysis of the function before the step: unreachable blocks, intervals of the values live at each block's entry, the `sub`s a dominating comparison keeps from wrapping |
| `hoists` | `licm` | `Hoist` per loop | the statements moved out of the loop into its preheader, each with the block it came from and why it may move |
| `strength` | `loop_strength_reduce` | `Strength` per address recurrence | the induction variable, the base and the byte coefficient and constant of the address, the phi that replaces it, and the accesses that read it |
| `load_store` | `load_store` | `LoadStore` | the loads whose result a value replaced (and where the value came from), the stores removed (and why), the instructions of dead allocations |

These are the compiler's **claims**: the reader checks their shape and nothing else (no instruction, block or value is looked
up, no interval is compared), and a checker proves what it uses.  No checker reads them yet.  They are carried to the checkers in
the step record: the facts of one function step are a `FuncFacts` (named by the function), the facts of a step of a pass of a
group are its `SubFacts` (one `FuncFacts` per function the step lists, in each section: `Group.Sub.facts`, next to the
functions `Group.Sub.changed` as they stood before the step), and a `Group.SubCheck` is handed the whole `Group.Sub`, so a checker
of `licm`, `loop_strength_reduce`, `load_store`, `range_branch_simplify` or `known_bits_simplify` finds the facts of a function
with `SubFacts.find?`.

Version 14 adds the module optimizer's record (`ModOpt`), whose `inline` pass carries the sites of its inlined calls
(`InlineSite`, in `SubFacts.sites`): the compiler's claims of how it rebuilt each caller, which the inliner's checker replays.

**Ids** are the ids of the compiler's text (`vN`, `blockN`, an instruction's id in `FuncSnap.insts`), as JSON numbers, of the step's
input unless the key says otherwise.  **Words** (intervals, immediates) are decimal strings, as the writer prints them
(`Parse.decimal?`: no `_`, no leading zero), a signed interval bound with a `-` first, in the range of a 256-bit word.  A value is
`{"value": n}` and an immediate `{"imm": "w"}` (`GOp`).  A key the writer does not write is an error, and so is a key it writes
and the record lacks, an unknown `why` or `source`, and a value of another shape, with a reason that names the key and the entry.
-/

namespace Fe.Sonatina.Stage3.Place.OptFacts

open Lean Fe.Sonatina Fe.Sonatina.Steps.Schemas

/-! ## The records -/

/-- The range of a value at a block's entry (`ValueRange`): the value, and the interval it is in as an unsigned and as a signed word. -/
structure ValueRange where
  value : Nat
  unsigned : Nat × Nat
  signed : Int × Int
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The range analysis of the function before the step (`RangeFacts`): the blocks that never run, for every other block the
    intervals at its entry of the values the analysis keeps (live into the block, passed to a successor's phis, read by its
    branch condition, and the bases of constant offsets of those; **only the values with a non-trivial fact**), and the `sub`
    and `usubo` instructions a dominating unsigned comparison keeps from wrapping.  Nothing is recorded inside a block. -/
structure RangeFacts where
  unreachable : List Nat
  entry : List (Nat × List ValueRange)
  guardedSubs : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Why `licm` may move a statement out of its loop: it has no effect, cannot fault and is not a call (`speculable`), it may
    fault or depend on a guard but is moved only from a block that every entry's first iteration reaches (`firstIteration`), or it
    is an object read the object-memory analysis proves loop-invariant (`objectRead`). -/
inductive HoistWhy where
  | speculable
  | firstIteration
  | objectRead
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A statement `licm` moved: its instruction `inst` (it keeps its id and its results) of the step's input, the block
    `fromBlock` it was in when moved (an input block, or the preheader a hoist out of an inner loop made), and why. -/
structure Hoisted where
  inst : Nat
  fromBlock : Nat
  why : HoistWhy
  deriving Repr, DecidableEq, Lean.ToExpr

/-- What `licm` hoisted out of one loop: its `header` (a block of the input), the `preheader` (a block of the output; `created` if
    it is not a block of the input), and the statements moved, in the order moved. -/
structure Hoist where
  header : Nat
  preheader : Nat
  created : Bool
  hoisted : List Hoisted
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A memory access that reads the new phi of a recurrence: the instruction `inst`, the address operand it had (`oldAddr`) and the
    offset in bytes of its new address from the phi (the phi itself if `0`). -/
structure StrengthUser where
  inst : Nat
  oldAddr : Nat
  offsetBytes : Int
  deriving Repr, DecidableEq, Lean.ToExpr

/-- An address recurrence `loop_strength_reduce` replaced.  `iv` is a phi of `header` that takes `init` from `preheader` and
    `iv + step` from `latch`; the address of iteration `k` is `ptr_to_int base + constBytes + coeffBytes * iv_k` (`base` absent is
    address 0), and `stepBytes = coeffBytes * step`.  `phi`, `initAddr` and `stepValue` are values of the **output**: `phi` is a
    phi of `header` taking `initAddr` (computed in `preheader`) from `preheader` and `stepValue = phi + stepBytes` (computed in
    `latch`) from `latch`; `users` are the accesses that now read `phi + offsetBytes`. -/
structure Strength where
  header : Nat
  latch : Nat
  preheader : Nat
  iv : Nat
  init : GOp
  step : Int
  base : Option GOp
  coeffBytes : Int
  constBytes : Int
  stepBytes : Int
  phi : Nat
  initAddr : Nat
  stepValue : Nat
  users : List StrengthUser
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Where `load_store` found a value: the latest store (`store i`) or load (`load i`) of the location earlier in the load's own
    block (an instruction of the input), or `entry`: the value was in the dataflow state at the entry of the load's block (the
    record does not justify it). -/
inductive Source where
  | store (inst : Nat)
  | load (inst : Nat)
  | entry
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A load whose uses `load_store` replaced by `value` (a value, which may be the result of a load an earlier entry of the same
    step replaced, or an immediate), found at `source`. -/
structure Forwarded where
  load : Nat
  value : GOp
  source : Source
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Why a store was removed: `dead` (not recorded why), or `redundant`: the location already held `value`, found at `source`. -/
inductive RemovedWhy where
  | dead
  | redundant (value : GOp) (source : Source)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A store `load_store` removed. -/
structure RemovedStore where
  inst : Nat
  why : RemovedWhy
  deriving Repr, DecidableEq, Lean.ToExpr

/-- What a `load_store` step removed: the instructions of the input that the output lacks are exactly the `load`s of `forwarded`,
    the `inst`s of `removedStores` and `deadMallocs` (each dead `evm_malloc`, the address arithmetic derived from it and the
    `mstore`s into it, in the order of the function). -/
structure LoadStore where
  forwarded : List Forwarded
  removedStores : List RemovedStore
  deadMallocs : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The facts of the function step of the function `func`, as `read` reads them: `ranges` is `none` where the step has none, the
    lists are empty and `loadStore` is `none` where the key is empty. -/
structure FuncFacts where
  func : String
  ranges : Option RangeFacts := none
  hoists : List Hoist := []
  strength : List Strength := []
  loadStore : Option LoadStore := none
  deriving Repr, DecidableEq, Lean.ToExpr

/-- A run of an id map of an inline site, `[c, n, len]` in the record: the callee's id `src + i` is the caller's `dst + i`, for
    `i < len`. -/
structure IdRun where
  src : Nat
  dst : Nat
  len : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

/-- How the inliner inlined a call (`SHAPE`): the trivial inliner's `remove`, `splice` and `splice_term`, or the full inliner's
    `full`.  (`rewrite` never occurs; the reader refuses it.) -/
inductive InlineShape where
  | remove
  | splice
  | spliceTerm
  | full
  deriving Repr, DecidableEq, Lean.ToExpr

/-- One inlined call of the module optimizer's `inline` pass (sidecar version 15: a function step `{"func": FUNC, "inline":
    SITE}` of an `inline_trivial` or `inline_full` step), the compiler's claim of how it rebuilt the caller (`s4/modsteps`, the
    rebuild rule):
    - `caller`, `callee`: `FUNC`, `CALLEE`; the callee as the module had it when the site was inlined;
    - `block`, `index`: the call is the statement line `index` of the caller's block `block` as it stood before the site, phis
      counted (the statement `index - phis.length` of the block's body);
    - `blocks`, `values`: the callee blocks copied, in the callee's layout order, and the callee statement and phi results
      copied, each mapped to its id in the caller after the site;
    - `cont`: the block that takes the rest of the call's block (`full`), `none` when the callee never returns;
    - `returns`: for `full` with a `cont`, the callee blocks ending in `return`, in the order of the result phis' operands;
    - `results`: the operand each result of the call stands for after the site (the copied operand of a single return, or the
      result phi of several); empty for `splice_term` and for `full` without `cont`. -/
structure InlineSite where
  caller : String
  callee : String
  block : Nat
  index : Nat
  shape : InlineShape
  blocks : List IdRun
  values : List IdRun
  cont : Option Nat
  returns : List Nat
  results : List Operand
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The facts of the function steps of one step of a pass, per section: one `FuncFacts` for each function the step lists, named
    by the function (the order is the step's, which is not the order of `Pre.Changed`'s functions); and for an `inline` step the
    sites, in the order the compiler inlined them (one list for both sections, which hold the same module). -/
structure SubFacts where
  init : List FuncFacts := []
  runtime : List FuncFacts := []
  sites : List InlineSite := []
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The facts of the function `name`, in the section's list. -/
def FuncFacts.find? (l : List FuncFacts) (name : String) : Option FuncFacts := l.find? (·.func == name)

/-- The facts of the function `name` in the constructor section (`init`) or the runtime. -/
def SubFacts.find? (F : SubFacts) (init : Bool) (name : String) : Option FuncFacts :=
  FuncFacts.find? (if init then F.init else F.runtime) name

/-! ## The reader -/

section Read

/-- `j` is an object with the keys `required` and, if it has any others, `optional`: the keys the writer writes for it. -/
def keysOf (what : String) (required optional : List String) (j : Json) : Except String Unit := do
  let .obj kvs := j | throw s!"{what}: not an object: {j.compress}"
  let ks := kvs.toList.map (·.1)
  for k in ks do unless (required ++ optional).contains k do throw s!"{what}: unknown key {k}"
  for k in required do unless ks.contains k do throw s!"{what}: no key {k}"

/-- The value of the key `k` of the object `j` (`keysOf` has checked it is there when it is required). -/
def get (what : String) (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"{what}: no key {k}"

/-- A list. -/
def list (what : String) (j : Json) : Except String (List Json) :=
  match j with
  | .arr a => pure a.toList
  | _ => throw s!"{what}: not a list: {j.compress}"

/-- An id: a JSON number, a natural number. -/
def nat (what : String) (j : Json) : Except String Nat :=
  match j with
  | .num _ => match j.getNat? with
    | .ok n => pure n
    | .error _ => throw s!"{what}: not a natural number: {j.compress}"
  | _ => throw s!"{what}: not a number: {j.compress}"

/-- A JSON number, an integer. -/
def int (what : String) (j : Json) : Except String Int :=
  match j with
  | .num _ => match j.getInt? with
    | .ok n => pure n
    | .error _ => throw s!"{what}: not an integer: {j.compress}"
  | _ => throw s!"{what}: not a number: {j.compress}"

/-- A JSON boolean. -/
def bool (what : String) (j : Json) : Except String Bool :=
  match j with
  | .bool b => pure b
  | _ => throw s!"{what}: not a boolean: {j.compress}"

/-- An unsigned word: a decimal string below `2 ^ 256`. -/
def word (what : String) (j : Json) : Except String Nat :=
  match j with
  | .str s => match Parse.decimal? s with
    | some n => if n < 2 ^ 256 then pure n else throw s!"{what}: {s} is not a 256-bit word"
    | none => throw s!"{what}: not a decimal number: {s}"
  | _ => throw s!"{what}: not a string: {j.compress}"

/-- A signed word: a decimal string, `-` first if negative, in `[-2 ^ 255, 2 ^ 255)`. -/
def sword (what : String) (j : Json) : Except String Int :=
  match j with
  | .str s =>
    match s.toList with
    | '-' :: cs => match Parse.decimal? (String.ofList cs) with
      | some n => if 0 < n && n ≤ 2 ^ 255 then pure (-(n : Int)) else throw s!"{what}: {s} is not a signed 256-bit word"
      | none => throw s!"{what}: not a decimal number: {s}"
    | _ => match Parse.decimal? s with
      | some n => if n < 2 ^ 255 then pure n else throw s!"{what}: {s} is not a signed 256-bit word"
      | none => throw s!"{what}: not a decimal number: {s}"
  | _ => throw s!"{what}: not a string: {j.compress}"

/-- A pair `[a, b]`, each read by `f`. -/
def pair {α : Type} (what : String) (f : String → Json → Except String α) (j : Json) : Except String (α × α) := do
  match ← list what j with
  | [a, b] => return (← f what a, ← f what b)
  | _ => throw s!"{what}: not a pair: {j.compress}"

/-- A value `{"value": n}` or an immediate `{"imm": "w"}`. -/
def operand (what : String) (j : Json) : Except String GOp := do
  let .obj kvs := j | throw s!"{what}: not an operand: {j.compress}"
  match kvs.toList with
  | [("value", v)] => return .val (← nat what v)
  | [("imm", w)] => return .imm (← word what w)
  | _ => throw s!"{what}: not an operand: {j.compress}"

/-- The entries of the list at the key `k` of `j`, each read by `f`. -/
def entries {α : Type} (what : String) (j : Json) (k : String) (f : String → Json → Except String α) :
    Except String (List α) := do
  let l ← list s!"{what}.{k}" (← get what j k)
  l.zipIdx.mapM fun (e, i) => f s!"{what}.{k}[{i}]" e

/-- A range: `{"value": n, "unsigned": [lo, hi], "signed": [lo, hi]}`. -/
def valueRange (what : String) (j : Json) : Except String ValueRange := do
  keysOf what ["value", "unsigned", "signed"] [] j
  return { value := ← nat s!"{what}.value" (← get what j "value")
           unsigned := ← pair s!"{what}.unsigned" word (← get what j "unsigned")
           signed := ← pair s!"{what}.signed" sword (← get what j "signed") }

/-- `ranges`: `{"unreachable": [block], "entry": [[block, [ValueRange]]], "guarded_subs": [inst]}`. -/
def ranges (j : Json) : Except String RangeFacts := do
  let what := "ranges"
  keysOf what ["unreachable", "entry", "guarded_subs"] [] j
  let ids (k : String) : Except String (List Nat) :=
    return (← entries what j k fun w e => nat w e)
  return { unreachable := ← ids "unreachable"
           entry := ← entries what j "entry" fun w e => do
             match ← list w e with
             | [b, rs] => return (← nat s!"{w}.block" b, ← (← list s!"{w}.values" rs).zipIdx.mapM fun (r, i) =>
                 valueRange s!"{w}.values[{i}]" r)
             | _ => throw s!"{w}: not a pair of a block and its values: {e.compress}"
           guardedSubs := ← ids "guarded_subs" }

/-- `why` of a hoisted statement. -/
def hoistWhy (what : String) (j : Json) : Except String HoistWhy :=
  match j with
  | .str "speculable" => pure .speculable
  | .str "first_iteration" => pure .firstIteration
  | .str "object_read" => pure .objectRead
  | _ => throw s!"{what}: unknown why {j.compress}"

/-- `hoists`: `[{"header", "preheader", "created", "hoisted": [{"inst", "from", "why"}]}]`. -/
def hoists (j : Json) : Except String (List Hoist) := do
  let l ← list "hoists" j
  l.zipIdx.mapM fun (e, i) => do
    let what := s!"hoists[{i}]"
    keysOf what ["header", "preheader", "created", "hoisted"] [] e
    return { header := ← nat s!"{what}.header" (← get what e "header")
             preheader := ← nat s!"{what}.preheader" (← get what e "preheader")
             created := ← bool s!"{what}.created" (← get what e "created")
             hoisted := ← entries what e "hoisted" fun w h => do
               keysOf w ["inst", "from", "why"] [] h
               return { inst := ← nat s!"{w}.inst" (← get w h "inst")
                        fromBlock := ← nat s!"{w}.from" (← get w h "from")
                        why := ← hoistWhy s!"{w}.why" (← get w h "why") } }

/-- `strength`: `[{"header", "latch", "preheader", "iv", "init", "step", "base"?, "coeff_bytes", "const_bytes", "step_bytes",
    "phi", "init_addr", "step_value", "users": [{"inst", "old_addr", "offset_bytes"}]}]`; `base` is absent for address 0. -/
def strength (j : Json) : Except String (List Strength) := do
  let l ← list "strength" j
  l.zipIdx.mapM fun (e, i) => do
    let what := s!"strength[{i}]"
    keysOf what ["header", "latch", "preheader", "iv", "init", "step", "coeff_bytes", "const_bytes", "step_bytes", "phi",
      "init_addr", "step_value", "users"] ["base"] e
    let n (k : String) : Except String Nat := do nat s!"{what}.{k}" (← get what e k)
    let z (k : String) : Except String Int := do int s!"{what}.{k}" (← get what e k)
    return { header := ← n "header", latch := ← n "latch", preheader := ← n "preheader", iv := ← n "iv"
             init := ← operand s!"{what}.init" (← get what e "init")
             step := ← z "step"
             base := ← match e.getObjVal? "base" with
               | .error _ | .ok .null => pure none
               | .ok b => some <$> operand s!"{what}.base" b
             coeffBytes := ← z "coeff_bytes", constBytes := ← z "const_bytes", stepBytes := ← z "step_bytes"
             phi := ← n "phi", initAddr := ← n "init_addr", stepValue := ← n "step_value"
             users := ← entries what e "users" fun w u => do
               keysOf w ["inst", "old_addr", "offset_bytes"] [] u
               return { inst := ← nat s!"{w}.inst" (← get w u "inst")
                        oldAddr := ← nat s!"{w}.old_addr" (← get w u "old_addr")
                        offsetBytes := ← int s!"{w}.offset_bytes" (← get w u "offset_bytes") } }

/-- A `source`: `"entry"`, `{"store": i}` or `{"load": i}`. -/
def source (what : String) (j : Json) : Except String Source := do
  match j with
  | .str "entry" => return .entry
  | .obj kvs =>
    match kvs.toList with
    | [("store", i)] => return .store (← nat what i)
    | [("load", i)] => return .load (← nat what i)
    | _ => throw s!"{what}: unknown source {j.compress}"
  | _ => throw s!"{what}: unknown source {j.compress}"

/-- A removed store's `why`: `"dead"` or `{"redundant": {"value": operand, "source": source}}`. -/
def removedWhy (what : String) (j : Json) : Except String RemovedWhy := do
  match j with
  | .str "dead" => return .dead
  | .obj kvs =>
    match kvs.toList with
    | [("redundant", r)] =>
      keysOf what ["value", "source"] [] r
      return .redundant (← operand s!"{what}.value" (← get what r "value")) (← source s!"{what}.source" (← get what r "source"))
    | _ => throw s!"{what}: unknown why {j.compress}"
  | _ => throw s!"{what}: unknown why {j.compress}"

/-- `load_store`: `{"forwarded": [{"load", "value", "source"}], "removed_stores": [{"inst", "why"}], "dead_mallocs": [inst]}`. -/
def loadStore (j : Json) : Except String LoadStore := do
  let what := "load_store"
  keysOf what ["forwarded", "removed_stores", "dead_mallocs"] [] j
  return { forwarded := ← entries what j "forwarded" fun w f => do
             keysOf w ["load", "value", "source"] [] f
             return { load := ← nat s!"{w}.load" (← get w f "load")
                      value := ← operand s!"{w}.value" (← get w f "value")
                      source := ← source s!"{w}.source" (← get w f "source") }
           removedStores := ← entries what j "removed_stores" fun w r => do
             keysOf w ["inst", "why"] [] r
             return { inst := ← nat s!"{w}.inst" (← get w r "inst")
                      why := ← removedWhy s!"{w}.why" (← get w r "why") }
           deadMallocs := ← entries what j "dead_mallocs" nat }

/-- The facts of the function step of `func`, from its facts as `Parse.parseFacts` keeps them (each non-empty key with its JSON
    text): `ranges`, `hoists`, `strength` and `load_store` are read, the other keys are not (`Schemas.readFacts` and the
    finite-loop count of `S13Read` have them).  An error names the key. -/
def read (func : String) (fs : List (String × String)) : Except String FuncFacts :=
  fs.foldlM (init := { func }) fun F (k, v) => do
    let j ← Json.parse v
    (match k with
      | "ranges" => return { F with ranges := some (← ranges j) }
      | "hoists" => return { F with hoists := ← hoists j }
      | "strength" => return { F with strength := ← strength j }
      | "load_store" => return { F with loadStore := some (← loadStore j) }
      | _ => return F : Except String FuncFacts).mapError (s!"the fact {k}: " ++ ·)

end Read

end Fe.Sonatina.Stage3.Place.OptFacts
