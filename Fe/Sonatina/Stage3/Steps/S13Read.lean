import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.Pre

/-!
# Reading the record of the passes before the last edge split (sidecar version 11)

Version 11 of the sidecar has, in each section's lowering, a second record of machine steps,
`pre_machine_steps`, in the shape of `machine_steps` (`Steps.MachineSteps`, read by
`Parse.parseMachineSteps`) but about the IR before the section's `source_ir`: `start_decls`, the
declarations of the section's module just after its functions are selected, `lowered`, every function
of the section then (the handover IR: `obj.*` instructions, enums, `const.*`, narrow integers, which H
cannot read), and 25 passes, in this order: the sixteen of the EVM pipeline up to the memory
legalization (`earlyKinds`: `constref_specialize`, `const_data`, `object_combine`, `obj_out_param`,
`obj_byval_abi`, `obj_abi_elide`, `obj_load_store`, `obj_lower`, `expand_abi`, `prune_funcs`,
`evm_legalize`, `evm_legalize_adce`, `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup`, `post_validate_prune`), the four of the memory legalization (`legalize_edge_split`,
`mem_legalize`, `mem_cleanup` (any number of steps, of kinds `dead_slots`, `mem_adce` and
`mem_cfg_cleanup`) and `raw_memory_cleanup` (never a step at the profile `off`)), then `fold_fresh`,
`keccak_words`, `promote_mallocs`, `unit_erasure` and `edge_split` (the split of critical edges that
makes `source_ir`: S13).  Each pass has the keys `kind`, `func_behavior`, `decls`, `added`, `removed` and
`steps`: a pass of the last nine has no `func_behavior`, no `decls`, nothing added or removed, and at most
one step of its own kind but `mem_cleanup`; the sixteen early ones may add functions (`added`, whole
snapshots), drop some (`removed`, names) and change the declarations (`decls`), have at most one step of
their own kind, none for the two prunes (`prune_funcs`, `post_validate_prune`), and carry
`func_behavior` (the effects of every function of the section then) exactly for
`evm_legalize_cfg_cleanup` and `post_evm_legalize_cfg_cleanup`.  Each step lists, as `source_ir` has
them, the functions that pass changed.  The function texts are in the handover dialect, which
`Parse.parseFuncSnap` (the machine IR's reader) does not read, so each that is read is read with
`H.Parse.parseSnapshot`: the one function of its text, and no declaration of any other kind.

**The early record (`EarlyRec`).**  The IR of the sixteen early passes has constructs H does not have
yet, so its texts are only checked for their shape and kept as strings, as the first reader of version 9
kept the legalization's: `startDecls`, `lowered`, and for each pass its kind, `func_behavior` rows,
`decls`, `added`, `removed` and steps (`EarlyPass`).  Each pass is checked against the functions
before it: a function it lists in a step exists and is not added or dropped by it, one it adds does
not exist, one it drops does, and `func_behavior` names every function of the section.  Composed, the
sixteen passes give the function texts just before `legalize_edge_split` (`MemRec.lowered`, what
version 10 called `lowered`): the output of the last early pass that lists a function, else its
`lowered` text, without the dropped functions and with the added ones.  The legalization is read from
those texts, and each is H's to read: a text H cannot read is an error that names the function and
the pass it comes from.

The IR before the end of `mem_cleanup` has aggregate values (`agg.make`, `extract_value`, aggregate
`phi`, `mload` and `mstore`), which `H.Parse.parseSnapshot` reads since H has aggregates, though
what is proved (`S13.check`, `Pre.check`, `Mem.check`) is about the objects.  Of the texts of the
first four passes the reader reads, with `RawSnap.read`, those that go into an object, and no other:

- the text of each function as it stood just before `fold_fresh`, which is the output of the last of
  the first four passes of the memory legalization that lists it, or else its text before them (the
  composition of the early record, above): the object `h₀` before `fold_fresh` (`beforeFold`);
- the texts the four steps of the memory legalization (`Mem.Rec`) put back: the functions
  `legalize_edge_split` lists as the early record leaves them (`MemRec.lowered`), the functions `mem_legalize` or any `dead_slots` or
  `mem_adce` step lists as they stood after `legalize_edge_split` (its output if it lists the function,
  else the `lowered` text), the functions `mem_cfg_cleanup` lists as they stood before their first such
  step (the last output of an earlier step that lists the function, else the text after
  `legalize_edge_split`), and the functions `raw_memory_cleanup` lists as they stood before it (the last
  output of the passes before it that lists the function, else the early record's text).  The texts between
  the rewrite and the cleanup (the output of `mem_legalize` and of each `dead_slots` or `mem_adce` step
  that is not a function's last) are not read: the composite step does not need them.  The reader
  rejects a function that has a `dead_slots` or `mem_adce` step after a `mem_cfg_cleanup` step: the
  composite step must be the one that precedes the `mem_cfg_cleanup` steps for every function.

Every text of `lowered` and of the first four passes is checked for its JSON shape (`parseRawSnap`:
the keys of a snapshot, a string `func` and `text`, a number `func_ref`, `insts` a list of lists of
numbers) and kept as strings in `S13.MemRec` (`PreSteps.mem`).  `Pre.Rec`, `Mem.Rec`, `H.Object` and
the kernel examples do not carry the strings.

**The last five early passes as objects (`Early.Rec`).**  The five that run after `evm_legalize`
(`evm_legalize_adce`, `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`, `aggregate_cleanup`,
`post_validate_prune`: `earlyObjectKinds`) work on IR that H reads, so the reader reads what each changed
(`EarlyChanged`): for the first four, the functions its step lists, each as it stood before the pass (the
text the early passes before it left, read with `RawSnap.read`: an error names the pass and where the
text comes from); for the prune, the functions it dropped, each as it stood before it.  The first
eight passes stay strings (the three before the five are `Early.Head.Rec`, below).  The record is read strictly: none of the five changes the declarations
(`decls` null), adds a function, or (but the prune) drops one.  `objectsOf` builds `Early.Rec` from the
two sections and checks that the object the early record ends at is `Mem.Rec.before`'s: the section's
functions after the memory legalization's steps are put back (`Mem.Rec.before m (r.before h)`) are the
functions of `MemRec.lowered`, the texts the early record composes to, read, each by name.

**The three before them as objects (`Early.Head.Rec`).**  `expand_abi`, `prune_funcs` and `evm_legalize`
(`headObjectKinds`) are read the same way, into `Early.Head.Rec` (`EarlyHead.lean`): for `expand_abi` and
`evm_legalize` the functions the step lists, each as it stood before the pass, for `prune_funcs` the functions it
dropped, and for `evm_legalize` the declarations (struct table, fixed memory limit, globals) before it where it
changed them: the last `decls` of the passes before it, else `start_decls`, read with `H.Parse.parseModule`
(its enum declarations are kept in the struct table as the section's are, and no enum is used after `obj_lower`).  What H
cannot read does not make the record an error: a function whose text before the pass H cannot read (today `evm_udivo`,
`evm_sdivo`, `bswap`), a pass that adds a function, drops one (but `prune_funcs`) or changes the declarations
(but `evm_legalize`), or declarations the reader cannot read make that pass's step `Slot.unread`, with the reason
(`HeadChanged`; `PreSteps.headChanged`), and the checkers refuse it.  The record's shape (JSON) is checked as
for every pass, and the declarations after `evm_legalize` must be the section's own (`objectsOf`: a reader
error otherwise).

`S13.PreSteps`: the raw texts of the first four passes, the functions each of the four steps of the
memory legalization changed (`memChanged`), the functions as they were just before `fold_fresh`
(`beforeFold`) and, per pass of the last five, the functions its step lists.
`S13.PreSteps.before S'`: from the section `S'` after the nine passes, the functions each of the
last five passes changed as they stood before it, and the section before the last, the edge split,
built from `S'` by replacing the functions the split changed with their versions before it.  The
reader checks that the record is of the section it goes with: it follows each function through all
nine passes, from its `lowered` text (a function a pass lists has such a text, and the version
before the pass is the output of the nearest earlier pass that lists it), and what the last pass
that changed it left, or its `lowered` text if none did, must be `S'`'s function of its name; the
functions of `lowered` are those of `S'`.  Nothing here is proved: `S13.check`, `Pre.check` and
`Mem.check` are what make the objects steps.

`S13.objectsOf text`: the record of the three passes before the last five (`Early.Head.Rec`), the record of the last
five (`Early.Rec`), the record of the four steps of the memory legalization (`Mem.Rec`: for each
step and section the functions it changed, as they were), the record of the four passes `fold_fresh`
to `unit_erasure` (`Pre.Rec`, likewise), the handover object `h` before the last edge split, and the
handover object `h'` of a sidecar `text`; `h` and `h'` are, section by section, `S13.check`'s
arguments, `Pre.Rec.before r h` is the object before `fold_fresh` and `Mem.Rec.before m (r.before h)`
the object before the memory legalization.  Only the one object `h'` and the small lists are read
into terms, so a pass that changed nothing costs nothing (`Pre.lean`, `Mem.lean`).  The functions of
a step are listed in the order of `lowered`, which is not the order of the section's `source_ir` (an
object puts them back by name).  The struct types, symbols, entries, fixed memory limits and globals are `source_ir`'s: a function
snapshot's text declares none, and no target, enum or object either.  The record is read strictly:
its `profile` is one the compiler writes (`Parse.profiles`), no function is named twice in it, in a
step or in the section's `source_ir`, no step of any pass lists no function (the writer omits such a
step), and (`H.Parse.objectOfSidecar`) no section is named twice in the sidecar, which has, as its
sections and their lowerings, exactly the keys the writer writes for its version.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Lean Fe.Sonatina Fe.Sonatina.Parse Fe.Sonatina.Steps Fe.Sonatina.H

/-- A snapshot of the record that is not read as a function: the name of the function, its text and
    its instruction ids, per block.  `func_ref` is not kept. -/
structure RawSnap where
  name : String
  text : String
  insts : List (List Nat)
  deriving Repr, DecidableEq

/-- The shape of a snapshot of the record, as it stands in `what`: exactly the keys of a snapshot,
    a string `func` and `text`, a number `func_ref` and `insts` a list of lists of numbers.  The text
    is not read. -/
def parseRawSnap (what : String) (j : Json) : P RawSnap :=
  (do
    Schemas.exactKeys "snapshot" ["func", "func_ref", "text", "insts"] j
    discard <| j.getObjValAs? Nat "func_ref"
    return ({ name := ← j.getObjValAs? String "func", text := ← j.getObjValAs? String "text",
              insts := ← j.getObjValAs? (List (List Nat)) "insts" } : RawSnap)).mapError
    (s!"{what}: " ++ ·)

/-- The function of a snapshot's text, which declares nothing else (`H.Parse.parseSnapshot`) and is
    the function of its name, with as many instruction ids as lines in each block (as
    `parseFuncSnap` checks).  An error says what the snapshot is and which function.  `table` is the struct
    table of the declarations the text goes with (`Decls.structs`), whose enums it names: the early passes
    before `obj_lower` have them, no later text does. -/
def RawSnap.read (what : String) (s : RawSnap) (table : List (String × List Ty) := []) : P HFunc :=
  (do
    let m ← H.Parse.parseSnapshot s.text table
    let [f] := m.funcs | throw s!"snapshot of {s.name}: not one function"
    unless f.name == s.name do throw s!"snapshot of {s.name} holds {f.name}"
    unless s.insts.length == f.blocks.length &&
        (s.insts.zip f.blocks).all (fun (ids, b) => ids.length == b.phis.length + b.body.length + 1) do
      throw s!"snapshot of {s.name}: instruction ids do not match its lines"
    return f).mapError (s!"{what}, function {s.name}: " ++ ·)

/-- A function snapshot of the record, in the step of pass `what`, read: `parseRawSnap`, then
    `RawSnap.read`.  Instruction ids and the `FuncRef` are not read otherwise: S13's check does not
    use them. -/
def parseSnap (what : String) (j : Json) : P HFunc := do (← parseRawSnap what j).read what

/-- The sixteen passes of the EVM pipeline before the memory legalization, in the order the compiler runs
    them: what a section's record has first.  Their texts are kept (`EarlyRec`), not read. -/
def earlyKinds : List String :=
  ["constref_specialize", "const_data", "object_combine", "obj_out_param", "obj_byval_abi",
   "obj_abi_elide", "obj_load_store", "obj_lower", "expand_abi", "prune_funcs", "evm_legalize",
   "evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup",
   "aggregate_cleanup", "post_validate_prune"]

/-- The early passes that have no step (they only drop functions). -/
def earlyNoStep : List String := ["prune_funcs", "post_validate_prune"]

/-- The early passes that carry the effects of every function (`func_behavior`): the two `CfgCleanup`s
    that read them. -/
def earlyBehavior : List String := ["evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup"]

/-- The passes of the memory legalization, in the order the compiler runs them: the first four a
    section's record has, whose texts are kept (`MemRec`) and, those that go into an object, read. -/
def memKinds : List String :=
  ["legalize_edge_split", "mem_legalize", "mem_cleanup", "raw_memory_cleanup"]

/-- The passes whose steps the reader reads into objects, in the order the compiler runs them: the
    last five a section's record has. -/
def preKinds : List String :=
  ["fold_fresh", "keccak_words", "promote_mallocs", "unit_erasure", "edge_split"]

/-- The kinds of step the pass `kind` has: its own, but `mem_cleanup`'s are `dead_slots`, `mem_adce` and
    `mem_cfg_cleanup`. -/
def stepKinds (kind : String) : List String :=
  if kind == "mem_cleanup" then ["dead_slots", "mem_adce", "mem_cfg_cleanup"] else [kind]

/-- What a section's record has of the four passes of the memory legalization, as strings: the
    functions as they were before it (`lowered`, the texts the early record composes to) and what each pass lists, as the `out` of each
    function step, in the step's order.  `mem_cleanup` has any number of steps, each as its kind
    (`dead_slots`, `mem_adce` or `mem_cfg_cleanup`) and its functions; each of the others has at most one, so just its
    functions.  The texts are in the dialect with aggregates; the ones that go into an object are
    read (`parsePreSteps`), the others are only kept. -/
structure MemRec where
  lowered : List RawSnap
  legalizeEdgeSplit : List RawSnap
  memLegalize : List RawSnap
  memCleanup : List (String × List RawSnap)
  rawMemoryCleanup : List RawSnap
  deriving Repr

/-- The functions each step of the memory legalization changed in a section, as they were before it
    (the section's part of `Mem.Rec`), in the order of `lowered`. -/
structure MemChanged where
  legalizeEdgeSplit : List HFunc
  memLegalize : List HFunc
  memCfgCleanup : List HFunc
  rawMemoryCleanup : List HFunc
  deriving Repr

/-- The last five early passes, after `evm_legalize`, whose steps are read into objects: the functions each
    changed in a section, as they stood before it, in the order of `lowered`; for the prune, the functions
    it dropped. -/
structure EarlyChanged where
  adce : List HFunc
  cfgCleanup : List HFunc
  postCfgCleanup : List HFunc
  aggregateCleanup : List HFunc
  dropped : List HFunc
  deriving Repr

/-- The last five of the sixteen early passes, which run after `evm_legalize` and whose steps are read into
    objects (`Early.Rec`). -/
def earlyObjectKinds : List String :=
  ["evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup", "aggregate_cleanup",
   "post_validate_prune"]

/-- The three early passes before the last five, `expand_abi`, `prune_funcs` and `evm_legalize`: the functions a
    section's step lists (the dropped ones for the prune), each as it stood before the pass, and the declarations
    before `evm_legalize` where it changed them (`declsBefore`, `some` only then) and after it (`declsAfter`), or the
    reason the reader could not say.  Each is a result, not a reader error: a text H cannot read makes that
    pass's step unreadable and no more. -/
structure HeadChanged where
  expandAbi : Except String (List HFunc)
  pruneDropped : Except String (List HFunc)
  evmLegalize : Except String (List HFunc)
  declsBefore : Except String (Option Early.Head.Decls)
  declsAfter : Except String Early.Head.Decls
  deriving Repr

/-- The first eight early passes, `constref_specialize` to `obj_lower`: the functions a section's step lists, each as it
    stood before the pass, and the declarations before `const_data` and `obj_lower` where they changed them, or
    the reason the reader could not say.  A result, not a reader error, like `HeadChanged`. -/
structure FrontChanged where
  constrefSpecialize : Except String (List HFunc)
  constData : Except String (List HFunc)
  objectCombine : Except String (List HFunc)
  objOutParam : Except String (List HFunc)
  objByvalAbi : Except String (List HFunc)
  objAbiElide : Except String (List HFunc)
  objLoadStore : Except String (List HFunc)
  objLower : Except String (List HFunc)
  declsConstData : Except String (Option Early.Head.Decls)
  declsObjLower : Except String (Option Early.Head.Decls)
  deriving Repr

/-- The three early passes whose steps are read into `Early.Head.Rec`, in the order the compiler runs them. -/
def headObjectKinds : List String := ["expand_abi", "prune_funcs", "evm_legalize"]

/-- The declarations of a text (`start_decls` or the `decls` of a pass): the module header, no function.

    **Enum type declarations are in the struct table** (`H.Parse.parseDecls` keeps each as the entry of `H.Value.enumEntry`,
    so `Decls.structs` has them), as in the module the declarations are compared with, which the same parser reads.
    After `obj_lower` they are dead declarations, which every later `decls` text still lists (66 of the 285 `-O0`
    sidecars), and `wfH` accepts them.  The module the theorem ends at is read by `Select.moduleOf`, which carries them too. -/
def parseDeclsText (text : String) : Except String Early.Head.Decls := do
  let m ← H.Parse.parseModule text
  unless m.funcs.isEmpty do throw "the declarations declare a function"
  return Early.Head.Decls.ofModule m

/-- The effects of a function (`FuncSummary`), as a pass that reads them records them. -/
structure FuncBehavior where
  func : String
  noreturn : Bool
  willReturn : Bool
  reads : Bool
  writes : Bool
  mutates : Bool
  deriving Repr, DecidableEq

/-- One of the sixteen early passes, as strings: its effects of every function (for the two kinds that
    carry them), the declarations after it if it changed them, the functions it added (whole), the
    names of those it dropped, and its step, if it has one, as its kind and the functions it lists (the
    `out` of each). -/
structure EarlyPass where
  kind : String
  behavior : Option (List FuncBehavior)
  decls : Option String
  added : List RawSnap
  removed : List String
  steps : List (String × List RawSnap)
  deriving Repr

/-- A section's record of the sixteen passes before the memory legalization, kept as strings: the
    declarations of the module and every function of the section just after its selection, and the
    passes.  A later checker of these passes starts here: the object a pass's step relates is the one
    its functions compose to (`composeEarly`), each function as the step before left it; the IR is the
    handover IR with `obj.*`, enums, `const.*` and narrow integers, which H does not read yet. -/
structure EarlyRec where
  startDecls : String
  lowered : List RawSnap
  passes : List EarlyPass
  deriving Repr

/-- A section's record of the passes before the split: the sixteen early passes as strings, the first
    four passes of the memory legalization as strings, the functions each step of the memory
    legalization changed, every function as it was just before `fold_fresh` (the text of its last
    listing in the passes of the memory legalization, else its text from the early record), and the
    functions each pass of `preKinds` changed, as it left them. -/
structure PreSteps where
  early : EarlyRec
  mem : MemRec
  memChanged : MemChanged
  earlyChanged : EarlyChanged
  headChanged : HeadChanged
  frontChanged : FrontChanged
  beforeFold : List HFunc
  changed : List (List HFunc)
  deriving Repr

/-- The keys of a pass of the record. -/
def passKeys : List String := ["kind", "func_behavior", "decls", "added", "removed", "steps"]

/-- The steps of a pass of the record: of the kinds of `stepKinds kind` (at most one, unless the pass is
    `mem_cleanup`), none of which lists no function (the writer omits such a step), whose function steps
    have no facts, and no function twice in a step.  Each `out` is read by `read`, given what it is a
    snapshot of.  The steps, each as its kind and the functions it lists. -/
def parseSteps {α : Type} (read : String → Json → P α) (name : α → String) (kind : String)
    (pass : Json) : P (List (String × List α)) := do
  let steps := (← pass.getObjValAs? (Array Json) "steps").toList
  unless steps.length ≤ 1 || kind == "mem_cleanup" do
    throw s!"pre_machine_steps: the pass {kind} has more than one step"
  steps.mapM fun st => do
    Schemas.exactKeys "step" ["kind", "funcs"] st
    let sk ← st.getObjValAs? String "kind"
    unless (stepKinds kind).contains sk do
      throw s!"pre_machine_steps: the step of the pass {kind} is {sk}"
    let outs ← (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
      Schemas.exactKeys "function step" ["out", "facts"] fs
      unless (← parseFacts (← fs.getObjVal? "facts")).isEmpty do
        throw s!"pre_machine_steps: a function step of {kind} has facts"
      read s!"pass {kind}" (← fs.getObjVal? "out")
    if outs.isEmpty then
      throw s!"pre_machine_steps: a step of the pass {kind} lists no function"
    distinctNames s!"{kind} step" (outs.map name)
    return (sk, outs)

/-- The keys of a pass and its kind, which must be `kind`. -/
def parsePassHead (kind : String) (pass : Json) : P Unit := do
  Schemas.exactKeys "pass" passKeys pass
  let k ← pass.getObjValAs? String "kind"
  unless k == kind do throw s!"pre_machine_steps: the pass {k} stands where {kind} belongs"

/-- One pass of the record of the memory legalization or after it, which must be the pass `kind`: no
    `func_behavior`, no `decls`, nothing added or removed, and its steps (`parseSteps`). -/
def parsePass {α : Type} (read : String → Json → P α) (name : α → String) (kind : String)
    (pass : Json) : P (List (String × List α)) := do
  parsePassHead kind pass
  unless (← pass.getObjVal? "func_behavior") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has func_behavior"
  unless (← pass.getObjVal? "decls") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has decls"
  unless (← pass.getObjValAs? (Array Json) "added").isEmpty && (← pass.getObjValAs? (Array Json) "removed").isEmpty do
    throw s!"pre_machine_steps: the pass {kind} adds or drops a function"
  parseSteps read name kind pass

/-- The effects a pass records, one row per function: exactly the keys of the writer, each effect a
    boolean, no function twice. -/
def parseBehavior (kind : String) (j : Json) : P (List FuncBehavior) := do
  let rows ← (← j.getArr?).toList.mapM fun r => do
    Schemas.exactKeys "func_behavior" ["func", "noreturn", "will_return", "reads", "writes", "mutates"] r
    return ({ func := ← r.getObjValAs? String "func", noreturn := ← r.getObjValAs? Bool "noreturn",
              willReturn := ← r.getObjValAs? Bool "will_return", reads := ← r.getObjValAs? Bool "reads",
              writes := ← r.getObjValAs? Bool "writes", mutates := ← r.getObjValAs? Bool "mutates" } : FuncBehavior)
  distinctNames s!"{kind} func_behavior" (rows.map (·.func))
  return rows

/-- One of the sixteen early passes, which must be the pass `kind`: `func_behavior` there exactly for
    the passes of `earlyBehavior`, `decls` null or a string, the functions it adds (whole snapshots,
    each once) and the names it drops (each once), and its steps (`parseSteps`; none for the two prunes). -/
def parseEarlyPass (kind : String) (pass : Json) : P EarlyPass := do
  parsePassHead kind pass
  let fb ← pass.getObjVal? "func_behavior"
  let behavior ← match fb, earlyBehavior.contains kind with
    | .null, false => pure none
    | .null, true => throw s!"pre_machine_steps: the pass {kind} lacks func_behavior"
    | _, false => throw s!"pre_machine_steps: the pass {kind} has func_behavior"
    | j, true => some <$> parseBehavior kind j
  let decls ← match (← pass.getObjVal? "decls") with
    | .null => pure none
    | .str d => pure (some d)
    | _ => throw s!"pre_machine_steps: the decls of the pass {kind} are not a string"
  let added ← (← pass.getObjValAs? (Array Json) "added").toList.mapM (parseRawSnap s!"pass {kind}, added")
  distinctNames s!"{kind} added" (added.map (·.name))
  let removed ← pass.getObjValAs? (List String) "removed"
  distinctNames s!"{kind} removed" removed
  let steps ← parseSteps parseRawSnap (·.name) kind pass
  if earlyNoStep.contains kind && !steps.isEmpty then
    throw s!"pre_machine_steps: the pass {kind} has a step"
  return { kind, behavior, decls, added, removed, steps }

/-- The functions after an early pass, from those before it, each with where its text comes from: the
    functions its step lists have their listed text, the dropped ones are gone and the added ones come
    last.  An error if a step lists a function that does not exist before the pass or that the pass also
    drops, if it drops one that does not exist or adds one that does, or if its `func_behavior` does not
    name exactly the functions after it. -/
def applyEarly (p : EarlyPass) (cur : List (RawSnap × String)) : P (List (RawSnap × String)) := do
  let kind := p.kind
  for (_, outs) in p.steps do
    for o in outs do
      unless cur.any (·.1.name == o.name) && !p.removed.contains o.name do
        throw s!"{o.name}: a function of the pass {kind} with no `lowered` text"
  for n in p.removed do
    unless cur.any (·.1.name == n) do throw s!"{n}: a function the pass {kind} drops, which does not exist"
  for a in p.added do
    if cur.any (·.1.name == a.name) then throw s!"{a.name}: a function the pass {kind} adds, which exists"
  let sks := p.steps.flatMap fun (sk, outs) => outs.map (sk, ·)
  let after := (cur.filter fun (g, _) => !p.removed.contains g.name).map fun (g, w) =>
    match sks.find? (·.2.name == g.name) with
    | some (sk, o) => (o, s!"pass {kind}, step {sk}")
    | none => (g, w)
  let after := after ++ p.added.map (·, s!"pass {kind}, added")
  if let some rows := p.behavior then
    unless rows.length == after.length && after.all fun (g, _) => rows.any (·.func == g.name) do
      throw s!"pre_machine_steps: the func_behavior of the pass {kind} does not name the functions of the section"
  return after

/-- The sixteen early passes composed over the functions of `lowered`: the functions just before the
    memory legalization, each with where its text comes from (`lowered` or the pass and step). -/
def composeEarly (e : EarlyRec) : P (List (RawSnap × String)) :=
  e.passes.foldlM (fun cur p => applyEarly p cur) (e.lowered.map (·, "lowered"))

/-- The texts of the functions after a pass, from the texts before it: each function the pass lists
    (in one of its steps) has the text of its listing, as the step of the pass that gave it.  An
    error if a function a pass lists has no `lowered` text. -/
def followPass (kind : String) (steps : List (String × List RawSnap)) (cur : List (RawSnap × String)) :
    P (List (RawSnap × String)) :=
  steps.foldlM (init := cur) fun cur (sk, outs) => outs.foldlM (init := cur) fun cur o => do
    unless cur.any (·.1.name == o.name) do
      throw s!"{o.name}: a function of the pass {kind} with no `lowered` text"
    return cur.map fun (g, w) => if g.name == o.name then (o, s!"pass {kind}, step {sk}") else (g, w)

/-- A section's record, as sidecar version 11 writes it (`pre_machine_steps`): a `profile` of
    `profiles`, the declarations (`start_decls`), the functions as they were (`lowered`, each once) and
    exactly the passes of `earlyKinds`, `memKinds` and `preKinds` in this order, each as `parseEarlyPass`
    or `parsePass` reads it; `raw_memory_cleanup` has no step at the profile `off`, where the compiler
    does not run it.  The function snapshots of the early passes and of the four of the memory
    legalization are read for their shape and kept (`parseRawSnap`); the early passes are composed over
    `lowered` (`composeEarly`), which gives the functions just before `legalize_edge_split`, and each of
    those is then followed through the four (`followPass`).  The texts that go into an object are
    read, each with `RawSnap.read` and an error that says which pass the text is the one before,
    where it comes from and which function: the text before `fold_fresh` of every function (the
    output of the last of the four that lists it, else its text from the early record), where the last
    five passes start, and those of the functions each step of the memory legalization lists, as they
    stood before it (`MemChanged`): `legalize_edge_split`'s from the early record, the composite step's
    (`mem_legalize` and every `dead_slots` and `mem_adce` step) after `legalize_edge_split`,
    `mem_cfg_cleanup`'s after those, and `raw_memory_cleanup`'s after `mem_cleanup`.  A function with a
    `dead_slots` or `mem_adce` step after a `mem_cfg_cleanup` step is an error.  An error if a function
    a pass lists has no earlier text, or a text that is read is not one `RawSnap.read` reads. -/
def parsePreSteps (j : Json) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "start_decls", "lowered", "passes"] j
  let profile ← parseProfile "pre_machine_steps" j
  let startDecls ← j.getObjValAs? String "start_decls"
  -- the enums the texts before `obj_lower` name are those of `start_decls` (no pass adds one)
  let table := ((parseDeclsText startDecls).toOption.map (·.structs)).getD []
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseRawSnap "lowered")
  distinctNames "lowered" (lowered.map (·.name))
  let passes := (← j.getObjValAs? (Array Json) "passes").toList
  let total := earlyKinds.length + memKinds.length + preKinds.length
  unless passes.length == total do
    throw s!"pre_machine_steps: {passes.length} passes, not {total}"
  let (earlyPasses, rest) := passes.splitAt earlyKinds.length
  let (memPasses, prePasses) := rest.splitAt memKinds.length
  let early : EarlyRec :=
    ⟨startDecls, lowered, ← (earlyKinds.zip earlyPasses).mapM fun (kind, pass) => parseEarlyPass kind pass⟩
  let memPass (kind : String) : P (List (String × List RawSnap)) := do
    let steps ← parsePass parseRawSnap (·.name) kind (memPasses.getD (memKinds.idxOf kind) .null)
    if profile == "off" && kind == "raw_memory_cleanup" && !steps.isEmpty then
      throw s!"pre_machine_steps: the pass {kind} has a step at the profile off"
    return steps
  let les ← memPass "legalize_edge_split"
  let ml ← memPass "mem_legalize"
  let mc ← memPass "mem_cleanup"
  let rawSteps ← memPass "raw_memory_cleanup"
  let changed ← (preKinds.zip prePasses).mapM fun (kind, pass) => do
    let steps ← parsePass parseSnap (·.name) kind pass
    return steps.flatMap (·.2)
  -- the functions just before `legalize_edge_split`: the early passes composed over `lowered`
  let (firstEight, rest) := early.passes.splitAt (earlyKinds.length - earlyObjectKinds.length - headObjectKinds.length)
  let (headPasses, lastFive) := rest.splitAt headObjectKinds.length
  -- the first eight: the functions each lists as before it, or why not (`const_data` and `obj_lower` may change the
  -- declarations: the ones before are the last `decls` before the pass, else `start_decls`)
  let mut frontCur := early.lowered.map (·, "lowered")
  let mut frontLists : List (Except String (List HFunc)) := []
  for p in firstEight do
    let next ← applyEarly p frontCur
    let listed := p.steps.flatMap (·.2.map (·.name))
    let cur := frontCur
    frontLists := frontLists ++ [do
      unless p.added.isEmpty do throw s!"the pass {p.kind} adds a function"
      unless p.removed.isEmpty do throw s!"the pass {p.kind} drops a function"
      unless p.kind == "const_data" || p.kind == "obj_lower" || p.decls.isNone do
        throw s!"the pass {p.kind} changes the declarations"
      if let some t := p.decls then
        discard <| (parseDeclsText t).mapError (s!"the declarations after {p.kind}: " ++ ·)
      (cur.filter (listed.contains ·.1.name)).mapM fun (s, w) => s.read s!"the text before {p.kind}, from {w}" table]
    frontCur := next
  let c₈ := frontCur
  let declsBefore (k : Nat) : Except String (Option Early.Head.Decls) :=
    if (early.passes[k]?.bind (·.decls)).isSome then
      some <$> parseDeclsText (((early.passes.take k).filterMap (·.decls)).getLast?.getD startDecls)
    else .ok none
  let frontChanged : FrontChanged :=
    { constrefSpecialize := frontLists.getD 0 (.ok []), constData := frontLists.getD 1 (.ok []),
      objectCombine := frontLists.getD 2 (.ok []), objOutParam := frontLists.getD 3 (.ok []),
      objByvalAbi := frontLists.getD 4 (.ok []), objAbiElide := frontLists.getD 5 (.ok []),
      objLoadStore := frontLists.getD 6 (.ok []), objLower := frontLists.getD 7 (.ok []),
      declsConstData := declsBefore 1, declsObjLower := declsBefore 7 }
  -- `expand_abi`, `prune_funcs`, `evm_legalize`: the functions each lists as before it, or why not
  let mut headCur := c₈
  let mut headLists : List (Except String (List HFunc)) := []
  for p in headPasses do
    let next ← applyEarly p headCur
    let listed := if earlyNoStep.contains p.kind then p.removed else p.steps.flatMap (·.2.map (·.name))
    let cur := headCur
    headLists := headLists ++ [do
      unless p.added.isEmpty do throw s!"the pass {p.kind} adds a function"
      unless p.kind == "prune_funcs" || p.removed.isEmpty do throw s!"the pass {p.kind} drops a function"
      unless p.kind == "evm_legalize" || p.decls.isNone do throw s!"the pass {p.kind} changes the declarations"
      if let some t := p.decls then
        discard <| (parseDeclsText t).mapError (s!"the declarations after {p.kind}: " ++ ·)
      (cur.filter (listed.contains ·.1.name)).mapM fun (s, w) => s.read s!"the text before {p.kind}, from {w}"]
    headCur := next
  let declsBefore11 := ((early.passes.take (earlyKinds.length - earlyObjectKinds.length - 1)).filterMap (·.decls)).getLast?.getD startDecls
  let declsChanged11 := (headPasses.getLast?.bind (·.decls)).isSome
  let declsAfter11 := (headPasses.getLast?.bind (·.decls)).getD declsBefore11
  let headChanged : HeadChanged :=
    { expandAbi := headLists.getD 0 (.ok []), pruneDropped := headLists.getD 1 (.ok []),
      evmLegalize := headLists.getD 2 (.ok [])
      declsBefore := if declsChanged11 then some <$> parseDeclsText declsBefore11 else .ok none
      declsAfter := parseDeclsText declsAfter11 }
  -- the last five early passes: nothing but their steps and the prune's dropped functions
  let mut earlyCur := headCur
  let mut earlyLists : List (List HFunc) := []
  for p in lastFive do
    let next ← applyEarly p earlyCur
    if p.decls.isSome then throw s!"pre_machine_steps: the pass {p.kind} changes the declarations"
    unless p.added.isEmpty do throw s!"pre_machine_steps: the pass {p.kind} adds a function"
    unless p.kind == "post_validate_prune" || p.removed.isEmpty do
      throw s!"pre_machine_steps: the pass {p.kind} drops a function"
    let listed := if p.kind == "post_validate_prune" then p.removed else p.steps.flatMap (·.2.map (·.name))
    earlyLists := earlyLists ++ [← (earlyCur.filter (listed.contains ·.1.name)).mapM fun (s, w) =>
      s.read s!"the text before {p.kind}, from {w}"]
    earlyCur := next
  let s₀ := earlyCur
  let earlyChanged : EarlyChanged :=
    { adce := earlyLists.getD 0 [], cfgCleanup := earlyLists.getD 1 [], postCfgCleanup := earlyLists.getD 2 [],
      aggregateCleanup := earlyLists.getD 3 [], dropped := earlyLists.getD 4 [] }
  -- no function has a statement step after a `mem_cfg_cleanup` step, so that the statement steps
  -- (the composite step) are the ones before the `mem_cfg_cleanup` steps for every function
  let mut cfgSeen : List String := []
  for (sk, outs) in mc do
    for o in outs do
      if sk == "mem_cfg_cleanup" then cfgSeen := o.name :: cfgSeen
      else if cfgSeen.contains o.name then
        throw s!"pre_machine_steps: {o.name}: a {sk} step after a mem_cfg_cleanup step"
  let (mcCfg, mcStmt) := mc.partition (·.1 == "mem_cfg_cleanup")
  let s₁ ← followPass "legalize_edge_split" les s₀
  let s₂ ← followPass "mem_legalize" ml s₁
  let s₃ ← followPass "mem_cleanup" mcStmt s₂
  let s₄ ← followPass "mem_cleanup" mcCfg s₃
  let s₅ ← followPass "raw_memory_cleanup" rawSteps s₄
  let names (steps : List (String × List RawSnap)) : List String := steps.flatMap (·.2.map (·.name))
  let readListed (pass : String) (cur : List (RawSnap × String)) (listed : List String) :
      P (List HFunc) :=
    (cur.filter (listed.contains ·.1.name)).mapM fun (s, w) => s.read s!"the text before {pass}, from {w}"
  let memChanged : MemChanged :=
    { legalizeEdgeSplit := ← readListed "legalize_edge_split" s₀ (names les)
      memLegalize := ← readListed "mem_legalize" s₁ (names ml ++ names mcStmt)
      memCfgCleanup := ← readListed "mem_cfg_cleanup" s₃ (names mcCfg)
      rawMemoryCleanup := ← readListed "raw_memory_cleanup" s₄ (names rawSteps) }
  let beforeFold ← s₅.mapM fun (s, w) => s.read s!"the text before fold_fresh, from {w}"
  return { early, mem := ⟨s₀.map (·.1), les.flatMap (·.2), ml.flatMap (·.2), mc, rawSteps.flatMap (·.2)⟩,
           memChanged, earlyChanged, headChanged, frontChanged, beforeFold, changed }

/-- The functions each of the last five passes changed, as they stood before it, and the section
    before the last pass, from the section `S'` after the nine.  Each function is followed through
    the last five passes from its text before `fold_fresh`; an error if the record is not of `S'`:
    a function a pass lists with no text before `fold_fresh`, one whose last version (the output of
    the last pass that lists it, else its text before `fold_fresh`) is not `S'`'s function of its
    name, a function of `S'` not in the record's `lowered`, or `S'` has two functions of one name
    (`func?` finds the first, `update` replaces by name). -/
def PreSteps.before (p : PreSteps) (S' : HSection) : P (List (List HFunc) × HSection) := do
  distinctNames "the section's source_ir" (S'.module.funcs.map (·.name))
  unless p.changed.length == preKinds.length do
    throw s!"the record has {p.changed.length} passes, not {preKinds.length}"
  let mut cur : List (HFunc × Option String) := p.beforeFold.map (·, none)
  let mut before : List (List HFunc) := []
  for (kind, outs) in preKinds.zip p.changed do
    let ins ← outs.mapM fun f' => match cur.find? (·.1.name == f'.name) with
      | some (f, _) => pure f
      | none => throw s!"{f'.name}: a function of the pass {kind} with no `lowered` text"
    before := before ++ [ins]
    cur := cur.map fun (g, last) => match outs.find? (·.name == g.name) with
      | some f' => (f', some kind)
      | none => (g, last)
  for (f, last) in cur do
    unless S'.module.func? f.name == some f do
      throw (match last with
        | some kind => s!"{f.name}: the output of the pass {kind}, the last to change it, is not the section's function"
        | none => s!"{f.name}: an unchanged function differs from the section's")
  unless S'.module.funcs.all fun f => p.beforeFold.any (·.name == f.name) do
    throw "a function of the section is not in the record's `lowered`"
  return (before, S'.update (before.getD 4 []))

/-- The section has exactly the functions of `texts`, each the function its text reads as (and no text is there twice): the
    object `object` against the record `record` they come from, as the errors say it. -/
def checkFuncsOf (name object record : String) (S : HSection) (texts : List RawSnap)
    (table : List (String × List Ty) := []) : P Unit := do
  distinctNames s!"{name}: {record}" (texts.map (·.name))
  unless S.module.funcs.length == texts.length do
    throw s!"{name}: {object} has {S.module.funcs.length} functions, {record} {texts.length}"
  for t in texts do
    unless S.module.func? t.name == some (← t.read s!"{name}, the text in {record}" table) do
      throw s!"{name}: {t.name}: its text in {record} is not the function {object} has"

/-- The object the front record ends at, the object just before `constref_specialize`, is what the record starts from: the
    section has exactly the functions of `lowered`, each the function its text reads as, and the declarations of
    `start_decls`.  Only asked when every step of the first eleven passes is read (an unread step is no object). -/
def checkFrontEnd (name : String) (S : HSection) (lowered : List RawSnap) (startDecls : String) : P Unit := do
  let d ← (parseDeclsText startDecls).mapError (s!"{name}: start_decls: " ++ ·)
  checkFuncsOf name "the object the front record starts from" "`lowered`" S lowered d.structs
  unless d == Early.Head.Decls.ofModule S.module do
    throw s!"{name}: the declarations of start_decls are not the declarations of the object the record starts from"

/-- The records of the early passes 1 to 8, 9 to 11, of the last five early passes, of the memory legalization and of the
    passes before the last edge split, the handover object `h` before it, and the handover object `h'` of a
    sidecar of version 11 (`H.Parse.objectOfSidecar`), as `(f, d, e, m, r, h, h')`: `h` is `h'` with, in each section, the functions
    the split changed as they were (`PreSteps.before`), `r` has the other four passes' functions as
    they were, `m` the functions of the four steps of the memory legalization as they were
    (`PreSteps.memChanged`), `e` the functions of the five early passes after `evm_legalize` as they
    were (`PreSteps.earlyChanged`; the dropped ones for the prune) and `d` the three passes before them
    (`PreSteps.headChanged`: `Early.Head.Rec`, whose steps may be unread).  The raw texts of the sixteen early passes
    and of the first four of the later ones (`PreSteps.early`, `PreSteps.mem`) are read and checked for their
    shape, and not returned; the object `Mem.Rec.before m (r.before h)` is checked to be the one the early
    record composes to (`checkFuncsOf`). -/
def objectsOf (text : String) :
    P (Early.Front.Rec × Early.Head.Rec × Early.Rec × Mem.Rec × Pre.Rec × H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless version == 11 do
    throw s!"sidecar version {version}: no record of the 25 passes before the edge split"
  let h' ← H.Parse.objectOfSidecar text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let before (name : String) (S' : HSection) :
      P (PreSteps × List (List HFunc) × HSection) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
    let (ins, S) ← (pre.before S').mapError (s!"{name}: " ++ ·)
    -- the declarations after `evm_legalize` are the section's.  A `decls` text the reader cannot read makes the step that
    -- wrote it unread (`parsePreSteps`), so none is skipped here but `start_decls`, which `checkFrontEnd` reads
    if let .ok d := pre.headChanged.declsAfter then
      unless d == Early.Head.Decls.ofModule S'.module do
        throw s!"{name}: the declarations after evm_legalize are not the section's"
    return (pre, ins, S)
  let (preInit, insInit, init) ← before "init" h'.init
  let (preRuntime, insRuntime, runtime) ← before "runtime" h'.runtime
  let (headInit, earlyInit, memInit) := (preInit.headChanged, preInit.earlyChanged, preInit.memChanged)
  let (headRuntime, earlyRuntime, memRuntime) := (preRuntime.headChanged, preRuntime.earlyChanged, preRuntime.memChanged)
  let (frontInit, frontRuntime) := (preInit.frontChanged, preRuntime.frontChanged)
  let (endInit, endRuntime) := (preInit.mem.lowered, preRuntime.mem.lowered)
  let pass (i : Nat) : Pre.Changed := ⟨insInit.getD i [], insRuntime.getD i []⟩
  let step (f : MemChanged → List HFunc) : Pre.Changed := ⟨f memInit, f memRuntime⟩
  let early (f : EarlyChanged → List HFunc) : Pre.Changed := ⟨f earlyInit, f earlyRuntime⟩
  let slot {α : Type} (x : Except String α) : Early.Head.Slot α :=
    match x with
    | .ok a => .step a
    | .error e => .unread e
  let both {α : Type} (f : HeadChanged → Except String α) : Except String (α × α) := do
    let i ← (f headInit).mapError ("init: " ++ ·)
    let r ← (f headRuntime).mapError ("runtime: " ++ ·)
    return (i, r)
  let d : Early.Head.Rec :=
    ⟨slot ((both (·.expandAbi)).map fun (i, r) => ⟨i, r⟩),
      slot ((both (·.pruneDropped)).map fun (i, r) => ⟨i, r⟩),
      slot (do
        let (i, r) ← both (·.evmLegalize)
        let (di, dr) ← both (·.declsBefore)
        return ⟨⟨i, r⟩, di, dr⟩)⟩
  let bothF {α : Type} (f : FrontChanged → Except String α) : Except String (α × α) := do
    let i ← (f frontInit).mapError ("init: " ++ ·)
    let r ← (f frontRuntime).mapError ("runtime: " ++ ·)
    return (i, r)
  let slotP (f : FrontChanged → Except String (List HFunc)) : Early.Head.Slot Pre.Changed :=
    slot ((bothF f).map fun (i, r) => ⟨i, r⟩)
  let slotD (f : FrontChanged → Except String (List HFunc))
      (g : FrontChanged → Except String (Option Early.Head.Decls)) : Early.Head.Slot Early.Head.DChanged :=
    slot (do
      let (i, r) ← bothF f
      let (di, dr) ← bothF g
      return ⟨⟨i, r⟩, di, dr⟩)
  let fr : Early.Front.Rec :=
    ⟨slotP (·.constrefSpecialize), slotD (·.constData) (·.declsConstData), slotP (·.objectCombine),
      slotP (·.objOutParam), slotP (·.objByvalAbi), slotP (·.objAbiElide), slotP (·.objLoadStore),
      slotD (·.objLower) (·.declsObjLower)⟩
  let e : Early.Rec :=
    ⟨early (·.adce), early (·.cfgCleanup), early (·.postCfgCleanup), early (·.aggregateCleanup),
      ⟨earlyInit.dropped, earlyRuntime.dropped⟩⟩
  let m : Mem.Rec := ⟨step (·.legalizeEdgeSplit), step (·.memLegalize), step (·.memCfgCleanup),
    step (·.rawMemoryCleanup)⟩
  let r : Pre.Rec :=
    { foldFresh := pass 0, keccakWords := pass 1, promoteMallocs := pass 2, unitErasure := pass 3 }
  let h : H.Object := ⟨init, runtime⟩
  let hEnd := m.before (r.before h)
  checkFuncsOf "init" "the object before the memory legalization" "the early record" hEnd.init endInit
  checkFuncsOf "runtime" "the object before the memory legalization" "the early record" hEnd.runtime endRuntime
  -- the front record ends at what the sidecar starts from, when it is an object
  let allRead {α : Type} (x : Early.Head.Slot α) : Bool := match x with | .step _ => true | .unread _ => false
  if allRead fr.constrefSpecialize && allRead fr.constData && allRead fr.objectCombine && allRead fr.objOutParam &&
      allRead fr.objByvalAbi && allRead fr.objAbiElide && allRead fr.objLoadStore && allRead fr.objLower &&
      allRead d.expandAbi && allRead d.pruneFuncs && allRead d.evmLegalize then
    let hFront := fr.before (d.before (e.before hEnd))
    checkFrontEnd "init" hFront.init preInit.early.lowered preInit.early.startDecls
    checkFrontEnd "runtime" hFront.runtime preRuntime.early.lowered preRuntime.early.startDecls
  return (fr, d, e, m, r, h, h')

end Fe.Sonatina.Stage3.Place.S13
