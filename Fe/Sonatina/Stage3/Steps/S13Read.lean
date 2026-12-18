import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.GroupCheck
import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Reading the record of the passes before the last edge split (sidecar version 13)

Version 13 of the sidecar has, in each section's lowering, a record of the compiler's passes between the section's
selected functions and its `source_ir`, `pre_machine_steps`, in the shape of `machine_steps` (`Steps.MachineSteps`,
read by `Parse.parseMachineSteps`) but about the IR before the section's `source_ir`: `start_decls`, the declarations of the
section's module just after its functions are selected, `lowered`, every function of the section then (the handover IR:
`obj.*` instructions, enums, `const.*`, narrow integers, which H cannot read), and **seventy-one passes**, always all of
them, in this order (`passKinds`): the forty-one before the memory legalization (`earlyKinds`: the six of the constref
group (`Group.constrefPasses`), `const_data`, `object_combine`, `obj_out_param`, `obj_byval_abi`, `obj_abi_elide`,
`obj_load_store`, `obj_lower`, `expand_abi`, `prune_funcs`, `evm_legalize`, `evm_legalize_adce`,
`evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`, the twenty-one of the aggregate cleanup
(`Group.aggregatePasses`), `post_validate_prune`), the twenty-five of the memory legalization (`memKinds`:
`legalize_edge_split`, `mem_legalize`, `mem_cleanup` and the twenty-two of the raw memory cleanup
(`Group.rawPasses`, `dead_alloca_trees` and `reuse_terminal_word_buffers` among them)), then `fold_fresh`,
`keccak_words`, `promote_mallocs`, `unit_erasure` and `edge_split` (`preKinds`; the split of critical edges that makes
`source_ir`: S13).  A pass that does not run is in the record with no step, nothing added, dropped or declared, and no
`func_behavior`.  Each pass has the keys `kind`, `func_behavior`, `decls`, `added`, `removed` and `steps` (`passKeys`); a
step lists, as `source_ir` has them, the functions its kind changed, each with its `facts`.

**Rounds and facts.**  A pass that runs in rounds has a step per round (`sccp`: `sccp_prune`, `sccp_fold`, `adce`;
`evm_legalize_adce`, `mem_cleanup`'s `dead_slots`, `mem_adce` and `mem_cfg_cleanup`, ...), and a function a later round
changes again is listed again.  A step's facts have exactly the keys of version 13 (`Parse.factKeys`) and only those of
`stepFactKeys` may be non-empty.  The `ranges` (of `known_bits_simplify` and `range_branch_simplify`), `hoists` (`licm`),
`strength` (`loop_strength_reduce`) and `load_store` (`load_store`) are read into typed records (`OptFacts.FuncFacts`, a malformed
one is a reader error) and carried, per function step, to the `Group.Sub` of the step (`EarlyPass.stepFacts`, `Listed.steps`,
`Group.Sub.facts`); no checker uses them yet.  The other facts are not read, but the `finite_loops` facts of the dead code
eliminations are counted (`EarlyPass.finiteLoops`).  The dead code checker decides
a round on its texts: a round that removes a loop is refused by it, whatever its facts.  `func_behavior` is listed by the passes of
`behaviorKinds` (where they ran): one row per function of the section after the pass.

**The word terminals.**  `evm_return_word` and `evm_revert_bare_word` (`reuse_terminal_word_buffers`; only at `-O1` and `-Os`)
are terminators of H (`HTerm.returnWord`, `HTerm.revertBareWord`): the reader reads them in any text.

**What the record gives.**  The passes are composed over `lowered` pass by pass (`applyEarly`: the output of the last step
that lists a function, the dropped functions gone, the added ones last), and for each pass the functions it lists are
read as they stood before it (`Listed`: the functions of its steps, and for a prune the ones it dropped).  The step of a
pass is `Slot.unread` (with the reason) in the groups and the first sixteen passes when it adds a function (but the clones of
`constref_specialize`, `Clone.Fn`), drops one (but a prune), changes declarations (but `const_data`, `obj_lower`, `evm_legalize`), or lists a text H cannot read; for the
passes from `evm_legalize_adce` to `post_validate_prune` outside the aggregate group, and for the memory
legalization's three, such a record is a reader error (the compiler never does it).  `evm_legalize_adce` has a
`Pre.Changed` per round (`PreSteps.rounds`); `mem_legalize` and every `dead_slots` and `mem_adce` step of `mem_cleanup` are one
composite step (`memLegalize`: the functions they list, as they stood after `legalize_edge_split`); the `mem_cfg_cleanup`
steps are the next (`memCfgCleanup`), and a function with a `dead_slots` or `mem_adce` step after a `mem_cfg_cleanup`
step is an error: the composite step would not be the one that precedes it.  The raw cleanup's passes have no step at
the profile `off`.

The function snapshots are in the handover dialect, which `Parse.parseFuncSnap` (the machine IR's reader) does not read,
so each that is read is read with `H.Parse.parseSnapshot` (`RawSnap.read`): the one function of its text, and no
declaration of any other kind.  Every snapshot is checked for its JSON shape (`parseRawSnap`) and kept as strings
(`EarlyRec`, `MemRec`); `Pre.Rec`, `Mem.Rec`, `H.Object` and the kernel examples do not carry the strings.

`S13.PreSteps.before S'`: from the section `S'` after the seventy-one passes, the functions each of the last five passes
changed as they stood before it, and the section before the last, the edge split, built from `S'`.  The reader checks that
the record is of the section it goes with: it follows each function through the last five passes from its text before
`fold_fresh`, and what the last pass that changed it left, or its text before `fold_fresh` if none did, must be `S'`'s
function of its name.  Nothing here is proved: `S13.check`, `Pre.check`, `Mem.check`, `Early.check`, `Early.Head.check` and
`Early.Front.check` are what make the objects steps.

`S13.objectsOf text`: the records `Early.Front.Rec` (places 0 to 12), `Early.Head.Rec` (13 to 15), `Early.Rec` (16 to 40),
`Mem.Rec` (41 to 65) and `Pre.Rec` (66 to 69), the handover object `h` before the last edge split, and the handover object
`h'` of the sidecar `text`; `h` and `h'` are, section by section, `S13.check`'s arguments.  The record is read strictly: its
`profile` is one the compiler writes (`Parse.profiles`), no function is named twice in it, in a step or in the section's
`source_ir`, no step of any pass lists no function (the writer omits such a step), and (`H.Parse.objectOfSidecar`) no section
is named twice in the sidecar, which has, as its sections and their lowerings, exactly the keys the writer writes for its
version.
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
    let text ← j.getObjValAs? String "text"
    return ({ name := ← j.getObjValAs? String "func", text,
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

/-! ## The passes -/

/-- The six passes of the constref group (places 0 to 5). -/
def constrefKinds : List String := Group.constrefPassNames

/-- The passes `const_data` to `obj_lower`, which come after the constref group: the object passes of the front record. -/
def frontKinds : List String :=
  ["const_data", "object_combine", "obj_out_param", "obj_byval_abi", "obj_abi_elide", "obj_load_store", "obj_lower"]

/-- The three passes whose steps are read into `Early.Head.Rec`, in the order the compiler runs them. -/
def headObjectKinds : List String := ["expand_abi", "prune_funcs", "evm_legalize"]

/-- The passes after `evm_legalize` before the aggregate cleanup (`Early.Rec`). -/
def afterKinds : List String :=
  ["evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup"]

/-- The twenty-one passes of the aggregate cleanup (places 19 to 39). -/
def aggregateKinds : List String := Group.aggregatePassNames

/-- The twenty-two passes of the raw memory cleanup (places 44 to 65). -/
def rawKinds : List String := Group.rawPassNames

/-- The passes of the EVM pipeline before the memory legalization, in the order the compiler runs them (places 0 to 40):
    what a section's record has first. -/
def earlyKinds : List String :=
  constrefKinds ++ frontKinds ++ headObjectKinds ++ afterKinds ++ aggregateKinds ++ ["post_validate_prune"]

/-- The passes of the memory legalization and the raw cleanup after it (places 41 to 65). -/
def memKinds : List String := ["legalize_edge_split", "mem_legalize", "mem_cleanup"] ++ rawKinds

/-- The passes whose steps the reader reads into objects, in the order the compiler runs them: the
    last five a section's record has. -/
def preKinds : List String :=
  ["fold_fresh", "keccak_words", "promote_mallocs", "unit_erasure", "edge_split"]

/-- The twenty-one passes of the aggregate cleanup in version 17 (`const_call_args` at index 8). -/
def aggregateKindsV17 : List String := aggregateKinds.set 8 "const_call_args"

/-- The twenty-three passes of the raw memory cleanup in version 17 (`ordered_store_pairs` at index 18). -/
def rawKindsV17 : List String := Group.rawPassNamesV17

/-- The early passes in version 17. -/
def earlyKindsV17 : List String :=
  constrefKinds ++ frontKinds ++ headObjectKinds ++ afterKinds ++ aggregateKindsV17 ++ ["post_validate_prune"]

/-- The memory legalization and raw cleanup passes in version 17 (places 41 to 66). -/
def memKindsV17 : List String := ["legalize_edge_split", "mem_legalize", "mem_cleanup"] ++ rawKindsV17

/-- All seventy-one passes of a version 16 record, in order. -/
def passKinds : List String := earlyKinds ++ memKinds ++ preKinds

/-- All seventy-two passes of a version 17 record, in order. -/
def passKindsV17 : List String := earlyKindsV17 ++ memKindsV17 ++ preKinds

/-- The pass list for sidecar `version` (71 for v16, 72 for v17). -/
def passKindsFor (version : Nat) : List String :=
  if version ≥ 17 then passKindsV17 else passKinds

/-- The raw cleanup pass list for sidecar `version` (22 for v16, 23 for v17). -/
def rawKindsFor (version : Nat) : List String :=
  if version ≥ 17 then rawKindsV17 else rawKinds

/-- The place of `const_data`. -/
def plConstData : Nat := constrefKinds.length
/-- The place of `obj_lower`. -/
def plObjLower : Nat := plConstData + frontKinds.length - 1
/-- The place of `expand_abi`; `prune_funcs` and `evm_legalize` follow. -/
def plExpandAbi : Nat := plConstData + frontKinds.length
/-- The place of `evm_legalize_adce`; `evm_legalize_cfg_cleanup` and `post_evm_legalize_cfg_cleanup` follow. -/
def plAdce : Nat := plExpandAbi + headObjectKinds.length
/-- The place of the first pass of the aggregate cleanup. -/
def plAggregate : Nat := plAdce + afterKinds.length
/-- The place of `post_validate_prune`. -/
def plPostPrune : Nat := plAggregate + aggregateKinds.length
/-- The place of `legalize_edge_split`; `mem_legalize` and `mem_cleanup` follow. -/
def plEdgeSplit : Nat := plPostPrune + 1
/-- The place of the first pass of the raw memory cleanup. -/
def plRaw : Nat := plEdgeSplit + 3
/-- The place of `fold_fresh`. -/
def plFold : Nat := plRaw + rawKinds.length

/-- The passes that have no step (they only drop functions). -/
def earlyNoStep : List String := ["prune_funcs", "post_validate_prune"]

/-- The passes that list the effects of the functions of the section (`func_behavior`), where they ran. -/
def behaviorKinds : List String :=
  ["dead_arg_elim", "sccp", "cfg_cleanup", "scalar_canonicalize", "gvn", "licm", "load_store",
   "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup", "mem_cleanup", "dead_alloca_trees"]

/-- The passes that run in rounds, and have a step per round: the others have at most one step. -/
def roundKinds : List String :=
  ["evm_legalize_adce", "sccp", "gvn", "licm", "known_bits_simplify", "const_call_args",
    "mem_cleanup", "dead_alloca_trees"]

/-- The kinds of step the pass `kind` has: its own, but the passes that run in rounds have the steps of the machine
    pass whose rounds they are. -/
def stepKinds (kind : String) : List String :=
  match kind with
  | "mem_cleanup" | "dead_alloca_trees" => ["dead_slots", "mem_adce", "mem_cfg_cleanup"]
  | "sccp" => ["sccp_prune", "sccp_fold", "adce", "cfg_cleanup"]
  | "gvn" => ["gvn_prune", "gvn_rewrite"]
  | "licm" => ["licm", "cfg_cleanup"]
  | _ => [kind]

/-- The keys a function step of kind `sk` may have non-empty facts for. -/
def stepFactKeys (sk : String) : List String :=
  match sk with
  | "evm_legalize_adce" | "mem_adce" | "adce" => ["finite_loops"]
  | "gvn_prune" | "gvn_rewrite" => ["known_bits", "gvn"]
  | "known_bits_simplify" => ["known_bits", "ranges", "demanded_bits"]
  | "range_branch_simplify" => ["ranges"]
  | "licm" => ["hoists"]
  | "loop_strength_reduce" => ["strength"]
  | "load_store" => ["load_store"]
  | "sccp_fold" | "sccp_prune" => ["known_bits", "sccp"]
  | "const_call_args" => ["const_args"]
  | _ => []

/-- What a section's record has of the memory legalization, as strings: the functions as they were before it (`lowered`,
    the texts the passes before compose to) and what each pass lists, as the `out` of each function step, in the step's
    order.  `mem_cleanup` has any number of steps, each as its kind (`dead_slots`, `mem_adce` or `mem_cfg_cleanup`) and its
    functions; `rawMemoryCleanup` is the steps of the twenty-two raw cleanup passes, flattened.  The texts are in the dialect
    with aggregates; the ones that go into an object are read (`parsePreSteps`), the others are only kept. -/
structure MemRec where
  lowered : List RawSnap
  legalizeEdgeSplit : List RawSnap
  memLegalize : List RawSnap
  memCleanup : List (String × List RawSnap)
  rawMemoryCleanup : List RawSnap
  deriving Repr

/-- What a pass listed in a section, as the functions stood before it: the functions of its steps, and the functions it
    dropped (a prune); and its steps, each as its kind, the functions it lists as they stood before that step (the output of
    the last earlier step that lists a function, else its text before the pass) and the facts of each function step
    (`OptFacts.FuncFacts`, named by the function, in the step's order), first step first. -/
structure Listed where
  changed : List HFunc
  dropped : List HFunc
  steps : List (String × List HFunc × List OptFacts.FuncFacts) := []
  added : List Clone.Fn := []
  deriving Repr

/-- The declarations the record changes: before `const_data` and `obj_lower` where they changed them, before
    `evm_legalize` where it changed them (`evmBefore`, `some` only then) and after it (`evmAfter`), or the reason the reader
    could not say.  Each is a result, not a reader error: a declaration text the reader cannot read makes that pass's step
    unreadable and no more. -/
structure DeclsInfo where
  constData : Except String (Option Early.Head.Decls)
  objLower : Except String (Option Early.Head.Decls)
  evmBefore : Except String (Option Early.Head.Decls)
  evmAfter : Except String Early.Head.Decls
  deriving Repr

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

/-- One of the first sixty-six passes, as strings: its effects of every function (for the kinds that carry them), the
    declarations after it if it changed them, the functions it added (whole), the names of those it dropped, its steps (as
    their kind and the functions each lists: the `out` of each), the facts of the function steps of each step (`stepFacts`: one
    list per step, in the order of `steps`) and the number of function steps with `finite_loops` facts. -/
structure EarlyPass where
  kind : String
  behavior : Option (List FuncBehavior)
  decls : Option String
  added : List RawSnap
  removed : List String
  steps : List (String × List RawSnap)
  stepFacts : List (List OptFacts.FuncFacts)
  finiteLoops : Nat
  deriving Repr, Inhabited

/-- A section's record of the first sixty-six passes, kept as strings: the declarations of the module and every function
    of the section just after its selection, and the passes.  A later checker of these passes starts here: the object a
    pass's step relates is the one its functions compose to (`applyEarly`), each function as the step before left it; the
    IR is the handover IR with `obj.*`, enums, `const.*` and narrow integers, which H does not read yet. -/
structure EarlyRec where
  startDecls : String
  lowered : List RawSnap
  passes : List EarlyPass
  deriving Repr

/-- A section's record of the passes before the split: the first sixty-six passes as strings and the memory legalization's
    as strings (`MemRec`); for each of them the functions it listed as they stood before it (`listed`: places 0 to 65, `.error`
    for a step the reader could not make an object of; the passes outside the groups and the first sixteen never are);
    the functions each round of `evm_legalize_adce` listed (`rounds`); the composite step of the memory legalization
    (`memLegalize`: the functions `mem_legalize` or any `dead_slots` or `mem_adce` step lists, as they stood after
    `legalize_edge_split`) and its `mem_cfg_cleanup` steps (`memCfgCleanup`: as they stood before their first such step); the
    declarations; every function as it was just before `fold_fresh` (`beforeFold`), and the functions each pass of `preKinds`
    changed, as it left them.  `listed` at `mem_legalize` is the functions of its own step and at `mem_cleanup` empty (its steps are in `memLegalize`
    and `memCfgCleanup`). -/
structure PreSteps where
  early : EarlyRec
  mem : MemRec
  listed : List (Except String Listed)
  rounds : List (List HFunc)
  memLegalize : List HFunc
  memCfgCleanup : List HFunc
  decls : DeclsInfo
  beforeFold : List HFunc
  changed : List (List HFunc)
  deriving Repr

/-- What the pass at place `k` listed (`Listed`), or why the reader could not say. -/
def PreSteps.listedAt (p : PreSteps) (k : Nat) : Except String Listed :=
  p.listed.getD k (.error s!"no pass at place {k}")

/-- The number of function steps with `finite_loops` facts in the passes that carry them: the dead code eliminations. -/
def PreSteps.finiteLoopSteps (p : PreSteps) : Nat := (p.early.passes.map (·.finiteLoops)).foldl (· + ·) 0

/-- The keys of a pass of the record. -/
def passKeys : List String := ["kind", "func_behavior", "decls", "added", "removed", "steps"]

/-- The steps of a pass of the record: at most one, but for the passes of `roundKinds`, of the kinds of `stepKinds kind`, none of which lists no function (the writer omits
    such a step), whose function steps have the facts `stepFactKeys` allows, and no function twice in a step.  Each `out`
    is read by `read`, given what it is a snapshot of.  The steps, each as its kind and the functions it lists, the facts of
    the function steps of each step (`OptFacts.read`: `ranges`, `hoists`, `strength` and `load_store`, the others are not kept)
    and the number of function steps with `finite_loops` facts. -/
def parseSteps {α : Type} (read : String → Json → P α) (name : α → String) (kind : String)
    (pass : Json) (version : Nat := chainVersion) :
    P (List (String × List α) × List (List OptFacts.FuncFacts) × Nat) := do
  let steps := (← pass.getObjValAs? (Array Json) "steps").toList
  unless steps.length ≤ 1 || roundKinds.contains kind do
    throw s!"pre_machine_steps: the pass {kind} has more than one step"
  let parsed ← steps.mapM fun st => do
    Schemas.exactKeys "step" ["kind", "funcs"] st
    let sk ← st.getObjValAs? String "kind"
    unless (stepKinds kind).contains sk do
      throw s!"pre_machine_steps: the step of the pass {kind} is {sk}"
    let outs ← (← st.getObjValAs? (Array Json) "funcs").toList.mapM fun fs => do
      Schemas.exactKeys "function step" ["out", "facts"] fs
      let facts ← parseFacts version (← fs.getObjVal? "facts")
      for (k, _) in facts do
        unless (stepFactKeys sk).contains k do
          throw s!"pre_machine_steps: a function step of {sk} in the pass {kind} has the fact {k}"
      let out ← read s!"pass {kind}" (← fs.getObjVal? "out")
      let optFacts ← (OptFacts.read (name out) facts).mapError
        (s!"pre_machine_steps: a function step of {sk} in the pass {kind}, {name out}: " ++ ·)
      return (out, optFacts, facts.any (·.1 == "finite_loops"))
    if outs.isEmpty then
      throw s!"pre_machine_steps: a step of the pass {kind} lists no function"
    distinctNames s!"{kind} step" (outs.map (name ·.1))
    return ((sk, outs.map (·.1)), outs.map (·.2.1), (outs.filter (·.2.2)).length)
  return (parsed.map (·.1), parsed.map (·.2.1), (parsed.map (·.2.2)).foldl (· + ·) 0)

/-- The keys of a pass and its kind, which must be `kind`. -/
def parsePassHead (kind : String) (pass : Json) : P Unit := do
  Schemas.exactKeys "pass" passKeys pass
  let k ← pass.getObjValAs? String "kind"
  unless k == kind do throw s!"pre_machine_steps: the pass {k} stands where {kind} belongs"

/-- One pass of the last five, which must be the pass `kind`: no `func_behavior`, no `decls`, nothing added or removed, and
    its steps (`parseSteps`, which allow no facts for them). -/
def parsePass {α : Type} (read : String → Json → P α) (name : α → String) (kind : String)
    (pass : Json) (version : Nat := chainVersion) : P (List (String × List α)) := do
  parsePassHead kind pass
  unless (← pass.getObjVal? "func_behavior") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has func_behavior"
  unless (← pass.getObjVal? "decls") matches .null do
    throw s!"pre_machine_steps: the pass {kind} has decls"
  unless (← pass.getObjValAs? (Array Json) "added").isEmpty && (← pass.getObjValAs? (Array Json) "removed").isEmpty do
    throw s!"pre_machine_steps: the pass {kind} adds or drops a function"
  return (← parseSteps read name kind pass version).1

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

/-- One of the first sixty-six passes, which must be the pass `kind`: `func_behavior` null or, for the kinds of
    `behaviorKinds`, rows, `decls` null or a string, the functions it adds (whole snapshots, each once) and the names it
    drops (each once), and its steps (`parseSteps`; none for the two prunes). -/
def parseEarlyPass (kind : String) (pass : Json) (version : Nat := chainVersion) : P EarlyPass := do
  parsePassHead kind pass
  let behavior ← match (← pass.getObjVal? "func_behavior") with
    | .null => pure none
    | j =>
      unless behaviorKinds.contains kind do throw s!"pre_machine_steps: the pass {kind} has func_behavior"
      some <$> parseBehavior kind j
  let decls ← match (← pass.getObjVal? "decls") with
    | .null => pure none
    | .str d => pure (some d)
    | _ => throw s!"pre_machine_steps: the decls of the pass {kind} are not a string"
  let added ← (← pass.getObjValAs? (Array Json) "added").toList.mapM (parseRawSnap s!"pass {kind}, added")
  distinctNames s!"{kind} added" (added.map (·.name))
  let removed ← pass.getObjValAs? (List String) "removed"
  distinctNames s!"{kind} removed" removed
  let (steps, stepFacts, finiteLoops) ← parseSteps parseRawSnap (·.name) kind pass version
  if earlyNoStep.contains kind && !steps.isEmpty then
    throw s!"pre_machine_steps: the pass {kind} has a step"
  return { kind, behavior, decls, added, removed, steps, stepFacts, finiteLoops }

/-- The functions after a pass, from those before it, each with where its text comes from: the functions its steps list
    have the text of the last step that lists them, the dropped ones are gone and the added ones come last.  An error if a
    step lists a function that does not exist before the pass or that the pass also drops, if it drops one that does not
    exist or adds one that does, or if its `func_behavior` does not name exactly the functions after it. -/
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
  let sks := (p.steps.flatMap fun (sk, outs) => outs.map (sk, ·)).reverse
  let after := (cur.filter fun (g, _) => !p.removed.contains g.name).map fun (g, w) =>
    match sks.find? (·.2.name == g.name) with
    | some (sk, o) => (o, s!"pass {kind}, step {sk}")
    | none => (g, w)
  let after := after ++ p.added.map (·, s!"pass {kind}, added")
  if let some rows := p.behavior then
    unless rows.length == after.length && after.all fun (g, _) => rows.any (·.func == g.name) do
      throw s!"pre_machine_steps: the func_behavior of the pass {kind} does not name the functions of the section"
  return after

/-- The texts of the functions after a pass, from the texts before it: each function the pass lists
    (in one of its steps) has the text of its listing, as the step of the pass that gave it.  An
    error if a function a pass lists has no `lowered` text. -/
def followPass (kind : String) (steps : List (String × List RawSnap)) (cur : List (RawSnap × String)) :
    P (List (RawSnap × String)) :=
  steps.foldlM (init := cur) fun cur (sk, outs) => outs.foldlM (init := cur) fun cur o => do
    unless cur.any (·.1.name == o.name) do
      throw s!"{o.name}: a function of the pass {kind} with no `lowered` text"
    return cur.map fun (g, w) => if g.name == o.name then (o, s!"pass {kind}, step {sk}") else (g, w)

/-- The names of the functions the steps list. -/
def stepNames (steps : List (String × List RawSnap)) : List String := steps.flatMap (·.2.map (·.name))

/-- The functions of `cur` named in `names`, read as they stood before the pass `kind`, in the order of `cur`: an error says
    the pass, where the text comes from and which function.  `table` is the struct table of the declarations before the
    pass (the passes before `expand_abi` have enums). -/
def readNames (kind : String) (cur : List (RawSnap × String)) (names : List String)
    (table : List (String × List Ty) := []) : P (List HFunc) :=
  (cur.filter (names.contains ·.1.name)).mapM fun (s, w) => s.read s!"the text before {kind}, from {w}" table

/-- What a pass of a group or of the first sixteen listed, as it stood before it, or why the reader could not say: a pass
    that adds a function (but the clones of `constref_specialize`, named `<orig>__constref_a<arg>_g<global>`), drops one (but a
    prune), changes the declarations (but `const_data`, `obj_lower` and `evm_legalize`), has a `decls` text the reader cannot
    read, or lists a text H cannot read. -/
def softListed (p : EarlyPass) (cur : List (RawSnap × String)) (table : List (String × List Ty)) :
    Except String Listed := do
  unless p.kind == "constref_specialize" || p.added.isEmpty do throw s!"the pass {p.kind} adds a function"
  unless p.kind == "prune_funcs" || p.removed.isEmpty do throw s!"the pass {p.kind} drops a function"
  unless ["const_data", "obj_lower", "evm_legalize"].contains p.kind || p.decls.isNone do
    throw s!"the pass {p.kind} changes the declarations"
  if let some t := p.decls then
    discard <| (parseDeclsText t).mapError (s!"the declarations after {p.kind}: " ++ ·)
  let mut step := cur
  let mut steps : List (String × List HFunc × List OptFacts.FuncFacts) := []
  for ((sk, outs), facts) in p.steps.zip p.stepFacts do
    steps := steps ++ [(sk, ← readNames p.kind step (outs.map (·.name)) table, facts)]
    step := step.map fun (g, w) => match outs.find? (·.name == g.name) with
      | some o => (o, s!"pass {p.kind}, step {sk}")
      | none => (g, w)
  return ⟨← readNames p.kind cur (stepNames p.steps) table,
    ← readNames p.kind cur (if p.kind == "prune_funcs" then p.removed else []) table, steps,
    ← p.added.mapM fun a => Clone.parseFn a.name⟩

/-- A pass outside the groups and the first sixteen declares nothing, adds no function and drops none (but
    `post_validate_prune`): the compiler never does it, so such a record is a reader error. -/
def checkHard (p : EarlyPass) : P Unit := do
  if p.decls.isSome then throw s!"pre_machine_steps: the pass {p.kind} changes the declarations"
  unless p.added.isEmpty do throw s!"pre_machine_steps: the pass {p.kind} adds a function"
  unless p.kind == "post_validate_prune" || p.removed.isEmpty do
    throw s!"pre_machine_steps: the pass {p.kind} drops a function"

/-- What a pass outside the groups and the first sixteen listed, as it stood before it (`checkHard` has been asked of the
    pass): a text H cannot read is a reader error. -/
def hardListed (p : EarlyPass) (cur : List (RawSnap × String)) : P Listed := do
  return { changed := ← readNames p.kind cur (stepNames p.steps),
           dropped := ← readNames p.kind cur (if p.kind == "post_validate_prune" then p.removed else []) }

/-- A section's record, as sidecar version 13 writes it (`pre_machine_steps`): a `profile` of
    `profiles`, the declarations (`start_decls`), the functions as they were (`lowered`, each once) and exactly the passes
    of `passKinds` in this order, each as `parseEarlyPass` or `parsePass` reads it; the raw cleanup's have no step at the
    profile `off`, where the compiler does not run them.  The function snapshots of the first sixty-six passes are read for
    their shape and kept (`parseRawSnap`); the passes are composed over `lowered` (`applyEarly`), and the texts that go into
    an object are read, each with `RawSnap.read` and an error that says which pass the text is the one before, where it
    comes from and which function (`softListed`, `hardListed`): the text before `fold_fresh` of every function, where the
    last five passes start, and those of the functions each pass lists, as they stood before it.  A function with a
    `dead_slots` or `mem_adce` step after a `mem_cfg_cleanup` step is an error.  An error if a function a pass lists has no
    earlier text, or a text that is read is not one `RawSnap.read` reads. -/
def parsePreSteps (j : Json) (version : Nat := chainVersion) : P PreSteps := do
  Schemas.exactKeys "pre_machine_steps" ["profile", "start_decls", "lowered", "passes"] j
  let profile ← parseProfile "pre_machine_steps" j
  let startDecls ← j.getObjValAs? String "start_decls"
  -- the enums the texts before `obj_lower` name are those of `start_decls` (no pass adds one)
  let table := ((parseDeclsText startDecls).toOption.map (·.structs)).getD []
  let lowered ← (← j.getObjValAs? (Array Json) "lowered").toList.mapM (parseRawSnap "lowered")
  distinctNames "lowered" (lowered.map (·.name))
  let pk := passKindsFor version
  let plFoldV := plRaw + (rawKindsFor version).length
  let passes := (← j.getObjValAs? (Array Json) "passes").toList
  unless passes.length == pk.length do
    throw s!"pre_machine_steps: {passes.length} passes, not {pk.length}"
  let (earlyPasses, prePasses) := passes.splitAt plFoldV
  let ps ← ((pk.take plFoldV).zip earlyPasses).mapM fun (kind, pass) => parseEarlyPass kind pass version
  let changed ← (preKinds.zip prePasses).mapM fun (kind, pass) => do
    return (← parsePass parseSnap (·.name) kind pass version).flatMap (·.2)
  if profile == "off" then
    for p in ps.drop plRaw do
      unless p.steps.isEmpty do throw s!"pre_machine_steps: the pass {p.kind} has a step at the profile off"
  -- the functions before each pass, with where their texts come from
  -- the passes outside the groups and the first sixteen are strict (`checkHard`): the passes from `evm_legalize_adce` to
  -- `post_validate_prune` but the aggregate cleanup, and the three of the memory legalization
  let isHard (k : Nat) : Bool :=
    plAdce ≤ k && k < plAggregate || k == plPostPrune || plEdgeSplit ≤ k && k < plRaw
  let mut cur := lowered.map (·, "lowered")
  let mut curs : List (List (RawSnap × String)) := []
  for (p, k) in ps.zipIdx do
    curs := curs ++ [cur]
    cur ← applyEarly p cur
    if isHard k then checkHard p
  -- no function has a statement step after a `mem_cfg_cleanup` step, so that the statement steps
  -- (the composite step) are the ones before the `mem_cfg_cleanup` steps for every function
  let mc := (ps.getD (plEdgeSplit + 2) default).steps
  let mut cfgSeen : List String := []
  for (sk, outs) in mc do
    for o in outs do
      if sk == "mem_cfg_cleanup" then cfgSeen := o.name :: cfgSeen
      else if cfgSeen.contains o.name then
        throw s!"pre_machine_steps: {o.name}: a {sk} step after a mem_cfg_cleanup step"
  let (mcCfg, mcStmt) := mc.partition (·.1 == "mem_cfg_cleanup")
  let textsBefore (k : Nat) := curs.getD k []
  -- the dead code elimination after `evm_legalize`: the functions each round lists, as they stood before it
  let mut roundCur := textsBefore plAdce
  let mut rounds : List (List HFunc) := []
  for (sk, outs) in (ps.getD plAdce default).steps do
    rounds := rounds ++ [← readNames "evm_legalize_adce" roundCur (outs.map (·.name))]
    roundCur := roundCur.map fun (g, w) =>
      match outs.find? (·.name == g.name) with
      | some o => (o, s!"pass evm_legalize_adce, step {sk}")
      | none => (g, w)
  let mut listed : List (Except String Listed) := []
  for (p, k) in ps.zipIdx do
    if k == plEdgeSplit + 2 then
      -- `mem_cleanup`'s steps are in the composite step and `memCfgCleanup`: the texts between its steps are not read
      listed := listed ++ [.ok { changed := [], dropped := [] }]
    else if isHard k then
      let l ← hardListed p (textsBefore k)
      listed := listed ++ [.ok l]
    else
      listed := listed ++ [softListed p (textsBefore k) (if k ≤ plObjLower then table else [])]
  -- the composite step: `mem_legalize` and every `dead_slots` and `mem_adce` step, as they stood after `legalize_edge_split`
  let memLegalize ← readNames "mem_legalize" (textsBefore (plEdgeSplit + 1))
    (stepNames (ps.getD (plEdgeSplit + 1) default).steps ++ stepNames mcStmt)
  let s₃ ← followPass "mem_cleanup" mcStmt (textsBefore (plEdgeSplit + 2))
  let memCfgCleanup ← readNames "mem_cfg_cleanup" s₃ (stepNames mcCfg)
  let beforeFold ← cur.mapM fun (s, w) => s.read s!"the text before fold_fresh, from {w}"
  let lastDecls (k : Nat) : String := ((ps.take k).filterMap (·.decls)).getLast?.getD startDecls
  let declsBefore (k : Nat) : Except String (Option Early.Head.Decls) :=
    if (ps.getD k default).decls.isSome then some <$> parseDeclsText (lastDecls k) else .ok none
  let plEvm := plExpandAbi + 2
  let decls : DeclsInfo :=
    { constData := declsBefore plConstData, objLower := declsBefore plObjLower, evmBefore := declsBefore plEvm,
      evmAfter := parseDeclsText (((ps.getD plEvm default).decls).getD (lastDecls plEvm)) }
  let outsOf (k : Nat) : List RawSnap := (ps.getD k default).steps.flatMap (·.2)
  return { early := ⟨startDecls, lowered, ps⟩,
           mem := ⟨(textsBefore plEdgeSplit).map (·.1), outsOf plEdgeSplit, outsOf (plEdgeSplit + 1),
             (ps.getD (plEdgeSplit + 2) default).steps, (ps.drop plRaw).flatMap (·.steps.flatMap (·.2))⟩,
           listed, rounds, memLegalize, memCfgCleanup, decls, beforeFold, changed }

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

/-- The text of a sidecar has the same text in `ir` and in `ir_unoptimized` (the module before the optimizer): decidable,
    and false for a text that is not a sidecar.  At `-O0` the compiler runs no optimization, so the two are the same. -/
def irIsUnoptimized (text : String) : Bool :=
  match Json.parse text with
  | .error _ => false
  | .ok j =>
    match j.getObjValAs? String "ir", j.getObjValAs? String "ir_unoptimized" with
    | .ok a, .ok b => a == b
    | _, _ => false

/-- The step of the pass at place `k` of both sections, from what it listed: `.unread` with the reason (`init:` or `runtime:`
    first) when either section's reader could not say. -/
def bothSections {α : Type} (pi pr : PreSteps) (f : PreSteps → Except String α) : Except String (α × α) := do
  let i ← (f pi).mapError ("init: " ++ ·)
  let r ← (f pr).mapError ("runtime: " ++ ·)
  return (i, r)

/-- The records of the passes before the last edge split, from the sidecar `text` of version 13: `Early.Front.Rec` (places
    0 to 12), `Early.Head.Rec` (13 to 15), `Early.Rec` (16 to 40), `Mem.Rec` (41 to 65), `Pre.Rec` (66 to 69), the handover
    object `h` before the last edge split and the handover object `h'` of the sidecar (`H.Parse.objectOfSidecar`), as
    `(f, d, e, m, r, h, h')`: `h` is `h'` with, in each section, the functions the split changed as they were
    (`PreSteps.before`), `r` has the other four passes' functions as they were, `m` the functions of the memory
    legalization's steps as they were (`PreSteps.memLegalize`, `memCfgCleanup`, `listed`; the group's steps are `Group.Step`s),
    `e` the functions of the passes after `evm_legalize` as they were (the rounds of the dead code elimination, the
    cleanups, the aggregate group, the dropped ones for the prune), `d` the three passes before them (`Early.Head.Rec`) and
    `f` the thirteen before (`Early.Front.Rec`), whose steps may be unread.  The raw texts of the passes
    (`PreSteps.early`, `PreSteps.mem`) are read and checked for their shape, and not returned; the object
    `Mem.Rec.before m (r.before h)` is checked to be the one the early record composes to (`checkFuncsOf`).  -/
def objectsOf (text : String) :
    P (Early.Front.Rec × Early.Head.Rec × Early.Rec × Mem.Rec × Pre.Rec × H.Object × H.Object) := do
  let json ← Json.parse text
  let version ← json.getObjValAs? Nat "version"
  unless isChainVersion version do
    throw s!"sidecar version {version}: no record of the {passKinds.length} passes before the edge split"
  let h' ← H.Parse.objectOfSidecar text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let before (name : String) (S' : HSection) :
      P (PreSteps × List (List HFunc) × HSection) := do
    let some s := sections.find? (fun s => match s.getObjValAs? String "name" with | .ok n => n == name | _ => false)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps") version
    let (ins, S) ← (pre.before S').mapError (s!"{name}: " ++ ·)
    -- the declarations after `evm_legalize` are the section's.  A `decls` text the reader cannot read makes the step that
    -- wrote it unread (`parsePreSteps`), so none is skipped here but `start_decls`, which `checkFrontEnd` reads
    if let .ok d := pre.decls.evmAfter then
      unless d == Early.Head.Decls.ofModule S'.module do
        throw s!"{name}: the declarations after evm_legalize are not the section's"
    return (pre, ins, S)
  let (preInit, insInit, init) ← before "init" h'.init
  let (preRuntime, insRuntime, runtime) ← before "runtime" h'.runtime
  let (endInit, endRuntime) := (preInit.mem.lowered, preRuntime.mem.lowered)
  let both {α : Type} (f : PreSteps → Except String α) := bothSections preInit preRuntime f
  let pass (i : Nat) : Pre.Changed := ⟨insInit.getD i [], insRuntime.getD i []⟩
  let slot {α : Type} (x : Except String α) : Early.Head.Slot α :=
    match x with
    | .ok a => .step a
    | .error e => .unread e
  -- the functions a pass listed, in both sections
  let changedAt (k : Nat) : Except String Pre.Changed :=
    (both fun p => (·.changed) <$> p.listedAt k).map fun (i, r) => ⟨i, r⟩
  let droppedAt (k : Nat) : Except String Prune.Dropped :=
    (both fun p => (·.dropped) <$> p.listedAt k).map fun (i, r) => ⟨i, r⟩
  let declsOf (k : Nat) (f : DeclsInfo → Except String (Option Early.Head.Decls)) :
      Except String Early.Head.DChanged := do
    let c ← changedAt k
    let (di, dr) ← both (f ·.decls)
    return ⟨c, di, dr⟩
  -- the steps of a group's pass: each step of the constructor section, then each of the runtime's (a step changes one
  -- section, and the sections do not depend on each other)
  let groupAt (k : Nat) : Group.Step :=
    slot (do
      let (i, r) ← both fun p => p.listedAt k
      let steps := i.steps.map (fun (sk, fs, ff) => (⟨sk, ⟨fs, []⟩, { init := ff }⟩ : Group.Sub)) ++
        r.steps.map fun (sk, fs, ff) => (⟨sk, ⟨[], fs⟩, { runtime := ff }⟩ : Group.Sub)
      return ⟨steps, ⟨i.dropped, r.dropped⟩, ⟨i.added, r.added⟩⟩)
  -- the passes whose reader errors are not unread steps (`hardListed`) are always `.ok`
  let hardAt (k : Nat) : P Pre.Changed := changedAt k
  let hardPrune (k : Nat) : P Prune.Dropped := droppedAt k
  let group (first : Nat) (kinds : List String) : List Group.Step :=
    (kinds.zipIdx first).map fun (_, k) => groupAt k
  let d : Early.Head.Rec :=
    ⟨slot (changedAt plExpandAbi), slot (droppedAt (plExpandAbi + 1)),
      slot (declsOf (plExpandAbi + 2) (·.evmBefore))⟩
  let fr : Early.Front.Rec :=
    ⟨group 0 constrefKinds, slot (declsOf plConstData (·.constData)), slot (changedAt (plConstData + 1)),
      slot (changedAt (plConstData + 2)), slot (changedAt (plConstData + 3)), slot (changedAt (plConstData + 4)),
      slot (changedAt (plConstData + 5)), slot (declsOf plObjLower (·.objLower))⟩
  -- a section with fewer rounds than the other has empty rounds at the end
  let rounds : List Pre.Changed :=
    (List.range (max preInit.rounds.length preRuntime.rounds.length)).map fun i =>
      ⟨preInit.rounds.getD i [], preRuntime.rounds.getD i []⟩
  let e : Early.Rec :=
    ⟨rounds, ← hardAt (plAdce + 1), ← hardAt (plAdce + 2), group plAggregate aggregateKinds, ← hardPrune plPostPrune⟩
  let m : Mem.Rec :=
    ⟨← hardAt plEdgeSplit, ⟨preInit.memLegalize, preRuntime.memLegalize⟩,
      ⟨preInit.memCfgCleanup, preRuntime.memCfgCleanup⟩, group plRaw (rawKindsFor version)⟩
  let r : Pre.Rec :=
    { foldFresh := pass 0, keccakWords := pass 1, promoteMallocs := pass 2, unitErasure := pass 3 }
  let h : H.Object := ⟨init, runtime⟩
  let hEnd := m.before (r.before h)
  checkFuncsOf "init" "the object before the memory legalization" "the early record" hEnd.init endInit
  checkFuncsOf "runtime" "the object before the memory legalization" "the early record" hEnd.runtime endRuntime
  -- the front record ends at what the sidecar starts from, when it is an object
  let allRead {α : Type} (x : Early.Head.Slot α) : Bool := match x with | .step _ => true | .unread _ => false
  if fr.constref.all allRead && allRead fr.constData && allRead fr.objectCombine && allRead fr.objOutParam &&
      allRead fr.objByvalAbi && allRead fr.objAbiElide && allRead fr.objLoadStore && allRead fr.objLower &&
      allRead d.expandAbi && allRead d.pruneFuncs && allRead d.evmLegalize then
    let hFront := fr.before (d.before (e.before hEnd))
    checkFrontEnd "init" hFront.init preInit.early.lowered preInit.early.startDecls
    checkFrontEnd "runtime" hFront.runtime preRuntime.early.lowered preRuntime.early.startDecls
  return (fr, d, e, m, r, h, h')

end Fe.Sonatina.Stage3.Place.S13
