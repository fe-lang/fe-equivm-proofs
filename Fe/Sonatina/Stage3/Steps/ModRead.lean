import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.Stage3.Steps.ModText
import Fe.Sonatina.Stage3.Steps.S13Read

/-!
# Reading the compile's profile and the module optimizer's record (sidecar version 16, `s4/modsteps`)

Version 14 of the sidecar added two top-level keys (`Parse.sidecarKeys`), version 15 the profile's pass gates, and
version 16 six more of them:

- `profile`: the whole `Profile` the compile ran with (`s4/profile/HANDOFF.md`, item 5).  `readProfile` reads it strictly:
  the switches a lint can compare with the records (`name`, `level`, the module schedule `module.steps`, the eleven gates
  of `passes`: `return_data_size_bound`, `object_module_facts`, `scalarize_module_facts`, `sccp_removes_dead_calls`,
  `gvn_merges_calls`, `gvn_merges_object_reads`, `object_noalias_roots`, and the byte length bounds `calldata_size_bound`,
  `code_size_bound`, `ext_code_size_bound` and `msize_bound`, each a `u64` or `null` (`s4/cutover/HANDOFF-RUST.md` §2,
  `s4/passes/calldata-bound.md` §7), `late_cleanup` and the twelve switches) are typed and
  checked against the values the compiler writes; the configuration no checker reads (`module.inliner`,
  `module.keep_tail_callee_args`, `stackify_search`, `immediates`) is kept as uninterpreted JSON (`Profile.config`).
- `module_steps`: the record of the module optimizer (`s4/modsteps/HANDOFF-RUST.md`, "The format"), one entry per pass of
  the schedule, `fold_fresh` first, each with its steps, the functions it removed or added and its declarations if it
  changed them.

`recordOf text` replays the record on the texts (`ModText`): from `ir_unoptimized`, each function step changes the text of
one function, by its line edits or, for an inlined call, by `ModText.rebuild` from the caller, the callee's current text and
the site.  The replay must end at `ir`: the declarations, the functions in order and their texts, and the objects; else the
reader refuses, naming the pass that last changed the function that differs.  The value it gives is `ModOpt.Rec`, one
`ModOpt.Pass` per entry, named by its kind:

- a step of kind `S` is a `Group.Sub` of kind `S` listing, in both sections (the two sections of `Object.ofModule` hold the
  same module), each function it changed as it stood before the step, read by `H.Parse.parseSnapshot` with the module's
  struct table, with its facts (`OptFacts.read`, the same facts as the section record's, `S13.stepFactKeys`);
- the functions a pass removed are its `dropped` functions, in both sections, as they stood when it removed them;
- an `inline` pass is one step of kind `inline` (`s4/inline/DESIGN.md` §1.1): the functions its sites changed that are still
  there after it (`L`), as they stood before it, its sites in the record's order (`OptFacts.InlineSite`, in
  `SubFacts.sites`), and as dropped functions the drops of the next `dead_func_elim`, moved into it as they stood before it
  (`moveDrops`, design C-4 (b)); that `dead_func_elim` then records nothing, and the passes in between no longer list them;
- a pass that changes the declarations, adds a function, lists a text H cannot read, has a step `inline_diff` or a site whose
  result is no operand of H is `Slot.unread`, with the reason: `ModOpt.check` refuses it unless the pass changed nothing.

The reader is not trusted: `ModOpt.check_sound` holds for any record, and a record the reader made wrongly can only be
refused.  It is exact all the same, so that a refusal means what it says.
-/

namespace Fe.Sonatina.Stage3.Place.ModRead

open Lean Fe.Sonatina Fe.Sonatina.Parse Fe.Sonatina.Steps Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ModOpt
  Fe.Sonatina.Stage3.Place.ModText

/-! ## The profile -/

/-- A step of the profile's module schedule: its kind and, for `func_passes`, its passes in order. -/
structure ScheduleStep where
  kind : String
  passes : List String
  deriving Repr, DecidableEq

/-- The compile's profile: the switches, typed, and the configuration no checker reads, as JSON (`config`: `module.inliner`,
    `module.keep_tail_callee_args`, `stackify_search`, `immediates`, by these names). -/
structure Profile where
  name : String
  level : String
  steps : List ScheduleStep
  returnDataSizeBound : Bool
  objectModuleFacts : Bool
  scalarizeModuleFacts : Bool
  sccpRemovesDeadCalls : Bool
  gvnMergesCalls : Bool
  gvnMergesObjectReads : Bool
  objectNoaliasRoots : Bool
  /-- The largest calldata size, running code size, other account's code size and memory size, in bytes, that the range
      analysis assumes, or none. -/
  calldataSizeBound : Option Nat
  codeSizeBound : Option Nat
  extCodeSizeBound : Option Nat
  msizeBound : Option Nat
  lateCleanup : String
  /-- The twelve switches of `switchKeys`, by name, in that order. -/
  switches : List (String × Bool)
  config : List (String × Json)

/-- The names of the profiles the compiler writes. -/
def profileNames : List String := ["O0", "O1", "Os", "O2", "verified"]

/-- The levels. -/
def levels : List String := ["O0", "O1", "Os", "O2"]

/-- The kinds of a step of the module schedule (Sonatina's `Step::as_str`). -/
def scheduleStepKinds : List String := ["inline", "func_passes", "dead_arg_elim", "promote_object_args", "dead_func_elim"]

/-- The switches of a profile, each deciding whether passes of the section or machine record may change anything. -/
def switchKeys : List String :=
  ["constref_specialization", "object_combine", "object_abi_cleanup", "aggregate_cleanup", "post_legalize_cfg_cleanup",
   "raw_memory_cleanup", "malloc_promotion", "free_ptr_restore", "machine_round", "fallthrough_layout",
   "late_block_merge", "section_merge"]

/-- The profile of a sidecar, from its key `profile`: exactly the keys the writer writes, at each level. -/
def readProfile (j : Json) : Except String Profile := (do
  Schemas.exactKeys "profile"
    (["name", "level", "module", "passes", "late_cleanup", "stackify_search", "immediates"] ++ switchKeys) j
  let name ← j.getObjValAs? String "name"
  unless profileNames.contains name do throw s!"the name {name} is not one of {profileNames}"
  let level ← j.getObjValAs? String "level"
  unless levels.contains level do throw s!"the level {level} is not one of {levels}"
  let m ← j.getObjVal? "module"
  Schemas.exactKeys "module" ["steps", "inliner", "keep_tail_callee_args"] m
  let steps ← (← m.getObjValAs? (Array Json) "steps").toList.mapM fun s => do
    Schemas.exactKeys "module step" ["kind", "passes"] s
    let kind ← s.getObjValAs? String "kind"
    unless scheduleStepKinds.contains kind do throw s!"the module step {kind} is not one of {scheduleStepKinds}"
    let passes ← s.getObjValAs? (List String) "passes"
    unless kind == "func_passes" || passes.isEmpty do throw s!"the module step {kind} has passes"
    return ({ kind, passes } : ScheduleStep)
  let ps ← j.getObjVal? "passes"
  Schemas.exactKeys "passes"
    ["return_data_size_bound", "object_module_facts", "scalarize_module_facts", "sccp_removes_dead_calls",
     "gvn_merges_calls", "gvn_merges_object_reads", "object_noalias_roots", "calldata_size_bound", "code_size_bound",
     "ext_code_size_bound", "msize_bound"] ps
  let bound (k : String) : Except String (Option Nat) := do
    let b ← ps.getObjValAs? (Option Nat) k
    unless b.all (· < 2 ^ 64) do throw s!"the bound {k} is not below 2^64"
    return b
  let lateCleanup ← j.getObjValAs? String "late_cleanup"
  unless Parse.profiles.contains lateCleanup do throw s!"the late cleanup {lateCleanup} is not one of {Parse.profiles}"
  let switches ← switchKeys.mapM fun k => return (k, ← j.getObjValAs? Bool k)
  return { name, level, steps, lateCleanup, switches,
           returnDataSizeBound := ← ps.getObjValAs? Bool "return_data_size_bound"
           objectModuleFacts := ← ps.getObjValAs? Bool "object_module_facts"
           scalarizeModuleFacts := ← ps.getObjValAs? Bool "scalarize_module_facts"
           sccpRemovesDeadCalls := ← ps.getObjValAs? Bool "sccp_removes_dead_calls"
           gvnMergesCalls := ← ps.getObjValAs? Bool "gvn_merges_calls"
           gvnMergesObjectReads := ← ps.getObjValAs? Bool "gvn_merges_object_reads"
           objectNoaliasRoots := ← ps.getObjValAs? Bool "object_noalias_roots"
           calldataSizeBound := ← bound "calldata_size_bound"
           codeSizeBound := ← bound "code_size_bound"
           extCodeSizeBound := ← bound "ext_code_size_bound"
           msizeBound := ← bound "msize_bound"
           config := [("module.inliner", ← m.getObjVal? "inliner"),
                      ("module.keep_tail_callee_args", ← m.getObjVal? "keep_tail_callee_args"),
                      ("stackify_search", ← j.getObjVal? "stackify_search"), ("immediates", ← j.getObjVal? "immediates")] }
    : Except String Profile).mapError ("profile: " ++ ·)

/-- The kinds of the passes the module record lists for the profile's schedule: `fold_fresh`, then one per step of the
    schedule, a `func_passes` step one per pass. -/
def Profile.passKinds (p : Profile) : List String :=
  "fold_fresh" :: p.steps.flatMap fun s => if s.kind == "func_passes" then s.passes else [s.kind]

/-! ## The record of the module optimizer -/

/-- The step kinds of an inlined call. -/
def inlineStepKinds : List String := ["inline_trivial", "inline_full", "inline_diff"]

/-- The kinds of step the pass `kind` may have. -/
def modStepKinds (kind : String) : List String :=
  if kind == "inline" then inlineStepKinds else if kind == "dead_func_elim" then [] else S13.stepKinds kind

/-- A natural number of the JSON. -/
def jnat (what : String) (j : Json) : Except String Nat :=
  match j.getNat? with
  | .ok n => pure n
  | .error _ => throw s!"{what}: not a natural number: {j.compress}"

/-- The runs `[[c, n, len], ...]` of a site. -/
def jruns (what : String) (j : Json) : Except String (List (Nat × Nat × Nat)) := do
  (← j.getArr?).toList.mapM fun r => do
    let #[c, n, len] := (← r.getArr?) | throw s!"{what}: a run that is not three numbers: {r.compress}"
    return (← jnat what c, ← jnat what n, ← jnat what len)

/-- A site of an inlined call, `[CALLEE, BLOCK, INDEX, SHAPE, BLOCKS, VALUES, CONT, RETURNS, RESULTS]`. -/
def readSite (j : Json) : Except String Site := do
  let #[callee, block, index, shape, blocks, values, cont, returns, results] := (← j.getArr?)
    | throw s!"a site that is not nine entries: {j.compress}"
  let shape ← shape.getStr?
  unless ["remove", "splice", "splice_term", "full"].contains shape do throw s!"the site's shape {shape}"
  return { callee := ← callee.getStr?, block := ← jnat "BLOCK" block, index := ← jnat "INDEX" index, shape,
           blocks := ← jruns "BLOCKS" blocks, values := ← jruns "VALUES" values,
           cont := ← match cont with | .null => pure none | c => some <$> jnat "CONT" c,
           returns := ← (← returns.getArr?).toList.mapM (jnat "RETURNS"),
           results := ← (← results.getArr?).toList.mapM (·.getStr?) }

/-- The edits `[[START, REMOVED, INSERTED], ...]` of a function step. -/
def readEdits (j : Json) : Except String (List (Nat × Nat × String)) := do
  (← j.getArr?).toList.mapM fun e => do
    let #[s, r, t] := (← e.getArr?) | throw s!"an edit that is not three entries: {e.compress}"
    return (← jnat "START" s, ← jnat "REMOVED" r, ← t.getStr?)

/-- How one function step changes its function: by line edits (with its facts), or by an inlined call. -/
inductive Change where
  | edits (edits : List (Nat × Nat × String)) (facts : List (String × String))
  | inline (site : Site)
  | inlineDiff (edits : List (Nat × Nat × String)) (site : Site)
  deriving Inhabited

/-- One function step of a step of kind `sk` of the pass `kind`: the function and its change. -/
def readFunc (version : Nat) (kind sk : String) (j : Json) : Except String (String × Change) := do
  let func ← j.getObjValAs? String "func"
  (do
    if sk == "inline_trivial" || sk == "inline_full" then
      Schemas.exactKeys "function step" ["func", "inline"] j
      return (func, .inline (← readSite (← j.getObjVal? "inline")))
    else if sk == "inline_diff" then
      Schemas.exactKeys "function step" ["func", "edits", "inline"] j
      return (func, .inlineDiff (← readEdits (← j.getObjVal? "edits")) (← readSite (← j.getObjVal? "inline")))
    else
      Schemas.exactKeys "function step" ["func", "edits", "facts"] j
      let facts ← parseFacts version (← j.getObjVal? "facts")
      for (k, _) in facts do
        unless (S13.stepFactKeys sk).contains k do throw s!"a function step of {sk} has the fact {k}"
      return (func, .edits (← readEdits (← j.getObjVal? "edits")) facts) : Except String (String × Change)).mapError
    (s!"%{func}: " ++ ·)

/-- One pass of the record, as read: its kind, its declarations if it changed them, the functions it added (name and text)
    and removed, and its steps, each its kind and its function steps. -/
structure PassJson where
  kind : String
  decls : Option String
  added : List (String × String)
  removed : List String
  steps : List (String × List (String × Change))
  deriving Inhabited

/-- The names of a list are distinct. -/
def distinct (what : String) (names : List String) : Except String Unit := do
  let mut seen : List String := []
  for n in names do
    if seen.contains n then throw s!"{what}: {n} twice"
    seen := n :: seen

def readPass (version : Nat := chainVersion) (j : Json) : Except String PassJson := do
  Schemas.exactKeys "pass" ["kind", "decls", "added", "removed", "steps"] j
  let kind ← j.getObjValAs? String "kind"
  (do
    let decls ← match (← j.getObjVal? "decls") with
      | .null => pure none
      | .str d => pure (some d)
      | d => throw s!"decls that are not a text: {d.compress}"
    let added ← (← j.getObjValAs? (Array Json) "added").toList.mapM fun a => do
      let #[n, t] := (← a.getArr?) | throw s!"an added function that is not a name and a text: {a.compress}"
      return (← n.getStr?, ← t.getStr?)
    let removed ← j.getObjValAs? (List String) "removed"
    distinct "added" (added.map (·.1))
    distinct "removed" removed
    let steps ← (← j.getObjValAs? (Array Json) "steps").toList.mapM fun s => do
      Schemas.exactKeys "step" ["kind", "funcs"] s
      let sk ← s.getObjValAs? String "kind"
      unless (modStepKinds kind).contains sk do throw s!"a step {sk}"
      let funcs ← (← s.getObjValAs? (Array Json) "funcs").toList.mapM (readFunc version kind sk)
      distinct s!"step {sk}" (funcs.map (·.1))
      return (sk, funcs)
    return ({ kind, decls, added, removed, steps } : PassJson) : Except String PassJson).mapError (s!"{kind}: " ++ ·)

/-! ## The replay -/

/-- The replay's state: the declarations, each function's name and text in module order, and for each function the pass
    that last changed it. -/
structure State where
  decls : String
  funcs : Array (String × String)
  last : List (String × Nat) := []

/-- The function of `text`, which is the function `name`, read with the struct table `table`. -/
def funcOf (table : List (String × List Ty)) (name text : String) : Except String HFunc := do
  let m ← (H.Parse.parseSnapshot text table).mapError (s!"%{name}: " ++ ·)
  let [f] := m.funcs | throw s!"%{name}: the text is not one function"
  unless f.name == name do throw s!"%{name}: the text is the function {f.name}"
  return f

/-- What the replay found of one pass: the pass as read; the struct table of the module before it; each step's kind and its
    functions as they stood before it (name, text, facts); for an inline pass, each site with its caller, and each caller
    as it stood before the pass (module order); the functions it removed as they stood then; the module's functions before
    the pass. -/
structure PassInfo where
  json : PassJson
  table : List (String × List Ty)
  steps : List (String × List (String × String × OptFacts.FuncFacts))
  sites : List (String × Site)
  callers : List (String × String)
  dropped : List (String × String)
  funcsBefore : Array (String × String)
  deriving Inhabited

/-- One pass of the replay, the `n`th: its steps applied function by function, its removed functions dropped, its added ones
    appended, its declarations taken; and what it found. -/
def applyPass (n : Nat) (p : PassJson) (st : State) : Except String (State × PassInfo) := do
  let table := (← (S13.parseDeclsText st.decls).mapError (s!"pass {n} ({p.kind}): the declarations: " ++ ·)).structs
  let mut funcs := st.funcs
  let mut last := st.last
  let mut steps : Array (String × List (String × String × OptFacts.FuncFacts)) := #[]
  let mut sites : Array (String × Site) := #[]
  for (sk, fs) in p.steps do
    let mut listed : Array (String × String × OptFacts.FuncFacts) := #[]
    for (f, change) in fs do
      let err (e : String) : String := s!"pass {n} ({p.kind}), %{f}: {e}"
      let some i := funcs.findIdx? (·.1 == f) | throw (err "not a function of the module before the step")
      let before := funcs[i]!.2
      let (after, facts) ← match change with
        | .edits es facts => do
          let after ← (applyEdits before es).mapError err
          let ff ← (OptFacts.read f facts).mapError err
          pure (after, ff)
        | .inline site => do
          let some (_, callee) := funcs.find? (·.1 == site.callee)
            | throw (err s!"the callee %{site.callee} is not a function of the module")
          sites := sites.push (f, site)
          pure (← (rebuild before callee site).mapError err, ({ func := f } : OptFacts.FuncFacts))
        | .inlineDiff es site => do
          sites := sites.push (f, site)
          pure (← (applyEdits before es).mapError err, ({ func := f } : OptFacts.FuncFacts))
      listed := listed.push (f, before, facts)
      funcs := funcs.set! i (f, after)
      last := (f, n) :: last
    steps := steps.push (sk, listed.toList)
  let callers := st.funcs.toList.filter fun (f, _) => sites.any (·.1 == f)
  let mut dropped : Array (String × String) := #[]
  for f in p.removed do
    let some i := funcs.findIdx? (·.1 == f) | throw s!"pass {n} ({p.kind}): removes %{f}, not a function of the module"
    dropped := dropped.push funcs[i]!
    funcs := dropAt funcs i
  for (f, t) in p.added do
    if funcs.any (·.1 == f) then throw s!"pass {n} ({p.kind}): adds %{f}, a function of the module"
    funcs := funcs.push (f, t)
    last := (f, n) :: last
  let st' : State := { decls := p.decls.getD st.decls, funcs, last }
  return (st', { json := p, table, steps := steps.toList, sites := sites.toList, callers, dropped := dropped.toList,
                 funcsBefore := st.funcs })

/-- Where the drops of a `dead_func_elim` go (`s4/inline/DESIGN.md` §6, C-4 (b)): to the last inline pass before it that
    inlined something, as they stood before that pass, and the `dead_func_elim` then records nothing; the passes in between
    no longer list them.  For each pass: the drops moved to it (name and text), and whether its own drops moved away. -/
def moveDrops (infos : Array PassInfo) : Except String (Array (List (String × String)) × Array Bool) := do
  let mut into : Array (List (String × String)) := infos.map fun _ => []
  let mut moved : Array Bool := infos.map fun _ => false
  for k in [0:infos.size] do
    let p := infos[k]!
    unless p.json.kind == "dead_func_elim" && !p.dropped.isEmpty do continue
    let some i := ((List.range k).reverse.find? fun i => infos[i]!.json.kind == "inline" && !infos[i]!.sites.isEmpty)
      | continue
    let ds ← p.dropped.mapM fun (f, _) => do
      let some ft := infos[i]!.funcsBefore.find? (·.1 == f)
        | throw s!"pass {k} (dead_func_elim): %{f}, dropped, is not a function before the inline pass {i}"
      pure ft
    into := into.set! i (into[i]! ++ ds)
    moved := moved.set! k true
  return (into, moved)

/-- A site as the inliner's checker reads it (`OptFacts.InlineSite`): its caller, its shape, its runs, and its results as
    operands (`Parse.parseOperand`; a result that is no operand of H, `$g` or `zero.T`, is an error). -/
def inlineSiteOf (caller : String) (s : Site) : Except String OptFacts.InlineSite := do
  let shape : OptFacts.InlineShape ← match s.shape with
    | "remove" => pure .remove
    | "splice" => pure .splice
    | "splice_term" => pure .spliceTerm
    | "full" => pure .full
    | x => throw s!"%{caller}: the shape {x}"
  let run (r : Nat × Nat × Nat) : OptFacts.IdRun := ⟨r.1, r.2.1, r.2.2⟩
  let results ← s.results.mapM fun r => (Parse.parseOperand r).mapError (s!"%{caller}: the result {r}: " ++ ·)
  return { caller, callee := s.callee, block := s.block, index := s.index, shape, blocks := s.blocks.map run,
           values := s.values.map run, cont := s.cont, returns := s.returns, results }

/-- The value of an inline pass (`s4/inline/DESIGN.md` §1.1): one step of kind `inline` that lists, in both sections, the
    functions some site changed and that are still there after the pass (`L`), as they stood before it, in module order, with
    every site of the pass in the record's order as its facts; and as its dropped functions the drops moved into it (`D`,
    `moveDrops`), as they stood before it.  A step `inline_diff` (a site the rule does not rebuild) makes it unread. -/
def inlineValue (info : PassInfo) (into : List (String × String)) : Except String ModOpt.Pass := do
  if info.json.steps.any (·.1 == "inline_diff") then throw "an inline_diff step"
  let ds := into.map (·.1)
  let L := info.callers.filter fun (f, _) => !ds.contains f
  let sites ← info.sites.mapM fun (f, s) => inlineSiteOf f s
  for s in sites do
    unless L.any (·.1 == s.caller) || ds.contains s.caller do throw s!"%{s.caller}: a site's caller in neither L nor D"
  let hs ← L.mapM fun (f, t) => funcOf info.table f t
  let hd ← into.mapM fun (f, t) => funcOf info.table f t
  return ⟨info.json.kind, .step ⟨[{ kind := "inline", changed := ⟨hs, hs⟩, facts := { sites } }], ⟨hd, hd⟩, ⟨[], []⟩⟩⟩

/-- The value of a pass for `ModOpt.check`.  `gone`: the functions whose drops moved into an inline pass before this one and
    that a `dead_func_elim` after it drops (this pass no longer lists them); `into`: the drops moved into this pass; `moved`:
    this pass's own drops moved away. -/
def passValue (info : PassInfo) (gone : List String) (into : List (String × String)) (moved : Bool) : ModOpt.Pass :=
  let p := info.json
  let unread (r : String) : ModOpt.Pass := ⟨p.kind, .unread r⟩
  if p.decls.isSome then unread "the pass changes the declarations"
  else if !p.added.isEmpty then unread s!"the pass adds functions: {p.added.map (·.1)}"
  else if p.kind == "inline" && !info.sites.isEmpty then
    match inlineValue info into with
    | .ok v => v
    | .error e => unread e
  else
    let value : Except String ModOpt.Pass := do
      let subs ← info.steps.mapM fun (sk, fs) => do
        let fs := fs.filter fun (f, _, _) => !gone.contains f
        let hs ← fs.mapM fun (f, t, _) => funcOf info.table f t
        let ff := fs.map (·.2.2)
        return ({ kind := sk, changed := ⟨hs, hs⟩, facts := { init := ff, runtime := ff } } : Group.Sub)
      let ds ← ((if moved then [] else info.dropped) ++ into).mapM fun (f, t) => funcOf info.table f t
      return ⟨p.kind, .step ⟨subs, ⟨ds, ds⟩, ⟨[], []⟩⟩⟩
    match value with
    | .ok v => v
    | .error e => unread e

/-- The values of the passes: the drops of each `dead_func_elim` moved (`moveDrops`). -/
def passValues (infos : Array PassInfo) : Except String (List ModOpt.Pass) := do
  let (into, moved) ← moveDrops infos
  -- for each pass, the functions dropped by a moved `dead_func_elim` after it whose drops went to an inline pass before it
  let goneAt (j : Nat) : List String :=
    (List.range infos.size).flatMap fun k =>
      if moved[k]! && j < k && (List.range j).any (fun i => (into[i]!.any fun (f, _) => infos[k]!.dropped.any (·.1 == f)))
      then infos[k]!.dropped.map (·.1) else []
  return (List.range infos.size).map fun j => passValue infos[j]! (goneAt j) into[j]! moved[j]!

/-- The module texts after the record, `got`, are `ir`'s, `want`: the declarations, the functions in order and their texts,
    and the objects.  A function that differs is named with the pass that last changed it (`kinds`: each pass's kind). -/
def checkEnd (kinds : Array String) (last : List (String × Nat)) (got : State) (want : ModuleText) :
    Except String Unit := do
  let who (f : String) : String := match last.lookup f with
    | some n => s!"pass {n} ({kinds[n]!}), %{f}"
    | none => s!"no pass, %{f}"
  unless got.decls == want.decls do throw "the declarations after the record are not ir's"
  for (f, t) in got.funcs do
    match want.funcs.find? (·.1 == f) with
    | none => throw s!"{who f}: not a function of ir"
    | some (_, t') => unless t == t' do throw s!"{who f}: the replay's text is not ir's"
  for (f, _) in want.funcs do
    unless got.funcs.any (·.1 == f) do throw s!"%{f}: a function of ir that the replay does not have"
  unless got.funcs.map (·.1) == want.funcs.map (·.1) do throw "the functions after the record are not in ir's order"

/-- The profile and the record of the module optimizer of a sidecar's `text`, replayed from `ir_unoptimized` to `ir`. -/
def recordOf (text : String) : Except String (Profile × Rec) := do
  let json ← Json.parse text
  let (version, _) ← sidecarSections json
  unless isChainVersion version do throw s!"sidecar version {version}: no record of the module optimizer"
  let profile ← readProfile (← json.getObjVal? "profile")
  let ms ← json.getObjVal? "module_steps"
  Schemas.exactKeys "module_steps" ["passes"] ms
  let passes ← (← ms.getObjValAs? (Array Json) "passes").toList.mapM (readPass version)
  let start ← (ModuleText.parse (← json.getObjValAs? String "ir_unoptimized")).mapError ("ir_unoptimized: " ++ ·)
  let stop ← (ModuleText.parse (← json.getObjValAs? String "ir")).mapError ("ir: " ++ ·)
  unless start.rest == stop.rest do throw "the objects of ir_unoptimized are not ir's"
  let mut st : State := { decls := start.decls, funcs := start.funcs }
  let mut infos : Array PassInfo := #[]
  for (p, n) in passes.zipIdx do
    let (st', info) ← applyPass n p st
    st := st'
    infos := infos.push info
  checkEnd (passes.map (·.kind)).toArray st.last st stop
  return (profile, ← passValues infos)

end Fe.Sonatina.Stage3.Place.ModRead
