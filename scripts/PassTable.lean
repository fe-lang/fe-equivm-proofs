import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem

/-!
# The seventy-one passes of a record on a corpus

`lake lean scripts/PassTable.lean -- --run scripts/PassTable.lean ROOT…`: for each sidecar (`*.sidecar.json`, version 12)
under each `ROOT`, read the records (`S13.objectsOf`) and ask every checker of the chain of the object the bytes refine to
the handover object, each on its own (`Early.Front.verdicts`, `Early.Head.verdicts`, `Early.verdicts`, `Group.verdicts`,
the memory legalization's three steps, the four passes before the edge split, the edge split `S13.check`).  Prints, for each
sidecar, a line `after` (the chain as it is) and a line `before` (the same with no checker plugged into the passes of the three
groups: `PassCheck.empty`, so each pass of a group that lists a function is refused by its kind), tab separated:

    mode, path, status, first place, first pass, first step kind, first section, first reason, refused (place:pass/kind, ...),
    active (place:pass, ...)

where `status` is `accepted` (every checker accepts), `rejected` (some refuses; the first place, in the compiler's order,
and its reason follow; the step kind is that of a refused pass of a group, the reason's first word) or `reader error` (the
sidecar or its record cannot be read: the line has mode `error`, and the error is the reason; a word terminal is the error `the
word terminal ...`), `refused` is every pass refused and `active` every place where a section's pass has a step, adds, drops or
declares something (from the JSON).  After them, one line `fn`, path, place, pass, step kind, section, function, `true` or `false`, for each
function a step of a pass of a group lists: whether the checker of the step kind accepts that function alone, given the object after
the step.  A sidecar whose error is a word terminal has the lines `after` and `before` of its stand-in
too (the path with `:w`: each `evm_return_word w` is read as `evm_return w w`, and the refusal of `reuse_terminal_word_buffers`,
place 63, is left out: the table once the word terminals are read and that step is accepted).  Then, per `ROOT`, the counts.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

abbrev Verdict := Option (String × String × String)

/-- The refusals of `Early.verdicts`, each with its place. -/
def earlyRefusals (e : Early.Rec) (h₀ : H.Object) : List (Nat × Verdict) :=
  let n := e.evmLegalizeAdce.length
  (Early.verdicts e h₀).zipIdx.map fun (v, i) =>
    (if i < n then plAdce else if i < n + 2 then plAdce + 1 + (i - n)
      else if i < n + 2 + aggregateKinds.length then plAggregate + (i - n - 2) else plPostPrune, v)

def memRefusals (m : Mem.Rec) (h₀ : H.Object) : List (Nat × Verdict) :=
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  [(plEdgeSplit, (Mem.whyLegalizeEdgeSplit h₁ m.legalizeEdgeSplit).map fun (s, d) => ("legalize_edge_split", s, d)),
   (plEdgeSplit + 1, (Mem.whyMemLegalize h₂ m.memLegalize).map fun (s, d) => ("mem_legalize", s, d)),
   (plEdgeSplit + 2, (Mem.whyMemCfgCleanup h₃ m.memCfgCleanup).map fun (s, d) => ("mem_cfg_cleanup", s, d))] ++
  (Group.verdicts Group.rawPasses m.rawMemoryCleanup h₀).zipIdx.map fun (v, i) => (plRaw + i, v)

def preRefusals (r : Pre.Rec) (h : H.Object) : List (Nat × Verdict) :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  [(plFold, Pre.whyChanged "fold_fresh" (Pre.checkFoldFresh h₁ r.foldFresh) r.foldFresh),
   (plFold + 1, (Pre.whyKeccakWords h₂ r.keccakWords).map fun (s, d) => ("keccak_words", s, d)),
   (plFold + 2, Pre.whyChanged "promote_mallocs" (Pre.checkPromoteMallocs h₃ r.promoteMallocs) r.promoteMallocs),
   (plFold + 3, Pre.whyChanged "unit_erasure" (Pre.checkUnitErasure h r.unitErasure) r.unitErasure)]

/-- Each function a step of a pass of a group lists, with whether the checker of the step's kind accepts it alone: the place and
    name of the pass, the step kind, the section and the function.  `pcs` and `cs` are the group's checkers and steps, `h` the
    object after its last pass: the object after a pass is the object before the next, and after a step the object before the
    next (`Group.subsBefore`), as the group's own check has it. -/
def functionSteps (place : Nat) (pcs : List Group.PassCheck) (cs : List Group.Step) (h : H.Object) :
    List (Nat × String × String × String × String × Bool) :=
  (pcs.zip cs).zipIdx.flatMap fun ((pc, c), i) =>
    match c with
    | .unread _ => []
    | .step ch =>
      let hPass := (Group.before (cs.drop (i + 1)) h)
      let hDropped := ch.dropped.before hPass
      ch.steps.zipIdx.flatMap fun (s, j) =>
        let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
        let one (sec : String) (c : Pre.Changed) (f : H.HFunc) : Nat × String × String × String × String × Bool :=
          (place + i, pc.name, s.kind, sec, f.name, pc.check hStep (.step ⟨[⟨s.kind, c⟩], ⟨[], []⟩⟩))
        s.changed.init.map (fun f => one "init" ⟨[f], []⟩ f) ++ s.changed.runtime.map fun f => one "runtime" ⟨[], [f]⟩ f

/-- The places of the passes of the three groups. -/
def inGroup (p : Nat) : Bool := p < plConstData || plAggregate ≤ p && p < plPostPrune || plRaw ≤ p && p < plFold

/-- Every refusal of the chain, in the compiler's order of places, with the checkers of the groups' passes, and as it would be
    with none of them plugged in (`PassCheck.empty`: a pass of a group that lists a function is refused, by its kind). -/
def refusalsOf (text : String) :
    Except String (List (Nat × (String × String × String)) × List (Nat × (String × String × String)) ×
      List (Nat × String × String × String × String × Bool)) := do
  let (f, d, e, m, r, h, h') ← objectsOf text
  let h₀ := m.before (r.before h)
  let h₁ := e.before h₀
  let h₂ := d.before h₁
  let edge : List (Nat × Verdict) :=
    [(plFold + 4, (S13.why h h').map fun (s, c, x) => ("edge_split", s, s!"{c}: {x}"))]
  let all := (Early.Front.verdicts f h₂).zipIdx.map (fun (v, i) => (i, v)) ++
    (Early.Head.verdicts d h₁).zipIdx.map (fun (v, i) => (plExpandAbi + i, v)) ++ earlyRefusals e h₀ ++
    memRefusals m (r.before h) ++ preRefusals r h ++ edge
  let bare (pcs : List Group.PassCheck) := pcs.map fun pc => Group.PassCheck.empty pc.name
  let unplugged : List (Nat × Verdict) :=
    (Group.verdicts (bare Group.constrefPasses) f.constref h).zipIdx.map (fun (v, i) => (i, v)) ++
    (Group.verdicts (bare Group.aggregatePasses) e.aggregateCleanup h).zipIdx.map (fun (v, i) => (plAggregate + i, v)) ++
    (Group.verdicts (bare Group.rawPasses) m.rawMemoryCleanup h).zipIdx.map (fun (v, i) => (plRaw + i, v))
  let refused (l : List (Nat × Verdict)) := l.filterMap fun (p, v) => v.map (p, ·)
  -- the objects after each group, as the verdicts of the groups have them
  let h7 := f.objLower.apply Early.Head.DChanged.before h₂
  let h5 := f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before h7)
  let h1 := f.constData.apply Early.Head.DChanged.before (f.objectCombine.apply Pre.Changed.before
    (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before h5)))
  let fns := functionSteps 0 Group.constrefPasses f.constref h1 ++
    functionSteps plAggregate Group.aggregatePasses e.aggregateCleanup (e.postValidatePrune.before h₀) ++
    functionSteps plRaw Group.rawPasses m.rawMemoryCleanup (r.before h)
  return (refused all, refused (all.filter (fun (p, _) => !inGroup p) ++ unplugged), fns)

/-- The places where some section's pass has a step, adds or drops a function or declares something. -/
def activePlaces (text : String) : List Nat :=
  match Json.parse text with
  | .error _ => []
  | .ok json =>
    let secs := (json.getObjValAs? (Array Json) "sections").toOption.getD #[]
    let passesOf (s : Json) : Array Json :=
      ((((s.getObjValD "lowering").getObjValD "pre_machine_steps").getObjValD "passes").getArr?).toOption.getD #[]
    let active (p : Json) : Bool :=
      !((p.getObjValD "steps").getArr?.toOption.getD #[]).isEmpty || !((p.getObjValD "added").getArr?.toOption.getD #[]).isEmpty ||
        !((p.getObjValD "removed").getArr?.toOption.getD #[]).isEmpty || (p.getObjValD "decls") != .null
    (List.range passKinds.length).filter fun i => secs.any fun s => (passesOf s)[i]?.any active

/-- The sections whose lowering contains a word terminal (in its `source_ir` or any text of its record). -/
def wordSections (text : String) : Nat :=
  match Json.parse text with
  | .error _ => 0
  | .ok json =>
    ((json.getObjValAs? (Array Json) "sections").toOption.getD #[]).foldl
      (fun n s => if (wordTerminalIn s.compress).isSome then n + 1 else n) 0

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def passName (i : Nat) : String := passKinds.getD i "?"

/-- `text` with each word terminal replaced by a terminal H reads that uses the same operand (`scripts/GroupCensus.lean`). -/
def standIn (text : String) : String :=
  let one (marker repl : String) (t : String) : String :=
    match t.splitOn marker with
    | [] => t
    | first :: rest =>
      first ++ String.join (rest.map fun piece =>
        let op := piece.takeWhile (· != ';')
        s!"{repl} {op} {op}{piece.drop op.length}")
  one "evm_revert_bare_word " "evm_revert" (one "evm_return_word " "evm_return" text)

/-- The step kind of a refusal of a pass of a group (`<step kind>: <function>: ...`), else the empty string. -/
def kindOf (j : Nat) (sec r : String) : String :=
  if sec != "" && inGroup j then (r.splitOn ": ").headD "" else ""

/-- One line of the table for a list of refusals: `mode`, the sidecar, the status, the first place, pass, step kind, section and
    reason, every refusal (`place:pass/kind`), the active places. -/
def tableLine (mode path active : String) (rs : List (Nat × (String × String × String))) : String :=
  let rs := (rs.toArray.qsort (·.1 < ·.1)).toList
  match rs.head? with
  | none => s!"{mode}\t{path}\taccepted\t\t\t\t\t\t\t{active}"
  | some (i, (pass, sec, reason)) =>
    let all := ", ".intercalate (rs.map fun (j, (n, sec, r)) => s!"{j}:{n}/{kindOf j sec r}")
    s!"{mode}\t{path}\trejected\t{i}\t{pass}\t{kindOf i sec reason}\t{sec}\t{reason.replace "\t" " "}\t{all}\t{active}"

/-- For each sidecar, the table's lines with the groups' checkers (`after`) and with none (`before`); a sidecar with a word terminal
    has the lines `after` and `before` of its stand-in (path with `:w`: `scripts/GroupCensus.lean`'s `standIn`) too, without the
    refusals of `reuse_terminal_word_buffers` (place 63: the table once its step is accepted), after its `error` line. -/
def main (roots : List String) : IO Unit := do
  let wordPlace := passKinds.idxOf "reuse_terminal_word_buffers"
  for root in roots do
    let paths ← sidecarsUnder root
    let mut readerErrors := 0
    let mut wordTerminal := 0
    let mut wordSecs := 0
    for p in paths do
      let text ← IO.FS.readFile p
      wordSecs := wordSecs + wordSections text
      let active := ", ".intercalate ((activePlaces text).map fun i => s!"{i}:{passName i}")
      match refusalsOf text with
      | .ok (after, before, fns) =>
        IO.println (tableLine "after" p.toString active after)
        IO.println (tableLine "before" p.toString active before)
        for (i, n, k, sec, fn, ok) in fns do IO.println s!"fn\t{p}\t{i}\t{n}\t{k}\t{sec}\t{fn}\t{ok}"
      | .error e =>
        readerErrors := readerErrors + 1
        IO.println s!"error\t{p}\treader error\t\t\t\t\t{e.replace "\t" " "}\t\t{active}"
        if (e.splitOn "the word terminal").length > 1 then
          wordTerminal := wordTerminal + 1
          match refusalsOf (standIn text) with
          | .ok (after, before, fns) =>
            let keep := List.filter (·.1 != wordPlace)
            IO.println (tableLine "after" s!"{p}:w" active (keep after))
            IO.println (tableLine "before" s!"{p}:w" active (keep before))
            for (i, n, k, sec, fn, ok) in fns do IO.println s!"fn\t{p}:w\t{i}\t{n}\t{k}\t{sec}\t{fn}\t{ok}"
          | .error e => IO.println s!"error\t{p}:w\treader error\t\t\t\t\t{e.replace "\t" " "}\t\t{active}"
    IO.println s!"# {root}: {paths.size} sidecars, {readerErrors} reader errors ({wordTerminal} of them a word terminal; \
      {wordSecs} sections contain one)"
