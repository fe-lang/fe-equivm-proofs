import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Cfg.DefinedH

/-!
# `Mem.check` on a corpus

`lake lean scripts/MemCount.lean -- --run scripts/MemCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the record of the memory legalization
(`S13.objectsOf`) and run `Mem.check` on it, on the object before `fold_fresh` (`Pre.Rec.before`).
Prints one line per sidecar,
`path<TAB>verdict<TAB>step<TAB>section<TAB>function<TAB>functions per step<TAB>lowered<TAB>hPre`, where
the verdict is `accepted`, `rejected` (`step`, `section` and `function` are the first the checks
refuse, `Mem.why`), `reader error` (the sidecar or its record cannot be read; the error follows) or
`DISAGREES` (`Mem.why` and `Mem.check` differ: a bug of the diagnostic); `functions per step` is the
number of functions each of `legalize_edge_split`, `mem_legalize` (the composite step),
`mem_cfg_cleanup` and `raw_memory_cleanup` lists, in both sections; `lowered` is `same` if `Mem.Rec.before` of the record
and the object before `fold_fresh` is the object of every `lowered` text of the sidecar (read by
`RawSnap.read`, put into the sections by name), `DIFFERS` or an error otherwise; `hPre` is the number of
functions of the four steps, as they were before their step, that `Cfg.hPre` accepts, and the number
it rejects.  Then, per `ROOT` and, with more than one `ROOT`, in total: the sidecars, the readable
ones, those `Mem.check` accepts and those it rejects by step, the functions and the sidecars with a
step, the `lowered` and the `hPre` verdicts.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The four steps, as `Mem.why` names them. -/
def stepNames : List String := ["legalize_edge_split", "mem_legalize", "mem_cfg_cleanup", "raw_cleanup"]

/-- The functions of each of the four steps, in both sections. -/
def stepsOf (m : Mem.Rec) : List (List H.HFunc) :=
  ([m.legalizeEdgeSplit, m.memLegalize, m.memCfgCleanup].map fun c => c.init ++ c.runtime) ++
    [m.rawMemoryCleanup.flatMap fun | .step c => c.steps.flatMap (fun s => s.changed.init ++ s.changed.runtime) | .unread _ => []]

/-- The object of every `lowered` text of the sidecar: the sections of `h₀` with each function replaced,
    by name, by the reading of its `lowered` text (the sections have the functions of `lowered`, in the
    order of `source_ir`, which is not the order of `lowered`). -/
def loweredObject (text : String) (h₀ : H.Object) : Except String H.Object := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let funcs (name : String) : Except String (List H.HFunc) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
    pre.mem.lowered.mapM (·.read "lowered")
  let (init, runtime) := (← funcs "init", ← funcs "runtime")
  unless init.length == h₀.init.module.funcs.length && runtime.length == h₀.runtime.module.funcs.length do
    throw "the sections and `lowered` have different numbers of functions"
  return ⟨h₀.init.update init, h₀.runtime.update runtime⟩

/-- What one sidecar gives: verdict, the step and where `Mem.why` refuses, the functions per step, the
    `lowered` verdict, the functions `hPre` accepts and rejects. -/
structure Row where
  verdict : String := ""
  step : String := ""
  sec : String := ""
  func : String := ""
  counts : List Nat := []
  lowered : String := ""
  hAcc : Nat := 0
  hRej : Nat := 0

def rowOf (text : String) : Row :=
  match objectsOf text with
  | .error e => { verdict := "reader error", func := e }
  | .ok (_, _, _, m, r, h, _) =>
    let h₀ := r.before h
    let fs := (stepsOf m).flatten
    let lowered := match loweredObject text h₀ with
      | .error e => s!"error: {e}"
      | .ok low => if decide (m.before h₀ = low) then "same" else "DIFFERS"
    let row : Row := { counts := (stepsOf m).map (·.length), lowered,
                       hAcc := (fs.filter Cfg.hPre).length, hRej := (fs.filter (!Cfg.hPre ·)).length }
    match Mem.why m h₀, Mem.check m h₀ with
    | none, true => { row with verdict := "accepted" }
    | some (step, sec, f), false => { row with verdict := "rejected", step, sec, func := f }
    | _, _ => { row with verdict := "DISAGREES" }

/-- The totals of a set of sidecars. -/
structure Tally where
  sidecars : Nat := 0
  read : Nat := 0
  accepted : Nat := 0
  rejectedBy : List Nat := [0, 0, 0, 0]
  disagrees : Nat := 0
  funcs : List Nat := [0, 0, 0, 0]
  withStep : List Nat := [0, 0, 0, 0]
  loweredSame : Nat := 0
  loweredOther : Nat := 0
  hAcc : Nat := 0
  hRej : Nat := 0

def Tally.add (t : Tally) (r : Row) : Tally :=
  let t := { t with sidecars := t.sidecars + 1 }
  if r.verdict == "reader error" then t else
  { t with
    read := t.read + 1
    accepted := t.accepted + if r.verdict == "accepted" then 1 else 0
    rejectedBy := (stepNames.zip t.rejectedBy).map fun (k, n) => if r.verdict == "rejected" && r.step == k then n + 1 else n
    disagrees := t.disagrees + if r.verdict == "DISAGREES" then 1 else 0
    funcs := t.funcs.zipWith (· + ·) r.counts
    withStep := t.withStep.zipWith (fun n c => if c > 0 then n + 1 else n) r.counts
    loweredSame := t.loweredSame + if r.lowered == "same" then 1 else 0
    loweredOther := t.loweredOther + if r.lowered == "same" then 0 else 1
    hAcc := t.hAcc + r.hAcc
    hRej := t.hRej + r.hRej }

def Tally.sum (a b : Tally) : Tally where
  sidecars := a.sidecars + b.sidecars
  read := a.read + b.read
  accepted := a.accepted + b.accepted
  rejectedBy := a.rejectedBy.zipWith (· + ·) b.rejectedBy
  disagrees := a.disagrees + b.disagrees
  funcs := a.funcs.zipWith (· + ·) b.funcs
  withStep := a.withStep.zipWith (· + ·) b.withStep
  loweredSame := a.loweredSame + b.loweredSame
  loweredOther := a.loweredOther + b.loweredOther
  hAcc := a.hAcc + b.hAcc
  hRej := a.hRej + b.hRej

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def Tally.print (t : Tally) (what : String) : IO Unit := do
  IO.println s!"# {what}: {t.sidecars} sidecars, {t.read} read, {t.accepted} accepted by Mem.check, \
    {t.read - t.accepted} rejected, {t.disagrees} DISAGREES"
  for (k, n) in stepNames.zip t.rejectedBy do IO.println s!"#   {n} rejected at {k}"
  for ((k, n), s) in (stepNames.zip t.funcs).zip t.withStep do
    IO.println s!"#   {k}: {n} functions in {s} sidecars"
  IO.println s!"#   the object before the memory legalization is the lowered texts': {t.loweredSame} same, \
    {t.loweredOther} not"
  IO.println s!"#   hPre on the functions of the four steps: {t.hAcc} accepted, {t.hRej} rejected"

def main (roots : List String) : IO Unit := do
  let mut all : Tally := {}
  for root in roots do
    let mut t : Tally := {}
    let paths ← sidecarsUnder root
    for p in paths do
      let r := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{r.verdict}\t{r.step}\t{r.sec}\t{r.func}\t{r.counts}\t{r.lowered}\t{r.hAcc}/{r.hAcc + r.hRej}"
      t := t.add r
    t.print root
    all := all.sum t
  if roots.length > 1 then all.print "total"
