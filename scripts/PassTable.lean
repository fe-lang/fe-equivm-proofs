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
the memory legalization's three steps, the four passes before the edge split, the edge split `S13.check`).  Prints one
line per sidecar, tab separated:

    path, status, first place, first pass, first section, first reason, refused (place:pass, ...), active (place, ...)

where `status` is `accepted` (every checker accepts), `rejected` (some refuses; the first place, in the compiler's order,
and its reason follow) or `reader error` (the sidecar or its record cannot be read; the error is in the pass column; a
word terminal is the error `the word terminal ...`), `refused` is every pass refused and `active` every place where a
section's pass has a step, adds, drops or declares something (from the JSON).  Then, per `ROOT`, the counts, the first
refusals by pass and the refusals by pass.  The tally of the word terminals counts the sections whose record is the
reader error that names one.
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

/-- Every refusal of the chain, in the compiler's order of places, and whether the sidecar is accepted. -/
def refusalsOf (text : String) : Except String (List (Nat × (String × String × String))) := do
  let (f, d, e, m, r, h, h') ← objectsOf text
  let h₀ := m.before (r.before h)
  let h₁ := e.before h₀
  let h₂ := d.before h₁
  let edge : List (Nat × Verdict) :=
    [(plFold + 4, (S13.why h h').map fun (s, c, x) => ("edge_split", s, s!"{c}: {x}"))]
  let all := (Early.Front.verdicts f h₂).zipIdx.map (fun (v, i) => (i, v)) ++
    (Early.Head.verdicts d h₁).zipIdx.map (fun (v, i) => (plExpandAbi + i, v)) ++ earlyRefusals e h₀ ++
    memRefusals m (r.before h) ++ preRefusals r h ++ edge
  return all.filterMap fun (p, v) => v.map (p, ·)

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

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut accepted := 0
    let mut readerErrors := 0
    let mut wordTerminal := 0
    let mut wordSecs := 0
    for p in paths do
      let text ← IO.FS.readFile p
      wordSecs := wordSecs + wordSections text
      let active := ", ".intercalate ((activePlaces text).map fun i => s!"{i}:{passName i}")
      match refusalsOf text with
      | .error e =>
        readerErrors := readerErrors + 1
        if (e.splitOn "the word terminal").length > 1 then wordTerminal := wordTerminal + 1
        IO.println s!"{p}\treader error\t\t{e}\t\t\t\t{active}"
      | .ok rs =>
        let rs := (rs.toArray.qsort (·.1 < ·.1)).toList
        match rs.head? with
        | none => accepted := accepted + 1; IO.println s!"{p}\taccepted\t\t\t\t\t\t{active}"
        | some (i, (pass, sec, reason)) =>
          let all := ", ".intercalate (rs.map fun (j, (n, _, _)) => s!"{j}:{n}")
          IO.println s!"{p}\trejected\t{i}\t{pass}\t{sec}\t{reason.replace "\t" " "}\t{all}\t{active}"
    IO.println s!"# {root}: {paths.size} sidecars, {accepted} accepted, {readerErrors} reader errors \
      ({wordTerminal} of them a word terminal; {wordSecs} sections contain one)"
