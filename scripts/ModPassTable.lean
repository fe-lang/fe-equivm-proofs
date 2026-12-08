import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The census of the module optimizer's record: each pass checker on each function step

`lake lean scripts/ModPassTable.lean -- --run scripts/ModPassTable.lean ROOT…`: for each sidecar (`*.sidecar.json`, version 14)
under each `ROOT`, read the record of the module optimizer (`ModRead.recordOf`), rebuild the object after each pass from the
object `ir` denotes back (`ModOpt.before`, whatever the verdicts), and ask the checker of each pass's name in `ModOpt.table`
about the pass and about each function step alone (the step's kind, the one function in both sections, its facts), given the
object after that step.  Prints, tab separated:

- `pass`, path, index, pass, verdict (`accepted`, `refused`, `no checker`, `unread`), section, reason: for each pass that
  changed something;
- `fn`, path, index, pass, step kind, function, verdict (`accepted`, `refused`, `no checker`), reason: for each function step;
- `error`, path, reason: a sidecar whose record cannot be read or does not replay.

Then, per `ROOT` and per pass and step kind (`kind`, pass, step kind, sidecars with such a step, sidecars all of whose such
steps are accepted, function steps, accepted, refused, no checker, and the three most frequent reasons of the refused ones,
each with its count), and per pass (`passkind`, pass, sidecars where it changed something, accepted, refused, no checker,
unread, the three most frequent reasons).  A reason is counted by its class: without the step kind and the function it
names, every number made `N` (`reasonClass`).  This is the census that decides which checkers to extend.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.ModOpt

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def symbolsOf (json : Json) : Except String (List (String × Nat × Nat) × List (String × Nat × Nat)) := do
  let (_, sections) ← Parse.sidecarSections json
  let tableOf (name : String) : Except String (List (String × Nat × Nat)) := do
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name) | throw s!"no section {name}"
    Parse.parseSymbols s
  return (← tableOf "init", ← tableOf "runtime")

/-- Each pass with the object after it, from the object `h` after the last. -/
def passesAfter (mo : Rec) (h : H.Object) : List (Pass × H.Object) :=
  (mo.foldr (fun p (acc : H.Object × List (Pass × H.Object)) =>
    (p.step.apply Group.Changed.before acc.1, (p, acc.1) :: acc.2)) (h, [])).2

/-- A pass's verdict: `accepted`, `refused` with the section and the reason, `no checker`, or `unread` with the reason. -/
def passVerdict (h : H.Object) (p : Pass) : String × String × String :=
  match p.step with
  | .unread r => ("unread", "", r)
  | .step _ =>
    match table.find? (·.name == p.name) with
    | none => ("no checker", "", "")
    | some pc =>
      if pc.check h p.step then ("accepted", "", "")
      else match pc.why h p.step with
        | some (_, sec, r) => ("refused", sec, r)
        | none => ("refused", "", "refused, no reason")

/-- Each function step of a pass, given the object `h` after the pass: the step kind, the function, the verdict and the
    reason. -/
def functionSteps (h : H.Object) (p : Pass) : List (String × String × String × String) :=
  match p.step with
  | .unread _ => []
  | .step c =>
    let hDropped := c.dropped.before h
    c.steps.zipIdx.flatMap fun (s, j) =>
      let hStep := Group.subsBefore (c.steps.drop (j + 1)) hDropped
      s.changed.runtime.map fun f =>
        match table.find? (·.name == p.name) with
        | none => (s.kind, f.name, "no checker", "")
        | some pc =>
          let one : Group.Step := .step ⟨[⟨s.kind, ⟨[f], [f]⟩, s.facts⟩], ⟨[], []⟩, ⟨[], []⟩⟩
          if pc.check hStep one then (s.kind, f.name, "accepted", "")
          else (s.kind, f.name, "refused", ((pc.why hStep one).map fun (_, _, r) => r).getD "refused, no reason")

/-- The class of a reason `<kind>: <function>: <why>`: the `<why>`, every run of digits made `N`. -/
def reasonClass (r : String) : String :=
  let why := match r.splitOn ": " with
    | _ :: _ :: rest@(_ :: _) => ": ".intercalate rest
    | _ => r
  let (out, _) := why.toList.foldl (fun (acc : String × Bool) c =>
    if c.isDigit then (if acc.2 then acc else (acc.1.push 'N', true)) else (acc.1.push c, false)) ("", false)
  out

/-- A reason class counted once more. -/
def countReason (rs : List (String × Nat)) (r : String) : List (String × Nat) :=
  let k := reasonClass r
  match rs.lookup k with
  | some n => rs.map fun (k', m) => if k' == k then (k', n + 1) else (k', m)
  | none => rs ++ [(k, 1)]

/-- The three most frequent reason classes, with their counts. -/
def topReasons (rs : List (String × Nat)) : String :=
  " | ".intercalate (((rs.toArray.qsort (fun a b => a.2 > b.2)).toList.take 3).map fun (k, n) => s!"{n}x {k}")

structure KindRow where
  sidecars : Nat := 0
  allAccepted : Nat := 0
  steps : Nat := 0
  accepted : Nat := 0
  refused : Nat := 0
  noChecker : Nat := 0
  reasons : List (String × Nat) := []

structure PassRow where
  sidecars : Nat := 0
  accepted : Nat := 0
  refused : Nat := 0
  noChecker : Nat := 0
  unread : Nat := 0
  reasons : List (String × Nat) := []

def update {α : Type} [Inhabited α] (rows : List (String × α)) (k : String) (f : α → α) : List (String × α) :=
  match rows.lookup k with
  | some r => rows.map fun (k', r') => if k' == k then (k', f r) else (k', r')
  | none => rows ++ [(k, f default)]

instance : Inhabited KindRow := ⟨{}⟩
instance : Inhabited PassRow := ⟨{}⟩

def tsv (s : String) : String := s.replace "\t" " " |>.replace "\n" " "

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut kinds : List (String × KindRow) := []
    let mut passes : List (String × PassRow) := []
    let mut errors := 0
    for path in paths do
      let text ← IO.FS.readFile path
      let read : Except String (Rec × H.Object) := do
        let (_, mo) ← ModRead.recordOf text
        let M ← Select.moduleOf text
        let (si, sr) ← symbolsOf (← Json.parse text)
        return (mo, objOf M si sr)
      match read with
      | .error e =>
        errors := errors + 1
        IO.println s!"error\t{path}\t{tsv e}"
      | .ok (mo, h) =>
        let mut seenKinds : List (String × Bool) := []
        let mut seenPasses : List String := []
        for ((p, hp), i) in (passesAfter mo h).zipIdx do
          if p.isEmpty then continue
          let (v, sec, r) := passVerdict hp p
          IO.println s!"pass\t{path}\t{i}\t{p.name}\t{v}\t{sec}\t{tsv r}"
          let first := !seenPasses.contains p.name
          seenPasses := if first then p.name :: seenPasses else seenPasses
          passes := update passes p.name fun row =>
            { row with sidecars := row.sidecars + (if first then 1 else 0),
                       accepted := row.accepted + (if v == "accepted" then 1 else 0),
                       refused := row.refused + (if v == "refused" then 1 else 0),
                       noChecker := row.noChecker + (if v == "no checker" then 1 else 0),
                       unread := row.unread + (if v == "unread" then 1 else 0),
                       reasons := if v == "refused" || v == "unread" then countReason row.reasons r else row.reasons }
          for (sk, f, fv, fr) in functionSteps hp p do
            IO.println s!"fn\t{path}\t{i}\t{p.name}\t{sk}\t{f}\t{fv}\t{tsv fr}"
            let key := s!"{p.name}\t{sk}"
            let ok := fv == "accepted"
            seenKinds := match seenKinds.lookup key with
              | some b => seenKinds.map fun (k, b') => if k == key then (k, b && ok) else (k, b')
              | none => seenKinds ++ [(key, ok)]
            kinds := update kinds key fun row =>
              { row with steps := row.steps + 1, accepted := row.accepted + (if ok then 1 else 0),
                         refused := row.refused + (if fv == "refused" then 1 else 0),
                         noChecker := row.noChecker + (if fv == "no checker" then 1 else 0),
                         reasons := if fv == "refused" then countReason row.reasons fr else row.reasons }
        for (key, allOk) in seenKinds do
          kinds := update kinds key fun row =>
            { row with sidecars := row.sidecars + 1, allAccepted := row.allAccepted + (if allOk then 1 else 0) }
    for (key, r) in kinds do
      IO.println s!"kind\t{key}\t{r.sidecars}\t{r.allAccepted}\t{r.steps}\t{r.accepted}\t{r.refused}\t{r.noChecker}\t{tsv (topReasons r.reasons)}"
    for (name, r) in passes do
      IO.println s!"passkind\t{name}\t{r.sidecars}\t{r.accepted}\t{r.refused}\t{r.noChecker}\t{r.unread}\t{tsv (topReasons r.reasons)}"
    IO.println s!"# {root}: {paths.size} sidecars, {errors} reader errors"
