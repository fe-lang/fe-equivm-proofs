import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# `S13.check` on a corpus

`lake lean scripts/S13Count.lean -- --run scripts/S13Count.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the handover object and the object before
the last edge split (`S13.objectsOf`) and run `S13.check` on each section.  Prints one line per
section, `path<TAB>section<TAB>verdict<TAB>detail<TAB>changed functions`, where the verdict is
`accepted`, the first reason `S13.why` gives, `reader error` (the sidecar or its record cannot be
read: both sections), or `DISAGREES` (`secWhy` and `secCheck` differ: a bug of the diagnostic);
then, per `ROOT`, the number of sections, accepted, rejected by reason, and reader errors.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

structure Row where
  path : String
  sec : String
  verdict : String
  detail : String
  changed : Nat

def rowsOf (path text : String) : List Row :=
  match objectsOf text with
  | .error e => [⟨path, "init", "reader error", e, 0⟩, ⟨path, "runtime", "reader error", e, 0⟩]
  | .ok (_, _, _, _, _, h, h') =>
    [("init", h.init, h'.init), ("runtime", h.runtime, h'.runtime)].map fun (sec, S, S') =>
      let ch := (S'.module.funcs.filter fun f' => S.module.func? f'.name != some f').length
      match secWhy S S', secCheck S S' with
      | none, true => ⟨path, sec, "accepted", "", ch⟩
      | some (c, d), false => ⟨path, sec, c, d, ch⟩
      | _, _ => ⟨path, sec, "DISAGREES", "", ch⟩

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List Row := []
    let paths ← sidecarsUnder root
    for p in paths do
      let rs := rowsOf p.toString (← IO.FS.readFile p)
      for r in rs do IO.println s!"{r.path}\t{r.sec}\t{r.verdict}\t{r.detail}\t{r.changed}"
      rows := rows ++ rs
    let accepted := rows.filter (·.verdict == "accepted")
    let withChanges := rows.filter (·.changed > 0)
    IO.println s!"# {root}: {paths.size} sidecars, {rows.length} sections, {accepted.length} accepted, \
      {(withChanges.filter (·.verdict == "accepted")).length} of the {withChanges.length} sections \
      with changed functions, {(rows.map (·.changed)).foldl (· + ·) 0} changed functions"
    for (v, n) in countBy ((rows.filter (·.verdict != "accepted")).map (·.verdict)) do
      IO.println s!"#   {n} {v}"
