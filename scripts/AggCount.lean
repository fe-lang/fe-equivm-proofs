import Fe.Sonatina.H.Parse
import Fe.Sonatina.Cfg.DefinedH

/-!
# Aggregates in the memory legalization's texts

`lake lean scripts/AggCount.lean -- --run scripts/AggCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 9) under each `ROOT`, read as raw JSON every function text of
`sections[i].lowering.pre_machine_steps.lowered` and every `out` text of the steps of the passes
`legalize_edge_split`, `mem_legalize`, `mem_cleanup` and `raw_memory_cleanup`, with
`H.Parse.parseSnapshot`, and run `Cfg.hPre` on the `lowered` functions.  Prints one line per
rejected text, `path<TAB>section<TAB>pass<TAB>function<TAB>reason`, one per `lowered` function
`hPre` rejects, `path<TAB>section<TAB>hPre<TAB>function<TAB>reason<TAB>where`, then per `ROOT`: per
kind of text, the texts read and rejected and each distinct rejection reason with one example, and
the functions `hPre` accepts and rejects.
-/

open Lean Fe.Sonatina

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

/-- Per kind of text: texts read, texts rejected, the reasons with a count and an example. -/
structure Tally where
  read : Nat := 0
  rejected : Nat := 0
  reasons : List (String × Nat × String) := []

def Tally.add (t : Tally) (res : Except String Unit) (ex : String) : Tally :=
  match res with
  | .ok _ => { t with read := t.read + 1 }
  | .error e =>
    let key := (e.take 100).toString
    let reasons := match t.reasons.find? (·.1 == key) with
      | some _ => t.reasons.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
      | none => t.reasons ++ [(key, 1, ex)]
    { t with rejected := t.rejected + 1, reasons }

def kinds : List String :=
  ["lowered", "legalize_edge_split", "mem_legalize", "mem_cleanup", "raw_memory_cleanup"]

/-- The texts of a section's record: kind, function name, text. -/
def textsOf (pre : Json) : Except String (List (String × String × String)) := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut out : List (String × String × String) := []
  for f in lowered do
    out := out ++ [("lowered", ← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let kind ← p.getObjValAs? String "kind"
    if kinds.contains kind then
      for st in ← p.getObjValAs? (Array Json) "steps" do
        for fn in ← st.getObjValAs? (Array Json) "funcs" do
          let o ← fn.getObjVal? "out"
          out := out ++ [(kind, ← o.getObjValAs? String "func", ← o.getObjValAs? String "text")]
  return out

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut tallies : List (String × Tally) := kinds.map (·, {})
    let mut hAcc := 0
    let mut hRej := 0
    let mut hReasons : List String := []
    let mut unreadable := 0
    for p in paths do
      let some json := (Json.parse (← IO.FS.readFile p)).toOption
        | IO.println s!"{p}\tJSON error"; unreadable := unreadable + 1; continue
      let some sections := (json.getObjValAs? (Array Json) "sections").toOption
        | IO.println s!"{p}\tno sections"; unreadable := unreadable + 1; continue
      for s in sections do
        let sec := (s.getObjValAs? String "name").toOption.getD "?"
        match (do
          let pre ← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps"
          textsOf pre) with
        | .error e => IO.println s!"{p}\t{sec}\tno record\t{e}"; unreadable := unreadable + 1
        | .ok texts =>
          for (kind, name, text) in texts do
            let r := H.Parse.parseSnapshot text
            let res : Except String Unit := r.map fun _ => ()
            tallies := tallies.map fun (k, t) => if k == kind then (k, t.add res s!"{p} {sec} {name}") else (k, t)
            match r with
            | .error e => IO.println s!"{p}\t{sec}\t{kind}\t{name}\t{(e.take 200).toString}"
            | .ok m =>
              if kind == "lowered" then
                for f in m.funcs do
                  match Cfg.hWhy f with
                  | none => hAcc := hAcc + 1
                  | some (k, wh) =>
                    hRej := hRej + 1
                    hReasons := hReasons ++ [k]
                    IO.println s!"{p}\t{sec}\thPre\t{f.name}\t{k}\t{wh}"
    IO.println s!"# {root}: {paths.size} sidecars, {unreadable} unreadable records"
    for (k, t) in tallies do
      IO.println s!"#   {k}: {t.read + t.rejected} texts, {t.read} read, {t.rejected} rejected"
      for (reason, n, ex) in t.reasons do
        IO.println s!"#     {n} {reason} (e.g. {ex})"
    IO.println s!"#   hPre on the lowered functions: {hAcc} accepted, {hRej} rejected"
    for k in hReasons.eraseDups do
      IO.println s!"#     {(hReasons.filter (· == k)).length} {k}"
