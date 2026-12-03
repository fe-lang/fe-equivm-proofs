import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.Early

/-!
# The last five early passes on a corpus

`lake lean scripts/EarlyCount.lean -- --run scripts/EarlyCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the records (`S13.objectsOf`, which also checks that the
object the early record ends at is the one the memory legalization starts from) and run each of the five passes
after `evm_legalize` (`evm_legalize_adce`, `evm_legalize_cfg_cleanup`, `post_evm_legalize_cfg_cleanup`,
`aggregate_cleanup`, `post_validate_prune`) on its own (`Early.verdicts`).  Prints one line per sidecar,
`path<TAB>verdict<TAB>pass<TAB>section<TAB>reason<TAB>functions per pass`, where the verdict is `accepted`
(`Early.check`), `rejected` (`pass`, `section` and `reason` are the first step refused, `Early.why`), `reader
error` (the sidecar or its record cannot be read, or the early record does not end at the object the memory
legalization starts from; the error follows in `pass`) or `DISAGREES` (`Early.why` and `Early.check` differ:
a bug of the diagnostic); the last column is the number of functions each of the five passes listed or dropped,
in both sections.  Then, per `ROOT`, the number of sidecars, readable ones and accepted, and, for each pass,
the number of sidecars where it is accepted, refused (alone or not) and changed some function, and the
reasons of the refusals by the checker's text with the function name taken out.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- The functions each of the five passes listed or dropped, in both sections. -/
def counts (e : Early.Rec) : List Nat :=
  [e.evmLegalizeAdce, e.evmLegalizeCfgCleanup, e.postEvmLegalizeCfgCleanup, e.aggregateCleanup].map
    (fun c => c.init.length + c.runtime.length) ++
    [e.postValidatePrune.init.length + e.postValidatePrune.runtime.length]

def passNames : List String :=
  ["evm_legalize_adce", "evm_legalize_cfg_cleanup", "post_evm_legalize_cfg_cleanup", "aggregate_cleanup",
   "post_validate_prune"]

/-- The verdict line of a sidecar's text: verdict, pass, section, reason, counts; and the verdicts of the five
    passes, each `none` for an accepted pass. -/
def rowOf (text : String) :
    String × List String × List (Option (String × String × String)) × List Nat :=
  match objectsOf text with
  | .error e => ("reader error", [e, "", ""], [], [])
  | .ok (e, m, r, h, _) =>
    let h₀ := m.before (r.before h)
    let vs := Early.verdicts e h₀
    let cs := counts e
    match Early.why e h₀, Early.check e h₀ with
    | none, true => ("accepted", ["", "", ""], vs, cs)
    | some (pass, sec, d), false => ("rejected", [pass, sec, d], vs, cs)
    | _, _ => ("DISAGREES", ["", "", ""], vs, cs)

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

/-- A reason with the function name (before the first `: `) taken out. -/
def generic (d : String) : String :=
  match d.splitOn ": " with
  | _ :: rest@(_ :: _) => ": ".intercalate rest
  | _ => d

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List (String × List String × List (Option (String × String × String)) × List Nat) := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      let (verdict, rest, _, cs) := row
      IO.println s!"{p}\t{verdict}\t{"\t".intercalate rest}\t{cs}"
      rows := rows ++ [row]
    let readable := rows.filter (·.1 != "reader error")
    IO.println s!"# {root}: {paths.size} sidecars, {readable.length} read, \
      {(rows.filter (·.1 == "accepted")).length} accepted by Early.check"
    for (v, n) in countBy ((rows.filter (·.1 ∉ ["accepted", "rejected"])).map (·.1)) do
      IO.println s!"#   {n} {v}"
    for (e, n) in countBy ((rows.filter (·.1 == "reader error")).map (·.2.1.headD "")) do
      IO.println s!"#   reader error x{n}: {e}"
    for (name, i) in passNames.zip (List.range 5) do
      let refused := readable.filter fun r => (r.2.2.1.getD i none).isSome
      let changed := readable.filter fun r => r.2.2.2.getD i 0 > 0
      IO.println s!"#   {name}: changed a function in {changed.length}, refused in {refused.length}"
      for (d, n) in countBy (refused.map fun r => generic ((r.2.2.1.getD i none).map (·.2.2) |>.getD "")) do
        IO.println s!"#     x{n}: {d}"
