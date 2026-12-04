import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# `promote_mallocs` on a corpus

`lake lean scripts/PromoteCount.lean -- --run scripts/PromoteCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 12) under each `ROOT`, read the record of the four passes before the last
edge split (`S13.objectsOf`) and ask `S11b` about the functions `promote_mallocs` lists.  Prints one line
per sidecar, tab separated: the path, `read` or `reader error`, the functions the pass lists (both
sections), how many of them `S11b.checkFunc` accepts, the sites (`S11b.pairsOf`) in the accepted ones,
the reason of the first refusal (`Pre.whyPromoteMallocs`, or empty), whether `Pre.check` accepts (`new`)
and whether it would accept were `promote_mallocs` accepted only when it changed no function (`old`: the
check before `S11b`).  Then, per `ROOT`, the totals.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

/-- `Pre.check` with `promote_mallocs` accepted only when it changed no function: the check before `S11b`. -/
def oldCheck (r : Pre.Rec) (h : H.Object) : Bool :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  Pre.checkFoldFresh h₁ r.foldFresh && Pre.checkKeccakWords h₂ r.keccakWords && r.promoteMallocs.isEmpty &&
    Pre.checkUnitErasure h r.unitErasure

/-- The functions of a section the pass lists, each with the function of its name in the object after it. -/
def listed (S' : H.HSection) (pre : List H.HFunc) : List (H.HFunc × Option H.HFunc) :=
  pre.map fun f => (f, S'.module.func? f.name)

structure Row where
  read : Bool
  funcs : Nat := 0
  accepted : Nat := 0
  sites : Nat := 0
  why : String := ""
  new : Bool := false
  old : Bool := false

def rowOf (text : String) : Row :=
  match objectsOf text with
  | .error _ => { read := false }
  | .ok (_, _, _, _, r, h, _) =>
    let h₃ := r.unitErasure.before h
    let ps := listed h₃.init r.promoteMallocs.init ++ listed h₃.runtime r.promoteMallocs.runtime
    let ok := ps.filter fun (f, f') => f'.any (S11b.checkFunc f)
    { read := true, funcs := ps.length, accepted := ok.length,
      sites := (ok.map fun (f, f') => (f'.map (S11b.pairsOf f)).getD []).foldl (· + ·.length) 0,
      why := ((Pre.whyPromoteMallocs h₃ r.promoteMallocs).map fun (s, d) => s!"{s}: {d}").getD "",
      new := Pre.check r h, old := oldCheck r h }

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List Row := []
    let paths ← sidecarsUnder root
    for p in paths do
      let row := rowOf (← IO.FS.readFile p)
      IO.println s!"{p}\t{if row.read then "read" else "reader error"}\t{row.funcs}\t{row.accepted}\t{row.sites}\t{row.why}\t{row.new}\t{row.old}"
      rows := rows ++ [row]
    let read := rows.filter (·.read)
    let withStep := read.filter (·.funcs > 0)
    IO.println s!"# {root}: {paths.size} sidecars, {read.length} read, {withStep.length} with a promote_mallocs step"
    IO.println s!"#   function steps {(read.map (·.funcs)).foldl (· + ·) 0}, accepted {(read.map (·.accepted)).foldl (· + ·) 0}, sites in the accepted {(read.map (·.sites)).foldl (· + ·) 0}"
    IO.println s!"#   the pass accepted in {(read.filter (·.why == "")).length} sidecars, refused in {(read.filter (·.why != "")).length}"
    IO.println s!"#   Pre.check: new {(read.filter (·.new)).length}, old {(read.filter (·.old)).length}"
