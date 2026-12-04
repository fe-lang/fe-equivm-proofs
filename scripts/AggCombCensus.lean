import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why
import Fe.Sonatina.Stage3.Steps.Early
import Fe.Sonatina.Stage3.Steps.EarlyFront
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.AggAlias

/-!
Census of `aggregate_combine` (place 20) with the first executable version of `AggAlias.checkFunc`:
`lake lean AggCombCensus.lean -- --run AggCombCensus.lean --standin SIDECAR…`, tab separated:

- `fn`, sidecar, place, section, function, nlost, nL, `ok` | reason: each function an `aggregate_combine` step lists, `AggAlias`
  alone, given the object after the step;
- `pass`, sidecar, place, pass, section, reason: every pass of the aggregate group that its checker refuses, as `GroupWhy`,
  place 20 as it is now (the empty checker);
- `pass20`, sidecar, `ok` | reason: the pass at place 20 with `AggAlias` for each function of each of its steps.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

def standIn (text : String) : String :=
  let one (marker repl : String) (t : String) : String :=
    match t.splitOn marker with
    | [] => t
    | first :: rest =>
      first ++ String.join (rest.map fun piece =>
        let op := piece.takeWhile (· != ';')
        s!"{repl} {op} {op}{piece.drop op.length}")
  one "evm_revert_bare_word " "evm_revert" (one "evm_return_word " "evm_return" text)

/-- The verdict of `AggAlias` on each function of each step of the pass at index `i` of a group, given the object `h` after the
    group. -/
def fnVerdicts (path : String) (place i : Nat) (cs : List Group.Step) (h : H.Object) : List String × Option String :=
  match cs[i]? with
  | none | some (.unread _) => ([], some "unread")
  | some (.step ch) =>
    let hDropped := ch.dropped.before (Group.before (cs.drop (i + 1)) h)
    let rows := ch.steps.zipIdx.flatMap fun (s, j) =>
      let hStep := Group.subsBefore (ch.steps.drop (j + 1)) hDropped
      let one (sec : String) (S' : H.HSection) (f : H.HFunc) : (String × Option String) :=
        match S'.module.func? f.name with
        | none => (s!"fn\t{path}\t{place}\t{sec}\t{f.name}\t0\t0\tnot in the object after the step", some s!"{f.name}: missing")
        | some f' =>
          if decide (f' = f) then (s!"fn\t{path}\t{place}\t{sec}\t{f.name}\t0\t0\tok", none)
          else
            let l := AggAlias.lost f f'
            let L := AggAlias.aliases f f'
            let w := AggAlias.whyFunc S'.module.structs S'.module.globals f f'
            (s!"fn\t{path}\t{place}\t{sec}\t{f.name}\t{l.length}\t{L.length}\t{(w.getD "ok").replace "\t" " "}",
              w.map fun r => s!"{f.name}: {r}")
      s.changed.init.map (one "init" hStep.init) ++ s.changed.runtime.map (one "runtime" hStep.runtime)
    (rows.map (·.1), rows.findSome? (·.2))

def main (args : List String) : IO Unit := do
  let (stand, paths) := match args with
    | "--standin" :: rest => (true, rest)
    | rest => (false, rest)
  for p in paths do
    let text ← IO.FS.readFile p
    match objectsOf (if stand then standIn text else text) with
    | .error e => IO.println s!"error\t{p}\t{e}"
    | .ok (_, _, e, m, r, h, _) =>
      let h₀ := m.before (r.before h)
      let hEnd := e.postValidatePrune.before h₀
      let vs := Group.verdicts Group.aggregatePasses e.aggregateCleanup hEnd
      for (v, i) in vs.zipIdx do
        if i != 1 then
          if let some (n, sec, why) := v then
            IO.println s!"pass\t{p}\t{plAggregate + i}\t{n}\t{sec}\t{why.replace "\t" " "}"
      let (rows, verdict) := fnVerdicts p (plAggregate + 1) 1 e.aggregateCleanup hEnd
      for r in rows do IO.println r
      IO.println s!"pass20\t{p}\t{(verdict.getD "ok").replace "\t" " "}"
