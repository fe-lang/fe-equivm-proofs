import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.ReuseWord

/-!
# `reuse_terminal_word_buffers` over the corpus

`lake lean scripts/ReuseWordCount.lean -- --run scripts/ReuseWordCount.lean ROOT…`: for each sidecar (`*.sidecar.json`, version 12)
under each `ROOT`, the step of `reuse_terminal_word_buffers` (place 63) of each section that has one, and whether
`ReuseWord.checkUpdate` accepts it, given the object after the pass.  One line per sidecar section with a step, tab separated:
`path`, `section`, `accepted` or the reason, the number of functions the step lists.  Then, per `ROOT`, the counts: sidecars,
sidecars that cannot be read, sections with a step, steps accepted.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut unreadable := 0
    let mut withStep := 0
    let mut accepted := 0
    for p in paths do
      let text ← IO.FS.readFile p
      match S13.objectsOf text with
      | .error e =>
        unreadable := unreadable + 1
        IO.println s!"{p}\treader error\t{e}\t"
      | .ok (_, _, _, m, r, h, _) =>
        let steps : List Group.Step := m.rawMemoryCleanup
        let hAfter := Group.before (steps.drop 20) (r.before h)
        match steps[19]? with
        | some (Early.Head.Slot.step c) =>
          unless c.isEmpty do
            withStep := withStep + 1
            let n := (c.steps.map fun s => s.changed.init.length + s.changed.runtime.length).foldl (· + ·) 0
            let pc := (Group.rawPasses.getD 19 (.empty "none"))
            if pc.check hAfter (.step c) then
              accepted := accepted + 1
              IO.println s!"{p}\t\taccepted\t{n}"
            else
              let why := (pc.why hAfter (.step c)).map (·.2.2) |>.getD "?"
              IO.println s!"{p}\t\t{why}\t{n}"
        | some (Early.Head.Slot.unread why) => IO.println s!"{p}\t\tunread step: {why}\t"
        | none => IO.println s!"{p}\t\tno step 19\t"
    IO.println s!"# {root}: {paths.size} sidecars, {unreadable} unreadable, {withStep} with a step of the pass, {accepted} accepted"
