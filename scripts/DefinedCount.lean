import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Cfg.DefinedH

/-!
# `hPre` on a corpus

`lake lean scripts/DefinedCount.lean -- --run scripts/DefinedCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the object before `fold_fresh`
(`S13.objectsOf`, `Pre.Rec.before`) and run `Cfg.hPre` on every function of both its sections.
Prints one line per rejected function, `path<TAB>section<TAB>function<TAB>reason<TAB>where`, then
one line per sidecar, `path<TAB>sidecar<TAB>functions<TAB>accepted<TAB>rejected` (or
`path<TAB>reader error<TAB>message`), and per `ROOT` the totals: sidecars, readable ones, function
instances (a library function is counted once per sidecar), accepted, rejected, sidecars with a
rejection, the rejected by reason, and `DISAGREES` for a function on which `hPre` and `hWhy`
differ (a bug of the diagnostic); and the size of what was checked: blocks, phis, statements, the
functions of more than one block and the functions with a phi.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

/-- The functions of the object before `fold_fresh`. -/
def funcsOf (h : H.Object) : List H.HFunc := h.init.module.funcs ++ h.runtime.module.funcs

/-- The verdicts on the functions of the object before `fold_fresh`: section, function, reason
    and where (`DISAGREES` when `hPre` and `hWhy` differ), `none` for accepted. -/
def verdicts (h : H.Object) : List (String × String × Option (String × String)) :=
  [("init", h.init), ("runtime", h.runtime)].flatMap fun (sec, s) =>
    s.module.funcs.map fun f =>
      let why := Cfg.hWhy f
      (sec, f.name, if Cfg.hPre f == why.isNone then why else some ("DISAGREES", f.name))

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut readable := 0
    let mut total := 0
    let mut accepted := 0
    let mut bad : List String := []
    let mut badSidecars := 0
    let mut blocks := 0
    let mut phis := 0
    let mut stmts := 0
    let mut multi := 0
    let mut withPhi := 0
    for p in paths do
      match objectsOf (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\treader error\t{e}"
      | .ok (_, _, _, _, r, h, _) =>
        readable := readable + 1
        let vs := verdicts (r.before h)
        let rej := vs.filterMap fun (sec, name, w) => w.map fun (k, wh) => (sec, name, k, wh)
        for (sec, name, k, wh) in rej do
          IO.println s!"{p}\t{sec}\t{name}\t{k}\t{wh}"
        IO.println s!"{p}\tsidecar\t{vs.length}\t{vs.length - rej.length}\t{rej.length}"
        for f in funcsOf (r.before h) do
          blocks := blocks + f.blocks.length
          phis := phis + (f.blocks.map (·.phis.length)).sum
          stmts := stmts + (f.blocks.map (·.body.length)).sum
          if f.blocks.length > 1 then multi := multi + 1
          if f.blocks.any (!·.phis.isEmpty) then withPhi := withPhi + 1
        total := total + vs.length
        accepted := accepted + (vs.length - rej.length)
        bad := bad ++ rej.map (·.2.2.1)
        if !rej.isEmpty then badSidecars := badSidecars + 1
    IO.println s!"# {root}: {paths.size} sidecars, {readable} read, {total} functions, \
      {accepted} accepted, {total - accepted} rejected, {badSidecars} sidecars with a rejection"
    IO.println s!"#   {blocks} blocks, {phis} phis, {stmts} statements; {multi} functions of more \
      than one block, {withPhi} with a phi"
    for (k, n) in countBy bad do
      IO.println s!"#   {n} {k}"
