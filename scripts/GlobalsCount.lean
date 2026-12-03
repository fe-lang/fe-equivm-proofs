import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Parse

/-!
# `Sidecar.embedsGlobals` on a corpus

`lake lean scripts/GlobalsCount.lean -- --run scripts/GlobalsCount.lean PATH...`: for each
`*.sidecar.json` under each `PATH` (a directory, searched recursively, or a sidecar), one line
`SIDECAR<TAB>symbols<TAB>$symbols<TAB>globals<TAB>embedsGlobals<TAB>ms`, where `symbols` is the sizes of the two
sections' symbol tables (runtime/init), `$symbols` the number of those that are globals (`$name`), `globals` the
number of globals each section's module declares, and `embedsGlobals` is `true`, `false` or `reader: …`; at the end the totals.
-/

open Fe.Sonatina Fe.Sonatina.Stage3.Place

partial def sidecars (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.isDir) then return #[dir]
  let mut out := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then out := out ++ (← sidecars e.path)
    else if e.fileName.endsWith ".sidecar.json" then out := out.push e.path
  return out

def main (args : List String) : IO Unit := do
  let mut total := 0
  let mut withSyms := 0
  let mut withGlobals := 0
  let mut withGlobalSyms := 0
  let mut acceptedWithGlobalSyms := 0
  let mut accepted := 0
  let mut bad := 0
  for dir in args do
    for p in ← sidecars dir do
      total := total + 1
      let text ← IO.FS.readFile p
      match Parse.parseSidecar text, H.Parse.objectOfSidecar text with
      | .ok s, .ok h =>
        let t0 ← IO.monoMsNow
        let ok := s.embedsGlobals h
        let t1 ← IO.monoMsNow
        let nr := h.runtime.symbols.length
        let ni := h.init.symbols.length
        let dr := (h.runtime.symbols.filter (·.1.startsWith "$")).length
        let di := (h.init.symbols.filter (·.1.startsWith "$")).length
        let gr := h.runtime.module.globals.length
        let gi := h.init.module.globals.length
        if nr + ni > 0 then withSyms := withSyms + 1
        if gr + gi > 0 then withGlobals := withGlobals + 1
        if dr + di > 0 then
          withGlobalSyms := withGlobalSyms + 1
          if ok then acceptedWithGlobalSyms := acceptedWithGlobalSyms + 1
        if ok then accepted := accepted + 1 else bad := bad + 1
        IO.println s!"{p}\t{nr}/{ni}\t{dr}/{di}\t{gr}/{gi}\t{ok}\t{t1 - t0}"
      | .error e, _ | _, .error e => IO.println s!"{p}\t-\t-\t-\treader: {e.take 80}\t0"
      (← IO.getStdout).flush
  IO.println s!"# {total} sidecars, {withSyms} with a symbol table, {withGlobals} with a declared global, {withGlobalSyms} with a `$` symbol (embedsGlobals true on {acceptedWithGlobalSyms}), embedsGlobals true {accepted}, false {bad}"
