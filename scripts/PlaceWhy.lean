import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Why `placeCheck` refuses a section

`lake lean scripts/PlaceWhy.lean -- --run scripts/PlaceWhy.lean MANIFEST`: for each line
`label<TAB>sidecar<TAB>section` of `MANIFEST`, one line
`label<TAB>section<TAB>S14<TAB>symbols<TAB>spill<TAB>embeds<TAB>sites<TAB>record<TAB>functions`:

* `S14`: `accepted`, or the first reason `Place.diagnose` gives (the rule's exact text);
* `symbols`, `spill`, `embeds`: the other conjuncts of `Sidecar.placeCheck` for the section
  (`placeSec`'s symbol, entry and fixed-region test, `spillLinkSec`, `embedsGlobalsAt`), as `true` or `false`;
* `sites`: the section's allocation sites by kind (`alloca`, bumping heap, exact-base heap, transient heap,
  fixed terminal, fixed program, fixed exact-entry, fixed private-static);
* `record`: `arena_base`, `heap_lo`, whether the fixed spill slots are in use, the number of reserves;
* `functions`: the section's function count.

Or `reader: …` for a section whose record the reader refuses.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.H

def kindCounts (r : Record) : String := Id.run do
  let mut alloca := 0
  let mut bump := 0
  let mut exact := 0
  let mut transient := 0
  let mut term := 0
  let mut prog := 0
  let mut entry := 0
  let mut priv := 0
  for fr in r.funcs do
    alloca := alloca + fr.allocas.length
    for (_, m) in fr.mallocs do
      match m with
      | .heap _ (some _) _ => exact := exact + 1
      | .heap _ none true => bump := bump + 1
      | .heap _ none false => transient := transient + 1
      | .fixed _ .terminal => term := term + 1
      | .fixed _ .program => prog := prog + 1
      | .fixed _ .exactEntry => entry := entry + 1
      | .fixed _ .privateStatic => priv := priv + 1
  return s!"alloca={alloca} bump={bump} exact={exact} transient={transient} fixedTerminal={term} fixedProgram={prog} fixedExactEntry={entry} fixedPrivate={priv}"

/-- `placeSec`'s test other than `check`: the symbol table, the entry and the fixed region. -/
def symbolsOk (t : Sidecar) (hs : HSection) (name : String) : Bool :=
  match t.objects.find? (·.name == t.object) with
  | none => false
  | some obj => match obj.sections.find? (·.name == name) with
    | none => false
    | some sec => match t.section? name with
      | none => false
      | some code => hs.symbols == code.symbols && hs.entry == sec.entry && hs.module.fixedLimit == some 0

def line (text sec : String) : String :=
  match Parse.parseSidecar text, H.Parse.objectOfSidecar text, placementOf text sec with
  | .ok s, .ok h, .ok pl =>
    let hs := if sec == "init" then h.init else h.runtime
    let low := s.asLowered.machineOf sec
    let rec' := pl.record.withHints hs low
    match (s.asLowered.section? sec).bind (·.lowering) with
    | none => "no lowering"
    | some l =>
      let d := (diagnose hs l.machine l.entryFreePtr rec').getD "accepted"
      let symbols := symbolsOk s.asLowered hs sec
      let spill := spillLinkSec s hs sec rec'
      let embeds := s.embedsGlobalsAt sec hs
      s!"{d}\t{symbols}\t{spill}\t{embeds}\t{kindCounts rec'}\tarena={rec'.arenaBase} heapLo={rec'.heapLo} fixedSlots={rec'.fixedSlots} reserves={(rec'.funcs.map (·.reserves.length)).foldl (· + ·) 0}\t{hs.module.funcs.length}"
  | .error e, _, _ => s!"reader: {e.take 100}"
  | _, .error e, _ => s!"reader: {e.take 100}"
  | _, _, .error e => s!"reader: {e.take 100}"

def main (args : List String) : IO Unit := do
  for l in (← IO.FS.readFile args[0]!).splitOn "\n" do
    match l.splitOn "\t" with
    | [label, path, sec] =>
      IO.println s!"{label}\t{sec}\t{line (← IO.FS.readFile path) sec}"
      (← IO.getStdout).flush
    | _ => pure ()
