import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.Fixture

/-!
# The allocation sites `placeCheck` refuses

`lake lean scripts/PlaceSites.lean -- --run scripts/PlaceSites.lean MANIFEST`: for each line
`label<TAB>sidecar<TAB>section` of `MANIFEST`, one line per `evm_malloc` of the section that is an exact-base heap malloc or a
fixed malloc other than a terminal one:
`label<TAB>section<TAB>function<TAB>entry?<TAB>value<TAB>kind<TAB>size<TAB>block<TAB>stmt<TAB>before`.

* `kind`: `exact-bump`, `exact-transient`, `fixed-program`, `fixed-exactEntry`, `fixed-private` (with the base in the record);
* `size`: `imm N` or `var`;
* `block`: the place of the block among the function's blocks (`0` is the entry block), `stmt` the statement's place in it;
* `before`: what lies before the site in its own block: `mallocs=…,calls=…`; and for the entry block `entryBlock`.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.H

def sizeStr (a : Operand) : String := match a with
  | .imm _ n => s!"imm {n}"
  | .var _ => "var"

def sites (text sec label : String) : List String :=
  match H.Parse.objectOfSidecar text, placementOf text sec with
  | .ok h, .ok pl =>
    let hs := if sec == "init" then h.init else h.runtime
    let r := pl.record
    hs.module.funcs.flatMap fun f =>
      let fr := (r.funcs.find? (·.name == f.name)).getD { name := f.name }
      f.blocks.zipIdx.flatMap fun (b, bi) =>
        (b.body.zipIdx).filterMap fun (s, k) =>
          match s.inst, s.dsts with
          | .base (.malloc a), [(x, _)] =>
            let before := b.body.take k
            let ms := before.filter (fun t => t.inst matches .base (.malloc _)) |>.length
            let cs := before.filter (fun t => t.inst matches .base (.call ..)) |>.length
            let kind? : Option String := match fr.mallocs.lookup x with
              | some (.heap _ (some e) true) => some s!"exact-bump base={e}"
              | some (.heap _ (some e) false) => some s!"exact-transient base={e}"
              | some (.fixed base .program) => some s!"fixed-program base={base}"
              | some (.fixed base .exactEntry) => some s!"fixed-exactEntry base={base}"
              | some (.fixed base .privateStatic) => some s!"fixed-private base={base}"
              | _ => none
            kind?.map fun kind =>
              s!"{label}\t{sec}\t{f.name}\t{f.name == hs.entry}\tv{x}\t{kind}\t{sizeStr a}\tblock={bi}/{f.blocks.length}\tstmt={k}/{b.body.length}\tmallocs={ms},calls={cs}\tparams={f.params.length}\tentryBlock={bi == 0}"
          | _, _ => none
  | .error e, _ => [s!"{label}\t{sec}\treader: {e.take 80}"]
  | _, .error e => [s!"{label}\t{sec}\treader: {e.take 80}"]

def main (args : List String) : IO Unit := do
  for l in (← IO.FS.readFile args[0]!).splitOn "\n" do
    match l.splitOn "\t" with
    | [label, path, sec] =>
      for t in sites (← IO.FS.readFile path) sec label do
        IO.println t
      (← IO.getStdout).flush
    | _ => pure ()
