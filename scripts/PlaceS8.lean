import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Where S8 refuses a function

`lake lean scripts/PlaceS8.lean -- --run scripts/PlaceS8.lean SIDECAR SECTION`: for each function of the section the record places, when
the section is in address-0 mode (some `alloca` or fixed block at word 0), the record's allocas and mallocs with their placement, the
derived values, and each statement that has a derived operand where it would be observed (`nonObserving`), with the statement that
defines that operand.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.H

def defOf (f : HFunc) (x : Nat) : String :=
  match f.blocks.findSome? (fun b => b.body.findSome? fun s => if s.dsts.any (·.1 == x) then some (repr s).pretty else none) with
  | some s => s
  | none => if f.params.any (·.1 == x) then "a parameter" else if f.blocks.any (fun b => b.phis.any (·.dst == x)) then "a phi" else "?"

def main (args : List String) : IO Unit := do
  match fixtureOf (← IO.FS.readFile args[0]!) args[1]! with
  | .error e => IO.println s!"reader: {e}"
  | .ok (src, low, efp, r) =>
    IO.println s!"efp={efp} arena={r.arenaBase} heapLo={r.heapLo} z={zeroMode (placed src r) ((placed src r).flatMap fun (k, f, _) => ownRanges ((facts src r (placed src r)).rangesAt k) f)}"
    let X := facts src r (placed src r)
    for (k, f, fr) in placed src r do
      let obs := !notObserved X.derived k f
      IO.println s!"function {f.name} (place {k}) observes={obs}: allocas={repr fr.allocas} mallocs={repr fr.mallocs}"
      if obs then
        IO.println s!"  derived values: {(X.derived.vals.find? k).getD []}  params {(X.derived.params.find? k).getD []}  rets {X.derived.rets.contains k}"
        for b in f.blocks do
          for s in b.body do
            let ok := nonObserving X.derived k s
            for (a, i) in s.inst.args.zipIdx do
              if X.derived.op k a && !ok.contains i then
                let d := match a with
                  | .var x => defOf f x
                  | _ => ""
                IO.println s!"  block {b.id}: {(repr s).pretty}\n    operand {i} = {repr a}, defined by {d}"
          match b.term with
          | .base (.ret _) => pure ()
          | .base (.evmReturn a l) | .base (.evmRevert a l) =>
            if X.derived.op k l then IO.println s!"  block {b.id}: terminator {(repr b.term).pretty} (length derived)"
          | t => if t.skel.args.any (X.derived.op k) then IO.println s!"  block {b.id}: terminator {(repr b.term).pretty}"
