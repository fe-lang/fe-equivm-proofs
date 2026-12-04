import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Where the translation of a function stops

`lake lean scripts/PlaceDebug.lean -- --run scripts/PlaceDebug.lean SIDECAR SECTION FUNCTION`: for each source block of the function whose
region does not match its machine block under the checker's value map, the first source statement that does not match and the
machine statements left there, or the terminator.  A tool for reading a `translation: F` refusal.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.H

def main (args : List String) : IO Unit := do
  match fixtureOf (← IO.FS.readFile args[0]!) args[1]! with
  | .error e => IO.println s!"reader: {e}"
  | .ok (src, low, _, r) =>
    for (_, f, fr) in placed src r do
      if f.name == args[2]! then
        match low.funcs[fr.mfunc]? with
        | none => IO.println "no machine function"
        | some mf =>
          let c := fctx src r fr f mf
          let vm := funcVm c f
          for (b, cs) in blockCalls c f do
            if (blockLower c true vm f.rets b cs).isNone then
              let some mb := c.bm.find? b.id | IO.println s!"block {b.id}: no machine block"
              let some mblk := c.mf.block? mb | IO.println s!"block {b.id}: machine block {mb} missing"
              let mut shown := false
              for i in [0:b.body.length] do
                if !shown && (walk c true vm (b.body.take (i + 1)) mb mblk.body cs).isNone then
                  shown := true
                  let ms := ((walk c true vm (b.body.take i) mb mblk.body cs).map (·.2.2.1)).getD []
                  IO.println s!"block {b.id} (machine block {mb}), statement {i}: {repr (b.body[i]?)}\n  machine statements left: {repr (ms.take 4)}"
              unless shown do IO.println s!"block {b.id}: the terminator {repr b.term} (or the phis)"
