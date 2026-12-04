import Fe.Sonatina.Stage3.Place.Fixture

/-!
# `Place.diagnose` on a manifest, without the proofs

`lake lean scripts/PlaceProto.lean -- --run scripts/PlaceProto.lean MANIFEST`: for each line `label<TAB>sidecar<TAB>section`, one line
`label<TAB>section<TAB>verdict`: `accepted`, the first reason `diagnose` gives, or why the sidecar cannot be read.  It imports only the
checker, so it runs while the proofs that follow the checker are being changed.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place

def main (args : List String) : IO Unit := do
  for l in (← IO.FS.readFile args[0]!).splitOn "\n" do
    match l.splitOn "\t" with
    | [label, path, sec] =>
      let v := match fixtureOf (← IO.FS.readFile path) sec with
        | .error e => s!"reader: {e.take 100}"
        | .ok (src, low, efp, r) => (diagnose src low efp r).getD "accepted"
      IO.println s!"{label}\t{sec}\t{v}"
      (← IO.getStdout).flush
    | _ => pure ()
