import Fe.Sonatina.Steps.Machine
import Fe.Sonatina.Parse

/-!
# Tests of the sidecar reader's records

`ReadTests/gen.py` writes mutations of the record of a real sidecar's runtime section
(`SccpPruneTests/real_is_null_O1.sidecar.json`) and `ReadTests/cases.txt`, each with the error
the reader must give it: a version-5 lowering without `machine_steps` or with a `null` one, a
record in a version-4 sidecar, a malformed field, an unknown step kind, a key the writer does
not write (in the record, a pass, a step, a function step, a snapshot, a summary, the facts, the
SCCP and GVN facts, an inserted phi, a finite loop), a key it always writes missing, a function
twice in the lowered functions or in a step.  A version-4 sidecar without a record reads, with
the empty record.  Evaluated at elaboration, not proved.
-/

namespace Fe.Sonatina.Steps.ReadTests

open Lean

-- Each case of `cases.txt`: read with the error it names, or read if it names none.
#eval show IO Unit from do
  let dir := "Fe/Sonatina/Steps/ReadTests"
  for line in (← IO.FS.readFile s!"{dir}/cases.txt").splitOn "\n" do
    let [name, why] := line.splitOn "\t" | continue
    match Parse.parseSidecar (← IO.FS.readFile s!"{dir}/{name}.sidecar.json"), why with
    | .ok s, "" =>
      unless ["init", "runtime"].all fun n => (s.stepsOf n).lowered.isEmpty &&
          (s.stepsOf n).passes.isEmpty do
        throw (IO.userError s!"{name}: a record in a version-4 sidecar")
    | .ok _, _ => throw (IO.userError s!"{name}: read, expected {why}")
    | .error e, "" => throw (IO.userError s!"{name}: {e}")
    | .error e, _ =>
      unless (e.splitOn why).length > 1 do throw (IO.userError s!"{name}: {e}, expected {why}")

-- A fact key the record does not have is an error, `ranges` is kept unread.
#guard (Schemas.readFacts [("foo", "1")]).toOption.isNone
#guard (Schemas.readFacts [("ranges", "{}")]).toOption.map (·.unread) == some ["ranges"]

-- A number the record writes as a string is plain decimal, as in the corpus (`Parse.decimal?`):
-- `"1_0"` and `"010"` are not `10`, which `String.toNat?` reads them as.  Each mutant is an error
-- in each place a number is read; its twin reads.
/-- The demanded masks of the facts `"demanded_bits": [[a, "3"]]`. -/
def demandOf (a : String) : Option (Option (List (Nat × Nat))) :=
  (Schemas.readFacts [("demanded_bits", s!"[[{a}, \"3\"]]")]).toOption.map (·.demanded)
#guard demandOf "\"10\"" == some (some [(10, 3)])
#guard demandOf "\"0\"" == some (some [(0, 3)])
#guard demandOf "10" == some (some [(10, 3)])
#guard demandOf "\"115792089237316195423570985008687907853269984665640564039457584007913129639934\"" ==
  some (some [(2 ^ 256 - 2, 3)])
#guard ["1_0", "010", "00", "_1", "1_", "+1", "-1", "1 ", " 1", "0x10", "", "٣"].all fun a =>
  demandOf s!"\"{a}\"" == none
#guard (Schemas.readFacts [("known_bits", "[[\"1\", \"2\", \"3\"]]")]).toOption.map (·.knownBits) ==
  some [(1, 2, 3)]
#guard ["[[\"1_0\", \"2\", \"3\"]]", "[[\"1\", \"02\", \"3\"]]", "[[\"1\", \"2\", \"3_\"]]"].all fun v =>
  (Schemas.readFacts [("known_bits", v)]).toOption.isNone
#guard (Schemas.readFacts [("sccp", "{\"consts\": [[\"1\", \"2\"]], \"dead_edges\": [[\"3\", \"4\"]]}")]).toOption.map
    (fun F => (F.consts, F.deadEdges)) == some (some [(1, 2)], [(3, 4)])
#guard ["{\"consts\": [[\"1_0\", \"2\"]], \"dead_edges\": []}",
    "{\"consts\": [], \"dead_edges\": [[\"3\", \"04\"]]}"].all fun v =>
  (Schemas.readFacts [("sccp", v)]).toOption.isNone
#guard (Schemas.readFacts [("finite_loops", "[{\"header\": \"1\", \"latch\": \"2\", \"iv\": \"3\", \"step\": \"4\", \"exit\": \"5\"}]")]).toOption.map
    (·.finiteLoops) == some [(1, 2, 3, 4, 5)]
#guard (Schemas.readFacts [("finite_loops", "[{\"header\": \"1\", \"latch\": \"2\", \"iv\": \"3\", \"step\": \"4\", \"exit\": \"5_0\"}]")]).toOption.isNone

end Fe.Sonatina.Steps.ReadTests
