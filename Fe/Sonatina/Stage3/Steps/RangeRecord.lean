import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Cfg.RangeCheck

/-!
# The compiler's range claims as the seed of the range checker's (`s3/kb3`, `s3/prune`)

The step record of `known_bits_simplify` and `range_branch_simplify` carries, per function, the range analysis of the compiler
(`OptFacts.RangeFacts`): the unsigned and signed interval of the values it keeps at the entry of each block.  The range checker
(`Cfg/RangeHint.lean`) takes the unsigned ones as the claims it starts from at the blocks the record names (`candidate`), keeps
the ones that are inductive (`prune`) and checks the result (`hintOk`): none of the record is trusted.  `hintOf` is that
conversion, shared by the checkers of both passes; `recordsOf` is the table of one section's function steps, by the function's
name (a name can be in the constructor section and in the runtime, so each section has its own table).
-/

namespace Fe.Sonatina.Stage3.Place.RangeRecord

open Fe.Sonatina.Cfg.RangeH

/-- The claims of a function's range analysis: at the entry of each block the unsigned interval of each value it records (the
    signed intervals, the unreachable blocks and the guarded subtractions are not read). -/
def hintOf (r : OptFacts.RangeFacts) : Hint :=
  r.entry.map fun (b, vs) => (b, vs.map fun vr => (vr.value, ⟨vr.unsigned.1, vr.unsigned.2⟩))

/-- The claims of the function steps of one section that carry the range analysis, by the function's name. -/
def recordsOf (F : List OptFacts.FuncFacts) : List (String × Hint) :=
  F.filterMap fun ff => ff.ranges.map fun r => (ff.func, hintOf r)

end Fe.Sonatina.Stage3.Place.RangeRecord
