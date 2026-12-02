/-!
# Decimal numbers as the writers print them

Sonatina's `ModuleWriter` and the sidecar's writer (Fe's `sidecar.rs`) print a natural number in
plain decimal: ASCII digits and no leading zero.  `String.toNat?` reads more (`_` as a separator,
`1_0` is `10`, and leading zeros), so a reader of text the compiler writes uses `decimal?`.  It
is a module of its own so that the record's reader (`Steps/SchemasFacts.lean`), which imports
nothing of the parser, and the IR parser (`Parse.lean`) share one definition.
-/

namespace Fe.Sonatina.Parse

/-- A natural number as Sonatina's writer prints one: ASCII digits only and no leading zero
    (`0` is the one number that starts with `0`).  `String.toNat?` reads `_` as a separator
    (`1_0` is `10`) and leading zeros, which no text of the corpus has (value ids, block ids,
    array lengths, spill-slot immediates, the numbers of a step's facts that the record writes as
    strings), so no reader uses it on the compiler's output. -/
def decimal? (s : String) : Option Nat :=
  match s.toList with
  | c :: cs =>
    if (c :: cs).all Char.isDigit && (c != '0' || cs.isEmpty) then
      some ((c :: cs).foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
    else none
  | [] => none

end Fe.Sonatina.Parse
