import Fe.Sonatina.Stage3.Steps.KbAliasTests
import Fe.Sonatina.Stage3.Steps.RangeRecord

/-!
# Tests of the compiler's claims as the seed of the checker's (`KbAlias.recordsOf`, `Group.kbAliasAs`, `s3/kb3`)

A loop counter `v1 = phi (0, v6)` with the guard `lt v1 8`: the claims derived from the statements start from the entry edge
(`[0, 0]`), which the back edge breaks, so none is left and the mask `and (shl 3 v1) (2 ^ 64 - 1)` is not redundant.  The
compiler's claim `v1 ∈ [0, 8]` at the header is inductive, and `hintOk` checks it, so the mask is.  A claim that is not inductive
(`v1 ∈ [0, 7]`) leaves the pair refused.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Cfg.RangeH

def whyWith (record : Hint) (pre post : String) : Option String :=
  let (s, g, f) := readMod [] pre
  whyFunc s g record f (readFn [] post).2

def acceptsWith (record : Hint) (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  parses [] pre && parses [] post &&
    (checkFunc s g record f (readFn [] post).2 ||
      dbgTrace s!"rejected: {repr (whyWith record pre post)}" fun _ => false)

def rejectsWith (record : Hint) (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  parses [] pre && parses [] post && !checkFunc s g record f (readFn [] post).2

def loopPre : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v6 block2);
        v2.i1 = lt v1 8.i256;
        br v2 block2 block3;

    block2:
        v4.i256 = shl 3.i256 v1;
        v5.i256 = and v4 18446744073709551615.i256;
        v7.i256 = add v5 v0;
        v6.i256 = add v1 1.i256;
        jump block1;

    block3:
        return v1;
}
"

def loopPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v6 block2);
        v2.i1 = lt v1 8.i256;
        br v2 block2 block3;

    block2:
        v4.i256 = shl 3.i256 v1;
        v7.i256 = add v4 v0;
        v6.i256 = add v1 1.i256;
        jump block1;

    block3:
        return v1;
}
"

/-- The compiler's claim: `v1` is in `[0, 8]` at the entry of block 1. -/
def loopRecord : Hint := [(1, [(1, ⟨0, 8⟩)])]

#guard rejectsWith [] loopPre loopPost
#guard acceptsWith loopRecord loopPre loopPost
#guard rejectsWith [(1, [(1, ⟨0, 7⟩)])] loopPre loopPost
#guard rejectsWith [(1, [(1, ⟨0, 0⟩)])] loopPre loopPost

/-- A recorded claim that is not inductive is dropped and does not hide the derived one: `v5 = and v0 255` has the derived claim
    `[0, 255]` at block 1, so `and v5 255` is redundant, with the record's `[0, 1]` for `v5` (stronger, not inductive) as well. -/
def strongPre : String := "
func private %main() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v6.i256 = and v5 255.i256;
        v7.i256 = add v6 1.i256;
        return v7;
}
"

def strongPost : String := "
func private %main() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v7.i256 = add v5 1.i256;
        return v7;
}
"

#guard acceptsWith [] strongPre strongPost
#guard acceptsWith [(1, [(5, ⟨0, 1⟩)])] strongPre strongPost
#guard acceptsWith [(1, [(5, ⟨0, 255⟩)])] strongPre strongPost
-- a mask that is not redundant stays refused, with any record
#guard rejectsWith [(1, [(5, ⟨0, 1⟩)])] (strongPre.replace "and v5 255" "and v5 127") strongPost

/-- The conversion reads the unsigned interval of each value at each block, by function, and nothing else. -/
def facts1 : List OptFacts.FuncFacts :=
  [{ func := "f", ranges := some ⟨[2], [(1, [⟨7, (0, 8), (-1, 8)⟩, ⟨9, (3, 3), (3, 3)⟩]), (4, [])], [5]⟩ },
   { func := "g" }]

#guard RangeRecord.recordsOf facts1 == [("f", [(1, [(7, ⟨0, 8⟩), (9, ⟨3, 3⟩)]), (4, [])])]
#guard RangeRecord.recordsOf [] == []

end Fe.Sonatina.Stage3.Place.KbAlias.Tests
