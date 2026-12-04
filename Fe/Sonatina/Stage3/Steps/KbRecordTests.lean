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

/-- The conversion reads the unsigned interval of each value at each block, by function, and nothing else. -/
def facts1 : List OptFacts.FuncFacts :=
  [{ func := "f", ranges := some ⟨[2], [(1, [⟨7, (0, 8), (-1, 8)⟩, ⟨9, (3, 3), (3, 3)⟩]), (4, [])], [5]⟩ },
   { func := "g" }]

#guard RangeRecord.recordsOf facts1 == [("f", [(1, [(7, ⟨0, 8⟩), (9, ⟨3, 3⟩)]), (4, [])])]
#guard RangeRecord.recordsOf [] == []

end Fe.Sonatina.Stage3.Place.KbAlias.Tests
