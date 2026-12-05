import Fe.Sonatina.Stage3.Steps.KbAliasTests
import Fe.Sonatina.Stage3.Steps.RangeRecord

/-!
# Tests of the compiler's claims as the seed of the checker's (`KbAlias.recordsOf`, `Group.kbAliasAs`, `s3/kb3`)

A loop counter `v1 = phi (0, v6)` with the guard `lt v1 8`: the forward claims start from the entry edge (`[0, 0]`), which the back
edge breaks; the claims around loops (`RangeH.loopHintT`) find `v1 ∈ [0, 8]` at the header from the guard, so the mask
`and (shl 3 v1) (2 ^ 64 - 1)` is redundant with no record, and a recorded claim that is not inductive is dropped without effect.  With the
guard `ne v1 8` no interval bound comes back from the edges (`8` is no end of the widened claim), and only the compiler's claim
`v1 ∈ [0, 8]` at the header, inductive (`hintOk` checks it: the edge where `v1 ≠ 8` drops the end `8`), makes the mask redundant; a claim
that is not inductive (`v1 ∈ [0, 7]`) leaves the pair refused.  The loop stores `add v5 v0`, so every bit of the mask's value is read and
the check of a demand round (`KbDemand`, which reads nothing of an undemanded value) does not take the pair either.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Cfg.RangeH

def whyWith (record : Hint) (pre post : String) : Option String :=
  let (s, g, f) := readMod [] pre
  whyFunc false s g record f (readFn [] post).2

def acceptsWith (record : Hint) (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  parses [] pre && parses [] post &&
    (checkFunc false s g record f (readFn [] post).2 ||
      dbgTrace s!"rejected: {repr (whyWith record pre post)}" fun _ => false)

def rejectsWith (record : Hint) (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  parses [] pre && parses [] post && !checkFunc false s g record f (readFn [] post).2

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
        mstore v0 v7 i256;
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
        mstore v0 v7 i256;
        v6.i256 = add v1 1.i256;
        jump block1;

    block3:
        return v1;
}
"

/-- The compiler's claim: `v1` is in `[0, 8]` at the entry of block 1. -/
def loopRecord : Hint := [(1, [(1, ⟨0, 8⟩)])]

#guard acceptsWith [] loopPre loopPost
#guard acceptsWith loopRecord loopPre loopPost
#guard acceptsWith [(1, [(1, ⟨0, 7⟩)])] loopPre loopPost
#guard acceptsWith [(1, [(1, ⟨0, 0⟩)])] loopPre loopPost

/-- The same loop exiting on `ne v1 8`. -/
def loopNe (s : String) : String := s.replace "v2.i1 = lt v1 8.i256;" "v2.i1 = ne v1 8.i256;"

#guard rejectsWith [] (loopNe loopPre) (loopNe loopPost)
#guard acceptsWith loopRecord (loopNe loopPre) (loopNe loopPost)
#guard rejectsWith [(1, [(1, ⟨0, 7⟩)])] (loopNe loopPre) (loopNe loopPost)
#guard rejectsWith [(1, [(1, ⟨0, 0⟩)])] (loopNe loopPre) (loopNe loopPost)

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

/-! ### The record can only add (`deriveHint` meets the record-free claims with the record-seeded ones) -/

/-- A recorded claim UPSTREAM that `prune` drops must not take a derived claim downstream with it: block 1 records `v5 ∈ [0, 1]`
    (not inductive: the derived claim is `[0, 255]`), and block 2's derived claim for `v5` comes through block 1. -/
def upPre : String := "
func private %main() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v8.i256 = add v5 1.i256;
        jump block2;

    block2:
        v6.i256 = and v5 255.i256;
        v7.i256 = add v6 v8;
        return v7;
}
"

def upPost : String := "
func private %main() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        jump block1;

    block1:
        v8.i256 = add v5 1.i256;
        jump block2;

    block2:
        v7.i256 = add v5 v8;
        return v7;
}
"

#guard acceptsWith [] upPre upPost
-- the record names every block, block 2 with nothing, and claims too much for `v5` at block 1
#guard acceptsWith [(0, []), (1, [(5, ⟨0, 1⟩)]), (2, [])] upPre upPost
#guard acceptsWith [(1, [(5, ⟨0, 1⟩)]), (2, [(5, ⟨0, 1⟩)])] upPre upPost
-- a valid recorded claim that is WEAKER than the derived one does not hide it
#guard acceptsWith [(1, [(5, ⟨0, 65535⟩)]), (2, [(5, ⟨0, 65535⟩)])] upPre upPost
#guard acceptsWith [(1, [(5, ⟨0, 65535⟩)])] strongPre strongPost
-- a valid recorded claim that is STRONGER than nothing derived (the loop header) is used: `loopRecord` above
-- a mask that is not redundant stays refused with any of these records
#guard rejectsWith [(0, []), (1, [(5, ⟨0, 1⟩)]), (2, [])] (upPre.replace "and v5 255" "and v5 127") upPost

/-- With no record the claims are the record-free ones (and, in a loop, the claims around it), and a record never loses one of them. -/
def claimsOf (record : Hint) (pre : String) : Hint := deriveHint (readMod [] pre).2.2 record

#guard claimsOf [] upPre == prune (readMod [] upPre).2.2 40 (candidate (readMod [] upPre).2.2 [])
/-- The forward claims of `pre` with the record (`recordHintT`). -/
def forwardOf (record : Hint) (pre : String) : Hint :=
  let f := (readMod [] pre).2.2
  recordHintT .int f (hintPre f) (candidate f []) record

#guard forwardOf [] loopPre == prune (readMod [] loopPre).2.2 40 (candidate (readMod [] loopPre).2.2 [])
#guard (claimsOf [] loopPre).atLeast (forwardOf [] loopPre)
-- the claim around the loop: `v1 ∈ [0, 8]` at the header
#guard ((claimsOf [] loopPre).get 1).lookup 1 == some ⟨0, 8⟩
#guard (claimsOf [(0, []), (1, [(5, ⟨0, 1⟩)]), (2, [])] upPre).atLeast (claimsOf [] upPre)
#guard (claimsOf loopRecord loopPre).atLeast (claimsOf [] loopPre)
#guard meetAll [(1, ⟨0, 9⟩), (2, ⟨3, 4⟩), (1, ⟨2, 20⟩)] == [(1, ⟨2, 9⟩), (2, ⟨3, 4⟩)]
#guard meetHints [(1, [(5, ⟨0, 9⟩)])] [(1, [(5, ⟨2, 20⟩), (6, ⟨1, 1⟩)]), (2, [(7, ⟨0, 0⟩)])]
  == [(1, [(5, ⟨2, 9⟩), (6, ⟨1, 1⟩)]), (2, [(7, ⟨0, 0⟩)])]

/-- The conversion reads the unsigned interval of each value at each block, by function, and nothing else. -/
def facts1 : List OptFacts.FuncFacts :=
  [{ func := "f", ranges := some ⟨[2], [(1, [⟨7, (0, 8), (-1, 8)⟩, ⟨9, (3, 3), (3, 3)⟩]), (4, [])], [5]⟩ },
   { func := "g" }]

#guard RangeRecord.recordsOf facts1 == [("f", [(1, [(7, ⟨0, 8⟩), (9, ⟨3, 3⟩)]), (4, [])])]
#guard RangeRecord.recordsOf [] == []

end Fe.Sonatina.Stage3.Place.KbAlias.Tests
