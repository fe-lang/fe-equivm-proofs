import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.BranchPruneTests

/-!
# Tests of the guarded difference (`Cfg/RangeGuard.lean`, `KbAlias`, tier 2 of `s3/wordclaims`)

`KbAlias.checkFunc false [] [] [] f f'` on hand-written pairs in the IR text syntax: a decoder's `x = sub a b` under the mask
`and x (2 ^ 64 − 1)`, in a block entered only on the edge where `word b ≤ word a`, with `a` the calldata size (an integer below
`2 ^ 64`) and `b` a parameter (possibly a pointer).  Accepted: the mask removed.  Refused, one mutant per side condition: the comparison
the other way, the edge the other way, a second predecessor, `a` with a word claim only (a parameter), `a`'s bound above the mask, a
mask that is not low and values narrower than 256 bits (neither is an entry: no mask of them is removed), the comparison made in an
earlier block, the block of the `sub` the entry block (no relation on the first entry).
The facts of the guard inside a block (`gTake`) are tested directly for the erasure of the relation and of a claim when a value is
redefined (a block that is not in SSA form, which `hPre` refuses before the guard is read).
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.GuardTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read)

/-- `known_bits_simplify`'s check of a pair, and its diagnostic. -/
def kb (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc false [] [] [] f f', whyFunc false [] [] [] f f')

def accepts (f f' : String) : Bool :=
  match kb f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) : Bool :=
  match kb f f' with
  | .ok (false, some _) => true
  | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

/-- The decoder's shape: `@C@` compares the offset `v0` (a parameter) with the length `v1` (the calldata size) and branches to
    `block9` (a revert) or `block1`, where `@B@` takes the difference. -/
def dec (cmp br body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        @C@
        @R@

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@C@" cmp |>.replace "@R@" br |>.replace "@B@" body

def masked : String := "v3.i256 = sub v1 v0;
        v4.i256 = and v3 18446744073709551615.i256;
        return v4;"

def unmasked : String := "v3.i256 = sub v1 v0;
        return v3;"

-- `gt v0 v1` false on the edge to block1: `word v0 ≤ v1`, so `sub v1 v0` is the integer `v1 − word v0 ≤ 2 ^ 64 − 1`
#guard accepts (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" masked) (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" unmasked)
-- the same relation from `lt v1 v0` false, `le v0 v1` true and `ge v1 v0` true
#guard accepts (dec "v2.i1 = lt v1 v0;" "br v2 block9 block1;" masked) (dec "v2.i1 = lt v1 v0;" "br v2 block9 block1;" unmasked)
#guard accepts (dec "v2.i1 = le v0 v1;" "br v2 block1 block9;" masked) (dec "v2.i1 = le v0 v1;" "br v2 block1 block9;" unmasked)
#guard accepts (dec "v2.i1 = ge v1 v0;" "br v2 block1 block9;" masked) (dec "v2.i1 = ge v1 v0;" "br v2 block1 block9;" unmasked)
-- the comparison the other way: `gt v1 v0` false gives `v1 ≤ word v0`, and `sub v1 v0` may wrap
#guard refuses (dec "v2.i1 = gt v1 v0;" "br v2 block9 block1;" masked) (dec "v2.i1 = gt v1 v0;" "br v2 block9 block1;" unmasked)
-- the edge the other way: block1 on `gt v0 v1` TRUE
#guard refuses (dec "v2.i1 = gt v0 v1;" "br v2 block1 block9;" masked) (dec "v2.i1 = gt v0 v1;" "br v2 block1 block9;" unmasked)
-- an unsigned comparison only: `sgt` records no condition
#guard refuses (dec "v2.i1 = sgt v0 v1;" "br v2 block9 block1;" masked) (dec "v2.i1 = sgt v0 v1;" "br v2 block9 block1;" unmasked)

/-- A second way into the block of the difference, with no relation. -/
def twoPreds (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = gt v0 v1;
        br v2 block2 block1;

    block1:
        @B@

    block2:
        v5.i1 = is_zero v0;
        br v5 block9 block1;

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (twoPreds masked) (twoPreds unmasked)

/-- `a` a parameter: only its word is claimed, and `sub a b` keeps a pointer `a`'s origin. -/
def wordOnly (body : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = gt v0 v1;
        br v2 block9 block1;

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (wordOnly masked) (wordOnly unmasked)

-- `a`'s bound above the mask: the calldata size may be `2 ^ 32` or more
#guard refuses (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" (masked.replace "18446744073709551615" "4294967295"))
  (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" unmasked)
-- a mask that is not low
#guard refuses (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" (masked.replace "18446744073709551615" "18446744073709551614"))
  (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" unmasked)

/-- Values of 64 bits: no claim is made of a value narrower than 256 bits. -/
def narrow (body : String) : String := "
func private %f(v0.i256) -> i64 {
    block0:
        v1.i256 = evm_calldata_size;
        v5.i64 = trunc v1 i64;
        v6.i64 = trunc v0 i64;
        v2.i1 = gt v6 v5;
        br v2 block9 block1;

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (narrow "v3.i64 = sub v5 v6;
        v4.i64 = and v3 4294967295.i64;
        return v4;") (narrow "v3.i64 = sub v5 v6;
        return v3;")

/-- The comparison made in an earlier block than the branch: the claims at the end of the branching block do not have it. -/
def early (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = gt v0 v1;
        jump block2;

    block2:
        br v2 block9 block1;

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (early masked) (early unmasked)

/-- The difference in the entry block, whose only predecessor is a loop's back edge: on the first entry no comparison was made. -/
def entry (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        @B@

    block1:
        v2.i1 = gt v0 v1;
        br v2 block9 block0;

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (entry "v3.i256 = sub v1 v0;
        v4.i256 = and v3 18446744073709551615.i256;
        jump block1;") (entry "v3.i256 = sub v1 v0;
        jump block1;")

/-- The relation the branch of `entry`'s block 1 gives on its edge to block 0, and the guard of block 0. -/
def entryGuard : Option (Option (Nat × Nat) × Option (Nat × Nat)) := do
  let f ← (read (entry "v3.i256 = sub v1 v0;
        v4.i256 = and v3 18446744073709551615.i256;
        jump block1;")).toOption
  let b0 ← f.block? 0
  let b1 ← f.block? 1
  return (relAt (wordHint f (hintPre f) []) b1 0, guardOf f (wordHint f (hintPre f) []) b0)

-- (`hPre` refuses a function whose entry block has a predecessor; the guard of an entry block is none in any case)
#guard entryGuard == some (some (1, 0), none)

/-- In a loop: the block of the difference is entered from the header, whose comparison is of the header's phi; the relation is that of
    each entry. -/
def loop (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        jump block1;

    block1:
        v2.i256 = phi (v0 block0) (v5 block2);
        v3.i1 = gt v2 v1;
        br v3 block9 block2;

    block2:
        @B@
        jump block1;

    block9:
        return v2;
}
".replace "@B@" body

#guard accepts (loop "v4.i256 = sub v1 v2;
        v6.i256 = and v4 18446744073709551615.i256;
        v5.i256 = add v6 1.i256;") (loop "v4.i256 = sub v1 v2;
        v5.i256 = add v4 1.i256;")
-- the difference the other way round in the loop: `v2 − v1` may wrap
#guard refuses (loop "v4.i256 = sub v2 v1;
        v6.i256 = and v4 18446744073709551615.i256;
        v5.i256 = add v6 1.i256;") (loop "v4.i256 = sub v2 v1;
        v5.i256 = add v4 1.i256;")

/-- The offset the first of the three results of a call, as in `abi_array_view`'s `Viewer`: each result of a statement of several
    results bound at a 256-bit type has the whole word (`wstep`), so the comparison is a condition of the claims about the words. -/
def callDec (cmp body : String) : String := "
func private %f() -> i256 {
    block0:
        (v0.i256, v5.i256, v6.i256) = call %g 4.i256 0.i256;
        v1.i256 = evm_calldata_size;
        @C@
        br v2 block9 block1;

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@C@" cmp |>.replace "@B@" body

#guard accepts (callDec "v2.i1 = gt v0 v1;" masked) (callDec "v2.i1 = gt v0 v1;" unmasked)
-- the comparison the other way: `sub v1 v0` may wrap
#guard refuses (callDec "v2.i1 = gt v1 v0;" masked) (callDec "v2.i1 = gt v1 v0;" unmasked)

/-- The length another result of the call: it has a word claim only, as a parameter (`wordOnly`). -/
def callLen (body : String) : String := "
func private %f() -> i256 {
    block0:
        (v0.i256, v1.i256, v6.i256) = call %g 4.i256 0.i256;
        v2.i1 = gt v0 v1;
        br v2 block9 block1;

    block1:
        @B@

    block9:
        evm_revert_word 1.i256 1.i256;
}
".replace "@B@" body

#guard refuses (callLen masked) (callLen unmasked)

/-- The claims about the words after a statement of several results: each result at a 256-bit type has the whole word, an `i1` none. -/
def wordsAfter (stmt : String) : Option (List (Nat × Iv)) := do
  let f ← (read s!"
func private %f() -> i256 \{
    block0:
        {stmt}
        return v0;
}
").toOption
  let blk ← f.block? 0
  return (factsTakeW [] blk 1).iv

#guard wordsAfter "(v0.i256, v5.i256, v6.i1) = call %g 4.i256 0.i256;" == some [(0, Iv.word), (5, Iv.word)]
#guard wordsAfter "(v0.i256, v5.i1) = uaddo 4.i256 0.i256;" == some [(0, Iv.word)]

/-! ## The facts of the guard inside a block, where a value is redefined -/

/-- `block1` of `dec` with `@B@`, its facts before statement `k`, with the integer claims and the claims about the words the checker
    derives. -/
def gAt (body : String) (k : Nat) : Option GFacts := do
  let f ← (read (dec "v2.i1 = gt v0 v1;" "br v2 block9 block1;" body)).toOption
  let blk ← f.block? 1
  return gTake .int f (deriveHint f []) (wordHint f (hintPre f) []) blk k

def relOf (body : String) (k : Nat) : Option (Option (Nat × Nat)) := (gAt body k).map (·.rel)
def ivOf (body : String) (k : Nat) : Option (List (Nat × Iv)) := (gAt body k).map (·.iv)

-- on entry: `word v0 ≤ word v1`; after the `sub`: `v3 ∈ [0, 2 ^ 64 − 1]`
#guard relOf masked 0 == some (some (1, 0))
#guard ivOf masked 1 == some [(3, ⟨0, 2 ^ 64 - 1⟩)]
-- `v0` redefined before the `sub`: the relation is gone, and the `sub` claims nothing
#guard relOf "v0.i256 = add v1 1.i256;
        v3.i256 = sub v1 v0;
        return v3;" 1 == some none
#guard ivOf "v0.i256 = add v1 1.i256;
        v3.i256 = sub v1 v0;
        return v3;" 2 == some []
-- `v3` redefined after the `sub`: its claim is gone
#guard ivOf "v3.i256 = sub v1 v0;
        v3.i256 = evm_calldata_load v1;
        return v3;" 2 == some []
-- a `sub` of other operands claims nothing
#guard ivOf "v3.i256 = sub v0 v1;
        return v3;" 1 == some []

end Fe.Sonatina.Stage3.Place.KbAlias.GuardTests
