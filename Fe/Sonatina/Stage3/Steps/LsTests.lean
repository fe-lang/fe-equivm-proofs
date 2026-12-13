import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the `load_store` checker (`s3/loops`, tiers A and B)

`LoadStore.checkFunc` on hand-written pairs in the IR text syntax, the step `secCheckUpdate` and `checkUpdate`, and the passes
of the groups at the places 34, 51 and 58.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`; each rejected one is
rejected by both, for the reason `whyFunc` names.

Accepted: a load replaced by the value an `mstore` of the same block wrote, and through a chain of two forwarded loads; the store
kept because the root escapes through a call; the same with the store and the root dead; a load replaced by an earlier load of the
place; the field of a struct stored beside another, and the words of an `evm_malloc` at an `add` of an immediate to its
`ptr_to_int`; a dead `evm_malloc` with its `ptr_to_int` and stores through it and through an `add` of an immediate; an overwritten
store removed while its root keeps the last one; the stores of one write-only root removed while another root keeps its store (the
plan takes only the first); a function as it is.  Before an exit that reads no memory (`evm_stop`, an `evm_revert` of no bytes),
hop 2b removes stores whatever their root: through an `add` of a variable, of a root that escapes through a store, the last store
of a root that keeps the overwritten one.

Tier B (`## Across blocks`): a load replaced by a value stored in an earlier block, through a diamond where both sides keep the fact,
past a loop that writes another field, by a phi's value, and after a loop that stores the place by the header's load (the claims
are found again from the predecessors' ends, not only deleted); rejected: a join where one predecessor lacks the fact or the two give
another value, a loop that writes the place on its back edge, a call or a store through an unknown pointer in a block between, a
claim at the entry block, a claim a predecessor does not give, and a claim that names a value not in scope or a phi of its block
(`hintOk` on hand-written claims).

Private roots (`## Private roots`): a load replaced across a call, a store through a parameter, and byte writers (`memzero`,
`evm_mcopy`, `evm_code_copy`, `evm_calldata_copy`, `evm_mstore8`) into another root or a parameter, when no operand of them is
derived from the load's root and nothing lets the root out; rejected: a byte writer into the root, the root passed to a call, the
root's pointer held in another root's cells (the store of it lets it out), and the root an operand of a call or `evm_mcopy`.

Rejected: a chain through a load the output keeps, or through a load the scan does not forward; a load replaced across a store
through an unknown pointer, an overlapping narrower store, an overlapping store at an `add` of an immediate, a store at an `add`
of a variable, a call; a load replaced by a wrong value; a load replaced by the value of a narrower store or at another type; a
store removed that a later load reads, that one path reads, whose root escapes through a call, a store or a variable index (the
store before a `return`); the last store of a root removed while the overwritten one stays (before a `return`); a store removed
from a root read after it while another root keeps its store; a removed `evm_sstore` or `evm_tstore` that no later store of its
block overwrites.
-/

namespace Fe.Sonatina.Stage3.Place.LsTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def why (types : List String) (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  LoadStore.whyFunc s g f (readFn types post).2

def agree (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  LoadStore.checkFunc s g f (readFn types post).2 == (why types pre post).isNone

def accepts (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (LoadStore.checkFunc s g f (readFn types post).2 && agree types pre post) ||
    dbgTrace s!"rejected: {repr (why types pre post)}" fun _ => false

/-- The pair is rejected, with a reason that contains `r`. -/
def rejects (r : String) (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why types pre post
  (!LoadStore.checkFunc s g f (readFn types post).2 && agree types pre post && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-! ## Forwarding -/

/-- The value stored is loaded back; the root escapes through a call, so the store stays. -/
def keepPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"

def keepPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        call %g v1;
        return v0;
}
"

#guard accepts [] keepPre keepPost
-- a function as it is
#guard accepts [] keepPre keepPre
-- the value is not the one stored
#guard rejects "terminator differs" [] keepPre (keepPost.replace "return v0;" "return 1.i256;")
-- the load is kept in the output but its use replaced
#guard !(LoadStore.checkFunc (readMod [] keepPre).1 (readMod [] keepPre).2.1 (readMod [] keepPre).2.2
  (readFn [] (keepPre.replace "return v2;" "return v0;")).2)

/-- A call between the store and the load. -/
def callPre : String := keepPre.replace "mstore v1 v0 i256;\n        v2.i256 = mload v1 i256;\n        call %g v1;"
  "mstore v1 v0 i256;\n        call %g v1;\n        v2.i256 = mload v1 i256;"
def callPost : String := keepPost

#guard accepts [] callPre callPre
#guard rejects "statements differ" [] callPre callPost

/-- A store through an unknown pointer between the store and the load. -/
def unkPre : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        mstore v5 7.i256 i256;
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
def unkPost : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        mstore v5 7.i256 i256;
        call %g v1;
        return v0;
}
"
#guard accepts [] unkPre unkPre
#guard rejects "statements differ" [] unkPre unkPost

/-- The load is in the next block (tier B: the fact is claimed at its entry). -/
def blkPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        jump block1;

    block1:
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
def blkPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        jump block1;

    block1:
        call %g v1;
        return v0;
}
"
#guard accepts [] blkPre blkPre
#guard accepts [] blkPre blkPost

/-- A chain: `v4` is forwarded to `v3`, itself a forwarded load of `v0`; both go, and `v4`'s uses get `v0` (`StoFwd.resolve`). -/
def reslPre (ld : String) : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = alloca i256;
        mstore v1 v0 i256;
        v3.i256 = mload " ++ ld ++ " i256;
        mstore v2 v3 i256;
        v4.i256 = mload v2 i256;
        call %g v1 v2;
        return v4;
}
"
def reslPost : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = alloca i256;
        mstore v1 v0 i256;
        mstore v2 v0 i256;
        call %g v1 v2;
        return v0;
}
"
#guard accepts [] (reslPre "v1") (reslPre "v1")
#guard accepts [] (reslPre "v1") reslPost
-- the output keeps the middle load: the chain stops at it
#guard rejects "terminator differs" [] (reslPre "v1")
  ((reslPost.replace "        mstore v2 v0 i256;\n" "        v3.i256 = mload v1 i256;\n        mstore v2 v3 i256;\n"))
-- the middle load reads a parameter's pointer, not forwardable: no chain
#guard rejects "statements differ" [] (reslPre "v5") reslPost


/-! ## Across blocks (tier B) -/

/-- A diamond: the store before the branch gives the load after the join its value, whichever side runs. -/
def diaPre (arm1 arm2 : String) : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        br v0 block1 block2;

    block1:
        " ++ arm1 ++ "
        jump block3;

    block2:
        " ++ arm2 ++ "
        jump block3;

    block3:
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
def diaPost (arm1 arm2 : String) : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        br v0 block1 block2;

    block1:
        " ++ arm1 ++ "
        jump block3;

    block2:
        " ++ arm2 ++ "
        jump block3;

    block3:
        call %g v1;
        return v0;
}
"
#guard accepts [] (diaPre "v3.i256 = add v0 1.i256;" "v4.i256 = add v0 2.i256;") (diaPost "v3.i256 = add v0 1.i256;" "v4.i256 = add v0 2.i256;")
-- a side that stores another value, a store through an unknown pointer, a call: the fact is lost on one side
#guard rejects "statements differ" [] (diaPre "mstore v1 7.i256 i256;" "v4.i256 = add v0 2.i256;")
  (diaPost "mstore v1 7.i256 i256;" "v4.i256 = add v0 2.i256;")
#guard rejects "statements differ" [] (diaPre "v3.i256 = add v0 1.i256;" "mstore v5 7.i256 i256;")
  (diaPost "v3.i256 = add v0 1.i256;" "mstore v5 7.i256 i256;")
#guard rejects "statements differ" [] (diaPre "call %g v1;" "v4.i256 = add v0 2.i256;")
  (diaPost "call %g v1;" "v4.i256 = add v0 2.i256;")
-- a side that stores the same value again keeps the fact; a store to another root does too
#guard accepts [] (diaPre "mstore v1 v0 i256;" "v4.i256 = add v0 2.i256;") (diaPost "mstore v1 v0 i256;" "v4.i256 = add v0 2.i256;")

/-- A join where each side stores its own value: the facts differ, nothing is forwarded (no phi is made). -/
def joinPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        br v0 block1 block2;

    block1:
        mstore v1 v0 i256;
        jump block3;

    block2:
        mstore v1 1.i256 i256;
        jump block3;

    block3:
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
#guard accepts [] joinPre joinPre
#guard rejects "terminator differs" [] joinPre (joinPre.replace "        call %g v1;\n        return v2;" "        call %g v1;\n        return v0;")
-- the same value on both sides is forwarded
def join2Pre : String := joinPre.replace "mstore v1 1.i256 i256;" "mstore v1 v0 i256;"
#guard accepts [] join2Pre (join2Pre.replace "        v2.i256 = mload v1 i256;\n" "" |>.replace "return v2;" "return v0;")
-- the store on one side only
def join1Pre : String := joinPre.replace "        mstore v1 1.i256 i256;\n" ""
#guard accepts [] join1Pre join1Pre
#guard rejects "statements differ" [] join1Pre (join1Pre.replace "        v2.i256 = mload v1 i256;\n" "" |>.replace "return v2;" "return v0;")

/-- A loop: the store before it gives the load in its body the value when the body writes another field only. -/
def loopPre (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*@layout_2 = alloca @layout_2;
        v2.*i256 = gep v1 0.i64 0.i64;
        v3.*i256 = gep v1 0.i64 1.i64;
        mstore v2 v0 i256;
        jump block1;

    block1:
        v4.i256 = phi (0.i256 block0) (v7 block1);
        " ++ body ++ "
        v7.i256 = add v4 1.i256;
        v8.i1 = lt v7 10.i256;
        br v8 block1 block2;

    block2:
        call %g v1;
        return v7;
}
"
def loopPost (body : String) : String := (loopPre body).replace "v5.i256 = mload v2 i256;\n        " ""
  |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;"
def loopRd : String := "v5.i256 = mload v2 i256;\n        v6.i256 = add v5 v4;"
#guard accepts l2 (loopPre loopRd) (loopPre loopRd |>.replace "v5.i256 = mload v2 i256;\n        " "" |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;")
#guard accepts l2 (loopPre ("mstore v3 v4 i256;\n        " ++ loopRd))
  ((loopPre ("mstore v3 v4 i256;\n        " ++ loopRd)).replace "v5.i256 = mload v2 i256;\n        " "" |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;")
-- the body writes the place: the back edge loses the fact
#guard rejects "statements differ" l2 (loopPre ("mstore v2 v4 i256;\n        " ++ loopRd))
  ((loopPre ("mstore v2 v4 i256;\n        " ++ loopRd)).replace "v5.i256 = mload v2 i256;\n        " "" |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;")
-- a store after the load in the body, to the place, reaches the next iteration's load
#guard rejects "named in the output" l2 (loopPre (loopRd ++ "\n        mstore v2 v6 i256;"))
  ((loopPre (loopRd ++ "\n        mstore v2 v6 i256;")).replace "v5.i256 = mload v2 i256;\n        " "" |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;")
-- a call in the loop
#guard rejects "named in the output" l2 (loopPre ("call %g v1;\n        " ++ loopRd))
  ((loopPre ("call %g v1;\n        " ++ loopRd)).replace "v5.i256 = mload v2 i256;\n        " "" |>.replace "v6.i256 = add v5 v4;" "v6.i256 = add v0 v4;")

/-- Blocks between: a call, and a store through an unknown pointer that may alias, lose the fact. -/
def chainPre (mid : String) : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        jump block1;

    block1:
        " ++ mid ++ "
        jump block2;

    block2:
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
def chainPost (mid : String) : String := "
func private %f(v0.i256, v5.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        jump block1;

    block1:
        " ++ mid ++ "
        jump block2;

    block2:
        call %g v1;
        return v0;
}
"
#guard accepts [] (chainPre "v3.i256 = add v0 1.i256;") (chainPost "v3.i256 = add v0 1.i256;")
#guard rejects "statements differ" [] (chainPre "call %g v1;") (chainPost "call %g v1;")
#guard rejects "statements differ" [] (chainPre "call %g;") (chainPost "call %g;")
#guard rejects "statements differ" [] (chainPre "mstore v5 3.i256 i256;") (chainPost "mstore v5 3.i256 i256;")

-- an overlapping narrower store in a block between kills the fact
#guard accepts [] (chainPre "v9.*i128 = bitcast v1 *i128;") (chainPost "v9.*i128 = bitcast v1 *i128;")
#guard rejects "statements differ" [] (chainPre "v9.*i128 = bitcast v1 *i128;\n        mstore v9 3.i128 i128;")
  (chainPost "v9.*i128 = bitcast v1 *i128;\n        mstore v9 3.i128 i128;")

/-- The value is an immediate; the value is another load's; an aggregate is stored in one block and loaded in the next. -/
def immPre : String := keepPre.replace "mstore v1 v0 i256;" "mstore v1 5.i256 i256;" |>.replace "mstore v1 5.i256 i256;\n        v2.i256 = mload v1 i256;\n        call %g v1;"
  "mstore v1 5.i256 i256;\n        jump block1;\n\n    block1:\n        v2.i256 = mload v1 i256;\n        call %g v1;"
def immPost : String := immPre.replace "        v2.i256 = mload v1 i256;\n" "" |>.replace "return v2;" "return 5.i256;"
#guard accepts [] immPre immPost
#guard rejects "terminator differs" [] immPre (immPost.replace "5.i256;" "6.i256;")

def ldPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        v2.i256 = mload v1 i256;
        jump block1;

    block1:
        v3.i256 = mload v1 i256;
        v4.i256 = add v2 v3;
        call %g v1;
        return v4;
}
"
#guard accepts [] ldPre ((ldPre.replace "        v3.i256 = mload v1 i256;\n" "").replace "add v2 v3" "add v2 v2")


/-- The fact names a phi of the loop header: it is claimed after the loop, not at the header's entry. -/
def phiPre (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        jump block1;

    block1:
        v2.i256 = phi (v0 block0) (v4 block1);
        " ++ body ++ "
        mstore v1 v2 i256;
        v4.i256 = add v2 1.i256;
        v8.i1 = lt v4 10.i256;
        br v8 block1 block2;

    block2:
        v6.i256 = mload v1 i256;
        call %g v1;
        return v6;
}
"
#guard accepts [] (phiPre "") ((phiPre "").replace "        v6.i256 = mload v1 i256;\n" "" |>.replace "return v6;" "return v2;")
-- a load at the header sees the value of the previous iteration, not of the entry
#guard rejects "a call is never removed" [] (phiPre "v7.i256 = mload v1 i256;\n        call %g v7;")
  ((phiPre "v7.i256 = mload v1 i256;\n        call %g v7;").replace "v7.i256 = mload v1 i256;\n        call %g v7;" "call %g v2;")

/-! ## Private roots (T-OLS-3)

A root that no statement, phi or terminator lets out (`MemAvail.privRoots`: not an operand of a call, the value of a store, a
byte count or offset, or an operand of an instruction the scan cannot read) is reached only through addresses derived from it, so
a statement none of whose operands is derived from it keeps its facts (`MemAvail.keepPriv`).  A byte writer writes through its
destination (and `evm_mcopy` reads through its source); neither lets the root out, but the root's facts end at one that names
it. -/

/-- A store into the root `v1`, the lines `mid`, then a load of it: `v8` is another root, `v9` a pointer parameter. -/
def privPre (mid : String) : String := "
func private %f(v0.i256, v9.*i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v8.**i256 = alloca *i256;
        mstore v1 v0 i256;
        " ++ mid ++ "
        v2.i256 = mload v1 i256;
        return v2;
}
"

/-- The load forwarded, and the store into `v1` (now a root nothing reads) removed. -/
def privPost (mid : String) : String :=
  ((privPre mid).replace "        v2.i256 = mload v1 i256;\n" "").replace "        mstore v1 v0 i256;\n" "" |>.replace "return v2;"
    "return v0;"

/-- The load removed, the store kept. -/
def privDrop (mid : String) : String :=
  (privPre mid).replace "        v2.i256 = mload v1 i256;\n" "" |>.replace "return v2;" "return v0;"

-- the private roots: `v1`, and `v8` unless a line lets it out
#guard (let (st, _, f) := readMod [] (privPre "call %g;")
  MemAvail.inPriv (MemAvail.privRoots st f) 1 && MemAvail.inPriv (MemAvail.privRoots st f) 8)
#guard (let (st, _, f) := readMod [] (privPre "call %g v8;")
  MemAvail.inPriv (MemAvail.privRoots st f) 1 && !MemAvail.inPriv (MemAvail.privRoots st f) 8)
#guard (let (st, _, f) := readMod [] (privPre "evm_mcopy v8 v9 32.i256;")
  MemAvail.inPriv (MemAvail.privRoots st f) 1 && MemAvail.inPriv (MemAvail.privRoots st f) 8)

-- kept: a call, one that lets another root out, a store through a parameter, byte writers into another root or a parameter, a
-- copy out of another root whose cells hold a pointer the store let out
#guard ["call %g;", "call %g v8;", "v3.i256 = call %g v9;", "mstore v9 3.i256 i256;", "memzero v8 32.i256;",
    "evm_mcopy v8 v9 32.i256;", "evm_mcopy v9 v8 32.i256;", "evm_code_copy v8 0.i256 32.i256;",
    "evm_calldata_copy v9 v0 32.i256;", "evm_mstore8 v9 v0;", "mstore v8 v9 *i256;\n        evm_mcopy v9 v8 32.i256;"].all
  fun mid => accepts [] (privPre mid) (privPost mid) && accepts [] (privPre mid) (privPre mid)

-- a byte writer into the root (`evm_mcopy`, `evm_code_copy`, `memzero`, `evm_mstore8`): the fact ends
#guard ["evm_mcopy v1 v9 32.i256;", "evm_code_copy v1 0.i256 32.i256;", "memzero v1 32.i256;", "evm_mstore8 v1 v0;"].all
  fun mid => accepts [] (privPre mid) (privPre mid) && rejects "statements differ" [] (privPre mid) (privDrop mid)
-- a copy out of the root names it too
#guard rejects "statements differ" [] (privPre "evm_mcopy v9 v1 32.i256;") (privDrop "evm_mcopy v9 v1 32.i256;")
-- the root passed to a call lets it out: the call ends the fact
#guard rejects "statements differ" [] (privPre "call %g v1;") (privDrop "call %g v1;")
-- the root's pointer stored in another root's cells lets it out, so a copy out of those cells (which may then hold a pointer
-- into its block) ends the fact: the copied cells never point into a private block
#guard rejects "statements differ" [] (privPre "mstore v8 v1 *i256;\n        evm_mcopy v9 v8 32.i256;")
  (privDrop "mstore v8 v1 *i256;\n        evm_mcopy v9 v8 32.i256;")
#guard (let (st, _, f) := readMod [] (privPre "mstore v8 v1 *i256;\n        evm_mcopy v9 v8 32.i256;")
  !MemAvail.inPriv (MemAvail.privRoots st f) 1 && MemAvail.inPriv (MemAvail.privRoots st f) 8)
-- the byte count of a copy lets the root out (it is no address)
#guard rejects "statements differ" [] (privPre "v3.i256 = ptr_to_int v1 i256;\n        evm_mcopy v9 v8 v3;")
  (privDrop "v3.i256 = ptr_to_int v1 i256;\n        evm_mcopy v9 v8 v3;")
#guard (let (st, _, f) := readMod [] (privPre "v3.i256 = ptr_to_int v1 i256;\n        evm_mcopy v9 v8 v3;")
  !MemAvail.inPriv (MemAvail.privRoots st f) 1)

/-! ### The claims `hintOk` checks -/

def hk (s : String) (R : MemAvail.Entry) : Bool :=
  let (st, _, f) := readMod [] s
  MemAvail.hintOk st f (MemAvail.privRoots st f) R

def hkOf (s : String) : MemAvail.Entry :=
  let (st, _, f) := readMod [] s
  MemAvail.availHint st f (MemAvail.privRoots st f)

def fact (root off : Nat) (val : Operand) : MemAvail.Fact := ⟨root, off, .int 256, 32, val⟩

-- the claims the checker finds are inductive; none claimed at the entry block
#guard hk blkPre (hkOf blkPre)
#guard hkOf blkPre == [(1, [fact 1 0 (.var 0)]), (0, [])]
-- a claim at the entry block
#guard !hk blkPre [(0, [fact 1 0 (.var 0)]), (1, [])]
-- a claim the predecessor does not give (another value, another offset, another root)
#guard hk blkPre [(0, []), (1, [fact 1 0 (.var 0)])]
#guard !hk blkPre [(0, []), (1, [fact 1 0 (.imm 256 5)])]
#guard !hk blkPre [(0, []), (1, [fact 1 8 (.var 0)])]
#guard !hk blkPre [(0, []), (1, [fact 7 0 (.var 0)])]
-- a join where one side lacks the fact
#guard hk join1Pre (hkOf join1Pre)
#guard !hk join1Pre [(0, []), (1, [fact 1 0 (.var 0)]), (2, []), (3, [fact 1 0 (.var 0)])]
#guard (hkOf join1Pre).lookup 3 == some []
-- a loop: the header claims the fact only if the back edge keeps it
#guard hk (loopPre ("mstore v3 v4 i256;\n        " ++ loopRd)) (hkOf (loopPre ("mstore v3 v4 i256;\n        " ++ loopRd)))
#guard !hk (loopPre ("mstore v2 v4 i256;\n        " ++ loopRd)) [(0, []), (1, [fact 2 0 (.var 0)]), (2, [])]
-- a claim that names a value of a later block, or a phi of its block
#guard !hk (phiPre "") [(0, []), (1, [fact 1 0 (.var 2)]), (2, [])]
#guard !hk (phiPre "") [(0, []), (1, []), (2, [fact 1 0 (.var 99)])]



/-- A loop whose body stores the place: once the entry's claim is gone, the header's load makes the fact, and the load after the
    loop reads it (`EntryHint.hint` finds the claims again from the predecessors' ends; deleting claims alone loses it). -/
def regainPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        jump block1;

    block1:
        v2.i256 = mload v1 i256;
        v3.i1 = lt v2 10.i256;
        br v3 block2 block3;

    block2:
        v4.i256 = add v2 1.i256;
        mstore v1 v4 i256;
        jump block1;

    block3:
        v5.i256 = mload v1 i256;
        call %g v1;
        return v5;
}
"
#guard hk regainPre (hkOf regainPre)
#guard (hkOf regainPre).lookup 3 == some [fact 1 0 (.var 2)]
#guard accepts [] regainPre (regainPre.replace "        v5.i256 = mload v1 i256;\n" "" |>.replace "return v5;" "return v2;")

/-- A narrower store, then a wider load. -/
def narrowPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 5.i128 i128;
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"
def narrowPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 5.i128 i128;
        call %g v1;
        return 5.i256;
}
"
#guard accepts [] narrowPre narrowPre
#guard rejects "statements differ" [] narrowPre narrowPost

/-- An earlier load of the place gives the later one its value. -/
def loadPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        v2.i256 = mload v1 i256;
        v3.i256 = mload v1 i256;
        v4.i256 = add v2 v3;
        call %g v1;
        return v4;
}
"
def loadPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        v2.i256 = mload v1 i256;
        v4.i256 = add v2 v2;
        call %g v1;
        return v4;
}
"
#guard accepts [] loadPre loadPost
#guard rejects "statements differ" [] loadPre (loadPost.replace "add v2 v2" "add v2 1.i256")

/-- Two fields of a struct: a store to the second does not kill the first's value; a narrower store at the first does. -/
def fieldPre : String := "
func private %f(v0.i256, v8.i256) -> i256 {
    block0:
        v1.*@layout_2 = alloca @layout_2;
        v2.*i256 = gep v1 0.i64 0.i64;
        v3.*i256 = gep v1 0.i64 1.i64;
        mstore v2 v0 i256;
        mstore v3 v8 i256;
        v4.i256 = mload v2 i256;
        call %g v1;
        return v4;
}
"
def fieldPost : String := "
func private %f(v0.i256, v8.i256) -> i256 {
    block0:
        v1.*@layout_2 = alloca @layout_2;
        v2.*i256 = gep v1 0.i64 0.i64;
        v3.*i256 = gep v1 0.i64 1.i64;
        mstore v2 v0 i256;
        mstore v3 v8 i256;
        call %g v1;
        return v0;
}
"
def overPre : String := fieldPre.replace "mstore v3 v8 i256;"
  "v5.*i128 = bitcast v2 *i128;\n        mstore v5 3.i128 i128;"
def overPost : String := fieldPost.replace "mstore v3 v8 i256;"
  "v5.*i128 = bitcast v2 *i128;\n        mstore v5 3.i128 i128;"

#guard accepts l2 fieldPre fieldPost
#guard accepts l2 overPre overPre
#guard rejects "statements differ" l2 overPre overPost

/-- Two words of an `evm_malloc`, the second at an `add` of an immediate to the `ptr_to_int`: a store to it does not kill the
    first's value, with the immediate on either side; a store 16 bytes in does, and so does one at an `add` of a variable. -/
def addPre : String := "
func private %f(v0.i256, v8.i256, v9.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        v2.i256 = ptr_to_int v1 i256;
        v3.i256 = add v2 32.i256;
        mstore v2 v0 i256;
        mstore v3 v8 i256;
        v4.i256 = mload v2 i256;
        call %g v1;
        return v4;
}
"
def addPost : String := (addPre.replace "        v4.i256 = mload v2 i256;\n" "").replace "return v4;" "return v0;"

#guard accepts [] addPre addPost
#guard accepts [] (addPre.replace "add v2 32.i256" "add 32.i256 v2") (addPost.replace "add v2 32.i256" "add 32.i256 v2")
#guard rejects "statements differ" [] (addPre.replace "add v2 32.i256" "add v2 16.i256")
  (addPost.replace "add v2 32.i256" "add v2 16.i256")
#guard rejects "statements differ" [] (addPre.replace "add v2 32.i256" "add v2 v9") (addPost.replace "add v2 32.i256" "add v2 v9")

/-- An aggregate stored and loaded back; a narrower store into its first field kills the fact. -/
def aggPre : String := "
func private %f(v0.@layout_2) {
    block0:
        v1.*@layout_2 = alloca @layout_2;
        mstore v1 v0 @layout_2;
        v4.@layout_2 = mload v1 @layout_2;
        call %g v4;
        call %g v1;
        evm_stop;
}
"
def aggPost : String := "
func private %f(v0.@layout_2) {
    block0:
        v1.*@layout_2 = alloca @layout_2;
        mstore v1 v0 @layout_2;
        call %g v0;
        call %g v1;
        evm_stop;
}
"
def aggNarrowPre : String := aggPre.replace "v4.@layout_2 = mload"
  "v2.*i256 = gep v1 0.i64 0.i64;\n        mstore v2 5.i256 i256;\n        v4.@layout_2 = mload"
def aggNarrowPost : String := aggPost.replace "call %g v0;"
  "v2.*i256 = gep v1 0.i64 0.i64;\n        mstore v2 5.i256 i256;\n        call %g v0;"

#guard accepts l2 aggPre aggPost
#guard accepts l2 aggNarrowPre aggNarrowPre
#guard rejects "a call is never removed" l2 aggNarrowPre aggNarrowPost

-- the aggregate stored in one block, loaded in the next
def aggBlkPre : String := aggPre.replace "        v4.@layout_2 = mload v1 @layout_2;" "        jump block1;\n\n    block1:\n        v4.@layout_2 = mload v1 @layout_2;"
def aggBlkPost : String := aggPost.replace "        call %g v0;" "        jump block1;\n\n    block1:\n        call %g v0;"
#guard accepts l2 aggBlkPre aggBlkPost

/-! ## Dead stores and allocations -/

/-- The store, the load and the root go: the value is forwarded. -/
def deadPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"
def deadPre : String := keepPre.replace "        call %g v1;\n" ""

#guard accepts [] deadPre deadPost
-- the store is removed but the load is kept
#guard rejects "statements differ" [] deadPre "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = mload v1 i256;
        return v2;
}
"

/-- `evm_malloc`, `ptr_to_int` and a store through it, before a revert: the corpus's Decoder shape. -/
def mallocPre : String := "
func private %f(v0.i256) {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        v2.i256 = ptr_to_int v1 i256;
        mstore v2 5.i256 i256;
        evm_revert 0.i256 0.i256;
}
"
def mallocPost : String := "
func private %f(v0.i256) {
    block0:
        evm_revert 0.i256 0.i256;
}
"
#guard accepts [] mallocPre mallocPost
-- the malloc and the cast go, the store stays: the plan leaves the root out (the output keeps its store), and the store names
-- the removed cast
#guard rejects "a result of a removed statement is named in the output" [] mallocPre
  (mallocPre.replace "v1.*i256 = evm_malloc 32.i256;\n        v2.i256 = ptr_to_int v1 i256;\n" "")
-- the store goes, the malloc stays: AdceNorm's, not ours (the allocation is not read)
#guard accepts [] mallocPre (mallocPre.replace "        mstore v2 5.i256 i256;\n" "")
-- a second store at an `add` of an immediate goes too; at an `add` of a variable the root's values reach an `add` the check does
-- not read, so the root is not write-only: before the revert of no bytes both stores go by hop 2b (no run reads their bytes
-- before it), but before a `return` the stores stay, and the dead code check refuses to remove the root they name
def malloc2Pre (k : String) : String := (mallocPre.replace "evm_malloc 32.i256" "evm_malloc 64.i256").replace
  "        mstore v2 5.i256 i256;\n"
  ("        mstore v2 5.i256 i256;\n        v3.i256 = add v2 " ++ k ++ ";\n        mstore v3 6.i256 i256;\n")
#guard accepts [] (malloc2Pre "32.i256") mallocPost
#guard accepts [] (malloc2Pre "v0") mallocPost
#guard rejects "a result of a removed statement is named in the output" []
  ((malloc2Pre "v0").replace "evm_revert 0.i256 0.i256" "return") (mallocPost.replace "evm_revert 0.i256 0.i256" "return")

/-- A store the later load reads (a call between them keeps the load), removed. -/
def readPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        call %g;
        v2.i256 = mload v1 i256;
        return v2;
}
"
#guard accepts [] readPre readPre
#guard rejects "statements differ" [] readPre (readPre.replace "        mstore v1 v0 i256;\n" "")

/-- A store that one path reads. -/
def pathPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        br v0 block1 block2;

    block1:
        v2.i256 = mload v1 i256;
        return v2;

    block2:
        return 0.i256;
}
"
#guard accepts [] pathPre pathPre
#guard rejects "statements differ" [] pathPre (pathPre.replace "        mstore v1 v0 i256;\n" "")

/-- The root's pointer escapes: through a call, a store of it, a variable `gep`. -/
def escPre (use : String) : String := "
func private %f(v0.i256, v5.*i256) {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 v0 i256;
        " ++ use ++ "
        evm_stop;
}
"
#guard accepts [] (escPre "call %g v1;") (escPre "call %g v1;")
#guard rejects "statements differ" [] (escPre "call %g v1;") ((escPre "call %g v1;").replace "        mstore v1 v0 i256;\n" "")
-- a store of the pointer: before the `evm_stop` the root's store goes by hop 2b (nothing reads memory before it); before a
-- `return` it stays
#guard accepts [] (escPre "mstore v5 v1 *i256;") ((escPre "mstore v5 v1 *i256;").replace "        mstore v1 v0 i256;\n" "")
#guard rejects "statements differ" [] ((escPre "mstore v5 v1 *i256;").replace "evm_stop" "return")
  (((escPre "mstore v5 v1 *i256;").replace "evm_stop" "return").replace "        mstore v1 v0 i256;\n" "")

/-- Two stores into one root: the first is overwritten (hop 2b's window) and goes; the root keeps the second, so the plan
    leaves it out of the write-only roots (`deadVals`). -/
def twoPre : String := "
func private %f(v0.i256) {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        mstore v1 1.i256 i256;
        evm_stop;
}
"
#guard accepts [] twoPre "
func private %f(v0.i256) {
    block0:
        evm_stop;
}
"
#guard accepts [] twoPre "
func private %f(v0.i256) {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 1.i256 i256;
        evm_stop;
}
"
-- the last store goes and the overwritten one stays: nothing reads the last store's bytes before the `evm_stop` (hop 2b); before
-- a `return`, no window covers the removed one, and the root keeps a store
#guard accepts [] twoPre "
func private %f(v0.i256) {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        evm_stop;
}
"
#guard rejects "statements differ" [] (twoPre.replace "evm_stop" "return") "
func private %f(v0.i256) {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        return;
}
"

/-- Two write-only roots: the output removes the stores of one and keeps the other's, so the plan takes only the first. -/
def plandPre (read : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        v2.*i256 = alloca i256;
        mstore v2 1.i256 i256;
        call %g;
        " ++ read ++ "
}
"
def plandPost (read : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.*i256 = alloca i256;
        mstore v2 1.i256 i256;
        call %g;
        " ++ read ++ "
}
"
#guard accepts [] (plandPre "return v0;") (plandPost "return v0;")
-- the first root is read after the store the output removes (the call keeps the load): not write-only, refused
#guard rejects "statements differ" [] (plandPre "v3.i256 = mload v1 i256;\n        return v3;")
  ((plandPost "v3.i256 = mload v1 i256;\n        return v3;").replace "        v2.*i256"
    "        v1.*i256 = alloca i256;\n        v2.*i256")

/-! ## Storage -/

/-- The issue's shape: an `evm_sstore` before a path that reverts is not removed (`StoDead`: no store of its block
    overwrites it). -/
def sstorePre : String := "
func private %f(v0.i256) {
    block0:
        evm_sstore 0.i256 v0;
        br v0 block1 block2;

    block1:
        evm_sstore 0.i256 1.i256;
        evm_stop;

    block2:
        evm_revert 0.i256 0.i256;
}
"
#guard accepts [] sstorePre sstorePre
#guard rejects "storage stores" [] sstorePre (sstorePre.replace "        evm_sstore 0.i256 v0;\n" "")
#guard rejects "storage stores" [] (sstorePre.replace "evm_sstore" "evm_tstore")
  ((sstorePre.replace "evm_sstore" "evm_tstore").replace "        evm_tstore 0.i256 v0;\n" "")

/-! ## The step and the passes -/

def secOf (types : List String) (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (types : List String) (fn : String) : HFunc := (readFn types fn).2

def objOf (S : HSection) : H.Object := ⟨S, S⟩

-- a function the step changed is the pass's output's pre-image; one it did not change is the section's own
#guard LoadStore.secCheckUpdate (secOf [] [keepPost]) [funcOf [] keepPre]
#guard LoadStore.secCheckUpdate (secOf [] [deadPost]) [funcOf [] deadPre]
#guard LoadStore.secCheckUpdate (secOf [] [keepPre]) [funcOf [] keepPre]
#guard LoadStore.secCheckUpdate (secOf [] [keepPost]) []
-- a function the section lacks; one that is not the pass's output
#guard !LoadStore.secCheckUpdate (secOf [] [mallocPost]) [funcOf [] keepPre]
#guard !LoadStore.secCheckUpdate (secOf [] [callPost]) [funcOf [] callPre]
#guard LoadStore.checkUpdate (objOf (secOf [] [deadPost])) [funcOf [] deadPre] [funcOf [] deadPre]
#guard !LoadStore.checkUpdate (objOf (secOf [] [callPost])) [funcOf [] callPre] []
#guard !LoadStore.checkUpdate (objOf (secOf [] [callPost])) [] [funcOf [] callPre]

def l (t : String) : Pre.Changed := ⟨[funcOf [] t], [funcOf [] t]⟩

def rawPcs := Group.rawPasses

def atRaw (k : Nat) (ss : List Group.Sub) : List Group.Step := (Group.empty rawPcs).set k (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)

def atAgg (k : Nat) (ss : List Group.Sub) : List Group.Step :=
  (Group.empty Group.aggregatePasses).set k (.step ⟨ss, ⟨[], []⟩, ⟨[], []⟩⟩)

-- places 51 and 58 (the passes 7 and 14 of the raw cleanup) and place 34 (the pass 15 of the aggregate cleanup)
#guard [7, 14].all fun k =>
  Group.check rawPcs (atRaw k [⟨"load_store", l keepPre, {}⟩]) (objOf (secOf [] [keepPost])) &&
  Group.check rawPcs (atRaw k [⟨"load_store", l mallocPre, {}⟩]) (objOf (secOf [] [mallocPost])) &&
  !Group.check rawPcs (atRaw k [⟨"load_store", l callPre, {}⟩]) (objOf (secOf [] [callPost])) &&
  !Group.check rawPcs (atRaw k [⟨"load_store", l sstorePre, {}⟩])
    (objOf (secOf [] [sstorePre.replace "        evm_sstore 0.i256 v0;\n" ""])) &&
  (Group.why rawPcs (atRaw k [⟨"load_store", l callPre, {}⟩]) (objOf (secOf [] [callPost]))).any
    fun (p, _, r) => p == "load_store" && has r "load_store: f: dead code: "
-- a load forwarded from the previous block is accepted at the places 34, 51 and 58 too
#guard [7, 14].all fun k => Group.check rawPcs (atRaw k [⟨"load_store", l blkPre, {}⟩]) (objOf (secOf [] [blkPost]))
#guard Group.check Group.aggregatePasses (atAgg 15 [⟨"load_store", l blkPre, {}⟩]) (objOf (secOf [] [blkPost]))
#guard !Group.check rawPcs (atRaw 21 [⟨"load_store", l blkPre, {}⟩]) (objOf (secOf [] [blkPost]))
#guard Group.check Group.aggregatePasses (atAgg 15 [⟨"load_store", l mallocPre, {}⟩]) (objOf (secOf [] [mallocPost]))
#guard !Group.check Group.aggregatePasses (atAgg 15 [⟨"load_store", l callPre, {}⟩]) (objOf (secOf [] [callPost]))
-- the last `load_store` (place 65) keeps `AdceNorm`'s checker: dead allocations only, no forwarding
#guard Group.check rawPcs (atRaw 21 [⟨"load_store", l (mallocPre.replace "        mstore v2 5.i256 i256;\n" ""), {}⟩])
  (objOf (secOf [] [mallocPost]))
#guard !Group.check rawPcs (atRaw 21 [⟨"load_store", l mallocPre, {}⟩]) (objOf (secOf [] [mallocPost]))
#guard !Group.check rawPcs (atRaw 21 [⟨"load_store", l keepPre, {}⟩]) (objOf (secOf [] [keepPost]))

end Fe.Sonatina.Stage3.Place.LsTests
