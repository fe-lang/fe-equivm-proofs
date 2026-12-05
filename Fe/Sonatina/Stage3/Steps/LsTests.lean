import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the `load_store` checker (`s3/loops`, tier A)

`LoadStore.checkFunc` on hand-written pairs in the IR text syntax, the step `secCheckUpdate` and `checkUpdate`, and the passes
of the groups at the places 34, 51 and 58.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`; each rejected one is
rejected by both, for the reason `whyFunc` names.

Accepted: a load replaced by the value an `mstore` of the same block wrote, the store kept because the root escapes through a call;
the same with the store and the root dead; a load replaced by an earlier load of the place; the field of a struct stored beside
another; a dead `evm_malloc` with its `ptr_to_int` and a store through it; a function as it is.

Rejected: a load replaced across a store through an unknown pointer, an overlapping narrower store, a call and a block boundary
(tier B); a load replaced by a wrong value; a load replaced by the value of a narrower store or at another type; a store removed
that a later load reads, that one path reads, whose root escapes through a call, a store or a variable index; a store left in a
root whose other stores are removed; a removed `evm_sstore` or `evm_tstore`.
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

/-- The load is in the next block (tier B). -/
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
#guard rejects "statements differ" [] blkPre blkPost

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
-- the malloc and the cast go, the store stays
#guard rejects "stores: " [] mallocPre (mallocPre.replace "v1.*i256 = evm_malloc 32.i256;\n        v2.i256 = ptr_to_int v1 i256;\n" "")
-- the store goes, the malloc stays: AdceNorm's, not ours (the allocation is not read)
#guard accepts [] mallocPre (mallocPre.replace "        mstore v2 5.i256 i256;\n" "")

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
#guard rejects "statements differ" [] (escPre "mstore v5 v1 *i256;") ((escPre "mstore v5 v1 *i256;").replace "        mstore v1 v0 i256;\n" "")

/-- Two stores into one root: removing one leaves the other, a store at a write-only root. -/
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
#guard rejects "stores: " [] twoPre "
func private %f(v0.i256) {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 1.i256 i256;
        evm_stop;
}
"

/-! ## Storage -/

/-- The issue's shape: an `evm_sstore` before a path that reverts is not removed. -/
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
#guard rejects "statements differ" [] sstorePre (sstorePre.replace "        evm_sstore 0.i256 v0;\n" "")
#guard rejects "statements differ" [] (sstorePre.replace "evm_sstore" "evm_tstore")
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
#guard Group.check Group.aggregatePasses (atAgg 15 [⟨"load_store", l mallocPre, {}⟩]) (objOf (secOf [] [mallocPost]))
#guard !Group.check Group.aggregatePasses (atAgg 15 [⟨"load_store", l callPre, {}⟩]) (objOf (secOf [] [callPost]))
-- the last `load_store` (place 65) keeps `AdceNorm`'s checker: dead allocations only, no forwarding
#guard Group.check rawPcs (atRaw 21 [⟨"load_store", l (mallocPre.replace "        mstore v2 5.i256 i256;\n" ""), {}⟩])
  (objOf (secOf [] [mallocPost]))
#guard !Group.check rawPcs (atRaw 21 [⟨"load_store", l mallocPre, {}⟩]) (objOf (secOf [] [mallocPost]))
#guard !Group.check rawPcs (atRaw 21 [⟨"load_store", l keepPre, {}⟩]) (objOf (secOf [] [keepPost]))

end Fe.Sonatina.Stage3.Place.LsTests
