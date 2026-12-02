import Fe.Sonatina.Stage3.Steps.MemLegRead

/-!
# Tests of the memory legalization checker (`s3/memleg`)

`MemLeg.checkFunc` on hand-written pairs in the IR text syntax (read by the handover reader) and
on real pairs of corpus v16: the three examples of review 53, every function the legalization
changed in FeConstant and in the `Aborter` contract.  Each rejected mutant is rejected for the
reason it should be (`MemLeg.whyFunc`).  The section and object checks; one accepted pair decided
by the kernel.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def hdr (types : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ types) ++ "\n"

/-- The struct table and the first function of a module text with these type declarations. -/
def readFn (types : List String) (fn : String) : List (String × List Ty) × HFunc :=
  match H.Parse.parseModule (hdr types ++ fn) with
  | .ok m => (m.structs, m.funcs.head?.getD default)
  | .error e => panic! e

def why (types : List String) (pre post : String) : Option String :=
  let (s, f) := readFn types pre
  whyFunc s f (readFn types post).2

def accepts (types : List String) (pre post : String) : Bool :=
  let w := why types pre post
  w.isNone || dbgTrace s!"rejected: {repr w}" fun _ => false

/-- The pair is rejected, for the reason `r`. -/
def rejects (r : String) (types : List String) (pre post : String) : Bool :=
  let w := why types pre post
  w == some r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-! ## One field, one extract: `Aborter`'s `input` (review 53, example 1) -/

def l3 : List String := ["type @layout_3 = {i256};"]

def inputPre : String := "
func private %input() -> i256 {
    block0:
        v3.i256 = call %impl_CallData__new;
        v4.@layout_3 = agg.make @layout_3 v3;
        v2.i256 = extract_value v4 0.i256;
        return v2;
}
"

def inputPost : String := "
func private %input() -> i256 {
    block0:
        v5.*@layout_3 = alloca @layout_3;
        v3.i256 = call %impl_CallData__new;
        v7.*i256 = gep v5 0.i64 0.i64;
        mstore v7 v3 i256;
        v8.*i256 = gep v5 0.i64 0.i64;
        v9.i256 = mload v8 i256;
        return v9;
}
"

#guard accepts l3 inputPre inputPost

/-! ## The extract is in another block: `Aborter`'s `size` -/

def sizePre : String := "
func inline(always) private %size(v16.i256) -> i256 {
    block0:
        v17.@layout_3 = agg.make @layout_3 v16;
        v1.i256 = evm_calldata_size;
        v4.i256 = extract_value v17 0.i256;
        v5.i1 = gt v4 v1;
        br v5 block4 block3;

    block3:
        v8.i256 = extract_value v17 0.i256;
        v18.i256 = sub v1 v8;
        v19.i1 = lt v1 v8;
        br v19 block5 block6;

    block4:
        v15.i256 = phi (0.i256 block0) (v14 block6);
        return v15;

    block5:
        evm_revert_word 1313373041.i256 17.i256;

    block6:
        v14.i256 = call %downcast_truncate v18;
        jump block4;
}
"

def sizePost : String := "
func inline(always) private %size(v16.i256) -> i256 {
    block0:
        v20.*@layout_3 = alloca @layout_3;
        v22.*i256 = gep v20 0.i64 0.i64;
        mstore v22 v16 i256;
        v1.i256 = evm_calldata_size;
        v23.*i256 = gep v20 0.i64 0.i64;
        v24.i256 = mload v23 i256;
        v5.i1 = gt v24 v1;
        br v5 block4 block3;

    block3:
        v25.*i256 = gep v20 0.i64 0.i64;
        v26.i256 = mload v25 i256;
        v18.i256 = sub v1 v26;
        v19.i1 = lt v1 v26;
        br v19 block5 block6;

    block4:
        v15.i256 = phi (0.i256 block0) (v14 block6);
        return v15;

    block5:
        evm_revert_word 1313373041.i256 17.i256;

    block6:
        v14.i256 = call %downcast_truncate v18;
        jump block4;
}
"

#guard accepts l3 sizePre sizePost

/-! ## A call between the `agg.make` and the `extract_value` (review 53, example 2) -/

def l0 : List String := ["type @layout_0 = {i256};"]

def allocPre : String := "
func inline(always) private %alloc__g1d2b() -> i256 {
    block0:
        v6.i256 = call %alloc_uninit__g1d2b;
        v7.@layout_0 = agg.make @layout_0 v6;
        v2.i256 = extract_value v7 0.i256;
        call %zero_bytes v2 32.i256;
        v5.i256 = extract_value v7 0.i256;
        return v5;
}
"

def allocPost : String := "
func inline(always) private %alloc__g1d2b() -> i256 {
    block0:
        v8.*@layout_0 = alloca @layout_0;
        v6.i256 = call %alloc_uninit__g1d2b;
        v10.*i256 = gep v8 0.i64 0.i64;
        mstore v10 v6 i256;
        v11.*i256 = gep v8 0.i64 0.i64;
        v12.i256 = mload v11 i256;
        call %zero_bytes v12 32.i256;
        v13.*i256 = gep v8 0.i64 0.i64;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts l0 allocPre allocPost

/-! ## Several fields and extracts -/

def t3 : List String := ["type @t3 = {i256, i256, i256};"]

def threePre : String := "
func private %f(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v3.@t3 = agg.make @t3 v0 v1 v2;
        v4.i256 = extract_value v3 2.i256;
        v5.i256 = extract_value v3 0.i256;
        v6.i256 = add v4 v5;
        return v6;
}
"

def threePost : String := "
func private %f(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v10.*@t3 = alloca @t3;
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v0 i256;
        v12.*i256 = gep v10 0.i64 1.i64;
        mstore v12 v1 i256;
        v13.*i256 = gep v10 0.i64 2.i64;
        mstore v13 v2 i256;
        v14.*i256 = gep v10 0.i64 2.i64;
        v15.i256 = mload v14 i256;
        v16.*i256 = gep v10 0.i64 0.i64;
        v17.i256 = mload v16 i256;
        v6.i256 = add v15 v17;
        return v6;
}
"

#guard accepts t3 threePre threePost

/-! ## An `agg.make` used only by an aggregate `mstore`: no slot -/

def p2 : List String := ["type @p = {i256, i256};"]

def virtPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.*@p = alloca @p;
        v3.@p = agg.make @p v0 v1;
        mstore v2 v3 @p;
        v4.i256 = ptr_to_int v2 i256;
        return v4;
}
"

def virtPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.*@p = alloca @p;
        v5.*i256 = gep v2 0.i64 0.i64;
        mstore v5 v0 i256;
        v6.*i256 = gep v2 0.i64 1.i64;
        mstore v6 v1 i256;
        v4.i256 = ptr_to_int v2 i256;
        return v4;
}
"

#guard accepts p2 virtPre virtPost

/-! ## Used by both: a slot, and the `mstore` through the `agg.make`'s operands; the function's own
`alloca` follows the slot's -/

def bothPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.*@p = alloca @p;
        v3.@p = agg.make @p v0 v1;
        v6.i256 = extract_value v3 1.i256;
        mstore v2 v3 @p;
        return v6;
}
"

def bothPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v10.*@p = alloca @p;
        v2.*@p = alloca @p;
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v0 i256;
        v12.*i256 = gep v10 0.i64 1.i64;
        mstore v12 v1 i256;
        v13.*i256 = gep v10 0.i64 1.i64;
        v14.i256 = mload v13 i256;
        v15.*i256 = gep v2 0.i64 0.i64;
        mstore v15 v0 i256;
        v16.*i256 = gep v2 0.i64 1.i64;
        mstore v16 v1 i256;
        return v14;
}
"

#guard accepts p2 bothPre bothPost

/-! ## An array type, a pointer-typed field, an `agg.make` in a loop -/

def arrPre : String := "
func private %f(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v3.[i256; 3] = agg.make [i256; 3] v0 v1 v2;
        v4.i256 = extract_value v3 1.i256;
        return v4;
}
"

def arrPost : String := "
func private %f(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v10.*[i256; 3] = alloca [i256; 3];
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v0 i256;
        v12.*i256 = gep v10 0.i64 1.i64;
        mstore v12 v1 i256;
        v13.*i256 = gep v10 0.i64 2.i64;
        mstore v13 v2 i256;
        v14.*i256 = gep v10 0.i64 1.i64;
        v15.i256 = mload v14 i256;
        return v15;
}
"

#guard accepts [] arrPre arrPost

def pq : List String := ["type @pq = {*i256, i256};"]

def ptrPre : String := "
func private %f(v0.*i256, v1.i256) -> i256 {
    block0:
        v2.@pq = agg.make @pq v0 v1;
        v3.*i256 = extract_value v2 0.i256;
        v4.i256 = ptr_to_int v3 i256;
        return v4;
}
"

def ptrPost : String := "
func private %f(v0.*i256, v1.i256) -> i256 {
    block0:
        v10.*@pq = alloca @pq;
        v11.**i256 = gep v10 0.i64 0.i64;
        mstore v11 v0 *i256;
        v12.*i256 = gep v10 0.i64 1.i64;
        mstore v12 v1 i256;
        v13.**i256 = gep v10 0.i64 0.i64;
        v14.*i256 = mload v13 *i256;
        v4.i256 = ptr_to_int v14 i256;
        return v4;
}
"

#guard accepts pq ptrPre ptrPost

def lp : List String := ["type @l = {i256};"]

def loopPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v5 block2);
        v2.@l = agg.make @l v1;
        v3.i256 = extract_value v2 0.i256;
        v4.i1 = lt v3 10.i256;
        br v4 block2 block3;

    block2:
        v5.i256 = add v3 1.i256;
        jump block1;

    block3:
        return v3;
}
"

def loopPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*@l = alloca @l;
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v5 block2);
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v1 i256;
        v12.*i256 = gep v10 0.i64 0.i64;
        v13.i256 = mload v12 i256;
        v4.i1 = lt v13 10.i256;
        br v4 block2 block3;

    block2:
        v5.i256 = add v13 1.i256;
        jump block1;

    block3:
        return v13;
}
"

#guard accepts lp loopPre loopPost

/-! ## A function with no aggregate: accepted unchanged -/

def plainFn : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}
"

#guard accepts [] plainFn plainFn

/-! ## Rejected mutants, each for its own reason -/

def replaceOnce (s a b : String) : String :=
  match s.splitOn a with
  | [x, y] => x ++ b ++ y
  | _ => panic! s!"{a} is not in the text exactly once"

-- a wrong field index in a load
#guard rejects "an extract_value window differs" t3 threePre
  (replaceOnce threePost "v14.*i256 = gep v10 0.i64 2.i64;" "v14.*i256 = gep v10 0.i64 1.i64;")
-- a wrong leaf type in a store
#guard rejects "the stores of an agg.make differ" t3 threePre
  (replaceOnce threePost "v13.*i256 = gep v10 0.i64 2.i64;\n        mstore v13 v2 i256;"
    "v13.*i64 = gep v10 0.i64 2.i64;\n        mstore v13 v2 i64;")
-- a store window missing a field
#guard rejects "the stores of an agg.make differ" t3 threePre
  (replaceOnce threePost "v12.*i256 = gep v10 0.i64 1.i64;\n        mstore v12 v1 i256;\n" "")
-- the fields stored out of order
#guard rejects "the stores of an agg.make differ" t3 threePre
  (replaceOnce (replaceOnce threePost "mstore v11 v0 i256;" "mstore v11 v1 i256;")
    "mstore v12 v1 i256;" "mstore v12 v0 i256;")
-- an `extract_value` renamed to the wrong load: a use reads the other
#guard rejects "a statement differs" t3 threePre
  (replaceOnce threePost "v6.i256 = add v15 v17;" "v6.i256 = add v15 v15;")
-- an unrelated statement changed
#guard rejects "a statement differs" t3 threePre
  (replaceOnce threePost "v6.i256 = add v15 v17;" "v6.i256 = sub v15 v17;")
-- the terminator changed
#guard rejects "terminator differs" t3 threePre
  (replaceOnce threePost "return v6;" "return v15;")
-- the stores into the slot of another aggregate; the load from a slot that was not stored
def twoPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.@l = agg.make @l v0;
        v3.@l = agg.make @l v1;
        v4.i256 = extract_value v2 0.i256;
        v5.i256 = extract_value v3 0.i256;
        v6.i256 = add v4 v5;
        return v6;
}
"

def twoPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v10.*@l = alloca @l;
        v11.*@l = alloca @l;
        v12.*i256 = gep v10 0.i64 0.i64;
        mstore v12 v0 i256;
        v13.*i256 = gep v11 0.i64 0.i64;
        mstore v13 v1 i256;
        v14.*i256 = gep v10 0.i64 0.i64;
        v15.i256 = mload v14 i256;
        v16.*i256 = gep v11 0.i64 0.i64;
        v17.i256 = mload v16 i256;
        v6.i256 = add v15 v17;
        return v6;
}
"

#guard accepts lp twoPre twoPost
-- two `agg.make` results share a slot
#guard rejects "two agg.make results share a slot" lp twoPre
  (replaceOnce (replaceOnce twoPost "v13.*i256 = gep v11 0.i64 0.i64;" "v13.*i256 = gep v10 0.i64 0.i64;")
    "v16.*i256 = gep v11 0.i64 0.i64;" "v16.*i256 = gep v10 0.i64 0.i64;")
-- a load from the slot of another aggregate
#guard rejects "an extract_value window differs" lp twoPre
  (replaceOnce twoPost "v16.*i256 = gep v11 0.i64 0.i64;" "v16.*i256 = gep v10 0.i64 0.i64;")
-- a slot passed to a call, stored as a value, returned
#guard rejects "a statement differs" lp twoPre
  (replaceOnce twoPost "v6.i256 = add v15 v17;" "call %g v10;\n        v6.i256 = add v15 v17;")
#guard rejects "terminator differs" lp twoPre (replaceOnce twoPost "return v6;" "return v10;")
#guard rejects "a statement differs" lp twoPre
  (replaceOnce twoPost "v6.i256 = add v15 v17;" "mstore v10 v11 *@l;\n        v6.i256 = add v15 v17;")
-- the `mstore` to the wrong destination: another `alloca` of the same type, or a slot
def dstPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.*@p = alloca @p;
        v7.*@p = alloca @p;
        v3.@p = agg.make @p v0 v1;
        mstore v2 v3 @p;
        v4.i256 = ptr_to_int v2 i256;
        return v4;
}
"

def dstPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.*@p = alloca @p;
        v7.*@p = alloca @p;
        v5.*i256 = gep v2 0.i64 0.i64;
        mstore v5 v0 i256;
        v6.*i256 = gep v2 0.i64 1.i64;
        mstore v6 v1 i256;
        v4.i256 = ptr_to_int v2 i256;
        return v4;
}
"

#guard accepts p2 dstPre dstPost
#guard rejects "the stores of an mstore differ" p2 dstPre
  (replaceOnce dstPost "v5.*i256 = gep v2 0.i64 0.i64;" "v5.*i256 = gep v7 0.i64 0.i64;")
#guard rejects "the stores of an mstore differ" p2 dstPre
  (replaceOnce dstPost "v6.*i256 = gep v2 0.i64 1.i64;" "v6.*i256 = gep v7 0.i64 1.i64;")
-- an `alloca` where the stores of an `mstore` should be
#guard rejects "the stores of an mstore differ" p2 virtPre
  (replaceOnce virtPost "v5.*i256 = gep v2 0.i64 0.i64;" "v9.*@p = alloca @p;\n        v5.*i256 = gep v2 0.i64 0.i64;")
-- a slot that is not at the top of the entry block (no slot, so no window: the extract's result is
-- not renamed in the terminator)
#guard rejects "terminator differs" l3 inputPre
  (replaceOnce inputPost "v5.*@layout_3 = alloca @layout_3;\n        v3.i256 = call %impl_CallData__new;"
    "v3.i256 = call %impl_CallData__new;\n        v5.*@layout_3 = alloca @layout_3;")
-- a new id that is the input's
#guard rejects "a new id is in the input" l3 inputPre (inputPost.replace "v7" "v3")

/-! ## What the tier does not cover -/

-- an `agg.make` id passed to a call: the output would name a removed id
#guard rejects "a replaced id is named in the output" l3 "
func private %f(v0.i256) -> i256 {
    block0:
        v3.@layout_3 = agg.make @layout_3 v0;
        call %g v3;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        call %g v3;
        return v0;
}
"

def nestTypes : List String := ["type @in = {i256};", "type @out = {@in, i256};"]

-- a nested aggregate
#guard rejects "agg.make is not of the tier" nestTypes "
func private %f(v0.i256) -> i256 {
    block0:
        v1.@in = agg.make @in v0;
        v2.@out = agg.make @out v1 v0;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"
-- a `zero.T` field
#guard rejects "agg.make is not in the table" nestTypes "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@out = agg.make @out zero.@in v0;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"
-- an aggregate `mload`
#guard rejects "a statement differs" p2 "
func private %f(v0.*@p) -> i256 {
    block0:
        v1.@p = mload v0 @p;
        return 0.i256;
}
" "
func private %f(v0.*@p) -> i256 {
    block0:
        v1.@p = mload v0 @p;
        return 0.i256;
}
"
-- an aggregate-result `extract_value`
#guard rejects "an extract_value window differs" ["type @l = {i256};", "type @in = {i256};"] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.@l = agg.make @l v0;
        v2.@in = extract_value v1 0.i256;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*@l = alloca @l;
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v0 i256;
        v12.*@in = gep v10 0.i64 0.i64;
        v13.@in = mload v12 @in;
        return v0;
}
"
-- an aggregate phi
#guard rejects "an aggregate phi" l3 "
func private %f(v0.i256) -> i256 {
    block0:
        v1.@layout_3 = agg.make @layout_3 v0;
        jump block1;

    block1:
        v2.@layout_3 = phi (v1 block0);
        v3.i256 = extract_value v2 0.i256;
        return v3;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        jump block1;

    block1:
        v2.@layout_3 = phi (v1 block0);
        return v0;
}
"
-- an aggregate parameter
#guard rejects "an aggregate parameter" l3 "
func private %f(v0.@layout_3) -> i256 {
    block0:
        return 0.i256;
}
" "
func private %f(v0.@layout_3) -> i256 {
    block0:
        return 0.i256;
}
"
-- the function's name, parameters
#guard rejects "function name" l3 inputPre (inputPost.replace "%input" "%other")
#guard rejects "parameters differ" l3 sizePre (sizePost.replace "(v16.i256)" "(v17.i256)")

/-! ## Real pairs of corpus v16: every function the legalization changed -/

def fixture (n : String) : String := s!"Fe/Sonatina/Stage3/Steps/S13Tests/{n}.O0.sidecar.json"

/-- A sidecar fixture's changed functions, with each section's struct types. -/
def changedOf (n : String) : IO (List (List (String × List Ty) × RawPair)) := do
  match pairsOfSidecar (← IO.FS.readFile (fixture n)) with
  | .error e => throw (IO.userError s!"{n}: {e}")
  | .ok secs => return secs.flatMap fun s => s.pairs.map (s.structs, ·)

#eval show IO Unit from do
  for (n, cnt) in [("FeConstant", 17), ("FeScalarStore", 23)] do
    let all ← changedOf n
    unless all.length == cnt do throw (IO.userError s!"{n}: {all.length} changed functions, not {cnt}")
    for (st, p) in all do
      match whyRaw st p with
      | none => pure ()
      | some w => throw (IO.userError s!"{n} {p.name}: {w}")

/-! ## Sections and objects -/

/-- A section of the module with these types and functions (the entry is the first function). -/
def secOf (types : List String) (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "".intercalate fns) with
  | .ok m => ⟨m, (m.funcs.head?.map (·.name)).getD "", []⟩
  | .error e => panic! e

def pre1 : HFunc := (readFn l3 inputPre).2
def pre2 : HFunc := (readFn l3 sizePre).2

-- the section after the pass holds the legalized functions: checked against the ones before
#guard secCheckUpdate (secOf l3 [inputPost, sizePost]) [pre1, pre2]
#guard secCheckUpdate (secOf l3 [inputPost, sizePost]) [pre1]
#guard secCheckUpdate (secOf l3 [inputPost, sizePost]) []
-- a function the pass did not change is the section's own
#guard secCheckUpdate (secOf l3 [inputPre, sizePost]) [pre1, pre2]
-- a function the section does not have, a function of the section that is not a legalization of it
#guard !secCheckUpdate (secOf l3 [sizePost]) [pre1]
#guard !secCheckUpdate (secOf l3 [inputPost.replace "v9" "v7", sizePost]) [pre1]
#guard !secCheckUpdate (secOf l3 [inputPost, sizePost.replace "return v15;" "return v14;"]) [pre1, pre2]
-- the struct types are the section's: without them the aggregate has no fields
#guard !secCheckUpdate (secOf [] [inputPost, sizePost]) [pre1, pre2]
def objOf (S : HSection) : H.Object := ⟨S, S⟩
#guard checkUpdate (objOf (secOf l3 [inputPost, sizePost])) [pre1, pre2] [pre1, pre2]
#guard checkUpdate (objOf (secOf l3 [inputPost, sizePost])) [] []
#guard !checkUpdate (objOf (secOf l3 [inputPost, sizePost.replace "return v15;" "return v14;"])) [pre1, pre2] [pre2]

/-! ## The kernel decides a real pair: FeConstant's `alloc__g1d2b` (review 53, example 2) -/

def kPre : HFunc :=
  ⟨"alloc__g1d2b", [], [.int 256],
    [⟨0, [],
      [⟨[(6, .int 256)], .base (.call "alloc_uninit__g1d2b" [])⟩,
       ⟨[(7, .struct "layout_0")], .aggMake (.struct "layout_0") [.op (.var 6)]⟩,
       ⟨[(2, .int 256)], .extractConst (.var 7) 0⟩,
       ⟨[], .base (.call "zero_bytes" [.var 2, .imm 256 32])⟩,
       ⟨[(5, .int 256)], .extractConst (.var 7) 0⟩],
      .base (.ret [.var 5])⟩]⟩

def kPost : HFunc :=
  ⟨"alloc__g1d2b", [], [.int 256],
    [⟨0, [],
      [⟨[(8, .ptr (.struct "layout_0"))], .base (.alloca (.struct "layout_0"))⟩,
       ⟨[(6, .int 256)], .base (.call "alloc_uninit__g1d2b" [])⟩,
       ⟨[(10, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[], .base (.mstore (.var 10) (.var 6) (.int 256))⟩,
       ⟨[(11, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[(12, .int 256)], .base (.mload (.var 11) (.int 256))⟩,
       ⟨[], .base (.call "zero_bytes" [.var 12, .imm 256 32])⟩,
       ⟨[(13, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[(14, .int 256)], .base (.mload (.var 13) (.int 256))⟩],
      .base (.ret [.var 14])⟩]⟩

example : checkFunc [("layout_0", [.int 256])] kPre kPost = true := by decide +kernel

/-- The struct table gives the type another field: the `agg.make` has the wrong number of operands. -/
example : checkFunc [("layout_0", [.int 256, .int 256])] kPre
    { kPost with blocks := [⟨0, [],
      [⟨[(8, .ptr (.struct "layout_0"))], .base (.alloca (.struct "layout_0"))⟩,
       ⟨[(6, .int 256)], .base (.call "alloc_uninit__g1d2b" [])⟩,
       ⟨[(10, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[], .base (.mstore (.var 10) (.var 6) (.int 256))⟩,
       ⟨[(11, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[(12, .int 256)], .base (.mload (.var 11) (.int 256))⟩,
       ⟨[], .base (.call "zero_bytes" [.var 12, .imm 256 32])⟩,
       ⟨[(13, .ptr (.int 256))], .gep (.ptr (.struct "layout_0")) (.var 8) [.imm 64 0, .imm 64 0]⟩,
       ⟨[(14, .int 256)], .base (.mload (.var 13) (.int 256))⟩],
      .base (.ret [.var 14])⟩] } = false := by decide +kernel

/-! ## A pair the checker accepts that is not a refinement on every pair of related states

An aggregate `mstore` through a pointer `x = ptr d o` writes all its cells at `o` after one range
check `o + n ≤ size`; the output's `gep dst 0 j` adds `32 j` to the offset modulo `2 ^ 256`.  If the
block's `size` field is `2 ^ 256` or more (no block a run allocates is: `AddrOk`), the offset
`o = 2 ^ 256 - 32` passes the check and the second field's `gep` wraps to offset 0, so the
output writes the first 32 bytes of the block where the input writes past the end of its bytes.
The relation `StRelW` (like `StRel`) says nothing about block sizes, so `FuncSim` at `Rel.injW`
would have to hold of this pair at this state: it does not.  Run on `H.stepInst` itself. -/

/-- The function `bigRun` runs: the destination is a parameter, so the checker accepts the pair
    (`#guard`), and `storeStmts` below are its output's windows (ids 20 and 21). -/
def paramPre : String := "
func private %f(v0.i256, v1.i256, v9.*@p) -> i256 {
    block0:
        v3.@p = agg.make @p v0 v1;
        mstore v9 v3 @p;
        return 0.i256;
}
"

def paramPost : String := "
func private %f(v0.i256, v1.i256, v9.*@p) -> i256 {
    block0:
        v20.*i256 = gep v9 0.i64 0.i64;
        mstore v20 v0 i256;
        v21.*i256 = gep v9 0.i64 1.i64;
        mstore v21 v1 i256;
        return 0.i256;
}
"

#guard accepts p2 paramPre paramPost

open Ethereum Fe Fe.EVM

/-- The state: one block of `2 ^ 256 + 64` bytes (its `bytes` array has 64 cells). -/
def bigSt : H.State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    blocks := #[⟨2 ^ 256 + 64, Array.replicate 64 (.byte 0), 1, .malloc⟩] }

def bigEnv : HEnv :=
  ((({} : HEnv).insert 0 (.int 256 5)).insert 1 (.int 256 6)).insert 9 (.ptr 0 (2 ^ 256 - 32))

/-- Run statements of the window one after the other with `stepInst`. -/
def runStmts (c : H.Ctx) (I : ExecutionEnv) : HEnv → H.State → List HStmt → Option (HEnv × H.State)
  | env, st, [] => some (env, st)
  | env, st, s :: rest =>
    match H.stepInst c I env st s.inst with
    | .ok vs st₁ =>
      match H.bindVals c.structs env s.dsts vs with
      | some env₁ => runStmts c I env₁ st₁ rest
      | none => none
    | _ => none

/-- The two blocks' bytes after the input's `mstore v9 v3 @p` and after the output's windows. -/
def bigRun : Option (List MByte × List MByte) :=
  let I : ExecutionEnv := default
  let c : H.Ctx := ⟨fun _ => none, [("p", [.int 256, .int 256])]⟩
  let T := Ty.struct "p"
  let win := storeStmts T (.var 9) 0 20 (.int 256) (.var 0) ++ storeStmts T (.var 9) 1 21 (.int 256) (.var 1)
  match H.stepInst c I (bigEnv.insert 3 (.agg [.int 256 5, .int 256 6])) bigSt
      (.base (.mstore (.var 9) (.var 3) T)), runStmts c I bigEnv bigSt win with
  | .ok _ st₁, some (_, st₂) =>
    some ((st₁.blocks[0]?.map (·.bytes.toList)).getD [], (st₂.blocks[0]?.map (·.bytes.toList)).getD [])
  | _, _ => none

-- (`State.write` sets array cells with `set!`, which the interpreter would panic on, past the
-- end of `bytes`: the kernel evaluates it)
example : (match bigRun with | some (a, b) => a != b | none => false) = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.MemLeg.Tests
