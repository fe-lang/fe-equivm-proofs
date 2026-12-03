import Fe.Sonatina.Stage3.Steps.MemLegRead
import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Stage3.Steps.MemLegTunnel

/-!
# Tests of the memory legalization checker (`s3/memleg`)

`MemLeg.checkFunc` (tier 2a) on hand-written pairs in the IR text syntax (read by the handover reader) and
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

/-- The check of a changed function's texts (`MemLeg.RawPair`): `none` if accepted, else the reason. -/
def whyRaw (structs : List (String × List Ty)) (p : MemLeg.RawPair) : Option String :=
  match MemLeg.readFunc p.before, MemLeg.readFunc p.after with
  | .ok f, .ok f' => whyFunc structs f f'
  | .error e, _ => some s!"the input is not read: {e}"
  | _, .error e => some s!"the output is not read: {e}"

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
#guard rejects "two aggregates share a slot" lp twoPre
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

-- a nested aggregate: both `agg.make`s unused, so no slot (tier 1b rejected it)
#guard accepts nestTypes "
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
-- a `zero.T` field of a type with a runtime leaf, unused
#guard accepts nestTypes "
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
-- an aggregate `mload` with no loads of its own (tier 2b: its demanded leaves are none, and the
-- output keeps the `mload`)
#guard rejects "statements differ" p2 "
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
-- an aggregate-result `extract_value` whose field is a scalar, the output `mload`s the aggregate:
-- no slot for the result
#guard rejects "extract_value of an aggregate that is not in a slot" ["type @l = {i256};", "type @in = {i256};"] "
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
-- an aggregate phi the output keeps (and no slot)
#guard rejects "an aggregate phi has no slot" l3 "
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
def changedOf (n : String) : IO (List (List (String × List Ty) × MemLeg.RawPair)) := do
  match MemLeg.pairsOfSidecar (← IO.FS.readFile (fixture n)) with
  | .error e => throw (IO.userError s!"{n}: {e}")
  | .ok secs => return secs.flatMap fun s => s.pairs.map (s.structs, ·)

#eval show IO Unit from do
  for (n, cnt) in [("FeConstant", 17), ("FeScalarStore", 23), ("FeERC20", 75), ("Aborter", 2)] do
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

/-- The same pair as the function of a section: the kernel decides `secCheckUpdate` too. -/
example : secCheckUpdate ⟨⟨[("layout_0", [.int 256])], [kPost], none, []⟩, "alloc__g1d2b", []⟩
    [kPre] = true := by decide +kernel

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

/-! ## Pairs near the end of the address space

An aggregate `mstore` through a pointer `x = ptr d o` writes all its cells at `o` after one range
check `o + n ≤ size ∧ o + n < 2 ^ 256`; the output's `gep dst 0 j` adds `32 j` to the offset modulo
`2 ^ 256`.  The second conjunct (`State.range_no_wrap`) is what keeps the output's offsets from
wrapping.  With a block of `2 ^ 256 + 64` bytes (no block a run allocates is: `AddrOk`) and the
pointer `2 ^ 256 - 32`, the input's `mstore` used to pass the check and write past the end of the
block's bytes while the output wrapped to offset 0; it is now `ub` at that state, which excuses
the output. -/

/-- The function the state below is for: the destination is a parameter, so the checker accepts
    the pair. -/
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

/-- The input's `mstore v9 v3 @p` at that state is `ub`. -/
def bigIsUb : Bool :=
  let I : ExecutionEnv := default
  let c : H.Ctx := ⟨fun _ => none, [("p", [.int 256, .int 256])], []⟩
  match H.stepInst c I (bigEnv.insert 3 (.agg [.int 256 5, .int 256 6])) bigSt
      (.base (.mstore (.var 9) (.var 3) (.struct "p"))) with
  | .ub => true
  | _ => false

-- (the kernel evaluates it: `bigSt`'s block is larger than the interpreter's arrays)
example : bigIsUb = true := by decide +kernel


/-! ## Tier 2a: nested aggregates, aggregate-result `extract_value`, `zero.T` of an empty type

Four real pairs of corpus v16 (`s3/memleg2a`, review 58 §1, examples 1, 2, 5 and 6), accepted: a nested
`agg.make` whose inner `agg.make` is virtual (`len__g9e2d`), an `extract_value` of an aggregate type
from a slot copied into a slot of its own, then a scalar extract of that (`decode_from_prechecked_head`),
an `mstore` of an `agg.make` whose fields are aggregates extracted from a slotted one, copied leaf by
leaf (`impl_trait_Pair__encode`), and a `zero.T` field of an empty struct (`has`), whose following
field is at the leaf offset `0`, not `32`.  Then mutants, each rejected for its reason. -/
def ex1Types : List String := ["type @layout_1 = {i256};", "type @layout_3 = {@layout_1, i256, i256};"]
def ex1Pre : String := "
func private %len__g9e2d(v4.i256, v5.i256, v6.i256) -> i256 {
    block0:
        v7.@layout_1 = agg.make @layout_1 v4;
        v8.@layout_3 = agg.make @layout_3 v7 v5 v6;
        v3.i256 = extract_value v8 2.i256;
        return v3;
}
"
def ex1Post : String := "
func private %len__g9e2d(v4.i256, v5.i256, v6.i256) -> i256 {
    block0:
        v12.*@layout_3 = alloca @layout_3;
        v13.*i256 = gep v12 0.i64 0.i64 0.i64;
        mstore v13 v4 i256;
        v15.*i256 = gep v12 0.i64 1.i64;
        mstore v15 v5 i256;
        v17.*i256 = gep v12 0.i64 2.i64;
        mstore v17 v6 i256;
        v18.*i256 = gep v12 0.i64 2.i64;
        v19.i256 = mload v18 i256;
        return v19;
}
"
#guard accepts ex1Types ex1Pre ex1Post
def ex2Types : List String := ["type @layout_2 = {i256};", "type @layout_8 = {@layout_2};"]
def ex2Pre : String := "
func inline(always) private %decode_from_prechecked_head__g89ff(v6.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v11.i256 = call %impl_trait_SupportsInterface__decode_from__g8f43 v6 v1;
        v12.@layout_2 = agg.make @layout_2 v11;
        v13.@layout_8 = agg.make @layout_8 v12;
        v9.@layout_2 = extract_value v13 0.i256;
        v10.i256 = extract_value v9 0.i256;
        return v10;
}
"
def ex2Post : String := "
func inline(always) private %decode_from_prechecked_head__g89ff(v6.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v19.*@layout_2 = alloca @layout_2;
        v17.*@layout_8 = alloca @layout_8;
        v11.i256 = call %impl_trait_SupportsInterface__decode_from__g8f43 v6 v1;
        v18.*i256 = gep v17 0.i64 0.i64 0.i64;
        mstore v18 v11 i256;
        v20.*i256 = gep v17 0.i64 0.i64 0.i64;
        v21.i256 = mload v20 i256;
        v22.*i256 = gep v19 0.i64 0.i64;
        mstore v22 v21 i256;
        v23.*i256 = gep v19 0.i64 0.i64;
        v24.i256 = mload v23 i256;
        return v24;
}
"
#guard accepts ex2Types ex2Pre ex2Post
def ex5Types : List String := ["type @layout_0 = {i256};", "type @layout_1 = {@layout_0, @layout_0};"]
def ex5Pre : String := "
func private %impl_trait_Pair__encode(v11.i256, v12.i256, v16.i256, v17.i256) {
    block0:
        v13.@layout_0 = agg.make @layout_0 v11;
        v14.@layout_0 = agg.make @layout_0 v12;
        v15.@layout_1 = agg.make @layout_1 v13 v14;
        v2.*@layout_1 = alloca @layout_1;
        v5.@layout_0 = extract_value v15 0.i256;
        v7.@layout_0 = extract_value v15 1.i256;
        v8.@layout_1 = agg.make @layout_1 v5 v7;
        mstore v2 v8 @layout_1;
        call %encode__g9d51 v2 v16 v17;
        return;
}
"
def ex5Post : String := "
func private %impl_trait_Pair__encode(v11.i256, v12.i256, v16.i256, v17.i256) {
    block0:
        v32.*@layout_0 = alloca @layout_0;
        v28.*@layout_0 = alloca @layout_0;
        v24.*@layout_1 = alloca @layout_1;
        v25.*i256 = gep v24 0.i64 0.i64 0.i64;
        mstore v25 v11 i256;
        v27.*i256 = gep v24 0.i64 1.i64 0.i64;
        mstore v27 v12 i256;
        v2.*@layout_1 = alloca @layout_1;
        v29.*i256 = gep v24 0.i64 0.i64 0.i64;
        v30.i256 = mload v29 i256;
        v31.*i256 = gep v28 0.i64 0.i64;
        mstore v31 v30 i256;
        v33.*i256 = gep v24 0.i64 1.i64 0.i64;
        v34.i256 = mload v33 i256;
        v35.*i256 = gep v32 0.i64 0.i64;
        mstore v35 v34 i256;
        v43.*i256 = gep v28 0.i64 0.i64;
        v44.i256 = mload v43 i256;
        v45.*i256 = gep v2 0.i64 0.i64 0.i64;
        mstore v45 v44 i256;
        v46.*i256 = gep v32 0.i64 0.i64;
        v47.i256 = mload v46 i256;
        v48.*i256 = gep v2 0.i64 1.i64 0.i64;
        mstore v48 v47 i256;
        call %encode__g9d51 v2 v16 v17;
        return;
}
"
#guard accepts ex5Types ex5Pre ex5Post
def ex6Types : List String := ["type @layout_9 = {};", "type @layout_11 = {@layout_9, i256};"]
def ex6Pre : String := "
func inline(always) private %has(v8.i256, v1.i256) -> i1 {
    block0:
        v10.@layout_11 = agg.make @layout_11 zero.@layout_9 v8;
        v5.i256 = extract_value v10 1.i256;
        v7.i1 = call %range_has v1 0.i256 v5;
        return v7;
}
"
def ex6Post : String := "
func inline(always) private %has(v8.i256, v1.i256) -> i1 {
    block0:
        v11.*@layout_11 = alloca @layout_11;
        v14.*i256 = gep v11 0.i64 1.i64;
        mstore v14 v8 i256;
        v15.*i256 = gep v11 0.i64 1.i64;
        v16.i256 = mload v15 i256;
        v7.i1 = call %range_has v1 0.i256 v16;
        return v7;
}
"
#guard accepts ex6Types ex6Pre ex6Post

/-! The mutants of the `mstore` pair (`ex5`): the first of the two copies of `v7` is dropped, the
copy comes from the wrong path of the parent, from a slot of another type or into the slot of the
other aggregate. -/

-- a leaf store dropped (the second field of the `agg.make`)
#guard rejects "the stores of an agg.make differ" ex5Types ex5Pre
  (replaceOnce ex5Post "        v27.*i256 = gep v24 0.i64 1.i64 0.i64;\n        mstore v27 v12 i256;\n" "")
-- a copy from the wrong path of the parent
#guard rejects "an extract_value window differs" ex5Types ex5Pre
  (replaceOnce ex5Post "v33.*i256 = gep v24 0.i64 1.i64 0.i64;" "v33.*i256 = gep v24 0.i64 0.i64 0.i64;")
-- a copy into the slot of the other aggregate only: the `mstore`'s copies do not agree with it
#guard rejects "the stores of an mstore differ" ex5Types ex5Pre
  (replaceOnce ex5Post "v35.*i256 = gep v32 0.i64 0.i64;" "v35.*i256 = gep v28 0.i64 0.i64;")
-- both aggregates in one slot, the `mstore` reading both from it (two aggregates share a slot)
#guard rejects "two aggregates share a slot" ex5Types ex5Pre
  (replaceOnce (replaceOnce ex5Post "v35.*i256 = gep v32 0.i64 0.i64;" "v35.*i256 = gep v28 0.i64 0.i64;")
    "v46.*i256 = gep v32 0.i64 0.i64;" "v46.*i256 = gep v28 0.i64 0.i64;")
-- a copy into a slot of another type: the aggregate has no slot
#guard rejects "extract_value of an aggregate that is not in a slot" ex5Types ex5Pre
  (replaceOnce ex5Post "v35.*i256 = gep v32 0.i64 0.i64;" "v35.*i256 = gep v24 0.i64 0.i64;")
-- a copy that loads from the wrong slot (`v32` for `v28`) in the `mstore`
#guard rejects "the stores of an mstore differ" ex5Types ex5Pre
  (replaceOnce ex5Post "v43.*i256 = gep v28 0.i64 0.i64;" "v43.*i256 = gep v32 0.i64 0.i64;")
-- the stores of the `mstore` exchanged
#guard rejects "the stores of an mstore differ" ex5Types ex5Pre
  (replaceOnce (replaceOnce ex5Post "v45.*i256 = gep v2 0.i64 0.i64 0.i64;" "v45.*i256 = gep v2 0.i64 1.i64 0.i64;")
    "v48.*i256 = gep v2 0.i64 1.i64 0.i64;" "v48.*i256 = gep v2 0.i64 0.i64 0.i64;")

-- An inner aggregate (`v13`, virtual) that the output also names, as a call's argument in both.
#guard rejects "a replaced id is named in the output" ex5Types
  (replaceOnce ex5Pre "        call %encode__g9d51 v2 v16 v17;" "        call %g v13;\n        call %encode__g9d51 v2 v16 v17;")
  (replaceOnce ex5Post "        call %encode__g9d51 v2 v16 v17;" "        call %g v13;\n        call %encode__g9d51 v2 v16 v17;")

/-! The `zero.T` field and the empty struct (`ex6`), and a `zero.T` with a runtime leaf. -/

-- the stores' `gep` uses the field's own index, not the leaf's (the leaf is at offset 0)
#guard rejects "the stores of an agg.make differ" ex6Types ex6Pre
  (replaceOnce ex6Post "v14.*i256 = gep v11 0.i64 1.i64;" "v14.*i256 = gep v11 0.i64 0.i64;")
-- the empty field stored as a word
#guard rejects "the stores of an agg.make differ" ex6Types ex6Pre
  (replaceOnce ex6Post "v14.*i256 = gep v11 0.i64 1.i64;\n        mstore v14 v8 i256;"
    "v13.*i256 = gep v11 0.i64 0.i64;\n        mstore v13 0.i256 i256;\n        v14.*i256 = gep v11 0.i64 1.i64;\n        mstore v14 v8 i256;")
-- a `zero.T` with a runtime leaf: one `memzero` for it, in its slot
def zeroLeafPre : String := "
func private %f(v8.i256) -> i256 {
    block0:
        v10.@t = agg.make @t zero.@s v8;
        v5.i256 = extract_value v10 1.i256;
        return v5;
}
"

def zeroLeafPost : String := "
func private %f(v8.i256) -> i256 {
    block0:
        v11.*@t = alloca @t;
        v12.*i256 = gep v11 0.i64 0.i64 0.i64;
        memzero v12 32.i256;
        v14.*i256 = gep v11 0.i64 1.i64;
        mstore v14 v8 i256;
        v15.*i256 = gep v11 0.i64 1.i64;
        v16.i256 = mload v15 i256;
        return v16;
}
"

#guard accepts ["type @s = {i256};", "type @t = {@s, i256};"] zeroLeafPre zeroLeafPost
-- the zero field not written
#guard rejects "terminator differs" ["type @s = {i256};", "type @t = {@s, i256};"] zeroLeafPre
  (replaceOnce zeroLeafPost "v12.*i256 = gep v11 0.i64 0.i64 0.i64;\n        memzero v12 32.i256;\n" "")

/-! A nested `agg.make` stored through its leaves; an aggregate `mload`, which tier 2b has. -/

def nestStoreTypes : List String := ["type @in = {i256};", "type @out = {@in, i256};"]

def nestStorePre : String := "
func private %f(v0.i256, v9.*@out) -> i256 {
    block0:
        v1.@in = agg.make @in v0;
        v2.@out = agg.make @out v1 v0;
        mstore v9 v2 @out;
        return v0;
}
"

def nestStorePost : String := "
func private %f(v0.i256, v9.*@out) -> i256 {
    block0:
        v3.*i256 = gep v9 0.i64 0.i64 0.i64;
        mstore v3 v0 i256;
        v4.*i256 = gep v9 0.i64 1.i64;
        mstore v4 v0 i256;
        return v0;
}
"

#guard accepts nestStoreTypes nestStorePre nestStorePost
#guard rejects "the stores of an mstore differ" nestStoreTypes nestStorePre
  (replaceOnce nestStorePost "v4.*i256 = gep v9 0.i64 1.i64;" "v4.*i256 = gep v9 0.i64 0.i64 0.i64;")

-- tier 2b: the `mload` of the nested type, the extracts through the inner aggregate: nothing is
-- emitted for them, the scalar extract is the load of its leaf
def nestLoadPre : String := "
func private %f(v0.*@out) -> i256 {
    block0:
        v1.@out = mload v0 @out;
        v2.@in = extract_value v1 0.i256;
        v3.i256 = extract_value v2 0.i256;
        return v3;
}
"

def nestLoadPost : String := "
func private %f(v0.*@out) -> i256 {
    block0:
        v4.*i256 = gep v0 0.i64 0.i64 0.i64;
        v5.i256 = mload v4 i256;
        return v5;
}
"

#guard accepts nestStoreTypes nestLoadPre nestLoadPost
-- the load's id is an id of the input
#guard rejects "a new id is in the input" nestStoreTypes nestLoadPre
  (replaceOnce (replaceOnce nestLoadPost "v5.i256" "v3.i256") "return v5" "return v3")

/-! ## Tier 2b: aggregate `mload`s, the views read out of them (review 58's examples 3 and 4)

`Bn254Add`'s `is_infinity` (example 3): an `mload` of `@layout_4` of which only the four leaves of
the third field are demanded, read through an aggregate `extract_value` (a view) by four scalar
`extract_value`s, which are the loads: the output has the four loads at the `mload`, nothing for
the extracts.  `Signer`'s `__Signer_init` (example 4): the five leaves of an `mload` stored
directly into the destination. -/

def l4Types : List String :=
  ["type @layout_3 = {i256, i256, i256, i256};", "type @layout_4 = {@layout_3, @layout_3, @layout_3};"]

def ex3Pre : String := "
func private %is_infinity(v5.*@layout_4) -> i1 {
    block0:
        v6.@layout_4 = mload v5 @layout_4;
        v3.@layout_3 = extract_value v6 2.i256;
        v8.i256 = extract_value v3 0.i256;
        v10.i256 = extract_value v3 1.i256;
        v11.i256 = extract_value v3 2.i256;
        v13.i256 = extract_value v3 3.i256;
        v14.i1 = call %is_zero__g6ad3 v8 v10 v11 v13;
        return v14;
}
"

def ex3Post : String := "
func private %is_infinity(v5.*@layout_4) -> i1 {
    block0:
        v17.*i256 = gep v5 0.i64 2.i64 0.i64;
        v18.i256 = mload v17 i256;
        v20.*i256 = gep v5 0.i64 2.i64 1.i64;
        v21.i256 = mload v20 i256;
        v22.*i256 = gep v5 0.i64 2.i64 2.i64;
        v23.i256 = mload v22 i256;
        v25.*i256 = gep v5 0.i64 2.i64 3.i64;
        v26.i256 = mload v25 i256;
        v14.i1 = call %is_zero__g6ad3 v18 v21 v23 v26;
        return v14;
}
"

#guard accepts l4Types ex3Pre ex3Post
-- a demanded leaf (the third extract's) not loaded: its use has no load
#guard rejects "a leaf of a loaded aggregate is not loaded" l4Types ex3Pre
  (replaceOnce (replaceOnce ex3Post "v22.*i256 = gep v5 0.i64 2.i64 2.i64;\n        v23.i256 = mload v22 i256;\n" "") "v18 v21 v23 v26" "v18 v21 v21 v26")
-- the loads out of leaf order
#guard rejects "a leaf of a loaded aggregate is not loaded" l4Types ex3Pre
  (replaceOnce (replaceOnce (replaceOnce ex3Post "v17.*i256 = gep v5 0.i64 2.i64 0.i64;" "v17.*i256 = gep v5 0.i64 2.i64 1.i64;")
    "v20.*i256 = gep v5 0.i64 2.i64 1.i64;" "v20.*i256 = gep v5 0.i64 2.i64 0.i64;") "v18 v21 v23 v26" "v21 v18 v23 v26")
-- a scalar extract renamed to the wrong leaf's load
#guard rejects "a statement differs" l4Types ex3Pre
  (replaceOnce ex3Post "v18 v21 v23 v26" "v21 v18 v23 v26")
-- a load of a place that is no leaf of the aggregate
#guard rejects "a leaf of a loaded aggregate is not loaded" l4Types ex3Pre
  (replaceOnce ex3Post "v22.*i256 = gep v5 0.i64 2.i64 2.i64;" "v22.*i256 = gep v5 0.i64 1.i64 2.i64;")
-- the same snapshot load named twice
#guard rejects "a new id is defined twice" l4Types ex3Pre
  (replaceOnce (replaceOnce ex3Post "v21.i256 = mload v20 i256;" "v18.i256 = mload v20 i256;") "v18 v21 v23 v26" "v18 v18 v23 v26")

def l1Types : List String :=
  ["type @layout_0 = {i256};", "type @layout_1 = {i256, i256, i256, @layout_0, i256};"]

def ex4Pre : String := "
func private %__Signer_init(noalias v0.*@layout_1) {
    block0:
        v5.*@layout_1 = alloca @layout_1;
        call %new__gcd5c v5 7.i256 8.i256;
        v6.@layout_1 = mload v5 @layout_1;
        mstore v0 v6 @layout_1;
        return;
}
"

def ex4Post : String := "
func private %__Signer_init(noalias v0.*@layout_1) {
    block0:
        v5.*@layout_1 = alloca @layout_1;
        call %new__gcd5c v5 7.i256 8.i256;
        v8.*i256 = gep v5 0.i64 0.i64;
        v9.i256 = mload v8 i256;
        v11.*i256 = gep v5 0.i64 1.i64;
        v12.i256 = mload v11 i256;
        v14.*i256 = gep v5 0.i64 2.i64;
        v15.i256 = mload v14 i256;
        v17.*i256 = gep v5 0.i64 3.i64 0.i64;
        v18.i256 = mload v17 i256;
        v20.*i256 = gep v5 0.i64 4.i64;
        v21.i256 = mload v20 i256;
        v22.*i256 = gep v0 0.i64 0.i64;
        mstore v22 v9 i256;
        v23.*i256 = gep v0 0.i64 1.i64;
        mstore v23 v12 i256;
        v24.*i256 = gep v0 0.i64 2.i64;
        mstore v24 v15 i256;
        v25.*i256 = gep v0 0.i64 3.i64 0.i64;
        mstore v25 v18 i256;
        v26.*i256 = gep v0 0.i64 4.i64;
        mstore v26 v21 i256;
        return;
}
"

#guard accepts l1Types ex4Pre ex4Post
-- an `mstore` of a loaded aggregate storing a wrong leaf
#guard rejects "the stores of an mstore differ" l1Types ex4Pre
  (replaceOnce ex4Post "mstore v24 v15 i256;" "mstore v24 v12 i256;")
-- a store dropped
#guard rejects "the stores of an mstore differ" l1Types ex4Pre
  (replaceOnce ex4Post "v26.*i256 = gep v0 0.i64 4.i64;\n        mstore v26 v21 i256;\n" "")
-- a leaf of the loaded aggregate not loaded, though stored
#guard rejects "a leaf of a loaded aggregate is not loaded" l1Types ex4Pre
  (replaceOnce (replaceOnce ex4Post "v14.*i256 = gep v5 0.i64 2.i64;\n        v15.i256 = mload v14 i256;\n" "") "mstore v24 v15 i256;" "mstore v24 v12 i256;")

-- two extracts of one leaf share one load (the renaming is not injective), and a nested `agg.make`
-- of a view stored: the leaves of the load that are demanded are the loads
def pairTypes : List String := ["type @pair = {i256, i256};", "type @quad = {@pair, @pair};"]

def sharePre : String := "
func private %f(v0.*@pair, v1.*@quad) -> i256 {
    block0:
        v2.@pair = mload v0 @pair;
        v3.i256 = extract_value v2 0.i256;
        v4.i256 = extract_value v2 0.i256;
        v5.i256 = add v3 v4;
        v6.@quad = agg.make @quad v2 v2;
        mstore v1 v6 @quad;
        return v5;
}
"

def sharePost : String := "
func private %f(v0.*@pair, v1.*@quad) -> i256 {
    block0:
        v7.*i256 = gep v0 0.i64 0.i64;
        v8.i256 = mload v7 i256;
        v9.*i256 = gep v0 0.i64 1.i64;
        v10.i256 = mload v9 i256;
        v5.i256 = add v8 v8;
        v11.*i256 = gep v1 0.i64 0.i64 0.i64;
        mstore v11 v8 i256;
        v12.*i256 = gep v1 0.i64 0.i64 1.i64;
        mstore v12 v10 i256;
        v13.*i256 = gep v1 0.i64 1.i64 0.i64;
        mstore v13 v8 i256;
        v14.*i256 = gep v1 0.i64 1.i64 1.i64;
        mstore v14 v10 i256;
        return v5;
}
"

#guard accepts pairTypes sharePre sharePost
-- the first extract renamed to the load of leaf 1
#guard rejects "a statement differs" pairTypes sharePre
  (replaceOnce sharePost "add v8 v8" "add v10 v8")
-- a store after the loads' values changed: the second copy stores the first leaf twice
#guard rejects "the stores of an mstore differ" pairTypes sharePre
  (replaceOnce sharePost "mstore v14 v10 i256;" "mstore v14 v8 i256;")

-- the loads at the `mload`, not after the store between it and the extract
def lateLoadPre : String := "
func private %f(v0.*@pair, v1.*@pair) -> i256 {
    block0:
        v2.@pair = mload v0 @pair;
        mstore v1 7.i256 i256;
        v3.i256 = extract_value v2 0.i256;
        return v3;
}
"

def lateLoadPost : String := "
func private %f(v0.*@pair, v1.*@pair) -> i256 {
    block0:
        v4.*i256 = gep v0 0.i64 0.i64;
        v5.i256 = mload v4 i256;
        mstore v1 7.i256 i256;
        return v5;
}
"

#guard accepts pairTypes lateLoadPre lateLoadPost
#guard rejects "terminator differs" pairTypes lateLoadPre "
func private %f(v0.*@pair, v1.*@pair) -> i256 {
    block0:
        mstore v1 7.i256 i256;
        v4.*i256 = gep v0 0.i64 0.i64;
        v5.i256 = mload v4 i256;
        return v5;
}
"

-- a loaded aggregate given a slot, with only one of its two leaves loaded (a map `infer` does not make)
def slotLoadPre : String := "
func private %f(v0.*@pair) -> i256 {
    block0:
        v1.@pair = mload v0 @pair;
        v2.i256 = extract_value v1 0.i256;
        return v2;
}
"

def slotLoadPost : String := "
func private %f(v0.*@pair) -> i256 {
    block0:
        v9.*@pair = alloca @pair;
        v4.*i256 = gep v0 0.i64 0.i64;
        v5.i256 = mload v4 i256;
        return v5;
}
"

#guard
  let (s, f) := readFn pairTypes slotLoadPre
  whyWith s f (readFn pairTypes slotLoadPost).2
    ⟨[(9, .struct "pair")], [(1, 9)], [], [(1, [(0, 5)])], [(2, 5)]⟩ ==
    some "the slot of a loaded aggregate is not filled from all its loads"
-- the same map without the slot is the one `infer` makes
#guard
  let (s, f) := readFn pairTypes slotLoadPre
  whyWith s f (readFn pairTypes slotLoadPost).2
    ⟨[(9, .struct "pair")], [], [], [(1, [(0, 5)])], [(2, 5)]⟩ == none

/-! ## Tier 3: aggregate phis, `zero.T` with leaves, the slot of a loaded aggregate -/

def phiPre : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.@layout_3 = agg.make @layout_3 0.i256;
        jump block3;

    block2:
        v3.@layout_3 = agg.make @layout_3 v1;
        jump block3;

    block3:
        v4.@layout_3 = phi (v2 block1) (v3 block2);
        v5.i256 = extract_value v4 0.i256;
        return v5;
}
"

def phiPost : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        br v0 block1 block2;

    block1:
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 0.i256 i256;
        jump block3;

    block2:
        v12.*i256 = gep v10 0.i64 0.i64;
        mstore v12 v1 i256;
        jump block3;

    block3:
        v13.*i256 = gep v10 0.i64 0.i64;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts l3 phiPre phiPost
-- a copy missing in one predecessor
#guard rejects "the copies of an aggregate phi differ" l3 phiPre
  (replaceOnce phiPost "v11.*i256 = gep v10 0.i64 0.i64;\n        mstore v11 0.i256 i256;\n" "")
-- a wrong value copied
#guard rejects "the copies of an aggregate phi differ" l3 phiPre
  (replaceOnce phiPost "mstore v12 v1 i256;" "mstore v12 0.i256 i256;")
-- the copy after the terminator's operands changed: the terminator differs
#guard rejects "terminator differs" l3 phiPre (replaceOnce phiPost "br v0 block1 block2;" "br v0 block2 block1;")
-- the phi is kept by the output
#guard rejects "phis differ" l3 phiPre
  (replaceOnce phiPost "v13.*i256 = gep v10 0.i64 0.i64;" "v9.@layout_3 = phi (v10 block1);\n        v13.*i256 = gep v10 0.i64 0.i64;")
-- no copy in either predecessor: the phi's slot is not to be found
#guard rejects "an aggregate phi has no slot" l3 phiPre
  (replaceOnce (replaceOnce phiPost
    "v11.*i256 = gep v10 0.i64 0.i64;\n        mstore v11 0.i256 i256;\n" "")
    "v12.*i256 = gep v10 0.i64 0.i64;\n        mstore v12 v1 i256;\n" "")

-- an edge into the phi's block that is not a jump: the copy would run on a path that does not enter it
def critPre : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v9.@layout_3 = agg.make @layout_3 v1;
        br v0 block1 block3;

    block1:
        v2.@layout_3 = agg.make @layout_3 0.i256;
        jump block3;

    block3:
        v4.@layout_3 = phi (v2 block1) (v9 block0);
        v5.i256 = extract_value v4 0.i256;
        return v5;
}
"

def critPost : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        br v0 block1 block3;

    block1:
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 0.i256 i256;
        jump block3;

    block3:
        v13.*i256 = gep v10 0.i64 0.i64;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard rejects "an edge into an aggregate phi is not a jump" l3 critPre critPost

-- a loop: the back edge writes the phi's slot before the jump to the header
def phiLoopPre : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v2.@layout_3 = agg.make @layout_3 v1;
        jump block1;

    block1:
        v3.@layout_3 = phi (v2 block0) (v6 block2);
        v4.i256 = extract_value v3 0.i256;
        br v0 block2 block3;

    block2:
        v5.i256 = add v4 1.i256;
        v6.@layout_3 = agg.make @layout_3 v5;
        jump block1;

    block3:
        return v4;
}
"

def phiLoopPost : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v1 i256;
        jump block1;

    block1:
        v12.*i256 = gep v10 0.i64 0.i64;
        v13.i256 = mload v12 i256;
        br v0 block2 block3;

    block2:
        v5.i256 = add v13 1.i256;
        v14.*i256 = gep v10 0.i64 0.i64;
        mstore v14 v5 i256;
        jump block1;

    block3:
        return v13;
}
"

#guard accepts l3 phiLoopPre phiLoopPost
-- the back edge's copy stores the old value
#guard rejects "the copies of an aggregate phi differ" l3 phiLoopPre
  (replaceOnce phiLoopPost "mstore v14 v5 i256;" "mstore v14 v13 i256;")

-- a phi that takes itself on the back edge: the slot is copied onto itself
def selfPre : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v2.@layout_3 = agg.make @layout_3 v1;
        jump block1;

    block1:
        v3.@layout_3 = phi (v2 block0) (v3 block2);
        br v0 block2 block3;

    block2:
        jump block1;

    block3:
        v4.i256 = extract_value v3 0.i256;
        return v4;
}
"

def selfPost : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v1 i256;
        jump block1;

    block1:
        br v0 block2 block3;

    block2:
        v12.*i256 = gep v10 0.i64 0.i64;
        v13.i256 = mload v12 i256;
        v14.*i256 = gep v10 0.i64 0.i64;
        mstore v14 v13 i256;
        jump block1;

    block3:
        v15.*i256 = gep v10 0.i64 0.i64;
        v16.i256 = mload v15 i256;
        return v16;
}
"

#guard accepts l3 selfPre selfPost

-- two phis of a block that swap on the back edge: the second copy reads the slot the first wrote
def swapPre : String := "
func private %f(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        v3.@layout_3 = agg.make @layout_3 v1;
        v4.@layout_3 = agg.make @layout_3 v2;
        jump block1;

    block1:
        v5.@layout_3 = phi (v3 block0) (v6 block2);
        v6.@layout_3 = phi (v4 block0) (v5 block2);
        br v0 block2 block3;

    block2:
        jump block1;

    block3:
        v7.i256 = extract_value v5 0.i256;
        return v7;
}
"

def swapPost : String := "
func private %f(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        v10.*@layout_3 = alloca @layout_3;
        v11.*@layout_3 = alloca @layout_3;
        v12.*i256 = gep v10 0.i64 0.i64;
        mstore v12 v1 i256;
        v13.*i256 = gep v11 0.i64 0.i64;
        mstore v13 v2 i256;
        jump block1;

    block1:
        br v0 block2 block3;

    block2:
        v14.*i256 = gep v11 0.i64 0.i64;
        v15.i256 = mload v14 i256;
        v16.*i256 = gep v10 0.i64 0.i64;
        mstore v16 v15 i256;
        v17.*i256 = gep v10 0.i64 0.i64;
        v18.i256 = mload v17 i256;
        v19.*i256 = gep v11 0.i64 0.i64;
        mstore v19 v18 i256;
        jump block1;

    block3:
        v20.*i256 = gep v10 0.i64 0.i64;
        v21.i256 = mload v20 i256;
        return v21;
}
"

#guard rejects "a copy of an aggregate phi reads the slot of an earlier one" l3 swapPre swapPost

-- three phis of a block; on the back edge the first two take the third (the loop's own): the second
-- copy reads the slot the entry edge's copy wrote, which no earlier copy of this block did
def parPre : String := "
func private %f(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v4.@layout_3 = agg.make @layout_3 v1;
        v5.@layout_3 = agg.make @layout_3 v2;
        v6.@layout_3 = agg.make @layout_3 v3;
        jump block1;

    block1:
        v7.@layout_3 = phi (v4 block0) (v9 block2);
        v8.@layout_3 = phi (v5 block0) (v9 block2);
        v9.@layout_3 = phi (v6 block0) (v9 block2);
        br v0 block2 block3;

    block2:
        jump block1;

    block3:
        v10.i256 = extract_value v7 0.i256;
        return v10;
}
"

def parPost : String := "
func private %f(v0.i1, v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v20.*@layout_3 = alloca @layout_3;
        v21.*@layout_3 = alloca @layout_3;
        v22.*@layout_3 = alloca @layout_3;
        v23.*i256 = gep v20 0.i64 0.i64;
        mstore v23 v1 i256;
        v24.*i256 = gep v21 0.i64 0.i64;
        mstore v24 v2 i256;
        v25.*i256 = gep v22 0.i64 0.i64;
        mstore v25 v3 i256;
        jump block1;

    block1:
        br v0 block2 block3;

    block2:
        v26.*i256 = gep v22 0.i64 0.i64;
        v27.i256 = mload v26 i256;
        v28.*i256 = gep v20 0.i64 0.i64;
        mstore v28 v27 i256;
        v29.*i256 = gep v22 0.i64 0.i64;
        v30.i256 = mload v29 i256;
        v31.*i256 = gep v21 0.i64 0.i64;
        mstore v31 v30 i256;
        v32.*i256 = gep v22 0.i64 0.i64;
        v33.i256 = mload v32 i256;
        v34.*i256 = gep v22 0.i64 0.i64;
        mstore v34 v33 i256;
        jump block1;

    block3:
        v35.*i256 = gep v20 0.i64 0.i64;
        v36.i256 = mload v35 i256;
        return v36;
}
"

#guard accepts l3 parPre parPost

-- a `zero.T` field with a leaf: one `memzero` for it
def zeroTypes : List String := ["type @layout_0 = {i256};", "type @layout_1 = {i256, @layout_0};"]

def zeroPre : String := "
func private %h(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.@layout_1 = agg.make @layout_1 v1 zero.@layout_0;
        jump block3;

    block2:
        v3.@layout_1 = agg.make @layout_1 7.i256 zero.@layout_0;
        jump block3;

    block3:
        v4.@layout_1 = phi (v2 block1) (v3 block2);
        v5.i256 = extract_value v4 0.i256;
        return v5;
}
"

def zeroPost : String := "
func private %h(v0.i1, v1.i256) -> i256 {
    block0:
        v10.*@layout_1 = alloca @layout_1;
        br v0 block1 block2;

    block1:
        v11.*i256 = gep v10 0.i64 0.i64;
        mstore v11 v1 i256;
        v12.*i256 = gep v10 0.i64 1.i64 0.i64;
        memzero v12 32.i256;
        jump block3;

    block2:
        v13.*i256 = gep v10 0.i64 0.i64;
        mstore v13 7.i256 i256;
        v14.*i256 = gep v10 0.i64 1.i64 0.i64;
        memzero v14 32.i256;
        jump block3;

    block3:
        v15.*i256 = gep v10 0.i64 0.i64;
        v16.i256 = mload v15 i256;
        return v16;
}
"

#guard accepts zeroTypes zeroPre zeroPost
-- the `memzero` too long
#guard rejects "the copies of an aggregate phi differ" zeroTypes zeroPre
  (replaceOnce zeroPost "memzero v12 32.i256;" "memzero v12 64.i256;")
-- the `memzero` replaced by a store of a non-zero value
#guard rejects "the copies of an aggregate phi differ" zeroTypes zeroPre
  (replaceOnce zeroPost "memzero v14 32.i256;" "mstore v14 1.i256 i256;")

-- a loaded aggregate that a phi takes on a back edge has a slot: its loads are stored into it
def backPre : String := "
func private %f(v0.*@pair, v1.i1, v2.i256) -> i256 {
    block0:
        v3.@pair = agg.make @pair v2 v2;
        jump block1;

    block1:
        v4.@pair = phi (v3 block0) (v5 block2);
        br v1 block2 block3;

    block2:
        v5.@pair = mload v0 @pair;
        jump block1;

    block3:
        v6.i256 = extract_value v4 0.i256;
        return v6;
}
"

def backPost : String := "
func private %f(v0.*@pair, v1.i1, v2.i256) -> i256 {
    block0:
        v10.*@pair = alloca @pair;
        v11.*@pair = alloca @pair;
        v12.*i256 = gep v10 0.i64 0.i64;
        mstore v12 v2 i256;
        v13.*i256 = gep v10 0.i64 1.i64;
        mstore v13 v2 i256;
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        v14.*i256 = gep v0 0.i64 0.i64;
        v15.i256 = mload v14 i256;
        v16.*i256 = gep v0 0.i64 1.i64;
        v17.i256 = mload v16 i256;
        v18.*i256 = gep v11 0.i64 0.i64;
        mstore v18 v15 i256;
        v19.*i256 = gep v11 0.i64 1.i64;
        mstore v19 v17 i256;
        v20.*i256 = gep v11 0.i64 0.i64;
        v21.i256 = mload v20 i256;
        v22.*i256 = gep v10 0.i64 0.i64;
        mstore v22 v21 i256;
        v23.*i256 = gep v11 0.i64 1.i64;
        v24.i256 = mload v23 i256;
        v25.*i256 = gep v10 0.i64 1.i64;
        mstore v25 v24 i256;
        jump block1;

    block3:
        v26.*i256 = gep v10 0.i64 0.i64;
        v27.i256 = mload v26 i256;
        return v27;
}
"

#guard accepts pairTypes backPre backPost
-- the slot filled from the wrong load
#guard rejects "the slot of a loaded aggregate is not filled" pairTypes backPre
  (replaceOnce backPost "mstore v19 v17 i256;" "mstore v19 v15 i256;")

-- an aggregate with a slot that is also stored after its load: the store reads the loads of its
-- snapshot, as the compiler's does once it has been past the `mload`
def backSPre : String := "
func private %f(v0.*@pair, v1.i1, v2.i256, v7.*@pair) -> i256 {
    block0:
        v3.@pair = agg.make @pair v2 v2;
        jump block1;

    block1:
        v4.@pair = phi (v3 block0) (v5 block2);
        br v1 block2 block3;

    block2:
        v5.@pair = mload v0 @pair;
        mstore v7 v5 @pair;
        jump block1;

    block3:
        v6.i256 = extract_value v4 0.i256;
        return v6;
}
"

def backSPost : String := "
func private %f(v0.*@pair, v1.i1, v2.i256, v7.*@pair) -> i256 {
    block0:
        v10.*@pair = alloca @pair;
        v11.*@pair = alloca @pair;
        v12.*i256 = gep v10 0.i64 0.i64;
        mstore v12 v2 i256;
        v13.*i256 = gep v10 0.i64 1.i64;
        mstore v13 v2 i256;
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        v14.*i256 = gep v0 0.i64 0.i64;
        v15.i256 = mload v14 i256;
        v16.*i256 = gep v0 0.i64 1.i64;
        v17.i256 = mload v16 i256;
        v18.*i256 = gep v11 0.i64 0.i64;
        mstore v18 v15 i256;
        v19.*i256 = gep v11 0.i64 1.i64;
        mstore v19 v17 i256;
        v30.*i256 = gep v7 0.i64 0.i64;
        mstore v30 v15 i256;
        v31.*i256 = gep v7 0.i64 1.i64;
        mstore v31 v17 i256;
        v20.*i256 = gep v11 0.i64 0.i64;
        v21.i256 = mload v20 i256;
        v22.*i256 = gep v10 0.i64 0.i64;
        mstore v22 v21 i256;
        v23.*i256 = gep v11 0.i64 1.i64;
        v24.i256 = mload v23 i256;
        v25.*i256 = gep v10 0.i64 1.i64;
        mstore v25 v24 i256;
        jump block1;

    block3:
        v26.*i256 = gep v10 0.i64 0.i64;
        v27.i256 = mload v26 i256;
        return v27;
}
"

#guard accepts pairTypes backSPre backSPost
-- the store's second leaf from the first load
#guard rejects "the stores of an mstore differ" pairTypes backSPre
  (replaceOnce backSPost "mstore v31 v17 i256;" "mstore v31 v15 i256;")

/-! ## The legalization with the removal of an empty `jump` block (`MemLegTunnel.checkPair`) -/

def pairOk (types : List String) (pre post : String) : Bool :=
  let (s, f) := readFn types pre
  MemLegTunnel.checkPair s f (readFn types post).2

-- `backPre` with an empty block between `block1` and `block3`, which the output has not
def backTPre : String :=
  (replaceOnce (replaceOnce backPre "br v1 block2 block3;" "br v1 block2 block4;")
    "    block3:\n        v6.i256" "    block4:\n        jump block3;\n\n    block3:\n        v6.i256")

#guard (why pairTypes backTPre backPost).isSome
#guard pairOk pairTypes backTPre backPost
#guard pairOk pairTypes backPre backPost
-- a legalization that is wrong
#guard !pairOk pairTypes backTPre (replaceOnce backPost "mstore v19 v17 i256;" "mstore v19 v15 i256;")
-- the empty block removed, its predecessor sent somewhere else
#guard !pairOk pairTypes backTPre (replaceOnce backPost "br v1 block2 block3;" "br v1 block2 block2;")
-- a block that is not empty removed
#guard !pairOk pairTypes
  (replaceOnce backPre "br v1 block2 block3;" "br v1 block2 block4;\n\n    block4:\n        v8.i256 = add v2 v2;\n        jump block3;")
  backPost

/-! ## WETH9 and FeERC20 (the fixtures): every changed function of both is accepted -/

def wethFixture : String := "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"

#eval show IO Unit from do
  match MemLeg.pairsOfSidecar (← IO.FS.readFile wethFixture) with
  | .error e => throw (IO.userError s!"WETH9: {e}")
  | .ok secs =>
    let all := secs.flatMap fun s => s.pairs.map (s.structs, ·)
    unless all.length == 111 do throw (IO.userError s!"WETH9: {all.length} changed functions")
    let bad := all.filterMap fun (st, p) => (whyRaw st p).map (p.name, ·)
    unless bad.isEmpty do throw (IO.userError s!"WETH9: refused {bad}")

end Fe.Sonatina.Stage3.Place.MemLeg.Tests
