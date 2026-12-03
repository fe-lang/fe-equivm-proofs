import Fe.Sonatina.Stage3.Steps.ExpandAbiRead
import Fe.Sonatina.Stage3.Steps.ExpandAbiSound

/-!
# Tests of the aggregate ABI expansion checker (`s3/s5`)

`ExpandAbi.whySec` on hand-written sections (in the IR text syntax, read by the handover reader),
one for each shape the pass produces (`reviews/review-71-s5-design.md` §1.3), and a rejected mutant of
each rule; and on the real sections of five corpus v18 sidecars at `-O0` (the fixtures of the proofs),
every function of which is a pair.  Each rejected mutant is rejected for the reason it should be.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def hdr (types : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ types) ++ "\n"

def readMod (types : List String) (fns : String) : HModule :=
  match H.Parse.parseModule (hdr types ++ fns) with
  | .ok m => m
  | .error e => panic! e

def sec (types : List String) (fns : String) : HSection := ⟨readMod types fns, "main", []⟩

def why (types : List String) (pre post : String) : Option String :=
  whySec (sec types pre) (sec types post)

def accepts (types : List String) (pre post : String) : Bool :=
  let w := why types pre post
  w.isNone || dbgTrace s!"rejected: {repr w}" fun _ => false

/-- The section is rejected, at the function `fn`, for the reason `r`. -/
def rejects (fn r : String) (types : List String) (pre post : String) : Bool :=
  let w := why types pre post
  w == some s!"{fn}: {r}" || dbgTrace s!"expected {fn}: {r}, got {repr w}" fun _ => false

def replaceOnce (s a b : String) : String :=
  match s.splitOn a with
  | [x, y] => x ++ b ++ y
  | _ => panic! s!"{a} is not in the text exactly once"

/-! ## Flat structs: parameters, results, calls, returns -/

def pTypes : List String := ["type @P = {i256, i256};"]

def pre1 : String := "
func private %mk(v0.i256, v1.i256) -> @P {
    block0:
        v2.@P = agg.make @P v0 v1;
        return v2;
}

func private %sum(v0.@P) -> i256 {
    block0:
        v1.i256 = extract_value v0 0.i256;
        v2.i256 = extract_value v0 1.i256;
        v3.i256 = add v1 v2;
        return v3;
}

func private %len(v0.@P) -> i256 {
    block0:
        return 32.i256;
}

func private %main() {
    block0:
        v0.@P = call %mk 1.i256 2.i256;
        v1.i256 = call %sum v0;
        v2.i256 = call %len v0;
        evm_stop;
}
"

-- `mk` returns the operands of its own `agg.make`; `sum` rebuilds its parameter; `len` rebuilds an
-- unused one; `main` passes the leaves of a call's result (the rebuilt `agg.make` is bypassed)
def post1 : String := "
func private %mk(v0.i256, v1.i256) -> (i256, i256) {
    block0:
        v2.@P = agg.make @P v0 v1;
        return (v0, v1);
}

func private %sum(v4.i256, v5.i256) -> i256 {
    block0:
        v6.@P = agg.make @P v4 v5;
        v1.i256 = extract_value v6 0.i256;
        v2.i256 = extract_value v6 1.i256;
        v3.i256 = add v1 v2;
        return v3;
}

func private %len(v4.i256, v5.i256) -> i256 {
    block0:
        v6.@P = agg.make @P v4 v5;
        return 32.i256;
}

func private %main() {
    block0:
        (v3.i256, v4.i256) = call %mk 1.i256 2.i256;
        v5.@P = agg.make @P v3 v4;
        v6.i256 = call %sum v3 v4;
        v7.i256 = call %len v3 v4;
        evm_stop;
}
"

#guard accepts pTypes pre1 post1
-- leaves in the wrong order
#guard rejects "main" "the new call differs" pTypes pre1
  (replaceOnce post1 "call %sum v3 v4;" "call %sum v4 v3;")
-- a leaf dropped at a call site
#guard rejects "main" "the new call differs" pTypes pre1
  (replaceOnce post1 "call %len v3 v4;" "call %len v3;")
-- a leaf added at a call site: the caller and the callee's plan disagree
#guard rejects "main" "the new call differs" pTypes pre1
  (replaceOnce post1 "call %len v3 v4;" "call %len v3 v4 v4;")
-- the call's results are not the callee's leaves
#guard rejects "main" "the new call's results are not the callee's leaves" pTypes pre1
  (replaceOnce post1 "(v3.i256, v4.i256) = call %mk" "(v3.i256, v4.i1) = call %mk")
-- a rebuilt aggregate of the wrong type
#guard rejects "main" "an aggregate result is not rebuilt from the leaves" pTypes pre1
  (replaceOnce post1 "v5.@P = agg.make @P v3 v4;" "v5.@Q = agg.make @Q v3 v4;")
-- a result reassembled from the wrong leaves
#guard rejects "main" "an aggregate result is not rebuilt from the leaves" pTypes pre1
  (replaceOnce post1 "v5.@P = agg.make @P v3 v4;" "v5.@P = agg.make @P v4 v3;")
-- a parameter rebuilt from the wrong leaves
#guard rejects "sum" "an aggregate parameter is not rebuilt from its leaves" pTypes pre1
  (replaceOnce post1 "v6.@P = agg.make @P v4 v5;\n        v1.i256" "v6.@P = agg.make @P v5 v4;\n        v1.i256")
-- the leaf parameters of another type
#guard rejects "sum" "the signature is not the expansion of the input's" pTypes pre1
  (replaceOnce post1 "func private %sum(v4.i256, v5.i256)" "func private %sum(v4.i256, v5.i64)")
-- a return of the wrong leaves
#guard rejects "mk" "a return differs" pTypes pre1 (replaceOnce post1 "return (v0, v1);" "return (v1, v0);")
-- an unchanged caller of an expanded function
#guard rejects "main" "an unchanged function calls an expanded one" pTypes pre1
  (post1.replace "(v3.i256, v4.i256) = call %mk 1.i256 2.i256;\n        v5.@P = agg.make @P v3 v4;\n        v6.i256 = call %sum v3 v4;\n        v7.i256 = call %len v3 v4;"
    "v0.@P = call %mk 1.i256 2.i256;\n        v1.i256 = call %sum v0;\n        v2.i256 = call %len v0;")
-- an extra statement at the end of a block
#guard rejects "main" "a terminator differs" pTypes pre1
  (replaceOnce post1 "evm_stop;" "v9.i256 = add v7 v7;\n        evm_stop;")
-- an extra statement before a return
#guard rejects "sum" "a return differs" pTypes pre1
  (replaceOnce post1 "v3.i256 = add v1 v2;\n        return v3;" "v3.i256 = add v1 v2;\n        v8.i256 = add v3 v3;\n        return v3;")

/-! ## Typing: an operand's declared type is the callee's -/

-- `f` returns an aggregate of another type than it declares (review 73, F2): the output would be
-- defined where the input is stuck, so it is not accepted
def f2Types : List String := ["type @P = {i256, i256};", "type @Q = {i256, i256, i256};"]

def f2Pre : String := "
func private %f() -> @P {
    block0:
        v1.@Q = agg.make @Q 1.i256 2.i256 3.i256;
        return v1;
}

func private %main() {
    block0:
        v2.@P = call %f;
        evm_stop;
}
"

def f2Post : String := "
func private %f() -> (i256, i256) {
    block0:
        v1.@Q = agg.make @Q 1.i256 2.i256 3.i256;
        return (1.i256, 2.i256);
}

func private %main() {
    block0:
        (v3.i256, v4.i256) = call %f;
        v2.@P = agg.make @P v3 v4;
        evm_stop;
}
"

#guard rejects "f" "an operand is not declared at the expected type" f2Types f2Pre f2Post

-- the same with a call argument of the wrong aggregate type
def f2aPre : String := "
func private %g(v0.@P) {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        v1.@Q = agg.make @Q 1.i256 2.i256 3.i256;
        call %g v1;
        evm_stop;
}
"

def f2aPost : String := "
func private %g(v4.i256, v5.i256) {
    block0:
        v6.@P = agg.make @P v4 v5;
        evm_stop;
}

func private %main() {
    block0:
        v1.@Q = agg.make @Q 1.i256 2.i256 3.i256;
        call %g 1.i256 2.i256;
        evm_stop;
}
"

#guard rejects "main" "an operand is not declared at the expected type" f2Types f2aPre f2aPost

/-! ## Escaping functions -/

def escPre : String := replaceOnce pre1 "evm_stop;" "v9.i256 = get_function_ptr %sum;\n        evm_stop;"
def escPost : String := replaceOnce post1 "evm_stop;" "v9.i256 = get_function_ptr %sum;\n        evm_stop;"

#guard rejects "main" "a function takes the address of an expanded one" pTypes escPre escPost

/-! ## Forwarded parameters, a call result that is a phi's operand, an aggregate phi -/

-- `fwd` passes an aggregate parameter on (the entry `agg.make` is bypassed), a call's result is an
-- operand of an aggregate phi (renamed to the rebuilt `agg.make`), and the phi is returned (its
-- leaves are extracted: it is no `agg.make`); `use` returns its parameter (bypassed)
def pre2 : String := "
func private %use(v0.@P) -> @P {
    block0:
        return v0;
}

func private %fwd(v0.i1, v1.@P, v2.@P) -> @P {
    block0:
        br v0 block1 block2;

    block1:
        v3.@P = call %use v1;
        jump block3;

    block2:
        jump block3;

    block3:
        v4.@P = phi (v3 block1) (v2 block2);
        return v4;
}

func private %main() {
    block0:
        evm_stop;
}
"

def post2 : String := "
func private %use(v4.i256, v5.i256) -> (i256, i256) {
    block0:
        v6.@P = agg.make @P v4 v5;
        return (v4, v5);
}

func private %fwd(v0.i1, v5.i256, v6.i256, v7.i256, v8.i256) -> (i256, i256) {
    block0:
        v9.@P = agg.make @P v5 v6;
        v10.@P = agg.make @P v7 v8;
        br v0 block1 block2;

    block1:
        (v11.i256, v12.i256) = call %use v5 v6;
        v13.@P = agg.make @P v11 v12;
        jump block3;

    block2:
        jump block3;

    block3:
        v4.@P = phi (v13 block1) (v10 block2);
        v14.i256 = extract_value v4 0.i256;
        v15.i256 = extract_value v4 1.i256;
        return (v14, v15);
}

func private %main() {
    block0:
        evm_stop;
}
"

#guard accepts pTypes pre2 post2
-- the phi's operand is the entry rebuild of the other aggregate
#guard rejects "fwd" "phis differ" pTypes pre2 (replaceOnce post2 "phi (v13 block1)" "phi (v9 block1)")
-- the phi's operand is the entry rebuild, not the call's
#guard rejects "fwd" "phis differ" pTypes pre2 (replaceOnce post2 "phi (v13 block1) (v10 block2)" "phi (v13 block1) (v9 block2)")
-- a forwarded leaf from the other parameter
#guard rejects "fwd" "the new call differs" pTypes pre2 (replaceOnce post2 "call %use v5 v6;" "call %use v7 v8;")
-- the returned leaves extracted from the wrong field
#guard rejects "fwd" "the leaves of an aggregate operand differ" pTypes pre2
  (replaceOnce post2 "extract_value v4 1.i256;" "extract_value v4 0.i256;")
-- the returned leaves in the wrong order
#guard rejects "fwd" "a return differs" pTypes pre2 (replaceOnce post2 "return (v14, v15);" "return (v15, v14);")
-- an `extract_value` that is no window of the return: the block does not end with the return
#guard rejects "fwd" "a return differs" pTypes pre2
  (replaceOnce post2 "v15.i256 = extract_value v4 1.i256;" "v15.i256 = extract_value v4 1.i256;\n        v16.i256 = extract_value v4 1.i256;")
-- an unused parameter's rebuild missing
#guard rejects "len" "an aggregate parameter is not rebuilt from its leaves" pTypes pre1
  (replaceOnce post1 "v6.@P = agg.make @P v4 v5;\n        return 32.i256;" "return 32.i256;")
-- a scalar parameter renamed
#guard rejects "fwd" "a scalar parameter is not kept" pTypes pre2
  (replaceOnce (replaceOnce post2 "func private %fwd(v0.i1," "func private %fwd(v20.i1,") "br v0 block1 block2;" "br v20 block1 block2;")

/-! ## Empty sub-structs, nested structs, arrays, a loaded aggregate, a bypass and an extract -/

def cTypes : List String :=
  ["type @E = {};", "type @N = {@E, i256};", "type @P = {i256, i256};", "type @Z = {i1, @P};",
   "type @R = {i1, [i256; 2]};", "type @L0 = {i256};", "type @L3 = {@L0, i256};"]

def pre3 : String := "
func private %nz(v0.@N) -> i256 {
    block0:
        v1.i256 = extract_value v0 1.i256;
        return v1;
}

func private %zr() -> @Z {
    block0:
        v0.@Z = agg.make @Z 0.i1 zero.@P;
        return v0;
}

func private %mkn(v0.i256) -> @N {
    block0:
        v1.@N = agg.make @N zero.@E v0;
        return v1;
}

func private %arr(v0.[i256; 2]) -> i256 {
    block0:
        v1.i256 = extract_value v0 1.i256;
        return v1;
}

func private %ld(v0.*@R) -> @R {
    block0:
        v1.@R = mload v0 @R;
        return v1;
}

func private %g() -> @L0 {
    block0:
        v0.@L0 = agg.make @L0 5.i256;
        return v0;
}

func private %h(v0.i256) -> @L3 {
    block0:
        v1.@L0 = call %g;
        v2.@L3 = agg.make @L3 v1 v0;
        return v2;
}

func private %main() {
    block0:
        v0.@N = call %mkn 7.i256;
        v1.i256 = call %nz v0;
        v2.@Z = call %zr;
        v3.[i256; 2] = agg.make [i256; 2] 1.i256 2.i256;
        v4.i256 = call %arr v3;
        evm_stop;
}
"

def post3 : String := "
func private %nz(v2.i256) -> i256 {
    block0:
        v3.@N = agg.make @N zero.@E v2;
        v1.i256 = extract_value v3 1.i256;
        return v1;
}

func private %zr() -> (i1, i256, i256) {
    block0:
        v0.@Z = agg.make @Z 0.i1 zero.@P;
        return (0.i1, 0.i256, 0.i256);
}

func private %mkn(v0.i256) -> i256 {
    block0:
        v1.@N = agg.make @N zero.@E v0;
        return v0;
}

func private %arr(v2.i256, v3.i256) -> i256 {
    block0:
        v4.[i256; 2] = agg.make [i256; 2] v2 v3;
        v1.i256 = extract_value v4 1.i256;
        return v1;
}

func private %ld(v0.*@R) -> (i1, i256, i256) {
    block0:
        v1.@R = mload v0 @R;
        v2.i1 = extract_value v1 0.i256;
        v3.[i256; 2] = extract_value v1 1.i256;
        v4.i256 = extract_value v3 0.i256;
        v5.[i256; 2] = extract_value v1 1.i256;
        v6.i256 = extract_value v5 1.i256;
        return (v2, v4, v6);
}

func private %g() -> i256 {
    block0:
        v0.@L0 = agg.make @L0 5.i256;
        return 5.i256;
}

func private %h(v0.i256) -> (i256, i256) {
    block0:
        v3.i256 = call %g;
        v4.@L0 = agg.make @L0 v3;
        v2.@L3 = agg.make @L3 v4 v0;
        v5.i256 = extract_value v4 0.i256;
        return (v5, v0);
}

func private %main() {
    block0:
        v5.i256 = call %mkn 7.i256;
        v6.@N = agg.make @N zero.@E v5;
        v7.i256 = call %nz v5;
        (v8.i1, v9.i256, v10.i256) = call %zr;
        v11.@P = agg.make @P v9 v10;
        v12.@Z = agg.make @Z v8 v11;
        v3.[i256; 2] = agg.make [i256; 2] 1.i256 2.i256;
        v13.i256 = call %arr 1.i256 2.i256;
        evm_stop;
}
"

#guard accepts cTypes pre3 post3
-- `zero.@E` where the rebuild has the leaf
#guard rejects "nz" "an aggregate parameter is not rebuilt from its leaves" cTypes pre3
  (replaceOnce post3 "agg.make @N zero.@E v2;\n        v1.i256" "agg.make @N v2 v2;\n        v1.i256")
-- a zero leaf of the wrong width
#guard rejects "zr" "a return differs" cTypes pre3 (replaceOnce post3 "return (0.i1, 0.i256, 0.i256);" "return (0.i1, 0.i64, 0.i256);")
-- a zero leaf that is not zero
#guard rejects "zr" "a return differs" cTypes pre3 (replaceOnce post3 "return (0.i1, 0.i256, 0.i256);" "return (0.i1, 1.i256, 0.i256);")
-- a nested aggregate rebuilt flat
#guard rejects "main" "an aggregate result is not rebuilt from the leaves" cTypes pre3
  (replaceOnce post3 "v11.@P = agg.make @P v9 v10;\n        v12.@Z = agg.make @Z v8 v11;"
    "v12.@Z = agg.make @Z v8 v9;")
-- the inner aggregate rebuilt from the leaves in the wrong order
#guard rejects "main" "an aggregate result is not rebuilt from the leaves" cTypes pre3
  (replaceOnce post3 "v11.@P = agg.make @P v9 v10;" "v11.@P = agg.make @P v10 v9;")
-- the returned leaf of an array from the wrong element
#guard rejects "ld" "the leaves of an aggregate operand differ" cTypes pre3
  (replaceOnce post3 "v6.i256 = extract_value v5 1.i256;" "v6.i256 = extract_value v5 0.i256;")
-- the prefix extract missing
#guard rejects "ld" "the leaves of an aggregate operand differ" cTypes pre3
  (replaceOnce post3 "v5.[i256; 2] = extract_value v1 1.i256;\n        v6.i256 = extract_value v5 1.i256;"
    "v6.i256 = extract_value v3 1.i256;")
-- a returned leaf that is not the extract of the inner aggregate
#guard rejects "h" "a return differs" cTypes pre3 (replaceOnce post3 "return (v5, v0);" "return (v3, v0);")
-- an array parameter rebuilt as a struct
#guard rejects "arr" "an aggregate parameter is not rebuilt from its leaves" cTypes pre3
  (replaceOnce post3 "v4.[i256; 2] = agg.make [i256; 2] v2 v3;" "v4.@P = agg.make @P v2 v3;")
-- a call's leaf from another argument
#guard rejects "main" "the new call differs" cTypes pre3 (replaceOnce post3 "call %arr 1.i256 2.i256;" "call %arr 1.i256 1.i256;")

/-! ## Layout order: a call result used before the rewritten call that defines it -/

def pre4 : String := "
func private %mk(v0.i256) -> @P {
    block0:
        v1.@P = agg.make @P v0 v0;
        return v1;
}

func private %sum(v0.@P) -> i256 {
    block0:
        v1.i256 = extract_value v0 0.i256;
        v2.i256 = extract_value v0 1.i256;
        v3.i256 = add v1 v2;
        return v3;
}

func private %lay(v0.i256) -> i256 {
    block0:
        jump block2;

    block1:
        v3.i256 = call %sum v1;
        return v3;

    block2:
        v1.@P = call %mk v0;
        jump block1;
}

func private %main() {
    block0:
        evm_stop;
}
"

def post4 : String := "
func private %mk(v0.i256) -> (i256, i256) {
    block0:
        v1.@P = agg.make @P v0 v0;
        return (v0, v0);
}

func private %sum(v4.i256, v5.i256) -> i256 {
    block0:
        v6.@P = agg.make @P v4 v5;
        v1.i256 = extract_value v6 0.i256;
        v2.i256 = extract_value v6 1.i256;
        v3.i256 = add v1 v2;
        return v3;
}

func private %lay(v0.i256) -> i256 {
    block0:
        jump block2;

    block1:
        v4.i256 = extract_value v6 0.i256;
        v5.i256 = extract_value v6 1.i256;
        v7.i256 = call %sum v4 v5;
        return v7;

    block2:
        (v8.i256, v9.i256) = call %mk v0;
        v6.@P = agg.make @P v8 v9;
        jump block1;
}

func private %main() {
    block0:
        evm_stop;
}
"

#guard accepts pTypes pre4 post4
-- the leaves bypass the rebuilt `agg.make`, which dominates the use: also accepted
#guard accepts pTypes pre4
  (replaceOnce post4 "v4.i256 = extract_value v6 0.i256;\n        v5.i256 = extract_value v6 1.i256;\n        v7.i256 = call %sum v4 v5;"
    "v7.i256 = call %sum v8 v9;")
-- the extracts of the wrong fields
#guard rejects "lay" "the call is not where its leaves end" pTypes pre4
  (replaceOnce post4 "v5.i256 = extract_value v6 1.i256;" "v5.i256 = extract_value v6 0.i256;")
-- an extract of another variable
#guard rejects "lay" "the call is not where its leaves end" pTypes pre4
  (replaceOnce post4 "v5.i256 = extract_value v6 1.i256;" "v5.i256 = extract_value v8 1.i256;")

/-! ## The renaming has no other entries; the sections -/

-- a statement renamed that the pass did not touch
#guard rejects "sum" "a statement differs" pTypes pre1
  (replaceOnce post1 "v3.i256 = add v1 v2;\n        return v3;" "v3.i256 = add v2 v1;\n        return v3;")
-- a parameter whose type changed but whose function has no plan: `planOf` needs the expansion
#guard rejects "len" "the signature is not the expansion of the input's" pTypes pre1
  (replaceOnce post1 "func private %len(v4.i256, v5.i256)" "func private %len(v4.i256, v5.i256, v6.i256)")
-- the section's other parts must be unchanged
#guard (whySec (sec pTypes pre1) { sec pTypes post1 with entry := "other" }) == some "the entry differs"
#guard (whySec (sec pTypes pre1) { sec pTypes post1 with symbols := [("x", 0, 1)] }) == some "the symbols differ"
#guard (whySec (sec pTypes pre1) ⟨{ readMod pTypes post1 with structs := [] }, "main", []⟩) ==
  some "the struct types differ"
#guard (whySec (sec pTypes pre1) ⟨{ readMod pTypes post1 with funcs := (readMod pTypes post1).funcs.reverse },
  "main", []⟩) == some "the functions differ"
#guard
  let dup (S : HSection) : HSection := ⟨{ S.module with funcs := S.module.funcs ++ [S.module.funcs.head!] }, S.entry, S.symbols⟩
  whySec (dup (sec pTypes pre1)) (dup (sec pTypes post1)) == some "two functions have one name"
-- an unchanged function whose parameter is an aggregate is accepted (its type escapes: no plan)
#guard accepts pTypes "
func private %esc(v0.@P) {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        call %esc v0;
        evm_stop;
}
" "
func private %esc(v0.@P) {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        call %esc v0;
        evm_stop;
}
"
-- the entry may not be expanded
#guard (why pTypes "
func private %main(v0.@P) {
    block0:
        evm_stop;
}
" "
func private %main(v1.i256, v2.i256) {
    block0:
        v3.@P = agg.make @P v1 v2;
        evm_stop;
}
") == some "the entry's signature is expanded"

/-! ## Real sections (corpus v18, `-O0`)

Every function of the runtime and init sections of five sidecars, around the step: the pairs the step
lists and the others. -/

def fixtureDir : String := "Fe/Sonatina/Stage3/Place/Tests/"

#eval show IO Unit from do
  for (file, active, planned) in [("FeConstant", 1, 25), ("Identity", 1, 13), ("FeCodeScalar", 1, 0)] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut n := 0
      let mut p := 0
      for st in secs do
        if st.changed.isEmpty then continue
        let r := reportSec st
        n := n + 1
        p := p + r.planned
        unless r.refused.isEmpty && r.uRefused.isEmpty && r.planErr.isNone && r.declsErr.isNone do
          throw (IO.userError s!"{file} {st.name}: {r.refused} {r.uRefused} {r.planErr} {r.declsErr}")
      unless n ≥ active do throw (IO.userError s!"{file}: {n} active sections")
      unless p ≥ planned do throw (IO.userError s!"{file}: {p} plans")

/-! ### Mutants of the real pairs

In each changed function of the real sections, in turn each of the first five calls, and each of the
first five `return`s, with two different operands among the first has them swapped in the output's
text: none of the mutants is accepted. -/

/-- The text with the first two operands of the `n`-th statement that has `marker` before them
    swapped (the operands are separated by `, ` after `return (` and by spaces after a callee). -/
def swapOperands (text marker sep : String) (n : Nat) : Option String :=
  let parts := text.splitOn marker
  match parts[n + 1]? with
  | none => none
  | some rest =>
    match rest.splitOn ";" with
    | stmt :: tail =>
      let (head, args) :=
        if sep == ", " then ("", stmt)
        else match stmt.splitOn " " with
          | callee :: args => (callee ++ " ", " ".intercalate args)
          | [] => ("", stmt)
      match args.splitOn sep with
      | a :: b :: more =>
        if a == b || a.endsWith ")" || b.endsWith ")" then none
        else
          let rest' := ";".intercalate ((head ++ sep.intercalate (b :: a :: more)) :: tail)
          some (marker.intercalate (parts.take (n + 1) ++ [rest'] ++ parts.drop (n + 2)))
      | _ => none
    | [] => none

#eval show IO Unit from do
  for file in ["FeConstant", "Identity"] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut mutants := 0
      for st in secs do
        if st.changed.isEmpty then continue
        for (marker, sep) in [("= call %", " "), ("return (", ", ")] do
          for (n, t) in st.after do
            if !st.changed.contains n then continue
            for k in [0, 1, 2, 3, 4] do
              match swapOperands t marker sep k with
              | none => pure ()
              | some t' =>
                let st' := { st with after := st.after.map fun (m, u) => if m == n then (m, t') else (m, u) }
                let r := reportSec st'
                if t' != t then
                  mutants := mutants + 1
                  if !(r.refused.any (·.1 == n)) && !(r.notRead.any (·.1 == n)) then
                    throw (IO.userError s!"{file} {st.name} {n}: the mutant {marker} {k} is accepted")
      IO.println s!"{file}: {mutants} mutants, none accepted"
      unless mutants ≥ 10 do throw (IO.userError s!"{file}: {mutants} mutants")

/-! ## The kernel decides a real pair: FeConstant's `decode_from` and its caller

Two functions of the runtime section of FeConstant (`-O0`, corpus v18) as `expand_abi` rewrote them:
`decode_from` takes the one leaf of its `layout_1` parameter, and `decode_from_prechecked_head` passes
`decode_from` the leaf (the operand of the `agg.make` that rebuilds its own `layout_1` parameter, not an
`extract_value`).  The section's other functions are left out; `main` stands for them. -/

open Fe.Sonatina.H

def kStructs : List (String × List Ty) :=
  [("layout_0", [.int 256]), ("layout_1", [.int 256]), ("layout_2", []),
   ("layout_3", [.struct "layout_2"]), ("layout_4", [.int 256, .int 256]),
   ("layout_5", [.int 256, .int 256, .int 256])]

def kMain : HFunc := ⟨"main", [], [], [⟨0, [], [], .base .evmStop⟩]⟩

def kCalleePre : HFunc :=
  ⟨"decode_from", [(0, .struct "layout_1"), (1, .int 256)], [],
    [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩]⟩

def kCalleePost : HFunc :=
  ⟨"decode_from", [(2, .int 256), (1, .int 256)], [],
    [⟨0, [], [⟨[(3, .struct "layout_1")], .aggMake (.struct "layout_1") [.op (.var 2)]⟩],
      .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [])⟩]⟩

def kCallerPre : HFunc :=
  ⟨"decode_from_prechecked_head", [(0, .struct "layout_1"), (1, .int 256), (2, .int 256)], [],
    [⟨0, [], [], .base (.jump 1)⟩,
     ⟨1, [], [⟨[], .base (.call "decode_from" [.var 0, .var 1])⟩], .base (.ret [])⟩]⟩

def kCallerPost : HFunc :=
  ⟨"decode_from_prechecked_head", [(6, .int 256), (1, .int 256), (2, .int 256)], [],
    [⟨0, [], [⟨[(7, .struct "layout_1")], .aggMake (.struct "layout_1") [.op (.var 6)]⟩],
      .base (.jump 1)⟩,
     ⟨1, [], [⟨[], .base (.call "decode_from" [.var 6, .var 1])⟩], .base (.ret [])⟩]⟩

def kSec : HSection := ⟨⟨kStructs, [kMain, kCalleePost, kCallerPost], none, []⟩, "main", []⟩

theorem kernel_secCheckUpdate : secCheckUpdate kSec [kCalleePre, kCallerPre] = true := by
  decide +kernel

/-- The same step on both sections of an object, and what it gives. -/
theorem kernel_checkUpdate :
    checkUpdate ⟨kSec, kSec⟩ [kCalleePre, kCallerPre] [kCalleePre, kCallerPre] = true := by
  decide +kernel

theorem kernel_refines : ObjRefines ⟨kSec.update [kCalleePre, kCallerPre],
    kSec.update [kCalleePre, kCallerPre]⟩ ⟨kSec, kSec⟩ :=
  checkUpdate_sound kernel_checkUpdate

/-- The call passes the leaf in the other order: refused. -/
example : secCheckUpdate
    ⟨⟨kStructs, [kMain, kCalleePost, { kCallerPost with blocks :=
      [⟨0, [], [⟨[(7, .struct "layout_1")], .aggMake (.struct "layout_1") [.op (.var 6)]⟩],
        .base (.jump 1)⟩,
       ⟨1, [], [⟨[], .base (.call "decode_from" [.var 1, .var 6])⟩], .base (.ret [])⟩] }],
      none, []⟩, "main", []⟩ [kCalleePre, kCallerPre] = false := by decide +kernel

/-- The callee's leaf parameter has the wrong type: refused. -/
example : secCheckUpdate
    ⟨⟨kStructs, [kMain, { kCalleePost with params := [(2, .int 128), (1, .int 256)] }, kCallerPost],
      none, []⟩, "main", []⟩ [kCalleePre, kCallerPre] = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.ExpandAbi.Tests
