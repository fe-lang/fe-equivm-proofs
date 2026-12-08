import Fe.Sonatina.Stage3.Steps.ObjLowerRead
import Fe.Sonatina.Stage3.Steps.ObjLowerSound

/-!
# Tests of the object lowering checker (`s3/s4d`)

`ObjLower.whySec` on hand-written sections (the IR text syntax, read by the handover reader), one for
each shape the pass produces, and a rejected mutant of each rule, each refused for the reason it
should be; and on the real sections of corpus v18 `-O0` fixtures, with mutants of their real
pairs.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def hdr (types : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ types) ++ "\n"

def readMod (types : List String) (fns : String) : HModule :=
  match H.Parse.parseModule (hdr types ++ fns) with
  | .ok m => m
  | .error e => panic! e

def sec (types : List String) (fns : String) : HSection := ⟨readMod types fns, "main", []⟩

/-- The section `pre` with the types `tb`, against `post` with the types `ta`. -/
def why (tb ta : List String) (pre post : String) : Option String :=
  whySec (sec tb pre) (sec ta post)

def accepts (tb ta : List String) (pre post : String) : Bool :=
  let w := why tb ta pre post
  w.isNone || dbgTrace s!"rejected: {repr w}" fun _ => false

/-- The section is rejected, at the function `fn`, for the reason `r`. -/
def rejects (fn r : String) (tb ta : List String) (pre post : String) : Bool :=
  let w := why tb ta pre post
  w == some s!"{fn}: {r}" || dbgTrace s!"expected {fn}: {r}, got {repr w}" fun _ => false

def replaceOnce (s a b : String) : String :=
  match s.splitOn a with
  | [x, y] => x ++ b ++ y
  | _ => panic! s!"{a} is not in the text exactly once"

/-! ## A struct, an allocation, projections, loads and stores -/

def sTypes : List String := ["type @S = {i256, i256};"]

def pre1 : String := "
func private %f(v0.objref<@S>, v1.i256) -> i256 {
    block0:
        v2.objref<@S> = obj.alloc @S;
        v3.objref<i256> = obj.proj v2 1.i256;
        obj.store v3 v1;
        v4.objref<i256> = obj.proj v0 0.i256;
        v5.i256 = obj.load v4;
        v6.i256 = obj.load v3;
        v7.i256 = add v5 v6;
        return v7;
}
"

def post1 : String := "
func private %f(v0.*@S, v1.i256) -> i256 {
    block0:
        v2.*@S = alloca @S;
        v3.*i256 = gep v2 0.i64 1.i256;
        mstore v3 v1 i256;
        v4.*i256 = gep v0 0.i64 0.i256;
        v5.i256 = mload v4 i256;
        v6.i256 = mload v3 i256;
        v7.i256 = add v5 v6;
        return v7;
}
"

#guard accepts sTypes sTypes pre1 post1
-- an alloca of another type or size
#guard rejects "f" "an object allocation is not an alloca of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "alloca @S;" "alloca i256;")
#guard rejects "f" "an object allocation is not an alloca of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "v2.*@S = alloca @S;" "v2.*i128 = alloca i128;")
-- an object allocated in the heap
#guard rejects "f" "an object allocated in the heap" sTypes sTypes pre1
  (replaceOnce post1 "v2.*@S = alloca @S;" "v2.*@S = evm_malloc 64.i256;")
-- a projection to the wrong field, with the wrong leading index, a missing one
#guard rejects "f" "an object projection is not the gep of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "gep v2 0.i64 1.i256" "gep v2 0.i64 0.i256")
#guard rejects "f" "an object projection is not the gep of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "gep v2 0.i64 1.i256" "gep v2 1.i64 1.i256")
#guard rejects "f" "an object projection is not the gep of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "gep v2 0.i64 1.i256" "gep v2 1.i256")
-- a projection of another object
#guard rejects "f" "an object projection is not the gep of the lowered type" sTypes sTypes pre1
  (replaceOnce post1 "gep v0 0.i64 0.i256" "gep v2 0.i64 0.i256")
-- a load at another type, a store at another type, a store of another value
#guard rejects "f" "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
  sTypes sTypes pre1 (replaceOnce post1 "v5.i256 = mload v4 i256" "v5.i256 = mload v4 i128")
#guard rejects "f" "an object store is not an mstore of the same type, or of a type that holds a reference or spans no cell"
  sTypes sTypes pre1 (replaceOnce post1 "mstore v3 v1 i256" "mstore v3 v1 i128")
#guard rejects "f" "an object store is not an mstore of the same type, or of a type that holds a reference or spans no cell"
  sTypes sTypes pre1 (replaceOnce post1 "mstore v3 v1 i256" "mstore v3 v5 i256")
-- a load of the wrong object
#guard rejects "f" "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
  sTypes sTypes pre1 (replaceOnce post1 "v6.i256 = mload v3 i256" "v6.i256 = mload v4 i256")
-- a signature whose `objref<T>` became `*U`, a parameter dropped, a result retyped
#guard rejects "f" "the parameters are not the input's lowered" sTypes sTypes pre1
  (replaceOnce post1 "v0.*@S" "v0.*i256")
#guard rejects "f" "the parameters are not the input's lowered" sTypes sTypes pre1
  (replaceOnce post1 "v0.*@S" "v0.@S")
#guard rejects "f" "the results are not the input's lowered" sTypes sTypes pre1
  (replaceOnce post1 "-> i256 {" "-> i128 {")
-- a statement dropped, one added, one renamed
#guard rejects "f" "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
  sTypes sTypes pre1 (replaceOnce post1 "        v6.i256 = mload v3 i256;\n" "")
#guard rejects "f" "the output has statements the input lacks" sTypes sTypes pre1
  (replaceOnce post1 "        v7.i256 = add v5 v6;\n" "        v7.i256 = add v5 v6;\n        v8.i256 = add v7 v7;\n")
#guard rejects "f" "a statement differs" sTypes sTypes pre1
  (replaceOnce post1 "add v5 v6" "add v6 v5")
-- a terminator changed
#guard rejects "f" "a terminator differs" sTypes sTypes pre1 (replaceOnce post1 "return v7" "return v5")

/-! ## The struct table -/

-- a field the table does not justify
#guard why sTypes ["type @S = {i256, i128};"] pre1 post1 == some "the struct S is neither lowered nor left"
-- a struct gained that is no lowered enum
#guard why sTypes (sTypes ++ ["type @__enum_lowered_1 = {i256};"]) pre1 post1 ==
  some "the struct __enum_lowered_1 is no lowered enum"
-- a struct lost
#guard why (sTypes ++ ["type @T = {i256};"]) sTypes pre1 post1 == some "the struct T is dropped"

-- an `objref` field of a struct becomes a pointer: the struct is lowered with the table, and accepted
def rTypes : List String := ["type @R = {objref<i256>, i256};"]
def rTypes' : List String := ["type @R = {*i256, i256};"]

def pre2 : String := "
func private %r(v0.objref<i256>, v1.i256) -> i256 {
    block0:
        v4.i256 = obj.load v0;
        return v4;
}
"

def post2 : String := "
func private %r(v0.*i256, v1.i256) -> i256 {
    block0:
        v4.i256 = mload v0 i256;
        return v4;
}
"

#guard accepts rTypes rTypes' pre2 post2
-- the table keeps the field: the struct is one the pass leaves (dead), which a function that does not name it may ignore
#guard accepts rTypes rTypes pre2 post2
-- the same function over a table with no reference is accepted
#guard accepts sTypes sTypes pre2 post2

-- an aggregate that holds a reference
#guard rejects "r" "an aggregate holds a reference, or a type names an enum the pass does not lower" sTypes sTypes
  "func private %r(v0.[objref<i256>; 2]) {\n    block0:\n        return;\n}\n"
  "func private %r(v0.[*i256; 2]) {\n    block0:\n        return;\n}\n"
-- an `agg.make` with a reference operand
#guard rejects "r" "an agg.make of an aggregate that holds a reference, or of arguments that are not its fields"
  ["type @R = {i256};"] ["type @R = {i256};"]
  "func private %r(v0.objref<i256>) {\n    block0:\n        v2.@R = agg.make @R v0;\n        return;\n}\n"
  "func private %r(v0.*i256) {\n    block0:\n        v2.@R = agg.make @R v0;\n        return;\n}\n"

/-! ## Indexing: `obj.index` is a `gep`, with a `zext` of a narrow index first -/

def aTypes : List String := ["type @S = {i256, i256};"]

def pre3 : String := "
func private %g(v0.objref<[i256; 4]>, v1.i256) -> i256 {
    block0:
        v2.objref<i256> = obj.index v0 v1;
        v3.objref<i256> = obj.index v0 2.i64;
        v4.i256 = obj.load v2;
        v5.i256 = obj.load v3;
        v6.i256 = add v4 v5;
        return v6;
}
"

def post3 : String := "
func private %g(v0.*[i256; 4], v1.i256) -> i256 {
    block0:
        v2.*i256 = gep v0 0.i64 v1;
        v10.i256 = zext 2.i64 i256;
        v3.*i256 = gep v0 0.i64 v10;
        v4.i256 = mload v2 i256;
        v5.i256 = mload v3 i256;
        v6.i256 = add v4 v5;
        return v6;
}
"

#guard accepts aTypes aTypes pre3 post3
-- a narrow index without the cast the compiler emits
#guard rejects "g" "a narrow object index is not a zext and a gep" aTypes aTypes pre3
  (replaceOnce post3 "        v10.i256 = zext 2.i64 i256;\n        v3.*i256 = gep v0 0.i64 v10;"
    "        v3.*i256 = gep v0 0.i64 2.i64;")
-- the cast of another index, to another type, of another operand
#guard rejects "g" "a narrow object index is not a zext and a gep" aTypes aTypes pre3
  (replaceOnce post3 "zext 2.i64 i256" "zext 3.i64 i256")
#guard rejects "g" "a narrow object index is not a zext and a gep" aTypes aTypes pre3
  (replaceOnce post3 "zext 2.i64 i256" "zext 2.i64 i128")
-- a cast that reuses an id of the function
#guard rejects "g" "a zext result is not fresh" aTypes aTypes pre3
  ((replaceOnce post3 "v10.i256 = zext" "v6.i256 = zext").replace "gep v0 0.i64 v10" "gep v0 0.i64 v6")
-- the index of a wide index is not cast
#guard rejects "g" "an object index is not the gep of the lowered type" aTypes aTypes pre3
  (replaceOnce post3 "v2.*i256 = gep v0 0.i64 v1;" "v2.*i256 = gep v0 0.i32 v1;")
-- an `obj.index` of a struct, which H does not define
def preS : String := "
func private %g(v0.objref<@S>) -> i256 {
    block0:
        v2.objref<i256> = obj.index v0 1.i256;
        v4.i256 = obj.load v2;
        return v4;
}
"
def postS : String := "
func private %g(v0.*@S) -> i256 {
    block0:
        v2.*i256 = gep v0 0.i64 1.i256;
        v4.i256 = mload v2 i256;
        return v4;
}
"
#guard rejects "g" "an object index of a type that is not an array, or of an undeclared index" aTypes aTypes
  preS postS

/-! ## `obj.materialize.stack` is its operand -/

def pre4 : String := "
func private %h(v0.objref<[i64; 4]>) {
    block0:
        v1.*[i64; 4] = obj.materialize.stack v0;
        v2.i256 = evm_code_size;
        evm_code_copy v1 v2 32.i256;
        return;
}
"

def post4 : String := "
func private %h(v0.*[i64; 4]) {
    block0:
        v2.i256 = evm_code_size;
        evm_code_copy v0 v2 32.i256;
        return;
}
"

#guard accepts aTypes aTypes pre4 post4
-- the use of the result not renamed
#guard rejects "h" "a statement differs" aTypes aTypes pre4 (replaceOnce post4 "evm_code_copy v0" "evm_code_copy v1")
/-! ## References through phis, calls and returns -/

def pre5 : String := "
func private %f2(v0.objref<i256>) -> i256 {
    block0:
        v1.i256 = obj.load v0;
        return v1;
}

func private %k(v0.objref<i256>) -> objref<i256> {
    block0:
        return v0;
}

func private %c(v0.i1) -> i256 {
    block0:
        v1.objref<i256> = obj.alloc i256;
        v2.objref<i256> = obj.alloc i256;
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.objref<i256> = phi (v1 block1) (v2 block2);
        obj.store v3 7.i256;
        v4.objref<i256> = call %k v3;
        v5.i256 = call %f2 v4;
        return v5;
}
"

def post5 : String := "
func private %f2(v0.*i256) -> i256 {
    block0:
        v1.i256 = mload v0 i256;
        return v1;
}

func private %k(v0.*i256) -> *i256 {
    block0:
        return v0;
}

func private %c(v0.i1) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = alloca i256;
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.*i256 = phi (v1 block1) (v2 block2);
        mstore v3 7.i256 i256;
        v4.*i256 = call %k v3;
        v5.i256 = call %f2 v4;
        return v5;
}
"

#guard accepts aTypes aTypes pre5 post5
-- the phi not lowered, or taking the other operand
#guard rejects "c" "phis differ" aTypes aTypes pre5 (replaceOnce post5 "v3.*i256 = phi" "v3.objref<i256> = phi")
#guard rejects "c" "phis differ" aTypes aTypes pre5 (replaceOnce post5 "phi (v1 block1) (v2 block2)" "phi (v2 block1) (v1 block2)")
-- a phi that merges a reference with a plain value
#guard rejects "c" "a phi takes a value of another reference type than its own" aTypes aTypes
  (replaceOnce pre5 "v3.objref<i256> = phi (v1 block1) (v2 block2);\n        obj.store v3 7.i256;\n        v4.objref<i256> = call %k v3;\n        v5.i256 = call %f2 v4;\n        return v5;"
    "v3.i256 = phi (v1 block1) (0.i256 block2);\n        v5.i256 = add v3 v3;\n        return v5;")
  (replaceOnce post5 "v3.*i256 = phi (v1 block1) (v2 block2);\n        mstore v3 7.i256 i256;\n        v4.*i256 = call %k v3;\n        v5.i256 = call %f2 v4;\n        return v5;"
    "v3.i256 = phi (v1 block1) (0.i256 block2);\n        v5.i256 = add v3 v3;\n        return v5;")
-- a call that passes a reference to a callee declared at another type
#guard rejects "c" "a call's arguments or results differ in type from the callee's" aTypes aTypes
  (replaceOnce pre5 "func private %f2(v0.objref<i256>) -> i256 {\n    block0:\n        v1.i256 = obj.load v0;"
    "func private %f2(v0.i256) -> i256 {\n    block0:\n        v1.i256 = add v0 v0;")
  (replaceOnce post5 "func private %f2(v0.*i256) -> i256 {\n    block0:\n        v1.i256 = mload v0 i256;"
    "func private %f2(v0.i256) -> i256 {\n    block0:\n        v1.i256 = add v0 v0;")
-- a reference returned by a function that returns an integer
#guard rejects "k" "a reference in a terminator, or a return of the wrong type" aTypes aTypes
  (replaceOnce pre5 "func private %k(v0.objref<i256>) -> objref<i256>" "func private %k(v0.objref<i256>) -> i256")
  (replaceOnce post5 "func private %k(v0.*i256) -> *i256" "func private %k(v0.*i256) -> i256")
-- arithmetic on a reference
#guard rejects "k" "a reference or an enum in an instruction the pass does not lower" aTypes aTypes
  (replaceOnce pre5 "func private %k(v0.objref<i256>) -> objref<i256> {\n    block0:\n        return v0;"
    "func private %k(v0.objref<i256>) -> objref<i256> {\n    block0:\n        v9.i256 = ptr_to_int v0 i256;\n        return v0;")
  (replaceOnce post5 "func private %k(v0.*i256) -> *i256 {\n    block0:\n        return v0;"
    "func private %k(v0.*i256) -> *i256 {\n    block0:\n        v9.i256 = ptr_to_int v0 i256;\n        return v0;")
-- a load of a reference from an object
#guard rejects "f" "an object load is not an mload of the same type, or of a type that holds a reference or spans no cell"
  aTypes aTypes
  "func private %f(v0.objref<objref<i256>>) {\n    block0:\n        v1.objref<i256> = obj.load v0;\n        return;\n}\n"
  "func private %f(v0.**i256) {\n    block0:\n        v1.*i256 = mload v0 *i256;\n        return;\n}\n"

/-! ## Review 79

F1: a call of a function whose signature holds a reference, from a statement that names none.  The callee
returns an out-of-bounds `obj.index` (an integer in the input, a pointer in the output) into an `i256` of
an unchanged caller, which adds it to a pointer, subtracts it, and loads: every run of the input stops, and
every run of the output is `ub`.  F2: a function with two definitions of one id, which `hPre` rejects
(the old check skipped it for an unchanged function). -/

def f1Pre : String := "
func private %g() -> objref<i256> {
    block0:
        v0.objref<[i256; 2]> = obj.alloc [i256; 2];
        v1.objref<i256> = obj.index v0 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;
        return v1;
}

func private %main() {
    block0:
        v0.*i256 = alloca i256;
        mstore v0 42.i256 i256;
        v1.i256 = call %g;
        v2.i256 = add v0 v1;
        v3.i256 = sub v2 v1;
        v4.i256 = mload v3 i256;
        return;
}
"

def f1Post : String := "
func private %g() -> *i256 {
    block0:
        v0.*[i256; 2] = alloca [i256; 2];
        v1.*i256 = gep v0 0.i64 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;
        return v1;
}

func private %main() {
    block0:
        v0.*i256 = alloca i256;
        mstore v0 42.i256 i256;
        v1.i256 = call %g;
        v2.i256 = add v0 v1;
        v3.i256 = sub v2 v1;
        v4.i256 = mload v3 i256;
        return;
}
"

#guard rejects "main" "a call's arguments or results differ in type from the callee's" [] [] f1Pre f1Post
-- the callee's result declared at its own type, but used at an integer: the variable is a reference, and
-- `add` of it is refused
#guard rejects "main" "a reference or an enum in an instruction the pass does not lower" [] []
  (replaceOnce f1Pre "v1.i256 = call %g;" "v1.objref<i256> = call %g;")
  (replaceOnce f1Post "v1.i256 = call %g;" "v1.*i256 = call %g;")
-- a call with the wrong number of arguments to a callee with a plain signature
#guard rejects "main" "a call's argument count is not the callee's parameter count" [] []
  "func private %h(v0.i256) -> i256 {\n    block0:\n        return v0;\n}\n
func private %main() {\n    block0:\n        v1.i256 = call %h;\n        return;\n}\n"
  "func private %h(v0.i256) -> i256 {\n    block0:\n        return v0;\n}\n
func private %main() {\n    block0:\n        v1.i256 = call %h;\n        return;\n}\n"

def f2 : String := "
func private %bad(v0.i256, v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 v0;
        return v1;
}
"

-- an unchanged function with a duplicate definition
#guard rejects "bad" "the input is not in strict SSA form" [] [] f2 f2
#guard rejects "bad" "the input is not in strict SSA form" [] []
  "func private %bad(v0.i256, v0.objref<i256>) -> i256 {\n    block0:\n        v1.i256 = add v0 v0;\n        return v1;\n}\n"
  "func private %bad(v0.i256, v0.*i256) -> i256 {\n    block0:\n        v1.i256 = add v0 v0;\n        return v1;\n}\n"
-- the same over a struct table that holds a reference: a function that takes the struct by value is refused
#guard why rTypes rTypes
  "func private %bad(v0.i256, v0.@R) -> i256 {\n    block0:\n        v1.i256 = extract_value v0 0.i256;\n        return v1;\n}\n"
  "func private %bad(v0.i256, v0.@R) -> i256 {\n    block0:\n        v1.i256 = extract_value v0 0.i256;\n        return v1;\n}\n"
  == some "bad: an aggregate holds a reference, or a type names an enum the pass does not lower"

/-! ## Real sections (corpus v18, `-O0`)

Every function of the runtime and init sections of the fixtures, around the step: the pairs the step
lists and the others. -/

def fixtureDir : String := "Fe/Sonatina/Stage3/Place/Tests/"

#eval show IO Unit from do
  for (file, objs) in [("FeCodeScalar", 3), ("FeConstant", 1), ("FeERC20", 25), ("WETH9", 1)] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut withObj := 0
      for st in secs do
        if st.changed.isEmpty then continue
        let r := reportSec st
        withObj := withObj + r.withObjects
        unless r.ok do
          throw (IO.userError s!"{file} {st.name}: {r.declsErr} {r.refused} {r.uRefused} {r.notRead}")
      IO.println s!"{file}: {withObj} functions with objects"
      unless withObj ≥ objs do throw (IO.userError s!"{file}: {withObj} functions with objects")
  -- the heap sites and the stores of references are refused, each for its own reason (`Snapshot`'s heap site is in its
  -- constructor; corpus v22 puts `NestedMsgReceiver`'s object, which this checked before, on the stack)
  let heap ← IO.FS.readFile s!"{fixtureDir}Snapshot.O0.sidecar.json"
  match sectionsOf heap with
  | .error e => throw (IO.userError e)
  | .ok secs =>
    let rs := secs.map fun st => (reportSec st).refused.map (·.2)
    unless rs.flatten.contains "an object allocated in the heap" do throw (IO.userError "no heap refusal")
  let store ← IO.FS.readFile s!"{fixtureDir}Store.O0.sidecar.json"
  match sectionsOf store with
  | .error e => throw (IO.userError e)
  | .ok secs =>
    let rs := (secs.map fun st => (reportSec st).refused.map (·.2)).flatten
    unless rs.contains "an object allocated in the heap" && rs.length ≥ 7 do throw (IO.userError "Store")
  -- an enum: the section's struct table gains the struct each enum becomes, and the step is accepted
  let enum ← IO.FS.readFile s!"{fixtureDir}Identity.O0.sidecar.json"
  match sectionsOf enum with
  | .error e => throw (IO.userError e)
  | .ok secs =>
    let rs := secs.filter fun st => !(st.changed.isEmpty)
    unless rs.any fun st => (reportSec st).lowered > 0 && (reportSec st).ok do
      throw (IO.userError "Identity")

/-! ### Mutants of the real pairs

In each changed function of the real sections that has an object instruction, the output's text with
the first `alloca` of another type, the first `gep`'s leading index changed, the first `mload` or `mstore` at
another type, and the first parameter of another type: none of the mutants is accepted. -/

/-- The lines with `f` applied to the first line it changes. -/
def mutateFirst (text : String) (f : String → Option String) : Option String :=
  let ls := text.splitOn "\n"
  let rec go : List String → Option (List String)
    | [] => none
    | l :: rest => match f l with
      | some l' => some (l' :: rest)
      | none => (go rest).map (l :: ·)
  (go ls).map ("\n".intercalate)

def mutants (text : String) : List String :=
  let alloca := mutateFirst text fun l =>
    if (l.splitOn " = alloca ").length == 2 then
      match l.splitOn " = alloca " with
      | [a, _] => some (a ++ " = alloca i128;") | _ => none
    else none
  let gep := mutateFirst text fun l =>
    if (l.splitOn " = gep ").length == 2 && (l.splitOn " 0.i64 ").length == 2 then
      some (l.replace " 0.i64 " " 1.i64 ")
    else none
  let mload := mutateFirst text fun l =>
    if (l.splitOn " = mload ").length == 2 then
      match l.splitOn " " |>.reverse with
      | _ :: rest => some (" ".intercalate (("i128;" :: rest).reverse))
      | [] => none
    else none
  let mstore := mutateFirst text fun l =>
    if (l.dropWhile (· == ' ')).startsWith "mstore " then
      match l.splitOn " " |>.reverse with
      | _ :: rest => some (" ".intercalate (("i128;" :: rest).reverse))
      | [] => none
    else none
  let param := mutateFirst text fun l =>
    if l.startsWith "func " && (l.splitOn "(v").length ≥ 2 && (l.splitOn ".*").length ≥ 2 then
      match l.splitOn ".*" with
      | a :: b :: more =>
        match b.splitOn "," with
        | _ :: tail => some (".*".intercalate (a :: ((",".intercalate ("i128" :: tail)) :: more)))
        | [] => none
      | _ => none
    else none
  [alloca, gep, mload, mstore, param].filterMap id

#eval show IO Unit from do
  for file in ["FeCodeScalar", "FeERC20"] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut count := 0
      for st in secs do
        if st.changed.isEmpty then continue
        for (n, t) in st.after do
          if !st.changed.contains n then continue
          if !(st.before.any fun (m, u) => m == n && (u.splitOn "obj.").length > 1) then continue
          for t' in mutants t do
            if t' == t then continue
            let st' := { st with after := st.after.map fun (m, u) => if m == n then (m, t') else (m, u) }
            let r := reportSec st'
            count := count + 1
            if !(r.refused.any (·.1 == n)) && !(r.notRead.any (·.1 == n)) then
              throw (IO.userError s!"{file} {st.name} {n}: a mutant is accepted:\n{t'}")
      IO.println s!"{file}: {count} mutants, none accepted"
      unless count ≥ 20 do throw (IO.userError s!"{file}: {count} mutants")

/-! ## The kernel decides a pair

A function as the pass rewrote it: an allocation, projections, a store and loads through a struct of
two words, with the functions before the pass put back.  The mutants are refused. -/

def kStructs : List (String × List Ty) := [("S", [.int 256, .int 256])]

def kMain : HFunc := ⟨"main", [], [], [⟨0, [], [], .base .evmStop⟩]⟩

def kFPre : HFunc :=
  ⟨"f", [(0, .objRef (.struct "S")), (1, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(2, .objRef (.struct "S"))], .objAlloc (.struct "S")⟩,
       ⟨[(3, .objRef (.int 256))], .objProj (.struct "S") (.var 2) [.imm 256 1]⟩,
       ⟨[], .objStore (.int 256) (.var 3) (.var 1)⟩,
       ⟨[(4, .objRef (.int 256))], .objProj (.struct "S") (.var 0) [.imm 256 0]⟩,
       ⟨[(5, .int 256)], .objLoad (.int 256) (.var 4)⟩,
       ⟨[(6, .int 256)], .objLoad (.int 256) (.var 3)⟩,
       ⟨[(7, .int 256)], .base (.bin .add (.var 5) (.var 6))⟩],
      .base (.ret [.var 7])⟩]⟩

def kFPostBody : List HStmt :=
  [⟨[(2, .ptr (.struct "S"))], .base (.alloca (.struct "S"))⟩,
   ⟨[(3, .ptr (.int 256))], .gep (.ptr (.struct "S")) (.var 2) [.imm 64 0, .imm 256 1]⟩,
   ⟨[], .base (.mstore (.var 3) (.var 1) (.int 256))⟩,
   ⟨[(4, .ptr (.int 256))], .gep (.ptr (.struct "S")) (.var 0) [.imm 64 0, .imm 256 0]⟩,
   ⟨[(5, .int 256)], .base (.mload (.var 4) (.int 256))⟩,
   ⟨[(6, .int 256)], .base (.mload (.var 3) (.int 256))⟩,
   ⟨[(7, .int 256)], .base (.bin .add (.var 5) (.var 6))⟩]

def kFPost : HFunc :=
  ⟨"f", [(0, .ptr (.struct "S")), (1, .int 256)], [.int 256],
    [⟨0, [], kFPostBody, .base (.ret [.var 7])⟩]⟩

def kSec (f : HFunc) : HSection := ⟨⟨kStructs, [kMain, f], none, []⟩, "main", []⟩

theorem kernel_secCheckUpdate : secCheckUpdate (kSec kFPost) [kFPre] none = true := by
  decide +kernel

theorem kernel_checkUpdate : checkUpdate ⟨kSec kFPost, kSec kFPost⟩ ⟨⟨[kFPre], [kFPre]⟩, none, none⟩ = true := by
  decide +kernel

/-- The pair `kFPre`, `kFPost` is a refinement, with no hypothesis but the kernel's decision of the check. -/
theorem kernel_refines : ObjRefines ((⟨⟨[kFPre], [kFPre]⟩, none, none⟩ : Early.Head.DChanged).before ⟨kSec kFPost, kSec kFPost⟩)
    ⟨kSec kFPost, kSec kFPost⟩ :=
  checkUpdate_sound kernel_checkUpdate

/-- The allocation is of another type: refused. -/
example : secCheckUpdate (kSec { kFPost with blocks := [⟨0, [],
    ⟨[(2, .ptr (.int 256))], .base (.alloca (.int 256))⟩ :: kFPostBody.tail, .base (.ret [.var 7])⟩] })
    [kFPre] none = false := by decide +kernel

/-- The projection takes the other field: refused. -/
example : secCheckUpdate (kSec { kFPost with blocks := [⟨0, [],
    kFPostBody.take 1 ++ ⟨[(3, .ptr (.int 256))], .gep (.ptr (.struct "S")) (.var 2) [.imm 64 0, .imm 256 0]⟩ ::
      kFPostBody.drop 2, .base (.ret [.var 7])⟩] }) [kFPre] none = false := by
  decide +kernel

/-- The load is at another type: refused. -/
example : secCheckUpdate (kSec { kFPost with blocks := [⟨0, [],
    kFPostBody.take 4 ++ ⟨[(5, .int 256)], .base (.mload (.var 4) (.int 128))⟩ :: kFPostBody.drop 5,
    .base (.ret [.var 7])⟩] }) [kFPre] none = false := by decide +kernel

/-- The signature keeps the `objref`: refused. -/
example : secCheckUpdate (kSec { kFPost with params := [(0, .objRef (.struct "S")), (1, .int 256)] })
    [kFPre] none = false := by decide +kernel

/-! ### Review 79, in the kernel

The sections of F1 as terms, and the checker the soundness theorem is about, evaluated by the kernel:
neither the pair nor its update form is accepted, so `secRefines_of_whySec` is not applied to it. -/

def bigIdx : Nat := 2 ^ 251

def kGPre : HFunc :=
  ⟨"g", [], [.objRef (.int 256)],
    [⟨0, [],
      [⟨[(0, .objRef (.array (.int 256) 2))], .objAlloc (.array (.int 256) 2)⟩,
       ⟨[(1, .objRef (.int 256))], .objIndex (.array (.int 256) 2) (.var 0) (.imm 256 bigIdx)⟩],
      .base (.ret [.var 1])⟩]⟩

def kGPost : HFunc :=
  ⟨"g", [], [.ptr (.int 256)],
    [⟨0, [],
      [⟨[(0, .ptr (.array (.int 256) 2))], .base (.alloca (.array (.int 256) 2))⟩,
       ⟨[(1, .ptr (.int 256))], .gep (.ptr (.array (.int 256) 2)) (.var 0) [.imm 64 0, .imm 256 bigIdx]⟩],
      .base (.ret [.var 1])⟩]⟩

def kMainF1 : HFunc :=
  ⟨"main", [], [],
    [⟨0, [],
      [⟨[(0, .ptr (.int 256))], .base (.alloca (.int 256))⟩,
       ⟨[], .base (.mstore (.var 0) (.imm 256 42) (.int 256))⟩,
       ⟨[(1, .int 256)], .base (.call "g" [])⟩,
       ⟨[(2, .int 256)], .base (.bin .add (.var 0) (.var 1))⟩,
       ⟨[(3, .int 256)], .base (.bin .sub (.var 2) (.var 1))⟩,
       ⟨[(4, .int 256)], .base (.mload (.var 3) (.int 256))⟩],
      .base .evmStop⟩]⟩

def kSecF1 (g : HFunc) : HSection := ⟨⟨[], [g, kMainF1], none, []⟩, "main", []⟩

/-- F1: the pair is refused, at `main`, as a call that changes a type. -/
theorem f1_not_accepted : whySec (kSecF1 kGPre) (kSecF1 kGPost) =
    some "main: a call's arguments or results differ in type from the callee's" := by
  decide +kernel

theorem f1_not_accepted_update : secCheckUpdate (kSecF1 kGPost) [kGPre] none = false := by
  decide +kernel

/-- F2: a function with two definitions of an id is refused, changed or not. -/
def kBad : HFunc :=
  ⟨"bad", [(0, .int 256), (0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.bin .add (.var 0) (.var 0))⟩], .base (.ret [.var 1])⟩]⟩

theorem f2_not_accepted :
    whySec ⟨⟨[], [kMain, kBad], none, []⟩, "main", []⟩ ⟨⟨[], [kMain, kBad], none, []⟩, "main", []⟩ =
      some "bad: the input is not in strict SSA form" := by
  decide +kernel

end Fe.Sonatina.Stage3.Place.ObjLower.Tests
