import Fe.Sonatina.Stage3.Steps.ObjByvalRead

/-!
# Tests of the by-value object ABI checker (`s3/s4b`)

`ObjByval.whySec` on hand-written sections (in the IR text syntax, read by the handover reader), one
for each mode of the pass (a by-value parameter loaded, folded or unused; a hidden output stored or
folded; a call with copies and loads), and a rejected mutant of each condition, each for the reason it
should be; and on the real sections of the fixtures (`MultiToken` and `Probe`: modes S, L and F; `Paymaster` and `Bn254Add`:
plan types that hold an enum), with mutants of their pairs.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval.Tests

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

def pTypes : List String := ["type @P = {i256, i256};", "type @Q = {i256, i256, i256};"]

/-! ## A by-value parameter loaded, a hidden output stored, a call with a used result -/

def preA : String := "
func private %callee(v0.@P, v1.i256) -> @P {
    block0:
        v2.i256 = extract_value v0 0.i256;
        v3.i256 = add v2 v1;
        v4.@P = agg.make @P v3 v2;
        return v4;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v1.@P = call %callee v0 7.i256;
        v2.i256 = extract_value v1 1.i256;
        evm_stop;
}
"

def postA : String := "
func private %callee(v10.objref<@P>, v11.objref<@P>, v1.i256) {
    block0:
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        v3.i256 = add v2 v1;
        v4.@P = agg.make @P v3 v2;
        obj.store v10 v4;
        return;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v13.objref<@P> = obj.alloc @P;
        v14.objref<@P> = obj.alloc @P;
        obj.store v14 v0;
        call %callee v13 v14 7.i256;
        v15.@P = obj.load v13;
        v2.i256 = extract_value v15 1.i256;
        evm_stop;
}
"

#guard accepts pTypes preA postA
-- the by-value parameter is not loaded (its uses name nothing)
#guard rejects "callee" "a statement differs" pTypes preA
  (replaceOnce postA "        v12.@P = obj.load v11;\n" "")
-- loaded at another type
#guard rejects "callee" "the entry block does not start with the loads of the by-value parameters" pTypes preA
  (replaceOnce postA "v12.@P = obj.load v11;" "v12.@Q = obj.load v11;")
-- the hidden output is never stored
#guard rejects "callee" "the returns' stores are not those of the plan" pTypes preA
  (replaceOnce postA "        obj.store v10 v4;\n" "")
-- stored with the wrong value, to the wrong block, at the wrong type
#guard rejects "callee" "the returns' stores are not those of the plan" pTypes preA
  (replaceOnce postA "obj.store v10 v4;" "obj.store v10 v12;")
#guard rejects "callee" "the returns' stores are not those of the plan" pTypes preA
  (replaceOnce postA "obj.store v10 v4;" "obj.store v11 v4;")
-- the parameter the output uses is not the load's result
#guard rejects "callee" "a statement differs" pTypes preA
  (replaceOnce postA "v2.i256 = extract_value v12 0.i256;" "v2.i256 = extract_value v4 0.i256;")
-- the call allocates the hidden output at another type, does not copy the argument, copies another value,
-- passes the blocks the other way round, passes another direct argument, loads at another type, does
-- not load a used result
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "v13.objref<@P> = obj.alloc @P;" "v13.objref<@Q> = obj.alloc @Q;")
#guard rejects "main" "a call's arguments differ in number from the callee's" pTypes preA
  (replaceOnce postA "        obj.store v14 v0;\n" "")
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "obj.store v14 v0;" "obj.store v14 v13;")
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "call %callee v13 v14 7.i256;" "call %callee v14 v13 7.i256;")
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "call %callee v13 v14 7.i256;" "call %callee v13 v14 8.i256;")
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "v15.@P = obj.load v13;" "v15.@Q = obj.load v13;")
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "        v15.@P = obj.load v13;\n        v2.i256 = extract_value v15 1.i256;\n"
    "        v2.i256 = extract_value v0 1.i256;\n")
-- the load of the other block
#guard rejects "main" "the window of a call is not the plan's" pTypes preA
  (replaceOnce postA "v15.@P = obj.load v13;" "v15.@P = obj.load v14;")
-- the result is used under the old name
#guard rejects "main" "a statement differs" pTypes preA
  (replaceOnce postA "extract_value v15 1.i256" "extract_value v13 1.i256")

/-! ## A direct and a hidden result, the hidden one unused -/

def preB : String := "
func private %mk2(v0.i256) -> (i256, @P) {
    block0:
        v1.@P = agg.make @P v0 v0;
        return (v0, v1);
}

func private %main() {
    block0:
        (v1.i256, v2.@P) = call %mk2 5.i256;
        v3.i256 = add v1 v1;
        evm_stop;
}
"

def postB : String := "
func private %mk2(v10.objref<@P>, v0.i256) -> i256 {
    block0:
        v1.@P = agg.make @P v0 v0;
        obj.store v10 v1;
        return v0;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        v12.i256 = call %mk2 v11 5.i256;
        v3.i256 = add v12 v12;
        evm_stop;
}
"

#guard accepts pTypes preB postB
-- M1: an unused result declared at another type than the callee's result
#guard rejects "main" "a call's results differ in type from the callee's" pTypes
  (replaceOnce preB "v2.@P) = call" "v2.@Q) = call") postB
-- the direct result's alias is not the new call's
#guard rejects "main" "a statement differs" pTypes preB
  (replaceOnce postB "add v12 v12" "add v11 v12")
-- the hidden output is not stored, or the wrong value is returned
#guard rejects "mk2" "the returns' stores are not those of the plan" pTypes preB
  (replaceOnce postB "        obj.store v10 v1;\n" "")
#guard rejects "mk2" "a return differs" pTypes preB
  (replaceOnce postB "return v0;" "return v1;")

/-! ## A by-value parameter folded, one loaded, one unused; three copies at the call -/

def preC : String := "
func private %f(v0.@P, v1.@P, v2.@P) -> i256 {
    block0:
        v3.objref<@P> = obj.alloc @P;
        v4.objref<i256> = obj.alloc i256;
        obj.store v3 v0;
        v5.objref<i256> = obj.proj v3 0.i256;
        obj.store v5 99.i256;
        v6.@P = obj.load v3;
        v7.i256 = extract_value v6 0.i256;
        v8.i256 = extract_value v1 1.i256;
        v9.i256 = add v7 v8;
        return v9;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v1.i256 = call %f v0 v0 v0;
        evm_stop;
}
"

def postC : String := "
func private %f(v20.objref<@P>, v21.objref<@P>, v22.objref<@P>) -> i256 {
    block0:
        v23.@P = obj.load v21;
        v4.objref<i256> = obj.alloc i256;
        v5.objref<i256> = obj.proj v20 0.i256;
        obj.store v5 99.i256;
        v6.@P = obj.load v20;
        v7.i256 = extract_value v6 0.i256;
        v8.i256 = extract_value v23 1.i256;
        v9.i256 = add v7 v8;
        return v9;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v30.objref<@P> = obj.alloc @P;
        obj.store v30 v0;
        v31.objref<@P> = obj.alloc @P;
        obj.store v31 v0;
        v32.objref<@P> = obj.alloc @P;
        obj.store v32 v0;
        v33.i256 = call %f v30 v31 v32;
        evm_stop;
}
"

#guard accepts pTypes preC postC
-- M2: one block passed for two by-value parameters
#guard rejects "main" "the window of a call is not the plan's" pTypes preC
  (replaceOnce postC "call %f v30 v31 v32;" "call %f v30 v30 v32;")
-- M6: the folded root is used before the parameter is stored in it
#guard rejects "f" "an entry fold is not of the shape the pass folds" pTypes
  (replaceOnce preC "        obj.store v3 v0;\n        v5.objref<i256> = obj.proj v3 0.i256;\n"
    "        v5.objref<i256> = obj.proj v3 0.i256;\n        obj.store v3 v0;\n")
  (replaceOnce postC "        v5.objref<i256> = obj.proj v20 0.i256;\n" "        v5.objref<i256> = obj.proj v20 0.i256;\n")
-- the parameter is used besides its store
#guard rejects "f" "a statement uses a parameter an entry fold deleted" pTypes
  (replaceOnce preC "v9.i256 = add v7 v8;" "v9.i256 = add v7 v8;\n        v10.@P = agg.make @P v9 v9;\n        v11.i256 = extract_value v0 0.i256;")
  (replaceOnce postC "v9.i256 = add v7 v8;" "v9.i256 = add v7 v8;\n        v10.@P = agg.make @P v9 v9;\n        v11.i256 = extract_value v0 0.i256;")
-- the fold deletes the store but keeps its root's allocation, or the reverse
#guard rejects "f" "a statement differs" pTypes preC
  (replaceOnce postC "        v4.objref<i256> = obj.alloc i256;\n" "        v3.objref<@P> = obj.alloc @P;\n        v4.objref<i256> = obj.alloc i256;\n")
-- the parameter said unused is used: its use names nothing in the output
#guard rejects "f" "a statement differs" pTypes
  (replaceOnce preC "v8.i256 = extract_value v1 1.i256;" "v8.i256 = extract_value v2 1.i256;")
  postC

/-! ## A hidden output folded -/

def preD : String := "
func private %mkr(v0.i256) -> @P {
    block0:
        v1.objref<@P> = obj.alloc @P;
        v2.objref<i256> = obj.proj v1 0.i256;
        obj.store v2 v0;
        v3.objref<i256> = obj.proj v1 1.i256;
        obj.store v3 v0;
        v4.@P = obj.load v1;
        return v4;
}

func private %main() {
    block0:
        v1.@P = call %mkr 3.i256;
        v2.i256 = extract_value v1 0.i256;
        evm_stop;
}
"

def postD : String := "
func private %mkr(v10.objref<@P>, v0.i256) {
    block0:
        v2.objref<i256> = obj.proj v10 0.i256;
        obj.store v2 v0;
        v3.objref<i256> = obj.proj v10 1.i256;
        obj.store v3 v0;
        v4.@P = obj.load v10;
        return;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        call %mkr v11 3.i256;
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        evm_stop;
}
"

#guard accepts pTypes preD postD
-- M5: a store after the load, before the return
#guard rejects "mkr" "a folded hidden output is not loaded by the last statements of the block" pTypes
  (replaceOnce preD "        v4.@P = obj.load v1;\n        return v4;" "        v4.@P = obj.load v1;\n        obj.store v2 v0;\n        return v4;")
  (replaceOnce postD "        v4.@P = obj.load v10;\n        return;" "        v4.@P = obj.load v10;\n        obj.store v2 v0;\n        return;")
-- the folded output is also stored
#guard rejects "mkr" "a statement differs" pTypes preD
  (replaceOnce postD "        v4.@P = obj.load v10;\n        return;" "        v4.@P = obj.load v10;\n        obj.store v10 v4;\n        return;")
-- the allocation of the root is kept
#guard rejects "mkr" "a statement differs" pTypes preD
  (replaceOnce postD "        v2.objref<i256> = obj.proj v10 0.i256;" "        v1.objref<@P> = obj.alloc @P;\n        v2.objref<i256> = obj.proj v10 0.i256;")
-- the root is projected, not the hidden output
#guard rejects "mkr" "a statement differs" pTypes preD
  (replaceOnce postD "obj.proj v10 1.i256" "obj.proj v10 0.i256")

-- M3: the root is allocated in a loop
def preL : String := "
func private %mkl(v0.i256) -> @P {
    block0:
        jump block1;

    block1:
        v1.objref<@P> = obj.alloc @P;
        v2.objref<i256> = obj.proj v1 0.i256;
        obj.store v2 v0;
        v3.i1 = lt v0 5.i256;
        br v3 block1 block2;

    block2:
        v4.@P = obj.load v1;
        return v4;
}

func private %main() {
    block0:
        v1.@P = call %mkl 3.i256;
        v2.i256 = extract_value v1 0.i256;
        evm_stop;
}
"

def postL : String := "
func private %mkl(v10.objref<@P>, v0.i256) {
    block0:
        jump block1;

    block1:
        v2.objref<i256> = obj.proj v10 0.i256;
        obj.store v2 v0;
        v3.i1 = lt v0 5.i256;
        br v3 block1 block2;

    block2:
        v4.@P = obj.load v10;
        return;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        call %mkl v11 3.i256;
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        evm_stop;
}
"

#guard rejects "mkl" "a return fold is not of the shape the pass folds" pTypes preL postL
-- M4: a call before the allocation
def preK : String := "
func private %mkk(v0.i256) -> @P {
    block0:
        v5.i256 = call %other v0;
        v1.objref<@P> = obj.alloc @P;
        v2.objref<i256> = obj.proj v1 0.i256;
        obj.store v2 v5;
        v4.@P = obj.load v1;
        return v4;
}

func private %other(v0.i256) -> i256 {
    block0:
        return v0;
}

func private %main() {
    block0:
        v1.@P = call %mkk 3.i256;
        v2.i256 = extract_value v1 0.i256;
        evm_stop;
}
"

def postK : String := "
func private %mkk(v10.objref<@P>, v0.i256) {
    block0:
        v5.i256 = call %other v0;
        v2.objref<i256> = obj.proj v10 0.i256;
        obj.store v2 v5;
        v4.@P = obj.load v10;
        return;
}

func private %other(v0.i256) -> i256 {
    block0:
        return v0;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        call %mkk v11 3.i256;
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        evm_stop;
}
"

#guard rejects "mkk" "a return fold is not of the shape the pass folds" pTypes preK postK

/-! ## Types that hold an enum

A struct that holds an enum (`@W`) or an enum (`@E`) is passed by object like an aggregate of raw values.  The reader
gives an `obj.store` at such a type the instruction `objStoreV`, whose cells have poison for the inactive payload, and
the pass's copies and hidden-output stores are read so.  A pair that stores with `objStore` at such a type is no
window of the plan. -/

def vTypes : List String :=
  ["type @E = enum {", "#A(i256),", "#B,", "};", "type @W = {i256, @E};"]

def preV : String := "
func private %mk(v0.i256) -> @W {
    block0:
        v1.@E = enum.make @E #A v0;
        v2.@W = agg.make @W v0 v1;
        return v2;
}

func private %get(v0.@W, v1.i256) -> i256 {
    block0:
        v2.i256 = extract_value v0 0.i256;
        v3.i256 = add v2 v1;
        return v3;
}

func private %mkE(v0.i256) -> @E {
    block0:
        v1.@E = enum.make @E #A v0;
        return v1;
}

func private %main() {
    block0:
        v0.@W = call %mk 3.i256;
        v1.i256 = call %get v0 4.i256;
        v2.@E = call %mkE v1;
        v3.i1 = enum.is_variant v2 #B;
        evm_stop;
}
"

def postV : String := "
func private %mk(v10.objref<@W>, v0.i256) {
    block0:
        v1.@E = enum.make @E #A v0;
        v2.@W = agg.make @W v0 v1;
        obj.store v10 v2;
        return;
}

func private %get(v10.objref<@W>, v1.i256) -> i256 {
    block0:
        v12.@W = obj.load v10;
        v2.i256 = extract_value v12 0.i256;
        v3.i256 = add v2 v1;
        return v3;
}

func private %mkE(v10.objref<@E>, v0.i256) {
    block0:
        v1.@E = enum.make @E #A v0;
        obj.store v10 v1;
        return;
}

func private %main() {
    block0:
        v20.objref<@W> = obj.alloc @W;
        call %mk v20 3.i256;
        v21.@W = obj.load v20;
        v22.objref<@W> = obj.alloc @W;
        obj.store v22 v21;
        v23.i256 = call %get v22 4.i256;
        v24.objref<@E> = obj.alloc @E;
        call %mkE v24 v23;
        v25.@E = obj.load v24;
        v3.i1 = enum.is_variant v25 #B;
        evm_stop;
}
"

-- a struct that holds an enum and an enum, each as a hidden output, as a by-value parameter and as an argument
#guard accepts vTypes preV postV
-- a hidden output of such a type that is not stored, or is stored the wrong value
#guard rejects "mk" "the returns' stores are not those of the plan" vTypes preV
  (replaceOnce postV "        obj.store v10 v2;\n        return;\n}\n\nfunc private %get" "        return;\n}\n\nfunc private %get")
#guard rejects "mkE" "the returns' stores are not those of the plan" vTypes preV
  (replaceOnce postV "obj.store v10 v1;" "obj.store v10 v10;")
-- a by-value parameter that is not loaded, or loaded at another type
#guard rejects "get" "a statement differs" vTypes preV
  (replaceOnce postV "        v12.@W = obj.load v10;\n" "")
#guard rejects "get" "the entry block does not start with the loads of the by-value parameters" vTypes preV
  (replaceOnce postV "v12.@W = obj.load v10;" "v12.@E = obj.load v10;")
-- the copy of an argument is not stored, or a hidden output is allocated at another type
#guard rejects "main" "the window of a call is not the plan's" vTypes preV
  (replaceOnce postV "        obj.store v22 v21;\n" "")
#guard rejects "main" "the window of a call is not the plan's" vTypes preV
  (replaceOnce postV "v24.objref<@E> = obj.alloc @E;" "v24.objref<@W> = obj.alloc @W;")
-- the output's stores are `obj.store` at a type that holds an enum, which H reads as `objStoreV`: a store the
-- reader would read as `objStore` is no window of the plan
def withStore (S : HSection) (fn : String) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.map fun f =>
    if f.name == fn then
      { f with blocks := f.blocks.map fun b => { b with body := b.body.map fun s =>
        match s.inst with
        | .objStoreV ty o v => { s with inst := .objStore ty o v }
        | _ => s } }
    else f } }

#guard whySec (sec vTypes preV) (withStore (sec vTypes postV) "mk") == some "mk: the returns' stores are not those of the plan"
#guard whySec (sec vTypes preV) (withStore (sec vTypes postV) "mkE") == some "mkE: the returns' stores are not those of the plan"
#guard whySec (sec vTypes preV) (withStore (sec vTypes postV) "main") == some "main: the window of a call is not the plan's"
-- a function the pass keeps may store at such a type
def preK2 : String := "
func private %main() {
    block0:
        v1.objref<@W> = obj.alloc @W;
        v2.@E = enum.make @E #B;
        v3.@W = agg.make @W 5.i256 v2;
        obj.store v1 v3;
        v4.@W = obj.load v1;
        evm_stop;
}
"
#guard accepts vTypes preK2 preK2
-- a type that no value has is no plan type: an aggregate that holds a `constref`
#guard rejects "f" "a type passed by object is not an aggregate or enum of H's value types that spans a cell"
  ["type @C = {i256, constref<i256>};"]
  "func private %f(v0.@C) -> i256 {\n    block0:\n        return 1.i256;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"
  "func private %f(v1.objref<@C>) -> i256 {\n    block0:\n        return 1.i256;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"

/-! ## Review 85: recursion, an out-of-range index on a folded root -/

-- 1.3: a function with a folded hidden output calls itself after the allocation of the root
def preRecR : String := "
func private %mkr(v0.i256) -> @P {
    block0:
        v1.objref<@P> = obj.alloc @P;
        v2.objref<i256> = obj.proj v1 0.i256;
        obj.store v2 v0;
        v3.objref<i256> = obj.proj v1 1.i256;
        obj.store v3 v0;
        v5.@P = call %mkr v0;
        v6.i256 = extract_value v5 0.i256;
        obj.store v2 v6;
        v4.@P = obj.load v1;
        return v4;
}

func private %main() {
    block0:
        v1.@P = call %mkr 3.i256;
        v2.i256 = extract_value v1 0.i256;
        evm_stop;
}
"

def postRecR : String := "
func private %mkr(v10.objref<@P>, v0.i256) {
    block0:
        v2.objref<i256> = obj.proj v10 0.i256;
        obj.store v2 v0;
        v3.objref<i256> = obj.proj v10 1.i256;
        obj.store v3 v0;
        v11.objref<@P> = obj.alloc @P;
        call %mkr v11 v0;
        v15.@P = obj.load v11;
        v6.i256 = extract_value v15 0.i256;
        obj.store v2 v6;
        v4.@P = obj.load v10;
        return;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        call %mkr v11 3.i256;
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        evm_stop;
}
"

#guard accepts pTypes preRecR postRecR

-- 1.3: a function with an entry fold calls itself after the store of the parameter
def preRecF : String := "
func private %f(v0.@P) -> i256 {
    block0:
        v3.objref<@P> = obj.alloc @P;
        obj.store v3 v0;
        v8.i256 = add 1.i256 2.i256;
        v6.@P = obj.load v3;
        v7.i256 = call %f v6;
        return v7;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v1.i256 = call %f v0;
        evm_stop;
}
"

def postRecF : String := "
func private %f(v20.objref<@P>) -> i256 {
    block0:
        v8.i256 = add 1.i256 2.i256;
        v6.@P = obj.load v20;
        v30.objref<@P> = obj.alloc @P;
        obj.store v30 v6;
        v37.i256 = call %f v30;
        return v37;
}

func private %main() {
    block0:
        v0.@P = agg.make @P 1.i256 2.i256;
        v30.objref<@P> = obj.alloc @P;
        obj.store v30 v0;
        v31.i256 = call %f v30;
        evm_stop;
}
"

#guard accepts pTypes preRecF postRecF

-- 1.4: an `obj.index` out of range on the root of an entry fold: the index runs after the store, where the
-- input's block and the output's have one address
def preIdx : String := "
func private %g(v0.[i256; 2]) -> i256 {
    block0:
        v1.objref<[i256; 2]> = obj.alloc [i256; 2];
        obj.store v1 v0;
        v2.objref<i256> = obj.index v1 5.i256;
        v3.i256 = obj.load v2;
        return v3;
}

func private %main() {
    block0:
        evm_stop;
}
"

def postIdx : String := "
func private %g(v20.objref<[i256; 2]>) -> i256 {
    block0:
        v2.objref<i256> = obj.index v20 5.i256;
        v3.i256 = obj.load v2;
        return v3;
}

func private %main() {
    block0:
        evm_stop;
}
"

#guard accepts [] preIdx postIdx
-- ... not before it
#guard rejects "g" "an entry fold is not of the shape the pass folds" []
  (replaceOnce preIdx "        obj.store v1 v0;\n        v2.objref<i256> = obj.index v1 5.i256;\n"
    "        v2.objref<i256> = obj.index v1 5.i256;\n        obj.store v1 v0;\n")
  postIdx

/-! ## Unchanged functions, the entry, the types -/

-- M7: a caller of a planned function that the pass left as it was
#guard rejects "main" "an unchanged function calls a planned one" pTypes preD
  (replaceOnce postD "        v11.objref<@P> = obj.alloc @P;\n        call %mkr v11 3.i256;\n        v12.@P = obj.load v11;\n        v2.i256 = extract_value v12 0.i256;\n"
    "        v1.@P = call %mkr 3.i256;\n        v2.i256 = extract_value v1 0.i256;\n")
-- M8: the entry takes a by-value parameter
def preE : String := "
func private %main(v0.@P) {
    block0:
        evm_stop;
}
"
def postE : String := "
func private %main(v1.objref<@P>) {
    block0:
        evm_stop;
}
"
#guard why pTypes preE postE == some "the entry's signature changes"
-- a type passed by object that is not an aggregate
#guard why pTypes
  "func private %f(v0.i256) -> i256 {\n    block0:\n        return v0;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"
  "func private %f(v1.objref<i256>) -> i256 {\n    block0:\n        v2.i256 = obj.load v1;\n        return v2;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"
  == some "f: a type passed by object is not an aggregate or enum of H's value types that spans a cell"
-- the section with no change
#guard accepts pTypes preA preA
-- the hidden output not first
#guard why pTypes preB
  (replaceOnce postB "%mk2(v10.objref<@P>, v0.i256) -> i256" "%mk2(v0.i256, v10.objref<@P>) -> i256")
  == some "mk2: the signature is not the input's through hidden outputs and by-value parameters"

/-! ## Review 85: zero-sized types, exact statements, non-dominated roots, shared ids -/

def eTypes : List String := ["type @E = {};", "type @P = {i256, i256};", "type @Q = {i256, i256, i256};"]

-- C1: a zero-sized aggregate is passed by value: refused (an access of no byte resolves to no range)
#guard why eTypes
  "func private %f(v0.@E) -> i256 {\n    block0:\n        return 1.i256;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"
  "func private %f(v1.objref<@E>) -> i256 {\n    block0:\n        return 1.i256;\n}\n\nfunc private %main() {\n    block0:\n        evm_stop;\n}\n"
  == some "f: a type passed by object is not an aggregate or enum of H's value types that spans a cell"

-- C2: the root of an entry fold allocated at another type than the stored parameter's, or declared as
-- another reference: the deleted statements are not those of the fold
#guard rejects "f" "an entry fold does not delete the allocation of its root" pTypes
  (replaceOnce preC "v3.objref<@P> = obj.alloc @P;" "v3.objref<@P> = obj.alloc @Q;") postC
#guard rejects "f" "an entry fold does not delete the allocation of its root" pTypes
  (replaceOnce (replaceOnce preC "v3.objref<@P> = obj.alloc @P;" "v3.objref<@Q> = obj.alloc @Q;")
    "v6.@P = obj.load v3;" "v6.@Q = obj.load v3;") postC

-- C6: a root allocated in a block that does not dominate the return block: refused by the input's SSA check
def preN : String := "
func private %mkn(v0.i256) -> @P {
    block0:
        v9.i1 = lt v0 5.i256;
        br v9 block1 block2;

    block1:
        v1.objref<@P> = obj.alloc @P;
        v2.objref<i256> = obj.proj v1 0.i256;
        obj.store v2 v0;
        jump block3;

    block2:
        jump block3;

    block3:
        v4.@P = obj.load v1;
        return v4;
}

func private %main() {
    block0:
        v1.@P = call %mkn 3.i256;
        v2.i256 = extract_value v1 0.i256;
        evm_stop;
}
"

def postN : String := "
func private %mkn(v10.objref<@P>, v0.i256) {
    block0:
        v9.i1 = lt v0 5.i256;
        br v9 block1 block2;

    block1:
        v2.objref<i256> = obj.proj v10 0.i256;
        obj.store v2 v0;
        jump block3;

    block2:
        jump block3;

    block3:
        v4.@P = obj.load v10;
        return;
}

func private %main() {
    block0:
        v11.objref<@P> = obj.alloc @P;
        call %mkn v11 3.i256;
        v12.@P = obj.load v11;
        v2.i256 = extract_value v12 0.i256;
        evm_stop;
}
"

#guard rejects "mkn" "the input is not in strict SSA form" pTypes preN postN

-- C6: two hidden outputs allocated under one id
def preT : String := "
func private %two(v0.i256) -> (@P, @Q) {
    block0:
        v1.@P = agg.make @P v0 v0;
        v2.@Q = agg.make @Q v0 v0 v0;
        return (v1, v2);
}

func private %main() {
    block0:
        (v1.@P, v2.@Q) = call %two 3.i256;
        v3.i256 = extract_value v1 0.i256;
        v4.i256 = extract_value v2 0.i256;
        evm_stop;
}
"

def postT : String := "
func private %two(v10.objref<@P>, v11.objref<@Q>, v0.i256) {
    block0:
        v1.@P = agg.make @P v0 v0;
        v2.@Q = agg.make @Q v0 v0 v0;
        obj.store v10 v1;
        obj.store v11 v2;
        return;
}

func private %main() {
    block0:
        v12.objref<@P> = obj.alloc @P;
        v13.objref<@Q> = obj.alloc @Q;
        call %two v12 v13 3.i256;
        v14.@P = obj.load v12;
        v15.@Q = obj.load v13;
        v3.i256 = extract_value v14 0.i256;
        v4.i256 = extract_value v15 0.i256;
        evm_stop;
}
"

#guard accepts pTypes preT postT
-- the two hidden outputs of a call are one block
#guard rejects "main" "the window of a call is not the plan's" pTypes preT
  (replaceOnce postT "call %two v12 v13 3.i256;" "call %two v12 v12 3.i256;")
-- a new id of a window is an id of the input
#guard rejects "main" "a new id is not fresh" pTypes preT
  (replaceOnce (replaceOnce postT "v14.@P = obj.load v12;" "v3.@P = obj.load v12;")
    "extract_value v14 0.i256" "extract_value v3 0.i256")

/-! ## Real sections (corpus v18, `-O0`) -/

def fixtureDir : String := "Fe/Sonatina/Stage3/Place/Tests/"

#eval show IO Unit from do
  -- (file, changed pairs, loaded, folded, stored)
  for (file, changed, nl, nf, ns) in [("MultiToken", 8, 0, 0, 6), ("Probe", 23, 14, 4, 0), ("Paymaster", 4, 0, 0, 3),
      ("Bn254Add", 21, 10, 0, 14)] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut c := 0
      let mut l := 0
      let mut f := 0
      let mut s := 0
      for st in secs do
        let r := reportSec st
        unless r.ok do
          throw (IO.userError s!"{file} {st.name}: {r.declsErr} {r.planErr} {r.refused} {r.uRefused} {r.notRead}")
        c := c + r.accepted
        l := l + r.nLoad
        f := f + r.nFold
        s := s + r.nStore
      unless (c, l, f, s) == (changed, nl, nf, ns) do
        throw (IO.userError s!"{file}: {(c, l, f, s)}")
      IO.println s!"{file}: {c} changed functions accepted: {l} loads, {f} folds, {s} stored outputs"
  -- an enum: the functions that use one are read at the section's struct table, and the three changed ones are accepted
  let enum ← IO.FS.readFile s!"{fixtureDir}Identity.O0.sidecar.json"
  match sectionsOf enum with
  | .error e => throw (IO.userError e)
  | .ok secs =>
    let rs := secs.map reportSec
    unless rs.any (fun r => r.changed == 3 && r.accepted == 3 && r.notRead.isEmpty && r.refused.isEmpty) do
      throw (IO.userError "Identity")

/-! ### Mutants of the real pairs

In each changed function of the real sections, the output's text with its first `obj.store` deleted, with its
first `obj.load` deleted, with its first `obj.alloc` of another type, and with the first two arguments of
its first call with two or more arguments swapped: none of the mutants is accepted. -/

/-- The lines with `f` applied to the first line it changes (`none` deletes the line). -/
def mutateFirst (text : String) (f : String → Option (Option String)) : Option String :=
  let ls := text.splitOn "\n"
  let rec go : List String → Option (List String)
    | [] => none
    | l :: rest => match f l with
      | some (some l') => some (l' :: rest)
      | some none => some rest
      | none => (go rest).map (l :: ·)
  (go ls).map ("\n".intercalate)

def trimmed (l : String) : String := (l.dropWhile (· == ' ')).toString

def mutants (text : String) : List String :=
  let store := mutateFirst text fun l => if (trimmed l).startsWith "obj.store " then some none else none
  let load := mutateFirst text fun l => if (l.splitOn " = obj.load ").length == 2 then some none else none
  let alloc := mutateFirst text fun l =>
    if (l.splitOn " = obj.alloc ").length == 2 then
      match l.splitOn " = obj.alloc " with
      | [a, _] => some (some (a ++ " = obj.alloc i128;"))
      | _ => none
    else none
  let swap := mutateFirst text fun l =>
    if (l.splitOn "= call ").length == 2 then
      match l.splitOn "= call " with
      | [a, b] =>
        match ((b.dropEnd 1).toString).splitOn " " with
        | g :: x :: y :: more => some (some (a ++ "= call " ++ " ".intercalate (g :: y :: x :: more) ++ ";"))
        | _ => none
      | _ => none
    else none
  [store, load, alloc, swap].filterMap id

#eval show IO Unit from do
  for (file, least) in [("MultiToken", 20), ("Probe", 20), ("Paymaster", 4), ("Bn254Add", 20)] do
    let text ← IO.FS.readFile s!"{fixtureDir}{file}.O0.sidecar.json"
    match sectionsOf text with
    | .error e => throw (IO.userError s!"{file}: {e}")
    | .ok secs =>
      let mut count := 0
      for st in secs do
        if st.changed.isEmpty then continue
        for (n, t) in st.after do
          if !st.changed.contains n then continue
          for t' in mutants t do
            if t' == t then continue
            let st' := { st with after := st.after.map fun (m, u) => if m == n then (m, t') else (m, u) }
            let r := reportSec st'
            count := count + 1
            if !(r.refused.any (·.1 == n)) && !(r.notRead.any (·.1 == n)) && r.planErr.isNone then
              throw (IO.userError s!"{file} {st.name} {n}: a mutant is accepted:\n{t'}")
      IO.println s!"{file}: {count} mutants, none accepted"
      unless count ≥ least do throw (IO.userError s!"{file}: {count} mutants")

end Fe.Sonatina.Stage3.Place.ObjByval.Tests
