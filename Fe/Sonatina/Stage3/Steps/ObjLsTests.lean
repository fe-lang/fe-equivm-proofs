import Fe.Sonatina.Stage3.Steps.ObjLs
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the `object_load_store` checker, tier T-OLS-2 (`Stage3/Steps/ObjLs.lean`)

`ObjLs.checkFunc` on hand-written pairs in the IR text syntax, the step `secCheckUpdate` and `checkUpdate`.  Each accepted pair is
accepted by `checkFunc` and by `whyFunc`; each rejected one is rejected by both, for the reason `whyFunc` names.  `fwds` lists the
loads hop 2 forwards, so a refusal is pinned to the fact that is missing.

Accepted: a field of an `obj.alloc` stored and loaded back, in its block and in a later block; past a store to the other field, to
another root, past a statement that writes no memory, past a store to the other word of an `evm_malloc` at an `add` of an immediate
to its `ptr_to_int`; after a store of the same field, the new value; after a store of the whole object, the field read off the value
stored (the planner's `extract_value`, folded into the operand of the `agg.make`, or the output's own `extract_value`), a field of a
field too; an `obj.index` at an immediate in bounds; after a loop whose body stores the field, the value of the header's load; the
dead stores and the root removed.

Rejected, one per condition: a call, a store through a parameter, a store of an enum (`objStoreV`), an `obj.materialize.stack`, a
store through a variable index, in the block or on one side of a diamond; a parameter as the root of the store and the load; an
index out of bounds or variable at the load; the wrong field; the value of the store a later store overwrote, or one at an `add` of
an immediate that overlaps it, or at an `add` of a variable; a load at another type than its result, or at a type that is not H's
(`fwdAt`); an input that is not strict SSA; an output whose extract is not in scope (`hPre` of the planner's input); a statement
other than an extract added (`AddFresh.addOkB`); claims at the entry of a block that are not inductive (`hintOk`); a forwarded value
not in scope at the load (`locatedB`); a store left in a root whose other stores are removed, and a store removed that a kept load
reads.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLs.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String :=
  ["type @p = {i256, i256};", "type @q = {@p, i256};", "type @E = enum {\n    #A(i256),\n    #B,\n};"]

/-- The text reads as a module with a function (`readMod` gives the default, empty function when it does not parse, which would make
    a refusal hold for nothing). -/
def reads (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

def why (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc s g f (readFn types post).2

def agree (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  checkFunc s g f (readFn types post).2 == (why pre post).isNone

def accepts (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (reads pre && reads post && checkFunc s g f (readFn types post).2 && agree pre post) ||
    dbgTrace s!"rejected: {repr (why pre post)}" fun _ => false

/-- The pair is rejected, with a reason that contains `r`. -/
def rejects (r : String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why pre post
  (reads pre && reads post && !checkFunc s g f (readFn types post).2 && agree pre post && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-- The loads hop 2 forwards, with their values. -/
def fwds (pre post : String) : List (Nat × Operand) :=
  let (s, _, f) := readMod types pre
  let f' := (readFn types post).2
  let P := plan s f f'
  fwdsOf s f' P (MemAvail.privRoots s P.f₁)

/-- A function of the lines `ls`, with an `i256` and an `objref<i256>` parameter each side. -/
def fn (ls : List String) : String :=
  "\nfunc private %f(v0.i256, v7.objref<i256>, v8.i256, v9.objref<i256>) -> i256 {\n    block0:\n" ++
    String.join (ls.map fun l => s!"        {l}\n") ++ "}\n"

/-! ## In a block -/

def root : List String := ["v1.objref<@p> = obj.alloc @p;", "v2.objref<i256> = obj.proj v1 1.i256;", "obj.store v2 v0;"]

/-- The field stored is loaded back after the lines `b`; the root escapes through a call, so the store stays. -/
def kPre (b : List String) : String := fn (root ++ b ++ ["v3.i256 = obj.load v2;", "call %g v1;", "return v3;"])

/-- The same with the load removed and `r` returned. -/
def kPost (b : List String) (r : String := "v0") : String := fn (root ++ b ++ ["call %g v1;", s!"return {r};"])

#guard accepts (kPre []) (kPost [])
#guard fwds (kPre []) (kPost []) = [(3, .var 0)]
-- a function as it is
#guard accepts (kPre []) (kPre [])
-- the value is not the one stored
#guard rejects "terminator differs" (kPre []) (kPost [] "1.i256")
-- the load kept and its use replaced
#guard rejects "terminator differs" (kPre []) ((kPre []).replace "return v3;" "return v0;")
-- the store, the projection and the root removed with the load: nothing reads the object
#guard accepts (fn (root ++ ["v3.i256 = obj.load v2;", "return v3;"])) (fn ["return v0;"])

/-- Statements between the store and the load that end the fact: a call; a store through a parameter (no root of the function); a
    store of an enum (`objStoreV`) and an `obj.materialize.stack`, into another root; a store through a variable index. -/
def kills : List (List String) :=
  [["call %h v8;"],
    ["obj.store v9 7.i256;"],
    ["v5.objref<@E> = obj.alloc @E;", "v6.@E = enum.make @E #B;", "obj.store v5 v6;"],
    ["v5.objref<i256> = obj.alloc i256;", "v6.*i256 = obj.materialize.stack v5;"],
    ["v5.objref<[i256; 4]> = obj.alloc [i256; 4];", "v6.objref<i256> = obj.index v5 v8;", "obj.store v6 7.i256;"]]

#guard kills.all fun b =>
  accepts (kPre b) (kPre b) && rejects "statements differ" (kPre b) (kPost b) && fwds (kPre b) (kPost b) = []

/-- Statements between that keep the fact, and what the output keeps of them: a store to the other field; a store to another
    root (`DESIGN-DATA` §4.4: a store through a root ends the facts of that root only), which nothing reads, so the output drops
    it with the root (`deadOk` asks every store into such a root removed); statements that write no memory. -/
def keeps : List (List String × List String) :=
  [(["v5.objref<i256> = obj.proj v1 0.i256;", "obj.store v5 v8;"], ["v5.objref<i256> = obj.proj v1 0.i256;", "obj.store v5 v8;"]),
    (["v5.objref<i256> = obj.alloc i256;", "obj.store v5 v8;"], []),
    (["v5.i256 = add v0 v8;", "v6.@E = enum.make @E #A v5;", "v10.i256 = obj.load v9;"],
      ["v5.i256 = add v0 v8;", "v6.@E = enum.make @E #A v5;", "v10.i256 = obj.load v9;"])]

#guard keeps.all fun (b, b') => accepts (kPre b) (kPost b') && fwds (kPre b) (kPost b') = [(3, .var 0)]

/-- The root private (nothing lets `v1` out): the field loaded back after the lines `b`, which keep its fact when no operand of
    theirs is derived from it; the store, the projection and the root go with the load. -/
def pPre (b : List String) : String := fn (root ++ b ++ ["v3.i256 = obj.load v2;", "return v3;"])

def pPost (b : List String) : String := fn (b ++ ["return v0;"])

#guard [["call %h v8;"], ["obj.store v9 7.i256;"], ["v4.i256 = call %h v9;"]].all fun b =>
  accepts (pPre b) (pPost b) && fwds (pPre b) (pPost b) = [(3, .var 0)]
-- the root passed to a call lets it out: the call ends the fact
#guard rejects "statements differ" (pPre ["call %h v1;"]) (fn (root ++ ["call %h v1;", "return v0;"])) &&
  fwds (pPre ["call %h v1;"]) (fn (root ++ ["call %h v1;", "return v0;"])) = []

-- a store of the same field again: the new value
#guard accepts (kPre ["obj.store v2 v8;"]) (kPost ["obj.store v2 v8;"] "v8")
#guard rejects "terminator differs" (kPre ["obj.store v2 v8;"]) (kPost ["obj.store v2 v8;"])

/-- Two words of an `evm_malloc`, the second at `v3`, defined by `d`, and the first loaded back (`load`) or its value returned. -/
def addK (d : String) (load : Bool) : String :=
  fn (["v1.*i256 = evm_malloc 64.i256;", "v2.i256 = ptr_to_int v1 i256;", s!"v3.i256 = {d};", "mstore v2 v0 i256;",
    "mstore v3 v8 i256;"] ++ if load then ["v4.i256 = mload v2 i256;", "call %g v1;", "return v4;"] else ["call %g v1;", "return v0;"])

-- an `add` of an immediate to the `ptr_to_int` (`normM`), on either side: a store there keeps the first word's value
#guard ["add v2 32.i256", "add 32.i256 v2"].all fun d =>
  accepts (addK d true) (addK d false) && fwds (addK d true) (addK d false) = [(4, .var 0)]
-- one 16 bytes in overlaps the first word; one at an `add` of a variable is a store the checker does not read
#guard ["add v2 16.i256", "add v2 v8"].all fun d =>
  rejects "statements differ" (addK d true) (addK d false) && fwds (addK d true) (addK d false) = []

/-! ## Fields of a value stored -/

/-- A store of the whole object after the field's. -/
def whole : List String := ["v5.@p = agg.make @p 7.i256 v8;", "obj.store v1 v5;"]

-- the planner's `extract_value v5 1`, folded into the make's operand
#guard accepts (kPre whole) (kPost whole "v8")
-- the output's own extract
#guard accepts (kPre whole) (kPost (whole ++ ["v6.i256 = extract_value v5 1.i256;"]) "v6")
-- the value the whole store overwrote; the wrong field
#guard rejects "terminator differs" (kPre whole) (kPost whole)
#guard rejects "statements differ" (kPre whole) (kPost (whole ++ ["v6.i256 = extract_value v5 0.i256;"]) "v6")
#guard rejects "terminator differs" (kPre whole) (kPost whole "7.i256")

/-- A field of a field: `@q`'s field `0` is a `@p`. -/
def nest : List String :=
  ["v1.objref<@q> = obj.alloc @q;", "v4.@p = agg.make @p v0 v8;", "v5.@q = agg.make @q v4 7.i256;", "obj.store v1 v5;",
    "v2.objref<i256> = obj.proj v1 0.i256 1.i256;"]

#guard accepts (fn (nest ++ ["v3.i256 = obj.load v2;", "call %g v1;", "return v3;"])) (fn (nest ++ ["call %g v1;", "return v8;"]))
#guard accepts (fn (nest ++ ["v3.i256 = obj.load v2;", "call %g v1;", "return v3;"]))
  (fn (nest ++ ["v6.@p = extract_value v5 0.i256;", "v10.i256 = extract_value v6 1.i256;", "call %g v1;", "return v10;"]))
#guard rejects "terminator differs" (fn (nest ++ ["v3.i256 = obj.load v2;", "call %g v1;", "return v3;"]))
  (fn (nest ++ ["call %g v1;", "return v0;"]))

/-! ## Indices -/

/-- A store at index `i` of an array root, a load at index `j`. -/
def arr (i j : String) (load : Bool) (r : String) : String :=
  fn (["v1.objref<[i256; 4]> = obj.alloc [i256; 4];", s!"v2.objref<i256> = obj.index v1 {i};", "obj.store v2 v0;",
    s!"v4.objref<i256> = obj.index v1 {j};"] ++ (if load then ["v3.i256 = obj.load v4;"] else []) ++
    ["call %g v1;", s!"return {r};"])

#guard accepts (arr "2.i256" "2.i256" true "v3") (arr "2.i256" "2.i256" false "v0")
-- another index, a variable index at the load, an index out of bounds
#guard rejects "statements differ" (arr "2.i256" "1.i256" true "v3") (arr "2.i256" "1.i256" false "v0")
#guard rejects "statements differ" (arr "2.i256" "v8" true "v3") (arr "2.i256" "v8" false "v0")
#guard rejects "statements differ" (arr "5.i256" "5.i256" true "v3") (arr "5.i256" "5.i256" false "v0")

/-! ## Parameters -/

/-- A store through `st` and a load through `ld`, parameters: no root of the function, so no fact. -/
def par (st ld : String) (load : Bool) : String :=
  fn ([s!"obj.store {st} v0;"] ++ (if load then [s!"v3.i256 = obj.load {ld};", "return v3;"] else ["return v0;"]))

#guard [("v9", "v9"), ("v7", "v9")].all fun (st, ld) =>
  rejects "statements differ" (par st ld true) (par st ld false) && fwds (par st ld true) (par st ld false) = []

/-! ## Across blocks -/

/-- The store in the entry block, `arm` on one side of a branch, the load at the join. -/
def dia (arm : String) (load : Bool) : String := "
func private %f(v0.i256, v7.objref<i256>, v8.i256, v9.objref<i256>) -> i256 {
    block0:
        v1.objref<@p> = obj.alloc @p;
        v2.objref<i256> = obj.proj v1 1.i256;
        obj.store v2 v0;
        br v8 block1 block2;

    block1:
        " ++ arm ++ "
        jump block2;

    block2:
" ++ (if load then "        v3.i256 = obj.load v2;\n        call %g v1;\n        return v3;\n" else
        "        call %g v1;\n        return v0;\n") ++ "}
"

#guard accepts (dia "v4.i256 = add v0 1.i256;" true) (dia "v4.i256 = add v0 1.i256;" false)
#guard ["call %h v8;", "obj.store v9 7.i256;", "obj.store v2 v8;"].all fun a =>
  accepts (dia a true) (dia a true) && rejects "statements differ" (dia a true) (dia a false)

/-! ### The claims `hintOk` checks -/

def hk (text : String) (R : MemAvail.Entry) : Bool :=
  let (s, _, f) := readMod types text
  MemAvail.hintOk s f (MemAvail.privRoots s f) R

def hkOf (text : String) : MemAvail.Entry :=
  let (s, _, f) := readMod types text
  let D := defMap f
  availHintM s D f (privRootsM s D f)

def fact (root off : Nat) (val : Operand) : MemAvail.Fact := ⟨root, off, .int 256, 32, val⟩

def diaA : String := dia "v4.i256 = add v0 1.i256;" true

-- the planner's claims are inductive, and claim the field at the join
#guard hk diaA (hkOf diaA)
#guard (hkOf diaA).lookup 2 == some [fact 1 32 (.var 0)]
#guard hk diaA [(1, [fact 1 32 (.var 0)]), (2, [fact 1 32 (.var 0)])]
-- a claim at the entry block; another value, offset or root; a value of a block that does not dominate the join
#guard !hk diaA [(0, [fact 1 32 (.var 0)])]
#guard !hk diaA [(2, [fact 1 32 (.var 8)])]
#guard !hk diaA [(2, [fact 1 0 (.var 0)])]
#guard !hk diaA [(2, [fact 2 32 (.var 0)])]
#guard !hk diaA [(2, [fact 1 32 (.var 4)])]
-- a side with a call does not give it
#guard !hk (dia "call %h v8;" true) [(1, [fact 1 32 (.var 0)]), (2, [fact 1 32 (.var 0)])]

/-- A loop whose body stores the field: once the entry's claim is gone, the header's load makes the fact, and the load after the
    loop reads it (the planner's claims are found again from the predecessors' ends, not only deleted). -/
def regainPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.objref<@p> = obj.alloc @p;
        v2.objref<i256> = obj.proj v1 1.i256;
        obj.store v2 v0;
        jump block1;

    block1:
        v3.i256 = obj.load v2;
        v4.i1 = lt v3 10.i256;
        br v4 block2 block3;

    block2:
        v5.i256 = add v3 1.i256;
        obj.store v2 v5;
        jump block1;

    block3:
        v6.i256 = obj.load v2;
        call %g v1;
        return v6;
}
"
#guard hk regainPre (hkOf regainPre)
#guard (hkOf regainPre).lookup 3 == some [fact 1 32 (.var 3)]
#guard accepts regainPre (regainPre.replace "        v6.i256 = obj.load v2;\n" "" |>.replace "return v6;" "return v3;")

/-! ## The other conditions of the check -/

/-- `fwdAt` at the load of `text`'s entry block (its statement `k`), from a fact at the load's place and type with value `v0`,
    the result's type replaced by `τ` if given. -/
def fwdAtOf (text : String) (k : Nat) (τ : Option Ty := none) : Option (Nat × Operand) :=
  let (s, _, f) := readMod types text
  (f.blocks.head?.bind (·.body[k]?)).bind fun st => (MemAvail.loadOf st.inst).bind fun (a, ty) =>
    (MemAvail.access s f a ty).bind fun (r, o, n) =>
      let st' := match τ, st.dsts with
        | some t, [(y, _)] => { st with dsts := [(y, t)] }
        | _, _ => st
      MemAvail.fwdAt s f [] [⟨r, o, ty, n, .var 0⟩] st'

/-- The access of that load. -/
def accOf (text : String) (k : Nat) : Option (Nat × Nat × Nat) :=
  let (s, _, f) := readMod types text
  (f.blocks.head?.bind (·.body[k]?)).bind fun st => (MemAvail.loadOf st.inst).bind fun (a, ty) => MemAvail.access s f a ty

/-- A load of an enum from its root. -/
def enumFn : String := fn ["v1.objref<@E> = obj.alloc @E;", "v3.@E = obj.load v1;", "call %g v3;", "return v0;"]

#guard fwdAtOf (kPre []) 3 = some (3, .var 0)
-- the result at another type than the load's
#guard fwdAtOf (kPre []) 3 (some (.int 128)) = none
-- a load at a type that is not H's (an enum), though a fact is at its place and type
#guard reads enumFn && (accOf enumFn 1).isSome && fwdAtOf enumFn 1 = none

-- an input that is not strict SSA
#guard rejects "the input is not in strict SSA form" (kPre ["v3.i256 = add v0 1.i256;"]) (kPost [])
-- an extract of the output that is not in scope where the planner puts it (before the make)
#guard rejects "extracts: the input with the extracts is not in strict SSA form" (kPre whole)
  (fn (["v6.i256 = extract_value v5 0.i256;"] ++ root ++ whole ++ ["call %g v1;", "return v8;"]))

def addOk (pre post : String) : Bool := AddFresh.addOkB (readMod types pre).2.2 (readFn types post).2

-- the planner's input is the input with extracts added; a statement of another kind added is refused
#guard (let (s, _, f) := readMod types (kPre whole)
  AddFresh.addOkB f (plan s f (readFn types (kPost whole "v8")).2).f₁)
#guard addOk (kPre whole) (kPre (whole ++ ["v6.i256 = extract_value v5 1.i256;"]))
#guard !addOk (kPre whole) (kPre (whole ++ ["v6.i256 = add v0 1.i256;"]))

-- a forwarded value not in scope at the load
def lateFn : String := fn (root ++ ["v3.i256 = obj.load v2;", "v4.i256 = add v0 1.i256;", "call %g v1;", "return v3;"])
#guard LoadStore.locatedB (readMod types lateFn).2.2 [(3, .var 0)]
#guard !LoadStore.locatedB (readMod types lateFn).2.2 [(3, .var 4)]

/-! ## Dead stores -/

/-- Two stores into a root nothing reads. -/
def twoPre : String := fn ["v1.objref<@p> = obj.alloc @p;", "v2.objref<i256> = obj.proj v1 0.i256;",
  "v4.objref<i256> = obj.proj v1 1.i256;", "obj.store v2 v0;", "obj.store v4 v8;", "return v0;"]

#guard accepts twoPre (fn ["return v0;"])
-- one store left: the plan leaves the root out (the output keeps a store into it), and the store names the removed `obj.proj`
#guard rejects "a result of a removed statement is named in the output" twoPre
  (fn ["v1.objref<@p> = obj.alloc @p;", "v4.objref<i256> = obj.proj v1 1.i256;", "obj.store v4 v8;", "return v0;"])
-- a store removed that a kept load reads (the call ends the fact, so the load stays)
#guard rejects "statements differ" (kPre ["call %h v8;"]) ((kPre ["call %h v8;"]).replace "        obj.store v2 v0;\n" "")

/-! ## The step -/

def secOf (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (text : String) : HFunc := (readFn types text).2

-- a function the step changed is the pass's output's pre-image; one it did not change is the section's own
#guard secCheckUpdate (secOf [kPost []]) [funcOf (kPre [])]
#guard secCheckUpdate (secOf [kPost whole "v8"]) [funcOf (kPre whole)]
#guard secCheckUpdate (secOf [kPre []]) [funcOf (kPre [])]
#guard secCheckUpdate (secOf [kPost []]) []
-- one that is not the pass's output
#guard !secCheckUpdate (secOf [kPost ["call %h v8;"]]) [funcOf (kPre ["call %h v8;"])]
#guard checkUpdate ⟨secOf [kPost []], secOf [kPost []]⟩ [funcOf (kPre [])] [funcOf (kPre [])]
#guard !checkUpdate ⟨secOf [kPost []], secOf [kPost ["call %h v8;"]]⟩ [] [funcOf (kPre ["call %h v8;"])]

end Fe.Sonatina.Stage3.Place.ObjLs.Tests
