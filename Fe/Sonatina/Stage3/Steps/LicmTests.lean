import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.H.Parse
import Fe.Sonatina.H.Tests

/-!
# Tests of the check of `licm` (`Stage3/Steps/Licm.lean`, `s3/licm`)

`Licm.checkFunc structs globals syms f f'` on hand-written pairs in the IR text syntax: `f` is the function before the pass, `f'` after
it.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`, each refused one refused by both, for the reason `whyFunc` names.  A
text that does not parse, or has no function, is a failed test (`read` is an `Except`), and the shapes of the texts are guarded, so no
test passes on an empty function.  Each accepted pair is also refused under mutations of its output.

Accepted (a real loop: `block0` the preheader, `block1` the header with a phi, `block2` the body, a back edge to `block1`, `block3` the
exit): a `gep` of a variable base with immediate indices hoisted into the preheader; a chain, the second `gep` reading the first, hoisted
together, and the first only; a `sym_addr` with the symbol declared (`syms = ["$a"]`); an `is_zero` of an `i64` variable, and of an `i256`
one (it may hold a pointer, whose word depends on the state; the pair and its hoist are run under two address assignments); two loops,
one statement hoisted out of each into its own preheader; a statement hoisted from a block of the body that is not the header; a statement
hoisted into the header; a function `licm` left as it is.

Refused: a moved statement whose operand is defined in the loop, also for an `is_zero` of an `i256` value; two hoisted
statements in the other order (the second reads the first); a moved statement whose text changed; a statement the input does not define
in the preheader; an extra statement in the preheader; the statement left in the loop too; a statement moved to a block that does not
dominate its old place; a created preheader (a new block); a `gep` H may be stuck at, which cannot be removed from the loop; a
`sym_addr` of a symbol the check is not given; a change `licm` does not make (another operation, a dead statement removed).
-/

namespace Fe.Sonatina.Stage3.Place.Licm.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def globalA : String := "type @p = {i64, i256};\nglobal private const [i64; 3] $a = [10, 20, 30];\n"

def readMod (fn : String) : Except String HModule :=
  match H.Parse.parseModule (hdr ++ globalA ++ fn) with
  | .ok m => if m.funcs.isEmpty then .error "no function" else .ok m
  | .error e => .error e

def read (fn : String) : Except String HFunc := (readMod fn).map (·.funcs.headD default)

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def run (syms : List String) (f f' : String) : Except String (Bool × Option String) := do
  let m ← readMod f
  let f ← read f
  let f' ← read f'
  return (checkFunc m.structs m.globals syms f f', whyFunc m.structs m.globals syms f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (f f' : String) (muts : List (String × String)) (syms : List String := []) : Bool :=
  accepts f f' syms && muts.all fun (a, a') => has f' a && refuses f (f'.replace a a') syms

/-- The loop: `block0` is the preheader, holding `pre`; `block2` the body, holding `body` and then reading `res`. -/
def loopFn (pre body res : String) : String := (("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p) -> i256 {
    block0:
        @P@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block2);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 @R@;
        jump block1;
    block3:
        return v3;
}
".replace "@P@" pre).replace "@B@" body).replace "@R@" res

def gepBody : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v6.i256 = mload v5 i256;"
def gepPre : String := "v5.*i256 = gep v0 0.i64 2.i64;"
def gepRest : String := "v6.i256 = mload v5 i256;"

#guard blocks (loopFn "" gepBody "v6") == some [0, 1, 2, 3]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone

/-! ## Accepted -/

-- a `gep` of a variable base and immediate indices, hoisted into the preheader
#guard acceptsMut (loopFn "" gepBody "v6") (loopFn gepPre gepRest "v6")
  [("0.i64 2.i64", "0.i64 3.i64"), ("v5.*i256 = gep", "v15.*i256 = gep"), ("gep v0", "gep v12")]
-- nothing moved, nothing changed
#guard accepts (loopFn "" gepBody "v6") (loopFn "" gepBody "v6")

def chainBody : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v7.*i256 = gep v5 1.i64;
        v6.i256 = mload v7 i256;"
def chainPre : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v7.*i256 = gep v5 1.i64;"

-- a chain, the second reading the first: both hoisted, in the order of the input
#guard acceptsMut (loopFn "" chainBody "v6") (loopFn chainPre "v6.i256 = mload v7 i256;" "v6")
  [("gep v5 1.i64", "gep v5 2.i64"), ("v7.*i256 = gep", "v17.*i256 = gep")]
-- the first only: the second stays in the loop and reads the hoisted value
#guard accepts (loopFn "" chainBody "v6") (loopFn gepPre "v7.*i256 = gep v5 1.i64;
        v6.i256 = mload v7 i256;" "v6")

-- a `sym_addr` of a symbol the section declares
#guard acceptsMut (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v5.i256 = sym_addr $a;" "" "v5")
  [("sym_addr $a", "sym_addr $b")] ["$a"]
-- an `is_zero` of an `i64` variable, and of an `i1` one
#guard acceptsMut (loopFn "" "v5.i1 = is_zero v1;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v5.i1 = is_zero v1;" "v6.i256 = zext v5 i256;" "v6")
  [("is_zero v1", "is_zero v11")]
#guard accepts (loopFn "" "v5.i1 = is_zero v11;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v5.i1 = is_zero v11;" "v6.i256 = zext v5 i256;" "v6")
-- an `is_zero` of an `i256` variable (the parameter `v2`: it may hold a pointer, whose word depends on the state)
#guard acceptsMut (loopFn "" "v5.i1 = is_zero v2;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v5.i1 = is_zero v2;" "v6.i256 = zext v5 i256;" "v6")
  [("is_zero v2", "is_zero v3")]

-- two loops: one statement hoisted out of each, into its own preheader (`block0` and `block3`)
def twoLoops (pre0 body5 pre3 body15 : String) : String := (((("
func private %f(v0.*[i256; 4], v2.i256) -> i256 {
    block0:
        @P0@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block2);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B5@
        v9.i256 = add v3 v6;
        jump block1;
    block3:
        @P3@
        jump block4;
    block4:
        v13.i256 = phi (0.i256 block3) (v19 block5);
        v14.i1 = lt v13 v2;
        br v14 block5 block6;
    block5:
        @B15@
        v19.i256 = add v13 v16;
        jump block4;
    block6:
        return v13;
}
".replace "@P0@" pre0).replace "@B5@" body5).replace "@P3@" pre3).replace "@B15@" body15)

def twoIn : String := twoLoops "" gepBody "" "v15.*i256 = gep v0 0.i64 3.i64;
        v16.i256 = mload v15 i256;"
def twoOut : String := twoLoops gepPre gepRest "v15.*i256 = gep v0 0.i64 3.i64;" "v16.i256 = mload v15 i256;"

#guard blocks twoIn == some [0, 1, 2, 3, 4, 5, 6]
#guard acceptsMut twoIn twoOut [("0.i64 3.i64", "0.i64 4.i64"), ("v15.*i256 = gep", "v25.*i256 = gep")]
-- both into the first preheader (it dominates the second loop's body too)
#guard accepts twoIn (twoLoops (gepPre ++ "
        v15.*i256 = gep v0 0.i64 3.i64;") gepRest "" "v16.i256 = mload v15 i256;")

-- a statement hoisted from a block of the body that is not the header
def nestFn (pre body : String) : String := ((("
func private %f(v0.*[i256; 4], v1.i64, v2.i256) -> i256 {
    block0:
        @P@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block7);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        jump block7;
    block7:
        @B@
        v9.i256 = add v3 v6;
        jump block1;
    block3:
        return v3;
}
".replace "@P@" pre).replace "@B@" body))

#guard blocks (nestFn "" gepBody) == some [0, 1, 2, 7, 3]
#guard acceptsMut (nestFn "" gepBody) (nestFn gepPre gepRest) [("0.i64 2.i64", "0.i64 3.i64")]

-- a statement hoisted into the header (it dominates the body)
#guard accepts (loopFn "" gepBody "v6") ((loopFn "" gepRest "v6").replace "v4.i1 = lt v3 v2;" "v4.i1 = lt v3 v2;
        v5.*i256 = gep v0 0.i64 2.i64;")

/-! ## Refused -/

-- the operand of the moved statement is defined in the loop: the second only is hoisted
#guard rejects "strict SSA" (loopFn "" chainBody "v6") (loopFn "v7.*i256 = gep v5 1.i64;" "v5.*i256 = gep v0 0.i64 2.i64;
        v6.i256 = mload v7 i256;" "v6")
-- an `is_zero` of an `i256` value the loop defines, hoisted: the header's phi `v3` (it changes with the iteration), and a value computed
-- from it, are not available in the preheader
#guard rejects "strict SSA" (loopFn "" "v5.i1 = is_zero v3;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v5.i1 = is_zero v3;" "v6.i256 = zext v5 i256;" "v6")
#guard rejects "strict SSA" (loopFn "" "v7.i256 = add v3 1.i256;
        v5.i1 = is_zero v7;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v5.i1 = is_zero v7;" "v7.i256 = add v3 1.i256;
        v6.i256 = zext v5 i256;" "v6")
-- two hoisted statements, the second reads the first, in the other order in the output
#guard rejects "strict SSA" (loopFn "" chainBody "v6") (loopFn "v7.*i256 = gep v5 1.i64;
        v5.*i256 = gep v0 0.i64 2.i64;" "v6.i256 = mload v7 i256;" "v6")
-- a moved statement whose text changed: it is no move, and the output is not the input
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn "v5.*i256 = gep v0 0.i64 3.i64;" gepRest "v6")
-- a statement the input does not define in the preheader
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn "v15.*i256 = gep v0 0.i64 2.i64;" gepRest "v6")
-- an extra statement in the preheader
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn (gepPre ++ "
        v15.*i256 = gep v0 0.i64 1.i64;") gepRest "v6")
-- the statement stays in the loop too
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn gepPre gepBody "v6")
-- an unrelated change next to a correct hoist, and without one
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") ((loopFn gepPre gepRest "v6").replace "add v3 v6" "sub v3 v6")
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") ((loopFn "" gepBody "v6").replace "add v3 v6" "sub v3 v6")
-- a dead statement removed is not a hoist (the other checkers handle it)
#guard rejects "the output is not the input" (loopFn "" (gepBody ++ "
        v8.i256 = add v2 v2;") "v6") (loopFn "" gepBody "v6")

-- a created preheader: a new block that holds the hoisted statement
#guard rejects "not in the function" (loopFn "" gepBody "v6") ((loopFn "" gepRest "v6").replace "block0:
        " "block0:
        jump block8;
    block8:
        v5.*i256 = gep v0 0.i64 2.i64;
        " |>.replace "(0.i256 block0)" "(0.i256 block8)")

-- a statement moved to a block that does not dominate its old place: a sibling branch
def sibling (pre1 body : String) : String := (("
func private %f(v0.*[i256; 4], v1.i64, v2.i256) -> i256 {
    block0:
        v4.i1 = lt v1 v2;
        br v4 block1 block2;
    block1:
        @P@
        jump block3;
    block2:
        @B@
        jump block3;
    block3:
        return v2;
}
".replace "@P@" pre1).replace "@B@" body)

#guard blocks (sibling "" gepBody) == some [0, 1, 2, 3]
#guard rejects "dominate" (sibling "" gepBody) (sibling gepPre gepRest)
-- the same for an `is_zero` of an `i256` variable
#guard rejects "dominate" (sibling "" "v5.i1 = is_zero v2;") (sibling "v5.i1 = is_zero v2;" "")
-- the entry block does dominate it, at the end of its body
#guard accepts (sibling "" gepBody) ((sibling "" gepRest).replace "v4.i1 = lt v1 v2;" "v4.i1 = lt v1 v2;
        v5.*i256 = gep v0 0.i64 2.i64;")
-- but not elsewhere in it: the pass appends
#guard rejects "the output is not the input" (sibling "" gepBody) ((sibling "" gepRest).replace "v4.i1 = lt v1 v2;" "v5.*i256 = gep v0 0.i64 2.i64;
        v4.i1 = lt v1 v2;")

-- a `gep` H may be stuck at (field 5 of a two-field struct) cannot be removed from the loop
#guard rejects "not removable" (loopFn "" "v5.*i256 = gep v12 0.i64 5.i64;
        v6.i256 = mload v5 i256;" "v6") (loopFn "v5.*i256 = gep v12 0.i64 5.i64;" gepRest "v6")
-- a field that exists is removable
#guard accepts (loopFn "" "v5.*i256 = gep v12 0.i64 1.i64;
        v6.i256 = mload v5 i256;" "v6") (loopFn "v5.*i256 = gep v12 0.i64 1.i64;" gepRest "v6")

-- a `sym_addr` of a symbol the check is not given
#guard rejects "not removable" (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v5.i256 = sym_addr $a;" "" "v5")

/-! ## An `is_zero` of a pointer's word, run under two address assignments

Why the check of the hoist is at `Rel.eqSubV` and not `Rel.eqSub`.  The word of a pointer is the address of its block plus the offset,
and an `is_zero` of an `i256` variable reads it: a value that depends on the address assignment, and on the state.  A pointer into a
block the state has has the same word at every later state of a run (an existing block keeps its address), so the `is_zero` hoisted
out of the loop gives the value the one in the loop gave.  A pointer into a block the state does not have (a pointer argument `.ptr 0 0`
at a state with no block) has the word `0`; if the loop then allocates block `0` at the address `a ≥ 1`, the `is_zero` in the loop gives
`0` where the copy in the preheader gave `1`: `Rel.eqSub`, which relates every state, valid or not, is false for the hoist, and
`Rel.eqSubV`, which relates the states of a run, holds.

Here the run: `v8` is the pointer's word shifted right by 200 bits, `0` at the address `0x80` (`same`) and `1` at `2 ^ 200`
(`apart`), so the loop's three `is_zero v8` add `3` or `0`.  The input and the hoisted output are accepted by the check and give the
same outcome under both oracles (the outcomes differ between the oracles, so the test depends on the address assignment). -/

def runLoop (pre body : String) : String := ("
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = ptr_to_int v1 i256;
        v8.i256 = shr 200.i256 v2;
        @P@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block2);
        v7.i256 = phi (0.i256 block0) (v10 block2);
        v4.i1 = lt v3 3.i256;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 1.i256;
        v10.i256 = add v7 v6;
        jump block1;
    block3:
        v90.*i256 = alloca i256;
        mstore v90 v7 i256;
        v91.i256 = ptr_to_int v90 i256;
        v92.i256 = add v91 31.i256;
        evm_return v92 1.i256;
}
".replace "@P@" pre).replace "@B@" body

def zeroIn : String := "v5.i1 = is_zero v8;"
def zeroRest : String := "v6.i256 = zext v5 i256;"

#guard blocks (runLoop "" (zeroIn ++ "
        " ++ zeroRest)) == some [0, 1, 2, 3]
#guard accepts (runLoop "" (zeroIn ++ "
        " ++ zeroRest)) (runLoop zeroIn zeroRest)

def outcomeOn (o : Oracle) (text : String) : String :=
  Fe.Sonatina.H.Tests.outcome o text

#guard outcomeOn Fe.Sonatina.H.Tests.apart (runLoop "" (zeroIn ++ "
        " ++ zeroRest)) == "return [0]"
#guard outcomeOn Fe.Sonatina.H.Tests.same (runLoop "" (zeroIn ++ "
        " ++ zeroRest)) == "return [3]"
#guard outcomeOn Fe.Sonatina.H.Tests.apart (runLoop zeroIn zeroRest) == "return [0]"
#guard outcomeOn Fe.Sonatina.H.Tests.same (runLoop zeroIn zeroRest) == "return [3]"

end Fe.Sonatina.Stage3.Place.Licm.Tests
