import Fe.Sonatina.Cfg.AdceH
import Fe.Sonatina.H.Parse

/-!
# Tests of the dead code elimination check (`Cfg/AdceH.lean`, `s3/adceh`)

`AdceH.checkFunc` on hand-written pairs in the IR text syntax (read by the handover reader) and on a
real pair of corpus v17 (the `input` function of FeConstant: `mem_adce` removes the `agg.make`
of a legalized aggregate).  Each accepted pair is accepted by `checkFunc` and by `whyFunc`; each
rejected one is rejected by both, for the reason `whyFunc` names.  The helpers take the symbols the
check is given (`checkFuncS`, `whyFuncS`) as a last argument, none by default.

Accepted: a dead `agg.make`; a dead `extract_value` and the `agg.make` it reads; dead scalar and
aggregate `mload`s; a dead `gep`; a dead phi and the `agg.make`s it joins; a dead phi over a back
edge together with the `gep` that feeds it; a removed statement in the other block of its operand; a
dead `sym_addr` of a symbol the check is given, and the dead statement that reads it; a dead `const.load` of a static
reference: the whole global, a field, an element, an element past the end (`ub`).

Rejected: a removed call, store, `alloca`, `clz`; a removed statement whose result a kept statement,
phi (on a back edge) or terminator names; the statements reordered or changed; a block removed; the
terminator changed; an extra statement; an `extract_value` or `mload` whose result type is not the
one it gives (the input would be stuck at the binding); an `agg.make` with a field of the wrong
type; a `gep` with a variable index; a phi with an operand of another type; an input that fails
`hPre`; a `sym_addr` of a symbol the check is not given (or given none, or the symbol of a section
that declares it at no word), or declared at a type other than `i256`; a `const.load` of a reference that is no static
reference (a phi of two `const.ref`s, a parameter, a `const.index` at a variable index), or whose global is not the
module's, whose path its initializer does not follow to a leaf of the load's type, whose leaf has no value, or whose result
is declared at another type.
-/

namespace Fe.Sonatina.Cfg.AdceH.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def hdr (types : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ types) ++ "\n"

/-- The struct table, the globals and the first function of a module text with these declarations. -/
def readMod (types : List String) (fn : String) :
    List (String × List Ty) × List HGlobal × HFunc :=
  match H.Parse.parseModule (hdr types ++ fn) with
  | .ok m => (m.structs, m.globals, m.funcs.head?.getD default)
  | .error e => panic! e

/-- The struct table and the first function of a module text with these declarations. -/
def readFn (types : List String) (fn : String) : List (String × List Ty) × HFunc :=
  let (s, _, f) := readMod types fn
  (s, f)

def why (types : List String) (pre post : String) (syms : List String := []) : Option String :=
  let (s, g, f) := readMod types pre
  whyFuncS s g syms f (readFn types post).2

/-- `checkFuncS` and `whyFuncS` agree. -/
def agree (types : List String) (pre post : String) (syms : List String := []) : Bool :=
  let (s, g, f) := readMod types pre
  checkFuncS s g syms f (readFn types post).2 == (why types pre post syms).isNone

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (types : List String) (pre post : String) (syms : List String := []) : Bool :=
  let (s, g, f) := readMod types pre
  (checkFuncS s g syms f (readFn types post).2 && agree types pre post syms) ||
    dbgTrace s!"rejected: {repr (why types pre post syms)}" fun _ => false

/-- The pair is rejected, with a reason that contains `r`. -/
def rejects (r : String) (types : List String) (pre post : String) (syms : List String := []) :
    Bool :=
  let (s, g, f) := readMod types pre
  let w := why types pre post syms
  (!checkFuncS s g syms f (readFn types post).2 && agree types pre post syms && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

def l1 : List String := ["type @layout_1 = {i256};"]

def aggReadPre : String := "
func private %f(v0.@layout_1) -> i256 {
    block0:
        v2.i256 = evm_calldata_load v0;
        v3.i256 = call %g;
        return v3;
}
"
def aggReadPost : String := "
func private %f(v0.@layout_1) -> i256 {
    block0:
        v3.i256 = call %g;
        return v3;
}
"
def l2 : List String := ["type @layout_2 = {i256, i256};"]

/-! ## A real pair: FeConstant's `input` (corpus v17, `mem_adce`) -/

def inputPre : String := "
func private %input() -> i256 {
    block0:
        v5.*@layout_1 = alloca @layout_1;
        v3.i256 = call %impl_CallData__new;
        v7.*i256 = gep v5 0.i64 0.i64;
        mstore v7 v3 i256;
        v4.@layout_1 = agg.make @layout_1 v3;
        v8.*i256 = gep v5 0.i64 0.i64;
        v9.i256 = mload v8 i256;
        return v9;
}
"

def inputPost : String := "
func private %input() -> i256 {
    block0:
        v5.*@layout_1 = alloca @layout_1;
        v3.i256 = call %impl_CallData__new;
        v7.*i256 = gep v5 0.i64 0.i64;
        mstore v7 v3 i256;
        v8.*i256 = gep v5 0.i64 0.i64;
        v9.i256 = mload v8 i256;
        return v9;
}
"

#guard accepts l1 inputPre inputPost

/- Nothing removed. -/
#guard accepts l1 inputPre inputPre

/-! ## The statements, one class each -/

def chainPre : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        v2.@layout_1 = agg.make @layout_1 v1;
        v3.i256 = extract_value v2 0.i256;
        return v1;
}
"

def chainPost : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        return v1;
}
"

/- A dead `extract_value` and the `agg.make` it reads. -/
#guard accepts l1 chainPre chainPost

/-- The `agg.make` alone: the kept `extract_value` names it. -/
def chainPostMake : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        v3.i256 = extract_value v2 0.i256;
        return v1;
}
"
#guard rejects "named in the output" l1 chainPre chainPostMake

/-- Only the `extract_value`. -/
def chainPostExtract : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        v2.@layout_1 = agg.make @layout_1 v1;
        return v1;
}
"
#guard accepts l1 chainPre chainPostExtract

/-- Two fields, an immediate field. -/
def twoPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_2 = agg.make @layout_2 v0 7.i256;
        v3.i256 = extract_value v2 1.i256;
        return v0;
}
"
def twoPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"
#guard accepts l2 twoPre twoPost

/-- Dead loads, of a scalar and of an aggregate (either can be `ub`: the input's `ub` excuses the
    output). -/
def loadPre : String := "
func private %f(v0.*i256, v1.*[i256; 2]) -> i256 {
    block0:
        v2.i256 = mload v0 i256;
        v3.[i256; 2] = mload v1 [i256; 2];
        v4.i256 = call %g;
        return v4;
}
"
def loadPost : String := "
func private %f(v0.*i256, v1.*[i256; 2]) -> i256 {
    block0:
        v4.i256 = call %g;
        return v4;
}
"
#guard accepts [] loadPre loadPost

/-- A dead `gep` through a struct field. -/
def gepPre : String := "
func private %f(v0.*@layout_2) -> i256 {
    block0:
        v1.*i256 = gep v0 0.i64 1.i64;
        v2.i256 = call %g;
        return v2;
}
"
def gepPost : String := "
func private %f(v0.*@layout_2) -> i256 {
    block0:
        v2.i256 = call %g;
        return v2;
}
"
#guard accepts l2 gepPre gepPost

/-- A dead `gep` with a variable index through an array, as the `adce` of the corpus's place 59 removes it
    (`gep v41 0.i256 v104`), and through the pointer. -/
def gepArrPre (idx : String) : String := "
func private %f(v0.*[i256; 8], v9.i256) -> i256 {
    block0:
        v1.*i256 = gep v0 @IDX@;
        v2.i256 = call %g;
        return v2;
}
".replace "@IDX@" idx
def gepArrPost : String := "
func private %f(v0.*[i256; 8], v9.i256) -> i256 {
    block0:
        v2.i256 = call %g;
        return v2;
}
"
#guard accepts [] (gepArrPre "0.i256 v9") gepArrPost
#guard accepts [] (gepArrPre "v9 v9") gepArrPost
#guard accepts [] (gepArrPre "0.i256 3.i256") gepArrPost
-- a variable index through a struct field, after an array one
def gepArrStructPre (idx : String) : String := "
func private %f(v0.*[@layout_2; 4], v9.i256) -> i256 {
    block0:
        v1.*i256 = gep v0 @IDX@;
        v2.i256 = call %g;
        return v2;
}
".replace "@IDX@" idx
def gepArrStructPost : String := "
func private %f(v0.*[@layout_2; 4], v9.i256) -> i256 {
    block0:
        v2.i256 = call %g;
        return v2;
}
"
#guard accepts l2 (gepArrStructPre "0.i256 v9 1.i256") gepArrStructPost
#guard rejects "a variable index through a struct" l2 (gepArrStructPre "0.i256 v9 v9") gepArrStructPost
#guard rejects "a variable index through a struct" l2 (gepArrStructPre "0.i256 v9 2.i256") gepArrStructPost
-- an index through a scalar
#guard rejects "a variable index through a struct" [] (gepArrPre "0.i256 v9 v9") gepArrPost
-- an index that is an aggregate
#guard rejects "a variable index through a struct" l1
  ((gepArrPre "0.i256 v9").replace "v9.i256" "v9.@layout_1") (gepArrPost.replace "v9.i256" "v9.@layout_1")

/-! ## Constant references (`s3/adcex`): dead `const.ref`, `const.proj` and `const.index` -/

def cTypes : List String :=
  ["type @p = {i64, i256};", "global private const [i64; 3] $a = [10, 20, 30];",
   "global private const @p $s = {7, 8};"]

def constPre (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @BODY@
        v2.i256 = call %g;
        return v2;
}
".replace "@BODY@" body
def constPost : String := constPre ""

#guard accepts cTypes (constPre "v1.constref<[i64; 3]> = const.ref $a;") constPost
#guard accepts cTypes (constPre "v1.constref<@p> = const.ref $s;") constPost
-- the corpus's chains: a reference, then an element of it, then a field
#guard accepts cTypes (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 1.i256;") constPost
#guard accepts cTypes (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 v0;") constPost
#guard accepts cTypes (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i64> = const.proj v1 0.i256;") constPost
#guard accepts cTypes (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i256> = const.proj v1 1.i256;") constPost
-- rejected: a field past the struct's, a variable field index
#guard rejects "a const.proj of a base" cTypes
  (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i64> = const.proj v1 5.i256;") constPost
#guard rejects "a const.proj of a base" cTypes
  (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i64> = const.proj v1 v0;") constPost
-- rejected: a `const.index` of a struct; a result declared at another type than the element's
#guard rejects "a const.index of a base" cTypes
  (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i64> = const.index v1 0.i256;") constPost
#guard rejects "a const.index of a base" cTypes
  (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i256> = const.index v1 0.i256;") constPost
-- the checks that the text reader leaves to the statement: the global is the module's, of the type
def gA : HGlobal := ⟨"a", .array (.int 64) 3, .array [.int 10, .int 20, .int 30]⟩
#guard constRefOk [] [gA] (.constRef (.array (.int 64) 3)) (.array (.int 64) 3) "a"
#guard !constRefOk [] [] (.constRef (.array (.int 64) 3)) (.array (.int 64) 3) "a"
#guard !constRefOk [] [gA] (.constRef (.array (.int 64) 3)) (.array (.int 64) 3) "b"
#guard !constRefOk [] [gA] (.constRef (.array (.int 64) 4)) (.array (.int 64) 4) "a"
#guard !constRefOk [] [gA] (.constRef (.int 64)) (.array (.int 64) 3) "a"
#guard !constRefOk [("t", [.constRef (.int 64)])] [⟨"t", .struct "t", .struct [.int 1]⟩] (.constRef (.struct "t"))
  (.struct "t") "t"

/-! ## A dead `const.load` of a static reference (`constLoadOk`)

The reference is static (`SccpLoad.refsOf`: a `const.ref`, or a `const.proj` or `const.index` of one at immediate indices, each
the only definition of its variable), of a global the module has, and its path leads to a leaf of the load's type with a value
(the load gives it), or past an array's end (the load is `ub`). -/

-- the whole global, the reference kept; a field; an element; an element past the end
#guard accepts cTypes (constPre "v1.constref<@p> = const.ref $s;\n        v4.@p = const.load v1;")
  (constPre "v1.constref<@p> = const.ref $s;")
#guard accepts cTypes (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v4.[i64; 3] = const.load v1;") constPost
#guard accepts cTypes
  (constPre "v1.constref<@p> = const.ref $s;\n        v3.constref<i256> = const.proj v1 1.i256;\n        v4.i256 = const.load v3;")
  constPost
#guard accepts cTypes
  (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 1.i256;\n        v4.i64 = const.load v3;")
  constPost
#guard accepts cTypes
  (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 5.i256;\n        v4.i64 = const.load v3;")
  constPost
-- rejected: an element at a variable index (Builder's `nested`: the index may be in range or not, the check does not know)
#guard rejects "a const.load of a reference that is no static reference" cTypes
  (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 v0;\n        v4.i64 = const.load v3;")
  (constPre "v1.constref<[i64; 3]> = const.ref $a;\n        v3.constref<i64> = const.index v1 v0;")
-- a parameter
#guard rejects "a const.load of a reference that is no static reference" cTypes "
func private %f(v0.i256, v5.constref<i64>) -> i256 {
    block0:
        v4.i64 = const.load v5;
        return v0;
}
" "
func private %f(v0.i256, v5.constref<i64>) -> i256 {
    block0:
        return v0;
}
"
-- a phi of two `const.ref`s
def constPhi (load : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v1.constref<[i64; 3]> = const.ref $a;
        jump block3;

    block2:
        v2.constref<[i64; 3]> = const.ref $b;
        jump block3;

    block3:
        v3.constref<[i64; 3]> = phi (v1 block1) (v2 block2);
        @LOAD@
        return v0;
}
".replace "@LOAD@" load
#guard rejects "a const.load of a reference that is no static reference"
  (cTypes ++ ["global private const [i64; 3] $b = [1, 2, 3];"]) (constPhi "v4.[i64; 3] = const.load v3;") (constPhi "")
-- the checks on the reference the table gives: the global is the module's, its initializer follows the path to a leaf of the
-- load's type that has a value, or past an array's end
def loadOf (x : Nat) (τ ty : Ty) : HStmt := ⟨[(4, τ)], .constLoad ty (.var x)⟩
def refOf (ty : Ty) (g : String) (path : List Nat) : FoldRules.SEntry := ⟨3, ⟨ty, g, path⟩, default⟩
#guard constLoadOk [] [gA] [refOf (.int 64) "a" [1]] (loadOf 3 (.int 64) (.int 64))
#guard constLoadOk [] [gA] [refOf (.array (.int 64) 3) "a" []] (loadOf 3 (.array (.int 64) 3) (.array (.int 64) 3))
#guard constLoadOk [] [gA] [refOf (.int 64) "a" [3]] (loadOf 3 (.int 64) (.int 64))
-- not in the table
#guard !constLoadOk [] [gA] [refOf (.int 64) "a" [1]] (loadOf 5 (.int 64) (.int 64))
-- a global the module lacks
#guard !constLoadOk [] [] [refOf (.int 64) "a" [1]] (loadOf 3 (.int 64) (.int 64))
#guard !constLoadOk [] [gA] [refOf (.int 64) "b" [1]] (loadOf 3 (.int 64) (.int 64))
-- a path the initializer does not follow: through a leaf; an initializer shorter than its type; a field of an array
#guard !constLoadOk [] [gA] [refOf (.int 64) "a" [1, 0]] (loadOf 3 (.int 64) (.int 64))
#guard !constLoadOk [] [⟨"a", .array (.int 64) 3, .array [.int 10, .int 20]⟩] [refOf (.int 64) "a" [1]]
  (loadOf 3 (.int 64) (.int 64))
#guard !constLoadOk [("t", [.int 64])] [⟨"t", .struct "t", .struct [.int 1]⟩] [refOf (.int 64) "t" [1]]
  (loadOf 3 (.int 64) (.int 64))
-- a leaf of another type than the load's
#guard !constLoadOk [] [gA] [refOf (.int 256) "a" [1]] (loadOf 3 (.int 256) (.int 256))
-- a leaf with no value (out of its type's range)
#guard !constLoadOk [] [⟨"a", .int 64, .int (2 ^ 70)⟩] [refOf (.int 64) "a" []] (loadOf 3 (.int 64) (.int 64))
-- the reference's type, or the result's, is not the load's
#guard !constLoadOk [] [gA] [refOf (.int 64) "a" [1]] (loadOf 3 (.int 256) (.int 256))
#guard !constLoadOk [] [gA] [refOf (.int 64) "a" [1]] (loadOf 3 (.int 256) (.int 64))

/-! ## Symbols: a dead `sym_addr` of a symbol the check is given

`sym_addr $S` gives the symbol's address when the section declares it and is stuck when it does not,
which the check cannot see: it is given the names the section declares (`HSection.declared`), and
removes only a `sym_addr` of one of them, declared at `i256`.  `checkFunc`, which is given none, keeps
every `sym_addr`. -/

def symPre (stmts : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @STMTS@
        v2.i256 = call %g;
        return v2;
}
".replace "@STMTS@" stmts
def symPost : String := symPre ""
def symDead : String := symPre "v1.i256 = sym_addr $S;"

-- accepted when the check is given the symbol (among others)
#guard accepts [] symDead symPost (syms := ["$S"])
#guard accepts [] symDead symPost (syms := ["$T", "$S"])
-- refused when it is given none, another name or a prefix of the name (the pair is the same)
#guard rejects "a symbol the section does not declare" [] symDead symPost
#guard rejects "a symbol the section does not declare" [] symDead symPost (syms := [])
#guard rejects "a symbol the section does not declare" [] symDead symPost (syms := ["$T"])
#guard rejects "a symbol the section does not declare" [] symDead symPost (syms := ["$", "S", "$S2"])
-- `checkFunc` is `checkFuncS` of no symbols
#guard
  let (s, g, f) := readMod [] symDead
  !checkFunc s g f (readFn [] symPost).2 &&
    (whyFunc s g f (readFn [] symPost).2).any (has · "a symbol the section does not declare")
-- nothing removed: accepted whatever the check is given
#guard accepts [] symDead symDead
#guard accepts [] symDead symDead (syms := ["$S"])
-- the value is declared at a type other than `i256`: the input would be stuck at the binding
#guard rejects "whose result is not declared at i256" [] (symPre "v1.i32 = sym_addr $S;") symPost
  (syms := ["$S"])
#guard rejects "whose result is not declared at i256" [] (symPre "v1.*i256 = sym_addr $S;") symPost
  (syms := ["$S"])
-- `sym_size` is not removed (not proved)
#guard rejects "a symbol lookup is stuck" [] (symPre "v1.i256 = sym_size $S;") symPost (syms := ["$S"])

/- Used by a kept statement: removing the `sym_addr` alone is refused as the removal of any used value
   is (the output names it), whatever the check is given. -/
def symKept (stmts : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @STMTS@
        v3.i256 = add v0 v1;
        return v3;
}
".replace "@STMTS@" stmts
#guard rejects "named in the output" [] (symKept "v1.i256 = sym_addr $S;") (symKept "") (syms := ["$S"])
#guard accepts [] (symKept "v1.i256 = sym_addr $S;") (symKept "v1.i256 = sym_addr $S;") (syms := ["$S"])

/- Used by a dead statement: both go, or the reader alone (which needs no symbol); the `sym_addr`
   alone is refused, for the reader that stays. -/
def symChain : String := symPre "v1.i256 = sym_addr $S;\n        v3.i256 = add v0 v1;"
#guard accepts [] symChain symPost (syms := ["$S"])
#guard accepts [] symChain symDead (syms := ["$S"])
#guard accepts [] symChain symDead
#guard rejects "a symbol the section does not declare" [] symChain symPost
#guard rejects "named in the output" [] symChain (symPre "v3.i256 = add v0 v1;") (syms := ["$S"])

/- The symbols of a section that its context declares at an address that fits a word (the name is
   looked up as `HSection.ctx` looks it up, the first entry of the name). -/
def symSec (syms : List (String × Nat × Nat)) : HSection := { (default : HSection) with symbols := syms }
#guard (symSec []).declared == []
#guard (symSec [("$S", 5, 7), ("$T", 2 ^ 256, 0), ("$U", 2 ^ 256 - 1, 0)]).declared == ["$S", "$U"]
#guard (symSec [("$V", 2 ^ 256, 0), ("$V", 3, 0)]).declared == []
#guard accepts [] symDead symPost (syms := (symSec [("$S", 5, 7), ("$T", 1, 1)]).declared)
-- an address past a word: the input would be stuck at the binding, so the check is not given the symbol
#guard rejects "a symbol the section does not declare" [] symDead symPost (syms := (symSec [("$S", 2 ^ 256, 7)]).declared)

/-! ## Scalar statements -/

def scalarPre (stmts : String) : String := "
func private %f(v0.i256, v1.i256, v8.i8) -> i256 {
    block0:
        @STMTS@
        v15.i256 = call %g;
        return v15;
}
".replace "@STMTS@" stmts
def scalarPost : String := "
func private %f(v0.i256, v1.i256, v8.i8) -> i256 {
    block0:
        v15.i256 = call %g;
        return v15;
}
"

/- Dead pure scalar statements: arithmetic, an EVM division, a comparison, `is_zero`, `not`, `neg`,
   `ctz`, a `bitcast` of an immediate (the corpus's `bitcast 0.i1 i256`), a `trunc_nuw` (which can be
   `ub`: the input's `ub` excuses the output), `select`, `black_box`, an overflow operation, an overflowing
   division (`evm_udivo`, `evm_sdivo`, by a variable too: the flag says zero, the quotient is `0`). -/
#guard accepts [] (scalarPre "v2.i256 = add v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = evm_udiv v0 1.i256;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = shl v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = evm_exp v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i1 = lt v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i1 = is_zero v0;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = not v0;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = neg v0;") scalarPost
#guard rejects "ctz exits" [] (scalarPre "v2.i256 = ctz v0;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = bitcast 0.i1 i256;") scalarPost
#guard accepts [] (scalarPre "v2.i8 = trunc_nuw v0 i8;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = zext v8 i256;") scalarPost
#guard accepts [] (scalarPre "v2.i1 = lt v0 v1;\n        v3.i256 = select v2 v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = black_box v0;") scalarPost
#guard accepts [] (scalarPre "v2.i256, v3.i1 = uaddo v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i256, v3.i1 = evm_udivo v0 v1;") scalarPost
#guard accepts [] (scalarPre "v2.i8, v3.i1 = evm_sdivo v8 v8;") scalarPost
#guard accepts [] (scalarPre "v2.i8 = add v8 v8;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = bswap v0;") scalarPost
#guard accepts [] (scalarPre "v2.i8 = bswap v8;") scalarPost

/- Rejected: a generic division is stuck in H; operands of two widths, or a result declared at
   another width, are stuck at the binding; `evm_exp` computes a word, which does not fit an `i8`;
   `clz` exits before Osaka; a cast to a type that is no value type. -/
#guard rejects "a binary operation that may be stuck" [] (scalarPre "v2.i256 = udiv v0 v1;") scalarPost
#guard rejects "a binary operation that may be stuck" [] (scalarPre "v2.i256 = add v0 v8;") scalarPost
#guard rejects "a binary operation that may be stuck" [] (scalarPre "v2.i8 = add v0 v1;") scalarPost
#guard rejects "a binary operation that may be stuck" [] (scalarPre "v2.i8 = evm_exp v8 v8;") scalarPost
#guard rejects "a comparison whose operands" [] (scalarPre "v2.i1 = lt v0 v8;") scalarPost
#guard rejects "a comparison whose operands" [] (scalarPre "v2.i256 = lt v0 v1;") scalarPost
#guard rejects "a unary operation" [] (scalarPre "v2.i8 = not v0;") scalarPost
#guard rejects "a unary operation" [] (scalarPre "v2.i8 = bswap v0;") scalarPost
#guard rejects "a cast of an operand" [] (scalarPre "v2.i8 = zext v8 i256;") scalarPost
#guard rejects "an overflowing division whose operands" [] (scalarPre "v2.i256, v3.i1 = evm_udivo v0 v8;") scalarPost
#guard rejects "an overflowing division whose operands" [] (scalarPre "v2.i8, v3.i1 = evm_udivo v0 v1;") scalarPost

/-! ## The statements of objects (E1, `s4/passes/E1-LIST.md`)

`obj.proj` and `obj.index` compute an address (an index out of an array's bounds too: a word, no `ub`), `obj.load`
reads (`ub` out of range or at an unwritten cell, excused). -/

def objTypes : List String := ["type @s = {i256, i64};"]

def objPre (stmts : String) : String := "
func private %f(v0.objref<@s>, v1.objref<[i64; 4]>, v2.i256, v8.i8) -> i256 {
    block0:
        @STMTS@
        v15.i256 = call %g;
        return v15;
}
".replace "@STMTS@" stmts

def objPost : String := "
func private %f(v0.objref<@s>, v1.objref<[i64; 4]>, v2.i256, v8.i8) -> i256 {
    block0:
        v15.i256 = call %g;
        return v15;
}
"

#guard accepts objTypes (objPre "v3.objref<i64> = obj.proj v0 1.i64;") objPost
#guard accepts objTypes (objPre "v3.objref<i64> = obj.index v1 v2;") objPost
#guard accepts objTypes (objPre "v3.@s = obj.load v0;") objPost
#guard accepts objTypes (objPre "v3.objref<i256> = obj.proj v0 0.i64;\n        v4.i256 = obj.load v3;") objPost

/- Rejected: a variable index through a struct (`gepOffset` reads a field from it: stuck past the last one), a result
   declared at a type no address fits, a load declared at another type than the object's. -/
#guard rejects "an obj.proj of a base" objTypes (objPre "v3.objref<i64> = obj.proj v0 v2;") objPost
#guard rejects "an obj.index of a base" objTypes (objPre "v3.i8 = obj.index v1 v2;") objPost
#guard rejects "an obj.load of a reference" objTypes (objPre "v3.i64 = obj.load v0;") objPost

/-! ## The statements of enums (E1)

A value declared at an enum is a variant of it: `enum.tag`, `enum.is_variant` and `enum.extract` (`ub` at another
variant) read its parts, `enum.make` builds one; `enum.proj` computes an address; `enum.get_tag` and
`enum.assert_variant_ref` read the object's tag (`ub` where it is unreadable or another variant's). -/

def enumTypes : List String := ["type @e = enum {\n#a(i256),\n#b,\n};"]

def enumPre (stmts : String) : String := "
func private %f(v5.@e, v6.objref<@e>, v2.i256) -> i256 {
    block0:
        @STMTS@
        v15.i256 = call %g;
        return v15;
}
".replace "@STMTS@" stmts

def enumPost : String := "
func private %f(v5.@e, v6.objref<@e>, v2.i256) -> i256 {
    block0:
        v15.i256 = call %g;
        return v15;
}
"

#guard accepts enumTypes (enumPre "v3.@e = enum.make @e #a v2;") enumPost
#guard accepts enumTypes (enumPre "v3.@e = enum.make @e #b;") enumPost
#guard accepts enumTypes (enumPre "v3.enumtag(@e) = enum.tag v5;") enumPost
#guard accepts enumTypes (enumPre "v3.i1 = enum.is_variant v5 #b;") enumPost
#guard accepts enumTypes (enumPre "v3.i256 = enum.extract v5 #a 0.i256;") enumPost
#guard accepts enumTypes (enumPre "v3.objref<i256> = enum.proj v6 #a 0.i256;") enumPost
#guard accepts enumTypes (enumPre "v3.objref<@e> = enum.assert_variant_ref v6 #a;") enumPost
#guard accepts enumTypes (enumPre "v3.enumtag(@e) = enum.get_tag v6;") enumPost

/- Rejected: a field that does not fit the variant's, results declared at types the values do not fit, a field the
   variant lacks (`enum.extract` is stuck there). -/
#guard rejects "an enum.make of a variant" enumTypes (enumPre "v3.@e = enum.make @e #a 5.i8;") enumPost
#guard rejects "an enum.tag of a value" enumTypes (enumPre "v3.i8 = enum.tag v5;") enumPost
#guard rejects "an enum.is_variant of a value" enumTypes (enumPre "v3.i8 = enum.is_variant v5 #b;") enumPost
#guard rejects "an enum.extract of a value" enumTypes (enumPre "v3.i256 = enum.extract v5 #a 1.i256;") enumPost
#guard rejects "an enum.proj of a reference" enumTypes (enumPre "v3.i8 = enum.proj v6 #a 0.i256;") enumPost
#guard rejects "an enum.assert_variant_ref of an enum" enumTypes
  (enumPre "v3.i8 = enum.assert_variant_ref v6 #a;") enumPost
#guard rejects "an enum.get_tag of an enum" enumTypes (enumPre "v3.i256 = enum.get_tag v6;") enumPost

/- `agg.make` of a struct with an enum field: a type of values, not of H (E1). -/
def enumAggTypes : List String := enumTypes ++ ["type @t = {@e, i256};"]

#guard accepts enumAggTypes (enumPre "v3.@t = agg.make @t v5 v2;") enumPost
#guard rejects "an agg.make whose type" enumAggTypes (enumPre "v3.@t = agg.make @t v2 v2;") enumPost

/-! ## EVM reads (`s3/adce2`)

Every operation whose run reads the context or the world, or computes a word, is removable when its
result is unused: the model leaves the world as it was, does not exit and never diverges.  The
dispatcher preamble of a contract with no selectors, as the corpus has it, goes with the comparison on
the size. -/

def evmReads : List String := [
  "v2.i256 = evm_address;", "v2.i256 = evm_balance v0;", "v2.i256 = evm_origin;",
  "v2.i256 = evm_caller;", "v2.i256 = evm_call_value;", "v2.i256 = evm_calldata_load v0;",
  "v2.i256 = evm_calldata_size;", "v2.i256 = evm_code_size;", "v2.i256 = evm_gas_price;",
  "v2.i256 = evm_ext_code_size v0;", "v2.i256 = evm_ext_code_hash v0;",
  "v2.i256 = evm_return_data_size;", "v2.i256 = evm_block_hash v0;", "v2.i256 = evm_coin_base;",
  "v2.i256 = evm_timestamp;", "v2.i256 = evm_number;", "v2.i256 = evm_prev_randao;",
  "v2.i256 = evm_gas_limit;", "v2.i256 = evm_chain_id;", "v2.i256 = evm_self_balance;",
  "v2.i256 = evm_base_fee;", "v2.i256 = evm_blob_hash v0;", "v2.i256 = evm_blob_base_fee;",
  "v2.i256 = evm_code_load v0;", "v2.i256 = evm_sload v0;", "v2.i256 = evm_tload v0;",
  "v2.i256 = evm_add_mod v0 v1 v0;", "v2.i256 = evm_mul_mod v0 v1 v0;",
  "v2.i256 = evm_mload v0;", "v2.i256 = evm_keccak256 v0 v1;",
  "v2.i256 = evm_keccak256_words v0 v1;"]

#guard evmReads.all fun stmt => accepts [] (scalarPre stmt) scalarPost

#guard accepts [] (scalarPre "v2.i256 = evm_calldata_size;\n        v3.i1 = lt v2 4.i256;") scalarPost
#guard accepts [] (scalarPre "v2.i256 = evm_calldata_load 0.i256;\n        v3.i256 = shr 224.i256 v2;") scalarPost

/- Refused: the result at another width (the word does not fit), a store, a copy, a log, a call, `gas`
   (it takes the next entry of the feed), an aggregate operand. -/
#guard rejects "an EVM operation that is not a read" [] (scalarPre "v2.i8 = evm_calldata_size;") scalarPost
#guard rejects "an EVM operation that is not a read" [] (scalarPre "evm_calldata_copy v0 v1 v0;") scalarPost
#guard rejects "an EVM operation that is not a read" [] (scalarPre "evm_log0 v0 v1;") scalarPost
#guard rejects "an EVM operation that is not a read" [] (scalarPre "evm_tstore v0 v1;") scalarPost
#guard rejects "an EVM operation that is not a read"
  l1 aggReadPre aggReadPost

/-! ## Phis -/

/-- A diamond joining two `agg.make`s by a phi nothing uses: the phi and the `agg.make`s go. -/
def diamondPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.@layout_1 = agg.make @layout_1 v0;
        jump block3;

    block2:
        v3.@layout_1 = agg.make @layout_1 v0;
        jump block3;

    block3:
        v4.@layout_1 = phi (v2 block1) (v3 block2);
        return v0;
}
"
def diamondPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return v0;
}
"
#guard accepts l1 diamondPre diamondPost

/-- The phi is removed, an `agg.make` it joins is kept (its value is named by nobody else). -/
def diamondPostKeep : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.@layout_1 = agg.make @layout_1 v0;
        jump block3;

    block2:
        jump block3;

    block3:
        return v0;
}
"
#guard accepts l1 diamondPre diamondPostKeep

/-- The phi is kept and an `agg.make` it takes is removed: the phi names it. -/
def diamondPostPhi : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        v3.@layout_1 = agg.make @layout_1 v0;
        jump block3;

    block3:
        v4.@layout_1 = phi (v2 block1) (v3 block2);
        return v0;
}
"
#guard rejects "named in the output" l1 diamondPre diamondPostPhi

/-- A loop whose phi takes the pointer `v2 = gep v1 1` over the back edge, and nothing else uses
    either: both go. -/
def loopPre : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.*i256 = phi (v0 block0) (v2 block1);
        v2.*i256 = gep v1 1.i64;
        v3.i256 = call %g;
        br v3 block1 block2;

    block2:
        return v3;
}
"
def loopPost : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        jump block1;

    block1:
        v3.i256 = call %g;
        br v3 block1 block2;

    block2:
        return v3;
}
"
#guard accepts [] loopPre loopPost

/-- The `gep` goes but the phi stays: the phi's back edge operand names it. -/
def loopPostPhi : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.*i256 = phi (v0 block0) (v2 block1);
        v3.i256 = call %g;
        br v3 block1 block2;

    block2:
        return v3;
}
"
#guard rejects "named in the output" [] loopPre loopPostPhi

/-- A removed statement whose operand is defined in another block (`Cfg/MiniAdce.lean` cannot). -/
def crossPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.@layout_1 = agg.make @layout_1 v0;
        jump block1;

    block1:
        v2.i256 = extract_value v1 0.i256;
        return v0;
}
"
def crossPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        return v0;
}
"
#guard accepts l1 crossPre crossPost

/-! ## Rejected: what is never removed -/

def effPre (stmt : String) : String := "
func private %f(v0.*i256, v9.i256) -> i256 {
    block0:
        @STMT@
        v4.i256 = call %g;
        return v4;
}
".replace "@STMT@" stmt
def effPost : String := "
func private %f(v0.*i256, v9.i256) -> i256 {
    block0:
        v4.i256 = call %g;
        return v4;
}
"
#guard rejects "a call is never removed" [] (effPre "v1.i256 = call %h v9;") effPost
#guard rejects "a store writes memory" [] (effPre "mstore v0 v9 i256;") effPost
#guard rejects "an alloca adds a memory block" [] (effPre "v1.*i256 = alloca i256;") effPost
#guard rejects "clz exits" [] (effPre "v1.i256 = clz v9;") effPost
#guard rejects "an EVM operation that is not a read" [] (effPre "v1.i256 = evm_gas;") effPost
#guard rejects "an EVM operation that is not a read" [] (effPre "evm_sstore v9 v9;") effPost
#guard rejects "an EVM operation that is not a read" [] (effPre "v1.i256 = evm_msize;") effPost

/-! ## Rejected: not a removal -/

def twoCalls (a b : String) : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %@A@;
        v2.i256 = call %@B@;
        return v2;
}
".replace "@A@" a |>.replace "@B@" b
/- The statements swapped. -/
#guard rejects "a call is never removed" [] (twoCalls "a" "b") (twoCalls "b" "a")
/- A statement changed. -/
#guard rejects "a call is never removed" [] (twoCalls "a" "b") (twoCalls "a" "c")
/- A statement added. -/
#guard rejects "the output has an element the input lacks" [] chainPost chainPre

/-- The terminator changed. -/
def termPost : String := "
func private %f() -> i256 {
    block0:
        v1.i256 = call %g;
        return 0.i256;
}
"
#guard rejects "the terminator differs" l1 chainPre termPost

/-- A block removed. -/
def blockPre : String := "
func private %f() -> i256 {
    block0:
        jump block1;

    block1:
        return 0.i256;
}
"
def blockPost : String := "
func private %f() -> i256 {
    block0:
        return 0.i256;
}
"
#guard rejects "block lists differ" [] blockPre blockPost

/-- The blocks in another order. -/
def blockSwap : String := "
func private %f() -> i256 {
    block1:
        return 0.i256;

    block0:
        jump block1;
}
"
#guard rejects "the ids differ" [] blockPre blockSwap

def namePost : String := (chainPost.replace "%f" "%h")
#guard rejects "the name differs" l1 chainPre namePost

/-- The input is not in strict SSA form (`hPre`): `v2` is used before it is defined. -/
def badPre : String := "
func private %f() -> i256 {
    block0:
        v3.i256 = extract_value v2 0.i256;
        v2.@layout_1 = agg.make @layout_1 5.i256;
        return 0.i256;
}
"
def badPost : String := "
func private %f() -> i256 {
    block0:
        return 0.i256;
}
"
#guard rejects "the input fails hPre" l1 badPre badPost

/-! ## Rejected: the input would be stuck at the removed statement -/

/-- The result is declared `i1`, the field is `i256`: binding it fails. -/
def extractBadPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_1 = agg.make @layout_1 v0;
        v3.i1 = extract_value v2 0.i256;
        return v0;
}
"
def extractBadPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_1 = agg.make @layout_1 v0;
        return v0;
}
"
#guard rejects "an extract_value of a value not declared" l1 extractBadPre extractBadPost

/-- An `extract_value` of a field the type does not have. -/
def extractOobPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_1 = agg.make @layout_1 v0;
        v3.i256 = extract_value v2 1.i256;
        return v0;
}
"
#guard rejects "an extract_value of a value not declared" l1 extractOobPre extractBadPost

/-- An `agg.make` whose field is declared `i1`, not `i256`. -/
def makeBadPre : String := "
func private %f(v0.i1) -> i256 {
    block0:
        v2.@layout_1 = agg.make @layout_1 v0;
        return 0.i256;
}
"
def makeBadPost : String := "
func private %f(v0.i1) -> i256 {
    block0:
        return 0.i256;
}
"
#guard rejects "an agg.make whose type" l1 makeBadPre makeBadPost

/-- An `agg.make` with too few fields. -/
def makeShortPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_2 = agg.make @layout_2 v0;
        return 0.i256;
}
"
def makeShortPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        return 0.i256;
}
"
#guard rejects "an agg.make whose type" l2 makeShortPre makeShortPost

/-- An `mload` whose result is declared `i1`: its value does not fit. -/
def loadBadPre : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        v2.i1 = mload v0 i256;
        v4.i256 = call %g;
        return v4;
}
"
def loadBadPost : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        v4.i256 = call %g;
        return v4;
}
"
#guard rejects "an mload of an operand" [] loadBadPre loadBadPost

/-- A `gep` with a variable index through a struct: the index may be out of range, and the input
    would be stuck. -/
def gepVarPre : String := "
func private %f(v0.*@layout_2, v9.i256) -> i256 {
    block0:
        v1.*i256 = gep v0 0.i64 v9;
        v2.i256 = call %g;
        return v2;
}
"
def gepVarPost : String := "
func private %f(v0.*@layout_2, v9.i256) -> i256 {
    block0:
        v2.i256 = call %g;
        return v2;
}
"
#guard rejects "a gep with an unscalar base, a variable index through a struct" l2 gepVarPre gepVarPost

/-- A `gep` with a struct index past the fields. -/
def gepOobPre : String := "
func private %f(v0.*@layout_2) -> i256 {
    block0:
        v1.*i256 = gep v0 0.i64 2.i64;
        v2.i256 = call %g;
        return v2;
}
"
#guard rejects "a gep with an unscalar base, a variable index through a struct" l2 gepOobPre gepPost

/-- A phi whose operand `v1` is an `i1`, not the phi's `i256`: entering the block would be stuck. -/
def phiBadPre : String := "
func private %f(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v4.i256 = phi (v0 block1) (v0 block2);
        return 0.i256;
}
"
def phiBadPost : String := "
func private %f(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return 0.i256;
}
"
#guard rejects "an incoming operand's type" [] phiBadPre phiBadPost

/-- A terminator names a removed value. -/
def termNamePre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.@layout_1 = agg.make @layout_1 v0;
        v3.i256 = extract_value v2 0.i256;
        return v3;
}
"
def termNamePost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        return v3;
}
"
#guard rejects "named in the output" l1 termNamePre termNamePost

/-! ## The kernel decides the real pair

FeConstant's `input` before and after `mem_adce`, as terms: `decide +kernel` evaluates `hPre`, the
dominator tree and every condition of the check. -/

def kBody (extra : List HStmt) : HFunc :=
  ⟨"input", [], [.int 256],
    [⟨0, [],
      [⟨[(5, .ptr (.struct "layout_1"))], .base (.alloca (.struct "layout_1"))⟩,
       ⟨[(3, .int 256)], .base (.call "impl_CallData__new" [])⟩,
       ⟨[(7, .ptr (.int 256))], .gep (.ptr (.struct "layout_1")) (.var 5) [.imm 64 0, .imm 64 0]⟩,
       ⟨[], .base (.mstore (.var 7) (.var 3) (.int 256))⟩] ++ extra ++
      [⟨[(8, .ptr (.int 256))], .gep (.ptr (.struct "layout_1")) (.var 5) [.imm 64 0, .imm 64 0]⟩,
       ⟨[(9, .int 256)], .base (.mload (.var 8) (.int 256))⟩],
      .base (.ret [.var 9])⟩]⟩

def kPre : HFunc :=
  kBody [⟨[(4, .struct "layout_1")], .aggMake (.struct "layout_1") [.op (.var 3)]⟩]

def kPost : HFunc := kBody []

example : checkFunc [("layout_1", [.int 256])] [] kPre kPost = true := by decide +kernel

/-- The struct table gives the type another field: the `agg.make` has the wrong number of
    operands. -/
example : checkFunc [("layout_1", [.int 256, .int 256])] [] kPre kPost = false := by decide +kernel

/-- No struct table: the type has no fields. -/
example : checkFunc [] [] kPre kPost = false := by decide +kernel

/-- The other way round (a statement added). -/
example : checkFunc [("layout_1", [.int 256])] [] kPost kPre = false := by decide +kernel

end Fe.Sonatina.Cfg.AdceH.Tests
