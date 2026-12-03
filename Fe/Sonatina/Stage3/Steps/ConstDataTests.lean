import Fe.Sonatina.Stage3.Steps.ConstData
import Fe.Sonatina.Stage3.Steps.S13Read

/-!
# Tests of the `const_data` checker (`s3/constdata`, tier 1)

`ConstData.whySec` on hand-written sections (one for each window the pass writes), each with a rejected mutant for each condition,
and on the real `const_data` steps of the corpus fixtures (`Blake2F`, `Probe`: accepted; `Lottery`: refused for a missing tier).
Review 84's and 92's counterexamples are among the mutants: the zero-sized aggregate and the zero fill on an `init` section, an
undeclared `$` symbol read by the input, a non-`$` added global, the scratch of a window read elsewhere, a deferred load that reads
nothing static.  (The affine lookup of tier 2 and its provenance rule, review 92's C1, are not here.)
-/

namespace Fe.Sonatina.Stage3.Place.ConstData.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def hdr (decls : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ decls) ++ "\n"

def readMod (decls : List String) (fns : String) : HModule :=
  match H.Parse.parseModule (hdr decls ++ fns) with
  | .ok m => m
  | .error e => panic! e

def replaceOnce (s a b : String) : String :=
  match s.splitOn a with
  | [x, y] => x ++ b ++ y
  | _ => panic! s!"{a} is not in the text exactly once"

/-- The bytes of a blob for words that are small (below 128): 31 zero bytes and the word's last byte, for each. -/
def blobText (ws : List Nat) : String :=
  "[" ++ ", ".intercalate (ws.flatMap fun w => List.replicate 31 "0" ++ [toString w]) ++ "]"

def blobSym : String := "$__sonatina_const_words_g_0"

/-- The blob global for the words `ws` (a global of the section before has none). -/
def blobDecl (ws : List Nat) : String := s!"global private const [i8; {32 * ws.length}] {blobSym} = {blobText ws};"

def secBefore (decls : List String) (fns : String) : HSection := ⟨readMod decls fns, "main", []⟩

/-- The section after, with the blob's symbol at 4096. -/
def secAfter (decls : List String) (ws : List Nat) (fns : String) : HSection :=
  ⟨readMod (decls ++ [blobDecl ws]) fns, "main", [(blobSym, 4096, 32 * ws.length)]⟩

def why (allowZero : Bool) (decls : List String) (ws : List Nat) (pre post : String) : Option String :=
  whySec allowZero (secBefore decls pre) (secAfter decls ws post)

def accepts (allowZero : Bool) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  let w := why allowZero decls ws pre post
  w.isNone || dbgTrace s!"rejected: {repr w}" fun _ => false

/-- Refused, with the reason `r` (a part of it). -/
def rejects (allowZero : Bool) (r : String) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  match why allowZero decls ws pre post with
  | some e => (e.splitOn r).length > 1 || dbgTrace s!"expected `{r}`, got `{e}`" fun _ => false
  | none => dbgTrace s!"expected `{r}`, accepted" fun _ => false

/-! ## A scalar load at a dynamic index: `S3` -/

def g3 : List String := ["global private const [i256; 3] $g = [10, 20, 30];"]

def s3Pre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        v4.i256 = add v3 1.i256;
        return v4;
}
"

def s3Post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        v4.i256 = add v14 1.i256;
        return v4;
}
"

#guard accepts true g3 [10, 20, 30] s3Pre s3Post
-- the init section may not read the code past its end, but a scalar copy does not
#guard accepts false g3 [10, 20, 30] s3Pre s3Post
-- a copy of 31 bytes, the stride of a byte, the wrong base, the wrong word
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] s3Pre (replaceOnce s3Post "32.i256;\n        v14" "31.i256;\n        v14")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] s3Pre (replaceOnce s3Post "mul v0 32.i256" "mul v0 1.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] s3Pre (replaceOnce s3Post "add v10 v11" "add v10 v0")
#guard rejects true "no blob holds the words of $g" g3 [10, 21, 30] s3Pre s3Post
-- the copy reads the word of another index, the load is at another type
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] s3Pre (replaceOnce s3Post "mload v13 i256" "mload v13 i128")
-- the scratch read by another statement (C4): the output has a statement no window explains
#guard rejects true "the output has statements no window explains" g3 [10, 20, 30] s3Pre
  (replaceOnce s3Post "v4.i256 = add v14 1.i256;" "v4.i256 = add v14 1.i256;\n        mstore v13 v4 i256;")
-- a statement the input keeps changed
#guard rejects true "a statement differs" g3 [10, 20, 30] s3Pre (replaceOnce s3Post "add v14 1.i256" "add v14 2.i256")

/-! ## A static projection and index: the address has an offset -/

def stPre : String := "
func private %f() -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<i256> = const.index v1 2.i256;
        v3.i256 = const.load v2;
        return v3;
}
"

def stPost : String := "
func private %f() -> i256 {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = add v10 64.i256;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v11 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] stPre stPost
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] stPre (replaceOnce stPost "add v10 64.i256" "add v10 32.i256")

/-! ## A reference passed to a function: the parameter is an address -/

def callPre : String := "
func private %g(v0.constref<[i256; 3]>, v1.i256) -> i256 {
    block0:
        v2.constref<i256> = const.index v0 v1;
        v3.i256 = const.load v2;
        return v3;
}
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.i256 = call %g v1 v0;
        return v2;
}
"

def callPost : String := "
func private %g(v0.i256, v1.i256) -> i256 {
    block0:
        v10.i256 = mul v1 32.i256;
        v11.i256 = add v0 v10;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v11 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
func private %f(v0.i256) -> i256 {
    block0:
        v20.i256 = sym_addr $__sonatina_const_words_g_0;
        v2.i256 = call %g v20 v0;
        return v2;
}
"

#guard accepts true g3 [10, 20, 30] callPre callPost
-- the argument is not the address of the reference
#guard rejects true "an argument is not the address of its reference" g3 [10, 20, 30] callPre (replaceOnce callPost "call %g v20 v0" "call %g v0 v0")
#guard rejects true "an argument is not the address of its reference" g3 [10, 20, 30] callPre
  (replaceOnce (replaceOnce callPost "v20.i256 = sym_addr $__sonatina_const_words_g_0;" "v20.i256 = sym_addr $__sonatina_const_words_g_0;\n        v21.i256 = add v20 32.i256;") "call %g v20 v0" "call %g v21 v0")
-- the parameter is still a reference, or another type
#guard rejects true "the parameters differ" g3 [10, 20, 30] callPre (replaceOnce callPost "func private %g(v0.i256," "func private %g(v0.i128,")

/-! ## An aggregate stored: zero fill (`A1a`) and bulk copy (`A1b`) -/

def aTypes : List String := ["type @S = {i256, i256};"]

def aZeroPre : String := "
func private %f(v0.objref<@S>) {
    block0:
        v1.constref<@S> = const.ref $z;
        v2.@S = const.load v1;
        obj.store v0 v2;
        return;
}
"

def aZeroPost : String := "
func private %f(v0.objref<@S>) {
    block0:
        v10.*@S = obj.materialize.stack v0;
        v11.i256 = evm_code_size;
        evm_code_copy v10 v11 64.i256;
        return;
}
"

def zDecls : List String := aTypes ++ ["global private const @S $z = {0, 0};"]

#guard accepts true zDecls [0, 0] aZeroPre aZeroPost
-- review 92's `CodeFits`: no zero fill in a section whose code may be as long as the arguments make it
#guard rejects false "a zero fill that is not one" zDecls [0, 0] aZeroPre aZeroPost
-- the fill of a global with a non-zero leaf, a length that is not the type's
#guard rejects true "a zero fill that is not one" (aTypes ++ ["global private const @S $z = {0, 7};"]) [0, 7] aZeroPre aZeroPost
#guard rejects true "a zero fill that is not one" zDecls [0, 0] aZeroPre (replaceOnce aZeroPost "64.i256" "32.i256")

def aCopyPre : String := replaceOnce aZeroPre "$z" "$g2"

def aCopyPost : String := "
func private %f(v0.objref<@S>) {
    block0:
        v9.i256 = sym_addr $__sonatina_const_words_g_0;
        v10.*@S = obj.materialize.stack v0;
        evm_code_copy v10 v9 64.i256;
        return;
}
"

def cDecls : List String := aTypes ++ ["global private const @S $g2 = {7, 9};"]

#guard accepts false cDecls [7, 9] aCopyPre aCopyPost
#guard rejects false "no blob holds the words of $g2" cDecls [7, 8] aCopyPre aCopyPost
#guard rejects false "a bulk copy that is not one" cDecls [7, 9] aCopyPre (replaceOnce aCopyPost "v10 v9 64.i256" "v10 v10 64.i256")
-- the pointer scratch read by another statement
#guard rejects false "the output has statements no window explains" cDecls [7, 9] aCopyPre
  (replaceOnce aCopyPost "return;" "mstore v10 v9 i256;\n        return;")

/-! ## An aggregate used by value: `agg.make` (`A2a`) -/

def vPre : String := "
func private %f() -> i256 {
    block0:
        v1.constref<@S> = const.ref $g2;
        v2.@S = const.load v1;
        v3.i256 = extract_value v2 1.i256;
        return v3;
}
"

def vPost : String := "
func private %f() -> i256 {
    block0:
        v10.@S = agg.make @S 7.i256 9.i256;
        v3.i256 = extract_value v10 1.i256;
        return v3;
}
"

#guard accepts false cDecls [7, 9] vPre vPost
#guard rejects false "an agg.make differs from the constant" cDecls [7, 9] vPre (replaceOnce vPost "7.i256 9.i256" "7.i256 8.i256")
#guard rejects false "the output lacks an agg.make of the constant" cDecls [7, 9] vPre
  (replaceOnce vPost "v10.@S = agg.make @S 7.i256 9.i256;" "v10.i256 = add 7.i256 9.i256;")

/-! ## The section: globals, symbols, functions the pass left alone -/

-- (the reader refuses two globals of one name) a blob that is no $ symbol, a symbol that does not fit the blob
def nonDollar : HSection :=
  let S' := secAfter g3 [10, 20, 30] s3Post
  { S' with
    module := { S'.module with globals := S'.module.globals.map fun g => if g.name == blobSym then { g with name := "words" } else g }
    symbols := [("words", 4096, 96)] }

#guard whySec true (secBefore g3 s3Pre) nonDollar == some "the added global words is not a $ symbol"

def blobBad : HSection :=
  { secAfter g3 [10, 20, 30] s3Post with symbols := [(blobSym, 4096, 32)] }

#guard (whySec true (secBefore g3 s3Pre) blobBad == some "the added global $__sonatina_const_words_g_0: its symbol or its bytes do not fit")
-- the entry, the structs, the function names
#guard (whySec true (secBefore g3 s3Pre) { secAfter g3 [10, 20, 30] s3Post with entry := "other" } == some "the entry differs")
-- the input reads a blob that it does not declare (review 84, finding 3)
#guard rejects true "which is no global of the input" g3 [10, 20, 30]
  (replaceOnce s3Pre "v4.i256 = add v3 1.i256;" "v5.i256 = sym_addr $__sonatina_const_words_g_0;\n        v4.i256 = add v3 v5;")
  (replaceOnce s3Post "v4.i256 = add v14 1.i256;" "v5.i256 = sym_addr $__sonatina_const_words_g_0;\n        v4.i256 = add v14 v5;")
-- a function the pass left alone that still has a constant reference
#guard rejects true "a function the pass left alone has a constant reference" g3 [10, 20, 30] s3Pre s3Pre
-- the symbol table changed off the blob
#guard (whySec true { secBefore g3 s3Pre with symbols := [("f", 3, 4)] } (secAfter g3 [10, 20, 30] s3Post)
  == some "the symbols differ off the added globals")

/-! ## A reference that is not read: erased, nothing replaces it -/

def erasePre : String := "
func private %f() -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<[i256; 3]> = const.ref $g;
        return 3.i256;
}
"

def erasePost : String := "
func private %f() -> i256 {
    block0:
        return 3.i256;
}
"

#guard accepts true g3 [10, 20, 30] erasePre erasePost
-- a statement the output has that no window explains
#guard rejects true "the output has statements no window explains" g3 [10, 20, 30] erasePre
  (replaceOnce erasePost "return 3.i256;" "evm_sstore 1.i256 2.i256;\n        return 3.i256;")

/-! ## Real steps of corpus fixtures -/

def load (file : String) : IO (Early.Front.Rec × H.Object) := do
  let text ← IO.FS.readFile file
  match S13.objectsOf text with
  | .ok (f, d, e, m, r, h, _) => pure (f, d.before (e.before (m.before (r.before h))))
  | .error err => throw (IO.userError s!"{file}: {err}")

/-- The first byte of every added blob incremented. -/
def flipBlob (g : HGlobal) : HGlobal :=
  if g.name.startsWith "$__sonatina_const_words" then
    match g.init with
    | .array (.int n :: rest) => { g with init := .array (.int (n + 1) :: rest) }
    | _ => g
  else g

def flipBlobs (S : HSection) : HSection := { S with module := { S.module with globals := S.module.globals.map flipBlob } }

/-- The object just after `const_data` and its step. -/
def stepOf (f : Early.Front.Rec) (b : H.Object) : Option (Early.Head.DChanged × H.Object) :=
  let h7 := f.objLower.apply Early.Head.DChanged.before b
  let h6 := f.objLoadStore.apply Pre.Changed.before h7
  let h5 := f.objAbiElide.apply Pre.Changed.before h6
  let h4 := f.objByvalAbi.apply Pre.Changed.before h5
  let h3 := f.objOutParam.apply Pre.Changed.before h4
  let h2 := f.objectCombine.apply Pre.Changed.before h3
  match f.constData with
  | .step c => some (c, h2)
  | .unread _ => none

#eval show IO Unit from do
  for file in ["Fe/Sonatina/Stage3/Place/Tests/Blake2F.O0.sidecar.json", "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"] do
    let (f, b) ← load file
    let some (c, h2) := stepOf f b | throw (IO.userError s!"{file}: const_data unread")
    let h1 := c.before h2
    unless (ConstData.why h1 h2).isNone && ConstData.check h1 h2 do throw (IO.userError s!"{file}: refused: {repr (ConstData.why h1 h2)}")
  -- Blake2F: a byte of the blob changed: the words no blob holds are the constant's
  let (f, b) ← load "Fe/Sonatina/Stage3/Place/Tests/Blake2F.O0.sidecar.json"
  let some (c, h2) := stepOf f b | throw (IO.userError "Blake2F: const_data unread")
  let h1 := c.before h2
  let bad : H.Object := { h2 with runtime := flipBlobs h2.runtime }
  match ConstData.why h1 bad with
  | some ("runtime", e) => unless (e.splitOn "no blob holds").length > 1 do throw (IO.userError s!"Blake2F bad blob: {e}")
  | other => throw (IO.userError s!"Blake2F bad blob: {repr other}")
  -- the init section zero-filled where it may not (the runtime's zero fills read in the init)
  match ConstData.why { h1 with init := h1.runtime } { h2 with init := h2.runtime } with
  | some ("init", e) => unless (e.splitOn "a zero fill that is not one").length > 1 do throw (IO.userError s!"Blake2F init: {e}")
  | other => throw (IO.userError s!"Blake2F init: {repr other}")
  -- Lottery: a fresh aggregate allocated for the load (tier 2) is refused as such
  let (f, b) ← load "Fe/Sonatina/Stage3/Place/Tests/Lottery.O0.sidecar.json"
  let some (c, h2) := stepOf f b | throw (IO.userError "Lottery: const_data unread")
  match ConstData.why (c.before h2) h2 with
  | some ("runtime", e) => unless (e.splitOn "unmatched aggregate const.load").length > 1 do throw (IO.userError s!"Lottery: {e}")
  | other => throw (IO.userError s!"Lottery: {repr other}")

end Fe.Sonatina.Stage3.Place.ConstData.Tests
