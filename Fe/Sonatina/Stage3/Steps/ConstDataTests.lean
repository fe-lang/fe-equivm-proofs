import Fe.Sonatina.Stage3.Steps.ConstData
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.H.Tests

/-!
# Tests of the `const_data` checker (`s3/constdata`, tier 1)

`ConstData.whySec` on hand-written sections (one for each window the pass writes), each with a rejected mutant for each condition,
and on the real `const_data` steps of the corpus fixtures (`Blake2F`, `Probe`, `Lottery`: accepted, each with a changed blob refused).
Review 84's and 92's counterexamples are among the mutants: the zero-sized aggregate and the zero fill on an `init` section, an
undeclared `$` symbol read by the input, a non-`$` added global, the scratch of a window read elsewhere, a deferred load that reads
nothing static.  (The affine lookup of tier 2 and its provenance rule, review 92's C1, are not here.)
-/

namespace Fe.Sonatina.Stage3.Place.ConstData.Tests

open Lean Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

def hdr (decls : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ decls) ++ "\n"

def parseMod (decls : List String) (fns : String) : Except String HModule := H.Parse.parseModule (hdr decls ++ fns)

def readMod (decls : List String) (fns : String) : HModule :=
  match parseMod decls fns with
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

/-- Why the pair is refused: text that does not parse is refused as such, so no test passes on it by accident. -/
def why (allowZero : Bool) (decls : List String) (ws : List Nat) (pre post : String) : Option String :=
  match parseMod decls pre, parseMod (decls ++ [blobDecl ws]) post with
  | .ok b, .ok a => whySec allowZero ⟨b, "main", []⟩ ⟨a, "main", [(blobSym, 4096, 32 * ws.length)]⟩
  | .error e, _ => some s!"unparsable input: {e}"
  | _, .error e => some s!"unparsable output: {e}"

def accepts (allowZero : Bool) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  let w := why allowZero decls ws pre post
  w.isNone || dbgTrace s!"rejected: {repr w}" fun _ => false

/-- Refused, with the reason `r` (a part of it). -/
def rejects (allowZero : Bool) (r : String) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  match why allowZero decls ws pre post with
  | some e => (e.splitOn r).length > 1 || dbgTrace s!"expected `{r}`, got `{e}`" fun _ => false
  | none => dbgTrace s!"expected `{r}`, accepted" fun _ => false

/-- Why the walk of the first function of the pair refuses, without the strict-SSA guard of `checkFunc` (which refuses first on a
    hand-made input that defines an id twice or uses it before its definition). -/
def walkWhy (decls : List String) (ws : List Nat) (pre post : String) : Option String :=
  let b := readMod decls pre
  let a := readMod (decls ++ [blobDecl ws]) post
  let f := b.funcs.head!
  let f' := a.funcs.head!
  let fx := fxOf (secCx true ⟨b, "main", []⟩ ⟨a, "main", [(blobSym, 4096, 32 * ws.length)]⟩) f
  let T := Steps.domTree f.skel
  match walkBlocks fx (fun id => T.idom.find? id) { org := org0Of f } [] (byDepth (domDepth T) [] (f.blocks.zip f'.blocks)) with
  | .ok _ => none
  | .error e => some e

def walkRefuses (r : String) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  match walkWhy decls ws pre post with
  | some e => (e.splitOn r).length > 1 || dbgTrace s!"expected `{r}`, got `{e}`" fun _ => false
  | none => dbgTrace s!"expected `{r}`, the walk accepts" fun _ => false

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

-- text that does not parse is neither accepted nor refused for a reason of the checker
#guard (why true g3 [10, 20, 30] "func garbage" s3Post).any (·.startsWith "unparsable input")
#guard (why true g3 [10, 20, 30] s3Pre "func garbage").any (·.startsWith "unparsable output")
#guard (why true g3 [10, 20, 30] "func garbage" "func garbage").isSome
#guard !((why true g3 [10, 20, 30] s3Pre "func garbage").any fun e => (e.splitOn "a statement differs").length > 1)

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
-- the index must be an `i256`: the output multiplies it by the stride
#guard rejects true "an index that is no i256" g3 [10, 20, 30]
  (replaceOnce (replaceOnce s3Pre "func private %f(v0.i256)" "func private %f(v0.i128)") "const.index v1 v0" "const.index v1 v0")
  (replaceOnce s3Post "func private %f(v0.i256)" "func private %f(v0.i128)")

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
-- the blob holds other words than the constant's
#guard rejects true "no blob holds the words of $g" g3 [10, 21, 30] stPre stPost
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] stPre (replaceOnce stPost "add v10 64.i256" "add v10 32.i256")

/-! ## A reference passed to a function: the parameter is an address -/

def callPre : String := "
func private %g(v0.constref<[i256; 3]>, v1.i256) -> i256 {
    block0:
        v2.constref<i256> = const.index v0 1.i256;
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
        v11.i256 = add v0 32.i256;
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

def callDynPre : String := replaceOnce callPre "const.index v0 1.i256" "const.index v0 v1"

def callDynPost : String := replaceOnce callPost "        v11.i256 = add v0 32.i256;"
  "        v10.i256 = mul v1 32.i256;\n        v11.i256 = add v0 v10;"

#guard accepts true g3 [10, 20, 30] callDynPre callDynPost
-- the stride, the index the callee reads, the base
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] callDynPre (replaceOnce callDynPost "mul v1 32.i256" "mul v1 1.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] callDynPre (replaceOnce callDynPost "mul v1 32.i256" "mul v0 32.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] callDynPre (replaceOnce callDynPost "add v0 v10" "add v1 v10")

/-! ## A dynamic index made in another block, and a reference used in another block -/

/-- The index `v0` is defined in `block0`, the reference made and read in `block1`, which `block0` dominates. -/
def domPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        jump block1;
    block1:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def domPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        jump block1;
    block1:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] domPre domPost
-- the copy reads the word of the parameter, not of the index
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] domPre (replaceOnce domPost "mul v0 32.i256" "mul v5 32.i256")

/-- The reference made in `block1` and read in `block2`, which `block1` dominates: the address is computed where the reference was. -/
def crossPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v1.constref<[i256; 3]> = const.ref $g;
        jump block1;
    block1:
        v2.constref<i256> = const.index v1 v0;
        jump block2;
    block2:
        v3.i256 = const.load v2;
        return v3;
}
"

def crossPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        jump block1;
    block1:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        jump block2;
    block2:
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] crossPre crossPost
-- the address of the reference is the one the output computed for another index
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] crossPre (replaceOnce crossPost "mul v0 32.i256" "mul v5 32.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] crossPre (replaceOnce crossPost "mul v0 32.i256" "mul v0 33.i256")
-- a read of the copy's address that is no address the output computed
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] crossPre (replaceOnce crossPost "evm_code_copy v13 v12" "evm_code_copy v13 v5")

/-- The address computed where the reference is read (`block2`), the reference made in `block1`. -/
def crossPost2 : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        jump block1;
    block1:
        jump block2;
    block2:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] crossPre crossPost2

/-- The reference's block does not dominate the block that reads it (`block2` is also entered from `block3`): the input is not in strict
    SSA form, which the checker refuses before it looks at a window. -/
def nonDomPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v1.constref<[i256; 3]> = const.ref $g;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v2.constref<i256> = const.index v1 v0;
        jump block2;
    block3:
        jump block2;
    block2:
        v3.i256 = const.load v2;
        return v3;
}
"

def nonDomPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        jump block2;
    block3:
        jump block2;
    block2:
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard rejects true "the input is not in strict SSA form" g3 [10, 20, 30] nonDomPre nonDomPost

/-- The index is defined again on a path that does not pass the reference's block (`block3` defines `v0` too): not SSA either. -/
def redefPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v1.constref<[i256; 3]> = const.ref $g;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
    block3:
        v0.i256 = add v5 2.i256;
        return v0;
}
"

def redefPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
    block3:
        v0.i256 = add v5 2.i256;
        return v0;
}
"

#guard rejects true "the input is not in strict SSA form" g3 [10, 20, 30] redefPre redefPost

/-- The index `v0` is defined in the block of the reference, before it: the walk freezes the results of a statement it has kept. -/
def sameBlockPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v0.i256 = add v5 1.i256;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def sameBlockPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = add v5 1.i256;
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] sameBlockPre sameBlockPost
-- the address reads the parameter or another stride, not the index the block defines; the definition of the index differs
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] sameBlockPre (replaceOnce sameBlockPost "mul v0 32.i256" "mul v5 32.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] sameBlockPre (replaceOnce sameBlockPost "mul v0 32.i256" "mul v0 33.i256")
#guard rejects true "a statement differs" g3 [10, 20, 30] sameBlockPre (replaceOnce sameBlockPost "add v5 1.i256" "add v5 2.i256")

/-- The index is defined AFTER the reference that takes it: not in strict SSA form.  The input is refused for that, and the walk, asked without
    that guard, refuses the index too: it is not frozen yet. -/
def afterPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<i256> = const.index v1 v0;
        v0.i256 = add v5 1.i256;
        v3.i256 = const.load v2;
        return v3;
}
"

#guard rejects true "the input is not in strict SSA form" g3 [10, 20, 30] afterPre sameBlockPost
#guard walkRefuses "an index the block defines (no reaching-definition condition)" g3 [10, 20, 30] afterPre sameBlockPost

/-- The index is defined twice in the block (`v0` before and after the reference): not SSA; the input is refused. -/
def twiceIdxPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v0.i256 = add v5 1.i256;
        v2.constref<i256> = const.index v1 v0;
        v0.i256 = add v5 2.i256;
        v3.i256 = const.load v2;
        return v3;
}
"

#guard rejects true "the input is not in strict SSA form" g3 [10, 20, 30] twiceIdxPre sameBlockPost

/-- The index is the result of a call the pass kept. -/
def callIdxPre : String := "
func private %h() -> i256 {
    block0:
        return 1.i256;
}
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v0.i256 = call %h;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def callIdxPost : String := "
func private %h() -> i256 {
    block0:
        return 1.i256;
}
func private %f(v5.i256) -> i256 {
    block0:
        v0.i256 = call %h;
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] callIdxPre callIdxPost
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] callIdxPre (replaceOnce callIdxPost "mul v0 32.i256" "mul v5 32.i256")

/-- The index is a load the pass renamed (it holds no id of the input in the output): not frozen, and refused as an index. -/
def loadIdxPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v2.constref<i256> = const.index v1 v5;
        v0.i256 = const.load v2;
        v4.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v4;
        return v3;
}
"

def loadIdxPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v5 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        v15.i256 = mul v14 32.i256;
        v16.i256 = add v10 v15;
        v17.*i256 = alloca i256;
        evm_code_copy v17 v16 32.i256;
        v18.i256 = mload v17 i256;
        return v18;
}
"

#guard rejects true "an index that is a reference or a value the pass removed" g3 [10, 20, 30] loadIdxPre loadIdxPost

/-- The index is a phi of the block that reads it, in a loop that is its own body: rebound at every iteration, a read in the block is of the
    iteration's value.  The block ends in the branch back to itself. -/
def selfPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        jump block1;
    block1:
        v2.i256 = phi (v0 block0) (v7 block1);
        v3.constref<i256> = const.index v1 v2;
        v5.i256 = const.load v3;
        v7.i256 = add v2 1.i256;
        v6.i1 = lt v7 3.i256;
        br v6 block1 block2;
    block2:
        return v5;
}
"

def selfPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;
    block1:
        v2.i256 = phi (v0 block0) (v7 block1);
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v2 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        v7.i256 = add v2 1.i256;
        v6.i1 = lt v7 3.i256;
        br v6 block1 block2;
    block2:
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] selfPre selfPost
-- the address reads the loop's initial index, or the next one (not yet defined where the address is computed)
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] selfPre (replaceOnce selfPost "mul v2 32.i256" "mul v0 32.i256")
#guard rejects true "the output is not in strict SSA form" g3 [10, 20, 30] selfPre (replaceOnce selfPost "mul v2 32.i256" "mul v7 32.i256")
-- the read returns another value
#guard rejects true "the terminator differs" g3 [10, 20, 30] selfPre (replaceOnce selfPost "return v14;" "return v7;")

/-- The index is a phi at the join of a branch. -/
def phiPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block2;
    block1:
        jump block3;
    block2:
        v8.i256 = add v5 2.i256;
        jump block3;
    block3:
        v0.i256 = phi (v5 block1) (v8 block2);
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def phiPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v4.i1 = lt v5 3.i256;
        br v4 block1 block2;
    block1:
        jump block3;
    block2:
        v8.i256 = add v5 2.i256;
        jump block3;
    block3:
        v0.i256 = phi (v5 block1) (v8 block2);
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] phiPre phiPost
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] phiPre (replaceOnce phiPost "mul v0 32.i256" "mul v5 32.i256")
-- the other incoming value of the phi is not defined on every path to the block
#guard rejects true "the output is not in strict SSA form" g3 [10, 20, 30] phiPre (replaceOnce phiPost "mul v0 32.i256" "mul v8 32.i256")

/-- The index is defined in `block1` and the reference made there; it is read in `block2`, which `block1` dominates. -/
def defRefPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        jump block1;
    block1:
        v0.i256 = add v5 1.i256;
        v2.constref<i256> = const.index v1 v0;
        jump block2;
    block2:
        v3.i256 = const.load v2;
        return v3;
}
"

def defRefPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        jump block1;
    block1:
        v0.i256 = add v5 1.i256;
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        jump block2;
    block2:
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard accepts true g3 [10, 20, 30] defRefPre defRefPost
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] defRefPre (replaceOnce defRefPost "mul v0 32.i256" "mul v5 32.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] defRefPre (replaceOnce defRefPost "evm_code_copy v13 v12" "evm_code_copy v13 v11")

/-- The reference is made in `block1` (where its index is defined) and read in `block2`, which `block1` does not dominate: not SSA, so the
    input is refused; the walk, asked without that guard, refuses the read too (`block2` starts with what its dominator `block0` ended
    with). -/
def otherPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v0.i256 = add v5 1.i256;
        v2.constref<i256> = const.index v1 v0;
        jump block2;
    block3:
        jump block2;
    block2:
        v3.i256 = const.load v2;
        return v3;
}
"

def otherPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v4.i1 = lt v5 3.i256;
        br v4 block1 block3;
    block1:
        v0.i256 = add v5 1.i256;
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        jump block2;
    block3:
        jump block2;
    block2:
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
"

#guard rejects true "the input is not in strict SSA form" g3 [10, 20, 30] otherPre otherPost
#guard walkRefuses "a reference with a dynamic index made in another block" g3 [10, 20, 30] otherPre otherPost

/-- A loop: the index `v2` is the header's phi, rebound at every iteration.  The reference is made in `block2` and read where `load2` and
    `load3` say: in `block2` (the control) or in `block3` (a use in another block). -/
def loopPre (load2 load3 : String) : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        jump block1;
    block1:
        v2.i256 = phi (v0 block0) (v7 block3);
        v6.i1 = lt v2 3.i256;
        br v6 block2 block4;
    block2:
        v3.constref<i256> = const.index v1 v2;
{load2}        jump block3;
    block3:
{load3}        v7.i256 = add v2 1.i256;
        jump block1;
    block4:
        return 0.i256;
}
"

/-- The output: the references are gone, the read is the window the text gives. -/
def loopPost (load2 load3 : String) : String := replaceOnce (replaceOnce (loopPre load2 load3)
  "        v1.constref<[i256; 3]> = const.ref $g;\n" "") "        v3.constref<i256> = const.index v1 v2;\n" ""

def loopWindow (v : String) : String := s!"        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul {v} 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
"

def loadOf : String := "        v5.i256 = const.load v3;\n"

-- the read in the block of the reference is accepted
#guard accepts true g3 [10, 20, 30] (loopPre loadOf "") (loopPost (loopWindow "v2") "")
-- the read in the next block, which the reference's block dominates, is accepted too: the header's phi is not rebound before it
#guard accepts true g3 [10, 20, 30] (loopPre "" loadOf) (loopPost "" (loopWindow "v2"))
-- the loop's initial index is another address
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] (loopPre "" loadOf) (loopPost "" (loopWindow "v0"))

/-- The reference made in the loop header with an index from before the loop, read in the body and after the loop; the address is computed
    where the reference is made. -/
def hdrPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $g;
        v9.i256 = add v0 1.i256;
        jump block1;
    block1:
        v2.i256 = phi (v0 block0) (v7 block3);
        v3.constref<i256> = const.index v1 v9;
        v6.i1 = lt v2 3.i256;
        br v6 block2 block4;
    block2:
        v5.i256 = const.load v3;
        jump block3;
    block3:
        v7.i256 = add v2 1.i256;
        jump block1;
    block4:
        v8.i256 = const.load v3;
        return v8;
}
"

def hdrPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v9.i256 = add v0 1.i256;
        jump block1;
    block1:
        v2.i256 = phi (v0 block0) (v7 block3);
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v9 32.i256;
        v12.i256 = add v10 v11;
        v6.i1 = lt v2 3.i256;
        br v6 block2 block4;
    block2:
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        jump block3;
    block3:
        v7.i256 = add v2 1.i256;
        jump block1;
    block4:
        v15.*i256 = alloca i256;
        evm_code_copy v15 v12 32.i256;
        v16.i256 = mload v15 i256;
        return v16;
}
"

#guard accepts true g3 [10, 20, 30] hdrPre hdrPost
-- the address computed where the reference is made reads another index (the parameter, or the loop's phi, which the header defines)
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] hdrPre (replaceOnce hdrPost "mul v9 32.i256" "mul v0 32.i256")
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] hdrPre (replaceOnce hdrPost "mul v9 32.i256" "mul v2 32.i256")
-- the read after the loop copies from the address of another reference
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] hdrPre (replaceOnce hdrPost "evm_code_copy v15 v12" "evm_code_copy v15 v10")

/-- The reference made in the loop header with the header's own phi as index, read in the body and after the loop; the address is computed
    where the reference is made, from the phi (frozen after the phis of its block). -/
def hdrPhiPre : String := replaceOnce hdrPre "const.index v1 v9" "const.index v1 v2"

def hdrPhiPost : String := replaceOnce hdrPost "mul v9 32.i256" "mul v2 32.i256"

#guard accepts true g3 [10, 20, 30] hdrPhiPre hdrPhiPost
-- the address reads the index from before the loop, or the next iteration's index
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] hdrPhiPre (replaceOnce hdrPhiPost "mul v2 32.i256" "mul v9 32.i256")
#guard rejects true "the output is not in strict SSA form" g3 [10, 20, 30] hdrPhiPre (replaceOnce hdrPhiPost "mul v2 32.i256" "mul v7 32.i256")
-- the read after the loop copies from the address of another reference
#guard rejects true "unmatched scalar const.load" g3 [10, 20, 30] hdrPhiPre (replaceOnce hdrPhiPost "evm_code_copy v15 v12" "evm_code_copy v15 v10")

/-- The edges the check walks: a block starting with a reference the end of its predecessor lacks is refused; a hand-made table. -/
def edgeBlocks : List (HBlock × HBlock) :=
  match parseMod g3 domPre with
  | .ok m => (m.funcs.head!.blocks.map fun b => (b, b))
  | .error e => panic! e

def edgeEnd (locIn loc : List Nat) : End := ⟨[], locIn, [], loc⟩

-- every start is among the ends
#guard match checkEdges (fun _ => true) [(0, edgeEnd [] [7]), (1, edgeEnd [7] [])] edgeBlocks with | .ok () => true | .error _ => false
-- block1 starts with a reference its predecessor does not end with
#guard match checkEdges (fun _ => true) [(0, edgeEnd [] []), (1, edgeEnd [7] [])] edgeBlocks with
  | .error e => (e.splitOn "lacks").length > 1 | .ok () => false
-- an unreachable predecessor is not asked
#guard match checkEdges (fun b => b != 0) [(0, edgeEnd [] []), (1, edgeEnd [7] [])] edgeBlocks with | .ok () => true | .error _ => false

/-! ## An index that holds a pointer, run under two oracles

`ptr_to_int` of an `alloca` is an `i256` whose word the oracle chooses: `apart` puts blocks at huge words, `same` all at `0x80`.  The
function `f` reads `$g` (200 words) at that index; `main` calls it with the word of a pointer.  The checker accepts the pair for any index
value, and run: under `same` both read word `0x80` of `$g` and return it (the output reads it from the code, where the blob is at 4096);
under `apart` the index is out of range and the input is `ub`, which any output refines.  Text that does not parse is a failure of the
helpers (`ptrRuns` is `none`), never two equal outcomes. -/

def ptrWs : List Nat := (List.range 200).map (· % 100 + 1)

def ptrDecls : List String := [s!"global private const [i256; 200] $g = [{", ".intercalate (ptrWs.map toString)}];"]

def ptrMain : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        v0.i256 = ptr_to_int v9 i256;
        v1.i256 = call %f v0;
        evm_return_word v1;
}
"

def ptrPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 200]> = const.ref $g;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
" ++ ptrMain

def ptrPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.*i256 = alloca i256;
        evm_code_copy v13 v12 32.i256;
        v14.i256 = mload v13 i256;
        return v14;
}
" ++ ptrMain

/-- The code the output runs on: the blob of `ws` at 4096. -/
def codeOf (ws : List Nat) : ByteArray :=
  ⟨((List.replicate 4096 0 ++ ws.flatMap fun w => List.replicate 31 0 ++ [w]).map fun (n : Nat) => n.toUInt8).toArray⟩

def outcomeCode (o : Oracle) (code : ByteArray) (h : H.Object) : String :=
  let I : ExecutionEnv := { (default : ExecutionEnv) with header.fork := .Osaka, perm := true, code }
  match runRuntime 100000 o h I (World.init ((∅ : AccountMap).insert I.codeOwner default) default) with
  | .halt (.ends (.error (.stop d _))) _ => s!"return {d.toList}"
  | .halt (.ends (.error (.revert d))) _ => s!"revert {d.toList}"
  | .halt (.ends (.error .trap)) _ => "trap"
  | .halt (.ends (.error .oob)) _ => "oob"
  | .halt (.ends _) _ => "ends"
  | .halt .ub _ => "ub"
  | .halt .exhausted _ => "exhausted"
  | .stuck w => s!"stuck {w}"
  | .diverge _ => "diverge"
  | .fuel => "fuel"
  | .badOracle w => s!"badOracle {w}"
  | .ok _ => "returns"

/-- The outcomes of the two programs under `o`: the section before, and the section after on the code that holds the blob; `none` if either
    does not parse. -/
def ptrRuns (o : Oracle) (decls : List String) (ws : List Nat) (pre post : String) : Option (String × String) := do
  let b ← (parseMod decls pre).toOption
  let a ← (parseMod (decls ++ [blobDecl ws]) post).toOption
  let sb : HSection := ⟨b, "main", []⟩
  let sa : HSection := ⟨a, "main", [(blobSym, 4096, 32 * ws.length)]⟩
  pure (outcomeCode o (codeOf ws) ⟨sb, sb⟩, outcomeCode o (codeOf ws) ⟨sa, sa⟩)

/-- The output refines the input under `o`: the same outcome, or the input is `ub`. -/
def refinesUnder (o : Oracle) (decls : List String) (ws : List Nat) (pre post : String) : Bool :=
  match ptrRuns o decls ws pre post with
  | some (i, r) => i == "ub" || i == r
  | none => false

def word128 : String := s!"return {List.replicate 31 0 ++ [29]}"

#guard accepts true ptrDecls ptrWs ptrPre ptrPost
-- `same`: the pointer's word is 0x80, in range: both read it
#guard ptrRuns H.Tests.same ptrDecls ptrWs ptrPre ptrPost == some (word128, word128)
-- `apart`: the word is out of range, the input is `ub`
#guard (ptrRuns H.Tests.apart ptrDecls ptrWs ptrPre ptrPost).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same ptrDecls ptrWs ptrPre ptrPost && refinesUnder H.Tests.apart ptrDecls ptrWs ptrPre ptrPost
-- an output that reads the next word instead is told apart under `same`, and refused by the checker
#guard !refinesUnder H.Tests.same ptrDecls ptrWs ptrPre (replaceOnce ptrPost "add v10 v11" "add v10 v11;\n        v12.i256 = add v12 32.i256")
#guard rejects true "unmatched scalar const.load" ptrDecls ptrWs ptrPre (replaceOnce ptrPost "mul v0 32.i256" "mul v0 31.i256")
#guard !refinesUnder H.Tests.same ptrDecls ptrWs ptrPre (replaceOnce ptrPost "mul v0 32.i256" "mul v0 31.i256")
-- text that does not parse is no outcome
#guard (ptrRuns H.Tests.same ptrDecls ptrWs "func garbage" ptrPost).isNone
#guard (ptrRuns H.Tests.same ptrDecls ptrWs ptrPre "func garbage").isNone
#guard !refinesUnder H.Tests.same ptrDecls ptrWs "func garbage" "func garbage"

/-! ## The affine lookup (`S2`): `mul i k; add c _` instead of a read of the code

The table `[c, c + k, c + 2k, …]` is the global's whole array and the pass computes `c + k * i`.  The input is `ub` for `i` past the end, so
the output may compute anything there; the window needs no blob (the blob of the global may be there or not). -/

def affDecls : List String := ["global private const [i256; 3] $a = [4, 8, 12];"]

def affPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 3]> = const.ref $a;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def affPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i256 = mul v0 4.i256;
        v11.i256 = add 4.i256 v10;
        return v11;
}
"

#guard accepts true affDecls [4, 8, 12] affPre affPost
#guard accepts false affDecls [4, 8, 12] affPre affPost
-- a window of the pass that has not changed the function's other statements is the only thing matched: each condition
#guard rejects true "unmatched scalar const.load" affDecls [4, 8, 12] affPre (replaceOnce affPost "mul v0 4.i256" "mul v0 5.i256")
#guard rejects true "unmatched scalar const.load" affDecls [4, 8, 12] affPre (replaceOnce affPost "add 4.i256" "add 5.i256")
#guard rejects true "unmatched scalar const.load" affDecls [4, 8, 12] affPre (replaceOnce affPost "mul v0 4.i256" "mul v0 4.i128")
-- the index of another variable
#guard rejects true "unmatched scalar const.load" affDecls [4, 8, 12] (replaceOnce affPre "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)")
  (replaceOnce affPost "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)" |> (replaceOnce · "mul v0 4.i256" "mul v9 4.i256"))
-- the table is no progression of that step
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 3] $a = [4, 8, 13];"] [4, 8, 13] affPre affPost
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 3] $a = [4, 9, 12];"] [4, 9, 12] affPre affPost
-- the stride 1 without a `mul`: an index that holds a pointer would make a pointer of `add`, so it is not matched
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 3] $a = [4, 5, 6];"] [4, 5, 6] affPre
  (replaceOnce (replaceOnce affPost "mul v0 4.i256" "mul v0 1.i256") "add 4.i256 v10" "add 4.i256 v0")
-- with a `mul` it is the window of any stride, 1 and 0 included, and a table of one word whatever the stride
#guard accepts true ["global private const [i256; 3] $a = [4, 5, 6];"] [4, 5, 6] affPre (replaceOnce affPost "mul v0 4.i256" "mul v0 1.i256")
#guard accepts true ["global private const [i256; 3] $a = [4, 4, 4];"] [4, 4, 4] affPre (replaceOnce affPost "mul v0 4.i256" "mul v0 0.i256")
#guard accepts true ["global private const [i256; 1] $a = [4];"] [4]
  (replaceOnce affPre "[i256; 3]" "[i256; 1]") (replaceOnce affPost "mul v0 4.i256" "mul v0 99.i256")
-- the table of one word at a step the progression of two words does not have
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 1] $a = [5];"] [5] (replaceOnce affPre "[i256; 3]" "[i256; 1]") affPost
-- a progression that reaches 2^255 is a leaf of a negative number (the word `2^255` is `-2^255`): it does not match the numbers (the
-- window is then read as a copy from the code, and the pair has no blob)
#guard rejects true "no blob holds the words of $a"
  ["global private const [i256; 2] $a = [57896044618658097711785492504343953926634992332820282019728792003956564819967, -57896044618658097711785492504343953926634992332820282019728792003956564819968];"]
  [1, 2] (replaceOnce affPre "[i256; 3]" "[i256; 2]")
  (replaceOnce (replaceOnce affPost "mul v0 4.i256" "mul v0 1.i256") "add 4.i256" "add 57896044618658097711785492504343953926634992332820282019728792003956564819967.i256")
-- the largest leaf that fits is a window
#guard accepts true
  ["global private const [i256; 2] $a = [57896044618658097711785492504343953926634992332820282019728792003956564819966, 57896044618658097711785492504343953926634992332820282019728792003956564819967];"]
  [1, 2] (replaceOnce affPre "[i256; 3]" "[i256; 2]")
  (replaceOnce (replaceOnce affPost "mul v0 4.i256" "mul v0 1.i256") "add 4.i256" "add 57896044618658097711785492504343953926634992332820282019728792003956564819966.i256")

/-- A table of 200 words `5 + 3 i`, read at the word of a pointer under two oracles: `same` puts every block at `0x80` (in range: both return
    `5 + 3 * 128`), `apart` puts them at huge words (out of range: the input is `ub`).  `mul` of a pointer takes its address word. -/
def affPtrDecls : List String :=
  [s!"global private const [i256; 200] $a = [{", ".intercalate ((List.range 200).map fun i => toString (5 + 3 * i))}];"]

def affPtrPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 200]> = const.ref $a;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
" ++ ptrMain

def affPtrPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i256 = mul v0 3.i256;
        v11.i256 = add 5.i256 v10;
        return v11;
}
" ++ ptrMain

def affWord : String := s!"return {List.replicate 30 0 ++ [1, 133]}"

#guard accepts true affPtrDecls [1] affPtrPre affPtrPost
#guard ptrRuns H.Tests.same affPtrDecls [1] affPtrPre affPtrPost == some (affWord, affWord)
#guard (ptrRuns H.Tests.apart affPtrDecls [1] affPtrPre affPtrPost).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same affPtrDecls [1] affPtrPre affPtrPost && refinesUnder H.Tests.apart affPtrDecls [1] affPtrPre affPtrPost
-- an index past the end of the table: the pointer's word `0x80` is past the three words of `$a`, the input is `ub` and the output computes
-- `4 + 4 * 128`, which refines it (the checker accepts the pair whatever the index holds)
#guard accepts true affDecls [4, 8, 12] (affPre ++ ptrMain) (affPost ++ ptrMain)
#guard (ptrRuns H.Tests.same affDecls [4, 8, 12] (affPre ++ ptrMain) (affPost ++ ptrMain)).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same affDecls [4, 8, 12] (affPre ++ ptrMain) (affPost ++ ptrMain)
-- another stride is told apart under `same`, and refused by the checker
#guard !refinesUnder H.Tests.same affPtrDecls [1] affPtrPre (replaceOnce affPtrPost "mul v0 3.i256" "mul v0 4.i256")
#guard rejects true "no blob holds the words of $a" affPtrDecls [1] affPtrPre (replaceOnce affPtrPost "mul v0 3.i256" "mul v0 4.i256")

/-! ## A small table that is no progression (`Table`): the indicator sum

The table `[c0, w_1, …]` of all-distinct words is read at a variable index by `c0 + Σ_{k ≥ 1} (x == k) * (w_k - c0)` (`eq`, `zext`, `mul`, `add` for each
element `k ≥ 1`, the deltas mod `2^256`): the pass reads no code.  The input is `ub` for an index past the table.  The first word is added as an
immediate, the others to the sum so far.  The base `c0` is the table's first word here, so element 0 has no term. -/

def tDecls : List String := ["global private const [i256; 4] $t = [10, 30, 5, 100];"]
def tWs : List Nat := [10, 30, 5, 100]
-- 5 - 10, a delta that wraps: the writer prints the immediate `2^256 - 5` as `-5`
def tWrap : String := "-5"

def tPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i256; 4]> = const.ref $t;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"

def tPost : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i256 = zext v10 i256;
        v12.i256 = mul v11 20.i256;
        v13.i256 = add 10.i256 v12;
        v14.i1 = eq v0 2.i256;
        v15.i256 = zext v14 i256;
        v16.i256 = mul v15 {tWrap}.i256;
        v17.i256 = add v13 v16;
        v18.i1 = eq v0 3.i256;
        v19.i256 = zext v18 i256;
        v20.i256 = mul v19 90.i256;
        v21.i256 = add v17 v20;
        return v21;
}
"

#guard accepts true tDecls tWs tPre tPost
#guard accepts false tDecls tWs tPre tPost
-- a wrong delta, a wrong first word, a delta that does not wrap
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "mul v11 20.i256" "mul v11 21.i256")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "add 10.i256 v12" "add 11.i256 v12")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost s!"mul v15 {tWrap}.i256" "mul v15 5.i256")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "mul v19 90.i256" "mul v19 91.i256")
-- the comparison of another element, a comparison twice, the comparisons in another order
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "eq v0 2.i256" "eq v0 1.i256")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre
  (replaceOnce (replaceOnce tPost "eq v0 2.i256" "eq v0 3.i256") "eq v0 3.i256;\n        v19" "eq v0 2.i256;\n        v19")
-- a missing element: the sum stops after the second term, or the output returns the sum of the first two
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre
  (replaceOnce (replaceOnce (replaceOnce (replaceOnce tPost "        v18.i1 = eq v0 3.i256;\n" "") "        v19.i256 = zext v18 i256;\n" "")
    "        v20.i256 = mul v19 90.i256;\n" "") "        v21.i256 = add v17 v20;\n        return v21;" "        return v17;")
-- an element of the sum added to the first word instead of the sum so far
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "add v13 v16" "add 10.i256 v16")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "add v17 v20" "add v13 v20")
-- a zero-extension of another comparison, a product of another value
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "zext v14 i256" "zext v10 i256")
#guard rejects true "unmatched scalar const.load" tDecls tWs tPre (replaceOnce tPost "mul v15 " "mul v11 ")
-- the index of another variable
#guard rejects true "unmatched scalar const.load" tDecls tWs (replaceOnce tPre "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)")
  (replaceOnce (replaceOnce tPost "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)") "eq v0 1.i256" "eq v9 1.i256")
-- another table
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 4] $t = [10, 30, 5, 101];"] [10, 30, 5, 101] tPre tPost
-- a table of one element has no window: the pass has nothing to compute
#guard rejects true "unmatched scalar const.load" ["global private const [i256; 1] $t = [10];"] [10] (replaceOnce tPre "[i256; 4]" "[i256; 1]")
  "
func private %f(v0.i256) -> i256 {
    block0:
        return 10.i256;
}
"
-- two elements (one term) and a negative first word
#guard accepts true ["global private const [i256; 2] $t = [10, 30];"] [10, 30] (replaceOnce tPre "[i256; 4]" "[i256; 2]")
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i256 = zext v10 i256;
        v12.i256 = mul v11 20.i256;
        v13.i256 = add 10.i256 v12;
        return v13;
}
"
#guard accepts true ["global private const [i256; 2] $t = [-5, 7];"] [10, 30] (replaceOnce tPre "[i256; 4]" "[i256; 2]")
  s!"
func private %f(v0.i256) -> i256 \{
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i256 = zext v10 i256;
        v12.i256 = mul v11 12.i256;
        v13.i256 = add {tWrap}.i256 v12;
        return v13;
}
"

/-- The runs: the input and the output agree for every index of the table and the input is `ub` past it. -/
def tMain (k : String) : String := s!"
func private %main() \{
    block0:
        v1.i256 = call %f {k}.i256;
        evm_return_word v1;
}
"

def tWord (n : Nat) : String := s!"return {List.replicate 31 0 ++ [n]}"

#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tMain "0") (tPost ++ tMain "0")) == some (tWord 10, tWord 10)
#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tMain "1") (tPost ++ tMain "1")) == some (tWord 30, tWord 30)
#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tMain "2") (tPost ++ tMain "2")) == some (tWord 5, tWord 5)
#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tMain "3") (tPost ++ tMain "3")) == some (tWord 100, tWord 100)
-- past the table the input is `ub` and the output refines it
#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tMain "4") (tPost ++ tMain "4")).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same tDecls tWs (tPre ++ tMain "4") (tPost ++ tMain "4")
-- a wrong delta is told apart by the run
#guard !refinesUnder H.Tests.same tDecls tWs (tPre ++ tMain "1") (replaceOnce tPost "mul v11 20.i256" "mul v11 21.i256" ++ tMain "1")
-- an index that holds a pointer: its word `0x80` is past the table (the input is `ub`), under both oracles
def tPtrMain : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        v0.i256 = ptr_to_int v9 i256;
        v1.i256 = call %f v0;
        evm_return_word v1;
}
"
#guard (ptrRuns H.Tests.same tDecls tWs (tPre ++ tPtrMain) (tPost ++ tPtrMain)).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same tDecls tWs (tPre ++ tPtrMain) (tPost ++ tPtrMain)
#guard refinesUnder H.Tests.apart tDecls tWs (tPre ++ tPtrMain) (tPost ++ tPtrMain)

/-! ## The table at a narrow width, with the terms of zero delta left out

The pass takes the most frequent word `b` of the table as the base and gives a term only to the elements that differ from it, at the width of the
element: `Ecrecover`'s `[i64; 5]` is read as `b + (x == 0) * δ_0 + (x == 4) * δ_4` (`sparse_exceptions`).  The first term adds to the immediate
`b`, the others to the sum so far; the deltas are `w_k - b` mod `2^64`.  The `sext` after the load is a kept statement on the renamed sum. -/

def nwDecls : List String := ["global private const [i64; 5] $t = [1, 3, 3, 3, 9];"]
def nwWs : List Nat := [1, 3, 3, 3, 9]

def nwPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i64; 5]> = const.ref $t;
        v2.constref<i64> = const.index v1 v0;
        v3.i64 = const.load v2;
        v4.i128 = sext v3 i128;
        v5.i256 = zext v4 i256;
        return v5;
}
"

-- the base is 3; element 0 differs by 1 - 3 = -2 (a delta that wraps at i64), element 4 by 9 - 3 = 6; elements 1, 2, 3 have no term
def nwPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 0.i256;
        v11.i64 = zext v10 i64;
        v12.i64 = mul v11 -2.i64;
        v13.i64 = add 3.i64 v12;
        v14.i1 = eq v0 4.i256;
        v15.i64 = zext v14 i64;
        v16.i64 = mul v15 6.i64;
        v17.i64 = add v13 v16;
        v4.i128 = sext v17 i128;
        v5.i256 = zext v4 i256;
        return v5;
}
"

#guard accepts true nwDecls nwWs nwPre nwPost
#guard accepts false nwDecls nwWs nwPre nwPost
-- a skipped term whose delta is not zero: the table has 4 at index 2, the base is 3, the output has no term for it
#guard rejects true "unmatched scalar const.load" ["global private const [i64; 5] $t = [1, 3, 4, 3, 9];"] [1, 3, 4, 3, 9] nwPre nwPost
-- the last element differs from the base and has no term (9 at index 4; the output stops after the term of 0)
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre
  (replaceOnce (replaceOnce (replaceOnce (replaceOnce (replaceOnce nwPost "        v14.i1 = eq v0 4.i256;\n" "")
    "        v15.i64 = zext v14 i64;\n" "") "        v16.i64 = mul v15 6.i64;\n" "") "        v17.i64 = add v13 v16;\n" "")
    "sext v17" "sext v13")
-- the first element differs from the base (1 against 3) and has no term (the output starts at the term of 4)
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre
  (replaceOnce (replaceOnce (replaceOnce (replaceOnce (replaceOnce nwPost "        v10.i1 = eq v0 0.i256;\n" "")
    "        v11.i64 = zext v10 i64;\n" "") "        v12.i64 = mul v11 -2.i64;\n" "") "        v13.i64 = add 3.i64 v12;\n" "")
    "add v13 v16" "add 3.i64 v16")
-- a present term with a wrong delta: 7 where the word 9 needs 6 (and -3 where 1 needs -2)
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "mul v15 6.i64" "mul v15 7.i64")
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "mul v11 -2.i64" "mul v11 -3.i64")
-- a delta that does not wrap: 2^64 - 2 is the word of -2, the unwrapped 2 is not
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "mul v11 -2.i64" "mul v11 2.i64")
-- another base: 4 is no word of the table at the elements 1, 2, 3
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "add 3.i64 v12" "add 4.i64 v12")
-- a sum at a width other than the element's: the table is `[i128; 5]` and the load is an i128, the sum is at i64
def nwPre128 : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<[i128; 5]> = const.ref $t;
        v2.constref<i128> = const.index v1 v0;
        v3.i128 = const.load v2;
        v5.i256 = zext v3 i256;
        return v5;
}
"
def nwPost128 : String := replaceOnce nwPost "        v4.i128 = sext v17 i128;\n        v5.i256 = zext v4 i256;\n        return v5;" "        v5.i256 = zext v17 i256;\n        return v5;"
#guard rejects true "unmatched scalar const.load" ["global private const [i128; 5] $t = [1, 3, 3, 3, 9];"] nwWs nwPre128 nwPost128
-- the zero-extension, the product or the sum at another width than the rest of the term
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "zext v10 i64" "zext v10 i128")
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "mul v11 -2.i64" "mul v11 -2.i128")
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "add 3.i64 v12" "add 3.i128 v12")
-- a comparison at another width: the index is an i256
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "eq v0 4.i256" "eq v0 4.i64")
-- the comparison of the index of another variable
#guard rejects true "unmatched scalar const.load" nwDecls nwWs (replaceOnce nwPre "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)")
  (replaceOnce (replaceOnce nwPost "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)") "eq v0 4.i256" "eq v9 4.i256")
-- the terms in the other order; a term twice and a term for an index past the table (the extra statements are no window: the walk
-- finds them where the input's `sext` is)
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre
  (replaceOnce (replaceOnce nwPost "eq v0 0.i256" "eq v0 4.i256") "eq v0 4.i256;\n        v15" "eq v0 0.i256;\n        v15")
#guard rejects true "a statement differs" nwDecls nwWs nwPre
  (replaceOnce nwPost "        v4.i128 = sext v17 i128;\n" "        v20.i1 = eq v0 4.i256;
        v21.i64 = zext v20 i64;
        v22.i64 = mul v21 6.i64;
        v23.i64 = add v17 v22;
        v4.i128 = sext v23 i128;\n")
#guard rejects true "a statement differs" nwDecls nwWs nwPre
  (replaceOnce nwPost "        v4.i128 = sext v17 i128;\n" "        v20.i1 = eq v0 7.i256;
        v21.i64 = zext v20 i64;
        v22.i64 = mul v21 1.i64;
        v23.i64 = add v17 v22;
        v4.i128 = sext v23 i128;\n")
-- the second term adds to the first word instead of the sum so far
#guard rejects true "unmatched scalar const.load" nwDecls nwWs nwPre (replaceOnce nwPost "add v13 v16" "add 3.i64 v16")
-- an element that does not fit its type: 2^63 is no i64 (the parser refuses such a global, so the last initializer is changed after reading).
-- The reference check refuses it first (no blob can hold the words); the window's own `intFits` test, which the proof needs, is behind it
def nwUnfit (m : HModule) : HModule :=
  { m with globals := m.globals.map fun g =>
      match g.ty, g.init with
      | .array (.int 64) 5, .array (x :: xs) => { g with init := .array (x :: xs.dropLast ++ [.int (2 ^ 63)]) }
      | _, _ => g }
#guard match whySec true ⟨nwUnfit (readMod nwDecls nwPre), "main", []⟩
    ⟨nwUnfit (readMod (nwDecls ++ [blobDecl nwWs]) nwPost), "main", [(blobSym, 4096, 32 * nwWs.length)]⟩ with
  | some e => (e.splitOn "no blob holds the words of $t").length > 1 || dbgTrace s!"got `{e}`" fun _ => false
  | none => dbgTrace "accepted" fun _ => false
-- a table of equal words has no term to match: no window (the terms here are for another table)
#guard rejects true "unmatched scalar const.load" ["global private const [i64; 3] $t = [3, 3, 3];"] [3, 3, 3] (replaceOnce nwPre "[i64; 5]" "[i64; 3]") nwPost

/-- The runs: the input and the output agree for every index of the table and the input is `ub` past it. -/
def nwWord (n : Nat) : String := s!"return {List.replicate 31 0 ++ [n]}"

#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "0") (nwPost ++ tMain "0")) == some (nwWord 1, nwWord 1)
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "1") (nwPost ++ tMain "1")) == some (nwWord 3, nwWord 3)
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "2") (nwPost ++ tMain "2")) == some (nwWord 3, nwWord 3)
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "3") (nwPost ++ tMain "3")) == some (nwWord 3, nwWord 3)
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "4") (nwPost ++ tMain "4")) == some (nwWord 9, nwWord 9)
-- past the table the input is `ub` and the output refines it
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tMain "5") (nwPost ++ tMain "5")).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same nwDecls nwWs (nwPre ++ tMain "5") (nwPost ++ tMain "5")
-- a wrong delta, a wrong base are told apart by the run
#guard !refinesUnder H.Tests.same nwDecls nwWs (nwPre ++ tMain "4") (replaceOnce nwPost "mul v15 6.i64" "mul v15 7.i64" ++ tMain "4")
#guard !refinesUnder H.Tests.same nwDecls nwWs (nwPre ++ tMain "2") (replaceOnce nwPost "add 3.i64 v12" "add 4.i64 v12" ++ tMain "2")
-- the pointer-valued index of `tPtrMain`: its word `0x80` is past the table, under both oracles
#guard (ptrRuns H.Tests.same nwDecls nwWs (nwPre ++ tPtrMain) (nwPost ++ tPtrMain)).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same nwDecls nwWs (nwPre ++ tPtrMain) (nwPost ++ tPtrMain)
#guard refinesUnder H.Tests.apart nwDecls nwWs (nwPre ++ tPtrMain) (nwPost ++ tPtrMain)

-- other shapes: terms in the middle (base 3 at 0, 2, 3, 5), a term of zero delta that is present (element 1), an `i8` and an `i128` table, and an
-- `i256` table with equal words (the old `Table` skipped none)
def nwShape (ty : String) (len : Nat) : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        v1.constref<[{ty}; {len}]> = const.ref $t;
        v2.constref<{ty}> = const.index v1 v0;
        v3.{ty} = const.load v2;
        v4.i256 = zext v3 i256;
        return v4;
}
"

#guard accepts true ["global private const [i64; 6] $t = [3, 7, 3, 3, 9, 3];"] [3, 7, 3, 3, 9, 3] (nwShape "i64" 6)
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i64 = zext v10 i64;
        v12.i64 = mul v11 4.i64;
        v13.i64 = add 3.i64 v12;
        v14.i1 = eq v0 4.i256;
        v15.i64 = zext v14 i64;
        v16.i64 = mul v15 6.i64;
        v17.i64 = add v13 v16;
        v4.i256 = zext v17 i256;
        return v4;
}
"
#guard accepts true ["global private const [i64; 3] $t = [3, 3, 9];"] [3, 3, 9] (nwShape "i64" 3)
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i64 = zext v10 i64;
        v12.i64 = mul v11 0.i64;
        v13.i64 = add 3.i64 v12;
        v14.i1 = eq v0 2.i256;
        v15.i64 = zext v14 i64;
        v16.i64 = mul v15 6.i64;
        v17.i64 = add v13 v16;
        v4.i256 = zext v17 i256;
        return v4;
}
"
#guard accepts true ["global private const [i8; 3] $t = [2, 2, -5];"] [2, 2, 5] (nwShape "i8" 3)
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 2.i256;
        v11.i8 = zext v10 i8;
        v12.i8 = mul v11 -7.i8;
        v13.i8 = add 2.i8 v12;
        v4.i256 = zext v13 i256;
        return v4;
}
"
#guard accepts true ["global private const [i128; 4] $t = [8, 1, 8, 8];"] [8, 1, 8, 8] (nwShape "i128" 4)
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 1.i256;
        v11.i128 = zext v10 i128;
        v12.i128 = mul v11 -7.i128;
        v13.i128 = add 8.i128 v12;
        v4.i256 = zext v13 i256;
        return v4;
}
"
#guard accepts true ["global private const [i256; 4] $t = [10, 10, 5, 10];"] [10, 10, 5, 10] (nwShape "i256" 4)
  "
func private %f(v0.i256) -> i256 {
    block0:
        v10.i1 = eq v0 2.i256;
        v11.i256 = zext v10 i256;
        v12.i256 = mul v11 -5.i256;
        v13.i256 = add 10.i256 v12;
        v4.i256 = zext v13 i256;
        return v4;
}
"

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
-- review 92: no zero fill in a section whose code may be as long as the arguments make it (the code below `2^256`)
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

/-! ### A deferred aggregate load that reads nothing static (review 92's C2)

An aggregate load whose only uses are `obj.store`s is erased and the store carries the copy.  If the input's load is stuck (`ub`: the path
runs past its array), a deferred copy would hide it where the input is `ub` before a later `evm_revert`: the checker refuses a deferred
load with no static initializer.  The in-range program is the control. -/

def idxDecls : List String := aTypes ++ ["global private const [@S; 2] $ga = [{7, 9}, {1, 2}];"]

def idxPre (k : String) : String := replaceOnce "
func private %f(v0.objref<@S>) {
    block0:
        v1.constref<[@S; 2]> = const.ref $ga;
        v5.constref<@S> = const.index v1 K.i256;
        v2.@S = const.load v5;
        obj.store v0 v2;
        return;
}
" "K.i256" s!"{k}.i256"

def idxPost (off : String) : String := replaceOnce s!"
func private %f(v0.objref<@S>) \{
    block0:
        v8.i256 = sym_addr {blobSym};
        v9.i256 = add v8 OFF.i256;
        v10.*@S = obj.materialize.stack v0;
        evm_code_copy v10 v9 64.i256;
        return;
}
" "OFF.i256" s!"{off}.i256"

#guard accepts false idxDecls [7, 9, 1, 2] (idxPre "1") (idxPost "64")
#guard rejects false "a deferred aggregate load that reads nothing static" idxDecls [7, 9, 1, 2] (idxPre "2") (idxPost "128")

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

/-! ## An aggregate used by value, copied into an object (`A2b`)

A load that is returned (not only stored) is written as `v5 = obj.alloc T; v6 = obj.materialize.stack v5`, the copy from the code into the
object (`evm_code_size; evm_code_copy` for zeros, `evm_code_copy` at the reference's address) and `v9 = obj.load v5`.  The ids `v5`, `v6`
(and the code size `v7` of a zero fill) are the window's: read by it and by nothing else. -/

def zlPre : String := "
func private %f() -> @S {
    block0:
        v1.constref<@S> = const.ref $z;
        v2.@S = const.load v1;
        return v2;
}
"

def zlPost : String := "
func private %f() -> @S {
    block0:
        v5.objref<@S> = obj.alloc @S;
        v6.*@S = obj.materialize.stack v5;
        v7.i256 = evm_code_size;
        evm_code_copy v6 v7 64.i256;
        v9.@S = obj.load v5;
        return v9;
}
"

#guard accepts true zDecls [0, 0] zlPre zlPost
-- review 92: no zero fill in a section whose code may be as long as the arguments make it (the code below `2^256`)
#guard rejects false "unmatched by-value aggregate const.load" zDecls [0, 0] zlPre zlPost
-- a fill shorter than the type, a global with a non-zero leaf, a code offset that is not the code's size
#guard rejects true "unmatched by-value aggregate const.load" zDecls [0, 0] zlPre (replaceOnce zlPost "64.i256" "32.i256")
#guard rejects true "unmatched by-value aggregate const.load" (aTypes ++ ["global private const @S $z = {0, 7};"]) [0, 7] zlPre zlPost
#guard rejects true "unmatched by-value aggregate const.load" zDecls [0, 0] zlPre
  (replaceOnce zlPost "evm_code_copy v6 v7 64.i256" "evm_code_copy v6 64.i256 64.i256")
-- the object is allocated and loaded at another type (one of the same size), the load reads another object, the copy writes another
#guard rejects true "unmatched by-value aggregate const.load" ("type @T = {i256, i256};" :: zDecls) [0, 0] zlPre
  (replaceOnce (replaceOnce (replaceOnce zlPost "objref<@S>" "objref<@T>") "*@S" "*@T") "v9.@S" "v9.@T")
#guard rejects true "unmatched by-value aggregate const.load" zDecls [0, 0] zlPre
  (replaceOnce zlPost "v9.@S = obj.load v5;" "v8.objref<@S> = obj.alloc @S;\n        v9.@S = obj.load v8;")
#guard rejects true "unmatched by-value aggregate const.load" zDecls [0, 0] zlPre
  (replaceOnce zlPost "v6.*@S = obj.materialize.stack v5;" "v4.objref<@S> = obj.alloc @S;\n        v6.*@S = obj.materialize.stack v4;")
-- the result is not what the terminator returns
#guard rejects true "the terminator differs" zDecls [0, 0] zlPre (replaceOnce zlPost "return v9;" "return v6;")
-- the ids of the window read again later: the object `v5`, its pointer `v6`, the code size `v7`
#guard rejects true "no window explains" zDecls [0, 0] zlPre
  (replaceOnce zlPost "return v9;" "evm_code_copy v6 v7 32.i256;\n        return v9;")
#guard rejects true "no window explains" zDecls [0, 0] zlPre
  (replaceOnce zlPost "return v9;" "v8.@S = obj.load v5;\n        return v9;")
#guard rejects true "no window explains" zDecls [0, 0] zlPre
  (replaceOnce zlPost "return v9;" "v8.i256 = add v7 1.i256;\n        return v9;")

/-- The same window for a global with a non-zero leaf: the bulk copy at the reference's address. -/
def lcPre : String := "
func private %f() -> @S {
    block0:
        v1.constref<@S> = const.ref $g2;
        v2.@S = const.load v1;
        return v2;
}
"

def lcPost : String := "
func private %f() -> @S {
    block0:
        v4.i256 = sym_addr $__sonatina_const_words_g_0;
        v5.objref<@S> = obj.alloc @S;
        v6.*@S = obj.materialize.stack v5;
        evm_code_copy v6 v4 64.i256;
        v9.@S = obj.load v5;
        return v9;
}
"

#guard accepts false cDecls [7, 9] lcPre lcPost
#guard rejects false "no blob holds the words of $g2" cDecls [7, 8] lcPre lcPost
#guard rejects false "unmatched by-value aggregate const.load" cDecls [7, 9] lcPre (replaceOnce lcPost "v6 v4 64.i256" "v6 v6 64.i256")
#guard rejects false "unmatched by-value aggregate const.load" cDecls [7, 9] lcPre (replaceOnce lcPost "v6 v4 64.i256" "v6 v4 32.i256")
#guard rejects false "unmatched by-value aggregate const.load" cDecls [7, 9] lcPre (replaceOnce lcPost "v6 v4 64.i256" "v6 64.i256 64.i256")
-- the copy at the address of another word: the form is not the reference's
#guard rejects false "unmatched by-value aggregate const.load" cDecls [7, 9] lcPre
  (replaceOnce lcPost "evm_code_copy v6 v4 64.i256" "v8.i256 = add v4 32.i256;\n        evm_code_copy v6 v8 64.i256")
-- the ids of the window read again later
#guard rejects false "no window explains" cDecls [7, 9] lcPre
  (replaceOnce lcPost "return v9;" "evm_code_copy v6 v4 32.i256;\n        return v9;")
#guard rejects false "no window explains" cDecls [7, 9] lcPre
  (replaceOnce lcPost "return v9;" "v8.@S = obj.load v5;\n        return v9;")

/-- A load at a variable index of an array of structs: the address is the blob plus the index times the element's size. -/
def lvDecls : List String := aTypes ++ ["global private const [@S; 3] $ga = [{7, 9}, {1, 2}, {3, 4}];"]

def lvPre : String := "
func private %f(v0.i256) -> @S {
    block0:
        v1.constref<[@S; 3]> = const.ref $ga;
        v2.constref<@S> = const.index v1 v0;
        v3.@S = const.load v2;
        return v3;
}
"

def lvPost : String := "
func private %f(v0.i256) -> @S {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 64.i256;
        v12.i256 = add v10 v11;
        v13.objref<@S> = obj.alloc @S;
        v14.*@S = obj.materialize.stack v13;
        evm_code_copy v14 v12 64.i256;
        v15.@S = obj.load v13;
        return v15;
}
"

#guard accepts false lvDecls [7, 9, 1, 2, 3, 4] lvPre lvPost
-- the stride of an element (a word, not two), the base, the copy's length, another index
#guard rejects false "unmatched by-value aggregate const.load" lvDecls [7, 9, 1, 2, 3, 4] lvPre (replaceOnce lvPost "mul v0 64.i256" "mul v0 32.i256")
#guard rejects false "unmatched by-value aggregate const.load" lvDecls [7, 9, 1, 2, 3, 4] lvPre (replaceOnce lvPost "add v10 v11" "add v11 v11")
#guard rejects false "unmatched by-value aggregate const.load" lvDecls [7, 9, 1, 2, 3, 4] lvPre (replaceOnce lvPost "v14 v12 64.i256" "v14 v12 32.i256")
-- the sum of two blob addresses is no address statement: the output is no window of the load
#guard rejects false "unmatched aggregate const.load" lvDecls [7, 9, 1, 2, 3, 4] lvPre (replaceOnce lvPost "add v10 v11" "add v10 v10")
#guard rejects false "no blob holds the words of $ga" lvDecls [7, 9, 1, 2, 3, 5] lvPre lvPost
-- the copy is one element late
#guard rejects false "unmatched by-value aggregate const.load" lvDecls [7, 9, 1, 2, 3, 4] lvPre
  (replaceOnce lvPost "v12.i256 = add v10 v11;" "v16.i256 = add v10 64.i256;\n        v12.i256 = add v16 v11;")
-- the ids of the window read again later
#guard rejects false "no window explains" lvDecls [7, 9, 1, 2, 3, 4] lvPre
  (replaceOnce lvPost "return v15;" "evm_code_copy v14 v12 32.i256;\n        return v15;")
#guard rejects false "no window explains" lvDecls [7, 9, 1, 2, 3, 4] lvPre
  (replaceOnce lvPost "return v15;" "v16.@S = obj.load v13;\n        return v15;")

/-! ### An index that holds a pointer, loaded by value, run under two oracles (as `ptrPre`) -/

def wDecls : List String :=
  ["type @W = {i256};", s!"global private const [@W; 200] $g = [{", ".intercalate (ptrWs.map fun w => s!"\{{w}}")}];"]

def ptrAggMain : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        v0.i256 = ptr_to_int v9 i256;
        v1.@W = call %f v0;
        v2.i256 = extract_value v1 0.i256;
        evm_return_word v2;
}
"

def ptrAggPre : String := "
func private %f(v0.i256) -> @W {
    block0:
        v1.constref<[@W; 200]> = const.ref $g;
        v2.constref<@W> = const.index v1 v0;
        v3.@W = const.load v2;
        return v3;
}
" ++ ptrAggMain

def ptrAggPost : String := "
func private %f(v0.i256) -> @W {
    block0:
        v10.i256 = sym_addr $__sonatina_const_words_g_0;
        v11.i256 = mul v0 32.i256;
        v12.i256 = add v10 v11;
        v13.objref<@W> = obj.alloc @W;
        v14.*@W = obj.materialize.stack v13;
        evm_code_copy v14 v12 32.i256;
        v15.@W = obj.load v13;
        return v15;
}
" ++ ptrAggMain

#guard accepts false wDecls ptrWs ptrAggPre ptrAggPost
-- `same`: the pointer's word is 0x80, in range: both read it; `apart`: out of range, the input is `ub`
#guard ptrRuns H.Tests.same wDecls ptrWs ptrAggPre ptrAggPost == some (word128, word128)
#guard (ptrRuns H.Tests.apart wDecls ptrWs ptrAggPre ptrAggPost).map (·.1) == some "ub"
#guard refinesUnder H.Tests.same wDecls ptrWs ptrAggPre ptrAggPost && refinesUnder H.Tests.apart wDecls ptrWs ptrAggPre ptrAggPost
-- a stride of 31 reads another word under `same` and is refused
#guard !refinesUnder H.Tests.same wDecls ptrWs ptrAggPre (replaceOnce ptrAggPost "mul v0 32.i256" "mul v0 31.i256")
#guard rejects false "unmatched by-value aggregate const.load" wDecls ptrWs ptrAggPre (replaceOnce ptrAggPost "mul v0 32.i256" "mul v0 31.i256")

/-! ## An aggregate stored leaf by leaf (`item 2`): `obj.proj`/`obj.index` of an immediate, then `obj.store iN leaf imm`

The pass writes a small constant aggregate as the stores of its leaves, one for each, depth first: no blob, no copy.  The checker
matches the statements against the initializer, so any leaf stored twice, in another order, at another offset, with another value, into
another object, or left out, is refused.  The runs read a field back under the section's `main`. -/

def lSMain (field : String) : String := s!"
func private %main() \{
    block0:
        v0.objref<@S> = obj.alloc @S;
        call %f v0 v0;
        v1.objref<i256> = obj.proj v0 {field}.i256;
        v2.i256 = obj.load v1;
        evm_return_word v2;
}
"

def lPre (g : String) : String := s!"
func private %f(v0.objref<@S>, v9.objref<@S>) \{
    block0:
        v1.constref<@S> = const.ref {g};
        v2.@S = const.load v1;
        obj.store v0 v2;
        return;
}
"

def lPost : String := "
func private %f(v0.objref<@S>, v9.objref<@S>) {
    block0:
        v10.objref<i256> = obj.proj v0 0.i64;
        obj.store v10 7.i256;
        v11.objref<i256> = obj.proj v0 1.i64;
        obj.store v11 9.i256;
        return;
}
"

def lWord (n : Nat) : String := s!"return {List.replicate 31 0 ++ [n]}"

#guard accepts false cDecls [7, 9] (lPre "$g2" ++ lSMain "1") (lPost ++ lSMain "1")
-- run: the second field is 9 in both
#guard ptrRuns H.Tests.same cDecls [7, 9] (lPre "$g2" ++ lSMain "1") (lPost ++ lSMain "1") == some (lWord 9, lWord 9)
#guard ptrRuns H.Tests.same cDecls [7, 9] (lPre "$g2" ++ lSMain "0") (lPost ++ lSMain "0") == some (lWord 7, lWord 7)
-- another value, in the leaf written to the field read: the checker refuses it and the runs tell it apart
#guard rejects false "a leaf store that is not the constant's" cDecls [7, 9] (lPre "$g2") (replaceOnce lPost "9.i256" "8.i256")
#guard !refinesUnder H.Tests.same cDecls [7, 9] (lPre "$g2" ++ lSMain "1") (replaceOnce lPost "9.i256" "8.i256" ++ lSMain "1")
-- the fields in the other order
#guard rejects false "an obj.proj of the leaf write differs" cDecls [7, 9] (lPre "$g2")
  (replaceOnce (replaceOnce lPost "v10.objref<i256> = obj.proj v0 0.i64" "v10.objref<i256> = obj.proj v0 1.i64")
    "v11.objref<i256> = obj.proj v0 1.i64" "v11.objref<i256> = obj.proj v0 0.i64")
-- a field written twice, the other one left out
#guard rejects false "an obj.proj of the leaf write differs" cDecls [7, 9] (lPre "$g2")
  (replaceOnce lPost "v11.objref<i256> = obj.proj v0 1.i64" "v11.objref<i256> = obj.proj v0 0.i64")
-- a leaf left out
#guard rejects false "the leaf write lacks an obj.proj" cDecls [7, 9] (lPre "$g2")
  (replaceOnce lPost "        v11.objref<i256> = obj.proj v0 1.i64;\n        obj.store v11 9.i256;\n" "")
-- a leaf stored twice
#guard rejects false "the output has statements no window explains" cDecls [7, 9] (lPre "$g2")
  (replaceOnce lPost "return;" "obj.store v11 9.i256;\n        return;")
-- a field of another object
#guard rejects false "an obj.proj of the leaf write differs" cDecls [7, 9] (lPre "$g2")
  (replaceOnce lPost "obj.proj v0 1.i64" "obj.proj v9 1.i64")
-- a result that is an id of the input
#guard rejects false "an obj.proj of the leaf write differs" cDecls [7, 9] (lPre "$g2")
  (replaceOnce (replaceOnce lPost "v11.objref<i256> = obj.proj v0 1.i64" "v2.objref<i256> = obj.proj v0 1.i64") "obj.store v11 9" "obj.store v2 9")
-- the store of another object than the field
#guard rejects false "a leaf store that is not the constant's" cDecls [7, 9] (lPre "$g2")
  (replaceOnce lPost "obj.store v11 9.i256" "obj.store v10 9.i256")
-- the wrong global: another constant
#guard rejects false "a leaf store that is not the constant's" (aTypes ++ ["global private const @S $g3 = {7, 10};"]) [7, 10] (lPre "$g3") lPost

-- zeros are stored too
def zeroDecls : List String := aTypes ++ ["global private const @S $g4 = {0, 5};"]
#guard accepts false zeroDecls [0, 5] (lPre "$g4") (replaceOnce (replaceOnce lPost "obj.store v10 7.i256" "obj.store v10 0.i256") "9.i256" "5.i256")
#guard rejects false "a leaf store that is not the constant's" zeroDecls [0, 5] (lPre "$g4") (replaceOnce lPost "9.i256" "5.i256")

/-! ### A nested aggregate: an array of structs -/

def nDecls : List String := aTypes ++ ["global private const [@S; 2] $ga2 = [{7, 9}, {1, 2}];"]

def nPre : String := "
func private %f(v0.objref<[@S; 2]>) {
    block0:
        v1.constref<[@S; 2]> = const.ref $ga2;
        v2.[@S; 2] = const.load v1;
        obj.store v0 v2;
        return;
}
"

def nPost : String := "
func private %f(v0.objref<[@S; 2]>) {
    block0:
        v10.objref<@S> = obj.index v0 0.i64;
        v11.objref<i256> = obj.proj v10 0.i64;
        obj.store v11 7.i256;
        v12.objref<i256> = obj.proj v10 1.i64;
        obj.store v12 9.i256;
        v13.objref<@S> = obj.index v0 1.i64;
        v14.objref<i256> = obj.proj v13 0.i64;
        obj.store v14 1.i256;
        v15.objref<i256> = obj.proj v13 1.i64;
        obj.store v15 2.i256;
        return;
}
"

#guard accepts false nDecls [7, 9, 1, 2] nPre nPost
-- an element's leaf of another value, an element in the wrong place, an element left out
#guard rejects false "a leaf store that is not the constant's" nDecls [7, 9, 1, 2] nPre (replaceOnce nPost "obj.store v15 2.i256" "obj.store v15 3.i256")
#guard rejects false "an obj.index of the leaf write differs" nDecls [7, 9, 1, 2] nPre (replaceOnce nPost "obj.index v0 1.i64" "obj.index v0 0.i64")
#guard rejects false "the leaf write lacks an obj.index" nDecls [7, 9, 1, 2] nPre
  (replaceOnce nPost "        v13.objref<@S> = obj.index v0 1.i64;\n        v14.objref<i256> = obj.proj v13 0.i64;\n        obj.store v14 1.i256;\n        v15.objref<i256> = obj.proj v13 1.i64;\n        obj.store v15 2.i256;\n" "")
-- an inner field of the outer object
#guard rejects false "an obj.proj of the leaf write differs" nDecls [7, 9, 1, 2] nPre (replaceOnce nPost "obj.proj v13 1.i64" "obj.proj v10 1.i64")

/-! ### The base of a leaf write is an id the walk took or an id of the input

`Operand.settled` (a checker condition): the proofs need the base of a leaf write to be no id that a later part of the walk takes.  A renamed
load's operand is always one the walk took (it is claimed with the rename), so no whole function reaches the refusal: these drive `stepStore`
on hand-made states.  The destination `v0` is an id of the input; `v50` is fresh, as an id of the output alone. -/

def settledFx : Fx :=
  let m := readMod cDecls (lPre "$g2")
  { cx := ⟨m.structs, m.globals, [], [], fun _ => none, false⟩, f := m.funcs.head!, fresh := fun x => 10 ≤ x, decls := [],
    refParams := [] }

def settledRun (st : St) (dst : Operand) (base : Nat) : Option String :=
  let m := readMod cDecls s!"
func private %f(v{base}.objref<@S>) \{
    block0:
        v10.objref<i256> = obj.proj v{base} 0.i64;
        obj.store v10 7.i256;
        v11.objref<i256> = obj.proj v{base} 1.i64;
        obj.store v11 9.i256;
        return;
}
"
  let m0 := readMod cDecls (lPre "$g2")
  let o := mkOrigin settledFx.cx {} (.global m0.globals.head!.name) (.struct m0.structs.head!.1) [] 0 []
  match stepStore settledFx st (.struct m0.structs.head!.1) dst (.struct m0.structs.head!.1) o m.funcs.head!.blocks.head!.body with
  | .ok _ => none
  | .error e => some e

-- an id of the input
#guard settledRun {} (.var 0) 0 == none
-- the renaming of a load, an id the walk took
#guard settledRun { sub := [(0, .var 50)], owned := [(50, 50)] } (.var 0) 50 == none
-- the renaming of a load by an id the walk has not taken
#guard settledRun { sub := [(0, .var 50)] } (.var 0) 50 == some "a leaf-by-leaf write at an id the walk has not taken"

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

/-! ## The stride-one lookup (`Affine1`): `add c x` for an index `x` that is an integer

A table of one-field structs `[{c}, {c + 1}, …]` read at `x` through `const.proj` (Lottery's `choose`): the pass computes `c + x` with no `mul` and
no read of the code.  `add c x` is the table's value only if `x` is an integer.  In H an `i256` variable may hold a pointer (`ptr_to_int` keeps
it), and `add` keeps the pointer's origin (`ptrBin`): for `x = ptr b o` the output's value is `ptr b (o + c)` and the input's is the integer
`c + word` (`ptrIdx` below: the two programs return the same bytes under `same`, but their values are a pointer and an integer, which
the relation of the simulation does not relate).  So the window is matched for an index that the checker knows is an integer: the one result of a
`bin` that keeps no pointer's origin (`evm_umod`, `mul`, a shift, … : `ptrBin` is `none` for them, `binVal` reads a pointer as its word) that
a statement the walk kept defined earlier in the same block.  Every other index is refused: a parameter, a phi, a `ptr_to_int`, the result of
an `add`, `sub`, `and`, `or`, `xor` (they keep a pointer's origin), of an `mload`, an `obj.load` or a call, an index defined in another block. -/

def l1Decls : List String := ["type @L = {i256};", "global private const [@L; 3] $t = [{10}, {11}, {12}];"]
def l1Ws : List Nat := [10, 11, 12]

/-- The function `f`: `v1` is the index, defined by the statements `idx` (the parameters `params`); `v5` the field of its element. -/
def l1Pre (params idx : String) : String := s!"
func private %f({params}) -> i256 \{
    block0:
{idx}        v2.constref<[@L; 3]> = const.ref $t;
        v3.constref<@L> = const.index v2 v1;
        v4.constref<i256> = const.proj v3 0.i256;
        v5.i256 = const.load v4;
        return v5;
}
"

def l1Post (params idx add : String) : String := s!"
func private %f({params}) -> i256 \{
    block0:
{idx}        v6.i256 = {add};
        return v6;
}
"

def l1Umod : String := "        v1.i256 = evm_umod v0 3.i256;\n"
def l1Add : String := "add 10.i256 v1"

#guard accepts true l1Decls l1Ws (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
#guard accepts false l1Decls l1Ws (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
-- the other `bin` that keep no pointer's origin
#guard accepts true l1Decls l1Ws (l1Pre "v0.i256" "        v1.i256 = mul v0 3.i256;\n") (l1Post "v0.i256" "        v1.i256 = mul v0 3.i256;\n" l1Add)
#guard accepts true l1Decls l1Ws (l1Pre "v0.i256" "        v1.i256 = shr 1.i256 v0;\n") (l1Post "v0.i256" "        v1.i256 = shr 1.i256 v0;\n" l1Add)
-- the table without the struct: `[i256; 3]`, no projection
#guard accepts true ["global private const [i256; 3] $t = [10, 11, 12];"] l1Ws
  "func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_umod v0 3.i256;
        v2.constref<[i256; 3]> = const.ref $t;
        v3.constref<i256> = const.index v2 v1;
        v5.i256 = const.load v3;
        return v5;
}
"
  "func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_umod v0 3.i256;
        v6.i256 = add 10.i256 v1;
        return v6;
}
"
-- a table of one element: any index but 0 is `ub`
#guard accepts true ["type @L = {i256};", "global private const [@L; 1] $t = [{10}];"] [10]
  (replaceOnce (l1Pre "v0.i256" l1Umod) "[@L; 3]" "[@L; 1]") (l1Post "v0.i256" l1Umod l1Add)

/-- Each condition of the window, mutated. -/
def l1Refused (r : String) (post : String) : Bool := rejects true r l1Decls l1Ws (l1Pre "v0.i256" l1Umod) post

-- the constant, the stride (a `mul` is the window of `S2`, and `add` of the product is no stride one), the index, the width, the operand order
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "add 11.i256 v1")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "add 9.i256 v1")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "add 10.i256 v0")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "add 10.i128 v1")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "add v1 10.i256")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "sub 10.i256 v1")
#guard l1Refused "unmatched scalar const.load" (l1Post "v0.i256" l1Umod "mul 10.i256 v1")
-- the index computed by another statement than the block's own: the output's `evm_umod` differs from the input's
#guard rejects true "a statement differs" l1Decls l1Ws (l1Pre "v0.i256" l1Umod)
  (l1Post "v0.i256" "        v1.i256 = evm_umod v0 4.i256;\n" l1Add)
-- the table is no progression of stride one: another stride, a wrong word, a repeated word, a negative word
#guard rejects true "unmatched scalar const.load" ["type @L = {i256};", "global private const [@L; 3] $t = [{10}, {12}, {14}];"] [10, 12, 14]
  (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
#guard rejects true "unmatched scalar const.load" ["type @L = {i256};", "global private const [@L; 3] $t = [{10}, {11}, {13}];"] [10, 11, 13]
  (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
#guard rejects true "unmatched scalar const.load" ["type @L = {i256};", "global private const [@L; 3] $t = [{10}, {10}, {10}];"] [10, 10, 10]
  (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
#guard rejects true "unmatched scalar const.load" ["type @L = {i256};", "global private const [@L; 3] $t = [{9}, {10}, {11}];"] [9, 10, 11]
  (l1Pre "v0.i256" l1Umod) (l1Post "v0.i256" l1Umod l1Add)
-- an element of two words (the index steps two words: not stride one)
#guard rejects true "unmatched scalar const.load" ["type @L2 = {i256, i256};", "global private const [@L2; 3] $t = [{10, 0}, {11, 0}, {12, 0}];"]
  [10, 0, 11, 0, 12, 0]
  ((l1Pre "v0.i256" l1Umod).replace "@L" "@L2") (l1Post "v0.i256" l1Umod l1Add)
-- the progression reaches 2^255: its leaves are no non-negative numbers of `i256` (the window is then read as a copy and the pair has no blob)
#guard rejects true "no blob holds the words of $t"
  ["type @L = {i256};", "global private const [@L; 2] $t = [{57896044618658097711785492504343953926634992332820282019728792003956564819967}, {-57896044618658097711785492504343953926634992332820282019728792003956564819968}];"]
  [1, 2] (replaceOnce (l1Pre "v0.i256" l1Umod) "[@L; 3]" "[@L; 2]")
  (l1Post "v0.i256" l1Umod "add 57896044618658097711785492504343953926634992332820282019728792003956564819967.i256 v1")
-- the largest leaf that fits is the window
#guard accepts true
  ["type @L = {i256};", "global private const [@L; 2] $t = [{57896044618658097711785492504343953926634992332820282019728792003956564819966}, {57896044618658097711785492504343953926634992332820282019728792003956564819967}];"]
  [1, 2] (replaceOnce (l1Pre "v0.i256" l1Umod) "[@L; 3]" "[@L; 2]")
  (l1Post "v0.i256" l1Umod "add 57896044618658097711785492504343953926634992332820282019728792003956564819966.i256 v1")
/-! ### The index must be an integer the walk knows

Each pair has the output Lottery's `choose` has (`add 10.i256 v1` where the load stood) and an input that differs only in how `v1` is defined.  The
accepted pair defines it by `evm_umod`; each refused one by something that may hold a pointer, with the values H gives under the oracle `same` in
the comment. -/

def l1Refuses (params idx : String) : Bool :=
  rejects true "unmatched scalar const.load" l1Decls l1Ws (l1Pre params idx) (l1Post params idx l1Add)

-- a parameter: `v1 = ptr b 0` (`ptr_to_int` of an `alloca` in the caller): the output's `add 10 v1` is `ptr b 10`, the input's load is `int (10 + word)`
#guard l1Refuses "v1.i256" ""
-- `ptr_to_int` keeps the pointer: `v1 = ptr b 0`, the output's value `ptr b 10`, the input's `int (10 + 0x80)` under `same`
#guard l1Refuses "v0.i256" "        v9.*i256 = alloca i256;\n        v1.i256 = ptr_to_int v9 i256;\n"
-- `add`, `sub`, `and` (with all ones), `or`, `xor` (with 0) of a pointer are that pointer (`ptrBin`): the result may be a pointer
#guard l1Refuses "v0.i256" "        v1.i256 = add v0 0.i256;\n"
#guard l1Refuses "v0.i256" "        v1.i256 = add v0 3.i256;\n"
#guard l1Refuses "v0.i256" "        v1.i256 = sub v0 0.i256;\n"
#guard l1Refuses "v0.i256" "        v1.i256 = or v0 0.i256;\n"
#guard l1Refuses "v0.i256" "        v1.i256 = xor v0 0.i256;\n"
#guard l1Refuses "v0.i256" "        v1.i256 = and v0 -1.i256;\n"
-- a loaded word may be a stored pointer
#guard l1Refuses "v0.i256" "        v9.*i256 = alloca i256;\n        mstore v9 v0 i256;\n        v1.i256 = mload v9 i256;\n"
-- an object's field may be a stored pointer too
#guard l1Refuses "v0.i256" "        v8.objref<i256> = obj.alloc i256;\n        obj.store v8 v0;\n        v1.i256 = obj.load v8;\n"

/-- A call's result may be a pointer: the callee returns its argument. -/
def l1Callee : String := "
func private %g(v0.i256) -> i256 {
    block0:
        return v0;
}
"

#guard rejects true "unmatched scalar const.load" l1Decls l1Ws (l1Pre "v0.i256" "        v1.i256 = call %g v0;\n" ++ l1Callee)
  (l1Post "v0.i256" "        v1.i256 = call %g v0;\n" l1Add ++ l1Callee)

/-- The index is a phi of a join: the branch that takes the parameter keeps a pointer. -/
def l1PhiPre : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v4.i1 = lt v5 3.i256;
        br v4 block1 block2;
    block1:
        jump block3;
    block2:
        v8.i256 = evm_umod v5 3.i256;
        jump block3;
    block3:
        v1.i256 = phi (v5 block1) (v8 block2);
        v2.constref<[@L; 3]> = const.ref $t;
        v3.constref<@L> = const.index v2 v1;
        v10.constref<i256> = const.proj v3 0.i256;
        v11.i256 = const.load v10;
        return v11;
}
"

def l1PhiPost : String := "
func private %f(v5.i256) -> i256 {
    block0:
        v4.i1 = lt v5 3.i256;
        br v4 block1 block2;
    block1:
        jump block3;
    block2:
        v8.i256 = evm_umod v5 3.i256;
        jump block3;
    block3:
        v1.i256 = phi (v5 block1) (v8 block2);
        v12.i256 = add 10.i256 v1;
        return v12;
}
"

#guard rejects true "unmatched scalar const.load" l1Decls l1Ws l1PhiPre l1PhiPost

/-- An `evm_umod` of another block: the walk records the integers of the block it is in, so the index of a reference in a later block is not known. -/
def l1OtherPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_umod v0 3.i256;
        jump block1;
    block1:
        v2.constref<[@L; 3]> = const.ref $t;
        v3.constref<@L> = const.index v2 v1;
        v4.constref<i256> = const.proj v3 0.i256;
        v5.i256 = const.load v4;
        return v5;
}
"

def l1OtherPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_umod v0 3.i256;
        jump block1;
    block1:
        v6.i256 = add 10.i256 v1;
        return v6;
}
"

#guard rejects true "unmatched scalar const.load" l1Decls l1Ws l1OtherPre l1OtherPost

/-! ### Runs

`%main` calls `f` with the dividend `k`: the index is `k mod 3` (in range) or `k mod 4` (3: past the table, the input is `ub` and any output refines it). -/

def l1Main (k : String) : String := s!"
func private %main() \{
    block0:
        v1.i256 = call %f {k}.i256;
        evm_return_word v1;
}
"

def l1Word (n : Nat) : String := s!"return {List.replicate 31 0 ++ [n]}"

#guard ptrRuns H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod ++ l1Main "7") (l1Post "v0.i256" l1Umod l1Add ++ l1Main "7") == some (l1Word 11, l1Word 11)
#guard ptrRuns H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod ++ l1Main "5") (l1Post "v0.i256" l1Umod l1Add ++ l1Main "5") == some (l1Word 12, l1Word 12)
-- the index 3 is past the table: the input is `ub`, the output computes 13
def l1Umod4 : String := "        v1.i256 = evm_umod v0 4.i256;\n"
#guard (ptrRuns H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod4 ++ l1Main "7") (l1Post "v0.i256" l1Umod4 l1Add ++ l1Main "7")).map (·.1) == some "ub"
#guard (ptrRuns H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod4 ++ l1Main "7") (l1Post "v0.i256" l1Umod4 l1Add ++ l1Main "7")).map (·.2) == some (l1Word 13)
#guard accepts true l1Decls l1Ws (l1Pre "v0.i256" l1Umod4) (l1Post "v0.i256" l1Umod4 l1Add)
#guard refinesUnder H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod4 ++ l1Main "7") (l1Post "v0.i256" l1Umod4 l1Add ++ l1Main "7")
-- a wrong constant, the next word, is told apart by the run and refused by the checker
#guard !refinesUnder H.Tests.same l1Decls l1Ws (l1Pre "v0.i256" l1Umod ++ l1Main "7") (l1Post "v0.i256" l1Umod "add 11.i256 v1" ++ l1Main "7")
-- a table whose last word is not the progression's
#guard !refinesUnder H.Tests.same ["type @L = {i256};", "global private const [@L; 3] $t = [{10}, {11}, {13}];"] [10, 11, 13]
  (l1Pre "v0.i256" l1Umod ++ l1Main "5") (l1Post "v0.i256" l1Umod l1Add ++ l1Main "5")

/-- An index that holds a pointer: a table of 200 words `{10 + i}`, read at `ptr_to_int` of an `alloca`, whose word under `same` is `0x80` (in range).
    The input loads the integer `10 + 0x80`.  The output computes `add 10 v1`, the pointer `ptr b 10` (`ptrBin`): the two programs return the same
    bytes (the word `0x8a`), but their values are an integer and a pointer, which `ValRel` does not relate, and the checker refuses. -/
def ptrIdxDecls : List String :=
  ["type @L = {i256};", s!"global private const [@L; 200] $t = [{", ".intercalate ((List.range 200).map fun i => s!"\{{10 + i}}")}];"]

def ptrIdxPre : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        v1.i256 = ptr_to_int v9 i256;
        v2.constref<[@L; 200]> = const.ref $t;
        v3.constref<@L> = const.index v2 v1;
        v4.constref<i256> = const.proj v3 0.i256;
        v5.i256 = const.load v4;
        v6.*i8 = evm_malloc 32.i256;
        v7.i256 = ptr_to_int v6 i256;
        mstore v7 v5 i256;
        evm_return v7 32.i256;
}
"

def ptrIdxPost : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        v1.i256 = ptr_to_int v9 i256;
        v10.i256 = add 10.i256 v1;
        v6.*i8 = evm_malloc 32.i256;
        v7.i256 = ptr_to_int v6 i256;
        mstore v7 v10 i256;
        evm_return v7 32.i256;
}
"

-- the values H gives: the sum of an integer and a pointer is a pointer, the sum of two integers an integer
def l1St : H.State := H.State.init (Fe.EVM.World.init default default)
#guard H.binVal l1St .add (.int 256 10) (.ptr 0 0) == some (.ptr 0 10)
#guard H.binVal l1St .add (.int 256 10) (.int 256 128) == some (.int 256 138)
-- a `bin` that keeps no pointer's origin gives an integer for a pointer operand: the word of the pointer is read
#guard H.binVal l1St .mul (.ptr 0 0) (.int 256 1) == some (.int 256 0) && H.binVal l1St .evmUmod (.ptr 0 0) (.int 256 3) == some (.int 256 0)
#guard (ptrRuns H.Tests.same ptrIdxDecls [] ptrIdxPre ptrIdxPost).map (·.1) == some s!"return {List.replicate 30 0 ++ [0, 138]}"
#guard (ptrRuns H.Tests.same ptrIdxDecls [] ptrIdxPre ptrIdxPost).map (·.2) == some s!"return {List.replicate 30 0 ++ [0, 138]}"
#guard rejects true "no blob holds the words of $t" ptrIdxDecls [] ptrIdxPre ptrIdxPost
-- with an index the checker knows is an integer (`mul` of the pointer reads its word) the same program is a refinement and is accepted
def ptrIdxMulPre : String := replaceOnce ptrIdxPre "v1.i256 = ptr_to_int v9 i256;" "v8.i256 = ptr_to_int v9 i256;\n        v1.i256 = mul v8 1.i256;"
def ptrIdxMulPost : String := replaceOnce ptrIdxPost "v1.i256 = ptr_to_int v9 i256;" "v8.i256 = ptr_to_int v9 i256;\n        v1.i256 = mul v8 1.i256;"
#guard accepts true ptrIdxDecls [] ptrIdxMulPre ptrIdxMulPost
#guard (ptrRuns H.Tests.same ptrIdxDecls [] ptrIdxMulPre ptrIdxMulPost).map (·.1) == some s!"return {List.replicate 30 0 ++ [0, 138]}"
#guard (ptrRuns H.Tests.same ptrIdxDecls [] ptrIdxMulPre ptrIdxMulPost).map (·.2) == some s!"return {List.replicate 30 0 ++ [0, 138]}"
#guard refinesUnder H.Tests.same ptrIdxDecls [] ptrIdxMulPre ptrIdxMulPost

/-! ## A load rebuilt for one use and stored for another

`aggregate_combine` gives a load uses that are not all stores (a `return`, a phi): the pass rebuilds the value for them (`agg.make`) and writes each
`obj.store` of it as its own window (the copy from the code), or keeps it as `obj.store dst v` on the rebuilt value.  The key is then renamed (`sub`) and
a stored aggregate (`agg`) at once.  The two must be the one constant: the rebuild is matched against the initializer (`matchAgg`), the copy against
the blob that holds its words.  A key that is renamed is a scalar or a rebuilt aggregate only: a deferred (store-only) aggregate is erased and read by
no statement but its stores. -/

def bPre : String := "
func private %f(v0.objref<@S>) -> @S {
    block0:
        v1.constref<@S> = const.ref $g2;
        v2.@S = const.load v1;
        obj.store v0 v2;
        return v2;
}
"

/-- The store is the window. -/
def bPost : String := "
func private %f(v0.objref<@S>) -> @S {
    block0:
        v10.@S = agg.make @S 7.i256 9.i256;
        v11.i256 = sym_addr $__sonatina_const_words_g_0;
        v12.*@S = obj.materialize.stack v0;
        evm_code_copy v12 v11 64.i256;
        return v10;
}
"

/-- The store is kept, on the rebuilt value. -/
def bKeptPost : String := "
func private %f(v0.objref<@S>) -> @S {
    block0:
        v10.@S = agg.make @S 7.i256 9.i256;
        obj.store v0 v10;
        return v10;
}
"

#guard accepts false cDecls [7, 9] bPre bPost
#guard accepts false cDecls [7, 9] bPre bKeptPost
-- the rebuild is not the constant (the load is renamed to a value that is not the one the store copies): both ways of storing refuse it
#guard rejects false "an agg.make differs from the constant" cDecls [7, 9] bPre (replaceOnce bPost "7.i256 9.i256" "7.i256 8.i256")
#guard rejects false "an agg.make differs from the constant" cDecls [7, 9] bPre (replaceOnce bKeptPost "7.i256 9.i256" "7.i256 8.i256")
-- the copy is not the constant (the blob holds other words than the global): the stored value differs from the rebuilt one
#guard rejects false "no blob holds the words of $g2" cDecls [7, 8] bPre bPost
-- a kept store of something else than the rebuilt value, and a copy of another length or from another address
#guard rejects false "unmatched deferred obj.store" cDecls [7, 9] bPre (replaceOnce bKeptPost "obj.store v0 v10" "obj.store v0 v0")
#guard rejects false "a bulk copy that is not one" cDecls [7, 9] bPre (replaceOnce bPost "evm_code_copy v12 v11 64.i256" "evm_code_copy v12 v12 64.i256")
-- the return reads another value than the rebuilt one
#guard rejects false "the terminator differs" cDecls [7, 9] bPre (replaceOnce bPost "return v10;" "return v11;")
-- the store carries no window and is not kept
#guard rejects false "unmatched deferred obj.store" cDecls [7, 9] bPre
  (replaceOnce bPost "evm_code_copy v12 v11 64.i256;\n        return v10;" "return v10;")

/-! ## Real steps of corpus fixtures -/

def load (file : String) : IO (Early.Front.Rec × H.Object) := do
  let text ← IO.FS.readFile file
  match S13.objectsOf text with
  | .ok (f, d, e, m, r, h, _) => pure (f, d.before (e.before (m.before (r.before h))))
  | .error err => throw (IO.userError s!"{file}: {err}")

/-- Every statement of the section's functions mapped. -/
def mapStmts (g : HStmt → HStmt) (S : HSection) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.map fun f =>
    { f with blocks := f.blocks.map fun b => { b with body := b.body.map g } } } }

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
  -- Blake2F (17 dynamic indices per sidecar): a byte of the blob changed: the words no blob holds are the constant's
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
  -- Lottery (`choose`: the by-value load of an element at a variable index, copied into a new object): accepted, and refused with a
  -- byte of the blob changed
  let (f, b) ← load "Fe/Sonatina/Stage3/Place/Tests/Lottery.O0.sidecar.json"
  let some (c, h2) := stepOf f b | throw (IO.userError "Lottery: const_data unread")
  let h1 := c.before h2
  unless (ConstData.why h1 h2).isNone && ConstData.check h1 h2 do throw (IO.userError s!"Lottery: refused: {repr (ConstData.why h1 h2)}")
  let badL : H.Object := { h2 with runtime := flipBlobs h2.runtime }
  match ConstData.why h1 badL with
  | some ("runtime", e) => unless (e.splitOn "no blob holds").length > 1 do throw (IO.userError s!"Lottery bad blob: {e}")
  | other => throw (IO.userError s!"Lottery bad blob: {repr other}")
  -- Lottery at `-O1` (`contract_runtime_root_Lottery`: `add 10 v27` for the field of the element at `v27 = evm_umod v25 3`, no read of the code):
  -- accepted, and refused with the constant changed or the index defined by a statement that may hold a pointer
  let (f, b) ← load "Fe/Sonatina/Stage3/Place/Tests/Lottery.O1.sidecar.json"
  let some (c, h2) := stepOf f b | throw (IO.userError "Lottery O1: const_data unread")
  let h1 := c.before h2
  unless (ConstData.why h1 h2).isNone && ConstData.check h1 h2 do throw (IO.userError s!"Lottery O1: refused: {repr (ConstData.why h1 h2)}")
  let refusesWith (gIn gOut : HStmt → HStmt) : Bool :=
    match ConstData.why { h1 with runtime := mapStmts gIn h1.runtime } { h2 with runtime := mapStmts gOut h2.runtime } with
    | some ("runtime", e) => (e.splitOn "no blob holds").length > 1
    | _ => false
  let bump : HStmt → HStmt := fun s => match s.inst with
    | .base (.bin .add (.imm 256 10) y) => { s with inst := .base (.bin .add (.imm 256 11) y) }
    | _ => s
  let toAdd : HStmt → HStmt := fun s => match s.inst with
    | .base (.bin .evmUmod a b) => { s with inst := .base (.bin .add a b) }
    | _ => s
  unless refusesWith id bump do throw (IO.userError "Lottery O1: another constant accepted")
  unless refusesWith toAdd toAdd do throw (IO.userError "Lottery O1: an index that is an `add` accepted")

end Fe.Sonatina.Stage3.Place.ConstData.Tests
