import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.H.Parse

/-!
# Tests of GepFold (`gep v 0 … 0` to `bitcast v`, `s3/brcanon`)

`GepFold.checkFunc` on hand-written pairs of functions in the IR text syntax and on a real pair of corpus v20 (`hash_calldata` of
`top265/encode_msg_calldata/Echo`, at the struct table of its section); each rejected mutant is rejected; the section and object
checks.
-/

namespace Fe.Sonatina.Stage3.Place.GepFold.Tests

open Fe.Sonatina Fe.Sonatina.H

def tbl : List (String × List Ty) := [("layout_0", [.int 256]), ("layout_1", [.int 256, .int 256, .int 256])]

def fn (text : String) : HFunc :=
  match H.Parse.parseSnapshot text tbl with
  | .ok m => (m.funcs.head?).getD default
  | .error e => panic! e

def accepts (structs : List (String × List Ty)) (pre post : String) : Bool := checkFunc structs (fn pre) (fn post)
def rejects (structs : List (String × List Ty)) (pre post : String) : Bool := !checkFunc structs (fn pre) (fn post)

def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## An array base -/

def arr : String := "
func private %f(v0.*[i256; 4], v2.i64) -> *i256 {
    block0:
        v1.*i256 = gep v0 0.i64 0.i64;
        return v1;
}
"

def arrP : String := "
func private %f(v0.*[i256; 4], v2.i64) -> *i256 {
    block0:
        v1.*i256 = bitcast v0 *i256;
        return v1;
}
"

#guard accepts [] arr arrP
-- nothing changed
#guard accepts [] arr arr
-- a longer path, a pointer to a struct (the table gives the offsets), an `i256` index
#guard accepts [] (sub arr "gep v0 0.i64 0.i64" "gep v0 0.i256 0.i256") (sub arrP "bitcast v0 *i256" "bitcast v0 *i256")
#guard accepts tbl "
func private %f(v0.*@layout_1) -> *i256 {
    block0:
        v1.*i256 = gep v0 0.i64 0.i64;
        v2.*i256 = gep v0 0.i64 1.i64;
        return v1;
}
" "
func private %f(v0.*@layout_1) -> *i256 {
    block0:
        v1.*i256 = bitcast v0 *i256;
        v2.*i256 = gep v0 0.i64 1.i64;
        return v1;
}
"
-- two rewritten, in two blocks, one left alone
#guard accepts [] "
func private %f(v0.*[i256; 4], v2.i1) -> *i256 {
    block0:
        v1.*i256 = gep v0 0.i64 0.i64;
        br v2 block1 block2;

    block1:
        v3.*i256 = gep v0 0.i64 0.i64;
        return v3;

    block2:
        v4.*i256 = gep v0 0.i64 1.i64;
        return v1;
}
" "
func private %f(v0.*[i256; 4], v2.i1) -> *i256 {
    block0:
        v1.*i256 = bitcast v0 *i256;
        br v2 block1 block2;

    block1:
        v3.*i256 = bitcast v0 *i256;
        return v3;

    block2:
        v4.*i256 = gep v0 0.i64 1.i64;
        return v1;
}
"

/-! ## A real pair of corpus v20 -/

def realEchoPre : String := "
func private %hash_calldata() -> i256 {
    block0:
        v0.*@layout_1 = alloca @layout_1;
        v22.i256 = evm_calldata_size;
        v33.*i256 = evm_malloc v22;
        v34.i256 = ptr_to_int v33 i256;
        memzero v34 v22;
        v44.*i256 = gep v0 0.i64 0.i64;
        mstore v44 v34 i256;
        v45.*i256 = gep v0 0.i64 1.i64;
        mstore v45 v22 i256;
        v46.*i256 = gep v0 0.i64 2.i64;
        mstore v46 v22 i256;
        call %calldatacopy v0 0.i256 0.i256 v22;
        v13.*i256 = gep v0 0.i256 1.i256;
        v14.i256 = mload v13 i256;
        v27.i256 = evm_keccak256 v34 v14;
        return v27;
}
"

def realEchoPost : String := "
func private %hash_calldata() -> i256 {
    block0:
        v0.*@layout_1 = alloca @layout_1;
        v22.i256 = evm_calldata_size;
        v33.*i256 = evm_malloc v22;
        v34.i256 = ptr_to_int v33 i256;
        memzero v34 v22;
        v44.*i256 = bitcast v0 *i256;
        mstore v44 v34 i256;
        v45.*i256 = gep v0 0.i64 1.i64;
        mstore v45 v22 i256;
        v46.*i256 = gep v0 0.i64 2.i64;
        mstore v46 v22 i256;
        call %calldatacopy v0 0.i256 0.i256 v22;
        v13.*i256 = gep v0 0.i256 1.i256;
        v14.i256 = mload v13 i256;
        v27.i256 = evm_keccak256 v34 v14;
        return v27;
}
"


#guard accepts tbl realEchoPre realEchoPost

/-! ## Rejected -/

-- an index that is not zero, or not an immediate
#guard rejects [] (sub arr "0.i64 0.i64" "0.i64 1.i64") arrP
#guard rejects [] (sub arr "0.i64 0.i64" "0.i64 v2") arrP
#guard rejects [] (sub arr "0.i64 0.i64" "v2 0.i64") arrP
-- the base or the type changed
#guard rejects [] arr (sub arrP "bitcast v0" "bitcast v2")
#guard rejects [] arr (sub arrP "bitcast v0 *i256" "bitcast v0 *i64")
#guard rejects [] arr (sub (sub arrP "v1.*i256 = bitcast v0 *i256" "v1.*i64 = bitcast v0 *i64") "-> *i256" "-> *i256")
-- the result renamed, or another statement changed
#guard rejects [] arr (sub (sub arrP "v1.*i256" "v5.*i256") "return v1" "return v5")
#guard rejects [] arr (sub arrP "return v1" "return v0")
-- a `gep` whose offset H does not define: a struct the table does not have
#guard rejects [] (sub arr "v0.*[i256; 4]" "v0.*@layout_1") (sub arrP "v0.*[i256; 4]" "v0.*@layout_1")
-- a `gep` through a base that is not a pointer type
#guard rejects [] (sub arr "gep v0 0.i64 0.i64" "gep v2 0.i64") (sub arrP "bitcast v0" "bitcast v2")
-- a phi, a terminator, the parameters or the name changed
#guard rejects [] arr (sub arrP "%f" "%g")
#guard rejects [] arr (sub arrP "v2.i64" "v2.i32")
#guard rejects [] arr (sub arrP "return v1" "return 0.i256")
-- the other direction
#guard rejects [] arrP arr

/-! ## Sections and objects -/

def secOf (text : String) : HSection :=
  match H.Parse.parseSnapshot text tbl with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

def obj (text : String) : H.Object := ⟨secOf text, secOf text⟩

#guard secCheckUpdate (secOf arrP) [fn arr]
#guard secCheckUpdate (secOf arr) [fn arr]
#guard secCheckUpdate (secOf arr) []
#guard !secCheckUpdate (secOf arrP) [fn (sub arr "%f" "%g")]
#guard !secCheckUpdate (secOf arrP) [fn (sub arr "0.i64 0.i64" "0.i64 1.i64")]
#guard checkUpdate (obj arrP) [fn arr] [fn arr]
#guard checkUpdate (obj arrP) [] []
#guard !checkUpdate (obj arrP) [fn (sub arr "0.i64 0.i64" "0.i64 1.i64")] []
#guard (whyFunc [] (fn arr) (fn arrP)).isNone
#guard (whyFunc [] (fn arrP) (fn arr)).isSome

end Fe.Sonatina.Stage3.Place.GepFold.Tests
