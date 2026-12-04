import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.H.Parse

/-!
# Tests of BrCanon (`branch_canonicalize`, `s3/brcanon`)

`BrCanon.checkFunc` on hand-written pairs of functions in the IR text syntax (read by the handover reader), and on three real pairs
of corpus v20 (`bump_halt` of `top265/lane_holds_before_halts/C`, `copy_from` and `try_new_zeroed` of `feproofs/O1/Precompiles/Modexp`:
the `lowered` text brought up to the pass and the pass's `out`); each rejected mutant is rejected; the section and object checks.
-/

namespace Fe.Sonatina.Stage3.Place.BrCanon.Tests

open Fe.Sonatina Fe.Sonatina.H

/-- The first function of the text. -/
def fn (text : String) : HFunc :=
  match H.Parse.parseSnapshot text with
  | .ok m => (m.funcs.head?).getD default
  | .error e => panic! e

def accepts (pre post : String) : Bool := checkFunc (fn pre) (fn post)

/-- The pair is rejected. -/
def rejects (pre post : String) : Bool := !checkFunc (fn pre) (fn post)

def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## `ne x y` to `eq x y` -/

def neEq : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = ne v0 v1;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

def neEqP : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v3.i1 = eq v0 v1;
        br v3 block2 block1;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

#guard accepts neEq neEqP
-- nothing changed
#guard accepts neEq neEq
-- pointers: `ne` and `eq` compare words
#guard accepts (sub (sub neEq "v0.i256, v1.i256" "v0.*i256, v1.*i256") "-> i256" "-> i256")
  (sub neEqP "v0.i256, v1.i256" "v0.*i256, v1.*i256")
-- an immediate, a statement before the comparison, two sites, a site in a loop
#guard accepts (sub neEq "v1" "5.i256") (sub neEqP "v1" "5.i256")
#guard accepts "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = add v0 v1;
        v2.i1 = ne v4 v1;
        br v2 block1 block2;

    block1:
        v5.i1 = ne v4 v0;
        br v5 block3 block2;

    block2:
        return 2.i256;

    block3:
        return 3.i256;
}
" "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = add v0 v1;
        v6.i1 = eq v4 v1;
        br v6 block2 block1;

    block1:
        v7.i1 = eq v4 v0;
        br v7 block2 block3;

    block2:
        return 2.i256;

    block3:
        return 3.i256;
}
"
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v3 block1);
        v3.i256 = add v1 1.i256;
        v4.i1 = ne v3 10.i256;
        br v4 block1 block2;

    block2:
        return v3;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v3 block1);
        v3.i256 = add v1 1.i256;
        v5.i1 = eq v3 10.i256;
        br v5 block2 block1;

    block2:
        return v3;
}
"

/-! ## `ne x 0.i256` to `is_zero x` -/

def neZero : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i1 = ne v0 0.i256;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

def neZeroP : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.i1 = is_zero v0;
        br v3 block2 block1;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

#guard accepts neZero neZeroP
-- a pointer, a value defined in the block
#guard accepts (sub neZero "v0.i256" "v0.*i256") (sub neZeroP "v0.i256" "v0.*i256")
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i1 = ne v1 0.i256;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v3.i1 = is_zero v1;
        br v3 block2 block1;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"
-- `ne x 0` may also be read as `eq x 0` (a pair of the first kind)
#guard accepts neZero (sub neZeroP "is_zero v0" "eq v0 0.i256")

/-! ## `eq x 1.i1` to `x` -/

def eqOne : String := "
func private %f(v0.i1) -> i256 {
    block0:
        v2.i1 = eq v0 1.i1;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

def eqOneP : String := "
func private %f(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

#guard accepts eqOne eqOneP
-- a comparison computed in the block
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 5.i256;
        v2.i1 = eq v1 1.i1;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 5.i256;
        br v1 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

/-! ## Three real pairs of corpus v20 -/

def realNeEqPre : String := "
func private %bump_halt(noalias v0.*i256, v1.*@layout_4) {
    block0:
        v4.i256 = mload v0 i256;
        v14.i256 = add v4 1.i256;
        v16.i256 = and v14 255.i256;
        v17.i1 = ne v14 v16;
        br v17 block2 block3;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block3:
        mstore v0 v16 i256;
        call %standalone_lane_holds_before_halts__lane_holds_before_halts__halt_fef3 v1;
        return;
}
"

def realNeEqPost : String := "
func private %bump_halt(noalias v0.*i256, v1.*@layout_4) {
    block0:
        v4.i256 = mload v0 i256;
        v14.i256 = add v4 1.i256;
        v16.i256 = and v14 255.i256;
        v18.i1 = eq v14 v16;
        br v18 block3 block2;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block3:
        mstore v0 v16 i256;
        call %standalone_lane_holds_before_halts__lane_holds_before_halts__halt_fef3 v1;
        return;
}
"

def realNeZeroPre : String := "
func private %copy_from(noalias v0.*@layout_1, v46.i256, v47.i256) {
    block0:
        v8.*i256 = gep v0 0.i256 1.i256;
        v9.i256 = mload v8 i256;
        v10.i1 = eq v47 v9;
        br v10 block4 block15;

    block15:
        evm_revert_word 1313373041.i256 50.i256;

    block4:
        v14.*i256 = bitcast v0 *i256;
        v15.i256 = mload v14 i256;
        v51.i256 = shl 3.i256 v47;
        v52.i256 = shr 253.i256 v47;
        v53.i1 = ne v52 0.i256;
        br v53 block40 block8;

    block40:
        evm_revert_word 1313373041.i256 17.i256;

    block8:
        evm_mcopy v15 v46 v51;
        return;
}
"

def realNeZeroPost : String := "
func private %copy_from(noalias v0.*@layout_1, v46.i256, v47.i256) {
    block0:
        v8.*i256 = gep v0 0.i256 1.i256;
        v9.i256 = mload v8 i256;
        v10.i1 = eq v47 v9;
        br v10 block4 block15;

    block15:
        evm_revert_word 1313373041.i256 50.i256;

    block4:
        v14.*i256 = bitcast v0 *i256;
        v15.i256 = mload v14 i256;
        v51.i256 = shl 3.i256 v47;
        v52.i256 = shr 253.i256 v47;
        v54.i1 = is_zero v52;
        br v54 block8 block40;

    block40:
        evm_revert_word 1313373041.i256 17.i256;

    block8:
        evm_mcopy v15 v46 v51;
        return;
}
"

def realEqOnePre : String := "
func private %try_new_zeroed(v0.i256) -> (i1, i256, i256) {
    block0:
        v15.i1 = gt v0 2305843009213693951.i256;
        br v15 block22 block11;

    block11:
        v44.i256 = shl 3.i256 v0;
        (v60.i1, v61.i256) = call %try_alloc_bytes v44;
        v54.i1 = eq v60 1.i1;
        br v54 block13 block22;

    block13:
        memzero v61 v44;
        return (1.i1, v61, v0);

    block22:
        return (0.i1, 0.i256, 0.i256);
}
"

def realEqOnePost : String := "
func private %try_new_zeroed(v0.i256) -> (i1, i256, i256) {
    block0:
        v15.i1 = gt v0 2305843009213693951.i256;
        br v15 block22 block11;

    block11:
        v44.i256 = shl 3.i256 v0;
        (v60.i1, v61.i256) = call %try_alloc_bytes v44;
        br v60 block13 block22;

    block13:
        memzero v61 v44;
        return (1.i1, v61, v0);

    block22:
        return (0.i1, 0.i256, 0.i256);
}
"


#guard accepts realNeEqPre realNeEqPost
#guard accepts realNeZeroPre realNeZeroPost
#guard accepts realEqOnePre realEqOnePost

/-! ## Rejected -/

-- the targets not swapped, swapped when they must not be, or the wrong ones
#guard rejects neEq (sub neEqP "br v3 block2 block1" "br v3 block1 block2")
#guard rejects neZero (sub neZeroP "br v3 block2 block1" "br v3 block1 block2")
#guard rejects eqOne (sub eqOneP "br v0 block1 block2" "br v0 block2 block1")
#guard rejects neEq (sub neEqP "br v3 block2 block1" "br v3 block2 block2")
-- the wrong comparison: `ne` kept, `lt` or `le`, an operand changed or swapped to another value
#guard rejects neEq (sub neEqP "v3.i1 = eq v0 v1" "v3.i1 = ne v0 v1")
#guard rejects neEq (sub neEqP "v3.i1 = eq v0 v1" "v3.i1 = lt v0 v1")
#guard rejects neEq (sub neEqP "v3.i1 = eq v0 v1" "v3.i1 = eq v0 v0")
#guard rejects neEq (sub neEqP "v3.i1 = eq v0 v1" "v3.i1 = eq v1 v0")
-- `ne x 5` is not `is_zero x`, an `is_zero` of another value, `eq` where `is_zero` goes
#guard rejects (sub neZero "0.i256" "5.i256") neZeroP
#guard rejects neZero (sub neZeroP "is_zero v0" "is_zero v1")
#guard rejects (sub neZero "ne v0 0.i256" "ne v0 1.i256") neZeroP
-- `x` too narrow: an `i8` for `ne x 0.i256` (stuck in H), an `i256` for `eq x 1.i1` (stuck in H)
#guard rejects (sub neZero "v0.i256" "v0.i8") (sub neZeroP "v0.i256" "v0.i8")
#guard rejects (sub eqOne "v0.i1" "v0.i256") (sub eqOneP "v0.i1" "v0.i256")
#guard rejects (sub eqOne "v0.i1" "v0.i8") (sub eqOneP "v0.i1" "v0.i8")
-- `eq x 0.i1` is not `br x`; `eq x 1.i256` neither
#guard rejects (sub eqOne "1.i1" "0.i1") eqOneP
#guard rejects (sub eqOne "1.i1" "1.i256") eqOneP
-- the new result is an id of the input (the comparison's own, or another)
#guard rejects neEq (sub (sub neEqP "v3.i1" "v2.i1") "br v3" "br v2")
#guard rejects neEq (sub (sub neEqP "v3.i1" "v1.i1") "br v3" "br v1")
-- the old result still named in the output
#guard rejects neEq (sub neEqP "return 2.i256" "return v2")
-- the comparison not the statement before the `br`
#guard rejects "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = ne v0 v1;
        v4.i256 = add v0 1.i256;
        br v2 block1 block2;

    block1:
        return v4;

    block2:
        return 2.i256;
}
" "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = add v0 1.i256;
        v3.i1 = eq v0 v1;
        br v3 block2 block1;

    block1:
        return v4;

    block2:
        return 2.i256;
}
"
-- the comparison's result of another type
#guard rejects (sub neEq "v2.i1 = ne" "v2.i8 = ne") (sub neEqP "v3.i1" "v3.i8")
-- another statement, a phi, a terminator, the blocks, the parameters or the name changed
#guard rejects neEq (sub neEqP "return 1.i256" "return 3.i256")
#guard rejects neEq (sub neEqP "block1:\n        return 1" "block1:\n        v9.i256 = add v0 1.i256;\n        return 1")
#guard rejects neEq (sub neEqP "%f" "%g")
#guard rejects neEq (sub neEqP "v1.i256)" "v1.i128)")
#guard rejects neEq (sub neEqP "block2:\n        return 2.i256;\n}" "block2:\n        return 2.i256;\n\n    block3:\n        return 3.i256;\n}")
-- a `jump` for the branch
#guard rejects neEq (sub neEqP "br v3 block2 block1" "jump block1")
-- the other direction
#guard rejects neEqP neEq
#guard rejects neZeroP neZero
#guard rejects eqOneP eqOne

/-! ## Sections and objects -/

def secOf (text : String) : HSection :=
  match H.Parse.parseSnapshot text with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

def obj (text : String) : H.Object := ⟨secOf text, secOf text⟩

#guard secCheckUpdate (secOf neEqP) [fn neEq]
#guard secCheckUpdate (secOf neEq) [fn neEq]
#guard secCheckUpdate (secOf neEq) []
#guard !secCheckUpdate (secOf neEqP) [fn (sub neEq "%f" "%g")]
#guard !secCheckUpdate (secOf neEqP) [fn neZero]
#guard checkUpdate (obj neEqP) [fn neEq] [fn neEq]
#guard checkUpdate (obj neEqP) [] [fn neEq]
#guard checkUpdate (obj neEqP) [] []
#guard !checkUpdate (obj neEqP) [fn neZero] []
-- the diagnostics agree with the check
#guard (whyFunc (fn neEq) (fn neEqP)).isNone
#guard (whyFunc (fn neEq) (fn (sub neEqP "br v3 block2 block1" "br v3 block1 block2"))).isSome
#guard (whyUpdate (obj neEqP) [fn neEq] []).isNone
#guard (whyUpdate (obj neEqP) [fn neZero] []).isSome

end Fe.Sonatina.Stage3.Place.BrCanon.Tests
