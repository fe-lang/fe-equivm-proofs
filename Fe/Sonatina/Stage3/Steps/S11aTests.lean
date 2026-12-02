import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.H.Parse

/-!
# Tests of S11a (`keccak_words`, `s3/s11a`)

`S11a.checkFunc` on hand-written pairs of functions in the IR text syntax (read by the handover
reader), and on two real pairs of corpus v15 (WETH9 and Signer, below); each rejected mutant is
rejected for the reason it should be (`S11a.whyFunc`); the section and object checks; and one
accepted pair decided by the kernel (`decide +kernel`).
-/

namespace Fe.Sonatina.Stage3.Place.S11a.Tests

open Fe.Sonatina Fe.Sonatina.H

/-- The first function of the text. -/
def fn (text : String) : HFunc :=
  match H.Parse.parseModule text with
  | .ok m => (m.funcs.head?).getD default
  | .error e => panic! e

def accepts (pre post : String) : Bool := checkFunc (fn pre) (fn post)

/-- The pair is rejected, for the reason `why`. -/
def rejects (why : String) (pre post : String) : Bool :=
  !checkFunc (fn pre) (fn post) && whyFunc (fn pre) (fn post) == some why

/-! ## One word -/

def one : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        return v1;
}
"

def oneW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v0 i256;
        v5.i256 = evm_keccak256 v4 32.i256;
        return v5;
}
"

#guard accepts one oneW
-- a pair is accepted when nothing changed, a zero-word hash included
#guard accepts one one
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words;
        return v1;
}
"

/-! ## Two words, one of them an immediate -/

def two : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0 7.i256;
        return v1;
}
"

def twoW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 2] = alloca [i256; 2];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v0 i256;
        v5.i256 = add v4 32.i256;
        mstore v5 7.i256 i256;
        v6.i256 = evm_keccak256 v4 64.i256;
        return v6;
}
"

#guard accepts two twoW

/-! ## Five words: the real `separator` of corpus v15 (`top265/eip712_domain/Signer.sidecar.json`,
section `runtime`, `pre_machine_steps`: `lowered` and the `keccak_words` step), with an immediate
first word, a phi taking the digest, and `alloca`s before the hash -/

def sepPre : String := "
func private %separator(v0.i256) -> i256 {
    block0:
        v27.i256 = evm_chain_id;
        v28.i256 = evm_address;
        v5.i256 = add v0 64.i256;
        v39.*i256 = alloca i256;
        evm_code_copy v39 v5 32.i256;
        v40.i256 = mload v39 i256;
        v7.i1 = eq v27 v40;
        br v7 block5 block3;

    block2:
        v10.i256 = add v0 128.i256;
        v41.*i256 = alloca i256;
        evm_code_copy v41 v10 32.i256;
        v42.i256 = mload v41 i256;
        jump block4;

    block3:
        v43.*i256 = alloca i256;
        evm_code_copy v43 v0 32.i256;
        v44.i256 = mload v43 i256;
        v15.i256 = add v0 32.i256;
        v45.*i256 = alloca i256;
        evm_code_copy v45 v15 32.i256;
        v46.i256 = mload v45 i256;
        v38.i256 = evm_keccak256_words -52716064676786082020591434766380454285206545917311776621925683646084292198385.i256 v44 v46 v27 v28;
        jump block4;

    block4:
        v20.i256 = phi (v42 block2) (v38 block3);
        return v20;

    block5:
        v23.i256 = add v0 96.i256;
        v47.*i256 = alloca i256;
        evm_code_copy v47 v23 32.i256;
        v48.i256 = mload v47 i256;
        v33.i1 = eq v28 v48;
        br v33 block2 block3;
}
"

def sepPost : String := "
func private %separator(v0.i256) -> i256 {
    block0:
        v27.i256 = evm_chain_id;
        v28.i256 = evm_address;
        v5.i256 = add v0 64.i256;
        v39.*i256 = alloca i256;
        evm_code_copy v39 v5 32.i256;
        v40.i256 = mload v39 i256;
        v7.i1 = eq v27 v40;
        br v7 block5 block3;

    block2:
        v10.i256 = add v0 128.i256;
        v41.*i256 = alloca i256;
        evm_code_copy v41 v10 32.i256;
        v42.i256 = mload v41 i256;
        jump block4;

    block3:
        v43.*i256 = alloca i256;
        evm_code_copy v43 v0 32.i256;
        v44.i256 = mload v43 i256;
        v15.i256 = add v0 32.i256;
        v45.*i256 = alloca i256;
        evm_code_copy v45 v15 32.i256;
        v46.i256 = mload v45 i256;
        v50.*[i256; 5] = alloca [i256; 5];
        v51.i256 = ptr_to_int v50 i256;
        mstore v51 -52716064676786082020591434766380454285206545917311776621925683646084292198385.i256 i256;
        v52.i256 = add v51 32.i256;
        mstore v52 v44 i256;
        v53.i256 = add v51 64.i256;
        mstore v53 v46 i256;
        v54.i256 = add v51 96.i256;
        mstore v54 v27 i256;
        v55.i256 = add v51 128.i256;
        mstore v55 v28 i256;
        v56.i256 = evm_keccak256 v51 160.i256;
        jump block4;

    block4:
        v20.i256 = phi (v42 block2) (v56 block3);
        return v20;

    block5:
        v23.i256 = add v0 96.i256;
        v47.*i256 = alloca i256;
        evm_code_copy v47 v23 32.i256;
        v48.i256 = mload v47 i256;
        v33.i1 = eq v28 v48;
        br v33 block2 block3;
}
"

#guard accepts sepPre sepPost

/-! ## The real `keccak_words` of corpus v15 (`feproofs/O0/WETH9/WETH9.sidecar.json`, section
`init`, `pre_machine_steps`), one word that a `mload` gave -/

def wethPre : String := "
func private %keccak_words(v5.i256) -> i256 {
    block0:
        v7.*[i256; 1] = alloca [i256; 1];
        v9.*i256 = gep v7 0.i64 0.i64;
        mstore v9 v5 i256;
        v10.*i256 = gep v7 0.i64 0.i64;
        v11.i256 = mload v10 i256;
        v4.i256 = evm_keccak256_words v11;
        return v4;
}
"

def wethPost : String := "
func private %keccak_words(v5.i256) -> i256 {
    block0:
        v7.*[i256; 1] = alloca [i256; 1];
        v9.*i256 = gep v7 0.i64 0.i64;
        mstore v9 v5 i256;
        v10.*i256 = gep v7 0.i64 0.i64;
        v11.i256 = mload v10 i256;
        v13.*[i256; 1] = alloca [i256; 1];
        v14.i256 = ptr_to_int v13 i256;
        mstore v14 v11 i256;
        v15.i256 = evm_keccak256 v14 32.i256;
        return v15;
}
"

#guard accepts wethPre wethPost

/-! ## A pointer as a word -/

def ptrWord : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = evm_keccak256_words v1 v0;
        return v2;
}
"

def ptrWordW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        v4.*[i256; 2] = alloca [i256; 2];
        v5.i256 = ptr_to_int v4 i256;
        mstore v5 v1 i256;
        v6.i256 = add v5 32.i256;
        mstore v6 v0 i256;
        v7.i256 = evm_keccak256 v5 64.i256;
        return v7;
}
"

#guard accepts ptrWord ptrWordW

/-! ## Two hashes in a block, the second taking the first's digest -/

def chain : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v2.i256 = evm_keccak256_words v1 v0;
        return v2;
}
"

def chainW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*[i256; 1] = alloca [i256; 1];
        v11.i256 = ptr_to_int v10 i256;
        mstore v11 v0 i256;
        v12.i256 = evm_keccak256 v11 32.i256;
        v13.*[i256; 2] = alloca [i256; 2];
        v14.i256 = ptr_to_int v13 i256;
        mstore v14 v12 i256;
        v15.i256 = add v14 32.i256;
        mstore v15 v0 i256;
        v16.i256 = evm_keccak256 v14 64.i256;
        return v16;
}
"

#guard accepts chain chainW
-- only the first of the two is lowered
#guard accepts chain "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*[i256; 1] = alloca [i256; 1];
        v11.i256 = ptr_to_int v10 i256;
        mstore v11 v0 i256;
        v12.i256 = evm_keccak256 v11 32.i256;
        v2.i256 = evm_keccak256_words v12 v0;
        return v2;
}
"
-- only the second
#guard accepts chain "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v13.*[i256; 2] = alloca [i256; 2];
        v14.i256 = ptr_to_int v13 i256;
        mstore v14 v1 i256;
        v15.i256 = add v14 32.i256;
        mstore v15 v0 i256;
        v16.i256 = evm_keccak256 v14 64.i256;
        return v16;
}
"

/-! ## A hash in a loop, its digest feeding a phi -/

def loop : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v3 block1);
        v3.i256 = evm_keccak256_words v1;
        v4.i1 = eq v3 0.i256;
        br v4 block2 block1;

    block2:
        return v3;
}
"

def loopW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v13 block1);
        v10.*[i256; 1] = alloca [i256; 1];
        v11.i256 = ptr_to_int v10 i256;
        mstore v11 v1 i256;
        v13.i256 = evm_keccak256 v11 32.i256;
        v4.i1 = eq v13 0.i256;
        br v4 block2 block1;

    block2:
        return v13;
}
"

#guard accepts loop loopW

/-! ## An `alloca` after the hash -/

def after : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v2.*i256 = alloca i256;
        mstore v2 v1 i256;
        v3.i256 = mload v2 i256;
        return v3;
}
"

def afterW : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v7.*[i256; 1] = alloca [i256; 1];
        v8.i256 = ptr_to_int v7 i256;
        mstore v8 v0 i256;
        v9.i256 = evm_keccak256 v8 32.i256;
        v2.*i256 = alloca i256;
        mstore v2 v9 i256;
        v3.i256 = mload v2 i256;
        return v3;
}
"

#guard accepts after afterW

/-! ## Rejected, each for its own reason -/

/-- `text` with its first `a` replaced by `b`; the text must contain `a`. -/
def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

-- wrong offset
#guard rejects "window differs" two (sub twoW "add v4 32.i256" "add v4 64.i256")
-- wrong length
#guard rejects "window differs" two (sub twoW "evm_keccak256 v4 64.i256" "evm_keccak256 v4 32.i256")
#guard rejects "window differs" one (sub oneW "evm_keccak256 v4 32.i256" "evm_keccak256 v4 64.i256")
-- words out of order
#guard rejects "window differs" ptrWord
  (sub (sub (sub ptrWordW "mstore v5 v1 i256" "mstore v5 vX i256") "mstore v6 v0 i256"
    "mstore v6 v1 i256") "vX" "v0")
-- a word not renamed: the second hash still stores the first's old result
#guard rejects "window differs" chain (sub chainW "mstore v14 v12 i256" "mstore v14 v1 i256")
-- the addresses used outside the window
#guard rejects "terminator differs" one (sub oneW "return v5" "return v4")
#guard rejects "terminator differs" one (sub oneW "return v5" "return v3")
#guard rejects "terminator differs" two (sub twoW "return v6" "return v5")
#guard rejects "statements differ" one (sub oneW "return v5;" "v6.i256 = add v4 1.i256;\n        return v5;")
-- a new id that the input uses
#guard rejects "a new id is in the input" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v4.i256 = add v1 1.i256;
        return v4;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v0 i256;
        v5.i256 = evm_keccak256 v4 32.i256;
        v4.i256 = add v5 1.i256;
        return v4;
}
"
-- the digest of a window defined twice, as another window's digest or as its own scratch id
#guard rejects "a new id is defined twice" chain
  (sub (sub chainW "v16.i256 = evm_keccak256" "v12.i256 = evm_keccak256") "return v16" "return v12")
#guard rejects "a new id is defined twice" one (sub (sub oneW "v5.i256 = evm_keccak256" "v4.i256 = evm_keccak256") "return v5" "return v4")
-- the replaced result still used, or defined
#guard rejects "terminator differs" one (sub oneW "return v5" "return v1")
#guard rejects "a replaced result is named in the output" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v1.i256 = add v0 1.i256;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v0 i256;
        v5.i256 = evm_keccak256 v4 32.i256;
        v1.i256 = add v0 1.i256;
        return v5;
}
"
-- a result replaced twice (an input that defines it twice): the second window's digest is not the
-- one the renaming gives its result
#guard rejects "digest is not the hash's result renamed" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v0;
        v1.i256 = evm_keccak256_words v1;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v0 i256;
        v5.i256 = evm_keccak256 v4 32.i256;
        v6.*[i256; 1] = alloca [i256; 1];
        v7.i256 = ptr_to_int v6 i256;
        mstore v7 v5 i256;
        v8.i256 = evm_keccak256 v7 32.i256;
        return v5;
}
"
-- a zero-word hash folded to an immediate: its uses are the immediate, or it is dropped
#guard rejects "terminator differs" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return 123.i256;
}
"
#guard rejects "statements differ" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return v1;
}
"
-- a zero-word hash lowered to a window of no stores
#guard rejects "window differs" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 0] = alloca [i256; 0];
        v4.i256 = ptr_to_int v3 i256;
        v5.i256 = evm_keccak256 v4 0.i256;
        return v5;
}
"
-- an unrelated statement changed
#guard rejects "statements differ" after (sub afterW "mload v2 i256" "mload v9 i256")
#guard rejects "statements differ" after (sub afterW "mstore v2 v9 i256" "mstore v2 v0 i256")
-- the `mstore` type not `i256`
#guard rejects "window differs" one (sub oneW "mstore v4 v0 i256" "mstore v4 v0 i64")
-- the `alloca` type not `[i256; k]`
#guard rejects "window differs" one (sub oneW "v3.*[i256; 1]" "v3.*[i256; 2]")
#guard rejects "window differs" one (sub oneW "= alloca [i256; 1]" "= alloca [i256; 2]")
#guard rejects "window differs" one
  (sub (sub oneW "v3.*[i256; 1]" "v3.*[i256; 2]") "= alloca [i256; 1]" "= alloca [i256; 2]")
-- a window with a store missing
#guard rejects "window differs" two (sub twoW "        mstore v5 7.i256 i256;\n" "")
#guard rejects "window differs" two (sub twoW "        mstore v4 v0 i256;\n" "")
-- a parameter, a block or the name changed
#guard rejects "parameters differ" one (sub oneW "(v0.i256)" "(v0.i128)")
#guard rejects "function name" one (sub oneW "%f" "%g")
-- a phi operand not renamed
#guard rejects "phis differ" loop (sub loopW "(v13 block1)" "(v3 block1)")
-- a terminator operand not renamed
#guard rejects "terminator differs" loop (sub loopW "return v13" "return v3")
-- the window defined in another block
#guard rejects "statements differ" loop (sub loopW "block2:\n        return v13;" "block2:\n        v3.i256 = add v0 1.i256;\n        return v13;")
-- renaming the other direction: the input hash is the window, the output the hash
#guard !(accepts oneW one)

-- the result or the digest not `i256`
#guard rejects "statements differ" (sub one "v1.i256 = evm_keccak256_words" "v1.i8 = evm_keccak256_words") oneW
#guard rejects "window differs" one (sub oneW "v5.i256 = evm_keccak256" "v5.i8 = evm_keccak256")

-- a hash that reads its own result (unbound at its first run: neither side has a run there)
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_keccak256_words v1;
        return v1;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.i256 = ptr_to_int v3 i256;
        mstore v4 v5 i256;
        v5.i256 = evm_keccak256 v4 32.i256;
        return v5;
}
"

/-! ## Sections and objects -/

def secOf (text : String) : HSection :=
  match H.Parse.parseModule text with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

def obj (text : String) : H.Object := ⟨secOf text, secOf text⟩

#guard secCheck (secOf one) (secOf oneW)
#guard check (obj one) (obj oneW)
#guard secCheck (secOf one) (secOf one)
#guard !secCheck (secOf one) (secOf (sub oneW "return v5" "return v1"))
#guard !secCheck (secOf one) { secOf oneW with entry := "g" }
#guard !secCheck (secOf one) { secOf oneW with symbols := [("x", 0, 0)] }
#guard !secCheck (secOf one) (secOf (sub oneW "%f" "%g"))
#guard !secCheck (secOf one)
  { secOf oneW with module := { (secOf oneW).module with structs := [("t", [])] } }
#guard !secCheck (secOf one)
  { secOf oneW with module := { (secOf oneW).module with fixedLimit := some 0 } }
#guard !secCheck (secOf one)
  { secOf oneW with module := { (secOf oneW).module with globals := [⟨"$g", .int 8, .int 0⟩] } }
#guard !check (obj one) { obj oneW with init := secOf (sub oneW "return v5" "return v1") }
-- the functions must be the same functions in the same order
#guard !secCheck
  { secOf one with module := { (secOf one).module with funcs := (secOf one).module.funcs ++ (secOf two).module.funcs } }
  { secOf oneW with module := { (secOf oneW).module with funcs := (secOf two).module.funcs ++ (secOf oneW).module.funcs } }

/-- A module of two functions, the second of which is lowered. -/
def twoFuncs (a b : String) : HSection :=
  { secOf a with module := { (secOf a).module with funcs := (secOf a).module.funcs ++ (secOf b).module.funcs } }

#guard secCheck (twoFuncs (sub one "%f" "%g") one) (twoFuncs (sub one "%f" "%g") oneW)
#guard secCheck (twoFuncs (sub one "%f" "%g") one) (twoFuncs (sub oneW "%f" "%g") oneW)

/-! ## The kernel decides it

A pair as terms, so that nothing but the check is reduced. -/

def kPre : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.keccakWords [.var 0, .imm 256 7])⟩], .base (.ret [.var 1])⟩]⟩

def kPost : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(3, .ptr (.array (.int 256) 2))], .base (.alloca (.array (.int 256) 2))⟩,
       ⟨[(4, .int 256)], .base (.cast .ptrToInt (.var 3) (.int 256))⟩,
       ⟨[], .base (.mstore (.var 4) (.var 0) (.int 256))⟩,
       ⟨[(5, .int 256)], .base (.bin .add (.var 4) (.imm 256 32))⟩,
       ⟨[], .base (.mstore (.var 5) (.imm 256 7) (.int 256))⟩,
       ⟨[(6, .int 256)], .base (.evm .keccak256 [.var 4, .imm 256 64])⟩],
      .base (.ret [.var 6])⟩]⟩

example : checkFunc kPre kPost = true := by decide +kernel

/-- The window's last statement of the wrong length. -/
example : checkFunc kPre { kPost with blocks :=
    [⟨0, [],
      [⟨[(3, .ptr (.array (.int 256) 2))], .base (.alloca (.array (.int 256) 2))⟩,
       ⟨[(4, .int 256)], .base (.cast .ptrToInt (.var 3) (.int 256))⟩,
       ⟨[], .base (.mstore (.var 4) (.var 0) (.int 256))⟩,
       ⟨[(5, .int 256)], .base (.bin .add (.var 4) (.imm 256 32))⟩,
       ⟨[], .base (.mstore (.var 5) (.imm 256 7) (.int 256))⟩,
       ⟨[(6, .int 256)], .base (.evm .keccak256 [.var 4, .imm 256 32])⟩],
      .base (.ret [.var 6])⟩] } = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.S11a.Tests
