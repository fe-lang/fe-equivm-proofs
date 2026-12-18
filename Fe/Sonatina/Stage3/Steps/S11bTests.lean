import Fe.Sonatina.Stage3.Steps.S11b
import Fe.Sonatina.H.Parse
import Fe.Sonatina.H.Run

/-!
# Tests of S11b (`promote_mallocs`, `s3/promote`)

`S11b.checkFunc` on hand-written pairs of functions in the IR text syntax (read by the handover
reader), with runs of a pair at a size that is not a multiple of 32, and on four real pairs of corpus v20 (`WETH9`'s `deposit`, `Case44Bank`'s `credit`, and
`direct_static` and `lane` of `storage_map_recursive_views/C`: the `lowered` text brought up to the
pass and the pass's `out`); each rejected mutant is rejected for the reason it should be
(`S11b.whyFunc`); the section and object checks; and one accepted pair decided by the kernel
(`decide +kernel`).
-/

namespace Fe.Sonatina.Stage3.Place.S11b.Tests

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The first function of the text. -/
def fn (text : String) : HFunc :=
  match H.Parse.parseModule text with
  | .ok m => (m.funcs.head?).getD default
  | .error e => panic! e

def accepts (pre post : String) : Bool := checkFunc (fn pre) (fn post)

/-- The pair is rejected, for the reason `why`. -/
def rejects (why : String) (pre post : String) : Bool :=
  !checkFunc (fn pre) (fn post) && whyFunc (fn pre) (fn post) == some why

def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## One site of 32 bytes -/

def one : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 v0 i256;
        v2.i256 = mload v1 i256;
        return v2;
}
"

def oneP : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.*i256 = bitcast v3 *i256;
        mstore v4 v0 i256;
        v2.i256 = mload v4 i256;
        return v2;
}
"

#guard accepts one oneP
-- nothing changed
#guard accepts one one
-- the result unused: the alloca and the bitcast stay
#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*[i256; 1] = alloca [i256; 1];
        v4.*i256 = bitcast v3 *i256;
        return v0;
}
"

/-! ## Two sites: 64 and 96 bytes, one block, and a malloc left alone -/

def two : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        v2.*i256 = evm_malloc 96.i256;
        v7.*i256 = evm_malloc 32.i256;
        mstore v1 v0 i256;
        mstore v2 v1 i256;
        mstore v7 v2 i256;
        v3.i256 = mload v2 i256;
        return v3;
}
"

def twoP : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*[i256; 2] = alloca [i256; 2];
        v11.*i256 = bitcast v10 *i256;
        v12.*[i256; 3] = alloca [i256; 3];
        v13.*i256 = bitcast v12 *i256;
        v7.*i256 = evm_malloc 32.i256;
        mstore v11 v0 i256;
        mstore v13 v11 i256;
        mstore v7 v13 i256;
        v3.i256 = mload v13 i256;
        return v3;
}
"

#guard accepts two twoP
-- only the first, only the second, only the third
#guard accepts two (sub (sub (sub (sub twoP "v12.*[i256; 3] = alloca [i256; 3];\n        v13.*i256 = bitcast v12 *i256;\n" "v2.*i256 = evm_malloc 96.i256;\n")
  "mstore v13 v11 i256" "mstore v2 v11 i256") "mstore v7 v13 i256" "mstore v7 v2 i256") "mload v13 i256" "mload v2 i256")

/-! ## A site in a loop, its pointer returned, and in a phi -/

def loop : String := "
func private %f(v0.i256) -> *i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v4 block1);
        v2.*i256 = evm_malloc 32.i256;
        mstore v2 v1 i256;
        v3.i256 = mload v2 i256;
        v4.i256 = add v3 1.i256;
        v5.i1 = eq v4 10.i256;
        br v5 block2 block1;

    block2:
        return v2;
}
"

def loopP : String := "
func private %f(v0.i256) -> *i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v4 block1);
        v8.*[i256; 1] = alloca [i256; 1];
        v9.*i256 = bitcast v8 *i256;
        mstore v9 v1 i256;
        v3.i256 = mload v9 i256;
        v4.i256 = add v3 1.i256;
        v5.i1 = eq v4 10.i256;
        br v5 block2 block1;

    block2:
        return v9;
}
"

#guard accepts loop loopP

def phiPtr : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        br_table v0 block2 (0.i256 block1);

    block1:
        v2.*i256 = evm_malloc 64.i256;
        jump block3;

    block2:
        jump block3;

    block3:
        v3.*i256 = phi (v2 block1) (v1 block2);
        mstore v3 v0 i256;
        v4.i256 = mload v3 i256;
        return v4;
}
"

def phiPtrP : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v10.*[i256; 1] = alloca [i256; 1];
        v11.*i256 = bitcast v10 *i256;
        br_table v0 block2 (0.i256 block1);

    block1:
        v12.*[i256; 2] = alloca [i256; 2];
        v13.*i256 = bitcast v12 *i256;
        jump block3;

    block2:
        jump block3;

    block3:
        v3.*i256 = phi (v13 block1) (v11 block2);
        mstore v3 v0 i256;
        v4.i256 = mload v3 i256;
        return v4;
}
"

#guard accepts phiPtr phiPtrP

/-! ## Four real pairs of corpus v20 -/

def realDirectStaticPre : String := "
func private %direct_static(v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v39.i1 = is_zero v2;
        br v39 block62 block4;

    block62:
        v49.*i256 = evm_malloc 64.i256;
        v50.i256 = ptr_to_int v49 i256;
        mstore v50 v3 i256;
        v27.i256 = add v50 32.i256;
        mstore v27 v1 i256;
        v35.i256 = evm_keccak256 v50 64.i256;
        v38.i256 = evm_sload v35;
        return v38;

    block4:
        v43.i256 = sub v2 1.i256;
        v19.i256 = call %direct_static v1 v43 v3;
        return v19;
}
"

def realDirectStaticPost : String := "
func private %direct_static(v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v39.i1 = is_zero v2;
        br v39 block62 block4;

    block62:
        v53.*[i256; 2] = alloca [i256; 2];
        v54.*i256 = bitcast v53 *i256;
        v50.i256 = ptr_to_int v54 i256;
        mstore v50 v3 i256;
        v27.i256 = add v50 32.i256;
        mstore v27 v1 i256;
        v35.i256 = evm_keccak256 v50 64.i256;
        v38.i256 = evm_sload v35;
        return v38;

    block4:
        v43.i256 = sub v2 1.i256;
        v19.i256 = call %direct_static v1 v43 v3;
        return v19;
}
"

def realDepositPre : String := "
func private %deposit() {
    block0:
        v17.i256 = evm_caller;
        v19.i256 = evm_call_value;
        v170.*i256 = evm_malloc 64.i256;
        v171.i256 = ptr_to_int v170 i256;
        mstore v171 v17 i256;
        v30.i256 = add v171 32.i256;
        mstore v30 3.i256 i256;
        v42.i256 = evm_keccak256 v171 64.i256;
        v10.i256 = evm_sload v42;
        v11.i256 = add v10 v19;
        v174.*i256 = evm_malloc 64.i256;
        v175.i256 = ptr_to_int v174 i256;
        mstore v175 v17 i256;
        v51.i256 = add v175 32.i256;
        mstore v51 3.i256 i256;
        v60.i256 = evm_keccak256 v175 64.i256;
        evm_sstore v60 v11;
        v178.*i256 = evm_malloc 32.i256;
        v179.i256 = ptr_to_int v178 i256;
        mstore v179 v19 i256;
        evm_log2 v179 32.i256 -13569407764933135957707662995615205924891434450008393826643960198943177371492.i256 v17;
        return;
}
"

def realDepositPost : String := "
func private %deposit() {
    block0:
        v17.i256 = evm_caller;
        v19.i256 = evm_call_value;
        v181.*[i256; 2] = alloca [i256; 2];
        v182.*i256 = bitcast v181 *i256;
        v171.i256 = ptr_to_int v182 i256;
        mstore v171 v17 i256;
        v30.i256 = add v171 32.i256;
        mstore v30 3.i256 i256;
        v42.i256 = evm_keccak256 v171 64.i256;
        v10.i256 = evm_sload v42;
        v11.i256 = add v10 v19;
        v183.*[i256; 2] = alloca [i256; 2];
        v184.*i256 = bitcast v183 *i256;
        v175.i256 = ptr_to_int v184 i256;
        mstore v175 v17 i256;
        v51.i256 = add v175 32.i256;
        mstore v51 3.i256 i256;
        v60.i256 = evm_keccak256 v175 64.i256;
        evm_sstore v60 v11;
        v185.*[i256; 1] = alloca [i256; 1];
        v186.*i256 = bitcast v185 *i256;
        v179.i256 = ptr_to_int v186 i256;
        mstore v179 v19 i256;
        evm_log2 v179 32.i256 -13569407764933135957707662995615205924891434450008393826643960198943177371492.i256 v17;
        return;
}
"

def realCreditPre : String := "
func private %credit(v72.i256, v2.i256) {
    block0:
        v64.*i256 = evm_malloc 64.i256;
        v65.i256 = ptr_to_int v64 i256;
        mstore v65 v72 i256;
        v26.i256 = add v65 32.i256;
        mstore v26 0.i256 i256;
        v35.i256 = evm_keccak256 v65 64.i256;
        v9.i256 = evm_sload v35;
        v74.i256 = add v9 v2;
        v75.i1 = lt v74 v9;
        br v75 block2 block115;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block115:
        v68.*i256 = evm_malloc 64.i256;
        v69.i256 = ptr_to_int v68 i256;
        mstore v69 v72 i256;
        v44.i256 = add v69 32.i256;
        mstore v44 0.i256 i256;
        v52.i256 = evm_keccak256 v69 64.i256;
        evm_sstore v52 v74;
        return;
}
"

def realCreditPost : String := "
func private %credit(v72.i256, v2.i256) {
    block0:
        v76.*[i256; 2] = alloca [i256; 2];
        v77.*i256 = bitcast v76 *i256;
        v65.i256 = ptr_to_int v77 i256;
        mstore v65 v72 i256;
        v26.i256 = add v65 32.i256;
        mstore v26 0.i256 i256;
        v35.i256 = evm_keccak256 v65 64.i256;
        v9.i256 = evm_sload v35;
        v74.i256 = add v9 v2;
        v75.i1 = lt v74 v9;
        br v75 block2 block115;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block115:
        v78.*[i256; 2] = alloca [i256; 2];
        v79.*i256 = bitcast v78 *i256;
        v69.i256 = ptr_to_int v79 i256;
        mstore v69 v72 i256;
        v44.i256 = add v69 32.i256;
        mstore v44 0.i256 i256;
        v52.i256 = evm_keccak256 v69 64.i256;
        evm_sstore v52 v74;
        return;
}
"

def realLanePre : String := "
func private %lane(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v54.i1 = is_zero v1;
        br v54 block112 block116;

    block112:
        v65.*i256 = evm_malloc 64.i256;
        v66.i256 = ptr_to_int v65 i256;
        mstore v66 v2 i256;
        v22.i256 = add v66 32.i256;
        mstore v22 v0 i256;
        v32.i256 = evm_keccak256 v66 64.i256;
        v35.i256 = evm_sload v32;
        jump block4;

    block116:
        v69.*i256 = evm_malloc 64.i256;
        v70.i256 = ptr_to_int v69 i256;
        mstore v70 v2 i256;
        v42.i256 = add v70 32.i256;
        v73.i256 = add v0 1.i256;
        mstore v42 v73 i256;
        v50.i256 = evm_keccak256 v70 64.i256;
        v53.i256 = evm_sload v50;
        jump block4;

    block4:
        v14.i256 = phi (v35 block112) (v53 block116);
        return v14;
}
"

def realLanePost : String := "
func private %lane(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v54.i1 = is_zero v1;
        br v54 block112 block116;

    block112:
        v75.*[i256; 2] = alloca [i256; 2];
        v76.*i256 = bitcast v75 *i256;
        v66.i256 = ptr_to_int v76 i256;
        mstore v66 v2 i256;
        v22.i256 = add v66 32.i256;
        mstore v22 v0 i256;
        v32.i256 = evm_keccak256 v66 64.i256;
        v35.i256 = evm_sload v32;
        jump block4;

    block116:
        v77.*[i256; 2] = alloca [i256; 2];
        v78.*i256 = bitcast v77 *i256;
        v70.i256 = ptr_to_int v78 i256;
        mstore v70 v2 i256;
        v42.i256 = add v70 32.i256;
        v73.i256 = add v0 1.i256;
        mstore v42 v73 i256;
        v50.i256 = evm_keccak256 v70 64.i256;
        v53.i256 = evm_sload v50;
        jump block4;

    block4:
        v14.i256 = phi (v35 block112) (v53 block116);
        return v14;
}
"

#guard accepts realDepositPre realDepositPost
#guard accepts realCreditPre realCreditPost
#guard accepts realDirectStaticPre realDirectStaticPost
#guard accepts realLanePre realLanePost

/-! ## A size that is not a multiple of 32

The window is `⌈C / 32⌉` words, so the output's block is larger than the input's by `32 k - C` bytes. -/

#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 36.i256") (sub oneP "[i256; 1]" "[i256; 2]")
#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 66.i256") (sub oneP "[i256; 1]" "[i256; 3]")
#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 85.i256") (sub oneP "[i256; 1]" "[i256; 3]")
#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 33.i256") (sub oneP "[i256; 1]" "[i256; 2]")
#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 1.i256") oneP
#guard accepts (sub one "evm_malloc 32.i256" "evm_malloc 0.i256") (sub oneP "[i256; 1]" "[i256; 0]")
-- two sites of 36 and 68 bytes, and one of 32
#guard accepts (sub (sub two "evm_malloc 64" "evm_malloc 36") "evm_malloc 96" "evm_malloc 68") twoP

/-! ### Runs

A block of `C` bytes read at `[off, off + len)`: the input's access in `[C, 32 k)` is `ub` where the output's is
defined (the excused direction, which `Rel.injPadSub` relates), the accesses in `[0, C)` return the same bytes, and a
window of `k - 1` words (refused) would make the output `ub` where the input is defined. -/

/-- `%main`: the pointer `ptr` (defined by `site`) returned from `off`, `len` bytes. -/
def retProg (site ptr : String) (off len : Nat) : String :=
  s!"func private %main() \{\n    block0:\n{site}        v2.i256 = ptr_to_int {ptr} i256;\n        v3.i256 = add v2 {off}.i256;\n        evm_return v3 {len}.i256;\n}\n"

def inM (C off len : Nat) : String :=
  retProg s!"        v1.*i256 = evm_malloc {C}.i256;\n" "v1" off len

def outW (k off len : Nat) : String :=
  retProg s!"        v8.*[i256; {k}] = alloca [i256; {k}];\n        v9.*i256 = bitcast v8 *i256;\n" "v9" off len

def apart : Oracle := { addr := fun i => 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }
def same : Oracle := { addr := fun _ => 0x80, fresh := fun _ _ => 0xab }

/-- The outcome of `%main` in a few words: the returned bytes, or the kind of halt. -/
def runOut (o : Oracle) (text : String) : String :=
  let m := (H.Parse.parseModule text).toOption.getD default
  let s : HSection := ⟨m, "main", [(".", 0, 0)]⟩
  let I : ExecutionEnv := default
  match runRuntime 100000 o ⟨s, s⟩ I (World.init ((∅ : AccountMap).insert I.codeOwner default) default) with
  | .halt (.ends (.error (.stop d _))) _ => s!"return {d.toList}"
  | .halt .ub _ => "ub"
  | .halt .exhausted _ => "exhausted"
  | _ => "other"

-- the pair is accepted; a read of [8, 40) of a block of 36 bytes is `ub` in the input and defined in the output
#guard accepts (inM 36 8 32) (outW 2 8 32)
#guard runOut apart (inM 36 8 32) == "ub"
#guard runOut same (inM 36 8 32) == "ub"
#guard (runOut apart (outW 2 8 32)).startsWith "return"
#guard (runOut same (outW 2 8 32)).startsWith "return"
-- a read inside [0, 36): both return the same bytes
#guard accepts (inM 36 4 32) (outW 2 4 32)
#guard (runOut apart (inM 36 4 32)).startsWith "return"
#guard runOut apart (inM 36 4 32) == runOut apart (outW 2 4 32)
#guard runOut same (inM 36 0 36) == runOut same (outW 2 0 36)
-- the first byte past the block, 66 bytes in three words, 85 bytes
#guard runOut apart (inM 36 0 37) == "ub"
#guard (runOut apart (outW 2 0 37)).startsWith "return"
#guard runOut apart (inM 66 0 67) == "ub" && (runOut apart (outW 3 0 67)).startsWith "return"
#guard runOut apart (inM 85 0 86) == "ub" && (runOut apart (outW 3 0 86)).startsWith "return"
-- the window one word short is refused, and a run shows why: the output is `ub` where the input is defined
#guard rejects "site differs" (inM 36 4 32) (outW 1 4 32)
#guard (runOut apart (inM 36 4 32)).startsWith "return"
#guard runOut apart (outW 1 4 32) == "ub"
-- a window of one word more is refused; it is no refinement problem, only not the pass's window
#guard rejects "site differs" (inM 36 4 32) (outW 3 4 32)

/-! ## Rejected -/

-- a window of one word less than `⌈C / 32⌉` (the output's block smaller than the input's), or one word more
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 36.i256") oneP
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 33.i256") oneP
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 65.i256") (sub oneP "[i256; 1]" "[i256; 2]")
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 36.i256") (sub oneP "[i256; 1]" "[i256; 3]")
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 1.i256") (sub oneP "[i256; 1]" "[i256; 2]")
#guard rejects "site differs" (sub one "evm_malloc 32.i256" "evm_malloc 0.i256") oneP
-- the `alloca` smaller or larger than the request
#guard rejects "site differs" two (sub twoP "v10.*[i256; 2] = alloca [i256; 2]" "v10.*[i256; 1] = alloca [i256; 1]")
#guard rejects "site differs" one (sub (sub oneP "v3.*[i256; 1]" "v3.*[i256; 2]") "= alloca [i256; 1]" "= alloca [i256; 2]")
-- the `alloca` type and its result type disagree
#guard rejects "site differs" one (sub oneP "v3.*[i256; 1]" "v3.*[i256; 2]")
#guard rejects "site differs" one (sub oneP "= alloca [i256; 1]" "= alloca [i256; 2]")
-- a different result type
#guard rejects "site differs" one (sub oneP "v4.*i256 = bitcast v3 *i256" "v4.*i8 = bitcast v3 *i8")
-- a size that is not constant
#guard rejects "statements differ" (sub one "evm_malloc 32.i256" "evm_malloc v0") oneP
-- a site that is no pointer
#guard rejects "site differs" (sub one "v1.*i256 = evm_malloc" "v1.i256 = evm_malloc") (sub oneP "v4.*i256 = bitcast v3 *i256" "v4.i256 = bitcast v3 i256")
-- an extra statement in the window
#guard rejects "site differs" one (sub oneP "v4.*i256 = bitcast v3 *i256;" "v5.i256 = add v0 1.i256;\n        v4.*i256 = bitcast v3 *i256;")
-- the bitcast of another operand
#guard rejects "site differs" one (sub oneP "bitcast v3 *i256" "bitcast v0 *i256")
-- a `ptr_to_int` or a zext in place of the bitcast
#guard rejects "site differs" one (sub oneP "v4.*i256 = bitcast v3 *i256" "v4.i256 = ptr_to_int v3 i256")
-- a site turned into nothing, the uses renamed to a parameter
#guard rejects "statements differ" one (sub (sub (sub oneP "v3.*[i256; 1] = alloca [i256; 1];\n        v4.*i256 = bitcast v3 *i256;\n" "") "mstore v4" "mstore v0") "mload v4" "mload v0")
-- a dead evm_malloc deleted (alone in block or before other statements) is accepted
#guard accepts (sub one "v1.*i256 = evm_malloc 32.i256;\n" "v99.*i256 = evm_malloc 32.i256;\n        v1.*i256 = evm_malloc 32.i256;\n") oneP
-- a use not renamed
#guard rejects "statements differ" one (sub oneP "mstore v4 v0" "mstore v1 v0")
#guard rejects "terminator differs" loop (sub loopP "return v9" "return v2")
#guard rejects "phis differ" phiPtr (sub phiPtrP "(v13 block1)" "(v2 block1)")
-- the result defined again in the output (a second definition of it in the input)
#guard rejects "a replaced result is named in the output"
  (sub one "v1.*i256 = evm_malloc 32.i256;\n" "v1.*i256 = evm_malloc 32.i256;\n        v1.*i256 = evm_malloc 64.i256;\n")
  (sub oneP "v4.*i256 = bitcast v3 *i256;\n" "v4.*i256 = bitcast v3 *i256;\n        v1.*i256 = evm_malloc 64.i256;\n")
-- a new id that is the input's
#guard rejects "a new id is in the input" one (sub oneP "v3" "v0")
-- two sites with one pointer id
#guard rejects "a new id is defined twice" two (sub twoP "v13" "v11")
-- the scratch id the same as the pointer id
#guard rejects "a new id is defined twice" one (sub oneP "v3" "v4")
-- a phi operand not renamed, a terminator operand not renamed: above; a parameter or the name changed
#guard rejects "parameters differ" one (sub oneP "(v0.i256)" "(v0.i128)")
#guard rejects "function name" one (sub oneP "%f" "%g")
-- the other direction: the input's alloca is not a site
#guard !(accepts oneP one)
-- an unrelated statement changed
#guard rejects "statements differ" one (sub oneP "mload v4 i256" "mload v0 i256")

/-! ## Sections and objects -/

def secOf (text : String) : HSection :=
  match H.Parse.parseModule text with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

def obj (text : String) : H.Object := ⟨secOf text, secOf text⟩

-- a step lists the input function; the object after the pass has its promotion
#guard secCheckUpdate (secOf oneP) [fn one]
#guard secCheckUpdate (secOf one) [fn one]
#guard secCheckUpdate (secOf one) []
#guard !secCheckUpdate (secOf oneP) [fn (sub one "%f" "%g")]
#guard !secCheckUpdate (secOf oneP) [fn (sub one "evm_malloc 32.i256" "evm_malloc 64.i256")]
#guard checkUpdate (obj oneP) [fn one] [fn one]
#guard checkUpdate (obj oneP) [] [fn one]
#guard checkUpdate (obj oneP) [fn one] []
#guard checkUpdate (obj oneP) [] []
#guard !checkUpdate (obj oneP) [fn two] [fn one]
#guard !checkUpdate (obj oneP) [fn one] [fn two]
-- a function that is not the input's rewrite, among other functions
def twoFuncs (a b : String) : HSection :=
  { secOf a with module := { (secOf a).module with funcs := (secOf a).module.funcs ++ (secOf b).module.funcs } }

#guard secCheckUpdate (twoFuncs (sub oneP "%f" "%g") oneP) [fn one]
#guard secCheckUpdate (twoFuncs (sub oneP "%f" "%g") oneP) [fn one, fn (sub oneP "%f" "%g")]
#guard !secCheckUpdate (twoFuncs (sub oneP "%f" "%g") oneP) [fn (sub one "%f" "%g"), fn (sub one "mload v1" "mload v0")]

/-! ## The kernel decides it

A pair as terms, so that nothing but the check is reduced. -/

def kPre : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(1, .ptr (.int 256))], .base (.malloc (.imm 256 64))⟩,
       ⟨[], .base (.mstore (.var 1) (.var 0) (.int 256))⟩,
       ⟨[(2, .int 256)], .base (.mload (.var 1) (.int 256))⟩],
      .base (.ret [.var 2])⟩]⟩

def kPost : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [],
      [⟨[(3, .ptr (.array (.int 256) 2))], .base (.alloca (.array (.int 256) 2))⟩,
       ⟨[(4, .ptr (.int 256))], .base (.cast .bitcast (.var 3) (.ptr (.int 256)))⟩,
       ⟨[], .base (.mstore (.var 4) (.var 0) (.int 256))⟩,
       ⟨[(2, .int 256)], .base (.mload (.var 4) (.int 256))⟩],
      .base (.ret [.var 2])⟩]⟩

example : checkFunc kPre kPost = true := by decide +kernel

/-- The `alloca` of one word for a request of 64 bytes. -/
example : checkFunc kPre { kPost with blocks :=
    [⟨0, [],
      [⟨[(3, .ptr (.array (.int 256) 1))], .base (.alloca (.array (.int 256) 1))⟩,
       ⟨[(4, .ptr (.int 256))], .base (.cast .bitcast (.var 3) (.ptr (.int 256)))⟩,
       ⟨[], .base (.mstore (.var 4) (.var 0) (.int 256))⟩,
       ⟨[(2, .int 256)], .base (.mload (.var 4) (.int 256))⟩],
      .base (.ret [.var 2])⟩] } = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.S11b.Tests
