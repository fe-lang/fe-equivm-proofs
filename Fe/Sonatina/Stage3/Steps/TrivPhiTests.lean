import Fe.Sonatina.Stage3.Steps.TrivPhi
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the trivial phi check (`Stage3/Steps/TrivPhi.lean`, `s3/adcex`)

`TrivPhi.checkFunc` on hand-written pairs in the IR text syntax, the shape of the corpus's `licm` and `sccp`
`cfg_cleanup` steps (`phi (0.i256 block7)` removed, its uses in the block and on the edge out of it replaced by the
immediate), and the step `secCheckUpdate` on sections built from them.  Each accepted pair is accepted by `checkFunc` and
by `whyFunc`; each rejected one is rejected by both.

Accepted: a phi of one operand; a phi of two equal immediates; a phi whose back edge operand is itself; two chained
phis; a use in the phi's block and as the operand of a phi of a successor on the edge out of it.

Rejected: another immediate in the output; a phi with operands that differ; a use in another block (the output's
substitution is local, the pair is not); a phi the output keeps; a phi of a variable.
-/

namespace Fe.Sonatina.Stage3.Place.TrivPhi.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def why (types : List String) (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc s g f (readFn types post).2

def agree (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  checkFunc s g f (readFn types post).2 == (why types pre post).isNone

def accepts (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (checkFunc s g f (readFn types post).2 && agree types pre post) ||
    dbgTrace s!"rejected: {repr (why types pre post)}" fun _ => false

def rejects (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (!checkFunc s g f (readFn types post).2 && agree types pre post) ||
    dbgTrace s!"accepted: {repr (why types pre post)}" fun _ => false

/-- The shape of the corpus's pair: a loop entered through a block whose phi has the one operand `0.i256`. -/
def loopPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0);
        v2.i256 = shl 5.i256 v1;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (v1 block1);
        v5.i256 = add v3 v2;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v5;
}
"

def loopPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = shl 5.i256 0.i256;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (0.i256 block1);
        v5.i256 = add v3 v2;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v5;
}
"

#guard accepts [] loopPre loopPost
-- the pair is no step
#guard accepts [] loopPost loopPost
-- a phi of two equal immediates (a loop header), and one that takes itself on the back edge of its own block
def headPre (back : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) @BACK@;
        v2.i256 = add v1 v0;
        v6.i1 = lt v2 v0;
        br v6 block2 block3;

    block2:
        jump block1;

    block3:
        return v2;
}
".replace "@BACK@" back
def headPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = add 0.i256 v0;
        v6.i1 = lt v2 v0;
        br v6 block2 block3;

    block2:
        jump block1;

    block3:
        return v2;
}
"
#guard accepts [] (headPre "(0.i256 block2)") headPost
def selfPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v1 block1);
        v2.i256 = add v1 v0;
        v6.i1 = lt v2 v0;
        br v6 block1 block3;

    block3:
        return v2;
}
"
def selfPost : String := headPost.replace "br v6 block2 block3;

    block2:\n        jump block1;\n\n" "br v6 block1 block3;\n\n"
#guard accepts [] selfPre selfPost
-- two chained phis: the second takes the first on the edge out of its block
def chainPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0);
        v2.i256 = shl 5.i256 v1;
        jump block2;

    block2:
        v7.i256 = phi (v1 block1);
        v8.i256 = add v7 v2;
        return v8;
}
"
def chainPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = shl 5.i256 0.i256;
        jump block2;

    block2:
        v8.i256 = add 0.i256 v2;
        return v8;
}
"
#guard accepts [] chainPre chainPost
-- rejected: the output has another immediate
#guard rejects [] loopPre (loopPost.replace "shl 5.i256 0.i256" "shl 5.i256 1.i256")
#guard rejects [] loopPre (loopPost.replace "(0.i256 block1)" "(1.i256 block1)")
-- rejected: the phi's operands differ
#guard rejects [] (headPre "(1.i256 block2)") headPost
-- rejected: a use in another block (the output's substitution reaches it, the check's does not)
#guard rejects [] (loopPre.replace "return v5;" "return v1;") (loopPost.replace "return v5;" "return 0.i256;")
-- rejected: the output keeps the phi
#guard rejects [] loopPre
  (loopPost.replace "v2.i256 = shl 5.i256 0.i256;" "v1.i256 = phi (0.i256 block0);\n        v2.i256 = shl 5.i256 0.i256;")
-- rejected: a phi of a variable
#guard rejects [] (loopPre.replace "v1.i256 = phi (0.i256 block0);" "v1.i256 = phi (v0 block0);")
  (loopPost.replace "shl 5.i256 0.i256" "shl 5.i256 v0" |>.replace "(0.i256 block1)" "(v0 block1)")

/-! ## The step -/

def secOf (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr [] ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (fn : String) : HFunc := (readFn [] fn).2

#guard TrivPhi.secCheckUpdate (secOf [loopPost]) [funcOf loopPre]
#guard TrivPhi.secCheckUpdate (secOf [loopPost]) []
#guard !TrivPhi.secCheckUpdate (secOf [loopPre]) [funcOf loopPost]
def objOf (S : HSection) : H.Object := ⟨S, S⟩
#guard TrivPhi.checkUpdate (objOf (secOf [loopPost])) [funcOf loopPre] [funcOf loopPre]
#guard !TrivPhi.checkUpdate (objOf (secOf [loopPost])) [funcOf (loopPre.replace "return v5;" "return v1;")] []

end Fe.Sonatina.Stage3.Place.TrivPhi.Tests
