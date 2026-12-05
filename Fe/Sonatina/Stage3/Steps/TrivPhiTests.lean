import Fe.Sonatina.Stage3.Steps.TrivPhi
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the trivial phi check (`Stage3/Steps/TrivPhi.lean`, `s3/adcex`)

`TrivPhi.checkFunc` on hand-written pairs in the IR text syntax, the shape of the corpus's `licm` and `sccp`
`cfg_cleanup` steps (`phi (0.i256 block7)` removed, its uses in the block and on the edge out of it replaced by the
immediate), and the step `secCheckUpdate` on sections built from them.  Each accepted pair is accepted by `checkFunc` and
by `whyFunc`; each rejected one is rejected by both.

Accepted: a phi of one operand; a phi of two equal immediates; a phi whose back edge operand is itself; two chained
phis; a use in the phi's block, as the operand of a phi of a successor on the edge out of it, and in another block.

Rejected: another immediate in the output; a phi with operands that differ; a phi the output keeps.

The phis of a VARIABLE (`varPre`: `v1 = phi (v0 block0)`, the preheader the `licm` pass makes; the output reads `v0` where it
read `v1`) are aliased the same way (`AliasGen.AtEnter`: the operand in scope at the block's entry, the operand from every
real predecessor it or aliased to it, the phi itself, or a phi that is aliased to it): accepted, with uses anywhere; a mix with an
immediate phi; chained phis.  Rejected: operands that differ (another variable, another parameter, an immediate), a variable not
in scope at the block's entry, a phi that names only itself, a predecessor listed twice, a use replaced by another variable.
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
-- a use in another block is aliased too
#guard accepts [] (loopPre.replace "return v5;" "return v1;") (loopPost.replace "return v5;" "return 0.i256;")
-- rejected: the output keeps the phi
#guard rejects [] loopPre
  (loopPost.replace "v2.i256 = shl 5.i256 0.i256;" "v1.i256 = phi (0.i256 block0);\n        v2.i256 = shl 5.i256 0.i256;")

/-! ## The phis of a variable -/

/-- `loopPre` with the preheader's phi of the variable `v0`. -/
def varPre : String := loopPre.replace "v1.i256 = phi (0.i256 block0);" "v1.i256 = phi (v0 block0);"

/-- `varPre` with `v1` read as `v0`, and the phi removed. -/
def varPost : String := loopPost.replace "shl 5.i256 0.i256" "shl 5.i256 v0" |>.replace "(0.i256 block1)" "(v0 block1)"

#guard accepts [] varPre varPost
-- the pair is no step
#guard accepts [] varPost varPost
-- a use in another block
#guard accepts [] (varPre.replace "return v5;" "return v1;") (varPost.replace "return v5;" "return v0;")
-- a loop header of the same variable on both edges, and one that takes itself on the back edge
def headVarPre (back : String) : String := headPre back |>.replace "(0.i256 block0)" "(v0 block0)"
def headVarPost : String := headPost.replace "add 0.i256 v0" "add v0 v0"
#guard accepts [] (headVarPre "(v0 block2)") headVarPost
def selfVarPre : String := selfPre.replace "(0.i256 block0)" "(v0 block0)"
def selfVarPost : String := selfPost.replace "add 0.i256 v0" "add v0 v0"
#guard accepts [] selfVarPre selfVarPost
-- two chained phis: the second takes the first on the edge out of its block
def chainVarPre : String := chainPre.replace "(0.i256 block0)" "(v0 block0)"
def chainVarPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = shl 5.i256 v0;
        jump block2;

    block2:
        v8.i256 = add v0 v2;
        return v8;
}
"
#guard accepts [] chainVarPre chainVarPost
-- two phis in one block, one of an immediate and one of a variable (a corpus step's shape), the second read in a block it dominates
def mixPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0);
        v4.i256 = phi (v0 block0);
        v2.i256 = shl 5.i256 v1;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (v1 block1);
        v7.i256 = phi (v8 block2) (v4 block1);
        v5.i256 = add v3 v2;
        v8.i256 = add v7 v5;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v8;
}
"
def mixPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = shl 5.i256 0.i256;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (0.i256 block1);
        v7.i256 = phi (v8 block2) (v0 block1);
        v5.i256 = add v3 v2;
        v8.i256 = add v7 v5;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v8;
}
"
#guard accepts [] mixPre mixPost
-- rejected: the output reads another variable than the phi's
#guard rejects [] varPre (varPost.replace "shl 5.i256 v0" "shl 5.i256 v5")
#guard rejects [] varPre (varPost.replace "shl 5.i256 v0" "shl 5.i256 0.i256")
-- rejected: one use still reads the removed phi
#guard rejects [] varPre (varPost.replace "(v0 block1)" "(v1 block1)")
-- rejected: the phi's operands differ (the back edge brings another variable, the parameter `v0` against `v2`)
#guard rejects [] (headVarPre "(v2 block2)") headVarPost
-- rejected: a variable and an immediate
#guard rejects [] (headVarPre "(0.i256 block2)") headVarPost
-- rejected: the variable is not in scope at the block's entry (`v5` is defined in `block2`, below the phi's block)
#guard rejects [] (varPre.replace "phi (v0 block0)" "phi (v5 block0)") (varPost.replace "shl 5.i256 v0" "shl 5.i256 v5" |>.replace "(v0 block1)" "(v5 block1)")
-- rejected: a phi that names only itself
#guard rejects [] (selfVarPre.replace "(v0 block0)" "(v1 block0)") selfVarPost
-- rejected: the predecessor `block0` listed twice with another variable (`enter` reads the first, the check asks every one)
def twoParams (fn : String) : String := fn.replace "func private %f(v0.i256)" "func private %f(v0.i256, v9.i256)"
#guard rejects [] (twoParams (varPre.replace "phi (v0 block0)" "phi (v0 block0) (v9 block0)")) (twoParams varPost)
#guard rejects [] (twoParams (varPre.replace "phi (v0 block0)" "phi (v9 block0) (v0 block0)")) (twoParams varPost)
-- rejected: the predecessor listed twice with the same variable (the phi is not well formed: `hPre` refuses)
#guard rejects [] (twoParams (varPre.replace "phi (v0 block0)" "phi (v0 block0) (v0 block0)")) (twoParams varPost)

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
