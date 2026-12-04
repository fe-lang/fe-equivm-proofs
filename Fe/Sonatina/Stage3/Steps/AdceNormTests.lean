import Fe.Sonatina.Stage3.Steps.AdceNorm
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the check of `evm_legalize_adce` (`Cfg/AdceNorm.lean`, `Stage3/Steps/AdceNorm.lean`, `s3/adce3`)

`AdceNorm.checkFunc` on hand-written pairs in the IR text syntax and on pairs of corpus v18, and the step
`secCheckUpdate` on sections built from them.  Each accepted pair is accepted by `checkFunc` and by
`whyFunc`; each rejected one is rejected by both, for the reason `whyFunc` names.

Accepted: the dispatcher of a contract with no selectors (corpus: `contract_runtime_root_Identity`: a dead
`evm_calldata_size`, `lt` and `br` whose arms lead through a dead `br_table` to one block; two rounds); a
`br_table` whose targets are empty blocks that jump to one block; a chain of empty blocks; a dead diamond
with a dead statement in each arm; a branch on an immediate; the same with a dead `alloca` or `evm_malloc`
in a kept block;
a pair `AdceH` and `AdceVia` accept.

Rejected: a `jump` to a block that one target does not reach; a branch on a value another block defines;
an arm with a call; targets that reach a block whose phis take other operands from the arms; a statement
that is not dead; an output with an extra block.
-/

namespace Fe.Sonatina.Stage3.Place.AdceNorm.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def why (types : List String) (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc s g f (readFn types post).2

def agree (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  Cfg.AdceNorm.checkFunc s g f (readFn types post).2 == (why types pre post).isNone

def accepts (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (Cfg.AdceNorm.checkFunc s g f (readFn types post).2 && agree types pre post) ||
    dbgTrace s!"rejected: {repr (why types pre post)}" fun _ => false

def rejects (r : String) (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why types pre post
  (!Cfg.AdceNorm.checkFunc s g f (readFn types post).2 && agree types pre post && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-! ## The corpus: a dispatcher with no selectors -/

def identityPre : String := "
func private %contract_runtime_root_Identity() {
    block0:
        jump block1;

    block1:
        v1.i256 = evm_calldata_size;
        v2.i1 = lt v1 4.i256;
        br v2 block3 block2;

    block2:
        v4.i256 = evm_calldata_load 0.i256;
        v6.i256 = shr 224.i256 v4;
        v8.i256 = or v6 0.i256;
        br_table v8 block3;

    block3:
        call %contract_recv_abi_Identity_fallback;
        unreachable;
}
"

def identityPost : String := "
func private %contract_runtime_root_Identity() {
    block0:
        jump block3;

    block3:
        call %contract_recv_abi_Identity_fallback;
        unreachable;
}
"

#guard accepts [] identityPre identityPost
-- the same pair, with the arms the other way round
#guard accepts [] (identityPre.replace "br v2 block3 block2" "br v2 block2 block3") identityPost

/-! ## One round -/

def pre1 (br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        @BR@
    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return v0;
}
".replace "@BR@" br

def post1 : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block3;

    block3:
        return v0;
}
"

-- a `br_table` whose targets are empty blocks that jump to one block
#guard accepts [] (pre1 "br_table v1 block2 (0.i256 block1);") post1
#guard accepts [] (pre1 "br_table v1 block2 (0.i256 block1) (1.i256 block2) (2.i256 block1);") post1
-- a `br` on a value the block defines
#guard accepts [] (pre1 "br v1 block1 block2;") post1
-- a branch on an immediate
#guard accepts [] (pre1 "br 1.i1 block1 block2;") post1
#guard accepts [] (pre1 "br_table 3.i256 block2 (0.i256 block1);") post1
-- a branch whose arms are the same block
#guard accepts [] (pre1 "br v1 block3 block3;") post1

/-! ## A chain of empty blocks, and a dead diamond -/

def pre2 : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block4;

    block3:
        jump block5;

    block4:
        jump block5;

    block5:
        return v0;
}
"

#guard accepts [] pre2 (post1.replace "block3" "block5")

def diamondPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        br v1 block1 block2;

    block1:
        v3.i256 = add v0 1.i256;
        jump block3;

    block2:
        v4.i256 = mul v0 2.i256;
        jump block3;

    block3:
        return v0;
}
"

#guard accepts [] diamondPre post1
-- a diamond whose arm statement a phi of the join takes: it is live
#guard rejects "do not end at one block" []
  (diamondPre.replace "return v0;" "v6.i256 = phi (v3 block1) (v4 block2);\n        return v6;") post1

/-! ## Chains of different lengths, and a pair the old checks accept -/

def pre3 : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        br v1 block1 block4;

    block1:
        jump block2;

    block2:
        jump block3;

    block3:
        jump block6;

    block4:
        jump block5;

    block5:
        jump block6;

    block6:
        return v0;
}
"

#guard accepts [] pre3 (post1.replace "block3" "block6")

def viaPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.@layout_1 = agg.make @layout_1 v0;
        jump block1;

    block1:
        jump block2;

    block2:
        return v0;
}
"

#guard accepts l1 viaPre (post1.replace "block3" "block2")
-- the output keeps the dead statement: a refinement too
#guard accepts l1 viaPre
  ((post1.replace "block3" "block2").replace "jump block2;" "v1.@layout_1 = agg.make @layout_1 v0;\n        jump block2;")
-- the output returns another value
#guard rejects "terminator differs" l1 viaPre ((post1.replace "block3" "block2").replace "return v0;" "return 0.i256;")

/-! ## What stays refused -/

-- a `jump` to one target of a branch whose other target does not reach it
#guard rejects "do not end at one block" [] ((pre1 "br v1 block1 block4;").replace "block3:\n        return v0;"
  "block3:\n        return v0;\n\n    block4:\n        unreachable;") post1
-- a branch on a parameter: its definedness is not looked at
#guard rejects "not immediates or values the block defines" [] (pre1 "br v0 block1 block2;") post1
-- a `br_table` with no default is not a branch to one block
#guard rejects "do not end at one block" [] (pre1 "br_table v1 (0.i256 block1) (1.i256 block2);") post1
-- an arm with a call
#guard rejects "do not end at one block" [] ((pre1 "br v1 block1 block2;").replace "block1:\n        jump block3;"
  "block1:\n        call %g;\n        jump block3;") post1

/-! ## Phis at the target -/

def phiPre (a b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v5.i256 = phi (@A@ block1) (@B@ block2);
        return v5;
}
".replace "@A@" a |>.replace "@B@" b

def phiPost (a : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block3;

    block3:
        v5.i256 = phi (@A@ block0);
        return v5;
}
".replace "@A@" a

-- the phi takes the same operand from both arms and the block has no edge of its own to the join: the
-- collapse would have to add an entry to the join's phi (the pass does not: `safe_no_phi` or `safe_succ`)
#guard rejects "take other operands" [] (phiPre "7.i256" "7.i256") (phiPost "7.i256")
#guard rejects "take other operands" [] (phiPre "7.i256" "8.i256") (phiPost "7.i256")

-- the block branches to the join as well (`safe_succ`): its entry is the arm's
def phiSuccPre (a b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        br v1 block3 block2;

    block2:
        jump block3;

    block3:
        v5.i256 = phi (@A@ block0) (@B@ block2);
        return v5;
}
".replace "@A@" a |>.replace "@B@" b

#guard accepts [] (phiSuccPre "7.i256" "7.i256") (phiPost "7.i256")
#guard rejects "take other operands" [] (phiSuccPre "7.i256" "8.i256") (phiPost "7.i256")

/-! ## Dead allocas -/

def allocPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v9.*i256 = alloca i256;
        v1.i1 = lt v0 4.i256;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return v0;
}
"

def allocPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block3;

    block3:
        return v0;
}
"

#guard accepts [] allocPre allocPost
-- a removed block with an alloca is refused (the injection hop is the last)
#guard rejects "do not end at one block" [] (allocPre.replace "block1:\n        jump block3;" "block1:\n        v8.*i256 = alloca i256;\n        jump block3;") allocPost

-- a dead `evm_malloc` in a kept block, as an alloca is (corpus `-O1`: the `load_store` step at place 65 and
-- the dead `ptr_to_int` before it)
def mallocPre : String := allocPre.replace "v9.*i256 = alloca i256;"
  "v9.*i256 = evm_malloc 32.i256;\n        v8.i256 = ptr_to_int v9 i256;"
#guard accepts [] mallocPre allocPost
#guard accepts [] (allocPre.replace "v9.*i256 = alloca i256;" "v9.*i256 = evm_malloc 32.i256;") allocPost
-- a removed block with an `evm_malloc` is refused as one with an alloca
#guard rejects "do not end at one block" []
  (allocPre.replace "block1:\n        jump block3;" "block1:\n        v8.*i256 = evm_malloc 32.i256;\n        jump block3;") allocPost
-- an `evm_malloc` of a variable size, or one whose result a kept statement uses, is refused
#guard rejects "allocas: " [] (allocPre.replace "v9.*i256 = alloca i256;" "v9.*i256 = evm_malloc v0;") allocPost
#guard !(let (s, g, f) := readMod [] (allocPre.replace "v9.*i256 = alloca i256;" "v9.*i256 = evm_malloc 32.i256;")
  Cfg.AdceNorm.checkFunc s g f (readFn [] (allocPost.replace "return v0;" "mstore v9 v0 i256;\n        return v0;")).2)

/-! ## The step -/

def secOf (types : List String) (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "f", []⟩
  | .error e => panic! e

def funcOf (types : List String) (fn : String) : HFunc := (readFn types fn).2

#guard AdceNorm.secCheckUpdate (secOf [] [post1]) [funcOf [] (pre1 "br v1 block1 block2;")]
#guard AdceNorm.secCheckUpdate (secOf [] [allocPost]) [funcOf [] allocPre]
#guard AdceNorm.secCheckUpdate (secOf [] [allocPost]) [funcOf [] mallocPre]
#guard AdceNorm.secCheckUpdate (secOf [] [post1]) []
#guard !AdceNorm.secCheckUpdate (secOf [] [post1]) [funcOf [] (pre1 "br v0 block1 block2;")]
#guard !AdceNorm.secCheckUpdate (secOf [] [identityPost]) [funcOf [] (pre1 "br v1 block1 block2;")]

/-- A function with a collapsible `br_table`, and its output, as terms: the kernel decides the pair and
    the section. -/
def kPre : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.bin .add (.var 0) (.imm 256 1))⟩],
        .base (.brTable (.var 1) (some 2) [(.imm 256 0, 1)])⟩,
     ⟨1, [], [], .base (.jump 3)⟩, ⟨2, [], [], .base (.jump 3)⟩,
     ⟨3, [], [], .base (.ret [.var 0])⟩]⟩

def kPost : HFunc :=
  ⟨"f", [(0, .int 256)], [.int 256],
    [⟨0, [], [], .base (.jump 3)⟩, ⟨3, [], [], .base (.ret [.var 0])⟩]⟩

example : Cfg.AdceNorm.checkFunc [] [] kPre kPost = true := by decide +kernel

example : Cfg.AdceNorm.checkFunc [] [] kPost kPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.AdceNorm.Tests
