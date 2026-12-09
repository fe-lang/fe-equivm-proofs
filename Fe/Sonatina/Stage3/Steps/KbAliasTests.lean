import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the check of `known_bits_simplify` (`Stage3/Steps/KbAlias.lean`, `s3/kb1`)

`KbAlias.checkFunc` on hand-written pairs in the IR text syntax, the step `secCheckUpdate` on sections built from
them, and the passes of the aggregate cleanup (`Group.aggregatePasses`, places 24 and 36).

Accepted: an `or v 0` removed, its uses replaced by `v`; `xor` and the zero first; a chain of identities; a use in another
block, in a terminator and in a phi; an identity of a pointer (`or p 0` keeps its origin: the address of a store);
two functions' worth of identities in one block; masks the claims say are redundant; a comparison or a binary operation of two
immediates removed, its uses replaced by the constant (in a statement, in a branch, through an identity of it); full masks
(`and 1.i1 v` in a branch, `and v -1.i256` of an integer or a pointer); zero sums and differences (`add 0 v`, `add v 0`,
`sub v 0` of an integer or a pointer, as in `copy_dynamic_payload_from_with_input_len`); comparisons the claims decide (`gt 0 x`
of the size of the calldata, which is below `2 ^ 64`; `is_zero` of a value claimed nonzero or zero), removed, their uses replaced
by the constant.

Rejected, each with the reason `whyFunc` names: the uses are replaced by another value; the identity is removed with its uses
left; the uses are replaced and the identity kept; an `or` with a nonzero immediate; an `and` with a mask the claims do not
bound; a statement that is no identity (an `add`); an input that is not strict SSA; a fold replaced by another constant; a
generic division of immediates (stuck in H, so no fold); an `and` with a mask that is not full (`0.i1`, `2 ^ 256 - 2`); the
full mask of another width than the operand's (stuck in H, so not removable); `sub 0 v` (minus `v`) and `add v 1`; a comparison
the claims do not decide (`gt v 0` of the size of the calldata, `gt 1 v` of a parameter), a decided one whose uses are
replaced by the other constant or whose definition stays.

Comparisons decided whatever their operands hold (`cmpDecide`): `op x x`, the unsigned comparisons with zero, `eq`/`ne` of
operands whose known bits along the block conflict, accepted; the other constant, `gt x 0`, `lt 0 x`, `gt 1 x`, `sgt 0 x`, two
values with no known bits, known bits that do not conflict, a value of another block, and a decided comparison that stays,
rejected.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

/-- The text parses to a module with a function: an unparsable text reads as the empty function, and every check of it says the
    same, so a test that compares texts must fail when one does not parse. -/
def parses (types : List String) (fn : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ fn) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

def why (types : List String) (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc false s g [] f (readFn types post).2

def agree (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  checkFunc false s g [] f (readFn types post).2 == (why types pre post).isNone

def accepts (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  parses types pre && parses types post &&
    ((checkFunc false s g [] f (readFn types post).2 && agree types pre post) ||
      dbgTrace s!"rejected: {repr (why types pre post)}" fun _ => false)

def rejects (r : String) (types : List String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why types pre post
  parses types pre && parses types post &&
    ((!checkFunc false s g [] f (readFn types post).2 && agree types pre post && w.any (has · r)) ||
      dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false)

/-! ## One identity -/

def pre1 (stmt : String) : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        @STMT@
        v3.i256 = add v2 v2;
        return v3;
}
".replace "@STMT@" stmt

def post1 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v3.i256 = add v1 v1;
        return v3;
}
"

#guard accepts [] (pre1 "v2.i256 = or v1 0.i256;") post1
#guard accepts [] (pre1 "v2.i256 = or 0.i256 v1;") post1
#guard accepts [] (pre1 "v2.i256 = xor v1 0.i256;") post1
#guard accepts [] (pre1 "v2.i256 = xor 0.i256 v1;") post1
-- the output is the input: the pair is no step
#guard accepts [] post1 post1

-- the uses go to another value
#guard rejects "named in the output" [] (pre1 "v2.i256 = or v1 0.i256;")
  (post1.replace "add v1 v1" "add v0 v0")
-- the identity is gone and its uses are not substituted
#guard rejects "named in the output" [] (pre1 "v2.i256 = or v1 0.i256;") (post1.replace "add v1 v1" "add v2 v2")
-- the uses are substituted and the identity stays
#guard rejects "named in the output" [] (pre1 "v2.i256 = or v1 0.i256;")
  (post1.replace "v3.i256 = add v1 v1;" "v2.i256 = or v1 0.i256;\n        v3.i256 = add v1 v1;")
-- a nonzero immediate is no identity
#guard rejects "named in the output" [] (pre1 "v2.i256 = or v1 1.i256;") post1
-- nor is an `and` with a mask (it needs the claim that `v1` is below the mask)
#guard rejects "redundant mask" [] (pre1 "v2.i256 = and v1 255.i256;") post1
-- an `add` of zero is one on a value that fits (`fitIdOf`)
#guard accepts [] (pre1 "v2.i256 = add v1 0.i256;") post1
-- an input whose operand is not defined
#guard rejects "hPre" [] (pre1 "v2.i256 = or v9 0.i256;") post1

/-! ## Chains, blocks, phis -/

def preChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = or v1 0.i256;
        v3.i256 = xor 0.i256 v2;
        v4.i256 = or v3 0.i256;
        v5.i256 = add v4 v3;
        return v5;
}
"

def postChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v5.i256 = add v1 v1;
        return v5;
}
"

#guard accepts [] preChain postChain
-- only the first of the chain removed: the rest are uses of it
#guard rejects "named in the output" [] preChain (postChain.replace "v5.i256 = add v1 v1;" "v3.i256 = xor 0.i256 v1;\n        v5.i256 = add v3 v1;")

def preBlocks : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = or v1 0.i256;
        br v2 block1 block2;

    block1:
        v3.i256 = add v2 v2;
        jump block3;

    block2:
        v4.i256 = add v2 1.i256;
        jump block3;

    block3:
        v5.i256 = phi (v3 block1) (v2 block2);
        v6.i256 = add v5 v2;
        return v6;
}
"

def postBlocks : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        br v1 block1 block2;

    block1:
        v3.i256 = add v1 v1;
        jump block3;

    block2:
        jump block3;

    block3:
        v5.i256 = phi (v3 block1) (v1 block2);
        v6.i256 = add v5 v1;
        return v6;
}
"

#guard accepts [] preBlocks postBlocks
-- the phi operand left as it was
#guard rejects "differs" [] preBlocks (postBlocks.replace "(v1 block2)" "(v2 block2)")

/-! ## A pointer -/

def prePtr : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = or v1 0.i256;
        mstore v2 7.i256 i256;
        return;
}
"

def postPtr : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 7.i256 i256;
        return;
}
"

#guard accepts [] prePtr postPtr

/-! ## The step and the passes -/

def secOf (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr [] ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "main", []⟩
  | .error e => panic! e

def funcOf (fn : String) : HFunc := (readFn [] fn).2

-- every text below parses (an unparsable one reads as the empty function)
#guard [post1, postChain, preChain, pre1 "v2.i256 = or v1 0.i256;", pre1 "v2.i256 = or v1 1.i256;"].all (parses [])

#guard secCheckUpdate false (secOf [post1]) [] [funcOf (pre1 "v2.i256 = or v1 0.i256;")]
#guard secCheckUpdate false (secOf [postChain]) [] [funcOf preChain]
#guard secCheckUpdate false (secOf [post1]) [] []
#guard !secCheckUpdate false (secOf [post1]) [] [funcOf (pre1 "v2.i256 = or v1 1.i256;")]
-- a function the section lacks
#guard !secCheckUpdate false (secOf [postChain]) [] [funcOf (pre1 "v2.i256 = or v1 0.i256;")]

-- `known_bits_simplify` of the aggregate cleanup (the sixth pass, place 24) is checked by `KbAlias`; the step of another
-- kind in it is refused with the kind; a step that lists no function is accepted
def obj (S : HSection) : H.Object := ⟨S, S⟩

/-- The empty steps of the aggregate cleanup with `steps` at its sixth pass (the pass's other fields as `Group.empty` has them). -/
def pass24 (steps : List Group.Sub) : List Group.Step :=
  let e : List Group.Step := Group.empty Group.aggregatePasses
  e.set 5 (match (e[5]? : Option Group.Step) with
    | some (.step c) => .step { c with steps := steps }
    | _ => .unread "no sixth pass")

def lists (fn : String) : Pre.Changed := ⟨[funcOf fn], [funcOf fn]⟩

#guard Group.check Group.aggregatePasses (pass24 [⟨"known_bits_simplify", lists (pre1 "v2.i256 = or v1 0.i256;"), {}⟩])
  (obj (secOf [post1]))
#guard !Group.check Group.aggregatePasses (pass24 [⟨"known_bits_simplify", lists (pre1 "v2.i256 = and v1 255.i256;"), {}⟩])
  (obj (secOf [post1]))
#guard (Group.why Group.aggregatePasses (pass24 [⟨"known_bits_simplify", lists (pre1 "v2.i256 = and v1 255.i256;"), {}⟩])
  (obj (secOf [post1]))).any fun (p, _, r) => p == "known_bits_simplify" && has r "known_bits_simplify: main: "
#guard !Group.check Group.aggregatePasses (pass24 [⟨"sccp_fold", lists (pre1 "v2.i256 = or v1 0.i256;"), {}⟩])
  (obj (secOf [post1]))
#guard Group.check Group.aggregatePasses (pass24 [⟨"sccp_fold", ⟨[], []⟩, {}⟩]) (obj (secOf [post1]))

/-! ## The kernel -/

/-- The input and the output of `pre1`, as terms: the kernel decides the pair. -/
def kPre : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.bin .add (.var 0) (.imm 256 1))⟩,
        ⟨[(2, .int 256)], .base (.bin .or (.var 1) (.imm 256 0))⟩,
        ⟨[(3, .int 256)], .base (.bin .add (.var 2) (.var 2))⟩], .base (.ret [.var 3])⟩]⟩

def kPost : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.bin .add (.var 0) (.imm 256 1))⟩,
        ⟨[(3, .int 256)], .base (.bin .add (.var 1) (.var 1))⟩], .base (.ret [.var 3])⟩]⟩

example : checkFunc false [] [] [] kPre kPost = true := by decide +kernel

example : checkFunc false [] [] [] kPost kPre = false := by decide +kernel

/-! ## Redundant masks, from the intervals of the values -/

/-- The size of the calldata is below `2 ^ 64` (`CalldataFits`): the mask of its low 64 bits is redundant. -/
def calldataMask : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i256 = and v1 18446744073709551615.i256;
        v3.i256 = add v2 1.i256;
        return v3;
}
"

def calldataMaskPost : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_size;
        v3.i256 = add v1 1.i256;
        return v3;
}
"

#guard accepts [] calldataMask calldataMaskPost
-- the mask is one bit short
#guard rejects "redundant mask" [] (calldataMask.replace "18446744073709551615" "9223372036854775807") calldataMaskPost

/-- The mask of a sum of masked values: the intervals add. -/
def sumMask : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = and v0 255.i256;
        v2.i256 = and v0 65535.i256;
        v3.i256 = add v1 v2;
        v4.i256 = and v3 262143.i256;
        return v4;
}
"

def sumMaskPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = and v0 255.i256;
        v2.i256 = and v0 65535.i256;
        v3.i256 = add v1 v2;
        return v3;
}
"

#guard accepts [] sumMask sumMaskPost
-- a mask below the sum's bound is not redundant
#guard rejects "redundant mask" [] (sumMask.replace "262143" "65535") sumMaskPost

/-- The false edge of a comparison: below 100 is below 255. -/
def edgeMask : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = and v0 65535.i256;
        v2.i1 = lt v1 100.i256;
        br v2 block1 block2;
    block1:
        v3.i256 = and v1 255.i256;
        return v3;
    block2:
        return 0.i256;
}
"

def edgeMaskPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = and v0 65535.i256;
        v2.i1 = lt v1 100.i256;
        br v2 block1 block2;
    block1:
        return v1;
    block2:
        return 0.i256;
}
"

#guard accepts [] edgeMask edgeMaskPost
-- on the other edge nothing is known of `v1` but its mask
#guard rejects "redundant mask" []
  ((edgeMask.replace "br v2 block1 block2" "br v2 block2 block1").replace "return 0.i256" "return v1")
  (edgeMaskPost.replace "br v2 block1 block2" "br v2 block2 block1")

/-- A phi joins the intervals of its operands. -/
def phiMask : String := "
func private %main(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;
    block1:
        v2.i256 = and v0 15.i256;
        jump block3;
    block2:
        v3.i256 = and v0 63.i256;
        jump block3;
    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        v5.i256 = and v4 255.i256;
        return v5;
}
"

def phiMaskPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;
    block1:
        v2.i256 = and v0 15.i256;
        jump block3;
    block2:
        v3.i256 = and v0 63.i256;
        jump block3;
    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        return v4;
}
"

#guard accepts [] phiMask phiMaskPost
#guard rejects "redundant mask" [] (phiMask.replace "255" "31") phiMaskPost

/-! ## Folds of immediates -/

/-- A comparison of two immediates: `known_bits_simplify` replaces the uses of `ne 96 0` by `1.i1`. -/
def preCmp : String := "
func private %main(v0.i256) -> i1 {
    block0:
        v2.i1 = ne 96.i256 0.i256;
        v3.i1 = and v2 v2;
        return v3;
}
"

def postCmp : String := "
func private %main(v0.i256) -> i1 {
    block0:
        v3.i1 = and 1.i1 1.i1;
        return v3;
}
"

#guard accepts [] preCmp postCmp
#guard accepts [] (preCmp.replace "ne 96.i256" "lt 96.i256") (postCmp.replace "1.i1" "0.i1")
-- the other constant
#guard rejects "named in the output" [] preCmp (postCmp.replace "1.i1" "0.i1")

-- a binary operation of two immediates
#guard accepts [] (pre1 "v2.i256 = add 0.i256 3.i256;") (post1.replace "add v1 v1" "add 3.i256 3.i256")
-- the wrong constant
#guard rejects "named in the output" [] (pre1 "v2.i256 = add 0.i256 3.i256;") (post1.replace "add v1 v1" "add 4.i256 4.i256")
-- the wrapped difference, a constant of 2 ^ 256 - 1 written as a negative immediate
#guard accepts [] (pre1 "v2.i256 = sub 0.i256 1.i256;") (post1.replace "add v1 v1" "add -1.i256 -1.i256")
-- a generic division is stuck in H: no fold, and the statement is not removable
#guard rejects "may be stuck" [] (pre1 "v2.i256 = udiv 6.i256 3.i256;") (post1.replace "add v1 v1" "add 2.i256 2.i256")
-- the EVM's division by zero is zero
#guard accepts [] (pre1 "v2.i256 = evm_udiv 6.i256 0.i256;") (post1.replace "add v1 v1" "add 0.i256 0.i256")

/-- A branch on a comparison of immediates: the output branches on the immediate. -/
def preBr : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i1 = ne 96.i256 0.i256;
        br v1 block1 block2;
    block1:
        return v0;
    block2:
        return 0.i256;
}
"

def postBr : String := "
func private %main(v0.i256) -> i256 {
    block0:
        br 1.i1 block1 block2;
    block1:
        return v0;
    block2:
        return 0.i256;
}
"

#guard accepts [] preBr postBr
#guard rejects "the terminator differs" [] preBr (postBr.replace "br 1.i1" "br 0.i1")

/-- A chain of an identity of a fold: both go to the constant. -/
def preFoldChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v2.i256 = sub 5.i256 2.i256;
        v3.i256 = or v2 0.i256;
        v4.i256 = add v3 v2;
        return v4;
}
"

def postFoldChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v4.i256 = add 3.i256 3.i256;
        return v4;
}
"

#guard accepts [] preFoldChain postFoldChain
-- the identity's uses replaced by the fold's value, which the output no longer defines
#guard rejects "named in the output" [] preFoldChain (postFoldChain.replace "add 3.i256 3.i256" "add v2 3.i256")

#guard [preCmp, postCmp, preBr, postBr, preFoldChain, postFoldChain].all (parses [])
#guard secCheckUpdate false (secOf [postFoldChain]) [] [funcOf preFoldChain]
#guard !secCheckUpdate false (secOf [postFoldChain.replace "add 3.i256 3.i256" "add 3.i256 4.i256"]) [] [funcOf preFoldChain]

/-- A fold, as terms: the kernel decides the pair. -/
def kFoldPre : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.bin .add (.imm 256 0) (.imm 256 3))⟩,
        ⟨[(3, .int 256)], .base (.bin .add (.var 1) (.var 1))⟩], .base (.ret [.var 3])⟩]⟩

def kFoldPost : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 256],
    [⟨0, [], [⟨[(3, .int 256)], .base (.bin .add (.imm 256 3) (.imm 256 3))⟩], .base (.ret [.var 3])⟩]⟩

example : checkFunc false [] [] [] kFoldPre kFoldPost = true := by decide +kernel

-- the wrong constant
example : checkFunc false [] [] [] kFoldPre
    ⟨"main", [(0, .int 256)], [.int 256],
      [⟨0, [], [⟨[(3, .int 256)], .base (.bin .add (.imm 256 4) (.imm 256 4))⟩], .base (.ret [.var 3])⟩]⟩ = false := by
  decide +kernel

/-! ## Full masks -/

/-- The second round of `known_bits_simplify` after a fold: the first folds `ne 100 0` to `1.i1` in `and v230 v232`, the second
    removes `and 1.i1 v232`, the identity of `v232` (`1` is the full mask of an `i1`). -/
def preFull : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v232.i1 = lt v0 100.i256;
        v233.i1 = and 1.i1 v232;
        br v233 block1 block2;
    block1:
        return v0;
    block2:
        return 0.i256;
}
"

def postFull : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v232.i1 = lt v0 100.i256;
        br v232 block1 block2;
    block1:
        return v0;
    block2:
        return 0.i256;
}
"

#guard accepts [] preFull postFull
#guard accepts [] (preFull.replace "and 1.i1 v232" "and v232 1.i1") postFull
-- a mask that is not the full mask of its width
#guard rejects "the terminator differs" [] (preFull.replace "and 1.i1 v232" "and v232 0.i1") postFull
-- the full mask of 256 bits (`2 ^ 256 - 1`, written as a negative immediate), on an integer and on a pointer
#guard accepts [] (pre1 "v2.i256 = and v1 -1.i256;") post1
#guard accepts [] (pre1 "v2.i256 = and -1.i256 v1;") post1
#guard accepts [] (prePtr.replace "or v1 0.i256" "and v1 -1.i256") postPtr
-- one less is no mask
#guard rejects "named in the output" [] (pre1 "v2.i256 = and v1 -2.i256;") post1
-- the full mask of 8 bits (`255`, written as a negative immediate) on a value of 256 bits: the widths differ, so the statement
-- may be stuck and stays
#guard rejects "may be stuck" [] (pre1 "v2.i256 = and v1 -1.i8;") post1

#guard [preFull, postFull, pre1 "v2.i256 = and v1 -1.i256;", pre1 "v2.i256 = and v1 -1.i8;"].all (parses [])
#guard secCheckUpdate false (secOf [postFull]) [] [funcOf preFull]

/-- The full mask of an `i1`, as terms: the kernel decides the pair. -/
def kFullPre : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 1],
    [⟨0, [], [⟨[(1, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 100))⟩,
        ⟨[(2, .int 1)], .base (.bin .and (.imm 1 1) (.var 1))⟩], .base (.ret [.var 2])⟩]⟩

def kFullPost : HFunc :=
  ⟨"main", [(0, .int 256)], [.int 1],
    [⟨0, [], [⟨[(1, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 100))⟩], .base (.ret [.var 1])⟩]⟩

example : checkFunc false [] [] [] kFullPre kFullPost = true := by decide +kernel

-- the mask `0` of an `i1` is no full mask
example : checkFunc false [] [] []
    ⟨"main", [(0, .int 256)], [.int 1],
      [⟨0, [], [⟨[(1, .int 1)], .base (.cmp .lt (.var 0) (.imm 256 100))⟩,
          ⟨[(2, .int 1)], .base (.bin .and (.imm 1 0) (.var 1))⟩], .base (.ret [.var 2])⟩]⟩ kFullPost = false := by
  decide +kernel

/-! ## Zero sums and differences -/

/-- A zero offset added to a parameter and read through (`copy_dynamic_payload_from_with_input_len`): `known_bits_simplify`
    removes the sum, and `evm_calldata_load` reads the parameter. -/
def preZero (stmt : String) : String := "
func private %main(v1.i256) -> i256 {
    block0:
        @STMT@
        v22.i256 = evm_calldata_load v21;
        return v22;
}
".replace "@STMT@" stmt

def postZero : String := "
func private %main(v1.i256) -> i256 {
    block0:
        v22.i256 = evm_calldata_load v1;
        return v22;
}
"

#guard accepts [] (preZero "v21.i256 = add 0.i256 v1;") postZero
#guard accepts [] (preZero "v21.i256 = add v1 0.i256;") postZero
#guard accepts [] (preZero "v21.i256 = sub v1 0.i256;") postZero
-- an integer of 256 bits and a zero of 8 bits: the widths differ, so the statement may be stuck and stays
#guard rejects "may be stuck" [] (preZero "v21.i256 = add v1 0.i8;") postZero
-- `sub 0 v1` is minus `v1`
#guard rejects "named in the output" [] (preZero "v21.i256 = sub 0.i256 v1;") postZero
-- the sum of one
#guard rejects "named in the output" [] (preZero "v21.i256 = add v1 1.i256;") postZero
#guard rejects "named in the output" [] (preZero "v21.i256 = sub v1 1.i256;") postZero
-- the uses left unsubstituted
#guard rejects "named in the output" [] (preZero "v21.i256 = add v1 0.i256;") (postZero.replace "calldata_load v1" "calldata_load v21")

/-- The same with the names of `sub v6 0`. -/
def preSub6 : String := "
func private %main(v6.i256) -> i256 {
    block0:
        v28.i256 = sub v6 0.i256;
        v29.i256 = add v28 v28;
        return v29;
}
"

def postSub6 : String := "
func private %main(v6.i256) -> i256 {
    block0:
        v29.i256 = add v6 v6;
        return v29;
}
"

#guard accepts [] preSub6 postSub6

/-- A zero sum of a zero sum, and of a value defined in another block. -/
def preZeroChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = add 0.i256 v1;
        br v2 block1 block2;
    block1:
        v3.i256 = sub v2 0.i256;
        v4.i256 = add v3 v2;
        return v4;
    block2:
        return v2;
}
"

def postZeroChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        br v1 block1 block2;
    block1:
        v4.i256 = add v1 v1;
        return v4;
    block2:
        return v1;
}
"

#guard accepts [] preZeroChain postZeroChain
-- the second of the chain left in the output, as an alias of the first
#guard rejects "named in the output" [] preZeroChain (postZeroChain.replace "add v1 v1" "add v3 v1")

-- the same on a pointer: `add p 0`, `add 0 p` and `sub p 0` keep its origin (the address of a store); `sub 0 p` does not
#guard accepts [] (prePtr.replace "or v1 0.i256" "add v1 0.i256") postPtr
#guard accepts [] (prePtr.replace "or v1 0.i256" "add 0.i256 v1") postPtr
#guard accepts [] (prePtr.replace "or v1 0.i256" "sub v1 0.i256") postPtr
#guard rejects "a store writes memory" [] (prePtr.replace "or v1 0.i256" "sub 0.i256 v1") postPtr
#guard rejects "a store writes memory" [] (prePtr.replace "or v1 0.i256" "add v1 1.i256") postPtr

#guard [postZero, preSub6, postSub6, preZeroChain, postZeroChain, preZero "v21.i256 = add 0.i256 v1;",
  preZero "v21.i256 = sub 0.i256 v1;", preZero "v21.i256 = add v1 0.i8;", preZero "v21.i256 = add v1 1.i256;",
  prePtr.replace "or v1 0.i256" "add v1 0.i256", prePtr.replace "or v1 0.i256" "sub 0.i256 v1"].all (parses [])
#guard secCheckUpdate false (secOf [postZero]) [] [funcOf (preZero "v21.i256 = add 0.i256 v1;")]
#guard !secCheckUpdate false (secOf [postZero]) [] [funcOf (preZero "v21.i256 = sub 0.i256 v1;")]

/-- A zero sum and a zero difference, as terms: the kernel decides the pairs. -/
def kZeroPre (op : BinOp) (zeroFirst : Bool) : HFunc :=
  ⟨"main", [(1, .int 256)], [.int 256],
    [⟨0, [], [⟨[(21, .int 256)], .base (.bin op (if zeroFirst then .imm 256 0 else .var 1) (if zeroFirst then .var 1 else .imm 256 0))⟩,
        ⟨[(22, .int 256)], .base (.evm .calldataLoad [.var 21])⟩], .base (.ret [.var 22])⟩]⟩

def kZeroPost : HFunc :=
  ⟨"main", [(1, .int 256)], [.int 256],
    [⟨0, [], [⟨[(22, .int 256)], .base (.evm .calldataLoad [.var 1])⟩], .base (.ret [.var 22])⟩]⟩

example : checkFunc false [] [] [] (kZeroPre .add true) kZeroPost = true := by decide +kernel

example : checkFunc false [] [] [] (kZeroPre .add false) kZeroPost = true := by decide +kernel

example : checkFunc false [] [] [] (kZeroPre .sub false) kZeroPost = true := by decide +kernel

-- `sub 0 v1` is no identity
example : checkFunc false [] [] [] (kZeroPre .sub true) kZeroPost = false := by decide +kernel

/-! ## Comparisons the claims decide -/

/-- A branch on a comparison of the size of the calldata, which the claims bound by `[0, 2 ^ 64 - 1]` (`CalldataFits`), and of
    immediates or of values with a claim: `cond` makes `v9`. -/
def preDec (cond : String) : String := "
func private %main() -> i256 {
    block0:
        v6.i256 = evm_calldata_size;
        @C@
        br v9 block9 block8;

    block8:
        return 1.i256;

    block9:
        return 0.i256;
}
".replace "@C@" cond

/-- The same without `v9`: `kept` statements stay, and the branch is on the constant `c`. -/
def postDec (kept c : String) : String := "
func private %main() -> i256 {
    block0:
        v6.i256 = evm_calldata_size;
        @K@
        br @B@ block9 block8;

    block8:
        return 1.i256;

    block9:
        return 0.i256;
}
".replace "@K@" kept |>.replace "@B@" c

-- `gt 0 v6` is false for every size (`0` is a point, and `v6` is at least `0`)
#guard accepts [] (preDec "v9.i1 = gt 0.i256 v6;") (postDec "" "0.i1")
-- `lt v6 2 ^ 64` is true: the size of the calldata is below `2 ^ 64`
#guard accepts [] (preDec "v9.i1 = lt v6 18446744073709551616.i256;") (postDec "" "1.i1")
#guard accepts [] (preDec "v9.i1 = le v6 18446744073709551615.i256;") (postDec "" "1.i1")
#guard accepts [] (preDec "v9.i1 = ge v6 0.i256;") (postDec "" "1.i1")
#guard accepts [] (preDec "v9.i1 = lt 18446744073709551616.i256 v6;") (postDec "" "0.i1")
-- `is_zero` of a value the claims say is nonzero (`v6 + 1` is in `[1, 2 ^ 64]`), and of one they say is zero (`v6 & 0`)
#guard accepts [] (preDec "v7.i256 = add v6 1.i256;\n        v9.i1 = is_zero v7;")
  (postDec "v7.i256 = add v6 1.i256;" "0.i1")
#guard accepts [] (preDec "v7.i256 = and v6 0.i256;\n        v9.i1 = is_zero v7;")
  (postDec "v7.i256 = and v6 0.i256;" "1.i1")
-- two values with a claim
#guard accepts [] (preDec "v7.i256 = and v6 255.i256;\n        v8.i256 = add v7 256.i256;\n        v9.i1 = lt v7 v8;")
  (postDec "v7.i256 = and v6 255.i256;\n        v8.i256 = add v7 256.i256;" "1.i1")
-- the uses in a statement
#guard accepts []
  ((preDec "v9.i1 = lt v6 18446744073709551616.i256;").replace "br v9" "v10.i1 = and v9 v9;\n        br v10")
  ((postDec "" "v10").replace "br v10" "v10.i1 = and 1.i1 1.i1;\n        br v10")
-- the step
#guard secCheckUpdate false (secOf [postDec "" "0.i1"]) [] [funcOf (preDec "v9.i1 = gt 0.i256 v6;")]
#guard !secCheckUpdate false (secOf [postDec "" "1.i1"]) [] [funcOf (preDec "v9.i1 = gt 0.i256 v6;")]

-- not decided: `v6` may be anything below `2 ^ 64`
#guard rejects "the terminator differs" [] (preDec "v9.i1 = gt v6 0.i256;") (postDec "" "0.i1")
#guard rejects "the terminator differs" [] (preDec "v9.i1 = gt v6 0.i256;") (postDec "" "1.i1")
-- decided, and the uses replaced by the other constant
#guard rejects "the terminator differs" [] (preDec "v9.i1 = gt 0.i256 v6;") (postDec "" "1.i1")
#guard rejects "the terminator differs" [] (preDec "v9.i1 = lt v6 18446744073709551616.i256;") (postDec "" "0.i1")
-- one less is not decided
#guard rejects "the terminator differs" [] (preDec "v9.i1 = lt v6 18446744073709551615.i256;") (postDec "" "1.i1")
-- the comparison stays and its uses are replaced
#guard rejects "the terminator differs" [] (preDec "v9.i1 = gt 0.i256 v6;")
  ((postDec "" "0.i1").replace "br 0.i1" "v9.i1 = gt 0.i256 v6;\n        br 0.i1")
-- a parameter has no claim (`gt 0 v7` of a parameter is decided whatever `v7` holds: below)
#guard rejects "the terminator differs" []
  ((preDec "v9.i1 = gt 1.i256 v7;").replace "%main()" "%main(v7.i256)")
  ((postDec "" "0.i1").replace "%main()" "%main(v7.i256)")

#guard [preDec "v9.i1 = gt 0.i256 v6;", postDec "" "0.i1", postDec "" "1.i1",
  (preDec "v9.i1 = gt 1.i256 v7;").replace "%main()" "%main(v7.i256)"].all (parses [])

/-- A decided comparison, as terms: the kernel decides the pair. -/
def kDecPre : HFunc :=
  ⟨"main", [], [.int 256],
    [⟨0, [], [⟨[(6, .int 256)], .base (.evm .calldataSize [])⟩, ⟨[(9, .int 1)], .base (.cmp .gt (.imm 256 0) (.var 6))⟩],
        .base (.br (.var 9) 9 8)⟩,
      ⟨8, [], [], .base (.ret [.imm 256 1])⟩, ⟨9, [], [], .base (.ret [.imm 256 0])⟩]⟩

def kDecPost (c : Nat) : HFunc :=
  ⟨"main", [], [.int 256],
    [⟨0, [], [⟨[(6, .int 256)], .base (.evm .calldataSize [])⟩], .base (.br (.imm 1 c) 9 8)⟩,
      ⟨8, [], [], .base (.ret [.imm 256 1])⟩, ⟨9, [], [], .base (.ret [.imm 256 0])⟩]⟩

example : checkFunc false [] [] [] kDecPre (kDecPost 0) = true := by decide +kernel

-- the other constant
example : checkFunc false [] [] [] kDecPre (kDecPost 1) = false := by decide +kernel

/-! ## Comparisons decided whatever the operands hold, or by the known bits (`cmpDecide`) -/

/-- `preDec` with a parameter `v7`, which has no claim and no known bits. -/
def preAny (cond : String) : String := (preDec cond).replace "%main()" "%main(v7.i256)"

def postAny (kept c : String) : String := (postDec kept c).replace "%main()" "%main(v7.i256)"

-- `op x x` (`copied_state_words`): `eq`, `le`, `ge`, `sle`, `sge` true, the others false
#guard accepts [] (preAny "v9.i1 = eq v7 v7;") (postAny "" "1.i1")
#guard accepts [] (preAny "v9.i1 = sge v7 v7;") (postAny "" "1.i1")
#guard accepts [] (preAny "v9.i1 = gt v7 v7;") (postAny "" "0.i1")
#guard accepts [] (preAny "v9.i1 = ne v7 v7;") (postAny "" "0.i1")
-- an unsigned comparison with zero (`abi_decode_input_len_bound`'s `gt 0 x`)
#guard accepts [] (preAny "v9.i1 = gt 0.i256 v7;") (postAny "" "0.i1")
#guard accepts [] (preAny "v9.i1 = lt v7 0.i256;") (postAny "" "0.i1")
#guard accepts [] (preAny "v9.i1 = ge v7 0.i256;") (postAny "" "1.i1")
#guard accepts [] (preAny "v9.i1 = le 0.i256 v7;") (postAny "" "1.i1")
-- `ne x 0` of `x = and 1 255`, whose known bits are exact (`contract_field_explicit_slot`): the fold and the comparison removed
#guard accepts [] (preAny "v8.i256 = and 1.i256 255.i256;\n        v9.i1 = ne v8 0.i256;") (postAny "" "1.i1")
-- known bits of a value: bit 0 of `or v7 1` is one, bit 0 of `and v7 254` is zero
#guard accepts [] (preAny "v8.i256 = or v7 1.i256;\n        v9.i1 = eq v8 0.i256;") (postAny "v8.i256 = or v7 1.i256;" "0.i1")
#guard accepts [] (preAny "v8.i256 = and v7 254.i256;\n        v9.i1 = ne v8 1.i256;")
  (postAny "v8.i256 = and v7 254.i256;" "1.i1")

-- the other constant
#guard rejects "the terminator differs" [] (preAny "v9.i1 = eq v7 v7;") (postAny "" "0.i1")
#guard rejects "the terminator differs" [] (preAny "v9.i1 = gt 0.i256 v7;") (postAny "" "1.i1")
-- not decided: `gt x 0`, `lt 0 x`, `gt 1 x`, a signed comparison with zero, two values with no known bits
#guard rejects "the terminator differs" [] (preAny "v9.i1 = gt v7 0.i256;") (postAny "" "0.i1")
#guard rejects "the terminator differs" [] (preAny "v9.i1 = lt 0.i256 v7;") (postAny "" "0.i1")
#guard rejects "the terminator differs" [] (preAny "v9.i1 = gt 1.i256 v7;") (postAny "" "0.i1")
#guard rejects "the terminator differs" [] (preAny "v9.i1 = sgt 0.i256 v7;") (postAny "" "0.i1")
#guard rejects "the terminator differs" [] (preAny "v8.i256 = add v7 1.i256;\n        v9.i1 = eq v8 v7;")
  (postAny "v8.i256 = add v7 1.i256;" "0.i1")
-- known bits that do not conflict: bit 1 of `or v7 1` is not known
#guard rejects "the terminator differs" [] (preAny "v8.i256 = or v7 1.i256;\n        v9.i1 = eq v8 3.i256;")
  (postAny "v8.i256 = or v7 1.i256;" "0.i1")
-- the known bits are claimed along a block from none at its entry: a value of another block has none
#guard rejects "the terminator differs" []
  (preAny "v8.i256 = or v7 1.i256;\n        jump block5;\n\n    block5:\n        v9.i1 = eq v8 0.i256;")
  (postAny "v8.i256 = or v7 1.i256;\n        jump block5;\n\n    block5:" "0.i1")
-- the comparison stays and its uses are replaced
#guard rejects "the terminator differs" [] (preAny "v9.i1 = eq v7 v7;")
  ((postAny "" "1.i1").replace "br 1.i1" "v9.i1 = eq v7 v7;\n        br 1.i1")

#guard [preAny "v9.i1 = eq v7 v7;", postAny "" "1.i1",
  preAny "v8.i256 = or v7 1.i256;\n        jump block5;\n\n    block5:\n        v9.i1 = eq v8 0.i256;",
  postAny "v8.i256 = or v7 1.i256;\n        jump block5;\n\n    block5:" "0.i1"].all (parses [])
#guard secCheckUpdate false (secOf [postAny "" "1.i1"]) [] [funcOf (preAny "v9.i1 = eq v7 v7;")]
#guard !secCheckUpdate false (secOf [postAny "" "0.i1"]) [] [funcOf (preAny "v9.i1 = eq v7 v7;")]

/-- A comparison of a value with itself, as terms: the kernel decides the pair. -/
def kSelfPre : HFunc :=
  ⟨"main", [(7, .int 256)], [.int 256],
    [⟨0, [], [⟨[(9, .int 1)], .base (.cmp .eq (.var 7) (.var 7))⟩], .base (.br (.var 9) 9 8)⟩,
      ⟨8, [], [], .base (.ret [.imm 256 1])⟩, ⟨9, [], [], .base (.ret [.imm 256 0])⟩]⟩

def kSelfPost (c : Nat) : HFunc :=
  ⟨"main", [(7, .int 256)], [.int 256],
    [⟨0, [], [], .base (.br (.imm 1 c) 9 8)⟩,
      ⟨8, [], [], .base (.ret [.imm 256 1])⟩, ⟨9, [], [], .base (.ret [.imm 256 0])⟩]⟩

example : checkFunc false [] [] [] kSelfPre (kSelfPost 1) = true := by decide +kernel

-- the other constant
example : checkFunc false [] [] [] kSelfPre (kSelfPost 0) = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.KbAlias.Tests
