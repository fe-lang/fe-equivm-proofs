import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the check of `aggregate_combine` (`Stage3/Steps/AggAlias.lean`, `s3/aggcomb`)

`AggAlias.checkFunc` on hand-written pairs in the IR text syntax, the step `secCheckUpdate` on sections built from them, and the
passes of the aggregate cleanup (`Group.aggregatePasses`, place 20).

Accepted: the extract of a field of a make, the field a value, a parameter or an immediate; the extract of a field of a make that is
itself a field of a make (a chain); a use of the extract in another block, in a terminator and in a phi; a make in a block that
dominates the extract's; the pair a real recorded step is (`credit` of `Case44Bank`: the make and its extract in the entry block, the
use in a block below).

Rejected, each with the reason `whyFunc` names: the uses replaced by another field; a field operand redefined between the make and the
extract (an input that is not strict SSA); a `zero.T` field at the index (H has no operand for it); a use of the extract not
dominated by it; the extract of a phi of aggregates (a make on each edge, the phi splitting of `aggregate_combine`); a make not
dominating the extract; the extract kept; the extract removed and its uses left.
-/

namespace Fe.Sonatina.Stage3.Place.AggAlias.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String := ["type @p = {i256, i256};", "type @q = {@p, i256};", "type @z = {@p, i256};"]

/-- The text reads as a module with a function (`readMod` gives the default, empty function when it does not parse, which would make
    a refusal hold for nothing). -/
def reads (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

#guard !reads "func nonsense"

def why (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc s g f (readFn types post).2

def agree (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  checkFunc s g f (readFn types post).2 == (why pre post).isNone

def accepts (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (reads pre && reads post && checkFunc s g f (readFn types post).2 && agree pre post) ||
    dbgTrace s!"rejected: {repr (why pre post)}" fun _ => false

def rejects (r : String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why pre post
  (reads pre && reads post && !checkFunc s g f (readFn types post).2 && agree pre post && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-! ## One extract -/

def pre1 (make extract : String) : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        @MAKE@
        @EXTRACT@
        v4.i256 = add v3 v3;
        return v4;
}
".replace "@MAKE@" make |>.replace "@EXTRACT@" extract

def post1 (use : String) : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v4.i256 = add @U@ @U@;
        return v4;
}
".replace "@U@" use

def mk : String := "v2.@p = agg.make @p v1 v0;"

-- field 0 is the value `v1`, field 1 the parameter `v0`; the make stays, dead
#guard accepts (pre1 mk "v3.i256 = extract_value v2 0.i256;") (post1 "v1")
#guard accepts (pre1 mk "v3.i256 = extract_value v2 1.i256;") (post1 "v0")
-- the make removed as well (a dead make is removed by the dead-code hop)
#guard accepts (pre1 mk "v3.i256 = extract_value v2 0.i256;")
  ((post1 "v1").replace "        v2.@p = agg.make @p v1 v0;\n" "")
-- the field an immediate
#guard accepts (pre1 "v2.@p = agg.make @p 7.i256 v0;" "v3.i256 = extract_value v2 0.i256;")
  ((post1 "7.i256").replace "agg.make @p v1 v0" "agg.make @p 7.i256 v0")
-- the output is the input: the pair is no step
#guard accepts (post1 "v1") (post1 "v1")

-- the uses go to another field
#guard rejects "named in the output" (pre1 mk "v3.i256 = extract_value v2 0.i256;") (post1 "v0")
#guard rejects "named in the output" (pre1 mk "v3.i256 = extract_value v2 1.i256;") (post1 "v1")
-- a field that is no field of the make
#guard rejects "named in the output" (pre1 mk "v3.i256 = extract_value v2 0.i256;") (post1 "v4")
-- the extract is gone and its uses are not substituted
#guard rejects "named in the output" (pre1 mk "v3.i256 = extract_value v2 0.i256;") (post1 "v3")
-- the uses are substituted and the extract stays
#guard rejects "named in the output" (pre1 mk "v3.i256 = extract_value v2 0.i256;")
  ((post1 "v1").replace "v4.i256 = add v1 v1;" "v3.i256 = extract_value v2 0.i256;\n        v4.i256 = add v1 v1;")
-- the field `v1` is defined again after the make: the input is no strict SSA, and its `v1` is no longer the field
#guard rejects "hPre" (pre1 mk "v1.i256 = add v0 2.i256;\n        v3.i256 = extract_value v2 0.i256;") (post1 "v1")
-- the extract is of a value that is no make: it has no alias
#guard rejects "named in the output" (pre1 "v2.i256 = add v1 v1;" "v3.i256 = extract_value v0 0.i256;")
  (post1 "v1")

/-! ## A `zero.T` field -/

def preZ : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.@z = agg.make @z zero.@p v0;
        v2.@p = extract_value v1 0.i256;
        v3.i256 = extract_value v2 0.i256;
        v4.i256 = extract_value v1 1.i256;
        v5.i256 = add v3 v4;
        return v5;
}
"

def postZ : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.@z = agg.make @z zero.@p v0;
        v2.@p = extract_value v1 0.i256;
        v3.i256 = extract_value v2 0.i256;
        v5.i256 = add v3 v0;
        return v5;
}
"

-- the field at index 1 is an operand and is substituted; the `zero.@p` field has no operand and its extract stays
#guard accepts preZ postZ
-- the extract of the `zero.@p` field replaced by a value
#guard rejects "named in the output" preZ (postZ.replace "        v2.@p = extract_value v1 0.i256;\n" "")
#guard rejects "named in the output" preZ
  ((postZ.replace "        v2.@p = extract_value v1 0.i256;\n        v3.i256 = extract_value v2 0.i256;\n" "").replace "add v3 v0" "add v0 v0")

/-! ## A chain: a field of a make that is a make -/

def preChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v3.@q = agg.make @q v2 v1;
        v4.@p = extract_value v3 0.i256;
        v5.i256 = extract_value v4 1.i256;
        v6.i256 = extract_value v3 1.i256;
        v7.i256 = add v5 v6;
        return v7;
}
"

def postChain : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v3.@q = agg.make @q v2 v1;
        v7.i256 = add v0 v1;
        return v7;
}
"

#guard accepts preChain postChain
-- the inner field of the chain is the other one
#guard rejects "named in the output" preChain (postChain.replace "add v0 v1" "add v1 v1")
-- the outer extract removed, the inner one kept: it reads the make's field (`v2`)
#guard accepts preChain
  (postChain.replace "        v7.i256 = add v0 v1;\n" "        v5.i256 = extract_value v2 1.i256;\n        v7.i256 = add v5 v1;\n")
-- the inner one kept but reading the other make
#guard rejects "named in the output" preChain
  (postChain.replace "        v7.i256 = add v0 v1;\n" "        v5.i256 = extract_value v3 1.i256;\n        v7.i256 = add v5 v1;\n")

/-! ## Blocks, a phi and a terminator -/

def preBlocks : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v3.i256 = extract_value v2 0.i256;
        br v3 block1 block2;

    block1:
        v4.i256 = add v3 v3;
        jump block3;

    block2:
        v5.i256 = add v3 1.i256;
        jump block3;

    block3:
        v6.i256 = phi (v4 block1) (v3 block2);
        v7.i256 = add v6 v3;
        return v7;
}
"

def postBlocks : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        br v1 block1 block2;

    block1:
        v4.i256 = add v1 v1;
        jump block3;

    block2:
        v5.i256 = add v1 1.i256;
        jump block3;

    block3:
        v6.i256 = phi (v4 block1) (v1 block2);
        v7.i256 = add v6 v1;
        return v7;
}
"

#guard accepts preBlocks postBlocks
-- the phi operand left as it was
#guard rejects "differs" preBlocks (postBlocks.replace "(v1 block2)" "(v3 block2)")
-- the terminator's operand left as it was
#guard rejects "named in the output" preBlocks (postBlocks.replace "br v1 block1" "br v3 block1")

/-- The make in the entry block, the extract below it (a make that dominates the extract). -/
def preBelow : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        jump block1;

    block1:
        v3.i256 = extract_value v2 1.i256;
        v4.i256 = add v3 v1;
        return v4;
}
"

def postBelow : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        jump block1;

    block1:
        v4.i256 = add v0 v1;
        return v4;
}
"

#guard accepts preBelow postBelow
#guard rejects "named in the output" preBelow (postBelow.replace "add v0 v1" "add v1 v1")

/-- A use of the extract in a block the extract does not dominate: the input is no strict SSA. -/
def preUndom : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        br v0 block1 block2;

    block1:
        v3.i256 = extract_value v2 0.i256;
        jump block3;

    block2:
        jump block3;

    block3:
        v4.i256 = add v3 v1;
        return v4;
}
"

def postUndom : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v4.i256 = add v1 v1;
        return v4;
}
"

#guard rejects "hPre" preUndom postUndom

/-- The make in one branch only, the extract in the other: the make does not dominate. -/
def preNoDom : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        br v0 block1 block2;

    block1:
        v2.@p = agg.make @p v1 v0;
        jump block3;

    block2:
        v5.@p = agg.make @p v0 v1;
        jump block3;

    block3:
        v6.@p = phi (v2 block1) (v5 block2);
        v3.i256 = extract_value v6 0.i256;
        v4.i256 = add v3 v1;
        return v4;
}
"

-- the extract of a phi of aggregates is not the field of a make (the phi splitting of `aggregate_combine`)
#guard rejects "named in the output" preNoDom
  ((preNoDom.replace "        v3.i256 = extract_value v6 0.i256;\n" "").replace "add v3 v1" "add v1 v1")

/-! ## The step and the passes -/

def secOf (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "main", []⟩
  | .error e => panic! e

def funcOf (fn : String) : HFunc := (readFn types fn).2

#guard secCheckUpdate (secOf [post1 "v1"]) [funcOf (pre1 mk "v3.i256 = extract_value v2 0.i256;")]
#guard secCheckUpdate (secOf [postChain]) [funcOf preChain]
#guard secCheckUpdate (secOf [post1 "v1"]) []
#guard !secCheckUpdate (secOf [post1 "v1"]) [funcOf (pre1 mk "v3.i256 = extract_value v2 1.i256;")]
-- a function the section lacks
#guard !secCheckUpdate (secOf [postChain]) [funcOf (pre1 mk "v3.i256 = extract_value v2 0.i256;")]

-- `aggregate_combine` (the second pass of the aggregate cleanup, place 20) is checked by `AggAlias`; a step of another kind in it is
-- refused with the kind; a step that lists no function is accepted
def obj (S : HSection) : H.Object := ⟨S, S⟩

def pass20 (steps : List Group.Sub) : List Group.Step :=
  (Group.empty Group.aggregatePasses).set 1 (.step ⟨steps, ⟨[], []⟩, ⟨[], []⟩⟩)

def lists (fn : String) : Pre.Changed := ⟨[funcOf fn], [funcOf fn]⟩

#guard Group.check Group.aggregatePasses
  (pass20 [⟨"aggregate_combine", lists (pre1 mk "v3.i256 = extract_value v2 0.i256;"), {}⟩]) (obj (secOf [post1 "v1"]))
#guard !Group.check Group.aggregatePasses
  (pass20 [⟨"aggregate_combine", lists (pre1 mk "v3.i256 = extract_value v2 1.i256;"), {}⟩]) (obj (secOf [post1 "v1"]))
#guard (Group.why Group.aggregatePasses
  (pass20 [⟨"aggregate_combine", lists (pre1 mk "v3.i256 = extract_value v2 1.i256;"), {}⟩]) (obj (secOf [post1 "v1"]))).any
    fun (p, _, r) => p == "aggregate_combine" && has r "aggregate_combine: main: "
#guard !Group.check Group.aggregatePasses
  (pass20 [⟨"sccp_fold", lists (pre1 mk "v3.i256 = extract_value v2 0.i256;"), {}⟩]) (obj (secOf [post1 "v1"]))
#guard Group.check Group.aggregatePasses (pass20 [⟨"aggregate_combine", ⟨[], []⟩, {}⟩]) (obj (secOf [post1 "v1"]))

/-! ## A recorded step -/

/-- `credit` of `Case44Bank` at `-O1`, before `aggregate_combine`: the make and its extract are in the entry block and the extract's
    uses are in the entry block and in a block below it. -/
def preCredit : String := "
func private %credit(v0.i256, v72.i256, v2.i256) {
    block0:
        v73.@layout_0 = agg.make @layout_0 v72;
        v64.*i256 = evm_malloc 64.i256;
        v65.i256 = ptr_to_int v64 i256;
        v25.i256 = extract_value v73 0.i256;
        mstore v65 v25 i256;
        v26.i256 = add v65 32.i256;
        mstore v26 v0 i256;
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
        mstore v69 v25 i256;
        v44.i256 = add v69 32.i256;
        mstore v44 v0 i256;
        v52.i256 = evm_keccak256 v69 64.i256;
        evm_sstore v52 v74;
        return;
}
"

def postCredit : String := "
func private %credit(v0.i256, v72.i256, v2.i256) {
    block0:
        v73.@layout_0 = agg.make @layout_0 v72;
        v64.*i256 = evm_malloc 64.i256;
        v65.i256 = ptr_to_int v64 i256;
        mstore v65 v72 i256;
        v26.i256 = add v65 32.i256;
        mstore v26 v0 i256;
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
        mstore v44 v0 i256;
        v52.i256 = evm_keccak256 v69 64.i256;
        evm_sstore v52 v74;
        return;
}
"

def creditTypes : List String := ["type @layout_0 = {i256};"]

def creditWhy : Option String :=
  let (s, g, f) := readMod creditTypes preCredit
  whyFunc s g f (readFn creditTypes postCredit).2

#guard creditWhy.isNone
#guard (let (s, g, f) := readMod creditTypes preCredit; checkFunc s g f (readFn creditTypes postCredit).2)
-- the use in the block below left as it was
#guard (let (s, g, f) := readMod creditTypes preCredit
  !checkFunc s g f (readFn creditTypes (postCredit.replace "mstore v69 v72 i256" "mstore v69 v25 i256")).2)

/-! ## The kernel -/

/-- The recorded pair above, as terms (`repr` of the functions the reader gives): the kernel decides it. -/
def kCreditPre : HFunc :=
  { name := "credit",
    params := [(0, Fe.Sonatina.Ty.int 256), (72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
    rets := [],
    blocks := [{ id := 0,
                 phis := [],
                 body := [{ dsts := [(73, Fe.Sonatina.Ty.struct "layout_0")],
                            inst := Fe.Sonatina.H.HInst.aggMake
                                      (Fe.Sonatina.Ty.struct "layout_0")
                                      [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 72)] },
                          { dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                          { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 64)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(25, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.extractConst (Fe.Sonatina.Operand.var 73) 0 },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.var 25)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 26)
                                        (Fe.Sonatina.Operand.var 0)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.keccak256)
                                        [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                          { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                          { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 9)
                                        (Fe.Sonatina.Operand.var 2)) },
                          { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.lt)
                                        (Fe.Sonatina.Operand.var 74)
                                        (Fe.Sonatina.Operand.var 9)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
               { id := 2,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.revertWord
                           (Fe.Sonatina.Operand.imm 256 1313373041)
                           (Fe.Sonatina.Operand.imm 256 17) },
               { id := 115,
                 phis := [],
                 body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                          { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 68)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 69)
                                        (Fe.Sonatina.Operand.var 25)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 69)
                                        (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Operand.var 0)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.keccak256)
                                        [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.sstore)
                                        [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

def kCreditPost : HFunc :=
  { name := "credit",
    params := [(0, Fe.Sonatina.Ty.int 256), (72, Fe.Sonatina.Ty.int 256), (2, Fe.Sonatina.Ty.int 256)],
    rets := [],
    blocks := [{ id := 0,
                 phis := [],
                 body := [{ dsts := [(73, Fe.Sonatina.Ty.struct "layout_0")],
                            inst := Fe.Sonatina.H.HInst.aggMake
                                      (Fe.Sonatina.Ty.struct "layout_0")
                                      [Fe.Sonatina.H.AggArg.op (Fe.Sonatina.Operand.var 72)] },
                          { dsts := [(64, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                          { dsts := [(65, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 64)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.var 72)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(26, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 65)
                                        (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 26)
                                        (Fe.Sonatina.Operand.var 0)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(35, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.keccak256)
                                        [Fe.Sonatina.Operand.var 65, Fe.Sonatina.Operand.imm 256 64]) },
                          { dsts := [(9, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm (Fe.Sonatina.EvmOp.sload) [Fe.Sonatina.Operand.var 35]) },
                          { dsts := [(74, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 9)
                                        (Fe.Sonatina.Operand.var 2)) },
                          { dsts := [(75, Fe.Sonatina.Ty.int 1)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cmp
                                        (Fe.Sonatina.CmpOp.lt)
                                        (Fe.Sonatina.Operand.var 74)
                                        (Fe.Sonatina.Operand.var 9)) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.br (Fe.Sonatina.Operand.var 75) 2 115) },
               { id := 2,
                 phis := [],
                 body := [],
                 term := Fe.Sonatina.H.HTerm.revertWord
                           (Fe.Sonatina.Operand.imm 256 1313373041)
                           (Fe.Sonatina.Operand.imm 256 17) },
               { id := 115,
                 phis := [],
                 body := [{ dsts := [(68, Fe.Sonatina.Ty.ptr (Fe.Sonatina.Ty.int 256))],
                            inst := Fe.Sonatina.H.HInst.base (Fe.Sonatina.Inst.malloc (Fe.Sonatina.Operand.imm 256 64)) },
                          { dsts := [(69, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.cast
                                        (Fe.Sonatina.CastOp.ptrToInt)
                                        (Fe.Sonatina.Operand.var 68)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 69)
                                        (Fe.Sonatina.Operand.var 72)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(44, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.bin
                                        (Fe.Sonatina.BinOp.add)
                                        (Fe.Sonatina.Operand.var 69)
                                        (Fe.Sonatina.Operand.imm 256 32)) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.mstore
                                        (Fe.Sonatina.Operand.var 44)
                                        (Fe.Sonatina.Operand.var 0)
                                        (Fe.Sonatina.Ty.int 256)) },
                          { dsts := [(52, Fe.Sonatina.Ty.int 256)],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.keccak256)
                                        [Fe.Sonatina.Operand.var 69, Fe.Sonatina.Operand.imm 256 64]) },
                          { dsts := [],
                            inst := Fe.Sonatina.H.HInst.base
                                      (Fe.Sonatina.Inst.evm
                                        (Fe.Sonatina.EvmOp.sstore)
                                        [Fe.Sonatina.Operand.var 52, Fe.Sonatina.Operand.var 74]) }],
                 term := Fe.Sonatina.H.HTerm.base (Fe.Sonatina.Term.ret []) }] }

example : checkFunc [("layout_0", [.int 256])] [] kCreditPre kCreditPost = true := by decide +kernel

example : checkFunc [("layout_0", [.int 256])] [] kCreditPost kCreditPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.AggAlias.Tests
