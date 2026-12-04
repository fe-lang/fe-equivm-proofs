import Fe.Sonatina.Stage3.Steps.LicmP
import Fe.Sonatina.Stage3.Steps.LicmTests

/-!
# Tests of the check of `licm` with created preheaders (`Stage3/Steps/LicmP.lean`, `s3/licm`)

`LicmP.checkFunc structs globals syms f f'` on hand-written pairs in the IR text syntax: `f` is the function before the pass, `f'` after
it.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`, each refused one refused by both, for the reason `whyFunc` names.
A text that does not parse is a failed test, and the shapes of the texts are guarded.  Each accepted pair is also refused under
mutations of its output.

Accepted: the shapes of the corpus: a `gep` hoisted into a preheader the pass created in front of a loop header whose one outside
predecessor also goes elsewhere (a copy phi), and in front of a header with two outside predecessors (a merge phi), the header with a
second phi; two statements hoisted at once.  The pairs `Licm` accepts, which `LicmP` accepts too (a created preheader is the one thing
that differs): a hoist into an existing preheader, a chain, a `sym_addr`, two loops, a hoist from a block of the body, into the
header; the function left as it is.

Refused: a created preheader with a statement the input does not have in the loop; a created preheader and an unrelated change; a created
preheader whose phi does not carry the header's outside entry (a wrong operand, an outside predecessor missing); the header's phi still
taking an outside entry; a created preheader that the moved statement does not dominate, and one whose moved statement reads a name
defined in the loop; an input not in strict SSA form; and the pairs `Licm` refuses, for the same reasons.
-/

namespace Fe.Sonatina.Stage3.Place.LicmP.Tests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.Licm.Tests (readMod read blocks has loopFn gepBody gepPre gepRest chainBody chainPre twoIn twoOut nestFn sibling)

def run (syms : List String) (f f' : String) : Except String (Bool × Option String) := do
  let m ← readMod f
  let f ← read f
  let f' ← read f'
  return (checkFunc m.structs m.globals syms f f', whyFunc m.structs m.globals syms f f')

def accepts (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (f f' : String) (muts : List (String × String)) (syms : List String := []) : Bool :=
  accepts f f' syms && muts.all fun (a, a') =>
    (has f' a || dbgTrace s!"the text has no {repr a}" fun _ => false) &&
      (refuses f (f'.replace a a') syms || dbgTrace s!"not refused: {repr a} to {repr a'}" fun _ => false)

/-- `LicmP` and `Licm` give the same answer on a pair whose output has no new block. -/
def agrees (f f' : String) (syms : List String := []) : Bool :=
  match readMod f, read f, read f' with
  | .ok m, .ok f, .ok f' =>
    LicmP.checkFunc m.structs m.globals syms f f' == Licm.checkFunc m.structs m.globals syms f f' ||
      dbgTrace "LicmP and Licm disagree" fun _ => false
  | _, _, _ => dbgTrace "does not parse" fun _ => false

/-! ## A created preheader -/

/-- A loop whose header `block1` has one outside predecessor, `block0`, which also goes to the exit `block3` (so `block0` is no
    preheader).  `q0` is `block0`'s terminator, `pre` the blocks between it and the header, `hphi` the header phi's entries, `body` the
    statements of the loop body and `res` the operand the counter adds. -/
def crFn (q0 pre hphi body res : String) : String := ((((("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p) -> i256 {
    block0:
        @Q@
@P@
    block1:
        v3.i256 = phi @H@;
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 @R@;
        jump block1;
    block3:
        v8.i256 = phi (0.i256 block0) (v3 block1);
        return v8;
}
".replace "@Q@" q0).replace "@P@" pre).replace "@H@" hphi).replace "@B@" body).replace "@R@" res)

def crIn : String := crFn "br v11 block1 block3;" "" "(0.i256 block0) (v9 block2)" gepBody "v6"

/-- The pass's output: `block4` created, with a phi for the header's, the statements hoisted. -/
def crOut (moved rest : String) : String :=
  crFn "br v11 block4 block3;"
    ("    block4:\n        v20.i256 = phi (0.i256 block0);\n        " ++ moved ++ "\n        jump block1;")
    "(v20 block4) (v9 block2)" rest "v6"

#guard blocks crIn == some [0, 1, 2, 3]
#guard blocks (crOut gepPre gepRest) == some [0, 4, 1, 2, 3]

-- a `gep` hoisted into the created preheader: a copy phi
#guard acceptsMut crIn (crOut gepPre gepRest) [
  -- the moved statement changes, is another id, reads another base
  ("0.i64 2.i64", "0.i64 3.i64"), ("v5.*i256 = gep", "v15.*i256 = gep"), ("gep v0", "gep v12"),
  -- the preheader's phi carries another operand, or the header's phi reads another name
  ("v20.i256 = phi (0.i256 block0)", "v20.i256 = phi (1.i256 block0)"), ("phi (v20 block4)", "phi (v21 block4)"),
  -- the header's phi keeps the outside entry
  ("(v20 block4) (v9 block2)", "(v20 block4) (0.i256 block0) (v9 block2)"),
  -- the outside predecessor goes to the header, not the preheader
  ("br v11 block4 block3", "br v11 block1 block3"), ("br v11 block4 block3", "br v11 block4 block4"),
  -- the preheader does not end in `jump header`
  ("        jump block1;\n    block1:", "        return v20;\n    block1:"),
  -- the statement stays in the loop too
  ("v6.i256 = mload v5 i256;\n        v9", "v5.*i256 = gep v0 0.i64 2.i64;\n        v6.i256 = mload v5 i256;\n        v9")]

-- two statements at once, the second reading the first
#guard acceptsMut (crFn "br v11 block1 block3;" "" "(0.i256 block0) (v9 block2)" chainBody "v6")
  (crFn "br v11 block4 block3;" ("    block4:\n        v20.i256 = phi (0.i256 block0);\n        " ++ chainPre ++ "\n        jump block1;")
    "(v20 block4) (v9 block2)" "v6.i256 = mload v7 i256;" "v6")
  [("gep v5 1.i64", "gep v5 2.i64"), ("v7.*i256 = gep", "v17.*i256 = gep")]

-- a second loop: the same step also has a hoist into an existing preheader (`twoOut` has `block0` and `block3` as preheaders), and
-- nothing is created
#guard agrees twoIn twoOut
#guard accepts twoIn twoOut

/-- Two outside predecessors: a merge phi (`block6` and `block7` jump to the header). -/
def mgFn (q6 q7 pre hphi body : String) : String := (((((("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p) -> i256 {
    block0:
        br v11 block6 block7;
    block6:
        @Q6@
    block7:
        @Q7@
@P@
    block1:
        v3.i256 = phi @H@;
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 v6;
        jump block1;
    block3:
        return v3;
}
".replace "@Q6@" q6).replace "@Q7@" q7).replace "@P@" pre).replace "@H@" hphi).replace "@B@" body))

def mgIn : String := mgFn "jump block1;" "jump block1;" "" "(1.i256 block6) (2.i256 block7) (v9 block2)" gepBody
def mgOut : String := mgFn "jump block4;" "jump block4;"
  "    block4:\n        v20.i256 = phi (1.i256 block6) (2.i256 block7);\n        v5.*i256 = gep v0 0.i64 2.i64;\n        jump block1;"
  "(v20 block4) (v9 block2)" gepRest

#guard blocks mgIn == some [0, 6, 7, 1, 2, 3]
#guard blocks mgOut == some [0, 6, 7, 4, 1, 2, 3]

-- a merge phi: two outside predecessors
#guard acceptsMut mgIn mgOut [
  ("(1.i256 block6) (2.i256 block7);", "(1.i256 block6) (3.i256 block7);"),
  ("(1.i256 block6) (2.i256 block7);", "(1.i256 block6);"),
  ("(1.i256 block6) (2.i256 block7);", "(2.i256 block6) (1.i256 block7);"),
  ("jump block4;\n    block7", "jump block1;\n    block7"),
  ("(v20 block4) (v9 block2)", "(v20 block4) (1.i256 block6) (v9 block2)"),
  ("0.i64 2.i64", "0.i64 3.i64")]

-- the header has a second phi, with two entries from the outside, merged too
def m2In : String := (mgIn.replace "v4.i1 = lt v3 v2;" "v25.i256 = phi (7.i256 block6) (8.i256 block7) (v26 block2);\n        v4.i1 = lt v3 v2;").replace
  "v9.i256 = add v3 v6;" "v9.i256 = add v3 v6;\n        v26.i256 = add v25 v3;"
def m2Out : String := (mgOut.replace "v4.i1 = lt v3 v2;" "v25.i256 = phi (v21 block4) (v26 block2);\n        v4.i1 = lt v3 v2;").replace
  "v9.i256 = add v3 v6;" "v9.i256 = add v3 v6;\n        v26.i256 = add v25 v3;" |>.replace
  "v20.i256 = phi (1.i256 block6) (2.i256 block7);" "v20.i256 = phi (1.i256 block6) (2.i256 block7);\n        v21.i256 = phi (7.i256 block6) (8.i256 block7);"

#guard blocks m2In == some [0, 6, 7, 1, 2, 3]
#guard acceptsMut m2In m2Out [
  ("v21.i256 = phi (7.i256 block6) (8.i256 block7)", "v21.i256 = phi (7.i256 block6) (9.i256 block7)"),
  ("v21.i256 = phi (7.i256 block6) (8.i256 block7)", "v21.i256 = phi (8.i256 block6) (7.i256 block7)"),
  ("v25.i256 = phi (v21 block4)", "v25.i256 = phi (v20 block4)")]

/-! ## Refused -/

-- the preheader has a statement the input does not have in the loop
#guard rejects "the output is not the input" crIn (crOut (gepPre ++ "\n        v30.i256 = add v2 v2;") gepRest)
-- an unrelated change next to the hoist
#guard rejects "the output is not the input" crIn ((crOut gepPre gepRest).replace "add v3 v6" "sub v3 v6")
-- the preheader's phi: a wrong operand, and an outside predecessor missing
#guard rejects "control flow" crIn ((crOut gepPre gepRest).replace "(0.i256 block0);" "(1.i256 block0);")
#guard rejects "control flow" mgIn (mgOut.replace "(1.i256 block6) (2.i256 block7);" "(1.i256 block6);")
-- the header's phi keeps an outside entry
#guard rejects "control flow" mgIn (mgOut.replace "(v20 block4) (v9 block2)" "(v20 block4) (1.i256 block6) (v9 block2)")
-- the second hoisted statement reads the first, which stays in the loop
#guard rejects "strict SSA" (crFn "br v11 block1 block3;" "" "(0.i256 block0) (v9 block2)" chainBody "v6")
  (crFn "br v11 block4 block3;" ("    block4:\n        v20.i256 = phi (0.i256 block0);\n        v7.*i256 = gep v5 1.i64;\n        jump block1;")
    "(v20 block4) (v9 block2)" "v5.*i256 = gep v0 0.i64 2.i64;\n        v6.i256 = mload v7 i256;" "v6")
-- an input that is not in strict SSA form: the exit's phi reads a name that is not defined
#guard rejects "strict SSA" ((crIn).replace "(v3 block1)" "(v33 block1)") ((crOut gepPre gepRest).replace "(v3 block1)" "(v33 block1)")
-- a preheader that is no new block of this function: another entry block
#guard refuses crIn ((crOut gepPre gepRest).replace "%f(" "%h(")

/-! ## The pairs `Licm` accepts and refuses, with an existing preheader -/

#guard accepts (loopFn "" gepBody "v6") (loopFn gepPre gepRest "v6")
#guard agrees (loopFn "" gepBody "v6") (loopFn gepPre gepRest "v6")
#guard accepts (loopFn "" gepBody "v6") (loopFn "" gepBody "v6")
#guard accepts (loopFn "" chainBody "v6") (loopFn chainPre "v6.i256 = mload v7 i256;" "v6")
#guard agrees (loopFn "" chainBody "v6") (loopFn chainPre "v6.i256 = mload v7 i256;" "v6")
#guard accepts (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v5.i256 = sym_addr $a;" "" "v5") ["$a"]
#guard agrees (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v5.i256 = sym_addr $a;" "" "v5") ["$a"]
#guard accepts (nestFn "" gepBody) (nestFn gepPre gepRest)
#guard accepts (sibling "" gepBody) ((sibling "" gepRest).replace "v4.i1 = lt v1 v2;" "v4.i1 = lt v1 v2;
        v5.*i256 = gep v0 0.i64 2.i64;")
-- refused, for the reason `Licm` gives
#guard rejects "strict SSA" (loopFn "" chainBody "v6") (loopFn "v7.*i256 = gep v5 1.i64;" "v5.*i256 = gep v0 0.i64 2.i64;
        v6.i256 = mload v7 i256;" "v6")
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn "v5.*i256 = gep v0 0.i64 3.i64;" gepRest "v6")
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") (loopFn gepPre gepBody "v6")
#guard rejects "the output is not the input" (loopFn "" gepBody "v6") ((loopFn gepPre gepRest "v6").replace "add v3 v6" "sub v3 v6")
#guard rejects "dominate" (sibling "" gepBody) (sibling gepPre gepRest)
#guard rejects "not removable" (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v5.i256 = sym_addr $a;" "" "v5")
#guard agrees (loopFn "" gepBody "v6") (loopFn "v5.*i256 = gep v0 0.i64 3.i64;" gepRest "v6")
#guard agrees (sibling "" gepBody) (sibling gepPre gepRest)

end Fe.Sonatina.Stage3.Place.LicmP.Tests
