import Fe.Sonatina.Cfg.PreheaderSplit
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of a created preheader (`Cfg/PreheaderSplit.lean`, `s3/licm`)

`preheaderOk f g` on hand-written pairs in the IR text syntax: `f` is a function with a loop (`block1` the header, `block2` the body
with the back edge, `block3` the exit) whose header has outside predecessors, `g` is `f` with a block `block4` in front of the header
with phis, to which the outside predecessors go.  A text that does not parse, or has no function, is a failed test, and the shapes of
the texts are guarded (the blocks of each text), so no test passes on an empty function.  Each accepted pair is also refused under
mutations of its output.

Accepted: one outside predecessor and a copy phi; two outside predecessors merged into one phi; two phis; a `br` whose two slots both go
to the header; a header phi that also has a back-edge entry (every pair), and a back-edge entry in a second phi; a new block that is
not the one in front of the loop (two loops, one created preheader each).

Refused: a wrong operand in the new block's phi; the new block's phi without an entry for an outside predecessor; the header's phi
still taking an outside entry; the new block with a statement; not ending in `jump header`; ending in a `br`; a fresh id the input
already uses; the same fresh id twice in the new block; a block of the loop (a back edge) routed through the new block; an extra block
that is not a jump to a block of `f`; a statement, a terminator or a back-edge operand of an old block changed; a header phi operand
from the new block that is not one of its phis; other parameters; another entry block.
-/

namespace Fe.Sonatina.Cfg.PreheaderSplit.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The text as a function: a text that does not parse is an error (the checks below are of `Except`, so a refusal does not hold for an
    empty function that a parse failure would give). -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs with
    | [f] => .ok f
    | _ => .error "not one function"
  | .error e => .error e

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def ok (f g : String) : Option Bool :=
  match read f, read g with
  | .ok f, .ok g => some (preheaderOk f g)
  | _, _ => none

def accepts (f g : String) : Bool := ok f g == some true || dbgTrace "expected acceptance (or a text does not parse)" fun _ => false

def refuses (f g : String) : Bool := ok f g == some false || dbgTrace "expected a refusal (or a text does not parse)" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (f g : String) (muts : List (String × String)) : Bool :=
  accepts f g && muts.all fun (a, a') =>
    (has g a || dbgTrace s!"the text has no {repr a}" fun _ => false) &&
      (ok f (g.replace a a') == some false || dbgTrace s!"not refused (or no parse): {repr a} to {repr a'}" fun _ => false)

/-- A function from its blocks. -/
def fn (bs : List String) : String := "func private %f(v0.i256, v1.i1) -> i256 {\n" ++ "\n".intercalate bs ++ "\n}\n"

/-- The loop: the header `block1` with the phis `phis` (one line each, without the back edge's entry added here), the body `block2`
    and the exit `block3`. -/
def hdrB (phis : String) : String :=
  "    block1:\n" ++ phis ++ "        v4.i1 = lt v3 v0;\n        br v4 block2 block3;"

def bodyB : String := "    block2:\n        v9.i256 = add v3 1.i256;\n        v10.i256 = add v5 v3;\n        jump block1;"
def exitB : String := "    block3:\n        return v3;"

/-! ## One outside predecessor, one phi: a copy -/

def p1 (h h5 : String) : String := "        v3.i256 = phi " ++ h ++ ";\n        v5.i256 = phi " ++ h5 ++ ";\n"

/-- The input: `block0` jumps to the header. -/
def fCopy : String := fn ["    block0:\n        jump block1;", hdrB (p1 "(0.i256 block0) (v9 block2)" "(7.i256 block0) (v10 block2)"), bodyB, exitB]

/-- The output: `block4` between `block0` and the header, with a phi for each header phi that has an outside entry. -/
def gCopy : String := fn [
  "    block0:\n        jump block4;",
  "    block4:\n        v20.i256 = phi (0.i256 block0);\n        v21.i256 = phi (7.i256 block0);\n        jump block1;",
  hdrB ("        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n"), bodyB, exitB]

#guard blocks fCopy == some [0, 1, 2, 3]
#guard blocks gCopy == some [0, 4, 1, 2, 3]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone
#guard ok fCopy "func nonsense" == none

#guard acceptsMut fCopy gCopy [
  -- a wrong operand in the new block's phi
  ("v20.i256 = phi (0.i256 block0)", "v20.i256 = phi (1.i256 block0)"),
  ("v21.i256 = phi (7.i256 block0)", "v21.i256 = phi (8.i256 block0)"),
  -- the header's phi reads a name the new block does not define
  ("v3.i256 = phi (v20 block4)", "v3.i256 = phi (v22 block4)"),
  -- the header's phi takes an immediate from the new block
  ("v3.i256 = phi (v20 block4)", "v3.i256 = phi (0.i256 block4)"),
  -- the header's phi still takes the outside entry
  ("v3.i256 = phi (v20 block4) (v9 block2)", "v3.i256 = phi (v20 block4) (0.i256 block0) (v9 block2)"),
  -- the new block's phi has no entry for the outside predecessor
  ("v20.i256 = phi (0.i256 block0)", "v20.i256 = phi (0.i256 block9)"),
  -- the new block has a statement
  ("        jump block1;\n    block1:", "        v22.i256 = add v20 v21;\n        jump block1;\n    block1:"),
  -- it does not end in `jump header`
  ("        jump block1;\n    block1:", "        return v20;\n    block1:"),
  ("        jump block1;\n    block1:", "        br v1 block1 block1;\n    block1:"),
  ("        jump block1;\n    block1:", "        jump block2;\n    block1:"),
  -- a fresh id the input uses (the header's phi reads it consistently), or twice in the new block
  ("v20", "v9"),
  ("v20", "v3"),
  ("v20.i256 = phi (0.i256 block0)", "v4.i256 = phi (0.i256 block0)"),
  ("v21", "v20"),
  -- the back edge's entry of the header's phi
  ("(v9 block2)", "(v3 block2)"),
  -- the type of a header phi
  ("v5.i256 = phi (v21 block4)", "v5.i64 = phi (v21 block4)"),
  -- the back edge's entry of the second phi
  ("(v10 block2)", "(v9 block2)"),
  -- the body of an old block, its terminator
  ("v9.i256 = add v3 1.i256", "v9.i256 = add v3 2.i256"),
  ("return v3", "return v5"),
  -- the outside block goes to the header, not the new block, and the new block is entered by a loop block: `block2`
  ("jump block1;\n    block3", "jump block4;\n    block3"),
  -- an extra block
  ("    block3:", "    block9:\n        return 0.i256;\n    block3:"),
  ("    block3:", "    block9:\n        v30.i256 = phi (0.i256 block0);\n        jump block1;\n    block3:"),
  ("    block3:", "    block9:\n        jump block1;\n    block3:")]

/-! ## Two outside predecessors: a merge -/

def fMerge : String := fn [
  "    block0:\n        br v1 block6 block7;", "    block6:\n        jump block1;", "    block7:\n        jump block1;",
  hdrB (p1 "(1.i256 block6) (2.i256 block7) (v9 block2)" "(7.i256 block6) (7.i256 block7) (v10 block2)"), bodyB, exitB]

def gMerge : String := fn [
  "    block0:\n        br v1 block6 block7;", "    block6:\n        jump block4;", "    block7:\n        jump block4;",
  "    block4:\n        v20.i256 = phi (1.i256 block6) (2.i256 block7);\n        v21.i256 = phi (7.i256 block6) (7.i256 block7);\n        jump block1;",
  hdrB ("        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n"), bodyB, exitB]

#guard blocks fMerge == some [0, 6, 7, 1, 2, 3]
#guard blocks gMerge == some [0, 6, 7, 4, 1, 2, 3]

#guard acceptsMut fMerge gMerge [
  -- a wrong operand, in either entry
  ("v20.i256 = phi (1.i256 block6) (2.i256 block7)", "v20.i256 = phi (1.i256 block6) (3.i256 block7)"),
  ("v20.i256 = phi (1.i256 block6) (2.i256 block7)", "v20.i256 = phi (2.i256 block6) (2.i256 block7)"),
  -- the entries swapped
  ("v20.i256 = phi (1.i256 block6) (2.i256 block7)", "v20.i256 = phi (2.i256 block6) (1.i256 block7)"),
  -- an outside predecessor missing in the new block's phi
  ("v20.i256 = phi (1.i256 block6) (2.i256 block7)", "v20.i256 = phi (1.i256 block6)"),
  ("v20.i256 = phi (1.i256 block6) (2.i256 block7)", "v20.i256 = phi (2.i256 block7)"),
  ("v21.i256 = phi (7.i256 block6) (7.i256 block7)", "v21.i256 = phi (7.i256 block6)"),
  -- an outside predecessor goes to another block
  ("block6:\n        jump block4;", "block6:\n        jump block3;"),
  -- the header's phi keeps an outside entry
  ("v3.i256 = phi (v20 block4) (v9 block2)", "v3.i256 = phi (v20 block4) (1.i256 block6) (v9 block2)"),
  ("v3.i256 = phi (v20 block4) (v9 block2)", "v3.i256 = phi (v20 block4) (2.i256 block7) (v9 block2)"),
  -- a loop block routed through the new block, whose phi has no entry for it
  ("jump block1;\n    block3", "jump block4;\n    block3"),
  -- the header's phi reads the other phi of the new block: the entries do not match
  ("v3.i256 = phi (v20 block4)", "v3.i256 = phi (v21 block4)")]

/-! ## Two phis, two outside predecessors; a `br` with both slots to the header; one outside predecessor that is a `br` -/

def fBr : String := fn [
  "    block0:\n        br v1 block1 block1;", hdrB (p1 "(0.i256 block0) (v9 block2)" "(7.i256 block0) (v10 block2)"), bodyB, exitB]

def gBr : String := fn [
  "    block0:\n        br v1 block4 block4;",
  "    block4:\n        v20.i256 = phi (0.i256 block0);\n        v21.i256 = phi (7.i256 block0);\n        jump block1;",
  hdrB ("        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n"), bodyB, exitB]

#guard blocks fBr == some [0, 1, 2, 3]
#guard blocks gBr == some [0, 4, 1, 2, 3]

#guard acceptsMut fBr gBr [
  -- a slot that is not the input's
  ("br v1 block4 block4", "br v1 block4 block3"),
  ("br v1 block4 block4", "br v1 block4 block2"),
  ("br v1 block4 block4", "br v0 block4 block4"),
  ("v21.i256 = phi (7.i256 block0)", "v21.i256 = phi (v0 block0)")]

/-- The header has two phis with two outside predecessors, one of them a `br`. -/
def fTwo : String := fn [
  "    block0:\n        br v1 block6 block7;", "    block6:\n        jump block1;", "    block7:\n        br v1 block1 block3;",
  hdrB ("        v3.i256 = phi (0.i256 block6) (1.i256 block7) (v9 block2);\n        v5.i256 = phi (v0 block6) (7.i256 block7) (v10 block2);\n"),
  bodyB, exitB]

def gTwo : String := fn [
  "    block0:\n        br v1 block6 block7;", "    block6:\n        jump block4;", "    block7:\n        br v1 block4 block3;",
  "    block4:\n        v20.i256 = phi (0.i256 block6) (1.i256 block7);\n        v21.i256 = phi (v0 block6) (7.i256 block7);\n        jump block1;",
  hdrB ("        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n"),
  bodyB, exitB]

#guard blocks fTwo == some [0, 6, 7, 1, 2, 3]
#guard blocks gTwo == some [0, 6, 7, 4, 1, 2, 3]

#guard acceptsMut fTwo gTwo [
  ("v21.i256 = phi (v0 block6) (7.i256 block7)", "v21.i256 = phi (v0 block6) (8.i256 block7)"),
  ("v21.i256 = phi (v0 block6) (7.i256 block7)", "v21.i256 = phi (v1 block6) (7.i256 block7)"),
  ("v21.i256 = phi (v0 block6) (7.i256 block7)", "v21.i256 = phi (7.i256 block7)"),
  ("v20.i256 = phi (0.i256 block6) (1.i256 block7)", "v20.i256 = phi (0.i256 block6)"),
  ("br v1 block4 block3", "br v1 block4 block1"),
  ("br v1 block4 block3", "br v1 block3 block4"),
  ("v5.i256 = phi (v21 block4)", "v5.i256 = phi (v20 block4)"),
  ("v3.i256 = phi (v20 block4)", "v3.i256 = phi (v20 block4) (0.i256 block6)")]

/-! ## The new block is not always at the header: other shapes -/

/-- Two loops in a row, `block8` the first's exit and the second's outside predecessor; a preheader is created for the second only. -/
def two (g1 : String) : String :=
  fn ["    block0:\n        jump block1;", hdrB "        v3.i256 = phi (0.i256 block0) (v9 block2);\n        v5.i256 = phi (7.i256 block0) (v10 block2);\n",
    bodyB, "    block3:\n        jump block11;", g1]

#guard (read (two "    block11:\n        v13.i256 = phi (v3 block3) (v19 block12);\n        v14.i1 = lt v13 v0;\n        br v14 block12 block13;\n    block12:\n        v19.i256 = add v13 1.i256;\n        jump block11;\n    block13:\n        return v13;")).toOption.isSome

/-- A created preheader for the first loop only, the second keeps its outside entry. -/
def gTwoLoops : String :=
  fn ["    block0:\n        jump block4;", "    block4:\n        v20.i256 = phi (0.i256 block0);\n        v21.i256 = phi (7.i256 block0);\n        jump block1;",
    hdrB "        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n", bodyB,
    "    block3:\n        jump block11;",
    "    block11:\n        v13.i256 = phi (v3 block3) (v19 block12);\n        v14.i1 = lt v13 v0;\n        br v14 block12 block13;\n    block12:\n        v19.i256 = add v13 1.i256;\n        jump block11;\n    block13:\n        return v13;"]

def fTwoLoops : String :=
  fn ["    block0:\n        jump block1;", hdrB "        v3.i256 = phi (0.i256 block0) (v9 block2);\n        v5.i256 = phi (7.i256 block0) (v10 block2);\n", bodyB,
    "    block3:\n        jump block11;",
    "    block11:\n        v13.i256 = phi (v3 block3) (v19 block12);\n        v14.i1 = lt v13 v0;\n        br v14 block12 block13;\n    block12:\n        v19.i256 = add v13 1.i256;\n        jump block11;\n    block13:\n        return v13;"]

#guard blocks fTwoLoops == some [0, 1, 2, 3, 11, 12, 13]
#guard blocks gTwoLoops == some [0, 4, 1, 2, 3, 11, 12, 13]

#guard acceptsMut fTwoLoops gTwoLoops [
  -- the second loop's header phi reads a name of the first's new block
  ("v13.i256 = phi (v3 block3)", "v13.i256 = phi (v20 block3)"),
  ("v20.i256 = phi (0.i256 block0)", "v20.i256 = phi (v3 block0)")]

/-! ## Same pair, nothing created; other things the check refuses -/

-- nothing changed
#guard accepts fCopy fCopy
#guard accepts fMerge fMerge
-- other parameters, another name
#guard refuses fCopy (gCopy.replace "v0.i256, v1.i1" "v0.i256, v1.i256")
#guard refuses fCopy (gCopy.replace "%f(" "%h(")
-- another entry block: the new block first
#guard refuses fCopy (fn ["    block4:\n        v20.i256 = phi (0.i256 block0);\n        v21.i256 = phi (7.i256 block0);\n        jump block1;",
  "    block0:\n        jump block4;", hdrB ("        v3.i256 = phi (v20 block4) (v9 block2);\n        v5.i256 = phi (v21 block4) (v10 block2);\n"), bodyB, exitB])
-- an empty output
#guard refuses fCopy (fn ["    block0:\n        return 0.i256;"])

end Fe.Sonatina.Cfg.PreheaderSplit.Tests
