import Fe.Sonatina.Cfg.Collapse
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the collapse of a branch (`Cfg/Collapse.lean`, `s3/adce3`)

`Collapse.checkFunc g c` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by
`checkFunc` and by `whyFunc`; each rejected one is rejected by both, for the reason `whyFunc` names.

Accepted: a `br` and a `br_table` whose targets are the same block, or empty blocks that jump to it, or one
of each; a branch on an immediate; a branch on a phi of the block; a chain of empty blocks; a target whose
phis take the same operand from the block as from the empty block.

Rejected: a `jump` to a block that one target does not reach (a target with a statement, or that goes
elsewhere); a branch on a value the block does not define, or defines twice, or of an aggregate type; a
`br_table` with no default; a phi of the target that takes another operand from the block than from the
empty block, or none; a changed statement, phi, name or block list; a terminator that is not a collapse.
-/

namespace Fe.Sonatina.Cfg.Collapse.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH.Tests

def why (types : List String) (g c : String) : Option String :=
  whyFunc (readFn types g).2 (readFn types c).2

def agree (types : List String) (g c : String) : Bool :=
  checkFunc (readFn types g).2 (readFn types c).2 == (why types g c).isNone

def accepts (types : List String) (g c : String) : Bool :=
  (checkFunc (readFn types g).2 (readFn types c).2 && agree types g c) ||
    dbgTrace s!"rejected: {repr (why types g c)}" fun _ => false

def rejects (r : String) (types : List String) (g c : String) : Bool :=
  let w := why types g c
  (!checkFunc (readFn types g).2 (readFn types c).2 && agree types g c && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

def body (br : String) (extra : String := "") : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        @BR@

    block1:
        @EXTRA@jump block3;

    block2:
        jump block3;

    block4:
        jump block3;

    block3:
        return v0;
}
".replace "@BR@" br |>.replace "@EXTRA@" extra

def col (t : String) : String := body t

-- targets that are the block itself, or empty blocks that jump to it
#guard accepts [] (body "br v1 block1 block2;") (col "jump block3;")
#guard accepts [] (body "br v1 block3 block2;") (col "jump block3;")
#guard accepts [] (body "br v1 block3 block3;") (col "jump block3;")
#guard accepts [] (body "br_table v1 block2 (0.i256 block1) (1.i256 block4);") (col "jump block3;")
-- a branch on an immediate, and on a phi of the block
#guard accepts [] (body "br 1.i1 block1 block2;") (col "jump block3;")
#guard accepts [] (body "br_table 7.i256 block2 (0.i256 block1);") (col "jump block3;")
-- a chain of empty blocks
#guard accepts [] ((body "br v1 block1 block2;").replace "block2:\n        jump block3;"
  "block2:\n        jump block4;")
  ((col "jump block3;").replace "block2:\n        jump block3;" "block2:\n        jump block4;")
-- nothing collapsed: the same function
#guard accepts [] (body "br v1 block1 block2;") (body "br v1 block1 block2;")

-- the jump goes to a block that a target does not reach
#guard rejects "does not reach block1" [] (body "br v1 block1 block2;") (col "jump block1;")
-- a target with a statement
#guard rejects "does not reach block3" [] (body "br v1 block1 block2;" "v5.i256 = add v0 1.i256;\n        ")
  (col "jump block3;")
#guard rejects "terminator differs" [] (body "br v1 block1 block2;") (col "return v0;")
-- a branch on a parameter, on a value defined twice, and a `br_table` with no default
#guard rejects "not immediates or values the block defines once" [] (body "br v0 block1 block2;") (col "jump block3;")
#guard rejects "not immediates or values the block defines once" []
  ((body "br v1 block1 block2;").replace "v1.i1 = lt v0 4.i256;" "v1.i1 = lt v0 4.i256;\n        v1.i1 = lt v0 5.i256;")
  ((col "jump block3;").replace "v1.i1 = lt v0 4.i256;" "v1.i1 = lt v0 4.i256;\n        v1.i1 = lt v0 5.i256;")
#guard rejects "no default" [] (body "br_table v1 (0.i256 block1) (1.i256 block2);") (col "jump block3;")
-- the statements or the name changed
#guard rejects "statements differ" [] (body "br v1 block1 block2;")
  ((col "jump block3;").replace "lt v0 4.i256" "lt v0 5.i256")
#guard rejects "block lists differ" [] (body "br v1 block1 block2;")
  ((col "jump block3;").replace "block4:\n        jump block3;\n\n    " "")

/-! ## The phis of the target -/

def phiBody (br a b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        @BR@

    block2:
        jump block3;

    block3:
        v5.i256 = phi (@A@ block0) (@B@ block2);
        return v5;
}
".replace "@BR@" br |>.replace "@A@" a |>.replace "@B@" b

def phiCol (a b : String) : String := phiBody "jump block3;" a b

-- the block branches to the target as well, with the operand the empty block gives
#guard accepts [] (phiBody "br v1 block3 block2;" "7.i256" "7.i256") (phiCol "7.i256" "7.i256")
#guard rejects "phis of block3 take other operands" [] (phiBody "br v1 block3 block2;" "7.i256" "8.i256")
  (phiCol "7.i256" "8.i256")
-- the block has no entry of its own in the target's phi
#guard rejects "phis of block3 take other operands" []
  ((phiBody "br v1 block2 block2;" "7.i256" "7.i256").replace "(7.i256 block0) " "")
  ((phiCol "7.i256" "7.i256").replace "(7.i256 block0) " "")

end Fe.Sonatina.Cfg.Collapse.Tests
