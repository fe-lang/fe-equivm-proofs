import Fe.Sonatina.Cfg.BrConst
import Fe.Sonatina.H.Parse

/-!
# Tests of the fold of a branch on an immediate (`Cfg/BrConst.lean`, `s3/prune`)

`BrConst.checkFunc g c` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by
`checkFunc` and by `whyFunc`; each rejected one is rejected by both, for the reason `whyFunc` names.  A text
that does not parse, or has no function, is a failed test (`read` is an `Except`, never a default function
that two empty texts would share), and the texts' shapes are guarded, so no test passes on a pair of
empty functions.

Accepted: `br 1.i1 b1 b2` made `jump b1`; `br 0.i1 b1 b2` made `jump b2`; the same on `5.i8` (any nonzero
value takes the first target); both targets equal; one of two branches folded; a target with a phi; a
function left as it is.

Rejected: the jump to the target the branch does not take (at `1`, `0` and `5`); a `br` on a variable made
a `jump`; a `br_table` on an immediate made a `jump`; a `br` kept with its targets swapped; a `jump`
retargeted; one folded branch right and another wrong; a changed statement, phi, name, parameter list,
block id or block list.
-/

namespace Fe.Sonatina.Cfg.BrConst.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

/-- The terminators of a function's blocks. -/
def terms (fn : String) : Option (List HTerm) :=
  (read fn).toOption.map fun f => f.blocks.map (·.term)

/-- `checkFunc` and `whyFunc` on the two texts. -/
def run (g c : String) : Except String (Bool × Option String) := do
  let g ← read g
  let c ← read c
  return (checkFunc g c, whyFunc g c)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The pair is accepted by the check and by the diagnostic. -/
def accepts (g c : String) : Bool :=
  match run g c with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

/-- The pair is rejected by the check and by the diagnostic, for a reason that contains `r`. -/
def rejects (r : String) (g c : String) : Bool :=
  match run g c with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- A function whose first block ends in `t`, with the two blocks it can go to. -/
def body (t : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        @T@

    block1:
        v2.i256 = add v0 1.i256;
        return v2;

    block2:
        return v0;
}
".replace "@T@" t

/-- The terminators of `body`, as the parser reads them. -/
def ret1 : HTerm := .base (.ret [.var 2])
def ret2 : HTerm := .base (.ret [.var 0])

/-! ## The texts are what they say -/

#guard terms (body "br 1.i1 block1 block2;") == some [.base (.br (.imm 1 1) 1 2), ret1, ret2]
#guard terms (body "br 5.i8 block1 block2;") == some [.base (.br (.imm 8 5) 1 2), ret1, ret2]
#guard terms (body "jump block2;") == some [.base (.jump 2), ret1, ret2]
#guard terms (body "br v1 block1 block2;") == some [.base (.br (.var 1) 1 2), ret1, ret2]

/-! ## A branch on an immediate made a jump -/

#guard accepts (body "br 1.i1 block1 block2;") (body "jump block1;")
#guard accepts (body "br 0.i1 block1 block2;") (body "jump block2;")
#guard accepts (body "br 5.i8 block1 block2;") (body "jump block1;")
#guard accepts (body "br 0.i8 block1 block2;") (body "jump block2;")
#guard accepts (body "br 1.i1 block2 block1;") (body "jump block2;")
#guard accepts (body "br 1.i1 block1 block1;") (body "jump block1;")
#guard accepts (body "br 0.i256 block2 block1;") (body "jump block1;")
-- nothing folded
#guard accepts (body "br 1.i1 block1 block2;") (body "br 1.i1 block1 block2;")
#guard accepts (body "br v1 block1 block2;") (body "br v1 block1 block2;")
#guard accepts (body "jump block2;") (body "jump block2;")

-- the wrong target, a branch on a variable, and a terminator that is not a fold of the input's
#guard rejects "not to the target the branch takes" (body "br 1.i1 block1 block2;") (body "jump block2;")
#guard rejects "not to the target the branch takes" (body "br 0.i1 block1 block2;") (body "jump block1;")
#guard rejects "not to the target the branch takes" (body "br 5.i8 block1 block2;") (body "jump block2;")
#guard rejects "not to the target the branch takes" (body "br 1.i1 block1 block2;") (body "jump block0;")
#guard rejects "condition is not an immediate" (body "br v1 block1 block2;") (body "jump block1;")
#guard rejects "condition is not an immediate" (body "br v1 block1 block2;") (body "jump block2;")
#guard rejects "terminator differs" (body "br 1.i1 block1 block2;") (body "br 1.i1 block2 block1;")
#guard rejects "terminator differs" (body "br 1.i1 block1 block2;") (body "return v0;")
#guard rejects "terminator differs" (body "br_table 1.i256 block2 (1.i256 block1);") (body "jump block1;")
#guard rejects "terminator differs" (body "jump block1;") (body "jump block2;")
#guard rejects "terminator differs" (body "jump block1;") (body "br 1.i1 block1 block2;")

/-! ## Nothing else changes -/

#guard rejects "statements differ" (body "br 1.i1 block1 block2;")
  ((body "jump block1;").replace "lt v0 4.i256" "lt v0 5.i256")
#guard rejects "statements differ" (body "br 1.i1 block1 block2;")
  ((body "jump block1;").replace "return v2;" "v3.i256 = add v2 1.i256;\n        return v2;")
#guard rejects "name differs" (body "br 1.i1 block1 block2;") ((body "jump block1;").replace "%f" "%g")
#guard rejects "parameters differ" (body "br 1.i1 block1 block2;")
  ((body "jump block1;").replace "(v0.i256)" "(v0.i128)")
#guard rejects "ids differ" (body "br 1.i1 block1 block2;")
  ((body "jump block1;").replace "block2:" "block7:")
#guard rejects "block lists differ in length" (body "br 1.i1 block1 block2;")
  ((body "jump block1;").replace "    block2:\n        return v0;\n" "")

/-! ## Two branches, and a target with a phi -/

/-- Two branches on immediates, in blocks 0 and 1. -/
def two (t0 t1 : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        @T0@

    block1:
        @T1@

    block2:
        return v0;

    block3:
        v3.i256 = add v0 2.i256;
        return v3;
}
".replace "@T0@" t0 |>.replace "@T1@" t1

#guard accepts (two "br 1.i1 block1 block2;" "br 0.i1 block2 block3;")
  (two "jump block1;" "jump block3;")
#guard accepts (two "br 1.i1 block1 block2;" "br 0.i1 block2 block3;")
  (two "jump block1;" "br 0.i1 block2 block3;")
#guard accepts (two "br 1.i1 block1 block2;" "br 0.i1 block2 block3;")
  (two "br 1.i1 block1 block2;" "jump block3;")
-- one branch right, the other wrong
#guard rejects "block 1: the jump is not to the target"
  (two "br 1.i1 block1 block2;" "br 0.i1 block2 block3;") (two "jump block1;" "jump block2;")
#guard rejects "block 0: the jump is not to the target"
  (two "br 1.i1 block1 block2;" "br 0.i1 block2 block3;") (two "jump block2;" "jump block3;")

/-- The first block's branch goes to a block with a phi. -/
def phis (t a b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = lt v0 4.i256;
        @T@

    block1:
        v2.i256 = phi (@A@ block0) (@B@ block2);
        return v2;

    block2:
        jump block1;
}
".replace "@T@" t |>.replace "@A@" a |>.replace "@B@" b

#guard accepts (phis "br 1.i1 block1 block2;" "7.i256" "8.i256") (phis "jump block1;" "7.i256" "8.i256")
#guard accepts (phis "br 0.i1 block1 block2;" "7.i256" "8.i256") (phis "jump block2;" "7.i256" "8.i256")
-- the fold is of the branch alone: the target's phi is not rewritten
#guard rejects "phis differ" (phis "br 1.i1 block1 block2;" "7.i256" "8.i256")
  (phis "jump block1;" "7.i256" "9.i256")
#guard rejects "phis differ" (phis "br 1.i1 block1 block2;" "7.i256" "8.i256")
  (phis "jump block1;" "6.i256" "8.i256")
#guard rejects "phis differ" (phis "br 1.i1 block1 block2;" "7.i256" "8.i256")
  ((phis "jump block1;" "7.i256" "8.i256").replace " (8.i256 block2)" "")
#guard rejects "not to the target the branch takes" (phis "br 1.i1 block1 block2;" "7.i256" "8.i256")
  (phis "jump block2;" "7.i256" "8.i256")

end Fe.Sonatina.Cfg.BrConst.Tests
