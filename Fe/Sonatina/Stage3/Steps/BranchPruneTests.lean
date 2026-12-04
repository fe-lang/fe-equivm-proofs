import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of the branches the compiler decided (`Stage3/Steps/BranchPrune.lean`, `s3/prune`)

`BranchPrune.checkFunc f f'` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by `checkFunc` and by
`whyFunc`, each rejected one rejected by both, for the reason `whyFunc` names.  A text that does not parse, or has no function, is a
failed test (`read` is an `Except`), and the shapes of the texts are guarded, so no test passes on two empty functions.

Accepted: a condition that is a value against itself (`ne x x`); `is_zero 0`; a constant through a chain (`shr 251 1` then `is_zero`);
the condition true and false; a branch that is already on an immediate; the dead block removed with its own successors; a phi that
keeps its live entry; a phi folded to its one operand, an immediate, a value, and a chain of two; one of two decided branches; the same condition decided twice the same
way; nothing changed.

Rejected: the jump to the target the condition does not take; a condition that is not a constant (`lt x 5`); a condition that is a
parameter; a condition decided both ways; a block removed that is still reached; a block that stays although unreachable is not a
failure of the check (it is not asked); a phi folded to the wrong operand, folded where two entries stay, kept and folded; a changed statement; a changed phi operand on an edge that stays; an input
that is not strict SSA.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def terms (fn : String) : Option (List HTerm) := (read fn).toOption.map fun f => f.blocks.map (·.term)

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc [] [] f f', whyFunc [] [] f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

/-- The pair is refused, for whatever reason. -/
def refuses (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- A function with a condition made by `def` (a statement `v1 = ...`), its branch, and the two blocks it can go to. -/
def input (cond br : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @C@
        @B@

    block1:
        v2.i256 = add v0 1.i256;
        return v2;

    block2:
        return v0;
}
".replace "@C@" cond |>.replace "@B@" br

/-- The same with the branch made the jump to `t` and the other block removed. -/
def pruned (cond : String) (t : String) (keep : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @C@
        jump @T@;

    @K@
}
".replace "@C@" cond |>.replace "@T@" t |>.replace "@K@" keep

def b1 : String := "block1:
        v2.i256 = add v0 1.i256;
        return v2;"

def b2 : String := "block2:
        return v0;"

def selfNe : String := "v1.i1 = ne v0 v0;"
def selfEq : String := "v1.i1 = eq v0 v0;"
def zeroImm : String := "v1.i1 = is_zero 0.i256;"
def chain : String := "v3.i256 = shr 251.i256 1.i256;
        v1.i1 = is_zero v3;"
def notConst : String := "v1.i1 = lt v0 5.i256;"

/-! ## The texts are what they say -/

#guard blocks (input selfNe "br v1 block1 block2;") == some [0, 1, 2]
#guard blocks (pruned selfNe "block2" b2) == some [0, 2]
#guard terms (input selfNe "br v1 block1 block2;") == some [.base (.br (.var 1) 1 2), .base (.ret [.var 2]), .base (.ret [.var 0])]
#guard terms (pruned selfNe "block2" b2) == some [.base (.jump 2), .base (.ret [.var 0])]

/-! ## Constants decide a branch -/

-- a value against itself: `ne` is false, `eq` is true
#guard accepts (input selfNe "br v1 block1 block2;") (pruned selfNe "block2" b2)
#guard accepts (input selfEq "br v1 block1 block2;") (pruned selfEq "block1" b1)
-- `is_zero` of an immediate, and the targets in the other order
#guard accepts (input zeroImm "br v1 block1 block2;") (pruned zeroImm "block1" b1)
#guard accepts (input zeroImm "br v1 block2 block1;") (pruned zeroImm "block2" b2)
-- a constant through a chain of statements
#guard accepts (input chain "br v1 block1 block2;") (pruned chain "block1" b1)
-- the condition is already the immediate
#guard accepts (input "" "br 0.i1 block1 block2;") (pruned "" "block2" b2)
#guard accepts (input "" "br 1.i1 block1 block2;") (pruned "" "block1" b1)
-- nothing changed
#guard accepts (input selfNe "br v1 block1 block2;") (input selfNe "br v1 block1 block2;")

/-! ## Each accepted pair is refused when it is mutated -/

/-- The block text of the live target `t`, and of the dead one. -/
def liveOf (t : String) : String := if t == "block1" then b1 else b2
def deadOf (t : String) : String := if t == "block1" then b2 else b1
def otherOf (t : String) : String := if t == "block1" then "block2" else "block1"

/-- The pair is accepted, and refused when the decided constant is flipped (the input's condition has the other value and the jump is
    the one for the first), when the jump goes to the dead target, when a statement of the block that stays differs, when the block
    the jump goes to is removed, and when the dead block is kept with the jump still to the live one (an extra block: the check does
    not ask for the removal of an unreachable block, so that pair is accepted by the soundness, not tested here). -/
def battery (cond flipCond br flipBr : String) (t : String) : Bool :=
  let ok := accepts (input cond br) (pruned cond t (liveOf t))
  -- the jump to the dead target
  let dead := refuses (input cond br) (pruned cond (otherOf t) (deadOf t))
  -- the constant flipped in the input and the output, the jump unchanged
  let flip := refuses (input flipCond flipBr) (pruned flipCond t (liveOf t))
  -- a statement of the block that stays differs
  let stmt := refuses (input cond br) (pruned cond t ((liveOf t).replace "return" "v9.i256 = add v0 7.i256;\n        return"))
  -- the block the jump goes to is removed
  let gone := rejects "without the blocks" (input cond br) (pruned cond t "")
  ok && dead && flip && stmt && gone

#guard battery selfNe selfEq "br v1 block1 block2;" "br v1 block1 block2;" "block2"
#guard battery selfEq selfNe "br v1 block1 block2;" "br v1 block1 block2;" "block1"
#guard battery zeroImm "v1.i1 = is_zero 1.i256;" "br v1 block1 block2;" "br v1 block1 block2;" "block1"
#guard battery zeroImm "v1.i1 = is_zero 1.i256;" "br v1 block2 block1;" "br v1 block2 block1;" "block2"
#guard battery chain "v3.i256 = shr 0.i256 1.i256;
        v1.i1 = is_zero v3;" "br v1 block1 block2;" "br v1 block1 block2;" "block1"
-- a branch already on an immediate
#guard battery "" "" "br 0.i1 block1 block2;" "br 1.i1 block1 block2;" "block2"
#guard battery "" "" "br 1.i1 block1 block2;" "br 0.i1 block1 block2;" "block1"

/-! ## Refused -/

-- the jump to the target the condition does not take
#guard rejects "not a constant" (input selfNe "br v1 block1 block2;") (pruned selfNe "block1" b1)
#guard rejects "not a constant" (input selfEq "br v1 block1 block2;") (pruned selfEq "block2" b2)
-- a condition that is not a constant
#guard rejects "not a constant" (input notConst "br v1 block1 block2;") (pruned notConst "block1" b1)
-- a condition that is a parameter (no statement defines it)
#guard rejects "not a constant" (input "" "br v0 block1 block2;") (pruned "" "block1" b1)
-- the block the jump goes to is removed
#guard rejects "without the blocks" (input selfNe "br v1 block1 block2;") (pruned selfNe "block2" "")
-- a changed statement in the block that stays
#guard rejects "folded into it" (input selfNe "br v1 block1 block2;")
  ("
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        return 0.i256;
}
")
-- an input that is not strict SSA
#guard rejects "strict SSA" ("
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        return v0;

    block2:
        return v0;
}
") (pruned selfNe "block2" b2)

/-! ## Several branches, phis -/

/-- Two branches on the same condition, both decided by it. -/
def two (b : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        return 1.i256;

    block2:
        @B@

    block3:
        return 3.i256;

    block4:
        return 4.i256;
}
".replace "@B@" b

def twoOut (j : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        @J@

    block4:
        return 4.i256;
}
".replace "@J@" j

#guard accepts (two "br v1 block3 block4;") (twoOut "jump block4;")
-- decided both ways: the same condition, a different jump
#guard rejects "both ways" (two "br v1 block4 block3;") (twoOut "jump block4;")

/-- A join with a phi: the dead predecessor's entry is dropped, the live one stays (the phi is not folded). -/
def join (phi : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        @PHI@
        return v5;
}
".replace "@PHI@" phi

def joinOut (phi : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        jump block3;

    block3:
        @PHI@
        return v5;
}
".replace "@PHI@" phi

#guard accepts (join "v5.i256 = phi (1.i256 block1) (2.i256 block2);") (joinOut "v5.i256 = phi (2.i256 block2);")
-- the phi folded to its operand (hop C)
#guard accepts (join "v5.i256 = phi (1.i256 block1) (2.i256 block2);") ("
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        jump block3;

    block3:
        return 2.i256;
}
")
-- a phi operand changed on the edge that stays
#guard rejects "folded into it" (join "v5.i256 = phi (1.i256 block1) (2.i256 block2);") (joinOut "v5.i256 = phi (9.i256 block2);")

/-! ## Phis folded to their operand -/

/-- A branch decided to block2, a join with a phi of a value or an immediate and a later block with a phi of the join's. -/
def joins (v1 v2 : String) (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v5.i256 = phi (@A@ block1) (@B@ block2);
        @BODY@
}
".replace "@A@" v1 |>.replace "@B@" v2 |>.replace "@BODY@" body

def joinsOut (blocks : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        jump block3;

    block3:
        @BODY@
}
".replace "@BODY@" blocks

-- folded to an immediate, and to a value defined above the join
#guard accepts (joins "1.i256" "2.i256" "return v5;") (joinsOut "return 2.i256;")
#guard accepts (joins "v7" "v0" "return v5;") (joinsOut "return v0;")
-- used in a statement, and by a second phi of the next block (a chain: the second folds a round later)
#guard accepts (joins "v7" "v0" "v8.i256 = add v5 v5;
        return v8;") (joinsOut "v8.i256 = add v0 v0;
        return v8;")
-- refused: folded to the other entry's operand, kept and folded at once, folded with two entries staying
#guard rejects "folded into it" (joins "1.i256" "2.i256" "return v5;") (joinsOut "return 1.i256;")
#guard rejects "folded into it" (joins "v7" "v0" "return v5;") (joinsOut "return v7;")
#guard rejects "folded into it" (joins "v7" "v0" "return v5;") (joinsOut "v5.i256 = phi (v0 block2);
        return v0;")
-- no branch decided: both entries stay, and a fold of the phi is refused
#guard refuses (joins "1.i256" "2.i256" "return v5;") ("
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return 2.i256;
}
")

-- no branch decided and the phi folded to its first (and to its second) entry: two entries differ, so there is nothing to fold
#guard refuses (joins "1.i256" "2.i256" "return v5;") ("
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return 1.i256;
}
")

/-- A chain: the phi of the join feeds the phi of the next block, which has one predecessor. -/
def chainIn (ret : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v5.i256 = phi (v7 block1) (v0 block2);
        jump block4;

    block4:
        v6.i256 = phi (v5 block3);
        @R@
}
".replace "@R@" ret

def chainOut (ret : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v7.i256 = add v0 1.i256;
        v1.i1 = ne v0 v0;
        jump block2;

    block2:
        jump block3;

    block3:
        jump block4;

    block4:
        @R@
}
".replace "@R@" ret

-- both phis fold, the second a round after the first
#guard blocks (chainIn "return v6;") == some [0, 1, 2, 3, 4]
#guard refuses (chainIn "return v6;") (chainOut "return v7;")
#guard accepts (chainIn "return v6;") (chainOut "return v0;")
-- only the first folded: the second phi stays, its entry reading the operand
#guard refuses (chainIn "return v6;") (chainOut "v6.i256 = phi (v5 block3);
        return v6;")

end Fe.Sonatina.Stage3.Place.BranchPrune.Tests
