import Fe.Sonatina.Stage3.Steps.BranchPruneX
import Fe.Sonatina.H.Parse

/-!
# Tests of the extended check of the branches the compiler decided (`Stage3/Steps/BranchPruneX.lean`, tip C8)

`BranchPruneX.checkFunc f f'` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by `checkFunc` and by
`whyFunc`, each rejected one rejected by both, for the reason `whyFunc` names.

Accepted: a `br_table` on an immediate made the jump to the case of its word, and to its default; a key of another width than
the scrutinee, compared by its word (as `H.stepTerm` does); a branch on the flag of an
overflow operation on immediates, without and with an overflow, and on operands that are constants; a branch on a constant
(what `BranchPrune` accepts).

Rejected, one per condition: the jump to a target the table does not take; a table with no case of its word and no default (`ub`
in the input: not accepted); a key that is not an immediate; a scrutinee that is not an immediate; the flag decided the wrong
way; an overflow operation on a parameter; on operands of different widths; a branch on a comparison of the overflow's value
(not among the constants).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPruneX.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc [] [] f f', whyFunc [] [] f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- A function whose entry ends in `term` after `defs`, and three blocks it can go to. -/
def input (defs term : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @D@
        @T@

    block1:
        v5.i256 = add v0 1.i256;
        return v5;

    block2:
        return v0;

    block3:
        v6.i256 = add v0 3.i256;
        return v6;
}
".replace "@D@" defs |>.replace "@T@" term

/-- The same with the entry's terminator made the jump to `t`, and the blocks `keep` left. -/
def pruned (defs t keep : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @D@
        jump @T@;

    @K@
}
".replace "@D@" defs |>.replace "@T@" t |>.replace "@K@" keep

def b1 : String := "block1:
        v5.i256 = add v0 1.i256;
        return v5;"

def b2 : String := "block2:
        return v0;"

def b3 : String := "block3:
        v6.i256 = add v0 3.i256;
        return v6;"

/-! ## Accepted -/

-- P0: the case of the word, and the default.
#guard accepts (input "" "br_table 2.i256 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block2" b2)
#guard accepts (input "" "br_table 5.i256 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block3" b3)

-- P0: a key and the scrutinee are compared by their words, whatever their widths, as `H.stepTerm` compares them (`caseEval` and
-- `State.word`; `Hop.cases_imm`, `step_brTable_imm`): the key `2.i256` is the case of the scrutinee `2.i8`.
#guard accepts (input "" "br_table 2.i8 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block2" b2)
#guard rejects "the jump is not to the target the table takes"
  (input "" "br_table 2.i8 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block3" b3)

-- P1: no overflow (the flag 0 takes the second target), an overflow (the first), and on constants.
def ovf (op a b : String) : String := s!"(v1.i256, v2.i1) = {op} {a} {b};"

#guard accepts (input (ovf "uaddo" "1.i256" "2.i256") "br v2 block1 block2;") (pruned (ovf "uaddo" "1.i256" "2.i256") "block2" b2)
#guard accepts (input (ovf "usubo" "1.i256" "2.i256") "br v2 block1 block2;") (pruned (ovf "usubo" "1.i256" "2.i256") "block1" b1)
def onConsts : String := "v3.i256 = shl 255.i256 1.i256;\n        " ++ ovf "uaddo" "v3" "v3"
#guard accepts (input onConsts "br v2 block1 block2;") (pruned onConsts "block1" b1)

-- What `BranchPrune` accepts.
#guard accepts (input "v3.i1 = is_zero 0.i256;" "br v3 block1 block2;") (pruned "v3.i1 = is_zero 0.i256;" "block1" b1)

/-! ## Rejected -/

#guard rejects "the jump is not to the target the table takes"
  (input "" "br_table 2.i256 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block1" b1)
#guard rejects "the jump is not to the target the table takes"
  (input "" "br_table 5.i256 (1.i256 block1) (2.i256 block2);") (pruned "" "block2" b2)
#guard rejects "a key of the table is not an immediate"
  (input "" "br_table 2.i256 block3 (v0 block1) (2.i256 block2);") (pruned "" "block2" b2)
#guard rejects "the condition is not an immediate"
  (input "" "br_table v0 block3 (1.i256 block1) (2.i256 block2);") (pruned "" "block2" b2)
#guard rejects "a decided condition is not a constant"
  (input (ovf "uaddo" "1.i256" "2.i256") "br v2 block1 block2;") (pruned (ovf "uaddo" "1.i256" "2.i256") "block1" b1)
#guard rejects "a decided condition is not a constant"
  (input (ovf "uaddo" "v0" "2.i256") "br v2 block1 block2;") (pruned (ovf "uaddo" "v0" "2.i256") "block2" b2)
def mixed : String := "(v1.i8, v2.i1) = uaddo 1.i8 2.i256;"
#guard rejects "a decided condition is not a constant"
  (input mixed "br v2 block1 block2;") (pruned mixed "block2" b2)
def onValue : String := ovf "uaddo" "1.i256" "2.i256" ++ "\n        v3.i1 = eq v1 3.i256;"
#guard rejects "a decided condition is not a constant"
  (input onValue "br v3 block1 block2;") (pruned onValue "block1" b1)

end Fe.Sonatina.Stage3.Place.BranchPruneX.Tests
