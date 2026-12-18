import Fe.Sonatina.Stage3.Steps.CleanupX
import Fe.Sonatina.H.Parse

/-!
# Tests of `CleanupX` (`Stage3/Steps/CleanupX.lean`, tip C4)

`CleanupX.checkFunc S f f'` on hand-written pairs in the IR text syntax; each accepted pair is accepted by `whyFunc` too, each refused
one refused by both.

Accepted: a block merged into its predecessor and a forwarding block removed (what `Merge` accepts); a trivial phi removed in place
(what `TrivPhi` accepts); a forwarding block whose phi nothing uses, removed with the phi (CC1d); a trivial phi substituted while the
blocks merge (CC2); a `br` whose targets reach one block through an empty block made a `jump` and merged (CC3); a block merged
into its predecessor with its `br` kept although its targets reach one block (not collapsed); a dead statement removed beside them;
the function left as it is.

Refused, one per hop and side condition: a phi whose operands differ removed and its uses replaced; a dead `call` removed (hop B:
not removable); a collapse whose target's phi takes another operand from the block than from the empty block, and one whose condition
is defined in another block (`Collapse` refuses both, so they are not planned and `Merge` refuses the `jump`); a statement dead only
after the collapse removed (hop B runs before it); a slot retargeted elsewhere (hop D); a changed statement; an input not in SSA
form (`hPre`).
-/

namespace Fe.Sonatina.Stage3.Place.CleanupX.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def readMod (fn : String) : HModule :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => m
  | .error e => panic! e

def sec (fn : String) : HSection := ⟨readMod fn, "f", []⟩

def fn (text : String) : HFunc := ((readMod text).funcs.head?).getD default

def run (pre post : String) : Bool × Option String :=
  let S := sec post
  (checkFunc S (fn pre) (fn post), whyFunc S (fn pre) (fn post))

def accepts (pre post : String) : Bool :=
  match run pre post with
  | (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (pre post : String) : Bool :=
  match run pre post with
  | (false, some _) => true
  | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

def rejects (why pre post : String) : Bool :=
  match run pre post with
  | (false, some w) => (w.splitOn why).length > 1 || dbgTrace s!"expected {repr why}, got {repr w}" fun _ => false
  | r => dbgTrace s!"expected {repr why}, got {repr r}" fun _ => false

/-! ## What `Merge` and `TrivPhi` accept -/

def merge : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        v2.i256 = add v1 2.i256;
        jump block2;

    block2:
        return v2;
}
"

def mergeOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = add v1 2.i256;
        return v2;
}
"

#guard accepts merge mergeOut
#guard accepts merge merge
#guard rejects "hop D" merge (mergeOut.replace "add v1 2.i256" "add v1 3.i256")

def triv : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (7.i256 block0);
        v2.i256 = add v1 v0;
        return v2;
}
"

def trivOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = add 7.i256 v0;
        return v2;
}
"

#guard accepts triv trivOut
#guard refuses triv (trivOut.replace "add 7.i256 v0" "add 8.i256 v0")

/-! ## CC1d: a forwarding block whose phi nothing uses -/

def deadHop : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block2;

    block2:
        v2.i256 = phi (v1 block0) (5.i256 block1);
        jump block3;

    block3:
        return v1;
}
"

def deadHopOut : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block3;

    block1:
        jump block3;

    block3:
        return v1;
}
"

#guard accepts deadHop deadHopOut
-- the phi is used: the forwarding block is not removable that way
#guard refuses (deadHop.replace "return v1;" "return v2;") (deadHopOut.replace "return v1;" "return v2;")

/-! ## CC2: a trivial phi substituted while the blocks merge -/

def trivMerge : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0);
        v2.i256 = add v1 1.i256;
        jump block2;

    block2:
        return v2;
}
"

def trivMergeOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

#guard accepts trivMerge trivMergeOut
-- hop A: a phi whose operands differ, removed with its uses replaced by one of them
def twoPhi : String := "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block2;

    block2:
        v2.i256 = phi (v1 block0) (5.i256 block1);
        return v2;
}
"

#guard rejects "hop" twoPhi (twoPhi.replace "        v2.i256 = phi (v1 block0) (5.i256 block1);\n" "" |>.replace "return v2;" "return v1;")

/-! ## CC3: a branch whose targets reach one block -/

def collapse : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block2 block1;

    block1:
        jump block2;

    block2:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

def collapseOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        v2.i256 = add v0 1.i256;
        return v2;
}
"

#guard accepts collapse collapseOut
-- the condition removed too: it is dead only once the branch is a jump, after hop B, and is not removed
#guard rejects "hop D" collapse (collapseOut.replace "        v1.i1 = is_zero v0;\n" "")
-- a condition defined in a dominating block: `Collapse.checkFuncDom` accepts the jump
def collapseFar : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        jump block3;

    block3:
        br v1 block2 block1;

    block1:
        jump block2;

    block2:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

#guard accepts collapseFar collapseOut
-- the target's phi takes another operand from the block than from the empty block
def collapsePhi : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block2 block1;

    block1:
        jump block2;

    block2:
        v2.i256 = phi (1.i256 block0) (2.i256 block1);
        return v2;
}
"

#guard refuses collapsePhi "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        return 1.i256;
}
"

-- a block merged into the block that jumps to it, its `br` kept: the targets reach one block, but the output keeps the branch,
-- so it is not collapsed (`Merge` alone accepts the pair)
#guard accepts "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        jump block1;

    block1:
        br v0 block2 block3;

    block2:
        jump block3;

    block3:
        v2.i256 = phi (v1 block1) (v1 block2);
        return v2;
}
" "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block2 block3;

    block2:
        jump block3;

    block3:
        v2.i256 = phi (v1 block0) (v1 block2);
        return v2;
}
"

/-! ## Hop B and hop D -/

-- a dead call removed
#guard rejects "hop B" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = call %f v0;
        jump block1;

    block1:
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"

-- a slot retargeted to another block than the one the input's path reaches
#guard rejects "hop D" "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        return v1;

    block3:
        return 2.i256;
}
" "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block2 block2;

    block2:
        return v1;
}
"
-- a dead statement in a forwarding block, removed with the block
#guard accepts "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v1 1.i256;
        jump block2;

    block2:
        return v1;
}
" "
func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block2 block2;

    block2:
        return v1;
}
"

-- the input not in SSA form: a value used before its definition
#guard rejects "fails hPre" "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v2 1.i256;
        v2.i256 = add v0 1.i256;
        return v0;
}
" "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"

end Fe.Sonatina.Stage3.Place.CleanupX.Tests
