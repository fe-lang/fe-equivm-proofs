import Fe.Sonatina.Cfg.DefinedH

/-!
# Tests of `hPre` (`Cfg/DefinedH.lean`)

Small functions of H built directly: the accepted ones are a straight line, a diamond with a phi,
a loop with a phi, a block no path reaches (its uses are not checked, as `ssa` says); each rejected
one is rejected for the reason `hWhy` names, and `hPre` agrees with `hWhy` on all of them.  Each
`#guard` evaluates when the module builds.
-/

namespace Fe.Sonatina.Cfg.DefinedHTests

open Fe.Sonatina Fe.Sonatina.H

def i256 : Ty := .int 256
def k (n : Nat) : Operand := .imm 256 n
def v (n : Nat) : Operand := .var n
def stop : HTerm := .base .evmStop
def jump (d : Nat) : HTerm := .base (.jump d)
def br (nz z : Nat) : HTerm := .base (.br (.imm 1 1) nz z)
def blk (id : Nat) (body : List HStmt) (term : HTerm) (phis : List Phi := []) : HBlock :=
  ⟨id, phis, body, term⟩
def func (blocks : List HBlock) (params : List (Nat × Ty) := []) : HFunc :=
  ⟨"f", params, [], blocks⟩
def add (d : Nat) (a b : Operand) : HStmt := ⟨[(d, i256)], .base (.bin .add a b)⟩
def phi (d : Nat) (ins : List (Operand × Nat)) : Phi := ⟨d, i256, ins⟩

/-- The reason key `hPre` rejects `f` for, `none` if it accepts. -/
def why (f : HFunc) : Option String := (hWhy f).map (·.1)

/-- `hPre` and `hWhy` agree. -/
def agree (f : HFunc) : Bool := hPre f == (hWhy f).isNone

/-! ## Accepted -/

def straight : HFunc := func [blk 0 [add 1 (k 1) (k 2), add 2 (v 1) (v 1)] stop]
#guard hPre straight && agree straight

def withParam : HFunc :=
  func [blk 0 [add 1 (v 0) (k 1)] stop] (params := [(0, i256)])
#guard hPre withParam && agree withParam

/-- A diamond: `v4` joins `v2` and `v3`; `v1` of the entry is used in the join. -/
def diamond : HFunc := func [
  blk 0 [add 1 (k 1) (k 2)] (br 1 2),
  blk 1 [add 2 (v 1) (k 1)] (jump 3),
  blk 2 [add 3 (v 1) (k 2)] (jump 3),
  blk 3 [add 5 (v 4) (v 1)] stop [phi 4 [(v 2, 1), (v 3, 2)]]]
#guard hPre diamond && agree diamond

/-- A loop: the phi `v1` takes `0` from the entry and `v2` from the loop body, which is its own
    predecessor; the exit uses `v2`. -/
def loop : HFunc := func [
  blk 0 [] (jump 1),
  blk 1 [add 2 (v 1) (k 1)] (br 1 2) [phi 1 [(k 0, 0), (v 2, 1)]],
  blk 2 [add 3 (v 2) (v 1)] stop]
#guard hPre loop && agree loop

/-- A block no path reaches is not checked. -/
def unreached : HFunc := func [blk 0 [] stop, blk 1 [add 1 (v 9) (v 9)] stop]
#guard hPre unreached && agree unreached

/-! ## Rejected, each for its reason -/

/-- `v1` is used before the statement that defines it. -/
def useBeforeDef : HFunc := func [blk 0 [add 2 (v 1) (k 1), add 1 (k 1) (k 2)] stop]
#guard why useBeforeDef == some "useBeforeDef" && agree useBeforeDef && !hPre useBeforeDef

/-- A statement uses its own result. -/
def useSelf : HFunc := func [blk 0 [add 1 (v 1) (k 1)] stop]
#guard why useSelf == some "useBeforeDef" && agree useSelf && !hPre useSelf

/-- The terminator's use is no better: `br`'s condition is defined in its successor. -/
def termBeforeDef : HFunc := func [
  blk 0 [] (.base (.br (v 1) 1 1)),
  blk 1 [⟨[(1, .int 1)], .base (.cmp .eq (k 0) (k 0))⟩] stop]
#guard why termBeforeDef == some "notDominated" && agree termBeforeDef && !hPre termBeforeDef

/-- The join uses `v2`, defined in one arm of the diamond only. -/
def notDominated : HFunc := func [
  blk 0 [add 1 (k 1) (k 2)] (br 1 2),
  blk 1 [add 2 (v 1) (k 1)] (jump 3),
  blk 2 [add 3 (v 1) (k 2)] (jump 3),
  blk 3 [add 5 (v 2) (v 1)] stop]
#guard why notDominated == some "notDominated" && agree notDominated && !hPre notDominated

/-- The phi takes `v3`, defined in block 2, from block 1. -/
def phiOperand : HFunc := func [
  blk 0 [add 1 (k 1) (k 2)] (br 1 2),
  blk 1 [add 2 (v 1) (k 1)] (jump 3),
  blk 2 [add 3 (v 1) (k 2)] (jump 3),
  blk 3 [] stop [phi 4 [(v 3, 1), (v 3, 2)]]]
#guard why phiOperand == some "phiOperand" && agree phiOperand && !hPre phiOperand

/-- `v1` is defined twice, in two blocks. -/
def twice : HFunc := func [
  blk 0 [add 1 (k 1) (k 2)] (jump 1),
  blk 1 [add 1 (k 3) (k 4)] stop]
#guard why twice == some "duplicateDef" && agree twice && !hPre twice

/-- A parameter is defined again by a statement. -/
def paramTwice : HFunc := func [blk 0 [add 0 (k 1) (k 2)] stop] (params := [(0, i256)])
#guard why paramTwice == some "duplicateDef" && agree paramTwice && !hPre paramTwice

/-- A branch to a block the function has not. -/
def missing : HFunc := func [blk 0 [] (jump 7)]
#guard why missing == some "cfg" && agree missing && !hPre missing

/-- A phi without an operand for one of its predecessors. -/
def phiShort : HFunc := func [
  blk 0 [] (br 1 2),
  blk 1 [] (jump 3),
  blk 2 [] (jump 3),
  blk 3 [] stop [phi 4 [(k 0, 1)]]]
#guard why phiShort == some "cfg" && agree phiShort && !hPre phiShort

/-- An operand no one defines. -/
def undeclared : HFunc := func [blk 0 [add 1 (v 9) (k 1)] stop]
#guard why undeclared == some "undeclared" && agree undeclared && !hPre undeclared

-- A function with no blocks has no entry.
#guard why (func []) == some "cfg" && !hPre (func [])

end Fe.Sonatina.Cfg.DefinedHTests
