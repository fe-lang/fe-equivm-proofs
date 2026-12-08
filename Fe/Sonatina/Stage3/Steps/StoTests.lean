import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of E2's checks: storage loads forwarded inside a block (`StoFwd`) and overwritten storage stores (`StoDead`)

`StoFwd.fwdList` on hand-written pairs, with facts from stores and loads (`true`) or from loads only (`false`); `StoDead.deadOk`
on hand-written pairs, one refused pair per condition and the accepted shapes; `LoadStore.checkFunc` with both, which forwards
from loads only.
-/

namespace Fe.Sonatina.Stage3.Place.StoTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Stage3.Place

/-- A function of `body` (one block, or more if `body` has labels), parameters `v0.i256` and `v9.*i8`. -/
def fn (body : String) : String := s!"
func private %f(v0.i256, v9.*i8) \{
    block0:
{body}}
"

def pre (body : String) : HFunc := (readMod [] (fn body)).2.2
def post (body : String) : HFunc := (readFn [] (fn body)).2

def fwd (stores : Bool) (a b : String) : List (Nat × Operand) := StoFwd.fwdList stores (pre a) (post b)
def dead (a b : String) : Bool := StoDead.deadOk (pre a) (post b)
def ls (a b : String) : Bool :=
  let m := readMod [] (fn a)
  LoadStore.checkFunc m.1 m.2.1 m.2.2 (post b)

def ret : String := "        return;\n"
/-- A use of `x`: the input uses the load's result `v1`; the output, without the load, the value it is forwarded to (so the
    output names no `v1`, and only the check decides). -/
def use (x : String) : String := s!"        evm_sstore 7.i256 {x};\n"

/-! ## Forwarding -/

def s0 : String := "        evm_sstore 0.i256 v0;\n"
def l1 : String := "        v1.i256 = evm_sload 0.i256;\n"

-- a load after a store of its slot: with facts from stores only
#guard fwd true (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v0" ++ ret) = [(1, .var 0)]
#guard fwd false (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v0" ++ ret) = []
-- a load after a load of its slot
#guard fwd false ("        v2.i256 = evm_sload 0.i256;\n" ++ l1 ++ use "v1" ++ ret)
  ("        v2.i256 = evm_sload 0.i256;\n" ++ use "v2" ++ ret) = [(1, .var 2)]
-- a call ends every fact
#guard fwd true (s0 ++ "        call %g v0;\n" ++ l1 ++ use "v1" ++ ret) (s0 ++ "        call %g v0;\n" ++ use "v0" ++ ret) = []
-- a store to a slot that may be the fact's ends it; a store to another immediate slot does not
#guard fwd true (s0 ++ "        evm_sstore v0 v0;\n" ++ l1 ++ use "v1" ++ ret) (s0 ++ "        evm_sstore v0 v0;\n" ++ use "v0" ++ ret) = []
#guard fwd true (s0 ++ "        evm_sstore 1.i256 v0;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        evm_sstore 1.i256 v0;\n" ++ use "v0" ++ ret) = [(1, .var 0)]
-- transient and persistent storage are not mixed: a `tstore` keeps an `sstore`'s fact, a `tload` does not read it
#guard fwd true (s0 ++ "        evm_tstore 0.i256 1.i256;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        evm_tstore 0.i256 1.i256;\n" ++ use "v0" ++ ret) = [(1, .var 0)]
#guard fwd true (s0 ++ "        v1.i256 = evm_tload 0.i256;\n" ++ use "v1" ++ ret) (s0 ++ use "v0" ++ ret) = []
-- facts do not cross blocks
#guard fwd true (s0 ++ "        jump block1;\n    block1:\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        jump block1;\n    block1:\n" ++ use "v0" ++ ret) = []
-- memory statements keep the facts
#guard fwd true (s0 ++ "        mstore v9 v0 i256;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        mstore v9 v0 i256;\n" ++ use "v0" ++ ret) = [(1, .var 0)]

/-! ## Overwritten stores -/

def w0 : String := "        evm_sstore 0.i256 v0;\n"

-- accepted: overwritten in the block
#guard dead (w0 ++ "        evm_sstore 0.i256 1.i256;\n" ++ ret) ("        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- accepted: a pure statement, a load of another slot, a load of the other kind in the window
#guard dead (w0 ++ "        v1.i256 = add v0 1.i256;\n        v2.i256 = evm_sload 1.i256;\n        v3.i256 = evm_tload 0.i256;\n        evm_sstore 0.i256 v1;\n" ++ ret)
  ("        v1.i256 = add v0 1.i256;\n        v2.i256 = evm_sload 1.i256;\n        v3.i256 = evm_tload 0.i256;\n        evm_sstore 0.i256 v1;\n" ++ ret)
-- accepted: a chain of overwritten stores; two slots at once; equal stores (the earliest removed)
#guard dead (w0 ++ "        evm_sstore 0.i256 2.i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret) ("        evm_sstore 0.i256 1.i256;\n" ++ ret)
#guard dead ("        evm_tstore 0.i256 v0;\n        evm_tstore 1.i256 v0;\n        evm_tstore 0.i256 1.i256;\n        evm_tstore 1.i256 1.i256;\n" ++ ret)
  ("        evm_tstore 0.i256 1.i256;\n        evm_tstore 1.i256 1.i256;\n" ++ ret)
#guard dead ("        evm_tstore 0.i256 0.i256;\n        evm_tstore 0.i256 5.i256;\n        evm_tstore 0.i256 0.i256;\n" ++ ret)
  ("        evm_tstore 0.i256 0.i256;\n" ++ ret)
-- accepted: a memory statement in the window once a kept store has run in the block (the call is not static)
#guard dead ("        evm_sstore 5.i256 v0;\n" ++ w0 ++ "        mstore v9 v0 i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        evm_sstore 5.i256 v0;\n        mstore v9 v0 i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)

-- refused: a load of the slot in the window
#guard !dead (w0 ++ "        v1.i256 = evm_sload 0.i256;\n        evm_sstore 0.i256 v1;\n" ++ ret)
  ("        v1.i256 = evm_sload 0.i256;\n        evm_sstore 0.i256 v1;\n" ++ ret)
-- refused: a load of a slot that may be it
#guard !dead (w0 ++ "        v1.i256 = evm_sload v0;\n        evm_sstore 0.i256 v1;\n" ++ ret)
  ("        v1.i256 = evm_sload v0;\n        evm_sstore 0.i256 v1;\n" ++ ret)
-- refused: a call in the window
#guard !dead (w0 ++ "        call %g v0;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        call %g v0;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: the block ends before the overwrite (the return sees the old value in the output)
#guard !dead (w0 ++ ret) ret
-- refused: overwritten only in the next block
#guard !dead (w0 ++ "        jump block1;\n    block1:\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        jump block1;\n    block1:\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: a `tstore` of the slot does not overwrite an `sstore`
#guard !dead (w0 ++ "        evm_tstore 0.i256 1.i256;\n" ++ ret) ("        evm_tstore 0.i256 1.i256;\n" ++ ret)
-- refused: a store to another slot operand does not overwrite it
#guard !dead (w0 ++ "        evm_sstore v0 1.i256;\n" ++ ret) ("        evm_sstore v0 1.i256;\n" ++ ret)
-- refused: a memory statement before any kept store has run (under a static call the input has exited at the removed store)
#guard !dead (w0 ++ "        mstore v9 v0 i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        mstore v9 v0 i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: a removed statement that is not a store
#guard !dead ("        v1.i256 = evm_sload 0.i256;\n" ++ ret) ret
-- refused: the removed store is the later of two equal ones (the output ends with 2 in the slot, the input with 1)
#guard !dead ("        evm_sstore 0.i256 1.i256;\n        evm_sstore 0.i256 2.i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        evm_sstore 0.i256 1.i256;\n        evm_sstore 0.i256 2.i256;\n" ++ ret)
-- refused: an allocation in the window, even after a kept store (a slot operand at `i256` may hold a pointer)
#guard !dead ("        evm_sstore 5.i256 v0;\n" ++ w0 ++ "        v1.*i256 = alloca i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        evm_sstore 5.i256 v0;\n        v1.*i256 = alloca i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)

/-! ## The step's check -/

-- accepted: a storage load forwarded from a load, an overwritten store
#guard ls ("        v2.i256 = evm_sload 0.i256;\n" ++ l1 ++ use "v1" ++ ret) ("        v2.i256 = evm_sload 0.i256;\n" ++ use "v2" ++ ret)
#guard ls (w0 ++ "        evm_sstore 0.i256 1.i256;\n" ++ ret) ("        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: a storage load forwarded from a store (with no account for the code owner the store writes nothing)
#guard !ls (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v0" ++ ret)

end Fe.Sonatina.Stage3.Place.StoTests
