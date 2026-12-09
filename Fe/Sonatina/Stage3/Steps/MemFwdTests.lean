import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of N0: memory loads merged with an earlier load of the same address (`MemFwd`)

`MemFwd.fwdList` on hand-written pairs, in a block and across blocks (the claims of `MemFwd.memHint`, which must pass
`MemFwd.hintOk`); `MemFwd.hintOk` on hand-written claims; `LoadStore.checkFunc`, whose hop 0m is `MemFwd`.  One refused pair per
condition: each class of statement that kills the facts between the loads (a store, a call, an allocation, a `memzero` or a
copy into memory, an object store), another type at the same address, and claims whose value is a phi of the block or not in
scope at its entry, or that one predecessor does not give.
-/

namespace Fe.Sonatina.Stage3.Place.MemFwdTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Stage3.Place

/-- A function of `body` (one block, or more if `body` has labels), parameters `v0.i256`, `v9.*i8` and `v8.objref<i256>`. -/
def fn (body : String) : String := s!"
func private %f(v0.i256, v9.*i8, v8.objref<i256>) \{
    block0:
{body}}
"

def pre (body : String) : HFunc := (readMod [] (fn body)).2.2
def post (body : String) : HFunc := (readFn [] (fn body)).2

/-- The merged loads, from the claims the checker finds, which must pass `hintOk`. -/
def fwd (a b : String) : Option (List (Nat × Operand)) :=
  let R := MemFwd.memHint (pre a)
  if MemFwd.hintOk (pre a) R then some (MemFwd.fwdList (pre a) (post b) R) else none
def ls (a b : String) : Bool :=
  let m := readMod [] (fn a)
  LoadStore.checkFunc m.1 m.2.1 m.2.2 (post b)

def ret : String := "        return;\n"
/-- A use of `x`: the input uses the load's result `v1`; the output, without the load, the earlier load's `v2`. -/
def use (x : String) : String := s!"        evm_sstore 7.i256 {x};\n"
def l2 : String := "        v2.i256 = mload v9 i256;\n"
def l1 : String := "        v1.i256 = mload v9 i256;\n"
def j1 : String := "        jump block1;\n    block1:\n"

/-- The load `v1` after the load `v2` of the same address, with `mid` between: the input, and the output without `v1`. -/
def pairIn (mid : String) : String := l2 ++ mid ++ l1 ++ use "v1" ++ ret
def pairOut (mid : String) : String := l2 ++ mid ++ use "v2" ++ ret

/-! ## In a block -/

-- merged: nothing between; a pure statement, another load, a storage read and write between (no memory written)
#guard fwd (pairIn "") (pairOut "") = some [(1, .var 2)]
#guard fwd (pairIn "        v3.i256 = add v0 1.i256;\n        v4.i256 = mload v0 i256;\n        v5.i256 = evm_sload 0.i256;\n")
  (pairOut "        v3.i256 = add v0 1.i256;\n        v4.i256 = mload v0 i256;\n        v5.i256 = evm_sload 0.i256;\n")
  = some [(1, .var 2)]
#guard fwd (pairIn "        evm_sstore 0.i256 v0;\n") (pairOut "        evm_sstore 0.i256 v0;\n") = some [(1, .var 2)]

/-- The statements between the loads that kill every fact, one per class. -/
def kills : List String := [
  -- a store, at any address
  "        mstore v0 v0 i256;\n",
  -- a call
  "        call %g v0;\n",
  -- an allocation
  "        v3.*i256 = alloca i256;\n",
  "        v3.*i8 = evm_malloc 32.i256;\n",
  -- a `memzero`, a copy into memory
  "        memzero v9 32.i256;\n",
  "        evm_mcopy v9 v9 32.i256;\n",
  "        evm_calldata_copy v9 0.i256 32.i256;\n",
  -- an object store
  "        obj.store v8 v0;\n"]

-- refused: each kill between the loads
#guard kills.all fun k => fwd (pairIn k) (pairOut k) == some []
-- refused: a load of another type at the same address
#guard fwd ("        v2.i8 = mload v9 i8;\n" ++ l1 ++ use "v1" ++ ret) ("        v2.i8 = mload v9 i8;\n" ++ use "v2" ++ ret) = some []
-- refused: a load at another address operand (even one of the same value)
#guard fwd ("        v3.*i8 = gep v9 0.i64;\n        v2.i256 = mload v3 i256;\n" ++ l1 ++ use "v1" ++ ret)
  ("        v3.*i8 = gep v9 0.i64;\n        v2.i256 = mload v3 i256;\n" ++ use "v2" ++ ret) = some []

/-! ## Across blocks -/

-- merged: from a load in the block before
#guard fwd (l2 ++ j1 ++ l1 ++ use "v1" ++ ret) (l2 ++ j1 ++ use "v2" ++ ret) = some [(1, .var 2)]
-- a diamond whose sides keep memory; one that stores on one side; one that calls on one side
def dia (side : String) : String :=
  l2 ++ "        br v0 block1 block2;\n    block1:\n" ++ side ++ "        jump block3;\n    block2:\n        jump block3;\n    block3:\n"
#guard fwd (dia "        evm_sstore 1.i256 v0;\n" ++ l1 ++ use "v1" ++ ret) (dia "        evm_sstore 1.i256 v0;\n" ++ use "v2" ++ ret)
  = some [(1, .var 2)]
#guard fwd (dia "        mstore v0 v0 i256;\n" ++ l1 ++ use "v1" ++ ret) (dia "        mstore v0 v0 i256;\n" ++ use "v2" ++ ret)
  = some []
#guard fwd (dia "        call %g v0;\n" ++ l1 ++ use "v1" ++ ret) (dia "        call %g v0;\n" ++ use "v2" ++ ret) = some []
-- a loop: a body that keeps memory keeps the fact at the header; one that stores kills it on the back edge
def loop (body : String) : String :=
  l2 ++ j1 ++ "        v3.i256 = mload v9 i256;\n" ++ body ++ "        br v0 block1 block2;\n    block2:\n"
def noV3 (body : String) : String := body.replace "        v3.i256 = mload v9 i256;\n" ""
#guard fwd (loop "        evm_sstore 1.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 1.i256 v2;\n" ++ ret)) = some [(3, .var 2)]
#guard fwd (loop "        mstore v0 v3 i256;\n" ++ ret) (noV3 (loop "        mstore v0 v2 i256;\n" ++ ret)) = some []

/-! ## Claims at a block's entry -/

def φ2 : MemFwd.MFact := ⟨.var 9, .int 256, 2⟩
-- accepted: a claim every predecessor gives
#guard MemFwd.hintOk (pre (l2 ++ j1 ++ l1 ++ ret)) [(1, [φ2])]
-- refused: a claim at the entry block
#guard !MemFwd.hintOk (pre (l2 ++ j1 ++ l1 ++ ret)) [(0, [φ2]), (1, [φ2])]
-- a diamond: accepted with the claim carried through both sides; refused when a store on one side kills it, or when the sides
-- claim nothing (their ends then have no fact)
def φ2s : MemFwd.Entry := [(1, [φ2]), (2, [φ2]), (3, [φ2])]
#guard MemFwd.hintOk (pre (dia "" ++ l1 ++ ret)) φ2s
#guard !MemFwd.hintOk (pre (dia "        mstore v0 v0 i256;\n" ++ l1 ++ ret)) φ2s
#guard !MemFwd.hintOk (pre (dia "" ++ l1 ++ ret)) [(3, [φ2])]
-- refused: a claim whose value is not in scope at the block's entry (defined in the block)
#guard !MemFwd.hintOk (pre (j1 ++ l2 ++ l1 ++ ret)) [(1, [φ2])]
-- refused: a claim whose value is a phi of its block
def phiLoop : String :=
  l2 ++ j1 ++ "        v5.i256 = phi (v2 block0) (v6 block1);\n        v6.i256 = mload v9 i256;\n" ++
    "        br v0 block1 block2;\n    block2:\n"
#guard !MemFwd.hintOk (pre (phiLoop ++ ret)) [(1, [⟨.var 9, .int 256, 5⟩])]

/-! ## The step's check -/

-- accepted: a load merged with the load before it, in the block and across blocks and a loop
#guard ls (pairIn "") (pairOut "")
#guard ls (l2 ++ j1 ++ l1 ++ use "v1" ++ ret) (l2 ++ j1 ++ use "v2" ++ ret)
#guard ls (loop "        evm_sstore 1.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 1.i256 v2;\n" ++ ret))
-- refused: each kill between the loads; another type; a store on one side of a diamond
#guard kills.all fun k => !ls (pairIn k) (pairOut k)
#guard !ls ("        v2.i8 = mload v9 i8;\n" ++ l1 ++ use "v1" ++ ret) ("        v2.i8 = mload v9 i8;\n" ++ use "v2" ++ ret)
#guard !ls (dia "        mstore v0 v0 i256;\n" ++ l1 ++ use "v1" ++ ret) (dia "        mstore v0 v0 i256;\n" ++ use "v2" ++ ret)

end Fe.Sonatina.Stage3.Place.MemFwdTests
