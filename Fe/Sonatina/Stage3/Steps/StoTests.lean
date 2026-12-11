import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of E2's checks: storage loads forwarded inside a block (`StoFwd`) and overwritten storage stores (`StoDead`)

`StoFwd.fwdList` on hand-written pairs, with facts from stores and loads (`true`) or from loads only (`false`), in a block
(no claims) and across blocks (the claims of `StoFwd.stoHint`, and `StoFwd.hintOk` on hand-written claims); the integer class of
the values a store makes a fact of (`StoFwd.intOk`, with `StoFwd.narrowCast`) and the chains through forwarded store values
(`StoFwd.resolve`); `StoDead.deadOk` on hand-written pairs, one refused pair per condition and the accepted shapes;
`LoadStore.checkFunc` with both, which forwards from stores and loads.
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

def fwd (stores : Bool) (a b : String) : List (Nat × Operand) := StoFwd.fwdList stores (pre a) (post b) []
/-- Forwarding across blocks, from the claims the checker finds, which must pass `hintOk`. -/
def fwdX (stores : Bool) (a b : String) : Option (List (Nat × Operand)) :=
  let R := StoFwd.stoHint stores (pre a)
  if StoFwd.hintOk stores (pre a) R then some (StoFwd.fwdList stores (pre a) (post b) R) else none
def dead (a b : String) : Bool := StoDead.deadOk (pre a) (post b)
def ls (a b : String) : Bool :=
  let m := readMod [] (fn a)
  LoadStore.checkFunc m.1 m.2.1 m.2.2 (post b)

def ret : String := "        return;\n"
/-- A use of `x`: the input uses the load's result `v1`; the output, without the load, the value it is forwarded to (so the
    output names no `v1`, and only the check decides). -/
def use (x : String) : String := s!"        evm_sstore 7.i256 {x};\n"

/-! ## Forwarding -/

/-- A store of a value of the integer class (`StoFwd.intClass`): `v4`, a product. -/
def s0 : String := "        v4.i256 = mul v0 2.i256;\n        evm_sstore 0.i256 v4;\n"
def l1 : String := "        v1.i256 = evm_sload 0.i256;\n"

-- a load after a store of its slot: with facts from stores only
#guard fwd true (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v4" ++ ret) = [(1, .var 4)]
#guard fwd false (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v4" ++ ret) = []
-- a load after a load of its slot
#guard fwd false ("        v2.i256 = evm_sload 0.i256;\n" ++ l1 ++ use "v1" ++ ret)
  ("        v2.i256 = evm_sload 0.i256;\n" ++ use "v2" ++ ret) = [(1, .var 2)]
-- a call ends every fact
#guard fwd true (s0 ++ "        call %g v0;\n" ++ l1 ++ use "v1" ++ ret) (s0 ++ "        call %g v0;\n" ++ use "v4" ++ ret) = []
-- a store to a slot that may be the fact's ends it; a store to another immediate slot does not
#guard fwd true (s0 ++ "        evm_sstore v0 v0;\n" ++ l1 ++ use "v1" ++ ret) (s0 ++ "        evm_sstore v0 v0;\n" ++ use "v4" ++ ret) = []
#guard fwd true (s0 ++ "        evm_sstore 1.i256 v0;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        evm_sstore 1.i256 v0;\n" ++ use "v4" ++ ret) = [(1, .var 4)]
-- transient and persistent storage are not mixed: a `tstore` keeps an `sstore`'s fact, a `tload` does not read it
#guard fwd true (s0 ++ "        evm_tstore 0.i256 1.i256;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        evm_tstore 0.i256 1.i256;\n" ++ use "v4" ++ ret) = [(1, .var 4)]
#guard fwd true (s0 ++ "        v1.i256 = evm_tload 0.i256;\n" ++ use "v1" ++ ret) (s0 ++ use "v4" ++ ret) = []
-- facts do not cross blocks
#guard fwd true (s0 ++ "        jump block1;\n    block1:\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        jump block1;\n    block1:\n" ++ use "v4" ++ ret) = []
-- memory statements keep the facts
#guard fwd true (s0 ++ "        mstore v9 v0 i256;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        mstore v9 v0 i256;\n" ++ use "v4" ++ ret) = [(1, .var 4)]
-- a log keeps them (it writes only the world's logs); a message call ends them
#guard fwd true (s0 ++ "        evm_log0 v9 32.i256;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        evm_log0 v9 32.i256;\n" ++ use "v4" ++ ret) = [(1, .var 4)]
#guard fwd true (s0 ++ "        v5.i256 = evm_call v0 v0 v0 v0 v0 v0 v0;\n" ++ l1 ++ use "v1" ++ ret)
  (s0 ++ "        v5.i256 = evm_call v0 v0 v0 v0 v0 v0 v0;\n" ++ use "v4" ++ ret) = []

/-! ## Forwarding across blocks -/

def j1 : String := "        jump block1;\n    block1:\n"
def l2 : String := "        v2.i256 = evm_sload 0.i256;\n"

-- a load forwarded from a load in the block before
#guard fwdX false (l2 ++ j1 ++ l1 ++ use "v1" ++ ret) (l2 ++ j1 ++ use "v2" ++ ret) = some [(1, .var 2)]
-- from a store in the block before: with facts from stores only
#guard fwdX true (s0 ++ j1 ++ l1 ++ use "v1" ++ ret) (s0 ++ j1 ++ use "v4" ++ ret) = some [(1, .var 4)]
#guard fwdX false (s0 ++ j1 ++ l1 ++ use "v1" ++ ret) (s0 ++ j1 ++ use "v4" ++ ret) = some []
-- a diamond whose sides keep the fact; one that stores the slot on one side; one that calls on one side
def dia (side : String) : String :=
  l2 ++ "        br v0 block1 block2;\n    block1:\n" ++ side ++ "        jump block3;\n    block2:\n        jump block3;\n    block3:\n"
#guard fwdX false (dia "        evm_sstore 1.i256 v0;\n" ++ l1 ++ use "v1" ++ ret) (dia "        evm_sstore 1.i256 v0;\n" ++ use "v2" ++ ret)
  = some [(1, .var 2)]
#guard fwdX false (dia "        evm_sstore 0.i256 v0;\n" ++ l1 ++ use "v1" ++ ret) (dia "        evm_sstore 0.i256 v0;\n" ++ use "v2" ++ ret)
  = some []
#guard fwdX false (dia "        call %g v0;\n" ++ l1 ++ use "v1" ++ ret) (dia "        call %g v0;\n" ++ use "v2" ++ ret) = some []
-- a loop: a body that keeps the slot keeps the fact at the header; one that stores it, or calls, kills it on the back edge
def loop (body : String) : String :=
  l2 ++ j1 ++ "        v3.i256 = evm_sload 0.i256;\n" ++ body ++ "        br v0 block1 block2;\n    block2:\n"
def noV3 (body : String) : String := body.replace "        v3.i256 = evm_sload 0.i256;\n" ""
#guard fwdX false (loop "        evm_sstore 1.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 1.i256 v2;\n" ++ ret))
  = some [(3, .var 2)]
#guard fwdX false (loop "        evm_sstore 0.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 0.i256 v2;\n" ++ ret)) = some []
#guard fwdX false (loop "        call %g v0;\n" ++ ret) (noV3 (loop "        call %g v0;\n" ++ ret)) = some []
-- hand-written claims: none at the entry block; each given by every predecessor; each in scope at its block
def φ0 : StoFwd.SFact := ⟨false, .imm 256 0, .var 2, false⟩
#guard StoFwd.hintOk false (pre (l2 ++ j1 ++ l1 ++ ret)) [(1, [φ0])]
#guard !StoFwd.hintOk false (pre (l2 ++ j1 ++ l1 ++ ret)) [(0, [φ0]), (1, [φ0])]
#guard !StoFwd.hintOk false (pre (l2 ++ "        call %g v0;\n" ++ j1 ++ l1 ++ ret)) [(1, [φ0])]
#guard !StoFwd.hintOk false (pre (j1 ++ l2 ++ l1 ++ ret)) [(1, [φ0])]
#guard !StoFwd.hintOk false (pre (loop "        evm_sstore 0.i256 v3;\n" ++ ret)) [(1, [φ0])]
-- a claim whose value is a phi of its block (rebound on the back edge)
def phiLoop : String :=
  j1 ++ "        v5.i256 = phi (v0 block0) (v6 block1);\n        v6.i256 = add v5 1.i256;\n        evm_sstore 0.i256 v5;\n" ++
    "        br v0 block1 block2;\n    block2:\n"
#guard !StoFwd.hintOk true (pre (phiLoop ++ ret)) [(1, [⟨false, .imm 256 0, .var 5, true⟩])]

/-! ## Facts from stores: the integer class and chains -/

/-- A store of `x` at slot 0, after `pre`, then a load of slot 0 used; the output without the load, using `x`. -/
def stl (pre x : String) : List (Nat × Operand) :=
  fwd true (pre ++ s!"        evm_sstore 0.i256 {x};\n" ++ l1 ++ use "v1" ++ ret) (pre ++ s!"        evm_sstore 0.i256 {x};\n" ++ use x ++ ret)

-- in the class: an immediate, a product, a sum of class values, a storage load's result, a `zext`, a comparison's `zext`
#guard stl "" "5.i256" = [(1, .imm 256 5)]
#guard stl "        v4.i256 = mul v0 2.i256;\n" "v4" = [(1, .var 4)]
#guard stl "        v4.i256 = mul v0 2.i256;\n        v5.i256 = add v4 1.i256;\n" "v5" = [(1, .var 5)]
#guard stl "        v4.i256 = evm_sload 3.i256;\n" "v4" = [(1, .var 4)]
#guard stl "        v4.i8 = trunc v0 i8;\n        v5.i256 = zext v4 i256;\n" "v5" = [(1, .var 5)]
#guard stl "        v4.i1 = lt v0 2.i256;\n        v5.i256 = zext v4 i256;\n" "v5" = [(1, .var 5)]
-- and of a parameter, through an immediate that keeps no pointer (`ptrKeepAt`): an `and` with a mask other than all ones, an `or`
-- or `xor` with an immediate other than `0`; an `or` of class values
#guard stl "        v4.i256 = and v0 255.i256;\n" "v4" = [(1, .var 4)]
#guard stl "        v4.i256 = or 1.i256 v0;\n" "v4" = [(1, .var 4)]
#guard stl "        v4.i256 = xor v0 7.i256;\n" "v4" = [(1, .var 4)]
#guard stl "        v4.i256 = evm_sload 3.i256;\n        v5.i256 = and v0 255.i256;\n        v6.i256 = or v4 v5;\n" "v6" =
  [(1, .var 6)]
-- and a cast of a variable declared at a narrower integer type (`StoFwd.narrowCast`): a `bitcast` of an `i1`
#guard stl "        v4.i1 = lt v0 2.i256;\n        v5.i256 = bitcast v4 i256;\n" "v5" = [(1, .var 5)]
-- not: a parameter (it may be a pointer), an `add` of one, a memory load at `i256` (its cells may hold a pointer), a
-- `ptr_to_int`, a call's result, an `and` of one with all ones, an `or` of one with `0` or with a class value
#guard stl "" "v0" = []
#guard stl "        v4.i256 = add v0 1.i256;\n" "v4" = []
#guard stl "        v4.i256 = mload v9 i256;\n" "v4" = []
#guard stl "        v4.i256 = ptr_to_int v9 i256;\n" "v4" = []
#guard stl "        v4.i256 = and v0 -1.i256;\n" "v4" = []
#guard stl "        v4.i256 = or v0 0.i256;\n" "v4" = []
#guard stl "        v4.i256 = evm_sload 3.i256;\n        v6.i256 = or v4 v0;\n" "v6" = []
#guard stl "        v4.i256 = call %g v0;\n" "v4" = []
-- not: a `bitcast` of a variable declared at `i256`
#guard stl "        v4.i256 = bitcast v0 i256;\n" "v4" = []
-- the class's check: a parameter, a phi, a statement result outside `intInst` or at another type are refused
#guard StoFwd.intOk (· == 4) (pre ("        v4.i256 = mul v0 2.i256;\n" ++ ret))
#guard !StoFwd.intOk (· == 0) (pre ret)
#guard !StoFwd.intOk (· == 4) (pre ("        v4.i256 = add v0 1.i256;\n" ++ ret))
#guard !StoFwd.intOk (· == 4) (pre ("        v4.i256 = mload v9 i256;\n" ++ ret))
#guard !StoFwd.intOk (· == 4) (pre ("        v4.i1 = lt v0 2.i256;\n" ++ ret))
#guard StoFwd.intOk (· == 5) (pre ("        v4.i1 = lt v0 2.i256;\n        v5.i256 = bitcast v4 i256;\n" ++ ret))
#guard !StoFwd.intOk (· == 4) (pre ("        v4.i256 = bitcast v0 i256;\n" ++ ret))
#guard !StoFwd.intOk (· == 5) (pre (j1 ++ "        v5.i256 = phi (1.i256 block0) (v5 block1);\n        br v0 block1 block2;\n    block2:\n" ++ ret))
#guard StoFwd.intOk (StoFwd.classOf true (pre (s0 ++ ret))) (pre (s0 ++ ret))
-- a chain: `v2` forwarded to the stored `5`, stored at slot 1 and loaded back as `v1`, which resolves to `5`
#guard fwd true ("        evm_sstore 0.i256 5.i256;\n        v2.i256 = evm_sload 0.i256;\n        evm_sstore 1.i256 v2;\n" ++
    "        v1.i256 = evm_sload 1.i256;\n" ++ use "v1" ++ ret)
  ("        evm_sstore 0.i256 5.i256;\n        evm_sstore 1.i256 5.i256;\n" ++ use "5.i256" ++ ret) = [(2, .imm 256 5), (1, .imm 256 5)]
-- `resolve`: a chain followed to its end; a list `chainOk` refuses (a cycle, which no scan makes) kept as it is
#guard StoFwd.resolve [(3, .var 2), (2, .var 1), (1, .imm 256 7)] = [(3, .imm 256 7), (2, .imm 256 7), (1, .imm 256 7)]
#guard StoFwd.resolve [(2, .var 1), (1, .var 2)] = [(2, .var 1), (1, .var 2)]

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
-- accepted: allocations in the window once a kept store has run, while the pending slots are immediates
#guard dead ("        evm_sstore 5.i256 v0;\n" ++ w0 ++
    "        v1.*i256 = alloca i256;\n        v2.*i8 = evm_malloc 32.i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        evm_sstore 5.i256 v0;\n        v1.*i256 = alloca i256;\n        v2.*i8 = evm_malloc 32.i256;\n" ++
    "        evm_sstore 0.i256 1.i256;\n" ++ ret)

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
-- refused: an allocation in the window before any kept store has run
#guard !dead (w0 ++ "        v1.*i256 = alloca i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
  ("        v1.*i256 = alloca i256;\n        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: an allocation in the window while a slot operand that is a variable is pending, even after a kept store (at
-- `i256` it may hold a pointer, whose word a new block can change)
#guard !dead ("        evm_sstore 5.i256 v0;\n        evm_sstore v0 v0;\n        v1.*i256 = alloca i256;\n        evm_sstore v0 1.i256;\n" ++ ret)
  ("        evm_sstore 5.i256 v0;\n        v1.*i256 = alloca i256;\n        evm_sstore v0 1.i256;\n" ++ ret)

/-! ## The step's check -/

-- accepted: a storage load forwarded from a load, from a store of a value of the integer class (the step refines where the
-- code owner's account exists: `LoadStore.checkUpdate_sound`), an overwritten store
#guard ls ("        v2.i256 = evm_sload 0.i256;\n" ++ l1 ++ use "v1" ++ ret) ("        v2.i256 = evm_sload 0.i256;\n" ++ use "v2" ++ ret)
#guard ls (s0 ++ l1 ++ use "v1" ++ ret) (s0 ++ use "v4" ++ ret)
#guard ls (w0 ++ "        evm_sstore 0.i256 1.i256;\n" ++ ret) ("        evm_sstore 0.i256 1.i256;\n" ++ ret)
-- refused: a storage load forwarded from a store of a value that may be a pointer (a parameter; a `ptr_to_int`)
#guard !ls (w0 ++ l1 ++ use "v1" ++ ret) (w0 ++ use "v0" ++ ret)
#guard !ls ("        v4.i256 = ptr_to_int v9 i256;\n        evm_sstore 0.i256 v4;\n" ++ l1 ++ use "v1" ++ ret)
  ("        v4.i256 = ptr_to_int v9 i256;\n        evm_sstore 0.i256 v4;\n" ++ use "v4" ++ ret)
/-- `v5 = rhs` of `v4`, the pointer parameter `v9` as an `i256`, stored at slot 0; then (the input) a load of slot 0 used, or (the
    output, `out`) `v5` used. -/
def ptrSt (rhs : String) (out : Bool) : String :=
  s!"        v4.i256 = ptr_to_int v9 i256;\n        v5.i256 = {rhs};\n        evm_sstore 0.i256 v5;\n" ++
    (if out then use "v5" else l1 ++ use "v1") ++ ret
-- of the pointer parameter, through an immediate that keeps no pointer (`StoFwd.ptrKeepAt`): accepted; through one that keeps it
-- (`and` with all ones, `or` and `xor` with `0`): refused
#guard ls (ptrSt "and v4 255.i256" false) (ptrSt "and v4 255.i256" true)
#guard ls (ptrSt "or v4 1.i256" false) (ptrSt "or v4 1.i256" true)
#guard ls (ptrSt "xor 7.i256 v4" false) (ptrSt "xor 7.i256 v4" true)
#guard !ls (ptrSt "and v4 -1.i256" false) (ptrSt "and v4 -1.i256" true)
#guard !ls (ptrSt "or v4 0.i256" false) (ptrSt "or v4 0.i256" true)
#guard !ls (ptrSt "xor 0.i256 v4" false) (ptrSt "xor 0.i256 v4" true)
-- refused: a storage load forwarded from a store across a call (the callee may store the slot)
#guard !ls (s0 ++ "        call %g v0;\n" ++ l1 ++ use "v1" ++ ret) (s0 ++ "        call %g v0;\n" ++ use "v4" ++ ret)
-- across blocks: accepted from a load and from a store; refused across a loop whose body stores the slot
#guard ls (l2 ++ j1 ++ l1 ++ use "v1" ++ ret) (l2 ++ j1 ++ use "v2" ++ ret)
#guard ls (loop "        evm_sstore 1.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 1.i256 v2;\n" ++ ret))
#guard ls (s0 ++ j1 ++ l1 ++ use "v1" ++ ret) (s0 ++ j1 ++ use "v4" ++ ret)
#guard !ls (loop "        evm_sstore 0.i256 v3;\n" ++ ret) (noV3 (loop "        evm_sstore 0.i256 v2;\n" ++ ret))
-- a chain: the load of slot 1 resolves through the forwarded load of slot 0 to the stored `5`
#guard ls ("        evm_sstore 0.i256 5.i256;\n        v2.i256 = evm_sload 0.i256;\n        evm_sstore 1.i256 v2;\n" ++
    "        v1.i256 = evm_sload 1.i256;\n" ++ use "v1" ++ ret)
  ("        evm_sstore 0.i256 5.i256;\n        evm_sstore 1.i256 5.i256;\n" ++ use "5.i256" ++ ret)

end Fe.Sonatina.Stage3.Place.StoTests
