import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.BranchPruneTests

/-!
# Tests of the demand rounds (`KbDemand`, `s3/demand`)

`KbDemand.checkFunc [] [] f f'` on hand-written pairs: `f` masks a value, `f'` reads past the mask.  For each consumer row of
`readBits` an accepted pair, and a mutant the check refuses, with the values on which the two differ in a comment; then the pitfalls
of `s3/demand/PLAN.md` §5.  `v0` is a parameter (`i256`, possibly a pointer), `v5` another, `v9` an address.  Last, the pointer case
run in H: a call result that is a pointer, masked to its low byte and stored by `evm_mstore8`, under two addresses of its block.
-/

namespace Fe.Sonatina.Stage3.Place.KbDemand.Tests

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read)

def fn (body : String) : String := "
func private %f(v0.i256, v5.i256, v9.i256) -> i256 {
    block0:
@B@
}
".replace "@B@" body

def check (f f' : String) : Except String Bool := do
  return checkFunc [] [] (← read (fn f)) (← read (fn f'))

def accepts (f f' : String) : Bool :=
  match check f f' with
  | .ok true => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) : Bool :=
  match check f f' with
  | .ok false => true
  | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

/-! ## The consumer rows -/

-- `evm_signextend 0` reads the low byte, its sign bit included
#guard accepts "        v1.i256 = and v0 255.i256;\n        v2.i256 = evm_signextend 0.i256 v1;\n        return v2;"
  "        v2.i256 = evm_signextend 0.i256 v0;\n        return v2;"
-- mutant: a mask of 7 bits under it; `x = 128`: input `signextend 0 0 = 0`, output `signextend 0 128 = 2^256 − 128`
#guard refuses "        v1.i256 = and v0 127.i256;\n        v2.i256 = evm_signextend 0.i256 v1;\n        return v2;"
  "        v2.i256 = evm_signextend 0.i256 v0;\n        return v2;"
-- `shl 128` reads the low 128 bits
#guard accepts
  "        v1.i256 = and v0 340282366920938463463374607431768211455.i256;\n        v2.i256 = shl 128.i256 v1;\n        return v2;"
  "        v2.i256 = shl 128.i256 v0;\n        return v2;"
-- mutant: `shl 120` reads 136 bits; `x = 2^128`: input 0, output `2^248`
#guard refuses
  "        v1.i256 = and v0 340282366920938463463374607431768211455.i256;\n        v2.i256 = shl 120.i256 v1;\n        return v2;"
  "        v2.i256 = shl 120.i256 v0;\n        return v2;"
-- `evm_mstore8` reads the low byte of its value (a call result: maybe a pointer, see the run below)
#guard accepts
  "        v1.i256 = call %g v5;\n        v2.i256 = and v1 255.i256;\n        evm_mstore8 v9 v2;\n        return 0.i256;"
  "        v1.i256 = call %g v5;\n        evm_mstore8 v9 v1;\n        return 0.i256;"
-- mutant: a mask of 7 bits; `x = 128`: input stores 0, output 128
#guard refuses
  "        v1.i256 = call %g v5;\n        v2.i256 = and v1 127.i256;\n        evm_mstore8 v9 v2;\n        return 0.i256;"
  "        v1.i256 = call %g v5;\n        evm_mstore8 v9 v1;\n        return 0.i256;"
-- a partial difference passed on: `or` with another value, read by `trunc` to 8 bits
#guard accepts
  "        v1.i256 = and v0 255.i256;\n        v2.i256 = or v1 v5;\n        v3.i8 = trunc v2 i8;\n        v4.i256 = zext v3 i256;\n        return v4;"
  "        v2.i256 = or v0 v5;\n        v3.i8 = trunc v2 i8;\n        v4.i256 = zext v3 i256;\n        return v4;"
-- mutant: `trunc` to 16 bits; `x = 256`, `v5 = 0`: input 0, output 256
#guard refuses
  "        v1.i256 = and v0 255.i256;\n        v2.i256 = or v1 v5;\n        v3.i16 = trunc v2 i16;\n        v4.i256 = zext v3 i256;\n        return v4;"
  "        v2.i256 = or v0 v5;\n        v3.i16 = trunc v2 i16;\n        v4.i256 = zext v3 i256;\n        return v4;"
-- `not` passes the demand on
#guard accepts
  "        v1.i256 = and v0 255.i256;\n        v2.i256 = not v1;\n        v3.i8 = trunc v2 i8;\n        v4.i256 = zext v3 i256;\n        return v4;"
  "        v2.i256 = not v0;\n        v3.i8 = trunc v2 i8;\n        v4.i256 = zext v3 i256;\n        return v4;"
-- mutant: the result returned whole; `x = 256`: input `2^256 − 1`, output `2^256 − 257`
#guard refuses "        v1.i256 = and v0 255.i256;\n        v2.i256 = not v1;\n        return v2;"
  "        v2.i256 = not v0;\n        return v2;"
-- an undemanded `add` (no use) reads nothing (`demand2` of a zero demand); it runs on any two words
#guard accepts
  "        v1.i256 = and v0 255.i256;\n        v2.i256 = add v1 1.i256;\n        evm_mstore8 v9 v1;\n        return 0.i256;"
  "        v2.i256 = add v0 1.i256;\n        evm_mstore8 v9 v0;\n        return 0.i256;"
-- a chain of masks, each within the demand
#guard accepts
  "        v1.i256 = and v0 65535.i256;\n        v2.i256 = and v1 255.i256;\n        evm_mstore8 v9 v2;\n        return 0.i256;"
  "        evm_mstore8 v9 v0;\n        return 0.i256;"

/-! ## The pitfalls (`PLAN.md` §5) -/

-- P1 carry: `add` read fully; `x = 1`: input `(0 + 255) >> 8 & 1 = 0`, output `(1 + 255) >> 8 & 1 = 1`
#guard refuses
  "        v1.i256 = and v0 256.i256;\n        v2.i256 = add v1 255.i256;\n        v3.i256 = shr 8.i256 v2;\n        v4.i256 = and v3 1.i256;\n        return v4;"
  "        v2.i256 = add v0 255.i256;\n        v3.i256 = shr 8.i256 v2;\n        v4.i256 = and v3 1.i256;\n        return v4;"
-- P2 a comparison: `x = 256`: input `lt 0 256 = 1`, output 0
#guard refuses
  "        v1.i256 = and v0 255.i256;\n        v2.i1 = lt v1 256.i256;\n        v3.i256 = zext v2 i256;\n        return v3;"
  "        v2.i1 = lt v0 256.i256;\n        v3.i256 = zext v2 i256;\n        return v3;"
-- P4 a shift by a variable amount: `v5 = 0`, `x = 2^255`: input `shr 255 0 = 0`, output 1
#guard refuses
  "        v1.i256 = and v0 255.i256;\n        v2.i256 = shl v5 v1;\n        v3.i256 = shr 255.i256 v2;\n        return v3;"
  "        v2.i256 = shl v5 v0;\n        v3.i256 = shr 255.i256 v2;\n        return v3;"
-- P5/P12 a pointer reaching `trunc_nuw` through a partially demanded value, the result undemanded: `x` a pointer, input
-- `trunc_nuw (int) i8` runs, output `trunc_nuw (ptr) i8` is `ub`
#guard refuses
  "        v1.i256 = and v0 255.i256;\n        v2.i8 = trunc_nuw v1 i8;\n        evm_mstore8 v9 v1;\n        return 0.i256;"
  "        v2.i8 = trunc_nuw v0 i8;\n        evm_mstore8 v9 v0;\n        return 0.i256;"
-- P6 a memory address: the output reads at `x`, the input at `and x 255`
#guard refuses "        v1.i256 = and v0 255.i256;\n        v2.i256 = mload v1 i256;\n        return v2;"
  "        v2.i256 = mload v0 i256;\n        return v2;"
-- P6 a call argument and a returned value: read fully
#guard refuses "        v1.i256 = and v0 255.i256;\n        v2.i256 = call %g v1;\n        return v2;"
  "        v2.i256 = call %g v0;\n        return v2;"
#guard refuses "        v1.i256 = and v0 255.i256;\n        return v1;" "        return v0;"
-- P8 the demand outside the mask: `x = 256`: input `shr 8 0 = 0`, output 1
#guard refuses "        v1.i256 = and v0 255.i256;\n        v2.i256 = shr 8.i256 v1;\n        return v2;"
  "        v2.i256 = shr 8.i256 v0;\n        return v2;"
-- P10 a chain checked at every link: `x = 15`: input stores `15 & 240 & 255 = 0`, output 15
#guard refuses
  "        v1.i256 = and v0 240.i256;\n        v2.i256 = and v1 255.i256;\n        evm_mstore8 v9 v2;\n        return 0.i256;"
  "        evm_mstore8 v9 v0;\n        return 0.i256;"

/-- A loop whose phi takes the mask from the latch. -/
def loop (mask phiOp : String) (cond : String) : String := "
func private %f(v0.i256, v5.i256, v9.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = phi (0.i256 block0) (@P@ block1);
        @M@
        @C@
        br v3 block1 block2;

    block2:
        evm_mstore8 v9 v2;
        return 0.i256;
}
".replace "@M@" mask |>.replace "@P@" phiOp |>.replace "@C@" cond

def checkText (f f' : String) : Except String Bool := do
  return checkFunc [] [] (← read f) (← read f')

-- a phi passes the demand on around a loop: the condition reads `v5`, the phi is only stored by byte
#guard checkText (loop "v1.i256 = and v0 255.i256;" "v1" "v3.i1 = lt v5 256.i256;")
  (loop "" "v0" "v3.i1 = lt v5 256.i256;") == .ok true
-- P9 the loop's condition reads the phi fully: `x = 256` on the second iteration: input `lt 0 256 = 1`, output 0
#guard checkText (loop "v1.i256 = and v0 255.i256;" "v1" "v3.i1 = lt v2 256.i256;")
  (loop "" "v0" "v3.i1 = lt v2 256.i256;") == .ok false

/-- The composed checker of `known_bits_simplify` on a demand round. -/
def composed : Except String Bool := do
  return KbAlias.checkFunc false [] [] []
    (← read (fn "        v1.i256 = and v0 255.i256;\n        v2.i256 = evm_signextend 0.i256 v1;\n        return v2;"))
    (← read (fn "        v2.i256 = evm_signextend 0.i256 v0;\n        return v2;"))

#guard composed == .ok true

/-! ## The pointer case, run in H

A call result that is a pointer `ptr 1 5` into a block at address `a`, masked to its low byte (the input: the integer
`(a + 5) mod 2^256 &&& 255`) or not (the output): `evm_mstore8` writes the same byte, for two addresses of the block. -/

open Ethereum Fe Fe.EVM in
def stAt (a : Nat) : H.State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    blocks := #[⟨32, Array.replicate 32 (.byte 0), 64, .malloc⟩, ⟨32, Array.replicate 32 (.byte 0), a, .malloc⟩] }

/-- The byte `evm_mstore8` writes at the start of block 0 when the value is `v`. -/
def stored (a : Nat) (v : H.Val) : Option MByte :=
  let st := stAt a
  let env : HEnv := (({} : HEnv).insert 9 (.ptr 0 0)).insert 2 v
  match H.stepInst ⟨fun _ => none, [], []⟩ default env st (.base (.evm .mstore8 [.var 9, .var 2])) with
  | .ok [] st' => st'.blocks[0]? >>= fun b => b.bytes[0]?
  | _ => none

/-- The input's value: `and (ptr 1 5) 255` at the state. -/
def masked (a : Nat) : Option H.Val := binVal (stAt a) .and (.ptr 1 5) (.int 256 255)

#guard masked 1000 == some (.int 256 237)
#guard (masked 1000).bind (stored 1000) == stored 1000 (.ptr 1 5)
#guard (masked 77777).bind (stored 77777) == stored 77777 (.ptr 1 5)
#guard stored 1000 (.ptr 1 5) == some (.byte 237) && stored 77777 (.ptr 1 5) == some (.byte 214)

end Fe.Sonatina.Stage3.Place.KbDemand.Tests
