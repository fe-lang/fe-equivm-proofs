import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.BranchPruneTests

/-!
# Tests of the sign extensions the known bits make identities (`KbBits`, `KbAlias`, class C of `s3/kb-left`)

`KbAlias.checkFunc false [] [] [] f f'` on hand-written pairs in the IR text syntax, after `storage_packing`'s `Edges`: a byte is
packed, `x = and (or (and y ~0xff) 1) 0xff`, then sign-extended from byte 0; the known bits say `x` is the integer `1`, so
`evm_signextend 0 x` is `x`.  Accepted: the sign extension removed and its use given `x`.  Refused, one mutant per side condition:
bit 7 of `x` not known zero (`or` with `0x81`), an operand with no claim (a parameter), a claim made in another block (the claims
start empty at each block), a byte index of `31`.  The claims themselves are tested directly (`kTake`): an `and` with the full mask
claims nothing (it keeps a pointer), an `or` with `0` neither.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.BitsTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.KbBits Fe.Sonatina.Steps.Schemas
open Fe.Sonatina.Stage3.Place.BranchPrune.Tests (read)

/-- `known_bits_simplify`'s check of a pair, and its diagnostic. -/
def kb (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc false [] [] [] f f', whyFunc false [] [] [] f f')

def accepts (f f' : String) : Bool :=
  match kb f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) : Bool :=
  match kb f f' with
  | .ok (false, some _) => true
  | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

/-- The packed byte `v4` (`@P@` the `or`'s immediate), sign-extended from byte `@B@` of the operand `@X@` into `v5`, which `v6`
    uses. -/
def packed (orImm b x : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_sload 1.i256;
        v2.i256 = and v1 -256.i256;
        v3.i256 = or v2 @P@.i256;
        v4.i256 = and v3 255.i256;
        v5.i256 = evm_signextend @B@.i256 @X@;
        v6.i256 = sub 0.i256 v5;
        return v6;
}
".replace "@P@" orImm |>.replace "@B@" b |>.replace "@X@" x

/-- `packed` with the sign extension removed and its use given `@X@`. -/
def unpacked (orImm x : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_sload 1.i256;
        v2.i256 = and v1 -256.i256;
        v3.i256 = or v2 @P@.i256;
        v4.i256 = and v3 255.i256;
        v6.i256 = sub 0.i256 @X@;
        return v6;
}
".replace "@P@" orImm |>.replace "@X@" x

-- `v4` is the integer `1`: bit 7 and above are zero
#guard accepts (packed "1" "0" "v4") (unpacked "1" "v4")
-- `v4` is `0x81`: bit 7 is one, `evm_signextend 0 v4` is `2 ^ 256 - 127`
#guard refuses (packed "129" "0" "v4") (unpacked "129" "v4")
-- a parameter: no claim
#guard refuses (packed "1" "0" "v0") (unpacked "1" "v0")
-- byte index 31: not claimed (`sextOk` takes `b < 31`)
#guard refuses (packed "1" "31" "v4") (unpacked "1" "v4")

/-- The byte packed in `block0`, sign-extended in `block1`: the claims start empty at each block. -/
def twoBlocks (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_sload 1.i256;
        v2.i256 = and v1 -256.i256;
        v3.i256 = or v2 1.i256;
        v4.i256 = and v3 255.i256;
        jump block1;

    block1:
        @B@
}
".replace "@B@" body

#guard refuses (twoBlocks "v5.i256 = evm_signextend 0.i256 v4;
        v6.i256 = sub 0.i256 v5;
        return v6;") (twoBlocks "v6.i256 = sub 0.i256 v4;
        return v6;")

/-! ## The claims -/

/-- The claims before statement `k` of `block0` of `packed orImm "0" "v4"` with the statement `v2 = @S@`. -/
def kAt (s : String) (k : Nat) : Option KFacts := do
  let f ← (read ((packed "1" "0" "v4").replace "and v1 -256.i256" s)).toOption
  let blk ← f.block? 0
  return kTake blk k

-- `v2`'s bits 0..7 known zero, `v3` adds bit 0, `v4` is exactly `1`
#guard (kAt "and v1 -256.i256" 2).bind (·.lookup 2) == some ⟨255, 0⟩
#guard (kAt "and v1 -256.i256" 3).bind (·.lookup 3) == some ⟨254, 1⟩
#guard (kAt "and v1 -256.i256" 4).bind (·.lookup 4) == some (KB.exact 1)
-- the full mask keeps a pointer: no claim of `v2`, and then none of `v3` (`or` of `1` claims bit 0 only)
#guard (kAt "and v1 -1.i256" 2).bind (·.lookup 2) == none
#guard (kAt "and v1 -1.i256" 3).bind (·.lookup 3) == some ⟨0, 1⟩
-- `or` with `0` keeps a pointer: no claim
#guard (kAt "or v1 0.i256" 2).bind (·.lookup 2) == none

end Fe.Sonatina.Stage3.Place.KbAlias.BitsTests
