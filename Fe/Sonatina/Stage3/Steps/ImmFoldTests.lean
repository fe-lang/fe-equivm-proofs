import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# Tests of `ImmFold.foldOf` on the unary folds and the hash of words

`is_zero` of an immediate, `zext`, `sext`, `trunc` and `bitcast` of an immediate to an integer type or a pointer type, and `evm_keccak256_words` of immediates, with the
statements built directly (no text), each against the value `H.stepInst` computes (`Fe.Sonatina.H.stepInst` on the empty environment).
-/

namespace Fe.Sonatina.Stage3.Place.ImmFold.Tests

open Fe.Sonatina Fe.Sonatina.H

def st (inst : Inst) (ty : Ty) : HStmt := ⟨[(9, ty)], .base inst⟩

#guard foldOf (st (.isZero (.imm 256 0)) (.int 1)) == some (9, 1, 1)
#guard foldOf (st (.isZero (.imm 256 7)) (.int 1)) == some (9, 1, 0)
#guard foldOf (st (.isZero (.imm 8 0)) (.int 1)) == some (9, 1, 1)
#guard foldOf (st (.cast .zext (.imm 8 200) (.int 256)) (.int 256)) == some (9, 256, 200)
#guard foldOf (st (.cast .sext (.imm 8 200) (.int 256)) (.int 256)) == some (9, 256, 2 ^ 256 - 56)
#guard foldOf (st (.cast .sext (.imm 8 100) (.int 256)) (.int 256)) == some (9, 256, 100)
#guard foldOf (st (.cast .trunc (.imm 256 0x1ff) (.int 8)) (.int 8)) == some (9, 8, 0xff)
#guard foldOf (st (.cast .bitcast (.imm 64 5) (.int 256)) (.int 256)) == some (9, 256, 5)
#guard foldOf (st (.cast .bitcast (.imm 256 5) (.ptr (.int 256))) (.ptr (.int 256))) == some (9, 256, 5)
#guard foldOf (st (.cast .intToPtr (.imm 256 5) (.ptr (.int 256))) (.ptr (.int 256))) == some (9, 256, 5)
-- not folded: a cast the evaluation does not give an integer for, or to a type that is no value, or of a variable
#guard foldOf (st (.cast .ptrToInt (.imm 256 5) (.int 256)) (.int 256)) == none
#guard foldOf (st (.cast .intToPtr (.imm 256 5) (.int 256)) (.int 256)) == none
#guard foldOf (st (.cast .zext (.imm 8 5) (.int 7)) (.int 7)) == none
#guard foldOf (st (.cast .zext (.var 3) (.int 256)) (.int 256)) == none
#guard foldOf (st (.isZero (.var 3)) (.int 1)) == none
#guard foldOf ⟨[(9, .int 1), (10, .int 1)], .base (.isZero (.imm 256 0))⟩ == none
-- the binary folds are as they were
#guard foldOf (st (.bin .add (.imm 256 1) (.imm 256 2)) (.int 256)) == some (9, 256, 3)
#guard foldOf (st (.cmp .lt (.imm 256 1) (.imm 256 2)) (.int 1)) == some (9, 1, 1)

-- `evm_keccak256_words` of immediates: `keccakOfWords` of the words, `i256` (the word of an immediate does not depend on its width)
#guard foldOf (st (.keccakWords [.imm 256 100]) (.int 256)) == some (9, 256, 17385872270140913825666367956517731270094621555228275961425792378517567244498)
#guard foldOf (st (.keccakWords [.imm 256 100, .imm 8 7]) (.int 256)) == some (9, 256, 2755607029049448990916822204642026402588397346677266453856562502590253006354)
#guard foldOf (st (.keccakWords [.imm 8 7, .imm 256 100]) (.int 256)) == some (9, 256, 22467602033876336006389152518198493505785644056443618496860695266637149242441)
-- the hash of no words is the well-known `0xc5d2…a470`
#guard foldOf (st (.keccakWords []) (.int 256)) == some (9, 256, 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470)
-- a variable among the words: no fold
#guard foldOf (st (.keccakWords [.var 3]) (.int 256)) == none
#guard foldOf (st (.keccakWords [.imm 256 100, .var 3]) (.int 256)) == none
#guard foldOf ⟨[(9, .int 256), (10, .int 256)], .base (.keccakWords [.imm 256 100])⟩ == none

end Fe.Sonatina.Stage3.Place.ImmFold.Tests
