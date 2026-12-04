import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# Tests of `ImmFold.foldOf` on the unary folds

`is_zero` of an immediate, and `zext`, `sext`, `trunc` and `bitcast` of an immediate to an integer type or a pointer type, with the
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

end Fe.Sonatina.Stage3.Place.ImmFold.Tests
