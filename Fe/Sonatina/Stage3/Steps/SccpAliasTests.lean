import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `sccp_fold` (`Stage3/Steps/SccpAlias.lean`, `s3/sccp`)

`SccpAlias.checkFunc structs globals f f₂` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by `checkFunc`
and by `whyFunc`, each rejected one rejected by both, for the reason `whyFunc` names.  A text that does not parse, or has no function,
is a failed test, and the shapes of the texts are guarded.  Each accepted pair of the rules is refused under each mutation of its
output: another operand where the alias is, and another statement.

Accepted: a binary operation of two immediates removed, its uses replaced by the constant; a chain (the second folds from the first's
constant); `is_zero`, `zext`, `sext`, `trunc` and `bitcast` of an immediate; a comparison of a value with itself; a fold with a use in a
terminator and in a phi; a `gep` with zero indices made a `bitcast` in the same function; two folds in different blocks, the block of the
first after the block of the second in the list (the aliases are inferred in reverse postorder); a function left as it is; a fold the
output keeps, left as it is.
The identities (R3): `mul x 1` and `shl 0 x` at a narrow width, `mul x 0`, `add x 0`, in both operand orders where the rule has
both; an identity of an operand a fold or another identity gave; `trunc (zext y)`, directly and through `mul (zext y) 1`;
`trunc (sext y)`; `sub x 0`, `or x 0`, `xor x 0`, `and x -1` (at `i64` and at `i256`), `shr 0 x`, `sar 0 x`, `evm_udiv x 1` (at `i64`).
Dead statements and phis the output lacks, aliased or not (SF0): removed.

Rejected: the uses replaced by another constant; the statement removed and its uses left; the uses replaced and the statement kept; a
statement that is not a fold removed (`add x 1`); a fold whose operand is a value that is not a constant; a `gep` made a `bitcast` that
is not zero-index; a changed statement; an input that is not strict SSA.  `mul x 1` and `shl 0 x` at `i256` (a pointer is not its
word); `mul x 1` of a variable of another width; `trunc (zext y)` to a width that is not `y`'s.  The new identities, each under the side
condition it has: `sub 0 x` (the other order), `and x m` with `m` not all ones, `shr 0 x`, `sar 0 x` and `evm_udiv x 1` at `i256`,
`trunc (sext y)` to a width that is not `y`'s.  A dead statement that may be stuck (`udiv`), a dead call, a dead statement whose
result is still named.

The static `const.load` (R2, hop L): the load the output lacks is rewritten to the `bitcast` of its immediate (`rewriteLoads`), which the
aliases take as a fold, and a `sext`, an `add` and a `zext` of it through the fold chain; an element of an array and a field of a struct.
Accepted: the load folded and removed, the `const.ref` and the `const.index` or `const.proj` left; a load the output keeps, left as it
is.  Refused: an index past the array (`ub` in H: `foldLoad` reads no immediate), a load at a type that is not constant data (`*i64`),
a load of a reference that is not static (a parameter), another constant, the load kept with its use replaced; each accepted pair under
the mutations of its output.

The rules of tip C9 (`DESIGN-EXT-CONTROL.md` §4.2), each accepted under the mutations of its output and refused under each side
condition it has: `not` of an immediate (refused: of a value); a mask over a known width, `and (zext y) m` with `m` all ones below
`y`'s width, also wider (refused: a mask that misses a bit of `y`'s width; of a value that is no `zext`); both results of an overflow
operation on immediates, without and with an overflow (refused: of a value; of immediates of different widths); the field of a
make, a value and an immediate (refused: a field that is no operand, `zero.T`); a phi of one operand, directly and through the
folds of its operands (refused: operands that differ).

The identities at `i256` of a value of the integer class (`intIdR`, `StoFwd.intClass`): `mul x 1`, `mul 1 x`, `shl 0 x`, `shr 0 x`,
`sar 0 x` and `evm_udiv x 1`, of an `evm_sload`, a `zext`, an `and` with a mask other than all ones, an `evm_umod` and an `or` of
class values, each accepted under the mutations of its output.  Refused: of an `and` with all ones, an `or` with a parameter, a
`bitcast` and a `ptr_to_int` of a pointer (each may hold a pointer, which the identities do not keep).
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The constant globals of the `const.load` tests: an array and a struct. -/
def globalA : String :=
  "type @p = {i64, i256};\ntype @q = {@p, i256};\nglobal private const [i64; 3] $a = [10, 20, 30];\nglobal private const @p $s = {7, 8};\n"

def readMod (fn : String) : Except String HModule :=
  match H.Parse.parseModule (hdr ++ globalA ++ fn) with
  | .ok m => if m.funcs.isEmpty then .error "no function" else .ok m
  | .error e => .error e

def read (fn : String) : Except String HFunc := (readMod fn).map (·.funcs.headD default)

def stmts (fn : String) : Option (List Nat) :=
  (read fn).toOption.map fun f => f.blocks.flatMap fun b => b.body.length :: []

def run (f f' : String) : Except String (Bool × Option String) := do
  let m ← readMod f
  let f ← read f
  let f' ← read f'
  return (checkFunc m.structs m.globals f f', whyFunc m.structs m.globals f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation of the output: `a ↦ a'` (another operand where the alias is) and `b ↦ b'`
    (another statement); each mutation must change the text. -/
def acceptsMut (f f' : String) (a a' b b' : String) : Bool :=
  accepts f f' && has f' a && has f' b && refuses f (f'.replace a a') && refuses f (f'.replace b b')

/-- The input of a pair with its static loads rewritten (`none` for a text that does not parse). -/
def rewritten (f f' : String) : Option HFunc :=
  match readMod f, read f, read f' with
  | .ok m, .ok f, .ok f' => some (SccpLoad.rewriteLoads m.structs m.globals f f')
  | _, _, _ => none

/-- The aliases `aliasesOf` infers for a pair, its input's static loads rewritten, and whether `wfAXB` accepts them (`none` for a text
    that does not parse). -/
def aliasesB (f f' : String) : Option (List (Nat × Operand) × Bool) :=
  (rewritten f f').bind fun f₁ => (read f').toOption.map fun f' =>
    let L := aliasesOf f₁ f'
    (L, wfAXB f₁ L)

/-- The immediate `foldLoad` reads for `x` at `ty` in the function of the text (`none` for a text that does not parse). -/
def foldB (fn : String) (x : Nat) (ty : Ty) : Option (Option Operand) :=
  match readMod fn, read fn with
  | .ok m, .ok f => some (FoldRules.foldLoad m.structs m.globals (SccpLoad.refsOf m.structs f) x ty)
  | _, _ => none

/-- A function with a block of statements ending in a return of `v9`. -/
def fn (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @B@
        return v9;
}
".replace "@B@" body

/-- The same with the parameter of type `ty` and the result of type `rt`. -/
def fnT (ty rt body : String) : String := (("
func private %f(v0.@T@) -> @R@ {
    block0:
        @B@
        return v9;
}
".replace "@T@" ty).replace "@R@" rt).replace "@B@" body

#guard stmts (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") == some [2]
#guard stmts (fnT "i128" "i64" "v1.i128 = zext v0 i128;
        v9.i64 = trunc v1 i64;") == some [2]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone

/-! ## Folds of immediates -/

-- the constant replaces the uses and the statement goes
#guard accepts (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 3.i256;")
-- a chain: the second folds from the first's constant
#guard accepts (fn "v1.i256 = add 1.i256 2.i256;
        v2.i256 = mul v1 5.i256;
        v9.i256 = add v0 v2;") (fn "v9.i256 = add v0 15.i256;")
-- unary folds and casts
#guard accepts (fn "v1.i1 = is_zero 0.i256;
        v2.i256 = zext v1 i256;
        v9.i256 = add v0 v2;") (fn "v9.i256 = add v0 1.i256;")
#guard accepts (fn "v1.i256 = sext 100.i8 i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 100.i256;")
#guard accepts (fn "v1.i8 = trunc 511.i256 i8;
        v2.i256 = zext v1 i256;
        v9.i256 = add v0 v2;") (fn "v9.i256 = add v0 255.i256;")
#guard accepts (fn "v1.i256 = bitcast 0.i64 i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 0.i256;")
-- a value against itself
#guard accepts (fn "v1.i1 = ne v0 v0;
        v2.i256 = zext v1 i256;
        v9.i256 = add v0 v2;") (fn "v9.i256 = add v0 0.i256;")
-- nothing folds
#guard accepts (fn "v1.i256 = add v0 2.i256;
        v9.i256 = add v0 v1;") (fn "v1.i256 = add v0 2.i256;
        v9.i256 = add v0 v1;")
-- a fold the output keeps, with its use, is left as it is
#guard accepts (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;")

-- a fold read by a phi and by the terminator
def phiUse : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add 1.i256 2.i256;
        v2.i1 = lt v0 v1;
        br v2 block1 block2;
    block1:
        return v1;
    block2:
        v3.i256 = phi (v1 block0);
        return v3;
}
"

def phiUseOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i1 = lt v0 3.i256;
        br v2 block1 block2;
    block1:
        return 3.i256;
    block2:
        v3.i256 = phi (3.i256 block0);
        return v3;
}
"

#guard stmts phiUse == some [2, 0, 0]
#guard acceptsMut phiUse phiUseOut "(3.i256 block0)" "(4.i256 block0)" "lt v0 3.i256" "gt v0 3.i256"
#guard refuses phiUse (phiUseOut.replace "return 3.i256" "return 4.i256")

/-! ## Refused -/

-- an input that is not in strict SSA form (a use before the definition)
#guard rejects "not in strict SSA form" (fn "v9.i256 = add v0 v1;
        v1.i256 = add 1.i256 2.i256;") (fn "v9.i256 = add v0 3.i256;")

#guard rejects "not the input with the folds" (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 4.i256;")
-- the statement removed and its use left
#guard refuses (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 v1;")
-- a statement that is not a fold removed
#guard refuses (fn "v1.i256 = add v0 2.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 2.i256;")
-- a fold of a value that is not a constant
#guard refuses (fn "v1.i256 = add 1.i256 2.i256;
        v2.i256 = mul v0 v1;
        v9.i256 = add v0 v2;") (fn "v9.i256 = add v0 3.i256;")
-- a changed statement
#guard refuses (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = sub v0 3.i256;")
-- the aliases are inferred for the statements the output lacks: one it keeps, with its use replaced, is no fold of this step
#guard refuses (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 3.i256;")

/-! ## The order of the blocks

The aliases are inferred in reverse postorder: a fold in a block the list puts after the block that reads it is found first. -/

def order : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block2;
    block1:
        v3.i256 = add v2 1.i256;
        v4.i256 = add v3 v0;
        return v4;
    block2:
        v2.i256 = add 1.i256 2.i256;
        jump block1;
}
"

def orderOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block2;
    block1:
        v4.i256 = add 4.i256 v0;
        return v4;
    block2:
        jump block1;
}
"

#guard stmts order == some [0, 2, 1]
#guard acceptsMut order orderOut "add 4.i256 v0" "add 3.i256 v0" "jump block1" "jump block2"
#guard aliasesB order orderOut == some ([(2, .imm 256 3), (3, .imm 256 4)], true)

/-! ## Identities (R3) -/

-- `mul x 1` at a narrow width, in both operand orders: the uses of the product are `x`
def mulOne : String := fnT "i128" "i128" "v1.i128 = mul v0 1.i128;
        v9.i128 = add v1 v0;"

def mulOneOut : String := fnT "i128" "i128" "v9.i128 = add v0 v0;"

#guard acceptsMut mulOne mulOneOut "add v0 v0" "add 1.i128 v0" "add v0 v0" "sub v0 v0"
#guard acceptsMut (mulOne.replace "mul v0 1.i128" "mul 1.i128 v0") mulOneOut "add v0 v0" "add 1.i128 v0" "add v0 v0" "sub v0 v0"
-- the product kept with its use replaced: no alias of this step
#guard refuses mulOne (fnT "i128" "i128" "v1.i128 = mul v0 1.i128;
        v9.i128 = add v0 v0;")
-- at `i256` a variable may hold a pointer, which `mul x 1` makes the integer of its word: refused
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v1.i256 = mul v0 1.i256;
        v9.i256 = add v1 v0;") (fnT "i256" "i256" "v9.i256 = add v0 v0;")
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v1.i256 = mul 1.i256 v0;
        v9.i256 = add v1 v0;") (fnT "i256" "i256" "v9.i256 = add v0 v0;")
-- a variable of another width than the immediate
#guard rejects "a statement the output lacks" (fnT "i64" "i128" "v1.i128 = mul v0 1.i128;
        v9.i128 = add v1 v1;") (fnT "i64" "i128" "v9.i128 = add v0 v0;")

-- `mul x 0` is `0`, at every width
def mulZero : String := fnT "i256" "i256" "v1.i256 = mul v0 0.i256;
        v9.i256 = add v1 v0;"

def mulZeroOut : String := fnT "i256" "i256" "v9.i256 = add 0.i256 v0;"

#guard acceptsMut mulZero mulZeroOut "add 0.i256 v0" "add v0 v0" "add 0.i256 v0" "sub 0.i256 v0"
#guard acceptsMut (mulZero.replace "mul v0 0.i256" "mul 0.i256 v0") mulZeroOut "add 0.i256 v0" "add v0 v0" "add 0.i256 v0"
  "sub 0.i256 v0"
#guard acceptsMut (fnT "i8" "i8" "v1.i8 = mul v0 0.i8;
        v9.i8 = add v1 v0;") (fnT "i8" "i8" "v9.i8 = add 0.i8 v0;") "add 0.i8 v0" "add 1.i8 v0" "add 0.i8 v0" "sub 0.i8 v0"

-- `add x 0` and `add 0 x` are `x`, at every width (a pointer stays the pointer)
def addZero : String := fnT "i256" "i256" "v1.i256 = add v0 0.i256;
        v9.i256 = mul v1 v0;"

def addZeroOut : String := fnT "i256" "i256" "v9.i256 = mul v0 v0;"

#guard acceptsMut addZero addZeroOut "mul v0 v0" "mul 0.i256 v0" "mul v0 v0" "sub v0 v0"
#guard acceptsMut (addZero.replace "add v0 0.i256" "add 0.i256 v0") addZeroOut "mul v0 v0" "mul 0.i256 v0" "mul v0 v0" "sub v0 v0"
-- `add x 1` is no identity
#guard refuses (addZero.replace "add v0 0.i256" "add v0 1.i256") addZeroOut

-- `shl 0 x` (a shift by zero) is `x` at a narrow width, and refused at `i256`
def shlZero : String := fnT "i64" "i64" "v1.i64 = shl 0.i64 v0;
        v9.i64 = add v1 v0;"

def shlZeroOut : String := fnT "i64" "i64" "v9.i64 = add v0 v0;"

#guard acceptsMut shlZero shlZeroOut "add v0 v0" "add 0.i64 v0" "add v0 v0" "sub v0 v0"
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v1.i256 = shl 0.i256 v0;
        v9.i256 = add v1 v0;") (fnT "i256" "i256" "v9.i256 = add v0 v0;")

-- an identity of an operand a fold gave (`add v0 v1`, `v1` the constant `0`), and of one an identity gave
def viaFold : String := fn "v1.i256 = add 0.i256 0.i256;
        v2.i256 = add v0 v1;
        v9.i256 = mul v2 v0;"

#guard acceptsMut viaFold (fn "v9.i256 = mul v0 v0;") "mul v0 v0" "mul 0.i256 v0" "mul v0 v0" "sub v0 v0"
#guard aliasesB viaFold (fn "v9.i256 = mul v0 v0;") == some ([(1, .imm 256 0), (2, .var 0)], true)

def viaIdentity : String := fnT "i128" "i128" "v1.i128 = mul v0 1.i128;
        v2.i128 = add v1 0.i128;
        v9.i128 = mul v2 v2;"

#guard acceptsMut viaIdentity (fnT "i128" "i128" "v9.i128 = mul v0 v0;") "mul v0 v0" "mul v0 1.i128" "mul v0 v0" "sub v0 v0"
#guard aliasesB viaIdentity (fnT "i128" "i128" "v9.i128 = mul v0 v0;") == some ([(1, .var 0), (2, .var 0)], true)

/-! ## `trunc (zext y)` (R3) -/

-- `trunc (zext y) iM` with `y` declared `iM` is `y`; the `zext` stays (it is read elsewhere or left to a later pass)
def tz : String := fnT "i64" "i64" "v1.i128 = zext v0 i128;
        v2.i64 = trunc v1 i64;
        v9.i64 = add v2 v0;"

def tzOut : String := fnT "i64" "i64" "v1.i128 = zext v0 i128;
        v9.i64 = add v0 v0;"

#guard acceptsMut tz tzOut "add v0 v0" "add 0.i64 v0" "zext v0 i128" "sext v0 i128"
-- through an identity: `trunc (mul (zext y) 1)`
def tzMul : String := fnT "i64" "i64" "v1.i128 = zext v0 i128;
        v2.i128 = mul v1 1.i128;
        v3.i64 = trunc v2 i64;
        v9.i64 = add v3 v0;"

#guard acceptsMut tzMul tzOut "add v0 v0" "add 0.i64 v0" "zext v0 i128" "sext v0 i128"
#guard aliasesB tzMul tzOut == some ([(2, .var 1), (3, .var 0)], true)
-- `trunc` to a width that is not `y`'s: `trunc (zext y) i32` of an `i64` is not `y`
#guard rejects "a statement the output lacks" (fnT "i64" "i32" "v1.i128 = zext v0 i128;
        v2.i32 = trunc v1 i32;
        v9.i32 = add v2 v2;") (fnT "i64" "i32" "v1.i128 = zext v0 i128;
        v9.i32 = add v0 v0;")
-- a `trunc` of a `sext` (R3, `trunc (sext y)`)
#guard acceptsMut (tz.replace "zext v0 i128" "sext v0 i128") (tzOut.replace "zext v0 i128" "sext v0 i128") "add v0 v0" "add 0.i64 v0"
  "sext v0 i128" "zext v0 i128"
-- the `trunc` kept with its use replaced
#guard refuses tz (fnT "i64" "i64" "v1.i128 = zext v0 i128;
        v2.i64 = trunc v1 i64;
        v9.i64 = add v0 v0;")

/-! ## A static `const.load` (R2) -/

/-- A load of element `idx` of `$a`, and a `sext` of it. -/
def load (idx : String) : String := "
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 @I@.i256;
        v3.i64 = const.load v2;
        v4.i128 = sext v3 i128;
        v9.i128 = add v0 v4;
        return v9;
}
".replace "@I@" idx

/-- The load and the `sext` folded to `k`. -/
def loadOut (idx k : String) : String := ("
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 @I@.i256;
        v9.i128 = add v0 @K@.i128;
        return v9;
}
".replace "@I@" idx).replace "@K@" k

#guard stmts (load "1") == some [5]
#guard foldB (load "1") 2 (.int 64) == some (some (.imm 64 20))
-- the load the output lacks made the `bitcast` of its immediate, the aliases: the load's, and the `sext`'s through the fold chain
#guard ((rewritten (load "1") (loadOut "1" "20")).bind fun f => (f.blocks.headD default).body[2]?) ==
  some ⟨[(3, .int 64)], .base (.cast .bitcast (.imm 64 20) (.int 64))⟩
#guard aliasesB (load "1") (loadOut "1" "20") == some ([(3, .imm 64 20), (4, .imm 128 20)], true)
#guard aliasesB (load "2") (loadOut "2" "30") == some ([(3, .imm 64 30), (4, .imm 128 30)], true)
#guard acceptsMut (load "1") (loadOut "1" "20") "add v0 20.i128" "add v0 21.i128" "const.index v1 1.i256" "const.index v1 2.i256"
#guard acceptsMut (load "2") (loadOut "2" "30") "add v0 30.i128" "add v0 20.i128" "const.ref $a" "const.ref $s"
#guard acceptsMut (load "0") (loadOut "0" "10") "add v0 10.i128" "add v0 0.i128" "add v0 10.i128" "sub v0 10.i128"
-- a load the output keeps, with its uses, is left as it is
#guard accepts (load "1") (load "1")
#guard (rewritten (load "1") (load "1")).map (·.blocks) == (read (load "1")).toOption.map (·.blocks)

-- an `add` and a `zext` of the load through the fold chain
def loadAdd : String := "
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 0.i256;
        v3.i64 = const.load v2;
        v4.i64 = add v3 5.i64;
        v5.i128 = zext v4 i128;
        v9.i128 = add v0 v5;
        return v9;
}
"

def loadAddOut : String := "
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 0.i256;
        v9.i128 = add v0 15.i128;
        return v9;
}
"

#guard acceptsMut loadAdd loadAddOut "add v0 15.i128" "add v0 10.i128" "const.index v1 0.i256" "const.index v1 1.i256"
#guard aliasesB loadAdd loadAddOut == some ([(3, .imm 64 10), (4, .imm 64 15), (5, .imm 128 15)], true)

-- a field of a struct (`const.proj`)
def loadField : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<@p> = const.ref $s;
        v2.constref<i256> = const.proj v1 1.i256;
        v3.i256 = const.load v2;
        v9.i256 = add v0 v3;
        return v9;
}
"

def loadFieldOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.constref<@p> = const.ref $s;
        v2.constref<i256> = const.proj v1 1.i256;
        v9.i256 = add v0 8.i256;
        return v9;
}
"

#guard acceptsMut loadField loadFieldOut "add v0 8.i256" "add v0 7.i256" "const.proj v1 1.i256" "const.proj v1 0.i256"

/-! ### Refused -/

-- an index past the array is `ub` in H: no immediate, the load stays, and the output that lacks it is refused
#guard foldB (load "3") 2 (.int 64) == some none
#guard aliasesB (load "3") (loadOut "3" "0") == some ([], true)
#guard rejects "a const.load the output lacks is not a static load" (load "3") (loadOut "3" "0")
-- another constant
#guard rejects "not the input with the folds" (load "1") (loadOut "1" "30")
-- the load kept, with the use of the `sext` replaced: the `sext` is no fold
#guard refuses (load "1") ("
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 1.i256;
        v3.i64 = const.load v2;
        v9.i128 = add v0 20.i128;
        return v9;
}
")

-- a load at a type that is not constant data (`const.load` is stuck there): no immediate
def loadPtr : String := "
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<*i64> = const.ref $a;
        v3.*i64 = const.load v1;
        v4.i256 = ptr_to_int v3 i256;
        v9.i128 = add v0 0.i128;
        return v9;
}
"

#guard foldB loadPtr 1 (.ptr (.int 64)) == some none
#guard rejects "a const.load the output lacks is not a static load" loadPtr ("
func private %f(v0.i128) -> i128 {
    block0:
        v1.constref<*i64> = const.ref $a;
        v9.i128 = add v0 0.i128;
        return v9;
}
")

-- a load of a reference that is not static (a parameter)
def loadParam : String := "
func private %f(v0.i128, v1.constref<[i64; 3]>) -> i128 {
    block0:
        v2.constref<i64> = const.index v1 1.i256;
        v3.i64 = const.load v2;
        v4.i128 = sext v3 i128;
        v9.i128 = add v0 v4;
        return v9;
}
"

#guard foldB loadParam 2 (.int 64) == some none
#guard rejects "a const.load the output lacks is not a static load" loadParam ("
func private %f(v0.i128, v1.constref<[i64; 3]>) -> i128 {
    block0:
        v2.constref<i64> = const.index v1 1.i256;
        v9.i128 = add v0 20.i128;
        return v9;
}
")

/-! ## With a `gep` made a `bitcast` -/

def withGep (g : String) : String := "
func private %f(v0.*i256) -> i256 {
    block0:
        v1.i256 = add 4.i256 4.i256;
        @G@
        v3.i256 = mload v2 i256;
        v9.i256 = add v3 v1;
        return v9;
}
".replace "@G@" g

#guard accepts (withGep "v2.*i256 = gep v0 0.i64;") ("
func private %f(v0.*i256) -> i256 {
    block0:
        v2.*i256 = bitcast v0 *i256;
        v3.i256 = mload v2 i256;
        v9.i256 = add v3 8.i256;
        return v9;
}
")
-- a `gep` with a nonzero index made a `bitcast`
#guard refuses (withGep "v2.*i256 = gep v0 1.i64;") ("
func private %f(v0.*i256) -> i256 {
    block0:
        v2.*i256 = bitcast v0 *i256;
        v3.i256 = mload v2 i256;
        v9.i256 = add v3 8.i256;
        return v9;
}
")

/-! ## `evm_keccak256_words` of immediates

`H.stepInst` gives the 256-bit hash of the words (`keccakOfWords`: each word as 32 big-endian bytes), whatever the state, so a
statement whose words are all immediates (or aliased to immediates) is a fold.  The constants below are `keccakOfWords` of the
words: `[100]`, `[100, 7]`, `[7, 100]` and `[7]` (written signed, as the text syntax has it: that of `[7]` is above `2^255`) (and, in `ImmFoldTests`, `[]`, the well-known `0xc5d2…a470`).  Refused: the hash of a
variable (not a constant), another constant, the constant of other words (another count, another order). -/

def kec1 : String := fn "v1.i256 = evm_keccak256_words 100.i256;
        v9.i256 = add v0 v1;"

def kec1Out : String := fn "v9.i256 = add v0 17385872270140913825666367956517731270094621555228275961425792378517567244498.i256;"

#guard acceptsMut kec1 kec1Out "17385872270140913825666367956517731270094621555228275961425792378517567244498.i256" "17385872270140913825666367956517731270094621555228275961425792378517567244499.i256" "add v0" "sub v0"
#guard aliasesB kec1 kec1Out == some ([(1, .imm 256 17385872270140913825666367956517731270094621555228275961425792378517567244498)], true)
-- two words, in order; the width of an immediate does not matter, its word does
def kec2 : String := fn "v1.i256 = evm_keccak256_words 100.i256 7.i8;
        v9.i256 = add v0 v1;"

#guard acceptsMut kec2 (fn "v9.i256 = add v0 2755607029049448990916822204642026402588397346677266453856562502590253006354.i256;") "2755607029049448990916822204642026402588397346677266453856562502590253006354.i256" "2755607029049448990916822204642026402588397346677266453856562502590253006355.i256" "add v0" "sub v0"
-- another count: the hash of `[100]` where the input hashes `[100, 7]`, and `[100, 7]` where it hashes `[100]`
#guard rejects "not the input with the folds" kec2 (fn "v9.i256 = add v0 17385872270140913825666367956517731270094621555228275961425792378517567244498.i256;")
#guard rejects "not the input with the folds" kec1 (fn "v9.i256 = add v0 2755607029049448990916822204642026402588397346677266453856562502590253006354.i256;")
-- another order, and another word
#guard rejects "not the input with the folds" kec2 (fn "v9.i256 = add v0 22467602033876336006389152518198493505785644056443618496860695266637149242441.i256;")
#guard rejects "not the input with the folds" kec2 (fn "v9.i256 = add v0 -40515948540925020973265170959111588746623062155340076979737421334906745207160.i256;")
-- a chain: the word is the constant an earlier fold gave
#guard accepts (fn "v2.i256 = add 99.i256 1.i256;
        v1.i256 = evm_keccak256_words v2;
        v9.i256 = add v0 v1;") kec1Out
-- the hash of a variable is no constant, alone or beside an immediate
#guard rejects "a statement the output lacks" (fn "v1.i256 = evm_keccak256_words v0;
        v9.i256 = add v0 v1;") kec1Out
#guard rejects "a statement the output lacks" (fn "v1.i256 = evm_keccak256_words v0 7.i256;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 -40515948540925020973265170959111588746623062155340076979737421334906745207160.i256;")
#guard rejects "a statement the output lacks" (fn "v2.i256 = add v0 1.i256;
        v1.i256 = evm_keccak256_words v2;
        v9.i256 = add v0 v1;") kec1Out
-- the statement removed and its use left, the statement kept with its use replaced, a changed statement
#guard refuses kec1 (fn "v9.i256 = add v0 v1;")
#guard refuses kec1 (fn "v1.i256 = evm_keccak256_words 100.i256;
        v9.i256 = add v0 17385872270140913825666367956517731270094621555228275961425792378517567244498.i256;")
#guard refuses kec1 (fn "v9.i256 = sub v0 17385872270140913825666367956517731270094621555228275961425792378517567244498.i256;")
-- left as it is: the hash is not folded
#guard accepts kec1 kec1

/-! ## The identities of SF1 -/

/-- `v1 = <rhs>` of the parameter, read by `v9 = add v1 v0`, at the type `ty`; the output reads `v0` for `v1`. -/
def ident (ty rhs : String) : String := (fnT ty ty "v1.@T@ = @R@;
        v9.@T@ = add v1 v0;").replace "@T@" ty |>.replace "@R@" rhs

def identOut (ty : String) : String := fnT ty ty "v9.@T@ = add v0 v0;" |>.replace "@T@" ty

-- `sub x 0`, `or x 0`, `xor x 0` and `and x -1` at every width (a pointer is kept)
#guard acceptsMut (ident "i256" "sub v0 0.i256") (identOut "i256") "add v0 v0" "add 0.i256 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i64" "sub v0 0.i64") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i256" "or v0 0.i256") (identOut "i256") "add v0 v0" "add 0.i256 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i256" "or 0.i256 v0") (identOut "i256") "add v0 v0" "add 0.i256 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i64" "xor v0 0.i64") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i256" "xor 0.i256 v0") (identOut "i256") "add v0 v0" "add 0.i256 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i256" "and v0 -1.i256") (identOut "i256") "add v0 v0" "add 0.i256 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i64" "and -1.i64 v0") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i1" "and v0 1.i1") (identOut "i1") "add v0 v0" "add 0.i1 v0" "add v0 v0" "mul v0 v0"
-- `shr 0 x`, `sar 0 x` and `evm_udiv x 1` below 256 bits
#guard acceptsMut (ident "i64" "shr 0.i64 v0") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i64" "sar 0.i64 v0") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
#guard acceptsMut (ident "i64" "evm_udiv v0 1.i64") (identOut "i64") "add v0 v0" "add 0.i64 v0" "add v0 v0" "mul v0 v0"
-- refused, one per side condition: the other operand order of `sub`, a mask that is not all ones, the shifts and the division at
-- `i256` (a pointer is not its word), an immediate of another width than the variable
#guard rejects "a statement the output lacks" (ident "i64" "sub 0.i64 v0") (identOut "i64")
#guard rejects "a statement the output lacks" (ident "i64" "and v0 -2.i64") (identOut "i64")
#guard rejects "a statement the output lacks" (ident "i256" "shr 0.i256 v0") (identOut "i256")
#guard rejects "a statement the output lacks" (ident "i256" "sar 0.i256 v0") (identOut "i256")
#guard rejects "a statement the output lacks" (ident "i256" "evm_udiv v0 1.i256") (identOut "i256")
#guard rejects "a statement the output lacks" (ident "i64" "evm_udiv v0 2.i64") (identOut "i64")
#guard refuses (fnT "i64" "i128" "v1.i128 = zext v0 i128;
        v2.i128 = or v1 0.i64;
        v9.i128 = add v2 v1;") (fnT "i64" "i128" "v1.i128 = zext v0 i128;
        v9.i128 = add v1 v1;")

-- `trunc (sext y)` to a width that is not `y`'s, and of a `sext` of an `i256`
#guard rejects "a statement the output lacks" (fnT "i64" "i32" "v1.i128 = sext v0 i128;
        v2.i32 = trunc v1 i32;
        v9.i32 = add v2 v2;") (fnT "i64" "i32" "v1.i128 = sext v0 i128;
        v9.i32 = add v0 v0;")
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v1.i256 = sext v0 i256;
        v2.i256 = trunc v1 i256;
        v9.i256 = add v2 v0;") (fnT "i256" "i256" "v1.i256 = sext v0 i256;
        v9.i256 = add v0 v0;")

/-! ## Dead statements and phis (SF0)

The output lacks a statement or a phi no rule aliases: the check removes every statement and phi whose results the output does not
name, and `AdceH` checks that each is removable and named nowhere in what is left. -/

-- a dead statement and a dead fold, neither aliased
#guard accepts (fn "v1.i256 = add v0 2.i256;
        v2.i1 = is_zero v1;
        v9.i256 = add v0 3.i256;") (fn "v9.i256 = add v0 3.i256;")
-- a fold whose uses are replaced, and a dead statement that read it
#guard acceptsMut (fn "v1.i256 = add 1.i256 2.i256;
        v2.i256 = mul v0 v1;
        v9.i256 = add v0 v1;") (fn "v9.i256 = add v0 3.i256;") "add v0 3.i256" "add v0 4.i256" "add v0 3.i256" "sub v0 3.i256"
-- a dead phi
def deadPhi : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;
    block1:
        jump block2;
    block2:
        v2.i256 = phi (v0 block0) (5.i256 block1);
        v9.i256 = add v0 1.i256;
        return v9;
}
"

#guard accepts deadPhi (deadPhi.replace "        v2.i256 = phi (v0 block0) (5.i256 block1);\n" "")
-- refused: a dead statement that may be stuck (a generic division), a dead call, a dead statement whose result is still named
#guard rejects "a statement the output lacks" (fn "v1.i256 = udiv v0 2.i256;
        v9.i256 = add v0 3.i256;") (fn "v9.i256 = add v0 3.i256;")
#guard rejects "a statement the output lacks" (fn "v1.i256 = call %f v0;
        v9.i256 = add v0 3.i256;") (fn "v9.i256 = add v0 3.i256;")
#guard refuses (fn "v1.i256 = add v0 2.i256;
        v9.i256 = add v1 3.i256;") (fn "v9.i256 = add v1 3.i256;")

/-! ## The rules of tip C9 -/

-- `not` of an immediate: its complement at its width (`-6.i8` is the word 250)
#guard acceptsMut (fnT "i8" "i8" "v1.i8 = not 5.i8;
        v9.i8 = add v0 v1;") (fnT "i8" "i8" "v9.i8 = add v0 -6.i8;") "-6.i8" "-5.i8" "add v0 -6.i8" "sub v0 -6.i8"
#guard aliasesB (fnT "i8" "i8" "v1.i8 = not 5.i8;
        v9.i8 = add v0 v1;") (fnT "i8" "i8" "v9.i8 = add v0 -6.i8;") == some ([(1, .imm 8 250)], true)
#guard rejects "a statement the output lacks" (fnT "i8" "i8" "v1.i8 = not v0;
        v9.i8 = add v0 v1;") (fnT "i8" "i8" "v9.i8 = add v0 -6.i8;")

-- a mask over a known width: `and (zext y) m` is the `zext` when `m` is all ones below `y`'s width
def maskIn (m : String) : String := fnT "i8" "i256" s!"v1.i256 = zext v0 i256;
        v2.i256 = and v1 {m};
        v9.i256 = add v2 v1;"
def maskOut : String := fnT "i8" "i256" "v1.i256 = zext v0 i256;
        v9.i256 = add v1 v1;"
#guard acceptsMut (maskIn "255.i256") maskOut "add v1 v1" "add v2 v1" "add v1 v1" "sub v1 v1"
#guard accepts (maskIn "65535.i256") maskOut
#guard aliasesB (maskIn "255.i256") maskOut == some ([(2, .var 1)], true)
#guard rejects "a statement the output lacks" (maskIn "127.i256") maskOut
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v2.i256 = and v0 255.i256;
        v9.i256 = add v2 v0;") (fnT "i256" "i256" "v9.i256 = add v0 v0;")

-- both results of an overflow operation on immediates: without an overflow, and with one
def ovfIn (op a b : String) : String := fnT "i32" "i32" s!"(v1.i32, v2.i1) = {op} {a} {b};
        v3.i32 = zext v2 i32;
        v9.i32 = add v1 v3;"
#guard acceptsMut (ovfIn "usubo" "32.i32" "10.i32") (fnT "i32" "i32" "v9.i32 = add 22.i32 0.i32;")
  "add 22.i32 0.i32" "add 23.i32 0.i32" "add 22.i32 0.i32" "add 22.i32 1.i32"
#guard acceptsMut (ovfIn "usubo" "10.i32" "32.i32") (fnT "i32" "i32" "v9.i32 = add -22.i32 1.i32;")
  "add -22.i32 1.i32" "add -22.i32 0.i32" "add -22.i32 1.i32" "add 22.i32 1.i32"
#guard rejects "a statement the output lacks" (ovfIn "uaddo" "v0" "10.i32") (fnT "i32" "i32" "v9.i32 = add 10.i32 0.i32;")
#guard rejects "a statement the output lacks" (fnT "i32" "i32" "(v1.i32, v2.i1) = uaddo 1.i32 2.i64;
        v3.i32 = zext v2 i32;
        v9.i32 = add v1 v3;") (fnT "i32" "i32" "v9.i32 = add 3.i32 0.i32;")

-- the field of a make: a value and an immediate
def makeIn (k : String) : String := fn s!"v1.@p = agg.make @p 5.i64 v0;
        v2.i64 = extract_value v1 0.i256;
        v3.i256 = extract_value v1 1.i256;
        v4.i64 = add v2 {k}.i64;
        v9.i256 = add v3 v0;"
def makeOut (k : String) : String := fn s!"v1.@p = agg.make @p 5.i64 v0;
        v4.i64 = add 5.i64 {k}.i64;
        v9.i256 = add v0 v0;"
#guard acceptsMut (makeIn "1") (makeOut "1") "add v0 v0" "add v1 v0" "add 5.i64 1.i64" "add 6.i64 1.i64"
#guard aliasesB (makeIn "1") (makeOut "1") == some ([(2, .imm 64 5), (3, .var 0)], true)
#guard rejects "a statement the output lacks" (fn "v1.@q = agg.make @q zero.@p v0;
        v3.@p = extract_value v1 0.i256;
        v4.i256 = extract_value v3 1.i256;
        v9.i256 = add v4 v0;") (fn "v1.@q = agg.make @q zero.@p v0;
        v9.i256 = add 0.i256 v0;")

-- a phi of one operand: directly, and through the folds of its operands
def phiOne (a b : String) : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;
    block1:
        v2.i256 = add 32.i256 {a};
        jump block3;
    block2:
        v3.i256 = add 32.i256 {b};
        jump block3;
    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        v5.i256 = phi (7.i256 block1) (7.i256 block2);
        v6.i256 = add v4 v5;
        v9.i256 = add v6 v0;
        return v9;
}
"
def phiOneOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;
    block1:
        jump block3;
    block2:
        jump block3;
    block3:
        v9.i256 = add 71.i256 v0;
        return v9;
}
"
#guard acceptsMut (phiOne "32.i256" "32.i256") phiOneOut "add 71.i256 v0" "add 72.i256 v0" "add 71.i256 v0" "sub 71.i256 v0"
#guard (aliasesB (phiOne "32.i256" "32.i256") phiOneOut).map (fun p => (p.1.length, p.1.lookup 4, p.1.lookup 5, p.2)) ==
  some (5, some (.imm 256 64), some (.imm 256 7), true)
#guard rejects "a statement the output lacks" (phiOne "32.i256" "33.i256") phiOneOut

/-! ## Identities at `i256` of an integer (I256-local) -/

/-- `v1 = d` of the parameter of type `pt`, then `v2 = rhs` (of `v1`), read by `v9 = add v2 v1`; the output reads `v1` for `v2`. -/
def intIn (pt d rhs : String) : String := fnT pt "i256" s!"v1.i256 = {d};
        v2.i256 = {rhs};
        v9.i256 = add v2 v1;"
def intOut (pt d : String) : String := fnT pt "i256" s!"v1.i256 = {d};
        v9.i256 = add v1 v1;"
/-- The pair of `intIn`, accepted under the mutations of its output. -/
def intAcc (pt d rhs : String) : Bool :=
  acceptsMut (intIn pt d rhs) (intOut pt d) "add v1 v1" "add v0 v1" "add v1 v1" "sub v1 v1"

-- each identity, of each kind of the class
#guard intAcc "i256" "evm_sload v0" "mul v1 1.i256"
#guard intAcc "i8" "zext v0 i256" "mul 1.i256 v1"
#guard intAcc "i256" "and v0 255.i256" "shl 0.i256 v1"
#guard intAcc "i256" "evm_umod v0 7.i256" "shr 0.i256 v1"
#guard intAcc "i256" "and 65535.i256 v0" "sar 0.i256 v1"
#guard intAcc "i256" "evm_sload v0" "evm_udiv v1 1.i256"
#guard aliasesB (intIn "i256" "evm_sload v0" "mul v1 1.i256") (intOut "i256" "evm_sload v0") == some ([(2, .var 1)], true)
-- an `or` of class values
def orIn : String := fnT "i8" "i256" "v1.i256 = zext v0 i256;
        v3.i256 = evm_sload v1;
        v4.i256 = or v1 v3;
        v2.i256 = sar 0.i256 v4;
        v9.i256 = add v2 v4;"
def orOut : String := fnT "i8" "i256" "v1.i256 = zext v0 i256;
        v3.i256 = evm_sload v1;
        v4.i256 = or v1 v3;
        v9.i256 = add v4 v4;"
#guard acceptsMut orIn orOut "add v4 v4" "add v3 v4" "add v4 v4" "sub v4 v4"
-- refused: of an `and` with all ones, an `or` with a parameter, a `bitcast` and a `ptr_to_int` of a pointer
#guard rejects "a statement the output lacks" (intIn "i256" "and v0 -1.i256" "mul v1 1.i256") (intOut "i256" "and v0 -1.i256")
#guard rejects "a statement the output lacks" (intIn "i256" "or v0 v0" "mul v1 1.i256") (intOut "i256" "or v0 v0")
#guard rejects "a statement the output lacks" (fnT "i256" "i256" "v3.i256 = evm_sload v0;
        v1.i256 = or v3 v0;
        v2.i256 = mul v1 1.i256;
        v9.i256 = add v2 v1;") (fnT "i256" "i256" "v3.i256 = evm_sload v0;
        v1.i256 = or v3 v0;
        v9.i256 = add v1 v1;")
#guard rejects "a statement the output lacks" (intIn "*i256" "bitcast v0 i256" "mul v1 1.i256") (intOut "*i256" "bitcast v0 i256")
#guard rejects "a statement the output lacks" (intIn "*i256" "ptr_to_int v0 i256" "evm_udiv v1 1.i256")
  (intOut "*i256" "ptr_to_int v0 i256")

end Fe.Sonatina.Stage3.Place.SccpAlias.Tests
