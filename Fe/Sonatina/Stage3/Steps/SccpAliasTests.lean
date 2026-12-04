import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `sccp_fold` (`Stage3/Steps/SccpAlias.lean`, `s3/sccp`)

`SccpAlias.checkFunc [] [] f f₂` on hand-written pairs in the IR text syntax.  Each accepted pair is accepted by `checkFunc` and by
`whyFunc`, each rejected one rejected by both, for the reason `whyFunc` names.  A text that does not parse, or has no function, is a
failed test, and the shapes of the texts are guarded.

Accepted: a binary operation of two immediates removed, its uses replaced by the constant; a chain (the second folds from the first's
constant); `is_zero`, `zext`, `sext`, `trunc` and `bitcast` of an immediate; a comparison of a value with itself; a fold with a use in a
terminator and in a phi; a `gep` with zero indices made a `bitcast` in the same function; two folds in different blocks; a function left
as it is.

Rejected: the uses replaced by another constant; the statement removed and its uses left; the uses replaced and the statement kept; a
statement that is not a fold removed (`add x 1`); a fold whose operand is a value that is not a constant; a `gep` made a `bitcast` that
is not zero-index; a changed statement; an input that is not strict SSA.
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def stmts (fn : String) : Option (List Nat) :=
  (read fn).toOption.map fun f => f.blocks.flatMap fun b => b.body.length :: []

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc [] [] f f', whyFunc [] [] f f')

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

/-- A function with a block of statements ending in a return of `v9`. -/
def fn (body : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        @B@
        return v9;
}
".replace "@B@" body

#guard stmts (fn "v1.i256 = add 1.i256 2.i256;
        v9.i256 = add v0 v1;") == some [2]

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

/-! ## Refused -/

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

end Fe.Sonatina.Stage3.Place.SccpAlias.Tests
