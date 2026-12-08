import Fe.Sonatina.Stage3.Steps.BrCanonX
import Fe.Sonatina.H.Parse

/-!
# Tests of BC1 (`Stage3/Steps/BrCanonX.lean`, tip C6)

`BrCanonX.checkFunc S f f'` on hand-written pairs in the IR text syntax; each accepted pair is accepted by `whyFunc` too, each refused
one refused by both, for the reason it names.

Accepted: `BrCanon`'s three shapes (`ne x y` to `eq x y`, `ne x 0` to `is_zero x`, `eq x 1.i1` to `x`) and the shapes the corpus has
(`eq x 0` read through `is_zero` to `is_zero x` with the targets swapped, at `i256` and at `i64`; `is_zero` of an `i1` stripped; `not` of
an `i1` stripped; `le a b` to `gt a b` swapped; `ge 0 x` and `lt 0 x`; a condition defined in another block); the function left as it is.

Refused, one per side condition: the targets swapped where the polarity is the same; the same targets where it differs; another atom
(the operands of a comparison swapped); a new statement that is not a comparison, `is_zero` or `not`; a new condition not in scope at
the end of the block; `eq x 1.i8` read as `x` (not an `i1` literal); `not x` of an `i8` stripped; the old comparison removed while still
used; another statement changed; an input not in SSA form (`hPre`).
-/

namespace Fe.Sonatina.Stage3.Place.BrCanonX.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def readMod (fn : String) : HModule :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => m
  | .error e => panic! e

def fn (text : String) : HFunc := ((readMod text).funcs.head?).getD default

def run (pre post : String) : Bool × Option String :=
  let S : HSection := ⟨readMod post, "f", []⟩
  (checkFunc S (fn pre) (fn post), whyFunc S (fn pre) (fn post))

def accepts (pre post : String) : Bool :=
  match run pre post with
  | (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def rejects (why pre post : String) : Bool :=
  match run pre post with
  | (false, some w) => (w.splitOn why).length > 1 || dbgTrace s!"expected {repr why}, got {repr w}" fun _ => false
  | r => dbgTrace s!"expected {repr why}, got {repr r}" fun _ => false

/-- A function of `v0 : T` and `v1 : T` whose block 0 has the statements `body` and ends in `br cnd block1 block2` (`term`). -/
def br (ty body term : String) : String := (("
func private %f(v0.@T@, v1.@T@) -> i256 {
    block0:
@B@
        @R@;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
".replace "@T@" ty).replace "@B@" body).replace "@R@" term

/-! ## `BrCanon`'s shapes -/

#guard accepts (br "i256" "        v2.i1 = ne v0 v1;" "br v2 block1 block2") (br "i256" "        v3.i1 = eq v0 v1;" "br v3 block2 block1")
#guard accepts (br "i256" "        v2.i1 = ne v0 0.i256;" "br v2 block1 block2")
  (br "i256" "        v3.i1 = is_zero v0;" "br v3 block2 block1")
#guard accepts (br "i1" "        v2.i1 = eq v0 1.i1;" "br v2 block1 block2") (br "i1" "" "br v0 block1 block2")
#guard accepts (br "i256" "        v2.i1 = ne v0 v1;" "br v2 block1 block2") (br "i256" "        v2.i1 = ne v0 v1;" "br v2 block1 block2")

/-! ## The corpus's shapes -/

-- `eq x 0` read through `is_zero`, to `is_zero x` swapped, at `i256` and at `i64` (`BrCanon` refuses the narrow one)
#guard accepts (br "i256" "        v2.i1 = eq v0 0.i256;\n        v3.i1 = is_zero v2;" "br v3 block1 block2")
  (br "i256" "        v4.i1 = is_zero v0;" "br v4 block2 block1")
#guard accepts (br "i64" "        v2.i1 = eq v0 0.i64;\n        v3.i1 = is_zero v2;" "br v3 block1 block2")
  (br "i64" "        v4.i1 = is_zero v0;" "br v4 block2 block1")
#guard accepts (br "i64" "        v2.i1 = ne v0 0.i64;" "br v2 block1 block2") (br "i64" "        v3.i1 = is_zero v0;" "br v3 block2 block1")
-- `is_zero` and `not` of an `i1` stripped
#guard accepts (br "i1" "        v2.i1 = is_zero v0;" "br v2 block1 block2") (br "i1" "" "br v0 block2 block1")
#guard accepts (br "i1" "        v2.i1 = not v0;" "br v2 block1 block2") (br "i1" "" "br v0 block2 block1")
-- an inverted comparison, and comparisons with `0` on the left
#guard accepts (br "i256" "        v2.i1 = le v0 v1;" "br v2 block1 block2") (br "i256" "        v3.i1 = gt v0 v1;" "br v3 block2 block1")
#guard accepts (br "i256" "        v2.i1 = sge v0 v1;" "br v2 block1 block2") (br "i256" "        v3.i1 = slt v0 v1;" "br v3 block2 block1")
#guard accepts (br "i256" "        v2.i1 = ge 0.i256 v0;" "br v2 block1 block2") (br "i256" "        v3.i1 = is_zero v0;" "br v3 block1 block2")
#guard accepts (br "i256" "        v2.i1 = lt 0.i256 v0;" "br v2 block1 block2") (br "i256" "        v3.i1 = is_zero v0;" "br v3 block2 block1")
-- the old comparison kept (used elsewhere)
#guard accepts (br "i256" "        v2.i1 = ne v0 0.i256;\n        v5.i256 = zext v2 i256;" "br v2 block1 block2")
  (br "i256" "        v2.i1 = ne v0 0.i256;\n        v5.i256 = zext v2 i256;\n        v3.i1 = is_zero v0;" "br v3 block2 block1")

-- a condition defined in another block
def far : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i1 = eq v0 0.i256;
        v2.i1 = is_zero v1;
        jump block3;

    block3:
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

def farOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block3;

    block3:
        v4.i1 = is_zero v0;
        br v4 block2 block1;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

#guard accepts far farOut

/-! ## Refused -/

-- the targets swapped where the polarity is the same, and the same targets where it differs
#guard rejects "a terminator" (br "i256" "        v2.i1 = ne v0 0.i256;" "br v2 block1 block2")
  (br "i256" "        v3.i1 = is_zero v0;" "br v3 block1 block2")
#guard rejects "a terminator" (br "i256" "        v2.i1 = le v0 v1;" "br v2 block1 block2")
  (br "i256" "        v3.i1 = gt v0 v1;" "br v3 block1 block2")
-- another atom: the operands of the comparison swapped
#guard rejects "a terminator" (br "i256" "        v2.i1 = le v0 v1;" "br v2 block1 block2")
  (br "i256" "        v3.i1 = gt v1 v0;" "br v3 block2 block1")
-- a new statement that is no comparison, `is_zero` or `not`
#guard rejects "addfresh" (br "i256" "        v2.i1 = ne v0 0.i256;" "br v2 block1 block2")
  (br "i256" "        v3.i256 = add v0 0.i256;\n        v4.i1 = is_zero v3;" "br v4 block2 block1")
-- `eq x 1.i8` is no `i1` literal; `not` of an `i8` is no negation of `x ≠ 0`
#guard rejects "a terminator" (br "i8" "        v2.i1 = eq v0 1.i8;" "br v2 block1 block2") (br "i8" "" "br v0 block1 block2")
#guard rejects "a terminator" (br "i8" "        v2.i8 = not v0;" "br v2 block1 block2") (br "i8" "" "br v0 block2 block1")
-- the new condition is not in scope at the end of the block: it is defined in a block that does not dominate it
#guard rejects "a terminator" far (farOut.replace "    block3:\n        v4.i1 = is_zero v0;\n        br v4 block2 block1;"
  "    block3:\n        br v4 block2 block1;" |>.replace "    block1:\n        return 1.i256;"
  "    block1:\n        v4.i1 = is_zero v0;\n        return 1.i256;")
-- the old comparison removed while still used, and another statement changed
#guard rejects "adce" (br "i256" "        v2.i1 = ne v0 0.i256;\n        v5.i256 = zext v2 i256;" "br v2 block1 block2")
  (br "i256" "        v5.i256 = zext v2 i256;\n        v3.i1 = is_zero v0;" "br v3 block2 block1")
#guard rejects "adce" (br "i256" "        v2.i1 = ne v0 0.i256;\n        v5.i256 = add v0 1.i256;" "br v2 block1 block2")
  (br "i256" "        v5.i256 = add v0 2.i256;\n        v3.i1 = is_zero v0;" "br v3 block2 block1")
-- the input not in SSA form: the condition reads a value before its definition
#guard rejects "fails hPre" (br "i256" "        v2.i1 = ne v5 0.i256;\n        v5.i256 = add v0 1.i256;" "br v2 block1 block2")
  (br "i256" "        v5.i256 = add v0 1.i256;\n        v3.i1 = is_zero v5;" "br v3 block2 block1")

end Fe.Sonatina.Stage3.Place.BrCanonX.Tests
