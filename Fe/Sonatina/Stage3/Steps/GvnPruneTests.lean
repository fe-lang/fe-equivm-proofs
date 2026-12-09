import Fe.Sonatina.Stage3.Steps.GvnPrune
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `gvn_prune` (`Stage3/Steps/GvnPrune.lean`, `s3/gvn`, stage G4)

`GvnPrune.checkFunc [] [] f f'` on hand-written pairs in the IR text syntax: `f` is the function before the step, `f'` after it.  Each
accepted pair is accepted by `checkFunc` and by `whyFunc`, each refused one refused by both, for the reason `whyFunc` names.  A text that
does not parse, or has no function, is a failed test (`read` is an `Except`), and the shapes of the texts are guarded, so no test passes
on an empty function.

Accepted: a pin (a `br r` edge whose target `T` has it as its only in-edge and dominates the block, the condition the same instruction
as the `i1` `r`), on the slot of `r = 0`, on the slot of `r = 1`, in `T` itself and in a block `T` dominates; a condition that
compares a value with itself once a cancellation `sub (add x 32) 32` is read (a value against itself); a condition the pin decides
through a kept value (`v2 = sub v0 5` is the same instruction as `v1`: an entry `v2 ↦ v1` that is no replacement); nothing changed.

Refused: a pin whose target has a second in-edge (from another block; from inside the region, a back edge into it; `br r T T`); a target
that does not dominate the block of the condition; the other polarity; a condition that is another instruction than the pinned one (another
operand); a pin on an `i256` (`≠ 0` is not `= 1`); a value compared with another that is not its cancellation (`x` and `x - 8`); an
output that changes a statement; an input that is not strict SSA.

GV-AGG: accepted, a condition pinned through a duplicate `extract_value` (`L₂` over `Gvn.pureCls`), a value compared with itself through
two equal extracts; refused, an extract at another index (pinned and compared with itself), the other polarity.

Both sides through `L₂`, nested entries: accepted, a pinned `i1` that reads the later of two equal extracts, a pinned `i1` of the
condition's instruction read through a rule's entry, `sub` of two equal extracts (an entry resting on another), an extract of an extract
against a rule; refused, the same at another index (an entry that rests on nothing does not hold).

A pinned equality (`decEq`): accepted, `lt v0 32` under a pinned `eq v0 32` and under `eq 32 v0`, through an alias (`add v0 1` twice),
an `is_zero v0`; refused, the wrong value (for `lt` and for `is_zero`), a pinned equality that does not dominate the condition, one
pinned to 0, one of `v0` at another width than the immediate (no fold), a pinned `ne`, a comparison of `add v0 1` (read only in a
comparison or an `is_zero`).
-/

namespace Fe.Sonatina.Stage3.Place.GvnPrune.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def terms (fn : String) : Option (List HTerm) := (read fn).toOption.map fun f => f.blocks.map (·.term)

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc [] [] f f', whyFunc [] [] f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

/-- The pair is refused, for whatever reason. -/
def refuses (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- A function from the text of its blocks. -/
def fn (bs : List String) : String :=
  "\nfunc private %f(v0.i256) -> i256 {\n" ++ "\n\n".intercalate bs ++ "\n}\n"

/-! ## A pin: `br v1` with `v1 = is_zero v0`; `block2` is entered only on `v1 = 0` -/

def b0 : String := "block0:
    v1.i1 = is_zero v0;
    br v1 block1 block2;"
def b1 : String := "block1:
    return 7.i256;"
/-- The condition, in `block2` itself: the same instruction as `v1`. -/
def b2 (term : String) : String := "block2:
    v3.i1 = is_zero v0;
    " ++ term
def b3 : String := "block3:
    return 1.i256;"
def b4 : String := "block4:
    return v0;"

def pinIn : String := fn [b0, b1, b2 "br v3 block3 block4;", b3, b4]
/-- `v3 = 0` on the slot of `v1 = 0`: `block3` is gone. -/
def pinOut : String := fn [b0, b1, b2 "jump block4;", b4]

#guard blocks pinIn == some [0, 1, 2, 3, 4]
#guard blocks pinOut == some [0, 1, 2, 4]
#guard terms pinIn == some [.base (.br (.var 1) 1 2), .base (.ret [.imm 256 7]), .base (.br (.var 3) 3 4),
  .base (.ret [.imm 256 1]), .base (.ret [.var 0])]
#guard terms pinOut == some [.base (.br (.var 1) 1 2), .base (.ret [.imm 256 7]), .base (.jump 4), .base (.ret [.var 0])]

-- in `T` itself, on the slot of `r = 0`
#guard accepts pinIn pinOut
-- nothing changed
#guard accepts pinIn pinIn

/-- A block `T` dominates but is not `T`: `block2` jumps to `block5`, which holds the condition. -/
def deepIn : String := fn [b0, b1, "block2:\n    jump block5;", "block5:
    v3.i1 = is_zero v0;
    br v3 block3 block4;", b3, b4]
def deepOut : String := fn [b0, b1, "block2:\n    jump block5;", "block5:
    v3.i1 = is_zero v0;
    jump block4;", b4]

#guard blocks deepIn == some [0, 1, 2, 5, 3, 4]
#guard accepts deepIn deepOut

/-- On the slot of `r = 1`: the condition is in `block1` and is `1`. -/
def oneIn : String := fn [b0, "block1:
    v3.i1 = is_zero v0;
    br v3 block3 block4;", "block2:\n    return 7.i256;", b3, b4]
def oneOut : String := fn [b0, "block1:
    v3.i1 = is_zero v0;
    jump block3;", "block2:\n    return 7.i256;", b3]

#guard accepts oneIn oneOut

/-! ## The pin is refused when it is not one -/

-- the target has a second in-edge: `block1` jumps to `block2` too
#guard rejects "no `i1` of its instruction is pinned" (fn [b0, "block1:\n    jump block2;", b2 "br v3 block3 block4;", b3, b4])
  (fn [b0, "block1:\n    jump block2;", b2 "jump block4;", b4])
-- the second in-edge is a back edge from inside the region (`block4` returns to `block2`)
#guard rejects "no `i1` of its instruction is pinned"
  (fn [b0, b1, b2 "br v3 block3 block4;", b3, "block4:
    v9.i1 = lt v0 100.i256;
    br v9 block2 block5;", "block5:\n    return v0;"])
  (fn [b0, b1, b2 "jump block4;", "block4:
    v9.i1 = lt v0 100.i256;
    br v9 block2 block5;", "block5:\n    return v0;"])
-- both slots of `br v1` go to the target: no pin (`nz = z`)
#guard rejects "no `i1` of its instruction is pinned"
  (fn ["block0:\n    v1.i1 = is_zero v0;\n    br v1 block2 block2;", b2 "br v3 block3 block4;", b3, b4])
  (fn ["block0:\n    v1.i1 = is_zero v0;\n    br v1 block2 block2;", b2 "jump block4;", b4])
-- the target does not dominate the block of the condition: `block5` is reached from `block1` and from `block2`
def reachIn : String := fn [b0, "block1:\n    jump block5;", "block2:\n    jump block5;", "block5:
    v3.i1 = is_zero v0;
    br v3 block3 block4;", b3, b4]
def reachOut : String := fn [b0, "block1:\n    jump block5;", "block2:\n    jump block5;", "block5:
    v3.i1 = is_zero v0;
    jump block4;", b4]
#guard blocks reachIn == some [0, 1, 2, 5, 3, 4]
#guard rejects "no `i1` of its instruction is pinned" reachIn reachOut
-- the other polarity: the pin says `v3 = 0` and the output decides `v3 = 1`
#guard rejects "no `i1` of its instruction is pinned" pinIn (fn [b0, b1, b2 "jump block3;", b3])
-- another condition: the same instruction on another operand
def otherIn : String := fn [b0, b1, "block2:
    v5.i256 = add v0 1.i256;
    v3.i1 = is_zero v5;
    br v3 block3 block4;", b3, b4]
def otherOut : String := fn [b0, b1, "block2:
    v5.i256 = add v0 1.i256;
    v3.i1 = is_zero v5;
    jump block4;", b4]
#guard rejects "no `i1` of its instruction is pinned" otherIn otherOut
-- another instruction on the same operand
#guard rejects "no `i1` of its instruction is pinned"
  (fn [b0, b1, "block2:\n    v3.i1 = lt v0 1.i256;\n    br v3 block3 block4;", b3, b4])
  (fn [b0, b1, "block2:\n    v3.i1 = lt v0 1.i256;\n    jump block4;", b4])
-- a pin on an `i256` (`≠ 0` is not `= 1`): `v1 = and v0 255`, the condition `v3 = and v0 255` on the slot of `v1 ≠ 0`
def wideIn : String := fn ["block0:
    v1.i256 = and v0 255.i256;
    br v1 block1 block2;", "block1:
    v3.i256 = and v0 255.i256;
    br v3 block3 block4;", "block2:\n    return 7.i256;", b3, b4]
def wideOut : String := fn ["block0:
    v1.i256 = and v0 255.i256;
    br v1 block1 block2;", "block1:
    v3.i256 = and v0 255.i256;
    jump block3;", "block2:\n    return 7.i256;", b3]
#guard blocks wideIn == some [0, 1, 2, 3, 4]
#guard rejects "no `i1` of its instruction is pinned" wideIn wideOut
-- the input is not in strict SSA form: `v3` is defined twice
#guard rejects "strict SSA" (fn [b0, b1, "block2:
    v3.i1 = is_zero v0;
    v3.i1 = is_zero v0;
    br v3 block3 block4;", b3, b4]) (fn [b0, b1, "block2:
    v3.i1 = is_zero v0;
    v3.i1 = is_zero v0;
    jump block4;", b4])
-- the decision is right but the output changes a statement of the block that stays
#guard refuses pinIn (fn [b0, b1, "block2:
    v3.i1 = is_zero 1.i256;
    jump block4;", b4])

/-! ## A pinned equality: `v1 = eq v0 32` pinned to 1 at `block1`, where `lt v0 32` reads as `lt 32 32` -/

def eqB0 (cmp : String) : String := "block0:
    v1.i1 = " ++ cmp ++ ";
    br v1 block1 block2;"
def eqB2 : String := "block2:\n    return 7.i256;"
/-- The comparison in `block1`, the region of `v1 = 1`. -/
def eqIn (cmp : String) : String := fn [eqB0 cmp, "block1:
    v3.i1 = lt v0 32.i256;
    br v3 block3 block4;", eqB2, b3, b4]
def eqOut (cmp : String) : String := fn [eqB0 cmp, "block1:
    v3.i1 = lt v0 32.i256;
    jump block4;", eqB2, b4]

#guard accepts (eqIn "eq v0 32.i256") (eqOut "eq v0 32.i256")
-- the immediate first
#guard accepts (eqIn "eq 32.i256 v0") (eqOut "eq 32.i256 v0")
-- through an alias: `v6 = add v0 1` is `v2`, and the pinned `eq` is of `v2`
#guard accepts (fn ["block0:
    v2.i256 = add v0 1.i256;
    v1.i1 = eq v2 32.i256;
    br v1 block1 block2;", "block1:
    v6.i256 = add v0 1.i256;
    v3.i1 = lt v6 32.i256;
    br v3 block3 block4;", eqB2, b3, b4]) (fn ["block0:
    v2.i256 = add v0 1.i256;
    v1.i1 = eq v2 32.i256;
    br v1 block1 block2;", "block1:
    v6.i256 = add v0 1.i256;
    v3.i1 = lt v6 32.i256;
    jump block4;", eqB2, b4])
-- an `is_zero` of the pinned variable: `is_zero 32` is 0
#guard accepts (fn [eqB0 "eq v0 32.i256", "block1:
    v3.i1 = is_zero v0;
    br v3 block3 block4;", eqB2, b3, b4]) (fn [eqB0 "eq v0 32.i256", "block1:
    v3.i1 = is_zero v0;
    jump block4;", eqB2, b4])
-- ... and not 1
#guard rejects "no `i1` of its instruction is pinned" (fn [eqB0 "eq v0 32.i256", "block1:
    v3.i1 = is_zero v0;
    br v3 block3 block4;", eqB2, b3, b4]) (fn [eqB0 "eq v0 32.i256", "block1:
    v3.i1 = is_zero v0;
    jump block3;", eqB2, b3])
-- the pinned variable is read as the immediate only in a comparison or an `is_zero`: `lt (add v0 1) 33` is not decided
#guard rejects "no `i1` of its instruction is pinned" (fn [eqB0 "eq v0 32.i256", "block1:
    v5.i256 = add v0 1.i256;
    v3.i1 = lt v5 33.i256;
    br v3 block3 block4;", eqB2, b3, b4]) (fn [eqB0 "eq v0 32.i256", "block1:
    v5.i256 = add v0 1.i256;
    v3.i1 = lt v5 33.i256;
    jump block4;", eqB2, b4])
-- the other value: `lt 32 32` is 0, not 1
#guard rejects "no `i1` of its instruction is pinned" (eqIn "eq v0 32.i256") (fn [eqB0 "eq v0 32.i256", "block1:
    v3.i1 = lt v0 32.i256;
    jump block3;", eqB2, b3])
-- the pinned equality does not dominate the comparison: `block5` is reached from `block1` and from `block2`
#guard rejects "no `i1` of its instruction is pinned" (fn [eqB0 "eq v0 32.i256", "block1:\n    jump block5;", "block2:\n    jump block5;",
    "block5:
    v3.i1 = lt v0 32.i256;
    br v3 block3 block4;", b3, b4]) (fn [eqB0 "eq v0 32.i256", "block1:\n    jump block5;", "block2:\n    jump block5;",
    "block5:
    v3.i1 = lt v0 32.i256;
    jump block4;", b4])
-- the equality pinned to 0: in `block2`, `v0 ≠ 32`
#guard rejects "no `i1` of its instruction is pinned" (fn [eqB0 "eq v0 32.i256", "block1:\n    return 7.i256;", "block2:
    v3.i1 = lt v0 32.i256;
    br v3 block3 block4;", b3, b4]) (fn [eqB0 "eq v0 32.i256", "block1:\n    return 7.i256;", "block2:
    v3.i1 = lt v0 32.i256;
    jump block4;", b4])
-- `v0` at another width than the immediate: `lt 32.i64 32.i256` does not fold (and that `eq` never gives 1)
#guard rejects "no `i1` of its instruction is pinned" (eqIn "eq v0 32.i64") (eqOut "eq v0 32.i64")
-- a pinned `ne`: `v0 ≠ 32` gives `v0` no value
#guard rejects "no `i1` of its instruction is pinned" (eqIn "ne v0 32.i256") (eqOut "ne v0 32.i256")

/-! ## A value against itself, once a cancellation is read -/

/-- `v2 = sub (add v0 32) 32` is `v0`: `gt v0 v2` is false. -/
def selfIn : String := fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = gt v0 v2;
    br v3 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"]
def selfOut : String := fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = gt v0 v2;
    jump block2;", "block2:\n    return v0;"]
#guard blocks selfIn == some [0, 1, 2]
#guard accepts selfIn selfOut
-- `ge` is true: the other target
#guard accepts (fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = ge v0 v2;
    br v3 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"])
  (fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = ge v0 v2;
    jump block1;", "block1:\n    return 1.i256;"])
-- the wrong target for `gt`
#guard rejects "even through the aliases" selfIn (fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = gt v0 v2;
    jump block1;", "block1:\n    return 1.i256;"])
-- two different values: `v2 = sub (add v0 32) 40` is `v0 - 8`, not `v0`
#guard rejects "even through the aliases" (fn ["block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 40.i256;
    v3.i1 = gt v0 v2;
    br v3 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"]) selfOut
-- the cancelled value is another variable (`k` is a variable)
#guard rejects "even through the aliases" (fn ["block0:
    v4.i256 = add v0 1.i256;
    v1.i256 = add v0 v4;
    v2.i256 = sub v1 v4;
    v3.i1 = gt v0 v2;
    br v3 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"])
  (fn ["block0:
    v4.i256 = add v0 1.i256;
    v1.i256 = add v0 v4;
    v2.i256 = sub v1 v4;
    v3.i1 = gt v0 v2;
    jump block2;", "block2:\n    return v0;"])

/-! ## A condition the pin decides through a kept value -/

/-- `v1` and `v2` are the same instruction: `gt v0 v2` is `gt v0 v1`, the pinned `v4`. -/
def keptIn : String := fn ["block0:
    v1.i256 = sub v0 5.i256;
    v4.i1 = gt v0 v1;
    br v4 block1 block2;", b1, "block2:
    v2.i256 = sub v0 5.i256;
    v3.i1 = gt v0 v2;
    br v3 block3 block4;", b3, b4]
def keptOut : String := fn ["block0:
    v1.i256 = sub v0 5.i256;
    v4.i1 = gt v0 v1;
    br v4 block1 block2;", b1, "block2:
    v2.i256 = sub v0 5.i256;
    v3.i1 = gt v0 v2;
    jump block4;", b4]
#guard accepts keptIn keptOut
-- `v2` is another instruction (`sub v0 6`)
#guard rejects "no `i1` of its instruction is pinned" (fn ["block0:
    v1.i256 = sub v0 5.i256;
    v4.i1 = gt v0 v1;
    br v4 block1 block2;", b1, "block2:
    v2.i256 = sub v0 6.i256;
    v3.i1 = gt v0 v2;
    br v3 block3 block4;", b3, b4]) (fn ["block0:
    v1.i256 = sub v0 5.i256;
    v4.i1 = gt v0 v1;
    br v4 block1 block2;", b1, "block2:
    v2.i256 = sub v0 6.i256;
    v3.i1 = gt v0 v2;
    jump block4;", b4])

/-! ## A pin through `extract_value` (GV-AGG)

The condition `lt v0 v6` reads `v6 = extract_value v9 1`, a duplicate of the pinned condition's `v5`: the entry `v6 ↦ v5` of `L₂` is the
same `Gvn.pureCls` instruction (`LicmHoist.entryOkBy`). -/

/-- A function over `v0.i256` and the aggregate parameter `v9.[i256; 2]`. -/
def fnA (bs : List String) : String :=
  "\nfunc private %f(v0.i256, v9.[i256; 2]) -> i256 {\n" ++ "\n\n".intercalate bs ++ "\n}\n"

def a0 : String := "block0:
    v5.i256 = extract_value v9 1.i256;
    v1.i1 = lt v0 v5;
    br v1 block1 block2;"
def aggPinIn (k : String) : String := fnA [a0, b1, "block2:
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v3.i1 = lt v0 v6;
    br v3 block3 block4;", b3, b4]
def aggPinOut (k : String) : String := fnA [a0, b1, "block2:
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v3.i1 = lt v0 v6;
    jump block4;", b4]

#guard blocks (aggPinIn "1") == some [0, 1, 2, 3, 4]
#guard match read (aggPinIn "1") with
  | .ok f => f.blocks.any fun b => b.body.any fun s => s.inst == .extractConst (.var 9) 1
  | .error _ => false
#guard accepts (aggPinIn "1") (aggPinOut "1")
-- another index: `v6` is another value, the condition is not pinned
#guard rejects "no `i1` of its instruction is pinned" (aggPinIn "0") (aggPinOut "0")
-- a value compared with itself through two equal extracts (`l2For` pairs the compared operands): `gt v6 v5` is false
def aggSelf (k : String) : String := fnA ["block0:
    v5.i256 = extract_value v9 1.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v1.i1 = gt v6 v5;
    br v1 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"]
def aggSelfOut (k : String) : String := fnA ["block0:
    v5.i256 = extract_value v9 1.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v1.i1 = gt v6 v5;
    jump block2;", "block2:\n    return v0;"]
#guard accepts (aggSelf "1") (aggSelfOut "1")
#guard rejects "not a value compared with itself" (aggSelf "0") (aggSelfOut "0")
-- the other polarity
#guard rejects "no `i1` of its instruction is pinned" (aggPinIn "1") (fnA [a0, b1, "block2:
    v6.i256 = extract_value v9 1.i256;
    v3.i1 = lt v0 v6;
    jump block3;", b3])

/-! ## Both sides read through `L₂`, and nested entries

The pinned `i1` is read through `L₂` as the condition is (`decPin`): `lt v0 v6` with `v6` the later duplicate of `v5` is `lt v0 v5`.  An
entry rests on the entries after it (`l2Ok`): `v7 = sub v6 52` is `v5 = sub v4 52` through `v6 ↦ v4`. -/

/-- The pinned `lt v0 v6` reads `v6`, a later `extract_value` than the decided `lt v0 v5`'s `v5`. -/
def twoIn (k : String) : String := fnA ["block0:
    v5.i256 = extract_value v9 1.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v1.i1 = lt v0 v6;
    br v1 block1 block2;", b1, "block2:
    v3.i1 = lt v0 v5;
    br v3 block3 block4;", b3, b4]
def twoOut (k : String) : String := fnA ["block0:
    v5.i256 = extract_value v9 1.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v1.i1 = lt v0 v6;
    br v1 block1 block2;", b1, "block2:
    v3.i1 = lt v0 v5;
    jump block4;", b4]
#guard blocks (twoIn "1") == some [0, 1, 2, 3, 4]
#guard accepts (twoIn "1") (twoOut "1")
-- another index: `v6` is another value
#guard rejects "no `i1` of its instruction is pinned" (twoIn "0") (twoOut "0")

/-- The pinned and the decided condition are one instruction `gt v0 v2`, with `v2 = sub (add v5 32) 32` a rule's `v5`: read through
    the rule's entry `v2 ↦ v5`, both are `gt v0 v5`. -/
def ruleBothIn : String := fnA ["block0:
    v5.i256 = extract_value v9 0.i256;
    v6.i256 = add v5 32.i256;
    v2.i256 = sub v6 32.i256;
    v1.i1 = gt v0 v2;
    br v1 block1 block2;", b1, "block2:
    v3.i1 = gt v0 v2;
    br v3 block3 block4;", b3, b4]
def ruleBothOut : String := fnA ["block0:
    v5.i256 = extract_value v9 0.i256;
    v6.i256 = add v5 32.i256;
    v2.i256 = sub v6 32.i256;
    v1.i1 = gt v0 v2;
    br v1 block1 block2;", b1, "block2:
    v3.i1 = gt v0 v2;
    jump block4;", b4]
#guard accepts ruleBothIn ruleBothOut

/-- `gt v5 v7` with `v5 = sub v4 52`, `v7 = sub v6 52` and `v6` a duplicate of `v4` (at index `k`): `v7 ↦ v5` rests on `v6 ↦ v4`. -/
def nestIn (k : String) : String := fnA ["block0:
    v4.i256 = extract_value v9 0.i256;
    v5.i256 = sub v4 52.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v7.i256 = sub v6 52.i256;
    v1.i1 = gt v5 v7;
    br v1 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"]
def nestOut (k : String) : String := fnA ["block0:
    v4.i256 = extract_value v9 0.i256;
    v5.i256 = sub v4 52.i256;
    v6.i256 = extract_value v9 " ++ k ++ ".i256;
    v7.i256 = sub v6 52.i256;
    v1.i1 = gt v5 v7;
    jump block2;", "block2:\n    return v0;"]
#guard accepts (nestIn "0") (nestOut "0")
-- the entries do not rest on each other when `v6` is another value
#guard rejects "not a value compared with itself" (nestIn "1") (nestOut "1")
-- an entry that rests on nothing is no entry: `v7 ↦ v5` alone does not hold
#guard match read (nestIn "0") with
  | .ok f => l2Ok f [(7, .var 5), (6, .var 4)] && !l2Ok f [(7, .var 5)] && !l2Ok f [(6, .var 4), (7, .var 5)]
  | .error _ => false

/-- An `extract_value` of an `extract_value` against a rule: `gt v10 v7`, `v7 = sub (add 64 v5) 64` is `v5 = extract_value v4 1`,
    and `v10 = extract_value v8 1` is `v5` through `v8 ↦ v4` (`v8` a duplicate of `v4`). -/
def fnN (bs : List String) : String :=
  "\nfunc private %f(v0.i256, v9.[[i256; 2]; 2]) -> i256 {\n" ++ "\n\n".intercalate bs ++ "\n}\n"
def deepNestIn (k : String) : String := fnN ["block0:
    v4.[i256; 2] = extract_value v9 0.i256;
    v5.i256 = extract_value v4 1.i256;
    v6.i256 = add 64.i256 v5;
    v7.i256 = sub v6 64.i256;
    v8.[i256; 2] = extract_value v9 " ++ k ++ ".i256;
    v10.i256 = extract_value v8 1.i256;
    v1.i1 = gt v10 v7;
    br v1 block1 block2;", "block1:\n    return 1.i256;", "block2:\n    return v0;"]
def deepNestOut (k : String) : String := fnN ["block0:
    v4.[i256; 2] = extract_value v9 0.i256;
    v5.i256 = extract_value v4 1.i256;
    v6.i256 = add 64.i256 v5;
    v7.i256 = sub v6 64.i256;
    v8.[i256; 2] = extract_value v9 " ++ k ++ ".i256;
    v10.i256 = extract_value v8 1.i256;
    v1.i1 = gt v10 v7;
    jump block2;", "block2:\n    return v0;"]
#guard accepts (deepNestIn "0") (deepNestOut "0")
#guard rejects "not a value compared with itself" (deepNestIn "1") (deepNestOut "1")

end Fe.Sonatina.Stage3.Place.GvnPrune.Tests
