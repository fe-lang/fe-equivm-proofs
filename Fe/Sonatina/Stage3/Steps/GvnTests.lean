import Fe.Sonatina.Stage3.Steps.Gvn
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `gvn_rewrite`: the state-free classes and the pure instructions (`Stage3/Steps/Gvn.lean`, `s3/gvn`)

`Gvn.checkFunc structs globals syms f f'` on hand-written pairs in the IR text syntax: `f` is the function before the step, `f'` after
it.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`, each refused one refused by both, for the reason `whyFunc` names.
A text that does not parse, or has no function, is a failed test (`read` is an `Except`), and the shapes of the texts are guarded, so no
test passes on an empty function.  Each accepted pair is also refused under mutations of its output.

Accepted: two identical `gep`s (variable base, immediate indices) in one block, the second removed and its use replaced; the same with
the removed one in a block the other dominates; two `sym_addr`s of one symbol; a chain, the second `gep` reading a `gep` that was itself
merged (the merged one read again elsewhere, and not read any more); a use of the removed value in a terminator and in a phi; three
copies; a step that changes nothing.

Refused: a representative that does not dominate (sibling blocks; in a block that does not dominate the removed definition; defined after
the removed definition; defined after the use); a `gep` with another index, another base, another type of base; a `sym_addr` of another
symbol, and of a symbol the check is not given; a `gep` with a variable index; a `gep` H may be stuck at; a use left unreplaced (the
output is the input minus the statement); a use replaced by another value, by a parameter, by a value of another instruction; two
different replacements for one value; an extra change elsewhere (an operand changed, a dead `mload` removed, a statement or a phi added,
a phi removed, a block removed).

Stage G2, the pure instructions of one value (`Gvn.pureOne`), each condition of `aliasesOkSt`: accepted, two `add`s of an `i256` (which
may hold a pointer); an `is_zero` of an `i256` parameter in a dominated block; an `is_zero` of a `ptr_to_int` whose representative is
separated from it by an `evm_malloc` (the state changes between them: `DefSpec.stab`); `lt`, `sub`, `evm_signextend`, a `bitcast` of a
pointer; a chain (a merged `sub` reading a merged `add`); a `gep` and an `add` merged in one step; a dead pure statement removed with no
entry.  Refused: `sub` with its operands swapped; `lt a b` for `gt b a`; an `add` with the operands swapped (no commutative rule); an
immediate of another width; a representative that is an `mload`, an `evm_gas`, a call, a `clz` (it reads the fork), a two-result
`uaddo`; a representative that does not dominate; one of another result type.

Stage G2c, the identities and cancellations (`Gvn.ruleTargets`), each with an `i256` operand that holds a POINTER where the rule is an
equality of values for one (`pin`: `v5 = ptr_to_int v0`): accepted, a fold of immediates (R-const), a comparison of a value with itself,
`sub x x`, `add x 0`, `shr 0`/`shl 0` of an `evm_mload_bytes`, the cancellations `sub (add x k) k`, `sub (add k x) k`, `add (sub x k) k`,
`add k (sub x k)` and `sub (add k x) x`, a chain of folds, a representative the inference fills.  For the cancellations H runs the input and the output (`runOne`) to the same
value under two address words of the pointer's block.  Refused, each with the H state that shows it is not an equality of values: a
cancellation by a variable `k`, `sub k (sub k x)`, `add (sub k x) x`, `mul x 1` at `i256`, `shr 0 x` of an `i256` parameter and of a
`ptr_to_int`; a wrong constant, a wrong operand.  A wrong entry in the aliases is refused by the check (the inference is untrusted).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def globalA : String := "type @p = {i64, i256};\nglobal private const [i64; 3] $a = [10, 20, 30];\n"

def readMod (fn : String) : Except String HModule :=
  match H.Parse.parseModule (hdr ++ globalA ++ fn) with
  | .ok m => if m.funcs.isEmpty then .error "no function" else .ok m
  | .error e => .error e

def read (fn : String) : Except String HFunc := (readMod fn).map (·.funcs.headD default)

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def run (syms : List String) (f f' : String) : Except String (Bool × Option String) := do
  let m ← readMod f
  let f ← read f
  let f' ← read f'
  return (Gvn.checkFunc m.structs m.globals syms f f', Gvn.whyFunc m.structs m.globals syms f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (f f' : String) (syms : List String := []) : Bool :=
  match run syms f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (f f' : String) (muts : List (String × String)) (syms : List String := []) : Bool :=
  accepts f f' syms && muts.all fun (a, a') => has f' a && refuses f (f'.replace a a') syms

/-- A function of one block holding `body` (which ends in the terminator). -/
def one (body : String) : String := "
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p, v13.*[i256; 4]) -> i256 {
    block0:
        @B@
}
".replace "@B@" body

/-- Two blocks: `block0` holds `b0` and jumps to `block1`, which holds `b1` (and its terminator). -/
def two (b0 b1 : String) : String := (("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p, v13.*[i256; 4]) -> i256 {
    block0:
        @B0@
        jump block1;
    block1:
        @B1@
}
").replace "@B0@" b0).replace "@B1@" b1

/-- A branch: `block0` holds `b0` and branches to `block1` (`b1`) and `block2` (`b2`), which both jump to `block3` (`b3`). -/
def branch (b0 b1 b2 b3 : String) : String := ((((("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p, v13.*[i256; 4]) -> i256 {
    block0:
        @B0@
        br v11 block1 block2;
    block1:
        @B1@
        jump block3;
    block2:
        @B2@
        jump block3;
    block3:
        @B3@
}
").replace "@B0@" b0).replace "@B1@" b1).replace "@B2@" b2).replace "@B3@" b3)

def g5 : String := "v5.*i256 = gep v0 0.i64 2.i64;"
def g6 : String := "v6.*i256 = gep v0 0.i64 2.i64;"
def use6 : String := "v7.i256 = mload v6 i256;"
def use5 : String := "v7.i256 = mload v5 i256;"
def ret7 : String := "return v7;"
def ret2 : String := "return v2;"

#guard blocks (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) == some [0]
#guard blocks (two "" ret7) == some [0, 1]
#guard blocks (branch "" "" "" ret7) == some [0, 1, 2, 3]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone

/-! ## Accepted -/

-- two identical `gep`s in one block: the second removed, its use replaced
#guard acceptsMut (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
  [("mload v5", "mload v6"), ("mload v5", "mload v13"), ("mload v5", "mload v2"), ("0.i64 2.i64", "0.i64 3.i64"),
    ("gep v0", "gep v13"), ("v5.*i256 = gep", "v15.*i256 = gep")]
-- the same with the removed one in a block the other dominates
#guard acceptsMut (two g5 (g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (two g5 (use5 ++ "\n" ++ ret7))
  [("mload v5", "mload v6"), ("mload v5", "mload v13")]
-- three copies, the later two removed
#guard accepts (one (g5 ++ "\n" ++ g6 ++ "\nv8.*i256 = gep v0 0.i64 2.i64;\nv9.i256 = mload v6 i256;\nv7.i256 = mload v8 i256;\n" ++ ret7))
  (one (g5 ++ "\nv9.i256 = mload v5 i256;\nv7.i256 = mload v5 i256;\n" ++ ret7))
-- two `sym_addr`s of one symbol
#guard acceptsMut (one "v5.i256 = sym_addr $a;\nv6.i256 = sym_addr $a;\nv7.i256 = add v5 v6;\nreturn v7;")
  (one "v5.i256 = sym_addr $a;\nv7.i256 = add v5 v5;\nreturn v7;")
  [("sym_addr $a", "sym_addr $b"), ("add v5 v5", "add v5 v2"), ("add v5 v5", "add v5 v6")] ["$a"]
-- a chain: the second `gep` of the first, both merged; the first merged one has other uses left
def chainIn : String := g5 ++ "\n" ++ g6 ++ "\nv8.*i256 = gep v5 1.i64;\nv9.*i256 = gep v6 1.i64;\nv10.i256 = mload v6 i256;\n" ++
  "v7.i256 = mload v9 i256;\nv14.i256 = add v10 v7;\nreturn v14;"
def chainOut : String := g5 ++ "\nv8.*i256 = gep v5 1.i64;\nv10.i256 = mload v5 i256;\nv7.i256 = mload v8 i256;\n" ++
  "v14.i256 = add v10 v7;\nreturn v14;"
#guard acceptsMut (one chainIn) (one chainOut)
  [("mload v8", "mload v9"), ("mload v8", "mload v5"), ("gep v5 1.i64", "gep v5 2.i64"), ("mload v5", "mload v6")]
-- a chain whose merged first `gep` has no use left: only the second is read in the output
def chainIn2 : String := g5 ++ "\n" ++ g6 ++ "\nv8.*i256 = gep v5 1.i64;\nv9.*i256 = gep v6 1.i64;\n" ++
  "v7.i256 = mload v9 i256;\nreturn v7;"
def chainOut2 : String := g5 ++ "\nv8.*i256 = gep v5 1.i64;\nv7.i256 = mload v8 i256;\nreturn v7;"
#guard acceptsMut (one chainIn2) (one chainOut2) [("mload v8", "mload v5"), ("gep v5 1.i64", "gep v5 2.i64")]
-- a chain of three, none of the first two read in the output
def chainIn3 : String := g5 ++ "\n" ++ g6 ++ "\nv8.*i256 = gep v5 1.i64;\nv9.*i256 = gep v6 1.i64;\n" ++
  "v10.*i256 = gep v8 0.i64;\nv14.*i256 = gep v9 0.i64;\nv7.i256 = mload v14 i256;\nreturn v7;"
#guard accepts (one chainIn3) (one (g5 ++ "\nv8.*i256 = gep v5 1.i64;\nv10.*i256 = gep v8 0.i64;\nv7.i256 = mload v10 i256;\nreturn v7;"))
-- the use in a terminator: a function that returns the pointer
def retPtr (body : String) : String := "
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p, v13.*[i256; 4]) -> *i256 {
    block0:
        @B@
}
".replace "@B@" body
#guard blocks (retPtr (g5 ++ "\nreturn v5;")) == some [0]
#guard acceptsMut (retPtr (g5 ++ "\n" ++ g6 ++ "\nreturn v6;")) (retPtr (g5 ++ "\nreturn v5;"))
  [("return v5", "return v13")]
-- a use in the terminator of a block that follows: a `br` on an `is_zero` of... the pointer's load, and the use in a phi
def phiIn : String := branch g5 g6 "" "v8.*i256 = phi (v6 block1) (v5 block2);\nv7.i256 = mload v8 i256;\nreturn v7;"
def phiOut : String := branch g5 "" "" "v8.*i256 = phi (v5 block1) (v5 block2);\nv7.i256 = mload v8 i256;\nreturn v7;"
#guard blocks phiIn == some [0, 1, 2, 3]
#guard acceptsMut phiIn phiOut [("(v5 block1)", "(v13 block1)"), ("(v5 block1)", "(v6 block1)"), ("(v5 block2)", "(v13 block2)")]
-- a step that changes nothing
#guard accepts (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7))

/-! ## Refused -/

-- the representative does not dominate: sibling blocks
#guard rejects "not in scope" (branch "" g5 (g6 ++ "\n" ++ use6) ret2) (branch "" g5 use5 ret2)
-- the representative is in a block that does not dominate the removed definition (a use after it, in its own block)
#guard rejects "not in scope" (branch g6 (g5 ++ "\n" ++ use6) "" ret2) (branch "" (g5 ++ "\n" ++ use5) "" ret2)
-- defined after the removed definition, before the use
#guard rejects "not in scope" (one (g6 ++ "\n" ++ g5 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
-- defined after the use
#guard rejects "not in scope" (one (g6 ++ "\n" ++ use6 ++ "\n" ++ g5 ++ "\n" ++ ret7)) (one (use5 ++ "\n" ++ g5 ++ "\n" ++ ret7))
-- a `gep` with another index, another base, another type of base
#guard rejects "not the same instruction" (one (g5 ++ "\nv6.*i256 = gep v0 0.i64 3.i64;\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
#guard rejects "not the same instruction" (one (g5 ++ "\nv6.*i256 = gep v0 1.i64 2.i64;\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
#guard rejects "not the same instruction" (one (g5 ++ "\nv6.*i256 = gep v13 0.i64 2.i64;\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
#guard rejects "not the same instruction" (one (g5 ++ "\nv6.*i256 = gep v12 0.i64 1.i64;\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
-- two `gep`s on one base at different pointer types (`baseTy` is part of the instruction): the copy of `v6` at `*i64`
#guard match readMod (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)), read (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7)) with
  | .ok m, .ok f' =>
    let f := m.funcs.headD default
    let retype (ty : Ty) : HFunc := { f with blocks := f.blocks.map fun b => { b with body := b.body.map fun st =>
      match st.inst with
      | .gep (.ptr _) base idxs => if st.dsts.any (·.1 == 6) then { st with inst := .gep (.ptr ty) base idxs } else st
      | _ => st } }
    Gvn.checkFunc m.structs m.globals [] f f' && !Gvn.checkFunc m.structs m.globals [] (retype (.int 64)) f' &&
      (Gvn.whyFunc m.structs m.globals [] (retype (.int 64)) f' |>.any (has · "not the same instruction"))
  | _, _ => false
-- a `sym_addr` of another symbol (both declared for the check)
#guard rejects "not the same instruction" (one "v5.i256 = sym_addr $a;\nv6.i256 = sym_addr $b;\nv7.i256 = add v5 v6;\nreturn v7;")
  (one "v5.i256 = sym_addr $a;\nv7.i256 = add v5 v5;\nreturn v7;") ["$a", "$b"]
-- the symbol is one the check is not given
#guard rejects "does not declare" (one "v5.i256 = sym_addr $a;\nv6.i256 = sym_addr $a;\nv7.i256 = add v5 v6;\nreturn v7;")
  (one "v5.i256 = sym_addr $a;\nv7.i256 = add v5 v5;\nreturn v7;")
-- a `gep` with a variable index
#guard rejects "a gep with a variable index"
  (one "v5.*i256 = gep v0 0.i64 v1;\nv6.*i256 = gep v0 0.i64 v1;\nv7.i256 = mload v6 i256;\nreturn v7;")
  (one "v5.*i256 = gep v0 0.i64 v1;\nv7.i256 = mload v5 i256;\nreturn v7;")
-- a `gep` H may be stuck at (field 5 of a two-field struct): it cannot be removed
#guard rejects "gepOk"
  (one "v5.*i256 = gep v12 0.i64 5.i64;\nv6.*i256 = gep v12 0.i64 5.i64;\nv7.i256 = mload v6 i256;\nreturn v7;")
  (one "v5.*i256 = gep v12 0.i64 5.i64;\nv7.i256 = mload v5 i256;\nreturn v7;")
-- a field that exists is removable
#guard accepts (one "v5.*i256 = gep v12 0.i64 1.i64;\nv6.*i256 = gep v12 0.i64 1.i64;\nv7.i256 = mload v6 i256;\nreturn v7;")
  (one "v5.*i256 = gep v12 0.i64 1.i64;\nv7.i256 = mload v5 i256;\nreturn v7;")
-- the use left unreplaced: the output is the input minus the statement
#guard rejects "named in the output" (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\n" ++ use6 ++ "\n" ++ ret7))
-- a use replaced by another value: a parameter, a `gep` with another index, the result of another instruction
#guard rejects "not the same instruction" (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\nv7.i256 = mload v13 i256;\n" ++ ret7))
#guard rejects "not the same instruction"
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 1.i64;\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 1.i64;\nv7.i256 = mload v8 i256;\n" ++ ret7))
#guard rejects "not the same instruction"
  (one (g5 ++ "\nv8.i256 = add v2 v2;\n" ++ g6 ++ "\n" ++ use6 ++ "\n" ++ ret7))
  (one (g5 ++ "\nv8.i256 = add v2 v2;\nv7.i256 = mload v8 i256;\n" ++ ret7))
-- two different replacements for one value, each a `gep` of the same text
#guard rejects "not the input with the aliases"
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 2.i64;\n" ++ g6 ++ "\n" ++ use6 ++ "\nv9.i256 = mload v6 i256;\nv14.i256 = add v7 v9;\nreturn v14;"))
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 2.i64;\n" ++ use5 ++ "\nv9.i256 = mload v8 i256;\nv14.i256 = add v7 v9;\nreturn v14;"))
-- (each alone is the other's value too: the same output with one replacement is accepted)
#guard accepts
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 2.i64;\n" ++ g6 ++ "\n" ++ use6 ++ "\nv9.i256 = mload v6 i256;\nv14.i256 = add v7 v9;\nreturn v14;"))
  (one (g5 ++ "\nv8.*i256 = gep v0 0.i64 2.i64;\n" ++ use5 ++ "\nv9.i256 = mload v5 i256;\nv14.i256 = add v7 v9;\nreturn v14;"))
-- an extra change elsewhere: an operand changed next to a correct step, and without one
#guard rejects "not the input with the aliases" (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\nv14.i256 = add v7 v2;\nreturn v14;"))
  (one (g5 ++ "\n" ++ use5 ++ "\nv14.i256 = sub v7 v2;\nreturn v14;"))
#guard rejects "not the input with the aliases" (one (g5 ++ "\n" ++ use5 ++ "\nv14.i256 = add v7 v2;\nreturn v14;"))
  (one (g5 ++ "\n" ++ use5 ++ "\nv14.i256 = sub v7 v2;\nreturn v14;"))
-- a dead `mload` removed next to a correct step, and alone (not a class)
#guard rejects "removed and is an mload"
  (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\nv14.i256 = mload v13 i256;\nreturn v7;")) (one (g5 ++ "\n" ++ use5 ++ "\nreturn v7;"))
#guard rejects "removed and is an mload"
  (one (g5 ++ "\n" ++ use5 ++ "\nv14.i256 = mload v13 i256;\nreturn v7;")) (one (g5 ++ "\n" ++ use5 ++ "\nreturn v7;"))
-- a dead `gep` removed alone is not an alias, and is accepted (nothing reads it)
#guard accepts (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use5 ++ "\nreturn v7;")) (one (g5 ++ "\n" ++ use5 ++ "\nreturn v7;"))
-- a statement added
#guard rejects "a statement is inserted" (one (g5 ++ "\n" ++ use5 ++ "\nreturn v7;")) (one (g5 ++ "\nv15.*i256 = gep v0 0.i64 2.i64;\n" ++ use5 ++ "\nreturn v7;"))
-- a phi added; a phi removed
#guard rejects "a phi is inserted" (two g5 (g6 ++ "\n" ++ use6 ++ "\n" ++ ret7))
  (two g5 ("v15.*i256 = phi (v5 block0);\nv7.i256 = mload v15 i256;\n" ++ ret7))
#guard rejects "a phi is removed" (two g5 ("v15.*i256 = phi (v5 block0);\nv7.i256 = mload v15 i256;\n" ++ ret7))
  (two g5 (use5 ++ "\n" ++ ret7))
-- a block removed
#guard rejects "the blocks differ" (two g5 (g6 ++ "\n" ++ use6 ++ "\n" ++ ret7)) (one (g5 ++ "\n" ++ use5 ++ "\n" ++ ret7))
-- the terminator changed
#guard rejects "the terminator differs" (one (g5 ++ "\n" ++ g6 ++ "\n" ++ use6 ++ "\nreturn v7;")) (one (g5 ++ "\n" ++ use5 ++ "\nreturn v2;"))
-- the input is not in strict SSA form (a use before the definition)
#guard rejects "strict SSA" (one (use6 ++ "\n" ++ g6 ++ "\n" ++ ret7)) (one (use6 ++ "\n" ++ g6 ++ "\n" ++ ret7))

/-! ## G2: the pure instructions of one value -/

def a5 : String := "v5.i256 = add v2 v2;"
def a6 : String := "v6.i256 = add v2 v2;"

-- two identical `add`s of an `i256`: the second removed, its use replaced
#guard acceptsMut (one (a5 ++ "\n" ++ a6 ++ "\nv7.i256 = mul v6 v6;\nreturn v7;")) (one (a5 ++ "\nv7.i256 = mul v5 v5;\nreturn v7;"))
  [("mul v5 v5", "mul v5 v6"), ("mul v5 v5", "mul v5 v2"), ("add v2 v2", "add v2 3.i256"), ("v5.i256 = add", "v15.i256 = add")]
-- an `is_zero` of an `i256` parameter, the removed one in a dominated block
#guard acceptsMut (two "v5.i1 = is_zero v2;" "v6.i1 = is_zero v2;\nv7.i256 = zext v6 i256;\nreturn v7;")
  (two "v5.i1 = is_zero v2;" "v7.i256 = zext v5 i256;\nreturn v7;")
  [("zext v5", "zext v11"), ("is_zero v2", "is_zero 0.i256")]
-- an `is_zero` of a `ptr_to_int` (a pointer's word), the representative before an `evm_malloc`, the removed one after it: the state
-- changes between them, and the word of the pointer does not
def mallocIn : String := "v5.i256 = ptr_to_int v0 i256;\nv6.i1 = is_zero v5;\nv8.*i256 = evm_malloc 32.i256;\nv9.i1 = is_zero v5;\n" ++
  "v10.i1 = and v6 v9;\nv7.i256 = zext v10 i256;\nreturn v7;"
def mallocOut : String := "v5.i256 = ptr_to_int v0 i256;\nv6.i1 = is_zero v5;\nv8.*i256 = evm_malloc 32.i256;\n" ++
  "v10.i1 = and v6 v6;\nv7.i256 = zext v10 i256;\nreturn v7;"
#guard acceptsMut (one mallocIn) (one mallocOut) [("and v6 v6", "and v6 v11"), ("ptr_to_int v0", "ptr_to_int v13")]
-- a comparison, a `sub`, an `evm_signextend` of `i256`s
#guard accepts (one "v5.i1 = lt v2 32.i256;\nv6.i1 = lt v2 32.i256;\nv7.i256 = zext v6 i256;\nreturn v7;")
  (one "v5.i1 = lt v2 32.i256;\nv7.i256 = zext v5 i256;\nreturn v7;")
#guard accepts (one "v5.i256 = sub v2 32.i256;\nv6.i256 = sub v2 32.i256;\nv7.i256 = mul v5 v6;\nreturn v7;")
  (one "v5.i256 = sub v2 32.i256;\nv7.i256 = mul v5 v5;\nreturn v7;")
#guard accepts (one "v5.i256 = evm_signextend 0.i256 v2;\nv6.i256 = evm_signextend 0.i256 v2;\nv7.i256 = mul v5 v6;\nreturn v7;")
  (one "v5.i256 = evm_signextend 0.i256 v2;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- a `bitcast` of a pointer (it stays a pointer), used by an `mload`
#guard accepts (one "v5.*i256 = bitcast v0 *i256;\nv6.*i256 = bitcast v0 *i256;\nv7.i256 = mload v6 i256;\nreturn v7;")
  (one "v5.*i256 = bitcast v0 *i256;\nv7.i256 = mload v5 i256;\nreturn v7;")
-- a chain: a merged `sub` reads a merged `add`
#guard acceptsMut (one (a5 ++ "\n" ++ a6 ++ "\nv8.i256 = sub v5 v2;\nv9.i256 = sub v6 v2;\nv7.i256 = mul v9 v9;\nreturn v7;"))
  (one (a5 ++ "\nv8.i256 = sub v5 v2;\nv7.i256 = mul v8 v8;\nreturn v7;"))
  [("mul v8 v8", "mul v5 v5"), ("sub v5 v2", "sub v2 v5")]
-- a `gep` and an `add` merged in one step
#guard accepts (one (g5 ++ "\n" ++ g6 ++ "\nv14.i256 = add v2 v2;\nv15.i256 = add v2 v2;\nv8.i256 = mload v6 i256;\n" ++
    "v7.i256 = add v8 v15;\nreturn v7;"))
  (one (g5 ++ "\nv14.i256 = add v2 v2;\nv8.i256 = mload v5 i256;\nv7.i256 = add v8 v14;\nreturn v7;"))
-- a dead pure statement removed, with no entry
#guard accepts (one (g5 ++ "\n" ++ use5 ++ "\nv14.i256 = add v2 v2;\nreturn v7;")) (one (g5 ++ "\n" ++ use5 ++ "\nreturn v7;"))

-- `sub` with its operands swapped
#guard rejects "not the same instruction" (one "v5.i256 = sub v2 7.i256;\nv6.i256 = sub 7.i256 v2;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = sub v2 7.i256;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- `lt a b` for `gt b a`
#guard rejects "not the same instruction" (one "v5.i1 = lt v2 7.i256;\nv6.i1 = gt 7.i256 v2;\nv7.i256 = zext v6 i256;\nreturn v7;")
  (one "v5.i1 = lt v2 7.i256;\nv7.i256 = zext v5 i256;\nreturn v7;")
-- an `add` with its operands swapped: no commutative rule
#guard rejects "not the same instruction" (one "v5.i256 = add v2 7.i256;\nv6.i256 = add 7.i256 v2;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = add v2 7.i256;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- an immediate of another width
#guard rejects "not the same instruction" (one "v5.i256 = add v2 7.i256;\nv6.i256 = add v2 7.i64;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = add v2 7.i256;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- the representative is an `mload`, an `evm_gas`, a call, a `clz`: not pure of one value
#guard rejects "is an mload" (one "v5.i256 = mload v0 i256;\nv6.i256 = mload v0 i256;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = mload v0 i256;\nv7.i256 = mul v5 v5;\nreturn v7;")
#guard rejects "is an evm instruction" (one "v5.i256 = evm_gas;\nv6.i256 = evm_gas;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = evm_gas;\nv7.i256 = mul v5 v5;\nreturn v7;")
#guard rejects "is a call"
  (one "v5.i256 = call %f v0 v1 v2 v11 v12 v13;\nv6.i256 = call %f v0 v1 v2 v11 v12 v13;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = call %f v0 v1 v2 v11 v12 v13;\nv7.i256 = mul v5 v5;\nreturn v7;")
#guard rejects "is another instruction" (one "v5.i256 = clz v2;\nv6.i256 = clz v2;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i256 = clz v2;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- a two-result `uaddo`
#guard rejects "not exactly one result"
  (one "(v5.i256, v8.i1) = uaddo v2 v2;\n(v6.i256, v9.i1) = uaddo v2 v2;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "(v5.i256, v8.i1) = uaddo v2 v2;\nv7.i256 = mul v5 v5;\nreturn v7;")
-- a representative that does not dominate (sibling blocks)
#guard rejects "not in scope" (branch "" a5 (a6 ++ "\nv7.i256 = mul v6 v6;") ret2) (branch "" a5 "v7.i256 = mul v5 v5;" ret2)
-- a representative of another result type
#guard rejects "not the same instruction" (one "v5.i64 = add v2 v2;\nv6.i256 = add v2 v2;\nv7.i256 = mul v6 v6;\nreturn v7;")
  (one "v5.i64 = add v2 v2;\nv7.i256 = mul v5 v5;\nreturn v7;")

/-! ## G2c: identities, cancellations, folds

`pin` makes `v5` the pointer `v0` as an `i256` (`ptr_to_int` keeps it).  `runOne a0 a1 fn` runs the one block of `fn` in H (`stepInst`,
no call, no allocation) from `v0 = ptr 0 0`, `v13 = ptr 1 0`, `v2 = 5`, with the two blocks of the state at the address words `a0` and
`a1`, and gives the value it returns. -/

def pin : String := "v5.i256 = ptr_to_int v0 i256;"

/-- Two blocks of 64 bytes at the address words `a0` and `a1`. -/
def stAt (a0 a1 : Nat) : H.State :=
  { world := Fe.EVM.World.init default default
    blocks := #[⟨64, Array.replicate 64 (.byte 0), a0, .malloc⟩, ⟨64, Array.replicate 64 (.byte 0), a1, .malloc⟩] }

def runOne (a0 a1 : Nat) (fn : String) : Option H.Val := do
  let m ← (readMod fn).toOption
  let f := m.funcs.headD default
  let blk ← f.blocks.head?
  let ctx : H.Ctx := ⟨fun _ => none, m.structs, m.globals⟩
  let env₀ : H.HEnv := (((({} : H.HEnv).insert 0 (.ptr 0 0)).insert 13 (.ptr 1 0)).insert 2 (.int 256 5)).insert 1 (.int 64 7)
  let r ← blk.body.foldlM (fun (acc : H.HEnv × H.State) s => match H.stepInst ctx default acc.1 acc.2 s.inst with
    | .ok vals st' => some ((s.dsts.zip vals).foldl (fun e p => e.insert p.1.1 p.2) acc.1, st')
    | _ => none) (env₀, stAt a0 a1)
  let o ← blk.term.ops.head?
  H.evalOp r.1 o

/-- Two address words for block 0 (and 1): low, and near the top of the words (the words of `v0 + k` wrap). -/
def addrs : List (Nat × Nat) := [(0x80, 0x1000), (2 ^ 256 - 100, 8)]

/-- H runs the input and the output to the value `v` under each address assignment. -/
def sameRun (fin fout : String) (v : H.Val) : Bool :=
  addrs.all fun (a0, a1) => decide (runOne a0 a1 fin = some v) && decide (runOne a0 a1 fout = some v)

/-- H runs the input and the output to different values under an address assignment (the rule would not be an equality). -/
def differ (fin fout : String) : Bool :=
  addrs.any fun (a0, a1) => match runOne a0 a1 fin, runOne a0 a1 fout with
    | some x, some y => !decide (x = y)
    | _, _ => false

#guard runOne 0x80 0x1000 (one (pin ++ "\nreturn v5;")) == some (.ptr 0 0)
#guard runOne 0x80 0x1000 (one "v5.i256 = add v2 2.i256;\nreturn v5;") == some (.int 256 7)

-- R-const: a fold of immediates (`ImmFold.foldOf`); mutants: another constant, another width
#guard acceptsMut (one "v6.i256 = add 2.i256 3.i256;\nv7.i256 = mul v6 v6;\nreturn v7;") (one "v7.i256 = mul 5.i256 5.i256;\nreturn v7;")
  [("mul 5.i256 5.i256", "mul 6.i256 6.i256"), ("mul 5.i256 5.i256", "mul 5.i64 5.i64")]
-- a chain of folds through the aliases: `sub x x` of a pointer is 0, then `and 0 63`, `shl 3 0`, then `add y 0` (as in Modexp
-- `large_power`); every one read only by the next (`fill`)
def chainF : String := pin ++ "\nv6.i256 = sub v5 v5;\nv8.i256 = and v6 63.i256;\nv9.i256 = shl 3.i256 v8;\nv10.i256 = add v2 v9;\n" ++
  "v7.i256 = mul v10 v2;\nreturn v7;"
#guard acceptsMut (one chainF) (one (pin ++ "\nv7.i256 = mul v2 v2;\nreturn v7;")) [("mul v2 v2", "mul v5 v2")]
#guard sameRun (one chainF) (one (pin ++ "\nv7.i256 = mul v2 v2;\nreturn v7;")) (.int 256 25)

-- c3c: a pointer compared with itself (one word at one state): `gt x x` is 0, `ge x x` is 1; mutants: the other constants
#guard acceptsMut (one (pin ++ "\nv6.i1 = gt v5 v5;\nv8.i1 = ge v5 v5;\nv9.i1 = or v6 v8;\nv7.i256 = zext v9 i256;\nreturn v7;"))
  (one (pin ++ "\nv9.i1 = or 0.i1 1.i1;\nv7.i256 = zext v9 i256;\nreturn v7;"))
  [("or 0.i1 1.i1", "or 1.i1 1.i1"), ("or 0.i1 1.i1", "or 0.i1 0.i1")]
-- two different values are not compared with themselves
#guard rejects "which no fold" (one (pin ++ "\nv6.i1 = gt v5 v2;\nv7.i256 = zext v6 i256;\nreturn v7;"))
  (one (pin ++ "\nv7.i256 = zext 0.i1 i256;\nreturn v7;"))

-- c3s: `sub x x` of a pointer is the integer 0 (the difference of its word with itself); mutants: 1, the pointer
def subSelfIn : String := pin ++ "\nv6.i256 = sub v5 v5;\nv7.i256 = add v6 v2;\nreturn v7;"
def subSelfOut : String := pin ++ "\nv7.i256 = add 0.i256 v2;\nreturn v7;"
#guard acceptsMut (one subSelfIn) (one subSelfOut) [("add 0.i256 v2", "add 1.i256 v2"), ("add 0.i256 v2", "add v5 v2")]
#guard sameRun (one subSelfIn) (one subSelfOut) (.int 256 5)

-- c4a: `add x 0` of a pointer keeps it (`identityBin`, `ptrBin .add`); mutant: another value
def addZeroIn : String := pin ++ "\nv6.i256 = add v5 0.i256;\nv7.i256 = mload v6 i256;\nreturn v7;"
def addZeroOut : String := pin ++ "\nv7.i256 = mload v5 i256;\nreturn v7;"
#guard acceptsMut (one addZeroIn) (one addZeroOut) [("mload v5", "mload v2")]
#guard sameRun (one addZeroIn) (one addZeroOut) (.int 256 0)
-- `mul x 1` at `i256` is refused.  H: `v5` holds `ptr 0 0`; `mul v5 1` is the integer of its word (`.int 256 0x80`), the output would
-- bind the pointer; `trunc_nuw · i64` of it is defined in the input and `ub` in the output (a pointer to a narrow type).
def mulOneIn : String := pin ++ "\nv6.i256 = mul v5 1.i256;\nreturn v6;"
#guard rejects "nor what an identity" (one mulOneIn) (one (pin ++ "\nreturn v5;"))
#guard differ (one mulOneIn) (one (pin ++ "\nreturn v5;"))

-- c4s: `shr 0`, `shl 0` of an `evm_mload_bytes` result (an integer: `IntVars (intSrcs f)`); mutant: another value
def ldShr : String := "v5.i256 = evm_mload_bytes v0 4.i256;\nv6.i256 = shr 0.i256 v5;\nv7.i256 = add v6 v2;\nreturn v7;"
def ldOut : String := "v5.i256 = evm_mload_bytes v0 4.i256;\nv7.i256 = add v5 v2;\nreturn v7;"
#guard acceptsMut (one ldShr) (one ldOut) [("add v5 v2", "add v2 v2")]
#guard accepts (one (ldShr.replace "shr 0.i256" "shl 0.i256")) (one ldOut)
-- `shr 0 x` of an `i256` parameter is refused (an internal function's parameter may hold a pointer: `shr 0` of `ptr b o` is the
-- integer of its word, as `mul x 1` above); and of a `ptr_to_int`, which does hold one here
#guard rejects "nor what an identity" (one "v6.i256 = shr 0.i256 v2;\nv7.i256 = add v6 v2;\nreturn v7;") (one "v7.i256 = add v2 v2;\nreturn v7;")
def shrPtrIn : String := pin ++ "\nv6.i256 = shr 0.i256 v5;\nreturn v6;"
#guard rejects "nor what an identity" (one shrPtrIn) (one (pin ++ "\nreturn v5;"))
#guard differ (one shrPtrIn) (one (pin ++ "\nreturn v5;"))

-- c1: cancellation by an immediate, of a pointer: `sub (add k x) k`, `sub (add x k) k`, `add (sub x k) k`, `add k (sub x k)` are `x`
-- (`ptrBin` keeps the origin of `add` on either side and of `sub` with the pointer first); H runs both to `ptr 0 0` under the two
-- address assignments; mutants: another value
def c1a : String := pin ++ "\nv6.i256 = add 32.i256 v5;\nv8.i256 = sub v6 32.i256;\nv7.i256 = mload v8 i256;\nreturn v8;"
def c1aOut : String := pin ++ "\nv6.i256 = add 32.i256 v5;\nv7.i256 = mload v5 i256;\nreturn v5;"
#guard acceptsMut (one c1a) (one c1aOut) [("return v5", "return v6"), ("mload v5", "mload v6")]
#guard sameRun (one c1a) (one c1aOut) (.ptr 0 0)
def c1b : String := pin ++ "\nv6.i256 = add v5 32.i256;\nv8.i256 = sub v6 32.i256;\nreturn v8;"
#guard accepts (one c1b) (one (pin ++ "\nv6.i256 = add v5 32.i256;\nreturn v5;"))
#guard sameRun (one c1b) (one (pin ++ "\nv6.i256 = add v5 32.i256;\nreturn v5;")) (.ptr 0 0)
def c1c : String := pin ++ "\nv6.i256 = sub v5 64.i256;\nv8.i256 = add v6 64.i256;\nreturn v8;"
#guard accepts (one c1c) (one (pin ++ "\nv6.i256 = sub v5 64.i256;\nreturn v5;"))
#guard sameRun (one c1c) (one (pin ++ "\nv6.i256 = sub v5 64.i256;\nreturn v5;")) (.ptr 0 0)
def c1d : String := pin ++ "\nv6.i256 = sub v5 64.i256;\nv8.i256 = add 64.i256 v6;\nreturn v8;"
#guard accepts (one c1d) (one (pin ++ "\nv6.i256 = sub v5 64.i256;\nreturn v5;"))
#guard sameRun (one c1d) (one (pin ++ "\nv6.i256 = sub v5 64.i256;\nreturn v5;")) (.ptr 0 0)
-- an integer `x` of another width
#guard accepts (one "v6.i64 = add 3.i64 v1;\nv8.i64 = sub v6 3.i64;\nv7.i256 = zext v8 i256;\nreturn v7;")
  (one "v6.i64 = add 3.i64 v1;\nv7.i256 = zext v1 i256;\nreturn v7;")
-- the two `k` differ
#guard rejects "nor what an identity" (one (pin ++ "\nv6.i256 = add 32.i256 v5;\nv8.i256 = sub v6 64.i256;\nreturn v8;"))
  (one (pin ++ "\nv6.i256 = add 32.i256 v5;\nreturn v5;"))
-- a variable `k` is refused.  H: `v9` holds `ptr 1 0`; `add v5 v9` is the integer of the sum of the two words, `sub` of `v9` from it
-- the integer of `v5`'s word, not the pointer (`trunc_nuw` to `i64` defined in the input, `ub` in the output)
def varK : String := pin ++ "\nv9.i256 = ptr_to_int v13 i256;\nv6.i256 = add v5 v9;\nv8.i256 = sub v6 v9;\nreturn v8;"
def varKOut : String := pin ++ "\nv9.i256 = ptr_to_int v13 i256;\nv6.i256 = add v5 v9;\nreturn v5;"
#guard rejects "nor what an identity" (one varK) (one varKOut)
#guard differ (one varK) (one varKOut)
-- `sub k (sub k x)` is refused (an identity of integers only).  H: `sub 32 v5` of a pointer is the integer `32 - word`, and `sub 32`
-- of that the integer of the word, not the pointer
def subSub : String := pin ++ "\nv6.i256 = sub 32.i256 v5;\nv8.i256 = sub 32.i256 v6;\nreturn v8;"
def subSubOut : String := pin ++ "\nv6.i256 = sub 32.i256 v5;\nreturn v5;"
#guard rejects "nor what an identity" (one subSub) (one subSubOut)
#guard differ (one subSub) (one subSubOut)

-- c2: `sub (add k x) x` is `k`, for a pointer the difference of two words at one state; H runs both to 133 under the two address
-- assignments (under the second, the word of `v6` wraps past `2 ^ 256`); mutant: another constant
def c2a : String := pin ++ "\nv6.i256 = add 128.i256 v5;\nv8.i256 = sub v6 v5;\nv7.i256 = add v8 v2;\nreturn v7;"
def c2aOut : String := pin ++ "\nv6.i256 = add 128.i256 v5;\nv7.i256 = add 128.i256 v2;\nreturn v7;"
#guard acceptsMut (one c2a) (one c2aOut) [("add 128.i256 v2", "add 129.i256 v2"), ("add 128.i256 v2", "add v5 v2")]
#guard sameRun (one c2a) (one c2aOut) (.int 256 133)
def c2b : String := pin ++ "\nv6.i256 = add v5 32.i256;\nv8.i256 = sub v6 v5;\nv7.i256 = add v8 v2;\nreturn v7;"
#guard accepts (one c2b) (one (pin ++ "\nv6.i256 = add v5 32.i256;\nv7.i256 = add 32.i256 v2;\nreturn v7;"))
#guard sameRun (one c2b) (one (pin ++ "\nv6.i256 = add v5 32.i256;\nv7.i256 = add 32.i256 v2;\nreturn v7;")) (.int 256 37)
-- `add (sub k x) x` is refused (an identity of integers only).  H: `sub 32 v5` of a pointer is the integer `32 - word`, and `add` of the
-- pointer to it keeps the origin: `ptr 0 (32 - word)`, not 32
def subAdd : String := pin ++ "\nv6.i256 = sub 32.i256 v5;\nv8.i256 = add v6 v5;\nreturn v8;"
def subAddOut : String := pin ++ "\nv6.i256 = sub 32.i256 v5;\nreturn 32.i256;"
#guard rejects "which no fold" (one subAdd) (one subAddOut)
#guard differ (one subAdd) (one subAddOut)
-- a variable `k` (a pointer `q`) in `sub (add q x) x`: the integer of `q`'s word, not `q`
def varK2 : String := pin ++ "\nv9.i256 = ptr_to_int v13 i256;\nv6.i256 = add v9 v5;\nv8.i256 = sub v6 v5;\nreturn v8;"
def varK2Out : String := pin ++ "\nv9.i256 = ptr_to_int v13 i256;\nv6.i256 = add v9 v5;\nreturn v9;"
#guard rejects "nor what an identity" (one varK2) (one varK2Out)
#guard differ (one varK2) (one varK2Out)

-- the WETH9 `return_value` shape: `v8 = sub (add 32 v5) 32` read only by `sub v6 v8` (filled), the dead `gt v5 v8` removed
def wethIn : String := pin ++ "\nv6.i256 = add 32.i256 v5;\nv8.i256 = sub v6 32.i256;\nv9.i256 = sub v6 v8;\nv10.i1 = gt v5 v8;\n" ++
  "v7.i256 = add v9 v2;\nreturn v7;"
def wethOut : String := pin ++ "\nv6.i256 = add 32.i256 v5;\nv7.i256 = add 32.i256 v2;\nreturn v7;"
#guard acceptsMut (one wethIn) (one wethOut) [("add 32.i256 v2", "add 64.i256 v2")]
#guard sameRun (one wethIn) (one wethOut) (.int 256 37)

-- a representative filled for a lost statement read only by lost statements (`v8 = sub v2 1`, merged into `v6`), then `sub v6 v6` is 0
def fillIn : String := "v6.i256 = sub v2 1.i256;\nv8.i256 = sub v2 1.i256;\nv9.i256 = sub v8 v6;\nv7.i256 = add v9 v2;\nreturn v7;"
def fillOut : String := "v6.i256 = sub v2 1.i256;\nv7.i256 = add 0.i256 v2;\nreturn v7;"
#guard acceptsMut (one fillIn) (one fillOut) [("add 0.i256 v2", "add 1.i256 v2")]
-- `sub (add k x) z` with another `z` is not `k`
#guard rejects "which no fold" (one (pin ++ "\nv6.i256 = add 32.i256 v5;\nv8.i256 = sub v6 v2;\nv7.i256 = add v8 v2;\nreturn v7;"))
  (one (pin ++ "\nv6.i256 = add 32.i256 v5;\nv7.i256 = add 32.i256 v2;\nreturn v7;"))

-- a wrong entry is refused by the check, whatever the inference: `v6 ↦ v2` for `v6 = add v5 0`, `v8 ↦ v6` for a cancellation, an
-- immediate `v6 ↦ 1` for `sub x x`; and what the inference gives for the accepted pairs is accepted
#guard match read (one addZeroIn), read (one c1a), read (one subSelfIn) with
  | .ok f₁, .ok f₂, .ok f₃ =>
    !Gvn.aliasesOkSt f₁ [(6, .var 2)] && !Gvn.aliasesOkSt f₂ [(8, .var 6)] && !Gvn.aliasesOkSt f₃ [(6, .imm 256 1)] &&
      Gvn.aliasesOkSt f₁ [(6, .var 5)] && Gvn.aliasesOkSt f₂ [(8, .var 5)] && Gvn.aliasesOkSt f₃ [(6, .imm 256 0)]
  | _, _, _ => false

end Fe.Sonatina.Stage3.Place.Gvn.Tests
