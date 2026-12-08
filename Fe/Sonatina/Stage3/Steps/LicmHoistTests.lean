import Fe.Sonatina.Stage3.Steps.LicmHoist
import Fe.Sonatina.H.Parse

/-!
# Tests of the hoist of pure statements (`Stage3/Steps/LicmHoist.lean`, `s3/licm`)

`LicmHoist.hoistCheck g ms` on hand-written functions in the IR text syntax: `g` is the function whose moved statements have
the ids `w`, and each move `⟨w, v, p⟩` copies the statement of `w` to the end of block `p` under the fresh id `v`.  Each accepted
pair is accepted by `hoistCheck` and by `whyHoist`, each refused one refused by both, for the reason `whyHoist` names.  A text
that does not parse, or has no function, is a failed test (`read` is an `Except`), and the shapes of the texts are guarded, so no
test passes on an empty function.  Each accepted pair is also checked for what `hoistAdd` builds (the text of the function with
the copies) and refused under three mutations of its first move (the block of an exit, an id no statement defines, a fresh id
that is the moved id).

Accepted (a real loop: `block0` the preheader, `block1` the header with a phi, `block2` the body, a back edge `block2` to
`block1`, `block3` the exit): a `gep` with a variable base and two immediate indices; a `sym_addr`; an `is_zero` of an `i64`
variable, and of an `i256` one (a parameter, the header's phi: it may hold a pointer, whose word depends on the state, and the check
is at `Rel.eqSubV`), and of a pointer; the other pure statements of one value (`Gvn.pureOne`), whose value may read the state as
that `is_zero` does: a `bitcast` of a pointer, an `add`, a `shl`, an `lt`, an `evm_keccak256_words`, a chain of two; a `gep` and a `sym_addr` together, in the order of the moves, in both orders; a chain, the second `gep` reading
the first (the copy reads the first's new id); the header as the block the copy goes to.

Refused: an operand of the moved statement defined in the loop (not available at the preheader), also for an `is_zero` of an
`i256` value and an `add`; a `gep` with a variable index; a chain listed in the other order (the first's result is not available
when the second is added); a fresh id already used; two moves with one fresh id; a statement with two results; a statement that is
not of the three classes nor pure (an `mload`, an `evm_sload`); a `trunc_nuw` (`ub` on a value that does not fit, so its copy would
not be `Pure`); an id no statement defines; a block that does not
exist; a preheader that does not dominate the old place (a sibling branch, the exit, the block of the statement itself).
-/

namespace Fe.Sonatina.Stage3.Place.LicmHoist.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def globalA : String := "global private const [i64; 3] $a = [10, 20, 30];\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ globalA ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

def run (fn : String) (ms : List Move) : Except String (Bool × Option String) := do
  let g ← read fn
  return (hoistCheck g ms, whyHoist g ms)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (fn : String) (ms : List Move) : Bool :=
  match run fn ms with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (fn : String) (ms : List Move) : Bool :=
  match run fn ms with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (fn : String) (ms : List Move) : Bool :=
  match run fn ms with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- `hoistAdd g ms` is the function of the text `out`. -/
def adds (fn out : String) (ms : List Move) : Bool :=
  match read fn, read out with
  | .ok g, .ok o => decide (hoistAdd g ms = o) || dbgTrace s!"hoistAdd built {repr (hoistAdd g ms)}" fun _ => false
  | _, _ => false

/-- The pair is accepted, builds the text `out`, and is refused when the first move goes to the exit block, when its id is one no
    statement defines, and when its fresh id is the moved id. -/
def acceptsMut (fn out : String) (ms : List Move) : Bool :=
  accepts fn ms && adds fn out ms &&
    match ms with
    | [] => false
    | m :: rest =>
      refuses fn ({ m with p := 3 } :: rest) && refuses fn ({ m with w := 99 } :: rest) && refuses fn ({ m with v := m.w } :: rest)

/-- The loop: `block0` is the preheader, holding `pre`; `block2` the body, holding `body` and then reading `res`. -/
def loopFn (pre body res : String) : String := (("
func private %f(v0.*[i256; 4], v1.i64, v2.i256, v11.i1) -> i256 {
    block0:
        @P@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block2);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 @R@;
        jump block1;
    block3:
        return v3;
}
".replace "@P@" pre).replace "@B@" body).replace "@R@" res

def gepBody : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v6.i256 = mload v5 i256;"

#guard blocks (loopFn "" gepBody "v6") == some [0, 1, 2, 3]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone

/-! ## Accepted -/

-- a `gep` of a variable base and two immediate indices
#guard acceptsMut (loopFn "" gepBody "v6") (loopFn "v15.*i256 = gep v0 0.i64 2.i64;" gepBody "v6") [⟨5, 15, 0⟩]

-- the uses of `v5` read the copy after the aliases: the hop `mapFunc`
#guard match read (loopFn "" gepBody "v6"), read (loopFn "v15.*i256 = gep v0 0.i64 2.i64;" "v5.*i256 = gep v0 0.i64 2.i64;
        v6.i256 = mload v15 i256;" "v6") with
  | .ok g, .ok o => decide (ImmFold.mapFunc (aliasesOf [⟨5, 15, 0⟩]) (hoistAdd g [⟨5, 15, 0⟩]) = o)
  | _, _ => false

-- a `sym_addr`
#guard acceptsMut (loopFn "" "v5.i256 = sym_addr $a;" "v5") (loopFn "v15.i256 = sym_addr $a;" "v5.i256 = sym_addr $a;" "v5") [⟨5, 15, 0⟩]

-- an `is_zero` of an `i64` variable, and of an `i1` one
#guard acceptsMut (loopFn "" "v5.i1 = is_zero v1;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v15.i1 = is_zero v1;" "v5.i1 = is_zero v1;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]
-- an `is_zero` of an `i256` variable, which may hold a pointer (whose word depends on the state): the parameter `v2`, hoisted to the
-- preheader, and the header's phi `v3`, hoisted to the header (it is available at the end of the header)
#guard acceptsMut (loopFn "" "v5.i1 = is_zero v2;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v15.i1 = is_zero v2;" "v5.i1 = is_zero v2;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]
#guard accepts (loopFn "" "v5.i1 = is_zero v3;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 1⟩]
#guard accepts (loopFn "" "v5.i1 = is_zero v11;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]

-- an `is_zero` of a pointer
#guard acceptsMut (loopFn "" "v5.i1 = is_zero v0;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v15.i1 = is_zero v0;" "v5.i1 = is_zero v0;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]

-- the other pure statements of one value: a `bitcast` of a pointer, arithmetic, a comparison, `evm_keccak256_words`
#guard acceptsMut (loopFn "" "v5.*i256 = bitcast v0 *i256;
        v6.i256 = mload v5 i256;" "v6") (loopFn "v15.*i256 = bitcast v0 *i256;" "v5.*i256 = bitcast v0 *i256;
        v6.i256 = mload v5 i256;" "v6") [⟨5, 15, 0⟩]
#guard acceptsMut (loopFn "" "v5.i256 = add v2 v2;" "v5") (loopFn "v15.i256 = add v2 v2;" "v5.i256 = add v2 v2;" "v5") [⟨5, 15, 0⟩]
#guard acceptsMut (loopFn "" "v5.i1 = lt v2 7.i256;
        v6.i256 = zext v5 i256;" "v6") (loopFn "v15.i1 = lt v2 7.i256;" "v5.i1 = lt v2 7.i256;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]
#guard acceptsMut (loopFn "" "v5.i256 = evm_keccak256_words v2 v2;" "v5")
  (loopFn "v15.i256 = evm_keccak256_words v2 v2;" "v5.i256 = evm_keccak256_words v2 v2;" "v5") [⟨5, 15, 0⟩]
-- a chain: the copy of the `shl` reads the copy of the `add`
#guard acceptsMut (loopFn "" "v5.i256 = add v2 1.i256;
        v7.i256 = shl 3.i256 v5;" "v7") (loopFn "v15.i256 = add v2 1.i256;
        v17.i256 = shl 3.i256 v15;" "v5.i256 = add v2 1.i256;
        v7.i256 = shl 3.i256 v5;" "v7") [⟨5, 15, 0⟩, ⟨7, 17, 0⟩]

def twoBody : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v7.i256 = sym_addr $a;
        v6.i256 = mload v5 i256;
        v8.i256 = add v6 v7;"

-- two statements, in the order of the moves, in both orders
#guard acceptsMut (loopFn "" twoBody "v8") (loopFn "v15.*i256 = gep v0 0.i64 2.i64;
        v17.i256 = sym_addr $a;" twoBody "v8") [⟨5, 15, 0⟩, ⟨7, 17, 0⟩]
#guard acceptsMut (loopFn "" twoBody "v8") (loopFn "v17.i256 = sym_addr $a;
        v15.*i256 = gep v0 0.i64 2.i64;" twoBody "v8") [⟨7, 17, 0⟩, ⟨5, 15, 0⟩]

def chainBody : String := "v5.*i256 = gep v0 0.i64 2.i64;
        v7.*i256 = gep v5 1.i64;
        v6.i256 = mload v7 i256;"

-- a chain: the copy of the second reads the first's new id
#guard acceptsMut (loopFn "" chainBody "v6") (loopFn "v15.*i256 = gep v0 0.i64 2.i64;
        v17.*i256 = gep v15 1.i64;" chainBody "v6") [⟨5, 15, 0⟩, ⟨7, 17, 0⟩]

-- the header dominates the body: a copy at the end of the header's body
#guard accepts (loopFn "" gepBody "v6") [⟨5, 15, 1⟩]
#guard adds (loopFn "" gepBody "v6") (loopFn "" gepBody "v6") []

/-! ## Refused -/

-- the operand of the moved statement is defined in the loop: not available at the preheader
def loopOperand : String := "v10.*i256 = gep v0 0.i64 1.i64;
        v5.*i256 = gep v10 1.i64;
        v6.i256 = mload v5 i256;"
#guard rejects "strict SSA" (loopFn "" loopOperand "v6") [⟨5, 15, 0⟩]
-- (the operand moved too, in the right order, is accepted)
#guard accepts (loopFn "" loopOperand "v6") [⟨10, 20, 0⟩, ⟨5, 15, 0⟩]
-- an operand that is a phi of the header
#guard rejects "strict SSA" (loopFn "" "v5.i1 = is_zero v3;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]

-- an `is_zero` of an `i256` value the loop defines is not available at the preheader
#guard rejects "strict SSA" (loopFn "" "v7.i256 = add v2 1.i256;
        v5.i1 = is_zero v7;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]
-- an `add` of a value the loop defines (the header's phi) is not available at the preheader
#guard rejects "strict SSA" (loopFn "" "v5.i256 = add v3 1.i256;" "v5") [⟨5, 15, 0⟩]

-- a `gep` with a variable index
#guard rejects "immediate indices" (loopFn "" "v5.*i256 = gep v0 0.i64 v1;
        v6.i256 = mload v5 i256;" "v6") [⟨5, 15, 0⟩]

-- a chain listed in the other order: the first's result is not available when the second is added
#guard rejects "strict SSA" (loopFn "" chainBody "v6") [⟨7, 17, 0⟩, ⟨5, 15, 0⟩]

-- the fresh id is used: by a statement, by a parameter, by the other move
#guard rejects "already used" (loopFn "" gepBody "v6") [⟨5, 6, 0⟩]
#guard rejects "already used" (loopFn "" gepBody "v6") [⟨5, 2, 0⟩]
#guard rejects "same fresh id" (loopFn "" twoBody "v8") [⟨5, 15, 0⟩, ⟨7, 15, 0⟩]

-- a statement that is neither of the three classes nor pure: a load, a storage read
#guard rejects "not a gep" (loopFn "" "v5.i256 = mload v0 i256;" "v5") [⟨5, 15, 0⟩]
#guard rejects "not a gep" (loopFn "" "v5.i256 = evm_sload v2;" "v5") [⟨5, 15, 0⟩]
-- a `trunc_nuw` is `ub` on a value that does not fit: its copy in the preheader would not be `Pure`
#guard rejects "other than a trunc_nuw" (loopFn "" "v5.i64 = trunc_nuw v2 i64;
        v6.i256 = zext v5 i256;" "v6") [⟨5, 15, 0⟩]

-- an id no statement defines, and a block that does not exist
#guard rejects "defined by no statement" (loopFn "" gepBody "v6") [⟨55, 15, 0⟩]
#guard rejects "not in the function" (loopFn "" gepBody "v6") [⟨5, 15, 99⟩]

-- a statement with two results
#guard match read (loopFn "" gepBody "v6") with
  | .ok g =>
    let g2 : HFunc := { g with blocks := g.blocks.map fun b =>
      { b with body := b.body.map fun s => match s.dsts with
        | [d] => if d.1 == 5 then { s with dsts := [d, (25, .int 256)] } else s
        | _ => s } }
    hoistCheck g2 [⟨5, 15, 0⟩] == false && (whyHoist g2 [⟨5, 15, 0⟩]).any (has · "not exactly one result")
  | .error _ => false

-- the preheader does not dominate the old place
def sibling (blockTo : String) : String := "
func private %f(v0.*[i256; 4], v1.i64, v2.i256) -> i256 {
    block0:
        v4.i1 = lt v1 v2;
        br v4 block1 block2;
    block1:
        jump block3;
    block2:
        @B@
        jump block3;
    block3:
        return v2;
}
".replace "@B@" blockTo

-- a block that is a sibling branch of the block of the statement
#guard blocks (sibling gepBody) == some [0, 1, 2, 3]
#guard rejects "dominate" (sibling gepBody) [⟨5, 15, 1⟩]
-- the same for an `is_zero` of an `i256` variable: the sibling branch does not dominate its old place, the entry block does
#guard rejects "dominate" (sibling "v5.i1 = is_zero v2;") [⟨5, 15, 1⟩]
#guard accepts (sibling "v5.i1 = is_zero v2;") [⟨5, 15, 0⟩]
-- the entry block dominates it
#guard accepts (sibling gepBody) [⟨5, 15, 0⟩]
-- the exit does not (it comes after), nor does the block of the statement itself (the copy is after the old statement)
#guard rejects "dominate" (sibling gepBody) [⟨5, 15, 3⟩]
#guard rejects "dominate" (sibling gepBody) [⟨5, 15, 2⟩]
#guard rejects "dominate" (loopFn "" gepBody "v6") [⟨5, 15, 2⟩]

end Fe.Sonatina.Stage3.Place.LicmHoist.Tests
