import Fe.Sonatina.Stage3.Steps.Lsr
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `loop_strength_reduce` (`Stage3/Steps/Lsr.lean`, `s3/loops`)

`Lsr.checkFunc structs fams f f'` on hand-written pairs in the IR text syntax: `f` is the function before the pass, `f'` after it,
`fams` the recurrences the compiler recorded (`OptFacts.Strength`, read by `Lsr.famsFor`).  Each accepted pair is accepted by
`checkFunc` and by `whyFunc`, each refused one refused by both, for the reason `whyFunc` names where a test says so.  A text that does not
parse, or has no function, is a failed test (`read` is an `Except`), and the shapes of the texts are guarded.  Each accepted pair is also
refused under mutations of its output.

The loop: `block0` the preheader, `block1` the header with the induction variable `v3` (init 0, step 1), `block2` the body and latch,
`block3` the exit; `v0` the base, a parameter `*[i256; 4]`.  Accepted: an access of `gep v0 0.i256 v3` read through the new phi `v11`
(init `ptr_to_int v0`, step `add v11 32`); an index `add v3 2` (the access reads `add v11 64`); an index `sub v3 1` and an init chain
`sub _ 32`; an access read through `sub v11 32`; two accesses of one address; two recurrences over one induction variable, one of them
under a `bitcast`; a function left as it is.

Refused: a wrong coefficient, init, step, offset; a base defined in the loop; an induction variable stepped by a variable; the new phi's
latch operand wrong; the new phi in scope after its use; a created preheader (by `Lsr.checkFunc` alone: `LsrPTests` has the pairs `LsrP.checkFunc` accepts); an index term with a cast (`trunc`, `zext`, `bitcast`,
`int_to_ptr`, `ptr_to_int`), and an address term with a cast other than `bitcast` to a pointer and `ptr_to_int`; a negative narrow constant
`gep` index and a narrow first index; an old address replaced by two different new ones; two recurrences with the same phi; a record
that names no recurrence.
-/

namespace Fe.Sonatina.Stage3.Place.Lsr.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def readMod (fn : String) : Except String HModule :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => if m.funcs.isEmpty then .error "no function" else .ok m
  | .error e => .error e

def read (fn : String) : Except String HFunc := (readMod fn).map (·.funcs.headD default)

def blocks (fn : String) : Option (List Nat) := (read fn).toOption.map fun f => f.blocks.map (·.id)

/-- A recorded recurrence: header, preheader, latch, induction variable, base, coefficient, constant, phi, init, step value. -/
def rec' (hdr pre latch iv base : Nat) (coeff c : Int) (phi initAddr stepValue : Nat) (step : Int := 1) : OptFacts.Strength :=
  { header := hdr, latch, preheader := pre, iv, init := .imm 0, step, base := some (.val base), coeffBytes := coeff,
    constBytes := c, stepBytes := coeff * step, phi, initAddr, stepValue, users := [] }

/-- The recurrence of the loop below: the access of `v0 + 32 * v3` read through the phi `v11` (init `v10`, step `v12`). -/
def sBase : OptFacts.Strength := rec' 1 0 2 3 0 32 0 11 10 12

def run (S : List OptFacts.Strength) (f f' : String) : Except String (Bool × Option String) := do
  let m ← readMod f
  let fa ← read f
  let fb ← read f'
  let fams := Lsr.famsFor [{ func := fa.name, strength := S }] fa fb
  return (Lsr.checkFunc m.structs fams fa fb, Lsr.whyFunc m.structs fams fa fb)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (S : List OptFacts.Strength) (f f' : String) : Bool :=
  match run S f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (S : List OptFacts.Strength) (f f' : String) : Bool :=
  match run S f f' with
  | .ok (false, some _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (S : List OptFacts.Strength) (f f' : String) : Bool :=
  match run S f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (S : List OptFacts.Strength) (f f' : String) (muts : List (String × String)) : Bool :=
  accepts S f f' && muts.all fun (a, a') => has f' a && refuses S f (f'.replace a a')

/-- The loop: `pre` in the preheader, `phi` after the induction variable's phi, `body` (before the induction variable's step) and
    `step` (after it) in the body, `stepV` the induction variable's step operand. -/
def loopFn (pre phi body step : String) (stepV : String := "1.i256") : String := (((("
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        @PRE@
        jump block1;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block2);
        @PHI@
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @BODY@
        v9.i256 = add v3 @SV@;
        @STEP@
        jump block1;
    block3:
        return v3;
}
".replace "@PRE@" pre).replace "@PHI@" phi).replace "@BODY@" body).replace "@STEP@" step).replace "@SV@" stepV

def inBody : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;"
def outBody : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;"
def outPre : String := "v10.i256 = ptr_to_int v0 i256;"
def outPhi : String := "v11.i256 = phi (v10 block0) (v12 block2);"
def outStep : String := "v12.i256 = add v11 32.i256;"

def fIn : String := loopFn "" "" inBody ""
def fOut : String := loopFn outPre outPhi outBody outStep

#guard blocks fIn == some [0, 1, 2, 3]
#guard blocks fOut == some [0, 1, 2, 3]
#guard (read "func nonsense").toOption.isNone
#guard (read "").toOption.isNone

/-! ## Accepted -/

-- one access of `v0 + 32 * v3`, read through the new phi
#guard accepts [sBase] fIn fOut
-- under mutations of the output: the coefficient, the init, the step, the base, the phi's operands
#guard acceptsMut [sBase] fIn fOut
  [("add v11 32.i256", "add v11 64.i256"), ("add v11 32.i256", "add v11 31.i256"),
   ("ptr_to_int v0 i256;", "add v0 32.i256;"), ("phi (v10 block0) (v12 block2)", "phi (v10 block0) (v10 block2)"),
   ("phi (v10 block0) (v12 block2)", "phi (v12 block2) (v10 block0) (v10 block2)"),
   ("mload v11 i256", "mload v10 i256"), ("mload v11 i256", "mload v12 i256"), ("add v11 32.i256", "add v12 32.i256")]
-- nothing changed
#guard accepts [] fIn fIn
-- a pair with no record that is otherwise a legal addition (a phi added, nothing replaced) is accepted too
#guard accepts [] fIn (loopFn "" "v11.i256 = phi (0.i256 block0) (v12 block2);" inBody "v12.i256 = add v11 32.i256;")

-- a constant: `gep v0 0.i256 (add v3 1.i256)` is `v0 + 32 + 32 * v3`; the init chain adds 32
def inC : String := "v7.i256 = add v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;"
def outC : String := "v7.i256 = add v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v11 i256;"
def outPreC : String := "v14.i256 = ptr_to_int v0 i256;
        v10.i256 = add v14 32.i256;"
def sC : OptFacts.Strength := rec' 1 0 2 3 0 32 32 11 10 12
#guard accepts [sC] (loopFn "" "" inC "") (loopFn outPreC outPhi outC outStep)
#guard acceptsMut [sC] (loopFn "" "" inC "") (loopFn outPreC outPhi outC outStep)
  [("add v14 32.i256", "add v14 64.i256"), ("add v14 32.i256", "add v14 0.i256")]
-- the record's constant is wrong
#guard refuses [rec' 1 0 2 3 0 32 0 11 10 12] (loopFn "" "" inC "") (loopFn outPreC outPhi outC outStep)
#guard refuses [rec' 1 0 2 3 0 32 64 11 10 12] (loopFn "" "" inC "") (loopFn outPreC outPhi outC outStep)

-- an offset: the access of `v0 + 32 * (v3 + 2)` reads `v11 + 64`, an add before the access
def inO : String := "v7.i256 = add v3 2.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;"
def outO : String := "v7.i256 = add v3 2.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v13.i256 = add v11 64.i256;
        v6.i256 = mload v13 i256;"
#guard accepts [sBase] (loopFn "" "" inO "") (loopFn outPre outPhi outO outStep)
#guard acceptsMut [sBase] (loopFn "" "" inO "") (loopFn outPre outPhi outO outStep)
  [("add v11 64.i256", "add v11 32.i256"), ("add v11 64.i256", "add v11 63.i256"), ("add v11 64.i256", "sub v11 64.i256"),
   ("mload v13 i256", "mload v11 i256")]
-- the add after the access it serves: the use is before the definition
#guard refuses [sBase] (loopFn "" "" inO "") (loopFn outPre outPhi "v7.i256 = add v3 2.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v13 i256;
        v13.i256 = add v11 64.i256;" outStep)

-- `sub`: the index `sub v3 1` and an init chain `sub _ 32`; the access reads `v11`
def inS : String := "v7.i256 = sub v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;"
def outS : String := "v7.i256 = sub v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v11 i256;"
def outPreS : String := "v14.i256 = ptr_to_int v0 i256;
        v10.i256 = sub v14 32.i256;"
def sS : OptFacts.Strength := rec' 1 0 2 3 0 32 (2 ^ 256 - 32) 11 10 12
#guard accepts [sS] (loopFn "" "" inS "") (loopFn outPreS outPhi outS outStep)
#guard acceptsMut [sS] (loopFn "" "" inS "") (loopFn outPreS outPhi outS outStep)
  [("sub v14 32.i256", "sub v14 64.i256"), ("sub v14 32.i256", "add v14 32.i256")]
-- the access reads `v11 - 32` (an offset below the phi): the phi is `v0 + 32 * v3`
def inS2 : String := "v7.i256 = sub v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;"
def outS2 : String := "v7.i256 = sub v3 1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v13.i256 = sub v11 32.i256;
        v6.i256 = mload v13 i256;"
#guard accepts [sBase] (loopFn "" "" inS2 "") (loopFn outPre outPhi outS2 outStep)
#guard acceptsMut [sBase] (loopFn "" "" inS2 "") (loopFn outPre outPhi outS2 outStep)
  [("sub v11 32.i256", "sub v11 64.i256"), ("sub v11 32.i256", "add v11 32.i256")]

-- two accesses of one old address (a load and a store), both read the phi
def inT : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;
        mstore v5 v6 i256;"
def outT : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;
        mstore v11 v6 i256;"
#guard accepts [sBase] (loopFn "" "" inT "") (loopFn outPre outPhi outT outStep)
-- one of the two left on the old address: replaced by two different values is a different map, the old address also read
#guard refuses [sBase] (loopFn "" "" inT "") (loopFn outPre outPhi (outT.replace "mstore v11 v6 i256" "mstore v12 v6 i256") outStep)

-- a `bitcast` of the address, and a second recurrence over the same induction variable (base `v20`, an `i256`, coefficient 32)
def inB : String := "v5.*i256 = gep v0 0.i256 v3;
        v8.*i256 = bitcast v5 *i256;
        v6.i256 = mload v8 i256;"
def outB : String := "v5.*i256 = gep v0 0.i256 v3;
        v8.*i256 = bitcast v5 *i256;
        v6.i256 = mload v11 i256;"
#guard accepts [sBase] (loopFn "" "" inB "") (loopFn outPre outPhi outB outStep)
-- an integer-address base: `add v20 (mul v3 32)` (base an `i256`)
def inI : String := "v7.i256 = mul v3 32.i256;
        v5.i256 = add v20 v7;
        v6.i256 = mload v5 i256;"
def outI : String := "v7.i256 = mul v3 32.i256;
        v5.i256 = add v20 v7;
        v6.i256 = mload v11 i256;"
def outPreI : String := "v10.i256 = ptr_to_int v20 i256;"
#guard accepts [rec' 1 0 2 3 20 32 0 11 10 12] (loopFn "" "" inI "") (loopFn outPreI outPhi outI outStep)

/-! ## Refused -/

-- the record names a recurrence that is not there: a wrong coefficient, a wrong phi, a wrong header, no recurrence
#guard refuses [rec' 1 0 2 3 0 64 0 11 10 12] fIn fOut
#guard refuses [rec' 1 0 2 3 0 32 0 11 10 13] fIn fOut
#guard refuses [rec' 2 0 2 3 0 32 0 11 10 12] fIn fOut
#guard refuses [rec' 1 0 2 3 20 32 0 11 10 12] fIn fOut
#guard rejects "an address replaced" [] fIn fOut

-- the induction variable stepped by a variable
#guard refuses [sBase] (loopFn "" "" inBody "" "v2") (loopFn outPre outPhi outBody outStep "v2")
-- the induction variable stepped by 2: the step of the phi is `32`, not `64`
#guard refuses [rec' 1 0 2 3 0 32 0 11 10 12 (step := 2)] (loopFn "" "" inBody "" "2.i256") (loopFn outPre outPhi outBody outStep "2.i256")
#guard accepts [rec' 1 0 2 3 0 32 0 11 10 12 (step := 2)] (loopFn "" "" inBody "" "2.i256")
  (loopFn outPre outPhi outBody "v12.i256 = add v11 64.i256;" "2.i256")
-- the base defined in the loop
#guard refuses [rec' 1 0 2 3 30 32 0 11 10 12]
  ((loopFn "" "" inBody "").replace "v5.*i256 = gep v0 0.i256 v3;" "v30.*[i256; 4] = alloca [i256; 4];
        v5.*i256 = gep v30 0.i256 v3;")
  ((loopFn outPre outPhi outBody outStep).replace "v5.*i256 = gep v0 0.i256 v3;" "v30.*[i256; 4] = alloca [i256; 4];
        v5.*i256 = gep v30 0.i256 v3;")
-- the base defined in the header, after the phis
#guard refuses [rec' 1 0 2 3 30 32 0 11 10 12]
  ((loopFn "" "" inBody "").replace "v4.i1 = lt v3 v2;" "v30.*[i256; 4] = alloca [i256; 4];
        v4.i1 = lt v3 v2;" |>.replace "gep v0" "gep v30")
  ((loopFn outPre outPhi outBody outStep).replace "v4.i1 = lt v3 v2;" "v30.*[i256; 4] = alloca [i256; 4];
        v4.i1 = lt v3 v2;" |>.replace "gep v0" "gep v30" |>.replace "ptr_to_int v0" "ptr_to_int v30")
-- the new phi's latch operand wrong
#guard refuses [sBase] fIn (fOut.replace "(v12 block2)" "(v11 block2)")
-- the new phi, in the exit block, not the header
#guard refuses [sBase] fIn ((loopFn outPre "" outBody outStep).replace "return v3;" "v11.i256 = phi (v10 block1);
        return v3;")
-- the replaced use before its alias is in scope: the access in the preheader reading the phi
#guard refuses [sBase] fIn (loopFn (outPre ++ "
        v6.i256 = mload v11 i256;") outPhi "v5.*i256 = gep v0 0.i256 v3;" outStep)
-- a created preheader: a new block between `block0` and the header
#guard refuses [sBase] fIn ((fOut.replace "jump block1;\n    block1:" "jump block7;\n    block7:\n        jump block1;\n    block1:").replace
  "(v10 block0)" "(v10 block7)" |>.replace "(0.i256 block0)" "(0.i256 block7)")

-- an old address replaced by two different new ones
#guard refuses [sBase] (loopFn "" "" inT "") (loopFn outPre outPhi "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;
        v13.i256 = add v11 0.i256;
        mstore v13 v6 i256;" outStep)

-- two identical records: harmless
#guard accepts [sBase, sBase] fIn fOut

/-! ### Casts

An index term with a cast is not read: a narrowing cast in an index is not an address recurrence in H (it reads the low bits of the
index), and a cast between an integer and a pointer is a different value. -/

def castIn (cast : String) (ty : String) : String :=
  loopFn "" "" s!"v7.{ty} = {cast} v3 {ty};
        v8.i256 = zext v7 i256;
        v5.*i256 = gep v0 0.i256 v8;
        v6.i256 = mload v5 i256;" ""
def castOut (cast : String) (ty : String) : String :=
  loopFn outPre outPhi s!"v7.{ty} = {cast} v3 {ty};
        v8.i256 = zext v7 i256;
        v5.*i256 = gep v0 0.i256 v8;
        v6.i256 = mload v11 i256;" outStep

#guard blocks (castIn "trunc" "i64") == some [0, 1, 2, 3]
#guard rejects "an address replaced" [sBase] (castIn "trunc" "i64") (castOut "trunc" "i64")
#guard rejects "an address replaced" [sBase] (castIn "bitcast" "i64") (castOut "bitcast" "i64")
#guard refuses [sBase] (castIn "trunc" "i8") (castOut "trunc" "i8")

-- the index read through a cast to the same width
def castIn2 (cast : String) : String :=
  loopFn "" "" s!"v8.i256 = {cast} v3 i256;
        v5.*i256 = gep v0 0.i256 v8;
        v6.i256 = mload v5 i256;" ""
def castOut2 (cast : String) : String :=
  loopFn outPre outPhi s!"v8.i256 = {cast} v3 i256;
        v5.*i256 = gep v0 0.i256 v8;
        v6.i256 = mload v11 i256;" outStep
#guard refuses [sBase] (castIn2 "bitcast") (castOut2 "bitcast")
#guard refuses [sBase] (castIn2 "ptr_to_int") (castOut2 "ptr_to_int")
#guard refuses [sBase] (castIn2 "int_to_ptr") (castOut2 "int_to_ptr")
#guard refuses [sBase] (castIn2 "zext") (castOut2 "zext")

-- a cast around the address: `int_to_ptr`, `trunc`, a `bitcast` to an integer type other than `i256`
def addrIn (a : String) : String :=
  loopFn "" "" s!"v5.*i256 = gep v0 0.i256 v3;
        {a}
        v6.i256 = mload v8 i256;" ""
def addrOut (a : String) : String :=
  loopFn outPre outPhi s!"v5.*i256 = gep v0 0.i256 v3;
        {a}
        v6.i256 = mload v11 i256;" outStep
#guard refuses [sBase] (addrIn "v7.i256 = ptr_to_int v5 i256;
        v8.*i256 = int_to_ptr v7 *i256;") (addrOut "v7.i256 = ptr_to_int v5 i256;
        v8.*i256 = int_to_ptr v7 *i256;")
-- (`v8` is read, not the gep: the entry is the address `v8`, an `int_to_ptr`)
#guard refuses [sBase] (addrIn "v8.i64 = trunc v5 i64;") (addrOut "v8.i64 = trunc v5 i64;")

/-! ### Narrow constants

A `gep` with an immediate narrower than 256 bits for the first index or for the induction variable's offset: H reads such an
immediate zero-extended and the pass sign-extended, so a negative narrow constant is not read. -/

-- the first index `0.i64`
#guard refuses [sBase] (loopFn "" "" "v5.*i256 = gep v0 0.i64 v3;
        v6.i256 = mload v5 i256;" "") (loopFn outPre outPhi "v5.*i256 = gep v0 0.i64 v3;
        v6.i256 = mload v11 i256;" outStep)
-- an offset `add v3 (-1.i64)` of the index (an `i64` immediate, `2^64 - 1`, as H reads it)
#guard rejects "an address replaced" [sBase] (loopFn "" "" "v7.i256 = add v3 -1.i64;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;" "") (loopFn outPre outPhi "v7.i256 = add v3 -1.i64;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v11 i256;" outStep)
-- the offset as an `i256` immediate is read: `add v3 (2^256 - 1)` is `v3 - 1` with the wrap, `v0 + 32 * v3 - 32`
#guard accepts [rec' 1 0 2 3 0 32 (2 ^ 256 - 32) 11 10 12]
  (loopFn "" "" "v7.i256 = add v3 -1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;" "")
  (loopFn "v14.i256 = ptr_to_int v0 i256;
        v10.i256 = sub v14 32.i256;" outPhi "v7.i256 = add v3 -1.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v11 i256;" outStep)

end Fe.Sonatina.Stage3.Place.Lsr.Tests
