import Fe.Sonatina.Stage3.Steps.LsrP
import Fe.Sonatina.Stage3.Steps.LsrTests

/-!
# Tests of the check of `loop_strength_reduce` with created preheaders (`Stage3/Steps/LsrP.lean`, `s3/loops`)

`LsrP.checkFunc structs fams f f'` on hand-written pairs in the IR text syntax, as `LsrTests` does for `Lsr.checkFunc`: `f` is the
function before the pass, `f'` after it, `fams` the recurrences the compiler recorded.  Each accepted pair is accepted by `checkFunc`
and by `whyFunc`, each refused one refused by both; a pair with a created preheader is refused by `Lsr.checkFunc` alone.  Each accepted
pair is also refused under mutations of its output.

The loop is `LsrTests`'s: the header `block1` with the induction variable `v3` (init 0, step 1), the body and latch `block2`, the exit
`block3`; `v0` the base, a parameter `*[i256; 4]`.  Here the header is entered from the branch of `block0`, which also goes to the exit, so
the pass creates the preheader `block7` in front of the header: a phi `v13` for the induction variable's outside entry (`0.i256` from
`block0`), the init chain (`ptr_to_int v0; mul v13 32; add _ _`), and the header's phis take `v13` and the chain's value from `block7`.

Accepted: the loop above (with the header phi's entries in either order); an induction variable starting at `5.i256`; a preheader with two
outside predecessors; an offset constant in the chain; a self-loop; two recurrences over one induction variable, started from one preheader
phi; every pair `LsrTests` accepts.

Refused: the preheader's phi not carrying the input's operand (a wrong `ψ`), a phi of the preheader with no entry of the header to carry,
a statement of the preheader that is not an addition; the induction variable's phi taking a variable other than the one the chain reads (both
ways round); the chain with a wrong coefficient, a wrong constant, another base or another operation; the chain in the header instead of
the preheader; a base defined in the loop; the preheader's phi of a variable that is not an integer (a parameter, a pointer) or of a narrow
immediate; a recorded coefficient or constant that is not the chain's; the record's preheader the old one.
-/

namespace Fe.Sonatina.Stage3.Place.LsrP.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place
open Fe.Sonatina.Stage3.Place.Lsr.Tests (readMod read rec' has sBase)

/-- `LsrP.checkFunc` and `LsrP.whyFunc` of a pair, and `Lsr.checkFunc` alone. -/
def run (S : List OptFacts.Strength) (f f' : String) : Except String (Bool × Option String × Bool) := do
  let m ← readMod f
  let fa ← read f
  let fb ← read f'
  let F : List OptFacts.FuncFacts := [{ func := fa.name, strength := S }]
  let fams := LsrP.famsFor F fa fb
  return (LsrP.checkFunc m.structs fams fa fb, LsrP.whyFunc m.structs fams fa fb,
    Lsr.checkFunc m.structs (Lsr.famsFor F fa fb) fa fb)

/-- Accepted by `LsrP` (the check and its `why` agree), and not by `Lsr` alone when `created`. -/
def accepts (S : List OptFacts.Strength) (f f' : String) (created : Bool := true) : Bool :=
  match run S f f' with
  | .ok (true, none, alone) => alone == !created || dbgTrace s!"Lsr alone says {alone}" fun _ => false
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (S : List OptFacts.Strength) (f f' : String) : Bool :=
  match run S f f' with
  | .ok (false, some _, _) => true
  | other => dbgTrace s!"expected a refusal, got {repr other}" fun _ => false

def rejects (r : String) (S : List OptFacts.Strength) (f f' : String) : Bool :=
  match run S f f' with
  | .ok (false, some w, _) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-- The pair is accepted, and refused under each mutation `a ↦ a'` of the output (each must change the text). -/
def acceptsMut (S : List OptFacts.Strength) (f f' : String) (muts : List (String × String)) : Bool :=
  accepts S f f' && muts.all fun (a, a') =>
    has f' a && (refuses S f (f'.replace a a') || dbgTrace s!"{a} ↦ {a'} is accepted" fun _ => false)

/-! ## The loop with a created preheader -/

/-- The input: the header `block1` is entered from `block0` (whose branch also goes to the exit), starting at `init`. -/
def inFn (init : String := "0.i256") (body : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;") (blk0 : String := "") : String := ((("
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        @B0@
        v30.i1 = lt v20 v2;
        br v30 block1 block3;
    block1:
        v3.i256 = phi (@INIT@ block0) (v9 block2);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @BODY@
        v9.i256 = add v3 1.i256;
        jump block1;
    block3:
        return v2;
}
".replace "@INIT@" init).replace "@BODY@" body).replace "@B0@" blk0)

/-- The output: `block0` goes to the created `block7` (`pre`: its phi and the chain), the header's phis `phis`, the body `body` and the
    new step `step` in the latch. -/
def outFn (pre : String) (phis : String) (body : String) (step : String) (blk0 : String := "") : String := ((((("
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        @B0@
        v30.i1 = lt v20 v2;
        br v30 block7 block3;
    block7:
        @PRE@
        jump block1;
    block1:
        @PHIS@
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @BODY@
        v9.i256 = add v3 1.i256;
        @STEP@
        jump block1;
    block3:
        return v2;
}
".replace "@PRE@" pre).replace "@PHIS@" phis).replace "@BODY@" body).replace "@STEP@" step).replace "@B0@" blk0)

def preZ : String := "v13.i256 = phi (0.i256 block0);
        v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul v13 32.i256;
        v15.i256 = add v10 v14;"
def phisZ : String := "v3.i256 = phi (v13 block7) (v9 block2);
        v11.i256 = phi (v15 block7) (v12 block2);"
def bodyOut : String := "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;"
def stepOut : String := "v12.i256 = add v11 32.i256;"

def fOut : String := outFn preZ phisZ bodyOut stepOut

/-- The recurrence of the loop: the header `block1`, the created preheader `block7`, the latch `block2`, the induction variable `v3`, the
    base `v0`, stride 32, constant 0, the phi `v11`, its init `v15` and step `v12`. -/
def sP : OptFacts.Strength := rec' 1 7 2 3 0 32 0 11 15 12

#guard (Lsr.Tests.blocks fOut) == some [0, 7, 1, 2, 3]
#guard (Lsr.Tests.blocks (inFn)) == some [0, 1, 2, 3]

/-! ## Accepted -/

-- the created preheader: its phi `v13`, the chain `ptr_to_int v0 + 32 * v13`; `Lsr` alone refuses
#guard accepts [sP] inFn fOut
#guard (match run [sP] inFn fOut with | .ok (_, _, alone) => !alone | _ => false)
-- under mutations of the output: the coefficient, the operation, the base, the init, the step, the access
#guard acceptsMut [sP] inFn fOut
  [("mul v13 32.i256", "mul v13 64.i256"), ("mul v13 32.i256", "mul v13 33.i256"), ("mul v13 32.i256", "add v13 32.i256"),
   ("add v10 v14", "sub v10 v14"), ("add v10 v14", "add v14 v14"), ("ptr_to_int v0 i256", "ptr_to_int v20 i256"),
   ("phi (v15 block7) (v12 block2)", "phi (v10 block7) (v12 block2)"), ("phi (v15 block7) (v12 block2)", "phi (v14 block7) (v12 block2)"),
   ("phi (v15 block7) (v12 block2)", "phi (v15 block7) (v11 block2)"), ("add v11 32.i256", "add v11 64.i256"),
   ("mload v11 i256", "mload v15 i256"), ("mload v11 i256", "mload v12 i256")]
-- the header's phis in the other order, the entries in the other order (as the compiler writes them)
#guard accepts [sP] inFn (outFn preZ "v3.i256 = phi (v9 block2) (v13 block7);
        v11.i256 = phi (v12 block2) (v15 block7);" bodyOut stepOut)
-- the induction variable starts at `5.i256`: the preheader's phi is that constant, and the chain reads `v13` as it is
#guard accepts [sP] (inFn "5.i256") (outFn (preZ.replace "0.i256 block0" "5.i256 block0") phisZ bodyOut stepOut)
#guard acceptsMut [sP] (inFn "5.i256") (outFn (preZ.replace "0.i256 block0" "5.i256 block0") phisZ bodyOut stepOut)
  [("mul v13 32.i256", "mul v13 64.i256"), ("add v10 v14", "sub v10 v14"), ("5.i256 block0", "6.i256 block0")]
-- the preheader's phi is not a constant: the init `v21` is an integer computed in `block0`; the chain reads `v13` symbolically
def b0V : String := "v21.i256 = add 1.i256 2.i256;"
#guard accepts [sP] (inFn "v21" (blk0 := b0V)) (outFn (preZ.replace "0.i256 block0" "v21 block0") phisZ bodyOut stepOut b0V)
#guard acceptsMut [sP] (inFn "v21" (blk0 := b0V)) (outFn (preZ.replace "0.i256 block0" "v21 block0") phisZ bodyOut stepOut b0V)
  [("mul v13 32.i256", "mul v13 64.i256"), ("add v10 v14", "sub v10 v14"), ("phi (v21 block0)", "phi (v2 block0)")]

-- a constant in the chain: `gep v0 0 (add v3 2)` is `v0 + 64 + 32 * v3`, the chain adds 64
def bodyIn2 : String := "v7.i256 = add v3 2.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v5 i256;"
def bodyOut2 : String := "v7.i256 = add v3 2.i256;
        v5.*i256 = gep v0 0.i256 v7;
        v6.i256 = mload v11 i256;"
def preC : String := preZ ++ "
        v16.i256 = add v15 64.i256;"
def phisC : String := "v3.i256 = phi (v13 block7) (v9 block2);
        v11.i256 = phi (v16 block7) (v12 block2);"
def sC : OptFacts.Strength := rec' 1 7 2 3 0 32 64 11 16 12
#guard accepts [sC] (inFn "0.i256" bodyIn2) (outFn preC phisC bodyOut2 stepOut)
#guard acceptsMut [sC] (inFn "0.i256" bodyIn2) (outFn preC phisC bodyOut2 stepOut)
  [("add v15 64.i256", "add v15 32.i256"), ("add v15 64.i256", "add v15 0.i256"), ("add v15 64.i256", "sub v15 64.i256")]
-- the record's constant is wrong in the symbolic case
#guard refuses [rec' 1 7 2 3 0 32 0 11 16 12] (inFn "0.i256" bodyIn2) (outFn preC phisC bodyOut2 stepOut)
#guard refuses [rec' 1 7 2 3 0 32 32 11 16 12] (inFn "0.i256" bodyIn2) (outFn preC phisC bodyOut2 stepOut)

-- two outside predecessors: `block0` and `block4` both go to the header (the loop's phi has the entry `0.i256` from each)
def in2 : String := "
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        v30.i1 = lt v20 v2;
        br v30 block1 block4;
    block4:
        v31.i1 = lt v2 v20;
        br v31 block1 block3;
    block1:
        v3.i256 = phi (0.i256 block0) (0.i256 block4) (v9 block2);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;
        v9.i256 = add v3 1.i256;
        jump block1;
    block3:
        return v2;
}
"
def out2 : String := "
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        v30.i1 = lt v20 v2;
        br v30 block7 block4;
    block4:
        v31.i1 = lt v2 v20;
        br v31 block7 block3;
    block7:
        v13.i256 = phi (0.i256 block0) (0.i256 block4);
        v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul v13 32.i256;
        v15.i256 = add v10 v14;
        jump block1;
    block1:
        v3.i256 = phi (v9 block2) (v13 block7);
        v11.i256 = phi (v12 block2) (v15 block7);
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;
        v9.i256 = add v3 1.i256;
        v12.i256 = add v11 32.i256;
        jump block1;
    block3:
        return v2;
}
"
#guard accepts [sP] in2 out2
#guard acceptsMut [sP] in2 out2
  [("phi (0.i256 block0) (0.i256 block4)", "phi (0.i256 block0) (1.i256 block4)"),
   ("phi (0.i256 block0) (0.i256 block4)", "phi (0.i256 block0)"), ("br v30 block7 block4", "br v30 block3 block4"),
   ("br v31 block7 block3", "br v31 block4 block3"), ("mul v13 32.i256", "mul v13 64.i256")]

-- a self-loop: the header is the latch (the shape of the compiler's loops)
def inSelf : String := "
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        v30.i1 = lt v20 v2;
        br v30 block1 block3;
    block1:
        v3.i256 = phi (0.i256 block0) (v9 block1);
        v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;
        v9.i256 = add v3 1.i256;
        v4.i1 = lt v9 v2;
        br v4 block1 block3;
    block3:
        return v2;
}
"
def outSelf : String := "
func private %f(v0.*[i256; 4], v2.i256, v20.i256) -> i256 {
    block0:
        v30.i1 = lt v20 v2;
        br v30 block7 block3;
    block7:
        v13.i256 = phi (0.i256 block0);
        v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul v13 32.i256;
        v15.i256 = add v10 v14;
        jump block1;
    block1:
        v3.i256 = phi (v9 block1) (v13 block7);
        v11.i256 = phi (v12 block1) (v15 block7);
        v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;
        v9.i256 = add v3 1.i256;
        v4.i1 = lt v9 v2;
        v12.i256 = add v11 32.i256;
        br v4 block1 block3;
    block3:
        return v2;
}
"
def sSelf : OptFacts.Strength := rec' 1 7 1 3 0 32 0 11 15 12
#guard accepts [sSelf] inSelf outSelf
#guard acceptsMut [sSelf] inSelf outSelf
  [("mul v13 32.i256", "mul v13 64.i256"), ("add v11 32.i256", "add v11 64.i256"), ("phi (v12 block1) (v15 block7)", "phi (v12 block1) (v10 block7)")]

-- two recurrences over one induction variable, one preheader phi: the base `v0` (a pointer) and the base `v20` (an `i256`)
def in3 : String := inFn "0.i256" "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v5 i256;
        v7.i256 = mul v3 32.i256;
        v8.i256 = add v20 v7;
        mstore v8 v6 i256;"
def out3 : String := outFn "v13.i256 = phi (0.i256 block0);
        v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul v13 32.i256;
        v15.i256 = add v10 v14;
        v16.i256 = ptr_to_int v20 i256;
        v17.i256 = mul v13 32.i256;
        v18.i256 = add v16 v17;" "v3.i256 = phi (v13 block7) (v9 block2);
        v11.i256 = phi (v15 block7) (v12 block2);
        v19.i256 = phi (v18 block7) (v21 block2);" "v5.*i256 = gep v0 0.i256 v3;
        v6.i256 = mload v11 i256;
        v7.i256 = mul v3 32.i256;
        v8.i256 = add v20 v7;
        mstore v19 v6 i256;" "v12.i256 = add v11 32.i256;
        v21.i256 = add v19 32.i256;"
def sB : OptFacts.Strength := rec' 1 7 2 3 20 32 0 19 18 21
#guard accepts [sP, sB] in3 out3
#guard acceptsMut [sP, sB] in3 out3
  [("mul v13 32.i256", "mul v13 64.i256"), ("add v16 v17", "add v10 v17"), ("mstore v19 v6 i256", "mstore v11 v6 i256"),
   ("phi (v18 block7) (v21 block2)", "phi (v15 block7) (v21 block2)")]

-- a pair `Lsr` accepts (an existing preheader, no new block) is accepted by `LsrP`
#guard accepts [Lsr.Tests.sBase] Lsr.Tests.fIn Lsr.Tests.fOut (created := false)
#guard accepts [] Lsr.Tests.fIn Lsr.Tests.fIn (created := false)

/-! ## Refused -/

-- a wrong `ψ`: the preheader's phi is `1.i256` where the input's iv phi takes `0.i256` from `block0`
#guard rejects "preheaders created" [sP] inFn (fOut.replace "phi (0.i256 block0)" "phi (1.i256 block0)")
-- the phi of the preheader takes an operand the header's phi does not take from `block0`
#guard rejects "preheaders created" [sP] inFn (fOut.replace "phi (0.i256 block0)" "phi (v2 block0)")
-- a second phi of the preheader that no phi of the header has an entry to carry
#guard rejects "preheaders created" [sP] inFn (fOut.replace "v13.i256 = phi (0.i256 block0);" "v13.i256 = phi (0.i256 block0);
        v17.i256 = phi (v2 block0);")
-- a statement of the preheader that is no addition: a store
#guard refuses [sP] inFn (fOut.replace "v13.i256 = phi (0.i256 block0);" "v13.i256 = phi (0.i256 block0);
        mstore v0 v2 i256;")
-- the preheader jumps back to `block0`
#guard rejects "preheaders created" [sP] inFn (fOut.replace "jump block1;\n    block1:" "jump block0;\n    block1:")
-- the preheader's block is not entered: `block0` still goes to the header
#guard rejects "preheaders created" [sP] inFn (fOut.replace "br v30 block7 block3" "br v30 block1 block3")

-- the induction variable's phi takes another phi of the preheader than the chain reads (`v17`, also `0.i256` from `block0`)
def preTwo : String := "v13.i256 = phi (0.i256 block0);
        v17.i256 = phi (0.i256 block0);
        v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul @CH@ 32.i256;
        v15.i256 = add v10 v14;"
#guard accepts [sP] inFn (outFn (preTwo.replace "@CH@" "v13") phisZ bodyOut stepOut)
#guard accepts [sP] inFn (outFn (preTwo.replace "@CH@" "v17") (phisZ.replace "v13 block7" "v17 block7") bodyOut stepOut)
-- the phi takes `v17`, the chain reads `v13`
#guard rejects "a recorded recurrence" [sP] inFn (outFn (preTwo.replace "@CH@" "v13") (phisZ.replace "v13 block7" "v17 block7") bodyOut stepOut)
-- the phi takes `v13`, the chain reads `v17`
#guard rejects "a recorded recurrence" [sP] inFn (outFn (preTwo.replace "@CH@" "v17") phisZ bodyOut stepOut)
-- the chain reads the induction variable of the loop itself, which is not in scope in the preheader
#guard refuses [sP] inFn (outFn (preZ.replace "mul v13 32.i256" "mul v3 32.i256") phisZ bodyOut stepOut)
-- the chain reads a parameter (not an integer variable the checker knows)
#guard refuses [sP] inFn (outFn (preZ.replace "mul v13 32.i256" "mul v2 32.i256") phisZ bodyOut stepOut)
#guard refuses [sP] inFn (outFn (preZ.replace "mul v13 32.i256" "mul 0.i256 32.i256") phisZ bodyOut stepOut)

-- the chain in the header instead of the preheader: its value is not in scope on the edge from `block7`
#guard refuses [sP] inFn
  ((outFn "v13.i256 = phi (0.i256 block0);" phisZ bodyOut stepOut).replace "v4.i1 = lt v3 v2;" "v10.i256 = ptr_to_int v0 i256;
        v14.i256 = mul v13 32.i256;
        v15.i256 = add v10 v14;
        v4.i1 = lt v3 v2;")
-- the base defined in the loop
#guard refuses [rec' 1 7 2 3 31 32 0 11 15 12]
  ((inFn).replace "v5.*i256 = gep v0 0.i256 v3;" "v31.*[i256; 4] = alloca [i256; 4];
        v5.*i256 = gep v31 0.i256 v3;")
  ((fOut).replace "v5.*i256 = gep v0 0.i256 v3;" "v31.*[i256; 4] = alloca [i256; 4];
        v5.*i256 = gep v31 0.i256 v3;" |>.replace "ptr_to_int v0" "ptr_to_int v31")

-- the preheader's phi is not of an integer: a parameter, a pointer, a narrow immediate
#guard rejects "not integers" [sP] (inFn "v20") (outFn (preZ.replace "0.i256 block0" "v20 block0") phisZ bodyOut stepOut)
#guard refuses [sP] (inFn "v0") (outFn (preZ.replace "0.i256 block0" "v0 block0") phisZ bodyOut stepOut)
#guard refuses [sP] (inFn "0.i64") (outFn (preZ.replace "0.i256 block0" "0.i64 block0") phisZ bodyOut stepOut)

-- a recorded coefficient or constant that is not the chain's (the symbolic case)
#guard rejects "a recorded recurrence" [rec' 1 7 2 3 0 64 0 11 15 12] inFn fOut
#guard rejects "a recorded recurrence" [rec' 1 7 2 3 0 31 0 11 15 12] inFn fOut
#guard rejects "a recorded recurrence" [rec' 1 7 2 3 0 32 32 11 15 12] inFn fOut
-- the record's preheader is the old block, or the header, or another
#guard refuses [rec' 1 0 2 3 0 32 0 11 15 12] inFn fOut
#guard refuses [rec' 1 1 2 3 0 32 0 11 15 12] inFn fOut
#guard refuses [rec' 1 3 2 3 0 32 0 11 15 12] inFn fOut
-- no record, or a record naming other values
#guard rejects "an address replaced" [] inFn fOut
#guard refuses [rec' 1 7 2 3 0 32 0 11 14 12] inFn fOut
#guard refuses [rec' 1 7 2 3 0 32 0 11 15 13] inFn fOut

end Fe.Sonatina.Stage3.Place.LsrP.Tests
