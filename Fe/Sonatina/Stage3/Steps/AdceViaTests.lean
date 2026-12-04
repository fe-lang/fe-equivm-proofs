import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.AdceVia

/-!
# Tests of dead code elimination that also removes blocks (`s3/merge`)

`AdceVia.checkFunc` (and `AdceVia.whyFunc`, which must agree with it) on hand-written pairs and on three
real pairs of corpus v18 that remove blocks: `evm_legalize_adce` on two functions (the dead `agg.make`
of one kept block and the dead branch that is a lone `jump` of the other) and a `mem_adce` step.  Each
accepted pair is a dead statement or phi removed and the empty block it leaves removed with its edges
retargeted; each rejected one is rejected by the hop that should, with the reason it names.  The step
checker `AdceVia.checkUpdate` on objects.
-/

namespace Fe.Sonatina.Stage3.Place.AdceVia.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def readMod (types fn : String) : List (String × List Ty) × List HGlobal × HFunc :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => (m.structs, m.globals, m.funcs.head?.getD default)
  | .error e => panic! e

def verdict (types pre post : String) : Bool × Option String :=
  let (s, g, f) := readMod types pre
  let f' := (readMod types post).2.2
  (AdceVia.checkFunc s g f f', whyFunc s g f f')

def accepts (what types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  unless b do fail s!"{what}: rejected: {repr w}"
  unless w.isNone do fail s!"{what}: accepted, but `why` gives {repr w}"

/-- Rejected, with a reason that starts with `r`. -/
def rejects (what r types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  if b then fail s!"{what}: accepted"
  match w with
  | some d => unless d.startsWith r do fail s!"{what}: rejected for `{d}`, not `{r}`"
  | none => fail s!"{what}: rejected, but `why` gives nothing"

/-! ## Hand-written pairs

`block1`'s statement is dead, so it is `{ jump block3 }` and the cleanup removes it: `block0` goes to
`block3`, whose phi takes the operand `block1` gave from `block0`. -/

def pre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v1.i256 = add v0 1.i256;
        jump block3;

    block2:
        v4.i256 = mul v0 v0;
        jump block3;

    block3:
        v2.i256 = phi (v0 block1) (v4 block2);
        return v2;
}
"

def post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block3 block2;

    block2:
        v4.i256 = mul v0 v0;
        jump block3;

    block3:
        v2.i256 = phi (v0 block0) (v4 block2);
        return v2;
}
"

/-- The removed block also has a dead phi. -/
def prePhi : String := pre.replace "block1:\n        v1.i256" "block1:\n        v9.i256 = phi (v0 block0);\n        v1.i256"

#eval show IO Unit from do
  accepts "a dead statement removed with the block it empties" "" pre post
  accepts "a dead phi and a dead statement removed with their block" "" prePhi post
  accepts "nothing removed" "" pre pre
  -- the first hop: the statements
  rejects "a live statement removed" "statements:" "" pre
    (post.replace "        v4.i256 = mul v0 v0;\n" "")
  rejects "a statement of a removed block that a phi reads" "statements:" ""
    (pre.replace "(v0 block1)" "(v1 block1)") (post.replace "(v0 block0)" "(v1 block0)")
  rejects "a kept statement changed" "statements:" "" pre (post.replace "mul v0 v0" "add v0 v0")
  rejects "a call in a removed block" "statements:" ""
    (pre.replace "v1.i256 = add v0 1.i256;" "v1.i256 = call %g v0;") post
  rejects "a live block removed whole" "statements:" "" pre
    (post.replace "    block2:\n        v4.i256 = mul v0 v0;\n        jump block3;\n\n" "")
  -- the second hop: the blocks
  rejects "a `br` that became a `jump`" "blocks: terminator differs" "" pre
    (post.replace "br v0 block3 block2" "jump block3")
  rejects "a slot to another block" "blocks: a slot leads to another block" "" pre
    (post.replace "br v0 block3 block2" "br v0 block2 block3")
  rejects "a phi operand from the wrong block" "blocks: phi operands differ on an edge" "" pre
    (post.replace "(v0 block0)" "(v4 block0)")

/-! ## Real pairs of corpus v18 -/

/-- `dynamic_payload_size__gc858` of `top265-O0/payable_return/PayableReturnBox` (runtime section): the function before evm_legalize_adce and after it. -/
def realEvmKeptTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256, @layout_0};
type @layout_2 = {i256};
type @layout_3 = {};
type @layout_4 = {@layout_3};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256, i256};

"#

def realEvmKeptPre : String := r#"func private %dynamic_payload_size__gc858(v5.i256) -> i256 {
    block0:
        v6.@layout_0 = agg.make @layout_0 v5;
        jump block1;

    block1:
        br 0.i1 block2 block3;

    block2:
        v7.i256 = call %payload_size__gc858 v5;
        return v7;

    block3:
        jump block4;

    block4:
        return 0.i256;
}
"#

def realEvmKeptPost : String := r#"func private %dynamic_payload_size__gc858(v5.i256) -> i256 {
    block0:
        jump block1;

    block1:
        br 0.i1 block2 block4;

    block2:
        v7.i256 = call %payload_size__gc858 v5;
        return v7;

    block4:
        return 0.i256;
}
"#

/-- `dynamic_payload_size` of `top265-O0/acceptance/Case50Nested` (runtime section): the function before evm_legalize_adce and after it. -/
def realEvmBareTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256, i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {};
type @layout_4 = {@layout_3};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256, i256};

"#

def realEvmBarePre : String := r#"func private %dynamic_payload_size(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        br 0.i1 block2 block3;

    block2:
        v3.i256 = call %payload_size__ge513 v0;
        return v3;

    block3:
        jump block4;

    block4:
        return 0.i256;
}
"#

def realEvmBarePost : String := r#"func private %dynamic_payload_size(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        br 0.i1 block2 block4;

    block2:
        v3.i256 = call %payload_size__ge513 v0;
        return v3;

    block4:
        return 0.i256;
}
"#

/-- `std__lib__evm__layout__element_location__g79ff_2816` of `top265-O0/sol_array_lanes/Lanes` (runtime section): the function before a `mem_adce` step and after it. -/
def realMemTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {};
type @layout_4 = {@layout_3};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256, i256};

"#

def realMemPre : String := r#"func private %std__lib__evm__layout__element_location__g79ff_2816(v0.i256, v1.i256, v2.i256) -> (i256, i256) {
    block0:
        v49.*@layout_5 = alloca @layout_5;
        v5.i1 = gt v2 0.i256;
        br v5 block5 block10;

    block2:
        v8.i1 = eq v2 0.i256;
        br v8 block11 block7;

    block10:
        jump block3;

    block12:
        jump block3;

    block3:
        v29.i256 = mul v1 1.i256;
        v30.i256 = add v0 v29;
        v31.@layout_5 = agg.make @layout_5 v30 0.i256;
        v52.*i256 = gep v49 0.i64 0.i64;
        mstore v52 v30 i256;
        v53.*i256 = gep v49 0.i64 1.i64;
        mstore v53 0.i256 i256;
        jump block4;

    block4:
        v32.@layout_5 = phi (v25 block9) (v31 block3);
        v54.*i256 = gep v49 0.i64 0.i64;
        v55.i256 = mload v54 i256;
        v56.*i256 = gep v49 0.i64 1.i64;
        v57.i256 = mload v56 i256;
        return (v55, v57);

    block5:
        v35.i1 = gt v2 128.i256;
        v36.i1 = is_zero v35;
        br v36 block2 block12;

    block11:
        jump block6;

    block13:
        jump block6;

    block14:
        jump block6;

    block6:
        evm_revert_word 1313373041.i256 18.i256;

    block7:
        v11.i256 = evm_udiv 256.i256 v2;
        v14.i1 = eq v11 0.i256;
        br v14 block13 block8;

    block8:
        v15.i256 = evm_udiv v1 v11;
        v17.i256 = add v0 v15;
        v20.i1 = eq v11 0.i256;
        br v20 block14 block9;

    block9:
        v21.i256 = evm_umod v1 v11;
        v23.i256 = mul v21 v2;
        v25.@layout_5 = agg.make @layout_5 v17 v23;
        v50.*i256 = gep v49 0.i64 0.i64;
        mstore v50 v17 i256;
        v51.*i256 = gep v49 0.i64 1.i64;
        mstore v51 v23 i256;
        jump block4;
}
"#

def realMemPost : String := r#"func private %std__lib__evm__layout__element_location__g79ff_2816(v0.i256, v1.i256, v2.i256) -> (i256, i256) {
    block0:
        v49.*@layout_5 = alloca @layout_5;
        v5.i1 = gt v2 0.i256;
        br v5 block5 block3;

    block2:
        v8.i1 = eq v2 0.i256;
        br v8 block6 block7;

    block3:
        v29.i256 = mul v1 1.i256;
        v30.i256 = add v0 v29;
        v52.*i256 = gep v49 0.i64 0.i64;
        mstore v52 v30 i256;
        v53.*i256 = gep v49 0.i64 1.i64;
        mstore v53 0.i256 i256;
        jump block4;

    block4:
        v54.*i256 = gep v49 0.i64 0.i64;
        v55.i256 = mload v54 i256;
        v56.*i256 = gep v49 0.i64 1.i64;
        v57.i256 = mload v56 i256;
        return (v55, v57);

    block5:
        v35.i1 = gt v2 128.i256;
        v36.i1 = is_zero v35;
        br v36 block2 block3;

    block6:
        evm_revert_word 1313373041.i256 18.i256;

    block7:
        v11.i256 = evm_udiv 256.i256 v2;
        v14.i1 = eq v11 0.i256;
        br v14 block6 block8;

    block8:
        v15.i256 = evm_udiv v1 v11;
        v17.i256 = add v0 v15;
        v20.i1 = eq v11 0.i256;
        br v20 block6 block9;

    block9:
        v21.i256 = evm_umod v1 v11;
        v23.i256 = mul v21 v2;
        v50.*i256 = gep v49 0.i64 0.i64;
        mstore v50 v17 i256;
        v51.*i256 = gep v49 0.i64 1.i64;
        mstore v51 v23 i256;
        jump block4;
}
"#


#eval show IO Unit from do
  accepts "`evm_legalize_adce`: a dead `agg.make` and a dead branch" realEvmKeptTypes realEvmKeptPre realEvmKeptPost
  accepts "`evm_legalize_adce`: a dead branch" realEvmBareTypes realEvmBarePre realEvmBarePost
  accepts "a `mem_adce` step" realMemTypes realMemPre realMemPost
  rejects "the dead branch kept the other way round" "blocks: a slot leads to another block" realEvmBareTypes realEvmBarePre
    (realEvmBarePost.replace "br 0.i1 block2 block4" "br 0.i1 block4 block2")
  rejects "a live call removed" "statements:" realEvmKeptTypes realEvmKeptPre
    (realEvmKeptPost.replace "        v7.i256 = call %payload_size__gc858 v5;\n" "")

/-! ## The step on objects -/

def secOf (types fn : String) : HSection :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

#eval show IO Unit from do
  let (before, after) := (secOf "" pre, secOf "" post)
  let h' : H.Object := ⟨after, after⟩
  let fs := before.module.funcs
  unless checkUpdate h' fs fs && checkUpdate h' fs [] && checkUpdate h' [] fs && checkUpdate h' [] [] do
    fail "the step is refused"
  let bad := secOf "" (post.replace "br v0 block3 block2" "br v0 block2 block3")
  if checkUpdate ⟨bad, bad⟩ [] fs then fail "a bad output: accepted"
  unless checkUpdate ⟨bad, bad⟩ [] [] do fail "an empty step reads the object"

end Fe.Sonatina.Stage3.Place.AdceVia.Tests
