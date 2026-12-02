import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Tunnel

/-!
# Tests of the removal of empty blocks (`s3/cfgsteps`)

`Cfg.checkTunnelH` (and `Tunnel.whyFunc`, which must agree with it) on hand-written pairs in the IR text
syntax, read by the handover reader, and on four real pairs of corpus v17, the `mem_cfg_cleanup` steps of
`Snapshot`, `Order`, `zero_option_result/C` and `mem_replace_take/C` at `-O0`: one lone `jump` block
removed from a `br` and a `phi`; a `br_table` retargeted; two blocks removed (one from a `br_table`, one
from a `br`); a `phi` that gains one operand per predecessor of the removed block.  Each rejected mutant
is rejected for the reason it should be.  The step checker `Tunnel.checkUpdate` on objects.  The
corpus counts are `scripts/TunnelCount.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.Tunnel.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def readFn (types fn : String) : HFunc :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => m.funcs.head?.getD default
  | .error e => panic! e

/-- The check and the diagnostic, on the texts of the input and the output. -/
def verdict (types pre post : String) : Bool × Option (String × String) :=
  let (f, f') := (readFn types pre, readFn types post)
  (checkTunnelH f f', whyFunc f f')

def accepts (what types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  unless b do fail s!"{what}: rejected: {repr w}"
  unless w.isNone do fail s!"{what}: accepted, but `why` gives {repr w}"

/-- Rejected, with the category `cat` and a detail that starts with `det`. -/
def rejects (what cat det types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  if b then fail s!"{what}: accepted"
  match w with
  | some (c, d) =>
    unless c == cat && d.startsWith det do fail s!"{what}: rejected for `{c}` ({d}), not `{cat}` ({det})"
  | none => fail s!"{what}: rejected, but `why` gives nothing"

/-! ## Hand-written pairs

`block1` and `block3` only forward to the `phi` block `block4`; `block5` also does but is kept.  The
output removes `block1` and `block3`: `block0` goes to `block4` and `block2` goes there through the
removed `block3`, so the `phi` takes `v0` from `block0` and `v2` from `block2`. -/

def pre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block4;

    block2:
        v2.i256 = add v0 v1;
        br v1 block3 block5;

    block3:
        jump block4;

    block4:
        v3.i256 = phi (v0 block1) (v2 block3) (v1 block5);
        return v3;

    block5:
        jump block4;
}
"

def post : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block4 block2;

    block2:
        v2.i256 = add v0 v1;
        br v1 block4 block5;

    block4:
        v3.i256 = phi (v0 block0) (v2 block2) (v1 block5);
        return v3;

    block5:
        jump block4;
}
"

def chainPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block7;

    block1:
        jump block6;

    block6:
        jump block4;

    block7:
        v5.i256 = add v0 1.i256;
        jump block4;

    block4:
        v3.i256 = phi (v0 block6) (v5 block7);
        return v3;
}
"

def chainPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block4 block7;

    block7:
        v5.i256 = add v0 1.i256;
        jump block4;

    block4:
        v3.i256 = phi (v0 block0) (v5 block7);
        return v3;
}
"

def sameTargetsPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block4;

    block1:
        jump block4;

    block4:
        v3.i256 = phi (v0 block0) (v1 block1);
        return v3;
}
"

def sameTargetsPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block4 block4;

    block4:
        v3.i256 = phi (v0 block0);
        return v3;
}
"

#eval show IO Unit from do
  accepts "pre, post: two blocks removed, one of them through a br slot" "" pre post
  accepts "pre, pre: nothing removed" "" pre pre
  accepts "a chain of two removed blocks" "" chainPre chainPost
  -- A `br` whose two slots lead to the same block: each slot is checked by itself, the `phi` of the
  -- common target must take the same operand on both edges.
  accepts "a br whose targets become equal, the operands agree" ""
    (sameTargetsPre.replace "(v1 block1)" "(v0 block1)") (sameTargetsPost.replace "(v0 block0)" "(v0 block0)")
  rejects "a br whose targets become equal, the operands differ: the cleanup's conflict"
    "phi operands differ on an edge" "block4 from block0 (block1 in the input)" "" sameTargetsPre sameTargetsPost
  -- an unreachable block of any content is dropped: nothing in the output enters it
  accepts "an unreachable block removed" ""
    (pre.replace "    block5:" "    block9:\n        v8.i256 = add v0 v0;\n        return v8;\n\n    block5:") post
  -- the removed blocks are not empty jumps
  rejects "a removed block has a statement" "a removed block is not an empty jump" "block0: the removed block1 has statements"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        v9.i256 = add v0 v0;\n        jump block4;") post
  rejects "a removed block has a phi" "a removed block is not an empty jump" "block0: the removed block1 has phis"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        v9.i256 = phi (v0 block0);\n        jump block4;") post
  rejects "a removed block does not jump" "a removed block is not an empty jump" "block0: the removed block1 does not end in a jump"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        br v0 block4 block4;") post
  rejects "a removed block returns" "a removed block is not an empty jump" "block0: the removed block1 does not end in a jump"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        return v0;") post
  rejects "a cycle of removed blocks" "a removed block is not an empty jump" "block0: the empty blocks from block"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        jump block6;\n\n    block6:\n        jump block1;") post
  rejects "the input's slot leads into a block it lacks" "a removed block is not an empty jump"
    "block0: block8 is not a block of the input" "" (pre.replace "br v0 block1 block2" "br v0 block8 block2") post
  rejects "a slot of the output into a block the input lacks" "a slot leads to another block"
    "block0: input block1 reaches block4, output block8" "" pre (post.replace "br v0 block4 block2" "br v0 block8 block2")
  -- the phis
  rejects "the phi lacks the operand of a new predecessor" "phi operands differ on an edge" "block4 from block0 (block1 in the input)"
    "" pre (post.replace "(v0 block0) (v2 block2)" "(v2 block2)")
  rejects "the phi takes another operand" "phi operands differ on an edge" "block4 from block0 (block1 in the input)"
    "" pre (post.replace "(v0 block0)" "(v1 block0)")
  rejects "the phi operand is the removed block's other predecessor's" "phi operands differ on an edge"
    "block4 from block2 (block3 in the input)" "" pre (post.replace "(v2 block2)" "(v0 block2)")
  rejects "the phi's incoming block was not renamed" "phi operands differ on an edge" "block4 from block0 (block1 in the input)"
    "" pre (post.replace "(v0 block0)" "(v0 block1)")
  rejects "the kept edge's operand changed" "phi operands differ on an edge" "block4 from block5 (block5 in the input)" "" pre (post.replace "(v1 block5)" "(v0 block5)")
  rejects "the phi's type changed" "phis differ" "block4" "" pre (post.replace "v3.i256 = phi" "v3.i1 = phi")
  rejects "the phi's destination changed" "phis differ" "block4" "" pre (post.replace "v3.i256 = phi" "v4.i256 = phi")
  rejects "the phi was removed" "phi operands differ on an edge" "block4 from block0 (block1 in the input)" "" pre (post.replace "v3.i256 = phi (v0 block0) (v2 block2) (v1 block5);\n        return v3;" "return v0;")
  -- the slots
  rejects "a slot retargeted to another kept block" "a slot leads to another block" "block0: input block1 reaches block4, output block5"
    "" pre (post.replace "br v0 block4 block2" "br v0 block5 block2")
  rejects "the slots exchanged" "a slot leads to another block" "block0: input block1 reaches block4, output block2"
    "" pre (post.replace "br v0 block4 block2" "br v0 block2 block4")
  rejects "a branch condition changed" "terminator differs" "block0" "" pre (post.replace "br v0 block4 block2" "br v1 block4 block2")
  rejects "a return changed" "terminator differs" "block4" "" pre (post.replace "return v3" "return v0")
  rejects "a terminator became a jump" "terminator differs" "block0" "" pre (post.replace "br v0 block4 block2" "jump block4")
  -- the blocks
  rejects "a statement changed" "statements differ" "block2" "" pre (post.replace "add v0 v1" "add v1 v0")
  rejects "a new block" "block not in the input" "block9" "" pre (post.replace "    block5:" "    block9:\n        jump block4;\n\n    block5:")
  rejects "the entry block removed" "entry block differs" "block0 and block2" "" pre
    (post.replace "    block0:\n        br v0 block4 block2;\n\n" "")
  rejects "the function renamed" "function name" "g" "" pre (post.replace "%f(" "%g(")
  rejects "a parameter changed" "parameters differ" "f" "" pre (post.replace "v1.i256) -> i256" "v1.i1) -> i256")
  -- the input's side edited
  rejects "pre: a removed block's target changed" "a slot leads to another block" "block0: input block1 reaches block5, output block4"
    "" (pre.replace "block1:\n        jump block4;" "block1:\n        jump block5;") post

/-! ## Real pairs of corpus v17 -/

/-- `standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_40cd` of `top265-O0/immutable_aggregate_forwarding/Snapshot` (runtime section): the function before `mem_cfg_cleanup` and after it. -/
def snapshotBefore : String := "
func inline(never) private %standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_40cd(v24.*@layout_1, v1.i256) -> i256 {
    block0:
        v31.*i256 = gep v24 0.i64 0.i64;
        v32.i256 = mload v31 i256;
        v34.*i256 = gep v24 0.i64 1.i64;
        v35.i256 = mload v34 i256;
        v37.*i256 = gep v24 0.i64 2.i64;
        v38.i256 = mload v37 i256;
        v40.*i256 = gep v24 0.i64 3.i64;
        v41.i256 = mload v40 i256;
        v43.*i256 = gep v24 0.i64 4.i64 0.i64;
        v44.i256 = mload v43 i256;
        v29.i1 = bitcast v41 i1;
        br v29 block4 block3;

    block3:
        evm_revert_word 1313373041.i256 1.i256;

    block4:
        v27.i256 = call %std__lib__evm__effects__impl_Address_67a8__word_3828 v44;
        v12.i1 = eq v27 44.i256;
        br v12 block7 block6;

    block6:
        evm_revert_word 1313373041.i256 1.i256;

    block7:
        v16.i1 = eq v1 v35;
        br v16 block8 block9;

    block8:
        jump block10;

    block9:
        jump block10;

    block10:
        v23.i256 = phi (v38 block8) (v32 block9);
        return v23;
}
"

def snapshotAfter : String := "
func inline(never) private %standalone_immutable_aggregate_forwarding__immutable_aggregate_forwarding__pick_40cd(v24.*@layout_1, v1.i256) -> i256 {
    block0:
        v31.*i256 = gep v24 0.i64 0.i64;
        v32.i256 = mload v31 i256;
        v34.*i256 = gep v24 0.i64 1.i64;
        v35.i256 = mload v34 i256;
        v37.*i256 = gep v24 0.i64 2.i64;
        v38.i256 = mload v37 i256;
        v40.*i256 = gep v24 0.i64 3.i64;
        v41.i256 = mload v40 i256;
        v43.*i256 = gep v24 0.i64 4.i64 0.i64;
        v44.i256 = mload v43 i256;
        v29.i1 = bitcast v41 i1;
        br v29 block4 block3;

    block3:
        evm_revert_word 1313373041.i256 1.i256;

    block4:
        v27.i256 = call %std__lib__evm__effects__impl_Address_67a8__word_3828 v44;
        v12.i1 = eq v27 44.i256;
        br v12 block7 block6;

    block6:
        evm_revert_word 1313373041.i256 1.i256;

    block7:
        v16.i1 = eq v1 v35;
        br v16 block10 block9;

    block9:
        jump block10;

    block10:
        v23.i256 = phi (v38 block7) (v32 block9);
        return v23;
}
"

/-- `__Order_recv_0_4` of `top265-O0/enum_state_machine/Order` (runtime section): the function before `mem_cfg_cleanup` and after it. -/
def orderBefore : String := "
func private %__Order_recv_0_4(v0.i256) -> i256 {
    block0:
        v49.*@__enum_lowered_layout_6_8 = alloca @__enum_lowered_layout_6_8;
        v2.i256 = evm_sload v0;
        v37.i256 = and v2 255.i256;
        br_table v37 block15 (0.i256 block10) (1.i256 block11) (2.i256 block12) (3.i256 block13) (4.i256 block14);

    block16:
        jump block2;

    block2:
        v23.i256 = phi (0.i256 block16) (1.i256 block4) (2.i256 block5) (3.i256 block6) (4.i256 block7);
        return v23;

    block4:
        jump block2;

    block5:
        jump block2;

    block6:
        jump block2;

    block7:
        jump block2;

    block8:
        v55.*i256 = gep v49 0.i64 0.i64;
        v56.i256 = mload v55 i256;
        br_table v56 block7 (0.i256 block16) (1.i256 block4) (2.i256 block5) (3.i256 block6);

    block10:
        v50.*i256 = gep v49 0.i64 0.i64;
        mstore v50 0.i256 i256;
        jump block8;

    block11:
        v51.*i256 = gep v49 0.i64 0.i64;
        mstore v51 1.i256 i256;
        jump block8;

    block12:
        v52.*i256 = gep v49 0.i64 0.i64;
        mstore v52 2.i256 i256;
        jump block8;

    block13:
        v53.*i256 = gep v49 0.i64 0.i64;
        mstore v53 3.i256 i256;
        jump block8;

    block14:
        v54.*i256 = gep v49 0.i64 0.i64;
        mstore v54 4.i256 i256;
        jump block8;

    block15:
        evm_revert_word 1313373041.i256 33.i256;
}
"

def orderAfter : String := "
func private %__Order_recv_0_4(v0.i256) -> i256 {
    block0:
        v49.*@__enum_lowered_layout_6_8 = alloca @__enum_lowered_layout_6_8;
        v2.i256 = evm_sload v0;
        v37.i256 = and v2 255.i256;
        br_table v37 block15 (0.i256 block10) (1.i256 block11) (2.i256 block12) (3.i256 block13) (4.i256 block14);

    block2:
        v23.i256 = phi (0.i256 block8) (1.i256 block4) (2.i256 block5) (3.i256 block6) (4.i256 block7);
        return v23;

    block4:
        jump block2;

    block5:
        jump block2;

    block6:
        jump block2;

    block7:
        jump block2;

    block8:
        v55.*i256 = gep v49 0.i64 0.i64;
        v56.i256 = mload v55 i256;
        br_table v56 block7 (0.i256 block2) (1.i256 block4) (2.i256 block5) (3.i256 block6);

    block10:
        v50.*i256 = gep v49 0.i64 0.i64;
        mstore v50 0.i256 i256;
        jump block8;

    block11:
        v51.*i256 = gep v49 0.i64 0.i64;
        mstore v51 1.i256 i256;
        jump block8;

    block12:
        v52.*i256 = gep v49 0.i64 0.i64;
        mstore v52 2.i256 i256;
        jump block8;

    block13:
        v53.*i256 = gep v49 0.i64 0.i64;
        mstore v53 3.i256 i256;
        jump block8;

    block14:
        v54.*i256 = gep v49 0.i64 0.i64;
        mstore v54 4.i256 i256;
        jump block8;

    block15:
        evm_revert_word 1313373041.i256 33.i256;
}
"

/-- `__C_recv_0_1` of `top265-O0/zero_option_result/C` (runtime section): the function before `mem_cfg_cleanup` and after it. -/
def zocBefore : String := "
func private %__C_recv_0_1(v0.i256) -> i256 {
    block0:
        v88.*@__enum_lowered_layout_7_9 = alloca @__enum_lowered_layout_7_9;
        v77.*@layout_6 = alloca @layout_6;
        v68.*@layout_6 = alloca @layout_6;
        v63.*@__enum_lowered_layout_7_9 = alloca @__enum_lowered_layout_7_9;
        v52.i256 = bitcast 1.i1 i256;
        v65.*i256 = gep v63 0.i64 0.i64;
        mstore v65 v52 i256;
        v67.*i256 = gep v63 0.i64 1.i64;
        mstore v67 0.i256 i256;
        (v46.i256, v47.i256) = call %locate__gf0c8 v0 v0 3.i256;
        v69.*i256 = gep v68 0.i64 0.i64;
        mstore v69 v46 i256;
        v70.*i256 = gep v68 0.i64 1.i64;
        mstore v70 v47 i256;
        v71.*i256 = gep v68 0.i64 0.i64;
        v72.i256 = mload v71 i256;
        v73.*i256 = gep v63 0.i64 0.i64;
        v74.i256 = mload v73 i256;
        v54.i1 = bitcast v74 i1;
        br_table v54 block6 (0.i1 block7) (1.i1 block8);

    block16:
        jump block2;

    block17:
        jump block2;

    block2:
        v28.i256 = phi (v55 block16) (0.i256 block17);
        return v28;

    block3:
        v95.*i256 = gep v88 0.i64 1.i64;
        v96.i256 = mload v95 i256;
        v55.i256 = add 100.i256 v96;
        v56.i1 = lt v55 100.i256;
        br v56 block14 block16;

    block5:
        (v49.i256, v50.i256) = call %locate__gf0c8 v0 v0 3.i256;
        v78.*i256 = gep v77 0.i64 0.i64;
        mstore v78 v49 i256;
        v79.*i256 = gep v77 0.i64 1.i64;
        mstore v79 v50 i256;
        v80.*i256 = gep v77 0.i64 0.i64;
        v81.i256 = mload v80 i256;
        v16.i256 = evm_sload v81;
        v58.i256 = and v16 255.i256;
        br_table v58 block13 (0.i256 block11) (1.i256 block12);

    block6:
        unreachable;

    block7:
        evm_sstore v72 0.i256;
        jump block5;

    block8:
        evm_sstore v72 1.i256;
        v75.*i256 = gep v63 0.i64 1.i64;
        v76.i256 = mload v75 i256;
        v12.i256 = add v72 1.i256;
        evm_sstore v12 v76;
        jump block5;

    block9:
        v93.*i256 = gep v88 0.i64 0.i64;
        v94.i256 = mload v93 i256;
        v60.i1 = bitcast v94 i1;
        br_table v60 block17 (1.i1 block3);

    block11:
        v61.i256 = bitcast 0.i1 i256;
        v89.*i256 = gep v88 0.i64 0.i64;
        mstore v89 v61 i256;
        v90.*i256 = gep v88 0.i64 1.i64;
        mstore v90 0.i256 i256;
        jump block9;

    block12:
        v21.i256 = add v81 1.i256;
        v22.i256 = evm_sload v21;
        v62.i256 = bitcast 1.i1 i256;
        v91.*i256 = gep v88 0.i64 0.i64;
        mstore v91 v62 i256;
        v92.*i256 = gep v88 0.i64 1.i64;
        mstore v92 v22 i256;
        jump block9;

    block13:
        evm_revert_word 1313373041.i256 33.i256;

    block14:
        evm_revert_word 1313373041.i256 17.i256;
}
"

def zocAfter : String := "
func private %__C_recv_0_1(v0.i256) -> i256 {
    block0:
        v88.*@__enum_lowered_layout_7_9 = alloca @__enum_lowered_layout_7_9;
        v77.*@layout_6 = alloca @layout_6;
        v68.*@layout_6 = alloca @layout_6;
        v63.*@__enum_lowered_layout_7_9 = alloca @__enum_lowered_layout_7_9;
        v52.i256 = bitcast 1.i1 i256;
        v65.*i256 = gep v63 0.i64 0.i64;
        mstore v65 v52 i256;
        v67.*i256 = gep v63 0.i64 1.i64;
        mstore v67 0.i256 i256;
        (v46.i256, v47.i256) = call %locate__gf0c8 v0 v0 3.i256;
        v69.*i256 = gep v68 0.i64 0.i64;
        mstore v69 v46 i256;
        v70.*i256 = gep v68 0.i64 1.i64;
        mstore v70 v47 i256;
        v71.*i256 = gep v68 0.i64 0.i64;
        v72.i256 = mload v71 i256;
        v73.*i256 = gep v63 0.i64 0.i64;
        v74.i256 = mload v73 i256;
        v54.i1 = bitcast v74 i1;
        br_table v54 block6 (0.i1 block7) (1.i1 block8);

    block2:
        v28.i256 = phi (v55 block3) (0.i256 block9);
        return v28;

    block3:
        v95.*i256 = gep v88 0.i64 1.i64;
        v96.i256 = mload v95 i256;
        v55.i256 = add 100.i256 v96;
        v56.i1 = lt v55 100.i256;
        br v56 block14 block2;

    block5:
        (v49.i256, v50.i256) = call %locate__gf0c8 v0 v0 3.i256;
        v78.*i256 = gep v77 0.i64 0.i64;
        mstore v78 v49 i256;
        v79.*i256 = gep v77 0.i64 1.i64;
        mstore v79 v50 i256;
        v80.*i256 = gep v77 0.i64 0.i64;
        v81.i256 = mload v80 i256;
        v16.i256 = evm_sload v81;
        v58.i256 = and v16 255.i256;
        br_table v58 block13 (0.i256 block11) (1.i256 block12);

    block6:
        unreachable;

    block7:
        evm_sstore v72 0.i256;
        jump block5;

    block8:
        evm_sstore v72 1.i256;
        v75.*i256 = gep v63 0.i64 1.i64;
        v76.i256 = mload v75 i256;
        v12.i256 = add v72 1.i256;
        evm_sstore v12 v76;
        jump block5;

    block9:
        v93.*i256 = gep v88 0.i64 0.i64;
        v94.i256 = mload v93 i256;
        v60.i1 = bitcast v94 i1;
        br_table v60 block2 (1.i1 block3);

    block11:
        v61.i256 = bitcast 0.i1 i256;
        v89.*i256 = gep v88 0.i64 0.i64;
        mstore v89 v61 i256;
        v90.*i256 = gep v88 0.i64 1.i64;
        mstore v90 0.i256 i256;
        jump block9;

    block12:
        v21.i256 = add v81 1.i256;
        v22.i256 = evm_sload v21;
        v62.i256 = bitcast 1.i1 i256;
        v91.*i256 = gep v88 0.i64 0.i64;
        mstore v91 v62 i256;
        v92.*i256 = gep v88 0.i64 1.i64;
        mstore v92 v22 i256;
        jump block9;

    block13:
        evm_revert_word 1313373041.i256 33.i256;

    block14:
        evm_revert_word 1313373041.i256 17.i256;
}
"

/-- `__C_recv_0_0` of `top265-O0/mem_replace_take/C` (runtime section): the function before `mem_cfg_cleanup` and after it. -/
def replaceBefore : String := "
func private %__C_recv_0_0(v0.i256) -> i256 {
    block0:
        v190.*@layout_7 = alloca @layout_7;
        v181.*@__enum_lowered_layout_6_7 = alloca @__enum_lowered_layout_6_7;
        v170.*@layout_7 = alloca @layout_7;
        v165.*@layout_7 = alloca @layout_7;
        v156.*@__enum_lowered_layout_6_7 = alloca @__enum_lowered_layout_6_7;
        evm_sstore v0 5.i256;
        v125.i256 = bitcast 1.i1 i256;
        v158.*i256 = gep v156 0.i64 0.i64;
        mstore v158 v125 i256;
        v160.*i256 = gep v156 0.i64 1.i64;
        mstore v160 7.i256 i256;
        v6.i256 = add v0 1.i256;
        v161.*i256 = gep v156 0.i64 0.i64;
        v162.i256 = mload v161 i256;
        v127.i1 = bitcast v162 i1;
        br_table v127 block8 (0.i1 block9) (1.i1 block10);

    block3:
        jump block4;

    block25:
        jump block4;

    block4:
        v33.i1 = phi (1.i1 block25) (0.i1 block3);
        call %assert v33;
        v128.i256 = mul v19 1000.i256;
        v129.i1 = ne 1000.i256 0.i256;
        v130.i256 = evm_udiv v128 1000.i256;
        v131.i1 = ne v130 v19;
        v132.i1 = and v129 v131;
        br v132 block11 block12;

    block5:
        v59.i256 = add v0 3.i256;
        (v109.i256, v110.i256) = call %locate v59 v59 1.i256;
        v191.*i256 = gep v190 0.i64 0.i64;
        mstore v191 v109 i256;
        v192.*i256 = gep v190 0.i64 1.i64;
        mstore v192 v110 i256;
        v193.*i256 = gep v190 0.i64 0.i64;
        v194.i256 = mload v193 i256;
        v62.i256 = evm_sload v194;
        v63.i1 = eq v62 4.i256;
        br v63 block25 block3;

    block6:
        v65.i256 = add v0 1.i256;
        v66.i256 = evm_sload v65;
        v134.i256 = and v66 255.i256;
        br_table v134 block22 (0.i256 block20) (1.i256 block21);

    block7:
        v15.i256 = add v0 3.i256;
        (v112.i256, v113.i256) = call %locate v15 v15 1.i256;
        v166.*i256 = gep v165 0.i64 0.i64;
        mstore v166 v112 i256;
        v167.*i256 = gep v165 0.i64 1.i64;
        mstore v167 v113 i256;
        v168.*i256 = gep v165 0.i64 0.i64;
        v169.i256 = mload v168 i256;
        evm_sstore v169 3.i256;
        v19.i256 = call %core__lib__mem__replace__ge513_fc00 v0 9.i256;
        v20.i256 = call %lib__mem__take__ge513 v0;
        v21.i256 = add v0 1.i256;
        (v115.i1, v116.i256) = call %impl_Option__take__ge513 v21;
        v118.i256 = call %unwrap v115 v116;
        v24.i256 = add v0 3.i256;
        (v119.i256, v120.i256) = call %locate v24 v24 1.i256;
        v171.*i256 = gep v170 0.i64 0.i64;
        mstore v171 v119 i256;
        v172.*i256 = gep v170 0.i64 1.i64;
        mstore v172 v120 i256;
        v173.*i256 = gep v170 0.i64 0.i64;
        v174.i256 = mload v173 i256;
        v28.i256 = call %core__lib__mem__replace__ge513_4684 v174 4.i256;
        v29.i256 = evm_sload v0;
        v30.i1 = eq v29 0.i256;
        br v30 block6 block3;

    block8:
        unreachable;

    block9:
        evm_sstore v6 0.i256;
        jump block7;

    block10:
        evm_sstore v6 1.i256;
        v163.*i256 = gep v156 0.i64 1.i64;
        v164.i256 = mload v163 i256;
        v12.i256 = add v6 1.i256;
        evm_sstore v12 v164;
        jump block7;

    block11:
        evm_revert_word 1313373041.i256 17.i256;

    block12:
        v136.i256 = mul v20 100.i256;
        v137.i1 = ne 100.i256 0.i256;
        v138.i256 = evm_udiv v136 100.i256;
        v139.i1 = ne v138 v20;
        v140.i1 = and v137 v139;
        br v140 block11 block13;

    block13:
        v141.i256 = add v128 v136;
        v142.i1 = lt v141 v128;
        br v142 block11 block14;

    block14:
        v143.i256 = mul v118 10.i256;
        v144.i1 = ne 10.i256 0.i256;
        v145.i256 = evm_udiv v143 10.i256;
        v146.i1 = ne v145 v118;
        v147.i1 = and v144 v146;
        br v147 block11 block15;

    block15:
        v148.i256 = add v141 v143;
        v149.i1 = lt v148 v141;
        br v149 block11 block16;

    block16:
        v150.i256 = add v148 v28;
        v151.i1 = lt v150 v148;
        br v151 block11 block17;

    block17:
        return v150;

    block18:
        v186.*i256 = gep v181 0.i64 0.i64;
        v187.i256 = mload v186 i256;
        v153.i1 = bitcast v187 i1;
        v188.*i256 = gep v181 0.i64 1.i64;
        v189.i256 = mload v188 i256;
        v124.i1 = call %is_none v153 v189;
        br v124 block5 block3;

    block20:
        v154.i256 = bitcast 0.i1 i256;
        v182.*i256 = gep v181 0.i64 0.i64;
        mstore v182 v154 i256;
        v183.*i256 = gep v181 0.i64 1.i64;
        mstore v183 0.i256 i256;
        jump block18;

    block21:
        v71.i256 = add v65 1.i256;
        v72.i256 = evm_sload v71;
        v155.i256 = bitcast 1.i1 i256;
        v184.*i256 = gep v181 0.i64 0.i64;
        mstore v184 v155 i256;
        v185.*i256 = gep v181 0.i64 1.i64;
        mstore v185 v72 i256;
        jump block18;

    block22:
        evm_revert_word 1313373041.i256 33.i256;
}
"

def replaceAfter : String := "
func private %__C_recv_0_0(v0.i256) -> i256 {
    block0:
        v190.*@layout_7 = alloca @layout_7;
        v181.*@__enum_lowered_layout_6_7 = alloca @__enum_lowered_layout_6_7;
        v170.*@layout_7 = alloca @layout_7;
        v165.*@layout_7 = alloca @layout_7;
        v156.*@__enum_lowered_layout_6_7 = alloca @__enum_lowered_layout_6_7;
        evm_sstore v0 5.i256;
        v125.i256 = bitcast 1.i1 i256;
        v158.*i256 = gep v156 0.i64 0.i64;
        mstore v158 v125 i256;
        v160.*i256 = gep v156 0.i64 1.i64;
        mstore v160 7.i256 i256;
        v6.i256 = add v0 1.i256;
        v161.*i256 = gep v156 0.i64 0.i64;
        v162.i256 = mload v161 i256;
        v127.i1 = bitcast v162 i1;
        br_table v127 block8 (0.i1 block9) (1.i1 block10);

    block25:
        jump block4;

    block4:
        v33.i1 = phi (1.i1 block25) (0.i1 block5) (0.i1 block7) (0.i1 block18);
        call %assert v33;
        v128.i256 = mul v19 1000.i256;
        v129.i1 = ne 1000.i256 0.i256;
        v130.i256 = evm_udiv v128 1000.i256;
        v131.i1 = ne v130 v19;
        v132.i1 = and v129 v131;
        br v132 block11 block12;

    block5:
        v59.i256 = add v0 3.i256;
        (v109.i256, v110.i256) = call %locate v59 v59 1.i256;
        v191.*i256 = gep v190 0.i64 0.i64;
        mstore v191 v109 i256;
        v192.*i256 = gep v190 0.i64 1.i64;
        mstore v192 v110 i256;
        v193.*i256 = gep v190 0.i64 0.i64;
        v194.i256 = mload v193 i256;
        v62.i256 = evm_sload v194;
        v63.i1 = eq v62 4.i256;
        br v63 block25 block4;

    block6:
        v65.i256 = add v0 1.i256;
        v66.i256 = evm_sload v65;
        v134.i256 = and v66 255.i256;
        br_table v134 block22 (0.i256 block20) (1.i256 block21);

    block7:
        v15.i256 = add v0 3.i256;
        (v112.i256, v113.i256) = call %locate v15 v15 1.i256;
        v166.*i256 = gep v165 0.i64 0.i64;
        mstore v166 v112 i256;
        v167.*i256 = gep v165 0.i64 1.i64;
        mstore v167 v113 i256;
        v168.*i256 = gep v165 0.i64 0.i64;
        v169.i256 = mload v168 i256;
        evm_sstore v169 3.i256;
        v19.i256 = call %core__lib__mem__replace__ge513_fc00 v0 9.i256;
        v20.i256 = call %lib__mem__take__ge513 v0;
        v21.i256 = add v0 1.i256;
        (v115.i1, v116.i256) = call %impl_Option__take__ge513 v21;
        v118.i256 = call %unwrap v115 v116;
        v24.i256 = add v0 3.i256;
        (v119.i256, v120.i256) = call %locate v24 v24 1.i256;
        v171.*i256 = gep v170 0.i64 0.i64;
        mstore v171 v119 i256;
        v172.*i256 = gep v170 0.i64 1.i64;
        mstore v172 v120 i256;
        v173.*i256 = gep v170 0.i64 0.i64;
        v174.i256 = mload v173 i256;
        v28.i256 = call %core__lib__mem__replace__ge513_4684 v174 4.i256;
        v29.i256 = evm_sload v0;
        v30.i1 = eq v29 0.i256;
        br v30 block6 block4;

    block8:
        unreachable;

    block9:
        evm_sstore v6 0.i256;
        jump block7;

    block10:
        evm_sstore v6 1.i256;
        v163.*i256 = gep v156 0.i64 1.i64;
        v164.i256 = mload v163 i256;
        v12.i256 = add v6 1.i256;
        evm_sstore v12 v164;
        jump block7;

    block11:
        evm_revert_word 1313373041.i256 17.i256;

    block12:
        v136.i256 = mul v20 100.i256;
        v137.i1 = ne 100.i256 0.i256;
        v138.i256 = evm_udiv v136 100.i256;
        v139.i1 = ne v138 v20;
        v140.i1 = and v137 v139;
        br v140 block11 block13;

    block13:
        v141.i256 = add v128 v136;
        v142.i1 = lt v141 v128;
        br v142 block11 block14;

    block14:
        v143.i256 = mul v118 10.i256;
        v144.i1 = ne 10.i256 0.i256;
        v145.i256 = evm_udiv v143 10.i256;
        v146.i1 = ne v145 v118;
        v147.i1 = and v144 v146;
        br v147 block11 block15;

    block15:
        v148.i256 = add v141 v143;
        v149.i1 = lt v148 v141;
        br v149 block11 block16;

    block16:
        v150.i256 = add v148 v28;
        v151.i1 = lt v150 v148;
        br v151 block11 block17;

    block17:
        return v150;

    block18:
        v186.*i256 = gep v181 0.i64 0.i64;
        v187.i256 = mload v186 i256;
        v153.i1 = bitcast v187 i1;
        v188.*i256 = gep v181 0.i64 1.i64;
        v189.i256 = mload v188 i256;
        v124.i1 = call %is_none v153 v189;
        br v124 block5 block4;

    block20:
        v154.i256 = bitcast 0.i1 i256;
        v182.*i256 = gep v181 0.i64 0.i64;
        mstore v182 v154 i256;
        v183.*i256 = gep v181 0.i64 1.i64;
        mstore v183 0.i256 i256;
        jump block18;

    block21:
        v71.i256 = add v65 1.i256;
        v72.i256 = evm_sload v71;
        v155.i256 = bitcast 1.i1 i256;
        v184.*i256 = gep v181 0.i64 0.i64;
        mstore v184 v155 i256;
        v185.*i256 = gep v181 0.i64 1.i64;
        mstore v185 v72 i256;
        jump block18;

    block22:
        evm_revert_word 1313373041.i256 33.i256;
}
"

def snapTypes : String := "type @layout_0 = {i256};\ntype @layout_1 = {i256, i256, i256, i256, @layout_0};\n"
def orderTypes : String := "type @__enum_lowered_layout_6_8 = {i256};\n"
def zocTypes : String := "type @__enum_lowered_layout_7_9 = {i256, i256};\ntype @layout_6 = {i256, i256};\n"
def replTypes : String := "type @__enum_lowered_layout_6_7 = {i256, i256};\ntype @layout_7 = {i256, i256};\n"

#eval show IO Unit from do
  accepts "Snapshot: one block removed from a br, the phi renamed" snapTypes snapshotBefore snapshotAfter
  accepts "Order: a br_table retargeted" orderTypes orderBefore orderAfter
  accepts "zero_option_result: two blocks removed, br_table and br retargeted" zocTypes zocBefore zocAfter
  accepts "mem_replace_take: the phi gains an operand per predecessor" replTypes replaceBefore replaceAfter
  -- Snapshot: `block8` removed, `block9` kept (removing it too would make `block7` enter `block10` twice
  -- with the operands of both)
  rejects "Snapshot: the phi operands exchanged" "phi operands differ on an edge" "block10 from block7 (block8 in the input)"
    snapTypes snapshotBefore (snapshotAfter.replace "(v38 block7) (v32 block9)" "(v32 block7) (v38 block9)")
  rejects "Snapshot: the phi not renamed" "phi operands differ on an edge" "block10 from block7 (block8 in the input)"
    snapTypes snapshotBefore (snapshotAfter.replace "(v38 block7)" "(v38 block8)")
  rejects "Snapshot: the slots exchanged" "a slot leads to another block" "block7: input block8 reaches block10, output block9"
    snapTypes snapshotBefore (snapshotAfter.replace "br v16 block10 block9" "br v16 block9 block10")
  rejects "Snapshot: block9 removed too, the conflict" "phi operands differ on an edge" "block10 from block7 (block9 in the input)"
    snapTypes snapshotBefore
    ((snapshotAfter.replace "br v16 block10 block9" "br v16 block10 block10").replace "    block9:\n        jump block10;\n\n" "")
  rejects "Snapshot: the removed block has a statement" "a removed block is not an empty jump"
    "block7: the removed block8 has statements" snapTypes
    (snapshotBefore.replace "block8:\n        jump block10;" "block8:\n        v99.i256 = add v1 v1;\n        jump block10;") snapshotAfter
  -- Order: `block16` removed; `block4` to `block7` kept (removing `block4` too would give `block8` two operands)
  rejects "Order: block4 removed too, the conflict" "phi operands differ on an edge" "block2 from block8 (block4 in the input)"
    orderTypes orderBefore
    (((orderAfter.replace "    block4:\n        jump block2;\n\n" "").replace "(1.i256 block4) (2.i256 block5) (3.i256 block6));\n        return"
      "(1.i256 block8) (2.i256 block5) (3.i256 block6));\n        return").replace "(1.i256 block4) (2.i256 block5) (3.i256 block6)\n" "(1.i256 block8) (2.i256 block5) (3.i256 block6)\n"
      |>.replace "(0.i256 block2) (1.i256 block4)" "(0.i256 block2) (1.i256 block2)")
  rejects "Order: the br_table's case retargeted" "a slot leads to another block" "block8: input block16 reaches block2, output block4"
    orderTypes orderBefore (orderAfter.replace "(0.i256 block2) (1.i256 block4)" "(0.i256 block4) (1.i256 block4)")
  rejects "Order: the br_table lost a case" "terminator differs" "block8" orderTypes orderBefore
    (orderAfter.replace "(2.i256 block5) (3.i256 block6);" "(2.i256 block5);")
  -- zero_option_result
  rejects "zero_option_result: a removed block has a statement" "a removed block is not an empty jump"
    "block3: the removed block16 has statements" zocTypes
    (zocBefore.replace "block16:\n        jump block2;" "block16:\n        v99.i256 = add v0 v0;\n        jump block2;") zocAfter
  rejects "zero_option_result: the br's slots exchanged" "a slot leads to another block" "block3: input block14 reaches block14, output block2"
    zocTypes zocBefore (zocAfter.replace "br v56 block14 block2" "br v56 block2 block14")
  -- mem_replace_take: `block3` removed (three predecessors), `block25` kept (`block5` enters `block4` both ways)
  rejects "mem_replace_take: an operand wrong for one predecessor" "phi operands differ on an edge" "block4 from block7 (block3 in the input)"
    replTypes replaceBefore (replaceAfter.replace "(0.i1 block7)" "(1.i1 block7)")
  rejects "mem_replace_take: an operand missing for one predecessor" "phi operands differ on an edge" "block4 from block18 (block3 in the input)"
    replTypes replaceBefore (replaceAfter.replace " (0.i1 block18)" "")
  rejects "mem_replace_take: block25 removed too, the conflict" "phi operands differ on an edge" "block4 from block5 (block25 in the input)"
    replTypes replaceBefore
    (((replaceAfter.replace "    block25:\n        jump block4;\n\n" "").replace "(1.i1 block25) " "").replace "br v63 block25 block4" "br v63 block4 block4")

/-! ## The step on objects -/

def secOf (types fn : String) : HSection :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

#eval show IO Unit from do
  let (before, after) := (secOf "" pre, secOf "" post)
  let (h, h') : H.Object × H.Object := (⟨before, before⟩, ⟨after, after⟩)
  let fs := before.module.funcs
  -- the step lists the function in both sections, in one, in none
  unless checkUpdate h' fs fs && checkUpdate h' fs [] && checkUpdate h' [] fs && checkUpdate h' [] [] do
    fail s!"the step is refused: {repr (whyUpdate h' fs fs)}"
  unless (whyUpdate h' fs fs).isNone do fail "why disagrees"
  -- the object before the step is the input, put back by name
  unless decide ((⟨h'.init.update fs, h'.runtime.update fs⟩ : H.Object) = h) do fail "the object before the step"
  -- a function the object lacks
  let ghost := fs.map ({ · with name := "ghost" })
  if checkUpdate h' ghost [] then fail "a function the object lacks: accepted"
  unless whyUpdate h' ghost [] == some ("init", "ghost: not in the object after the pass") do
    fail s!"a ghost function: {repr (whyUpdate h' ghost [])}"
  -- the section a function is refused in
  let bad := secOf "" (post.replace "br v0 block4 block2" "br v0 block5 block2")
  let hb : H.Object := ⟨bad, bad⟩
  if checkUpdate hb [] fs then fail "a bad output: accepted"
  unless whyUpdate hb [] fs ==
      some ("runtime", "f: a slot leads to another block (block0: input block1 reaches block4, output block5)") do
    fail s!"a bad output: {repr (whyUpdate hb [] fs)}"
  -- an unlisted function is not looked at (the object after the pass may be anything there)
  unless checkUpdate hb [] [] do fail "an empty step reads the object"

end Fe.Sonatina.Stage3.Place.Tunnel.Tests
