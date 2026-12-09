import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Merge

/-!
# Tests of the merging and removal of blocks (`s3/merge`)

`Cfg.checkMergeH` (and `Merge.whyFunc`, which must agree with it) on hand-written pairs in the IR text
syntax, read by the handover reader, and on eight real pairs of corpus v18, the function pairs of
`evm_legalize_cfg_cleanup` at `-O0`: a block that only returns merged into the entry block; a block of
statements merged into its predecessor; one empty block forwarded; the two together; a forwarding block
with a phi (`clamp`); a chain of three forwarding blocks with phis (`downcast_saturate`); a forwarding
block with two phis; a `br_table` retargeted.  A phi of a removed block may be consumed further on the path
(`skipPre`), not through a removed block with a phi of its destination, and only at its type.  Each rejected mutant is rejected for the reason it
should be.  The step checker `Merge.checkUpdate` on objects, and the kernel decides a pair (a block merged,
a forwarding block with a phi removed).  The corpus counts are `scripts/MergeCount.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.Merge.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def readFn (types fn : String) : HFunc :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => m.funcs.head?.getD default
  | .error e => panic! e

/-- The check and the diagnostic, on the texts of the input and the output. -/
def verdict (types pre post : String) : Bool × Option (String × String) :=
  let (f, f') := (readFn types pre, readFn types post)
  (checkMergeH f f', whyFunc f f')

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

/-! ## Blocks merged into their predecessors -/

def linPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        v2.i256 = mul v1 v1;
        jump block2;

    block2:
        v3.i256 = sub v2 v0;
        return v3;
}
"

/-- The three blocks are one. -/
def linPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v1 v1;
        v3.i256 = sub v2 v0;
        return v3;
}
"

/-- Only the first two are one: the compiler may stop anywhere. -/
def linPart : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v1 v1;
        jump block2;

    block2:
        v3.i256 = sub v2 v0;
        return v3;
}
"

/-- The merged block ends in a `br`, and a phi after it names the block that was merged. -/
def relPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = add v0 1.i256;
        br v0 block2 block3;

    block2:
        v4.i256 = sub v0 1.i256;
        jump block3;

    block3:
        v2.i256 = phi (v1 block1) (v4 block2);
        return v2;
}
"

def relPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        br v0 block2 block3;

    block2:
        v4.i256 = sub v0 1.i256;
        jump block3;

    block3:
        v2.i256 = phi (v1 block0) (v4 block2);
        return v2;
}
"

#eval show IO Unit from do
  accepts "three blocks merged" "" linPre linPost
  accepts "two of three merged" "" linPre linPart
  accepts "nothing merged" "" linPre linPre
  rejects "a merged block that the output keeps as well" "statements differ" "block0" ""
    linPre (linPart.replace "v2.i256 = mul v1 v1;\n        jump block2;" "v2.i256 = mul v1 v1;\n        v3.i256 = sub v2 v0;\n        jump block2;")
  accepts "merged, the phi after it relabelled" "" relPre relPost
  -- statements: order, content, number
  rejects "statements reordered" "statements differ" "block0" ""
    linPre (linPost.replace "v1.i256 = add v0 1.i256;\n        v2.i256 = mul v1 v1;" "v2.i256 = mul v1 v1;\n        v1.i256 = add v0 1.i256;")
  rejects "a statement changed" "statements differ" "block0" "" linPre (linPost.replace "add v0 1.i256" "add v0 2.i256")
  rejects "a statement dropped" "statements differ" "block0" "" linPre (linPost.replace "        v2.i256 = mul v1 v1;\n" "")
  rejects "a statement doubled" "statements differ" "block0" ""
    linPre (linPost.replace "        v2.i256 = mul v1 v1;\n" "        v2.i256 = mul v1 v1;\n        v2.i256 = mul v1 v1;\n")
  rejects "the terminator changed" "terminator differs" "block0" "" linPre (linPost.replace "return v3;" "return v2;")
  -- the other way round: a block the input lacks
  rejects "a merged block split again" "statements differ" "block0" "" linPost linPre
  -- the phi after a merged block is not relabelled
  rejects "phi label not renamed" "phi operands differ on an edge" "block3 from block0 (block1 in the input)" ""
    relPre (relPost.replace "(v1 block0)" "(v1 block1)")
  rejects "phi operand changed" "phi operands differ on an edge" "block3 from block0" ""
    relPre (relPost.replace "(v1 block0)" "(v4 block0)")
  -- the entry
  rejects "the entry block removed" "entry block differs" "block0 and block1" ""
    linPre (linPost.replace "block0:\n        v1.i256 = add v0 1.i256;" "block1:\n        v1.i256 = add v0 1.i256;")
  rejects "another name" "function name" "g" "" linPre (linPost.replace "%f" "%g")
  rejects "another parameter" "parameters differ" "f" "" linPre (linPost.replace "(v0.i256)" "(v9.i256)")

/-! ## A block that has a phi is not merged

The merged block's phi, which the compiler substitutes first (never at `-O0`), is not a statement the
output can keep: the run stops before it. -/

def phiMergePre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        v2.i256 = phi (v1 block0);
        v3.i256 = mul v2 v2;
        return v3;
}
"

def phiMergePost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v3.i256 = mul v2 v2;
        return v3;
}
"

/-- A block with another predecessor cannot be merged away: that predecessor's slot has no block. -/
def sharedPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v1.i256 = add v0 1.i256;
        jump block3;

    block2:
        jump block3;

    block3:
        v2.i256 = mul v0 v0;
        return v2;
}
"

def sharedPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v0 v0;
        return v2;

    block2:
        jump block3;
}
"

#eval show IO Unit from do
  rejects "a block with a phi merged" "statements differ" "block0" "" phiMergePre phiMergePost
  rejects "a shared block merged away" "statements differ" "block2" ""
    sharedPre sharedPost

/-! ## Forwarding blocks, with and without phis

`block3` forwards to `block5` and has a phi, which `block5`'s phi takes; `block4` is kept.  The output
removes `block3`: `block1` and `block2` go to `block5`, whose phi takes the operands of the phi of `block3`
from them. -/

def bridgePre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        br v1 block3 block4;

    block2:
        v3.i256 = sub v0 v1;
        jump block3;

    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        jump block5;

    block4:
        jump block5;

    block5:
        v5.i256 = phi (v4 block3) (v1 block4);
        return v5;
}
"

def bridgePost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        br v1 block5 block4;

    block2:
        v3.i256 = sub v0 v1;
        jump block5;

    block4:
        jump block5;

    block5:
        v5.i256 = phi (v2 block1) (v3 block2) (v1 block4);
        return v5;
}
"

/-- `block3` and `block6` both have phis and forward in turn (`block6` is entered from `block3`'s
    phi's block, `block7`); `block6`'s phi takes `block3`'s. -/
def twicePre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        jump block3;

    block2:
        v3.i256 = sub v0 v1;
        jump block3;

    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        jump block6;

    block6:
        v6.i256 = phi (v4 block3) (5.i256 block7);
        jump block5;

    block7:
        jump block6;

    block5:
        v5.i256 = phi (v6 block6);
        return v5;
}
"

def twicePost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        jump block5;

    block2:
        v3.i256 = sub v0 v1;
        jump block5;

    block7:
        jump block5;

    block5:
        v5.i256 = phi (v2 block1) (v3 block2) (5.i256 block7);
        return v5;
}
"

#eval show IO Unit from do
  accepts "a forwarding block with a phi removed" "" bridgePre bridgePost
  accepts "two forwarding blocks with phis, one after the other" "" twicePre twicePost
  -- the phi operand, from each predecessor
  rejects "phi operand changed" "phi operands differ on an edge" "block5 from block1 (block3 in the input)" ""
    bridgePre (bridgePost.replace "(v2 block1)" "(v3 block1)")
  rejects "phi operand from a removed block's phi, the other predecessor's" "phi operands differ on an edge" "block5 from block2" ""
    bridgePre (bridgePost.replace "(v3 block2)" "(v2 block2)")
  rejects "an operand missing" "phi operands differ on an edge" "block5 from block2" ""
    bridgePre (bridgePost.replace " (v3 block2)" "")
  rejects "the kept block's operand changed" "phi operands differ on an edge" "block5 from block4" ""
    bridgePre (bridgePost.replace "(v1 block4)" "(v0 block4)")
  rejects "two forwarding blocks, the first's operand" "phi operands differ on an edge" "block5 from block2" ""
    twicePre (twicePost.replace "(v3 block2)" "(v2 block2)")
  -- the slots
  rejects "a slot to another block" "a slot leads to another block" "block1: input block3 reaches block5, output block4" ""
    bridgePre (bridgePost.replace "br v1 block5 block4" "br v1 block4 block5")
  rejects "a `br` that became a `jump`" "terminator differs" "block1" ""
    bridgePre (bridgePost.replace "br v1 block5 block4" "jump block5")
  rejects "an output block the input lacks" "block not in the input" "block9" ""
    bridgePre (bridgePost.replace "\n}\n" "\n    block9:\n        return v0;\n}\n")
  rejects "a phi's destination changed in the output" "phis differ" "block5" ""
    bridgePre (bridgePost.replace "v5.i256 = phi" "v6.i256 = phi")
  rejects "a phi's type changed in the output" "phis differ" "block5" ""
    bridgePre (bridgePost.replace "v5.i256 = phi" "v5.i1 = phi")
  rejects "a phi added in the output" "phis differ" "block5" ""
    bridgePre (bridgePost.replace "v5.i256 = phi (v2 block1) (v3 block2) (v1 block4);" "v5.i256 = phi (v2 block1) (v3 block2) (v1 block4);\n        v7.i256 = phi (v2 block1) (v3 block2) (v1 block4);")
  rejects "a branch condition changed" "terminator differs" "block1" ""
    bridgePre (bridgePost.replace "br v1 block5 block4" "br v0 block5 block4")
  -- the removed block's phis must be used by the next block
  rejects "a phi of a removed block unused" "a phi of a removed block is not used" "on the edge into block5 from block1" ""
    (bridgePre.replace "(v4 block3)" "(7.i256 block3)")
    (bridgePost.replace "(v2 block1) (v3 block2)" "(7.i256 block1) (7.i256 block2)")
  rejects "a phi of a removed block used at another type" "a phi of a removed block is not used" "on the edge into block5 from block1" ""
    (bridgePre.replace "v4.i256 = phi" "v4.i1 = phi") bridgePost
  rejects "a phi of the first removed block unused" "a phi of a removed block is not used" "on the edge into block5 from block1" ""
    (twicePre.replace "(v4 block3)" "(7.i256 block3)")
    (twicePost.replace "(v2 block1) (v3 block2)" "(7.i256 block1) (7.i256 block2)")
  -- the destinations of the removed block's phis
  rejects "a removed phi's destination defined in the output" "a removed block's phis are not distinct or are defined in the output" "block3" ""
    (bridgePre.replace "block4:\n        jump block5;" "block4:\n        v4.i256 = add v0 v0;\n        jump block5;")
    (bridgePost.replace "block4:\n        jump block5;" "block4:\n        v4.i256 = add v0 v0;\n        jump block5;")
  rejects "a removed phi's destination a parameter" "a removed block's phis are not distinct or are defined in the output" "block3" ""
    ((bridgePre.replace "v4.i256 = phi" "v0.i256 = phi").replace "(v4 block3)" "(v0 block3)")
    bridgePost
  rejects "two phis with one destination" "a removed block's phis are not distinct or are defined in the output" "block3" ""
    (bridgePre.replace "v4.i256 = phi (v2 block1) (v3 block2);" "v4.i256 = phi (v2 block1) (v3 block2);\n        v4.i256 = phi (v3 block1) (v2 block2);")
    bridgePost
  -- the removed block must be empty
  rejects "a removed block with a statement" "a removed block is not an empty jump" "block1: the removed block3 has statements" ""
    (bridgePre.replace "v4.i256 = phi (v2 block1) (v3 block2);" "v4.i256 = phi (v2 block1) (v3 block2);\n        v9.i256 = add v0 v1;") bridgePost
  rejects "a removed block that does not jump" "a removed block is not an empty jump" "block1: the removed block3 does not end in a jump" ""
    (bridgePre.replace "jump block5;\n\n    block4" "return v4;\n\n    block4") bridgePost
  rejects "an output slot to a block the input lacks" "a slot leads to another block" "block1: input block5 reaches block5, output block3" ""
    bridgePost (bridgePost.replace "br v1 block5 block4" "br v1 block3 block4")

/-- A phi of a removed block consumed two blocks on: `v4` of `block3` passes through `block6`, which has
    no phi of it, to `block5`. -/
def skipPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        jump block3;

    block2:
        v3.i256 = sub v0 v1;
        jump block3;

    block3:
        v4.i256 = phi (v2 block1) (v3 block2);
        jump block6;

    block6:
        v6.i256 = phi (v0 block3);
        jump block5;

    block5:
        v5.i256 = phi (v4 block6);
        v7.i256 = phi (v6 block6);
        v8.i256 = add v5 v7;
        return v8;
}
"

def skipPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i256 = add v0 v1;
        jump block5;

    block2:
        v3.i256 = sub v0 v1;
        jump block5;

    block5:
        v5.i256 = phi (v2 block1) (v3 block2);
        v7.i256 = phi (v0 block1) (v0 block2);
        v8.i256 = add v5 v7;
        return v8;
}
"

#eval show IO Unit from do
  accepts "a phi of a removed block consumed two blocks on" "" skipPre skipPost
  -- the block passed through redefines `v4`, and `block5` consumes `v4` at its type: `block3`'s `v4` is not what it reads
  rejects "a phi passed through a removed block with a phi of its destination" "a phi of a removed block is not used"
    "on the edge into block5 from block1" ""
    (skipPre.replace "v6.i256 = phi (v0 block3);" "v4.i256 = phi (v0 block3);\n        v6.i256 = phi (v0 block3);")
    (skipPost.replace "v5.i256 = phi (v2 block1) (v3 block2);" "v5.i256 = phi (v0 block1) (v0 block2);")
  rejects "a phi consumed two blocks on at another type" "a phi of a removed block is not used" "on the edge into block5 from block1" ""
    (skipPre.replace "v5.i256 = phi (v4 block6);" "v5.i1 = phi (v4 block6);")
    (skipPost.replace "v5.i256 = phi (v2 block1) (v3 block2);" "v5.i1 = phi (v2 block1) (v3 block2);")

/-! ## Cycles, unreachable blocks -/

def cycPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block3:
        jump block1;

    block2:
        return v0;
}
"

def cycPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block2:
        return v0;
}
"

/-- `block9` is unreachable and jumps to `block3`, whose phi names it. -/
def unrPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block2 block3;

    block2:
        jump block3;

    block3:
        v2.i256 = phi (v0 block2) (v0 block0) (1.i256 block9);
        return v2;

    block9:
        jump block3;
}
"

def unrPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block2 block3;

    block2:
        jump block3;

    block3:
        v2.i256 = phi (v0 block2) (v0 block0);
        return v2;
}
"

#eval show IO Unit from do
  rejects "a cycle of removed blocks" "a removed block is not an empty jump" "block0: the removed blocks from block1 do not end" "" cycPre cycPost
  accepts "an unreachable block removed with its phi operand" "" unrPre unrPost
  accepts "an unreachable block kept" "" unrPre unrPre
  accepts "a stale phi operand kept" "" unrPre (unrPost.replace "(v0 block0);" "(v0 block0) (1.i256 block9);")
  rejects "an output slot to a block the input lacks" "a slot leads to another block" "block0: input block3 reaches block3, output block9" ""
    unrPost (unrPost.replace "br v0 block2 block3" "br v0 block2 block9")


/-! ## Real pairs of corpus v18 -/

/-- `__C_init` of `top265-O0/mem_replace_take/C` (init section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realEmptyMergeTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256, i256};
type @layout_7 = {i256, i256};
type @layout_6 = enum {
    #variant_0,
    #variant_1(i256),
};

"#

def realEmptyMergePre : String := r#"func private %__C_init() {
    block0:
        jump block1;

    block1:
        return;
}
"#

def realEmptyMergePost : String := r#"func private %__C_init() {
    block0:
        return;
}
"#

/-- `helper_call` of `top265-O0/acceptance/Case22OwnReservation` (init section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realMergeTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256, i256, i256};
type @layout_3 = {};
type @layout_4 = {@layout_3};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256};

"#

def realMergePre : String := r#"func private %helper_call() {
    block0:
        jump block1;

    block1:
        call %ping;
        return;
}
"#

def realMergePost : String := r#"func private %helper_call() {
    block0:
        call %ping;
        return;
}
"#

/-- `impl_trait_bool__write_key` of `top265-O0/storage_map_key_types/C` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realFoldTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256, i256};
type @layout_3 = {i256, i256};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256};
type @layout_8 = {};
type @layout_9 = {@layout_8};
type @layout_15 = {i256, i256};
type @layout_16 = {i256, i256, i256};
type @__enum_lowered_layout_10_11 = {i256, i256};
type @__enum_lowered_layout_11_12 = {i256, i256};
type @__enum_lowered_layout_12_13 = {i256, i256};
type @__enum_lowered_layout_13_14 = {i256, i256};
type @__enum_lowered_layout_14_15 = {i256, i256};
type @layout_10 = enum {
    #variant_0,
    #variant_1(i128),
};
type @layout_11 = enum {
    #variant_0,
    #variant_1(i32),
};
type @layout_12 = enum {
    #variant_0,
    #variant_1(i64),
};
type @layout_13 = enum {
    #variant_0,
    #variant_1(i16),
};
type @layout_14 = enum {
    #variant_0,
    #variant_1(i8),
};

"#

def realFoldPre : String := r#"func private %impl_trait_bool__write_key(v0.i256, v1.i1) {
    block0:
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        jump block4;

    block3:
        jump block4;

    block4:
        v6.i256 = phi (1.i256 block2) (0.i256 block3);
        call %impl_trait_u256__write_key v0 v6;
        return;
}
"#

def realFoldPost : String := r#"func private %impl_trait_bool__write_key(v0.i256, v1.i1) {
    block0:
        br v1 block4 block3;

    block3:
        jump block4;

    block4:
        v6.i256 = phi (1.i256 block0) (0.i256 block3);
        call %impl_trait_u256__write_key v0 v6;
        return;
}
"#

/-- `__C_recv_0_0` of `top265-O0/abi_signed_int_boundary/C` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realMergeFoldTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {i256};
type @layout_4 = {i256};
type @layout_5 = {i256};
type @layout_6 = {i256};
type @layout_7 = {};
type @layout_8 = {@layout_7};
type @layout_9 = {i256, i256};
type @layout_10 = {i256, i256, i256};

"#

def realMergeFoldPre : String := r#"func private %__C_recv_0_0(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v3.i1 = eq v0 0.i256;
        br v3 block2 block3;

    block2:
        jump block4;

    block3:
        jump block4;

    block4:
        v6.i256 = phi (0.i256 block2) (1.i256 block3);
        return v6;
}
"#

def realMergeFoldPost : String := r#"func private %__C_recv_0_0(v0.i256) -> i256 {
    block0:
        v3.i1 = eq v0 0.i256;
        br v3 block4 block3;

    block3:
        jump block4;

    block4:
        v6.i256 = phi (0.i256 block0) (1.i256 block3);
        return v6;
}
"#

/-- `clamp` of `top265-O0/code_backed_field_const_data/Table` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realBridgeTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256, i256};
type @layout_2 = {i256, i256};
type @layout_3 = {i256};
type @layout_4 = {};
type @layout_5 = {@layout_4};
type @layout_6 = {i256, i256, i256};

global private const [i256; 4] $const_region_0 = [4369, 35791394, 56294995342131, 322380218563901113254980];
global private const @layout_1 $const_region_1 = {19088743, 2309737967};
global private const [i8; 64] $__sonatina_const_words_const_region_1_1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 35, 69, 103, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -119, -85, -51, -17];

"#

def realBridgePre : String := r#"func private %clamp(v0.i256, v1.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v35.i256 = add v0 0.i256;
        v23.*i256 = alloca i256;
        evm_code_copy v23 v35 32.i256;
        v25.i256 = mload v23 i256;
        v7.i1 = lt v1 v25;
        br v7 block2 block3;

    block2:
        v34.i256 = add v0 0.i256;
        v26.*i256 = alloca i256;
        evm_code_copy v26 v34 32.i256;
        v27.i256 = mload v26 i256;
        jump block4;

    block3:
        v33.i256 = add v0 32.i256;
        v28.*i256 = alloca i256;
        evm_code_copy v28 v33 32.i256;
        v29.i256 = mload v28 i256;
        v16.i1 = gt v1 v29;
        br v16 block5 block6;

    block4:
        v17.i256 = phi (v27 block2) (v22 block7);
        return v17;

    block5:
        v32.i256 = add v0 32.i256;
        v30.*i256 = alloca i256;
        evm_code_copy v30 v32 32.i256;
        v31.i256 = mload v30 i256;
        jump block7;

    block6:
        jump block7;

    block7:
        v22.i256 = phi (v31 block5) (v1 block6);
        jump block4;
}
"#

def realBridgePost : String := r#"func private %clamp(v0.i256, v1.i256) -> i256 {
    block0:
        v35.i256 = add v0 0.i256;
        v23.*i256 = alloca i256;
        evm_code_copy v23 v35 32.i256;
        v25.i256 = mload v23 i256;
        v7.i1 = lt v1 v25;
        br v7 block2 block3;

    block2:
        v34.i256 = add v0 0.i256;
        v26.*i256 = alloca i256;
        evm_code_copy v26 v34 32.i256;
        v27.i256 = mload v26 i256;
        jump block4;

    block3:
        v33.i256 = add v0 32.i256;
        v28.*i256 = alloca i256;
        evm_code_copy v28 v33 32.i256;
        v29.i256 = mload v28 i256;
        v16.i1 = gt v1 v29;
        br v16 block5 block4;

    block4:
        v17.i256 = phi (v27 block2) (v1 block3) (v31 block5);
        return v17;

    block5:
        v32.i256 = add v0 32.i256;
        v30.*i256 = alloca i256;
        evm_code_copy v30 v32 32.i256;
        v31.i256 = mload v30 i256;
        jump block4;
}
"#

/-- `downcast_saturate` of `feproofs/O0/Case44Bank/Case44Bank` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realChain3Types : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {@layout_0, i256};
type @layout_4 = {};
type @layout_5 = {@layout_4};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256, i256};
type @layout_8 = {i256, i256};

"#

def realChain3Pre : String := r#"func private %downcast_saturate(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = call %to_word v0;
        br 1.i1 block2 block3;

    block2:
        br 0.i1 block8 block6;

    block3:
        v55.i256 = sub 0.i256 1.i256;
        v56.i1 = lt 0.i256 1.i256;
        br v56 block27 block28;

    block4:
        v13.i256 = phi (v23 block11) (v31 block14);
        return v13;

    block5:
        jump block7;

    block6:
        jump block7;

    block7:
        v14.i256 = phi (0.i256 block5) (v2 block6);
        v15.i1 = gt v14 -1.i256;
        br v15 block9 block10;

    block8:
        v18.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v19.i1 = eq v18 0.i256;
        v20.i1 = is_zero v19;
        br v20 block5 block6;

    block9:
        jump block11;

    block10:
        v22.i256 = call %impl_trait_usize__from_word v14;
        jump block11;

    block11:
        v23.i256 = phi (-1.i256 block9) (v22 block10);
        jump block4;

    block12:
        v26.i1 = slt v2 0.i256;
        br v26 block15 block16;

    block13:
        v28.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v29.i1 = eq v28 0.i256;
        v30.i1 = is_zero v29;
        br v30 block21 block22;

    block14:
        v31.i256 = phi (v35 block17) (v46 block23);
        jump block4;

    block15:
        jump block17;

    block16:
        v34.i1 = slt v55 v2;
        br v34 block18 block19;

    block17:
        v35.i256 = phi (0.i256 block15) (v40 block20);
        jump block14;

    block18:
        v37.i256 = call %impl_trait_usize__from_word v55;
        jump block20;

    block19:
        v39.i256 = call %impl_trait_usize__from_word v2;
        jump block20;

    block20:
        v40.i256 = phi (v37 block18) (v39 block19);
        jump block17;

    block21:
        v42.i256 = call %impl_trait_usize__from_word v55;
        jump block23;

    block22:
        v45.i1 = slt v55 v2;
        br v45 block24 block25;

    block23:
        v46.i256 = phi (v42 block21) (v51 block26);
        jump block14;

    block24:
        v48.i256 = call %impl_trait_usize__from_word v55;
        jump block26;

    block25:
        v50.i256 = call %impl_trait_usize__from_word v2;
        jump block26;

    block26:
        v51.i256 = phi (v48 block24) (v50 block25);
        jump block23;

    block27:
        evm_revert_word 1313373041.i256 17.i256;

    block28:
        br 0.i1 block12 block13;
}
"#

def realChain3Post : String := r#"func private %downcast_saturate(v0.i256) -> i256 {
    block0:
        v2.i256 = call %to_word v0;
        br 1.i1 block2 block3;

    block2:
        br 0.i1 block8 block6;

    block3:
        v55.i256 = sub 0.i256 1.i256;
        v56.i1 = lt 0.i256 1.i256;
        br v56 block27 block28;

    block4:
        v13.i256 = phi (-1.i256 block7) (v22 block10) (0.i256 block12) (v37 block18) (v39 block19) (v42 block21) (v48 block24) (v50 block25);
        return v13;

    block6:
        jump block7;

    block7:
        v14.i256 = phi (0.i256 block8) (v2 block6);
        v15.i1 = gt v14 -1.i256;
        br v15 block4 block10;

    block8:
        v18.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v19.i1 = eq v18 0.i256;
        v20.i1 = is_zero v19;
        br v20 block7 block6;

    block10:
        v22.i256 = call %impl_trait_usize__from_word v14;
        jump block4;

    block12:
        v26.i1 = slt v2 0.i256;
        br v26 block4 block16;

    block13:
        v28.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v29.i1 = eq v28 0.i256;
        v30.i1 = is_zero v29;
        br v30 block21 block22;

    block16:
        v34.i1 = slt v55 v2;
        br v34 block18 block19;

    block18:
        v37.i256 = call %impl_trait_usize__from_word v55;
        jump block4;

    block19:
        v39.i256 = call %impl_trait_usize__from_word v2;
        jump block4;

    block21:
        v42.i256 = call %impl_trait_usize__from_word v55;
        jump block4;

    block22:
        v45.i1 = slt v55 v2;
        br v45 block24 block25;

    block24:
        v48.i256 = call %impl_trait_usize__from_word v55;
        jump block4;

    block25:
        v50.i256 = call %impl_trait_usize__from_word v2;
        jump block4;

    block27:
        evm_revert_word 1313373041.i256 17.i256;

    block28:
        br 0.i1 block12 block13;
}
"#

/-- `sift_down__ge513` of `top265-O0/storage_heap/Heaps` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realTwoPhisTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256, i256};
type @layout_1 = {i256, i256};
type @layout_2 = {i256};
type @layout_3 = {i256};
type @layout_4 = {};
type @layout_5 = {@layout_4};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256, i256};
type @__enum_lowered_layout_8_11 = {i256, i256};
type @__enum_lowered_layout_9_14 = {i256, i256};
type @layout_8 = enum {
    #variant_0,
    #variant_1,
    #variant_2(i256),
};
type @layout_9 = enum {
    #variant_0,
    #variant_1(i256),
};

global private const @layout_1 $const_region_0 = {0, 0};
global private const @layout_0 $const_region_1 = {0, 0};
global private const @layout_0 $const_region_2 = {1, 0};

"#

def realTwoPhisPre : String := r#"func private %sift_down__ge513(v0.i256, v1.i256, v2.i256) {
    block0:
        jump block1;

    block1:
        v4.i256 = evm_sload v0;
        jump block2;

    block2:
        v52.i256 = phi (v1 block1) (v79 block16);
        jump block3;

    block3:
        v89.i256 = shl 1.i256 v52;
        v90.i256 = shr 255.i256 v52;
        v92.i1 = ne v90 0.i256;
        br v92 block17 block18;

    block4:
        v21.i256 = add v0 1.i256;
        call %set__gbd8e v21 v52 v2;
        return;

    block7:
        v25.i256 = add v0 1.i256;
        v26.i256 = call %get__gbd8e v25 v99;
        v93.i256 = add v99 1.i256;
        v94.i1 = lt v93 v99;
        br v94 block17 block20;

    block8:
        v95.i256 = add v99 1.i256;
        v96.i1 = lt v95 v99;
        br v96 block17 block21;

    block9:
        jump block10;

    block10:
        v79.i256 = phi (v99 block9) (v80 block13);
        v39.i256 = phi (v26 block9) (v64 block13);
        v41.i1 = call %impl_trait_u256__lt v39 v2;
        v42.i1 = is_zero v41;
        br v42 block4 block16;

    block11:
        v97.i256 = add v99 1.i256;
        v98.i1 = lt v97 v99;
        br v98 block17 block22;

    block12:
        jump block13;

    block13:
        v80.i256 = phi (v97 block22) (v99 block12);
        v64.i256 = phi (v36 block22) (v26 block12);
        jump block10;

    block16:
        v50.i256 = add v0 1.i256;
        call %set__gbd8e v50 v52 v39;
        jump block2;

    block17:
        evm_revert_word 1313373041.i256 17.i256;

    block18:
        v99.i256 = add v89 1.i256;
        v100.i1 = lt v99 v89;
        br v100 block17 block19;

    block19:
        v16.i1 = lt v99 v4;
        v17.i1 = is_zero v16;
        br v17 block4 block7;

    block20:
        v30.i1 = lt v93 v4;
        br v30 block8 block9;

    block21:
        v35.i256 = add v0 1.i256;
        v36.i256 = call %get__gbd8e v35 v95;
        v38.i1 = call %impl_trait_u256__lt v36 v26;
        br v38 block11 block12;

    block22:
        jump block13;
}
"#

def realTwoPhisPost : String := r#"func private %sift_down__ge513(v0.i256, v1.i256, v2.i256) {
    block0:
        v4.i256 = evm_sload v0;
        jump block2;

    block2:
        v52.i256 = phi (v1 block0) (v79 block16);
        v89.i256 = shl 1.i256 v52;
        v90.i256 = shr 255.i256 v52;
        v92.i1 = ne v90 0.i256;
        br v92 block17 block18;

    block4:
        v21.i256 = add v0 1.i256;
        call %set__gbd8e v21 v52 v2;
        return;

    block7:
        v25.i256 = add v0 1.i256;
        v26.i256 = call %get__gbd8e v25 v99;
        v93.i256 = add v99 1.i256;
        v94.i1 = lt v93 v99;
        br v94 block17 block20;

    block8:
        v95.i256 = add v99 1.i256;
        v96.i1 = lt v95 v99;
        br v96 block17 block21;

    block10:
        v79.i256 = phi (v99 block20) (v99 block21) (v97 block11);
        v39.i256 = phi (v26 block20) (v26 block21) (v36 block11);
        v41.i1 = call %impl_trait_u256__lt v39 v2;
        v42.i1 = is_zero v41;
        br v42 block4 block16;

    block11:
        v97.i256 = add v99 1.i256;
        v98.i1 = lt v97 v99;
        br v98 block17 block10;

    block16:
        v50.i256 = add v0 1.i256;
        call %set__gbd8e v50 v52 v39;
        jump block2;

    block17:
        evm_revert_word 1313373041.i256 17.i256;

    block18:
        v99.i256 = add v89 1.i256;
        v100.i1 = lt v99 v89;
        br v100 block17 block19;

    block19:
        v16.i1 = lt v99 v4;
        v17.i1 = is_zero v16;
        br v17 block4 block7;

    block20:
        v30.i1 = lt v93 v4;
        br v30 block8 block10;

    block21:
        v35.i256 = add v0 1.i256;
        v36.i256 = call %get__gbd8e v35 v95;
        v38.i1 = call %impl_trait_u256__lt v36 v26;
        br v38 block11 block10;
}
"#

/-- `__EnumContract_recv_0_2` of `top265-O0/enum/EnumContract` (runtime section): the function before `evm_legalize_cfg_cleanup` and after it. -/
def realBrTableTypes : String := r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256, i256};
type @__enum_lowered_layout_6_8 = {i256, i256};
type @layout_6 = enum {
    #variant_0,
    #variant_1(i256),
};

"#

def realBrTablePre : String := r#"func private %__EnumContract_recv_0_2(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v12.i256 = bitcast 1.i1 i256;
        v9.@__enum_lowered_layout_6_8 = agg.make @__enum_lowered_layout_6_8 v12 v0;
        v13.i256 = extract_value v9 0.i256;
        v14.i1 = bitcast v13 i1;
        br_table v14 block4 (1.i1 block3);

    block2:
        v6.i256 = phi (1.i256 block3) (0.i256 block4);
        return v6;

    block3:
        jump block2;

    block4:
        jump block2;
}
"#

def realBrTablePost : String := r#"func private %__EnumContract_recv_0_2(v0.i256) -> i256 {
    block0:
        v12.i256 = bitcast 1.i1 i256;
        v9.@__enum_lowered_layout_6_8 = agg.make @__enum_lowered_layout_6_8 v12 v0;
        v13.i256 = extract_value v9 0.i256;
        v14.i1 = bitcast v13 i1;
        br_table v14 block4 (1.i1 block2);

    block2:
        v6.i256 = phi (1.i256 block0) (0.i256 block4);
        return v6;

    block4:
        jump block2;
}
"#


#eval show IO Unit from do
  accepts "a block of `return` merged into the entry block" realEmptyMergeTypes realEmptyMergePre realEmptyMergePost
  accepts "a block of statements merged" realMergeTypes realMergePre realMergePost
  accepts "an empty block forwarded" realFoldTypes realFoldPre realFoldPost
  accepts "a block merged and an empty block forwarded" realMergeFoldTypes realMergeFoldPre realMergeFoldPost
  accepts "`clamp`: forwarding blocks with a phi" realBridgeTypes realBridgePre realBridgePost
  accepts "`downcast_saturate`: three forwarding blocks with phis in a row" realChain3Types realChain3Pre realChain3Post
  accepts "`sift_down`: a forwarding block with two phis" realTwoPhisTypes realTwoPhisPre realTwoPhisPost
  accepts "a `br_table` retargeted" realBrTableTypes realBrTablePre realBrTablePost
  -- the pair the other way round (an output block the input does not have as that run) and unchanged
  for (what, ty, pre) in [("merge", realMergeTypes, realMergePre), ("clamp", realBridgeTypes, realBridgePre),
      ("downcast_saturate", realChain3Types, realChain3Pre), ("br_table", realBrTableTypes, realBrTablePre)] do
    accepts s!"{what} unchanged" ty pre pre
  for (what, ty, pre, post) in [("merge", realMergeTypes, realMergePre, realMergePost),
      ("clamp", realBridgeTypes, realBridgePre, realBridgePost),
      ("downcast_saturate", realChain3Types, realChain3Pre, realChain3Post),
      ("br_table", realBrTableTypes, realBrTablePre, realBrTablePost)] do
    if (verdict ty post pre).1 then fail s!"{what}: the pair reversed is accepted"
  -- mutants of the real pairs
  rejects "clamp: an operand taken from the wrong predecessor" "phi operands differ on an edge" "block4 from block3 (block7 in the input)"
    realBridgeTypes realBridgePre (realBridgePost.replace "(v1 block3)" "(v27 block3)")
  rejects "clamp: a phi label not renamed" "phi operands differ on an edge" "block4 from block5 (block7 in the input)"
    realBridgeTypes realBridgePre (realBridgePost.replace "(v31 block5)" "(v31 block6)")
  rejects "clamp: a block merged but its statement changed" "statements differ" "block0"
    realBridgeTypes realBridgePre (realBridgePost.replace "v35.i256 = add v0 0.i256;" "v35.i256 = add v0 1.i256;")
  rejects "downcast_saturate: a constant changed" "phi operands differ on an edge" "block4 from block12"
    realChain3Types realChain3Pre (realChain3Post.replace "(0.i256 block12)" "(1.i256 block12)")
  rejects "downcast_saturate: the phi of the middle of the chain taken from the wrong block" "phi operands differ on an edge" "block4 from block18"
    realChain3Types realChain3Pre (realChain3Post.replace "(v37 block18)" "(v39 block18)")
  rejects "sift_down: an operand changed" "phi operands differ on an edge" ""
    realTwoPhisTypes realTwoPhisPre (realTwoPhisPost.replace "(v99 block20) (v99 block21) (v97 block11)" "(v99 block20) (v99 block21) (v99 block11)")
  rejects "br_table: a case to another block" "a slot leads to another block" "block0: input block3 reaches block2, output block4"
    realBrTableTypes realBrTablePre (realBrTablePost.replace "(1.i1 block2)" "(1.i1 block4)")
  rejects "br_table: turned into a jump" "terminator differs" "block0"
    realBrTableTypes realBrTablePre (realBrTablePost.replace "br_table v14 block4 (1.i1 block2);" "jump block4;")

/-! ## The step on objects -/

def secOf (types fn : String) : HSection :=
  match H.Parse.parseModule (types ++ fn) with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

#eval show IO Unit from do
  let (before, after) := (secOf "" bridgePre, secOf "" bridgePost)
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
  let bad := secOf "" (bridgePost.replace "br v1 block5 block4" "br v1 block4 block5")
  let hb : H.Object := ⟨bad, bad⟩
  if checkUpdate hb [] fs then fail "a bad output: accepted"
  unless whyUpdate hb [] fs ==
      some ("runtime", "f: a slot leads to another block (block1: input block3 reaches block5, output block4)") do
    fail s!"a bad output: {repr (whyUpdate hb [] fs)}"
  -- an unlisted function is not looked at (the object after the pass may be anything there)
  unless checkUpdate hb [] [] do fail "an empty step reads the object"

/-! ## The kernel decides a pair

`block1` and `block2` go to `block3`, which has a phi and forwards to the block `5`, whose phi takes it; the
entry `block0` has a `br`.  The output removes `block3`, and `block2` is merged with nothing. -/

def kPre : HFunc :=
  ⟨"f", [(0, .int 256), (1, .int 256)], [.int 256],
    [⟨0, [], [], .base (.br (.var 0) 1 2)⟩,
     ⟨1, [], [⟨[(2, .int 256)], .base (.bin .add (.var 0) (.var 1))⟩], .base (.br (.var 1) 3 4)⟩,
     ⟨2, [], [⟨[(3, .int 256)], .base (.bin .sub (.var 0) (.var 1))⟩], .base (.jump 3)⟩,
     ⟨3, [⟨4, .int 256, [(.var 2, 1), (.var 3, 2)]⟩], [], .base (.jump 5)⟩,
     ⟨4, [], [], .base (.jump 5)⟩,
     ⟨5, [⟨5, .int 256, [(.var 4, 3), (.var 1, 4)]⟩], [], .base (.ret [.var 5])⟩]⟩

def kPost : HFunc :=
  ⟨"f", [(0, .int 256), (1, .int 256)], [.int 256],
    [⟨0, [], [], .base (.br (.var 0) 1 2)⟩,
     ⟨1, [], [⟨[(2, .int 256)], .base (.bin .add (.var 0) (.var 1))⟩], .base (.br (.var 1) 5 4)⟩,
     ⟨2, [], [⟨[(3, .int 256)], .base (.bin .sub (.var 0) (.var 1))⟩], .base (.jump 5)⟩,
     ⟨4, [], [], .base (.jump 5)⟩,
     ⟨5, [⟨5, .int 256, [(.var 2, 1), (.var 3, 2), (.var 1, 4)]⟩], [], .base (.ret [.var 5])⟩]⟩

example : checkMergeH kPre kPost = true := by decide +kernel

/-- An operand of the phi changed. -/
example : checkMergeH kPre
    { kPost with blocks := kPost.blocks.map fun b =>
        if b.id = 5 then { b with phis := [⟨5, .int 256, [(.var 3, 1), (.var 3, 2), (.var 1, 4)]⟩] } else b } = false := by
  decide +kernel

/-- The other way round. -/
example : checkMergeH kPost kPre = false := by decide +kernel

end Fe.Sonatina.Stage3.Place.Merge.Tests
