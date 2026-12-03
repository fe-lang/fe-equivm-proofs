import Fe.Sonatina.Stage3.Steps.EvmLegSec
import Fe.Sonatina.H.Parse

/-!
# Tests of the EVM legalization check, core tier (`Stage3/Steps/EvmLeg.lean`, `s3/s7a`)

`EvmLeg.whyFunc` on pairs in the IR text syntax, read by the handover reader: real functions of corpus
v18 (`FeConstant`, `-O0`: the selector dispatch with the mask omitted after a `shr`, a `br_table` key,
the `usubo`/`phi`/`agg.make` of `size`, a `gep` index, an `evm_malloc` of `*i8`, `uaddo` of `payload_end`)
and hand-written pairs for each rule.  Each accepted pair is accepted by `checkFunc` and `whyFunc`;
each rejected one is rejected for the reason `whyFunc` names.

Accepted: a signature, phi, immediate and pointer-type widening; `zext` of `iN` and `i1`; `trunc` masked
from a 256-bit and from a narrow value, and with the mask omitted after a `shr`, an `and` and a
`zext` of an `i1` in its own block; `uaddo`, `usubo`; a call with a widened immediate; an `evm_*`
operation on a narrow value; stable aggregates in place; narrow arithmetic, bitwise operations,
shifts, unsigned comparisons, `not`, `mstore`, `sext` and `uaddo`/`usubo`/`umulo` (tier C); `evm_udivo`; a `br_table` and an `evm_revert_word`.

Rejected: a mask dropped where nothing bounds the value; a mask omitted after a `shr` in another block
or after a bound that is too wide; a sign-extending `zext`; an immediate widened with another value;
a narrow `trunc` result used with no mask; a `uaddo`/`usubo` with a wrong flag; narrow signed
comparisons, `select`, `evm_code_load`, `sext` from an `i1`, the signed overflow
operations; an ill-typed input (a comparison of
two widths, a call argument of another width, an `mstore` of another width); a new id that is an input
id; a replaced id named in the output; statements, terminators and phi operands changed; a parameter
not widened; an input that is not in strict SSA form; a struct table that changes.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg.Tests

open Ethereum Fe.EVM Fe.Sonatina Fe.Sonatina.H

def hdr (types : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\"", "evm_fixed_memory_limit = 0x0"] ++ types) ++ "\n"

/-- The module of the input: its functions, with the struct types. -/
def modOf (types : List String) (fns : List String) : HModule :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => m
  | .error e => panic! e

/-- The first function of the module text `post` (the output). -/
def outOf (types : List String) (post : String) : HFunc :=
  match H.Parse.parseModule (hdr types ++ post) with
  | .ok m => m.funcs.head?.getD default
  | .error e => panic! e

/-- Why the first function of the input, `fns`, legalizes to `post` is rejected, if it is. -/
def why (types : List String) (fns : List String) (post : String) : Option String :=
  let M := modOf types fns
  whyFuncFull M M.structs (M.funcs.head?.getD default) (outOf types post)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The pair is accepted by `checkFunc` and `whyFunc`. -/
def accepts (types : List String) (fns : List String) (post : String) : Bool :=
  let M := modOf types fns
  (checkFuncFull M M.structs (M.funcs.head?.getD default) (outOf types post) &&
      (why types fns post).isNone) ||
    dbgTrace s!"rejected: {repr (why types fns post)}" fun _ => false

/-- The pair is rejected, with a reason that contains `r`. -/
def rejects (r : String) (types : List String) (fns : List String) (post : String) : Bool :=
  let M := modOf types fns
  let w := why types fns post
  (!checkFuncFull M M.structs (M.funcs.head?.getD default) (outOf types post) && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

def noTypes : List String := []
def noStructs : List (String × List Ty) := []
def ts : List String := ["type @S = {i256, i256};"]

/-! ## Real pairs: FeConstant, corpus v18 `-O0` -/

def dispatchPre : String := "
func private %contract_runtime_root_FeConstant() {
    block0:
        jump block1;

    block1:
        v1.i256 = evm_calldata_size;
        v2.i1 = lt v1 4.i256;
        br v2 block3 block2;

    block2:
        v4.i256 = evm_calldata_load 0.i256;
        v6.i256 = shr 224.i256 v4;
        v7.i32 = trunc v6 i32;
        br_table v7 block3 (-2051310231.i32 block4);

    block3:
        evm_revert 0.i256 0.i256;

    block4:
        call %contract_recv_abi_FeConstant_2243657065;
        unreachable;
}
"

def recv : String := "
func private %contract_recv_abi_FeConstant_2243657065() {
    block0:
        evm_stop;
}
"

def dispatchPost : String := "
func private %contract_runtime_root_FeConstant() {
    block0:
        jump block1;

    block1:
        v1.i256 = evm_calldata_size;
        v2.i1 = lt v1 4.i256;
        br v2 block3 block2;

    block2:
        v4.i256 = evm_calldata_load 0.i256;
        v6.i256 = shr 224.i256 v4;
        v9.i256 = or v6 0.i256;
        br_table v9 block3 (2243657065.i256 block4);

    block3:
        evm_revert 0.i256 0.i256;

    block4:
        call %contract_recv_abi_FeConstant_2243657065;
        unreachable;
}
"

/- The mask is omitted after the `shr` of the same block, and the key is widened. -/
#guard accepts noTypes [dispatchPre, recv] dispatchPost

/-- The same selector with the mask kept is accepted too. -/
def dispatchMasked : String := (dispatchPost.replace "v9.i256 = or v6 0.i256;"
  "v9.i256 = and v6 4294967295.i256;")

#guard accepts noTypes [dispatchPre, recv] dispatchMasked

/- A mask omitted after a bound that is too wide (`shr 192` leaves 64 bits). -/
#guard rejects "window differs" noTypes [dispatchPre.replace "shr 224.i256" "shr 192.i256", recv]
  (dispatchPost.replace "shr 224.i256" "shr 192.i256")

/- The widened key with another value. -/
#guard rejects "terminator differs" noTypes [dispatchPre, recv]
  (dispatchPost.replace "2243657065.i256 block4" "2243657066.i256 block4")

def fromWordPre : String := "
func private %impl_trait_u64__from_word(v0.i256) -> i64 {
    block0:
        jump block1;

    block1:
        v2.i64 = trunc v0 i64;
        return v2;
}
"

def fromWordPost : String := "
func private %impl_trait_u64__from_word(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v4.i256 = and v0 18446744073709551615.i256;
        return v4;
}
"

#guard accepts noTypes [fromWordPre] fromWordPost
/- A mask dropped where nothing bounds the value (`v0` is a parameter). -/
#guard rejects "window differs" noTypes [fromWordPre] (fromWordPost.replace
  "and v0 18446744073709551615.i256" "or v0 0.i256")
/- The mask of another width. -/
#guard rejects "window differs" noTypes [fromWordPre] (fromWordPost.replace
  "18446744073709551615.i256" "4294967295.i256")
/- The return type left narrow. -/
#guard rejects "return types differ" noTypes [fromWordPre] (fromWordPost.replace "-> i256" "-> i64")

def sizePre : String := "
func inline(always) private %size(v16.i256) -> i64 {
    block0:
        v17.@layout_1 = agg.make @layout_1 v16;
        jump block1;

    block1:
        v1.i256 = evm_calldata_size;
        v4.i256 = extract_value v17 0.i256;
        v5.i1 = gt v4 v1;
        br v5 block2 block3;

    block2:
        jump block4;

    block3:
        v8.i256 = extract_value v17 0.i256;
        (v10.i256, v11.i1) = usubo v1 v8;
        br v11 block5 block6;

    block4:
        v15.i64 = phi (0.i64 block2) (v14 block6);
        return v15;

    block5:
        evm_revert_word 1313373041.i32 17.i256;

    block6:
        v14.i64 = call %downcast_truncate v10;
        jump block4;
}
"

def downcastPre : String := "
func private %downcast_truncate(v0.i256) -> i64 {
    block0:
        v2.i64 = trunc v0 i64;
        return v2;
}
"

def sizePost : String := "
func inline(always) private %size(v16.i256) -> i256 {
    block0:
        v17.@layout_1 = agg.make @layout_1 v16;
        jump block1;

    block1:
        v1.i256 = evm_calldata_size;
        v4.i256 = extract_value v17 0.i256;
        v5.i1 = gt v4 v1;
        br v5 block2 block3;

    block2:
        jump block4;

    block3:
        v8.i256 = extract_value v17 0.i256;
        v18.i256 = sub v1 v8;
        v19.i1 = lt v1 v8;
        br v19 block5 block6;

    block4:
        v15.i256 = phi (0.i256 block2) (v14 block6);
        return v15;

    block5:
        evm_revert_word 1313373041.i256 17.i256;

    block6:
        v14.i256 = call %downcast_truncate v18;
        jump block4;
}
"

def l1 : List String := ["type @layout_1 = {i256};"]

/- `usubo`, a phi with an immediate widened, an `agg.make` and `extract_value` in place, a call
    whose result is widened. -/
#guard accepts l1 [sizePre, downcastPre] sizePost
/- The flag compares the other way. -/
#guard rejects "window differs" l1 [sizePre, downcastPre] (sizePost.replace "lt v1 v8" "lt v8 v1")
/- The flag is the difference's comparison. -/
#guard rejects "window differs" l1 [sizePre, downcastPre] (sizePost.replace "lt v1 v8" "lt v18 v1")
/- An `add` where a `sub` was. -/
#guard rejects "window differs" l1 [sizePre, downcastPre] (sizePost.replace "sub v1 v8" "add v1 v8")
/- The phi's immediate not widened. -/
#guard rejects "phis differ" l1 [sizePre, downcastPre] (sizePost.replace "(0.i256 block2)" "(0.i64 block2)")
/- The call's result not widened. -/
#guard rejects "statement differs" l1 [sizePre, downcastPre]
  (sizePost.replace "v14.i256 = call" "v14.i64 = call")
/- A use of the replaced result `v10`. -/
#guard rejects "statement differs" l1 [sizePre, downcastPre] (sizePost.replace "downcast_truncate v18" "downcast_truncate v10")
/- The terminator not widened. -/
#guard rejects "terminator differs" l1 [sizePre, downcastPre] (sizePost.replace "1313373041.i256" "1313373041.i32")
/- A statement dropped. -/
#guard rejects "differ" l1 [sizePre, downcastPre] (sizePost.replace "        v5.i1 = gt v4 v1;\n" "")
/- The block's id changed. -/
#guard rejects "differs" l1 [sizePre, downcastPre] (sizePost.replace "v14.i256 = call %downcast_truncate v18;\n        jump block4;"
  "v14.i256 = call %downcast_truncate v18;\n        jump block5;")

def payloadEndPre : String := "
func private %payload_end(v1.i256, v2.i256) -> i256 {
    block0:
        jump block1;

    block1:
        (v5.i256, v6.i1) = uaddo v2 32.i256;
        br v6 block2 block3;

    block2:
        evm_revert_word 1313373041.i32 17.i256;

    block3:
        return v5;
}
"

def payloadEndPost : String := "
func private %payload_end(v1.i256, v2.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v9.i256 = add v2 32.i256;
        v10.i1 = lt v9 v2;
        br v10 block2 block3;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block3:
        return v9;
}
"

/- `uaddo` at 256 bits. -/
#guard accepts noTypes [payloadEndPre] payloadEndPost
/- The flag compares with the other operand. -/
#guard rejects "window differs" noTypes [payloadEndPre] (payloadEndPost.replace "lt v9 v2" "lt v9 32.i256")
/- The sum is `sub`. -/
#guard rejects "window differs" noTypes [payloadEndPre] (payloadEndPost.replace "add v2 32.i256" "sub v2 32.i256")
/- A new id that is an input id (`v1`). -/
#guard rejects "a new id is in the input" noTypes [payloadEndPre]
  ((payloadEndPost.replace "v9" "v1").replace "v10" "v11")
/- The replaced result `v5` as the id of the window. -/
#guard rejects "a new id is in the input" noTypes [payloadEndPre]
  (payloadEndPost.replace "v9" "v5")
/-- Two windows give the same new id. -/
def twoPre : String := "
func private %two(v1.i256, v2.i256) -> i256 {
    block0:
        (v5.i256, v6.i1) = uaddo v2 32.i256;
        (v7.i256, v8.i1) = uaddo v5 32.i256;
        v9.i1 = or v6 v8;
        br v9 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        return v7;
}
"
def twoPost : String := "
func private %two(v1.i256, v2.i256) -> i256 {
    block0:
        v20.i256 = add v2 32.i256;
        v21.i1 = lt v20 v2;
        v22.i256 = add v20 32.i256;
        v23.i1 = lt v22 v20;
        v9.i1 = or v21 v23;
        br v9 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        return v22;
}
"
#guard accepts noTypes [twoPre] twoPost
#guard rejects "a new id is defined twice" noTypes [twoPre] (twoPost.replace "v22" "v20")

def usuboPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = usubo v0 v1;
        br v3 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        return v2;
}
"
def usuboPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v5.i256 = sub v0 v1;
        v6.i1 = lt v0 v1;
        br v6 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        return v5;
}
"
#guard accepts noTypes [usuboPre] usuboPost
#guard rejects "window differs" noTypes [usuboPre] (usuboPost.replace "lt v0 v1" "lt v1 v0")
#guard rejects "window differs" noTypes [usuboPre] (usuboPost.replace "lt v0 v1" "lt v5 v0")

def allocPre : String := "
func private %alloc_bytes(v0.i256) -> i256 {
    block0:
        v7.*i8 = evm_malloc v0;
        v8.i256 = ptr_to_int v7 i256;
        return v8;
}
"
def allocPost : String := "
func private %alloc_bytes(v0.i256) -> i256 {
    block0:
        v7.*i256 = evm_malloc v0;
        v8.i256 = ptr_to_int v7 i256;
        return v8;
}
"
/- `*i8` becomes `*i256`. -/
#guard accepts noTypes [allocPre] allocPost
#guard rejects "statement differs" noTypes [allocPre] (allocPost.replace "*i256" "*i8")

def gepPre : String := "
func private %ptr(noalias v0.*@layout_4) -> i256 {
    block0:
        v3.*i256 = gep v0 0.i64 1.i256;
        v4.i256 = mload v3 i256;
        return v4;
}
"
def gepPost : String := "
func private %ptr(noalias v0.*@layout_4) -> i256 {
    block0:
        v3.*i256 = gep v0 0.i256 1.i256;
        v4.i256 = mload v3 i256;
        return v4;
}
"
def l4 : List String := ["type @layout_4 = {i256, i256};"]
#guard accepts l4 [gepPre] gepPost
/- An immediate widened with another value. -/
#guard rejects "statement differs" l4 [gepPre] (gepPost.replace "0.i256 1.i256" "1.i256 1.i256")
#guard rejects "statement differs" l4 [gepPre] (gepPost.replace "0.i256 1.i256" "0.i64 1.i256")

/-! ## Real pairs: `zext` of an `i64` (Blake2F) and of an `i1` (DepositContract), corpus v18 `-O0` -/

def toWordPre : String := "
func private %impl_trait_u64__to_word(v0.i64) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = zext v0 i256;
        return v2;
}
"
def toWordPost : String := "
func private %impl_trait_u64__to_word(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v4.i256 = or v0 0.i256;
        return v4;
}
"
#guard accepts noTypes [toWordPre] toWordPost

def encodePre : String := "
func inline(always) private %impl_trait_bool__encode__gf13e(v0.i1, v7.i256, v8.i256) {
    block0:
        v9.@layout_6 = agg.make @layout_6 v7 v8;
        jump block1;

    block1:
        v4.i256 = zext v0 i256;
        call %impl_AbiFrame__store_word v7 v8 0.i256 v4;
        return;
}
"
def encodePost : String := "
func inline(always) private %impl_trait_bool__encode__gf13e(v0.i1, v7.i256, v8.i256) {
    block0:
        v9.@layout_6 = agg.make @layout_6 v7 v8;
        jump block1;

    block1:
        v10.i256 = bitcast v0 i256;
        call %impl_AbiFrame__store_word v7 v8 0.i256 v10;
        return;
}
"
def storeWord : String := "
func private %impl_AbiFrame__store_word(v0.i256, v1.i256, v2.i256, v3.i256) {
    block0:
        return;
}
"
def l6 : List String := ["type @layout_6 = {i256, i256};"]
#guard accepts l6 [encodePre, storeWord] encodePost
#guard rejects "window differs" l6 [encodePre, storeWord] (encodePost.replace "bitcast v0 i256" "or v0 0.i256")

/-! ## The rules, hand-written -/

def zextPre : String := "
func private %f(v0.i8) -> i256 {
    block0:
        v1.i256 = zext v0 i256;
        return v1;
}
"
def zextPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v5.i256 = or v0 0.i256;
        return v5;
}
"
#guard accepts noTypes [zextPre] zextPost
/- A sign-extending rewrite of a `zext`. -/
#guard rejects "window differs" noTypes [zextPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v4.i256 = shl 248.i256 v0;
        v5.i256 = sar 248.i256 v4;
        return v5;
}
"
#guard rejects "parameters differ" noTypes [zextPre] (zextPost.replace "(v0.i256)" "(v0.i8)")
#guard rejects "window differs" noTypes [zextPre] (zextPost.replace "or v0 0.i256" "or v0 1.i256")
/- The `zext` kept. -/
#guard rejects "differs" noTypes [zextPre] (zextPost.replace "or v0 0.i256" "zext v0 i256")

def zext1Pre : String := "
func private %f(v0.i1) -> i256 {
    block0:
        v1.i256 = zext v0 i256;
        return v1;
}
"
def zext1Post : String := "
func private %f(v0.i1) -> i256 {
    block0:
        v5.i256 = bitcast v0 i256;
        return v5;
}
"
#guard accepts noTypes [zext1Pre] zext1Post
#guard rejects "window differs" noTypes [zext1Pre] (zext1Post.replace "bitcast v0 i256" "or v0 0.i256")

def truncNarrowPre : String := "
func private %f(v0.i64) -> i32 {
    block0:
        v1.i32 = trunc v0 i32;
        return v1;
}
"
def truncNarrowPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v5.i256 = or v0 0.i256;
        v6.i256 = and v5 4294967295.i256;
        return v6;
}
"
/- From a narrow value: the `or` first, then the mask. -/
#guard accepts noTypes [truncNarrowPre] truncNarrowPost
/- No mask. -/
#guard rejects "window differs" noTypes [truncNarrowPre] (truncNarrowPost.replace
  "v6.i256 = and v5 4294967295.i256;" "v6.i256 = or v5 0.i256;")
/- Without the `or`. -/
#guard rejects "window differs" noTypes [truncNarrowPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v6.i256 = and v0 4294967295.i256;
        return v6;
}
"

def boundPre (stmt : String) : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        {stmt}
        v2.i32 = trunc v1 i32;
        v3.i256 = zext v2 i256;
        return v3;
}
"
def boundPost (stmt out : String) : String := s!"
func private %f(v0.i256) -> i256 \{
    block0:
        {stmt}
        {out}
        v9.i256 = or v8 0.i256;
        return v9;
}
"

/- The mask omitted after a `shr`, an `and` with a low mask or a `zext` of an `i1`, each in the block
    of the `trunc`. -/
#guard accepts noTypes [boundPre "v1.i256 = shr 224.i256 v0;"]
  (boundPost "v1.i256 = shr 224.i256 v0;" "v8.i256 = or v1 0.i256;")
#guard accepts noTypes [boundPre "v1.i256 = and v0 4294967295.i256;"]
  (boundPost "v1.i256 = and v0 4294967295.i256;" "v8.i256 = or v1 0.i256;")
#guard accepts noTypes [boundPre "v1.i256 = and 255.i256 v0;"]
  (boundPost "v1.i256 = and 255.i256 v0;" "v8.i256 = or v1 0.i256;")
#guard accepts noTypes [boundPre "v1.i256 = and v0 4294967295.i256;"]
  (boundPost "v1.i256 = and v0 4294967295.i256;" "v8.i256 = and v1 4294967295.i256;")
/- A bound that is too wide: `and` with a 64-bit mask, `shr 192`. -/
#guard rejects "window differs" noTypes [boundPre "v1.i256 = and v0 18446744073709551615.i256;"]
  (boundPost "v1.i256 = and v0 18446744073709551615.i256;" "v8.i256 = or v1 0.i256;")
#guard rejects "window differs" noTypes [boundPre "v1.i256 = shr 192.i256 v0;"]
  (boundPost "v1.i256 = shr 192.i256 v0;" "v8.i256 = or v1 0.i256;")
/- A mask that is not a low mask. -/
#guard rejects "window differs" noTypes [boundPre "v1.i256 = and v0 4294967294.i256;"]
  (boundPost "v1.i256 = and v0 4294967294.i256;" "v8.i256 = or v1 0.i256;")
/- A shift by a variable amount. -/
#guard rejects "window differs" noTypes [boundPre "v1.i256 = shr v0 v0;"]
  (boundPost "v1.i256 = shr v0 v0;" "v8.i256 = or v1 0.i256;")
/- An `or` is no bound. -/
#guard rejects "window differs" noTypes [boundPre "v1.i256 = or v0 255.i256;"]
  (boundPost "v1.i256 = or v0 255.i256;" "v8.i256 = or v1 0.i256;")
/- The narrow `trunc` result used with no mask, whatever the bound. -/
#guard rejects "window differs" noTypes [boundPre "v1.i256 = add v0 1.i256;"]
  (boundPost "v1.i256 = add v0 1.i256;" "v8.i256 = or v1 0.i256;")

/-- A bound in another block does not count. -/
def otherBlockPre : String := "
func private %f(v0.i256) -> i32 {
    block0:
        v1.i256 = shr 224.i256 v0;
        jump block1;

    block1:
        v2.i32 = trunc v1 i32;
        return v2;
}
"
def otherBlockPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = shr 224.i256 v0;
        jump block1;

    block1:
        v8.i256 = and v1 4294967295.i256;
        return v8;
}
"
#guard accepts noTypes [otherBlockPre] otherBlockPost
#guard rejects "window differs" noTypes [otherBlockPre] (otherBlockPost.replace "and v1 4294967295.i256" "or v1 0.i256")

/-- A mask of an immediate: `or` when the immediate fits, `and` when it does not. -/
def immTruncPre (c : String) : String := s!"
func private %f() -> i256 \{
    block0:
        v1.i8 = trunc {c}.i256 i8;
        v2.i256 = zext v1 i256;
        return v2;
}
"
def immTruncPost (out : String) : String := s!"
func private %f() -> i256 \{
    block0:
        {out}
        v9.i256 = or v8 0.i256;
        return v9;
}
"
#guard accepts noTypes [immTruncPre "200"] (immTruncPost "v8.i256 = or 200.i256 0.i256;")
#guard accepts noTypes [immTruncPre "300"] (immTruncPost "v8.i256 = and 300.i256 255.i256;")
#guard rejects "window differs" noTypes [immTruncPre "300"] (immTruncPost "v8.i256 = or 300.i256 0.i256;")

/-- A narrow value to an operation that reads only its word, a call with an immediate, an `evm_*`
    operation, a `br_table`, and a phi. -/
def wordPost : String := "
func private %f(v0.i256, v1.i1) -> i256 {
    block0:
        evm_sstore 0.i256 v1;
        v2.i256 = call %g 5.i256;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i256 = phi (v0 block1) (v2 block2);
        br_table v3 block4 (7.i256 block1) (9.i256 block2);

    block4:
        return v3;
}
"
def wordPrefix : String := "
func private %f(v0.i8, v1.i1) -> i8 {
    block0:
        evm_sstore 0.i256 v1;
        v2.i8 = call %g 5.i8;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i8 = phi (v0 block1) (v2 block2);
        br_table v3 block4 (7.i8 block1) (9.i8 block2);

    block4:
        return v3;
}
"
def gStub : String := "
func private %g(v0.i8) -> i8 {
    block0:
        return v0;
}
"
#guard accepts noTypes [wordPrefix, gStub] wordPost
#guard rejects "statement differs" noTypes [wordPrefix, gStub] (wordPost.replace "call %g 5.i256" "call %g 6.i256")
#guard rejects "terminator differs" noTypes [wordPrefix, gStub] (wordPost.replace "(9.i256 block2)" "(9.i64 block2)")
#guard rejects "terminator differs" noTypes [wordPrefix, gStub] (wordPost.replace "(7.i256 block1)" "(7.i256 block2)")
#guard rejects "phis differ" noTypes [wordPrefix, gStub] (wordPost.replace "phi (v0 block1) (v2 block2)" "phi (v0 block1) (v0 block2)")
#guard rejects "phis differ" noTypes [wordPrefix, gStub] (wordPost.replace "v3.i256 = phi" "v3.i8 = phi")

/-! ## Aggregates that the pass leaves alone -/

def aggPre : String := "
func private %f(v0.i256, v1.*i8) -> i256 {
    block0:
        v2.*@S = alloca @S;
        v3.@S = agg.make @S v0 v0;
        mstore v2 v3 @S;
        v4.@S = mload v2 @S;
        v5.i256 = extract_value v4 1.i256;
        v6.*i8 = gep v1 3.i64;
        return v5;
}
"
def aggPost : String := "
func private %f(v0.i256, v1.*i256) -> i256 {
    block0:
        v2.*@S = alloca @S;
        v3.@S = agg.make @S v0 v0;
        mstore v2 v3 @S;
        v4.@S = mload v2 @S;
        v5.i256 = extract_value v4 1.i256;
        v6.*i256 = gep v1 3.i256;
        return v5;
}
"
#guard accepts ts [aggPre] aggPost
#guard rejects "statement differs" ts [aggPre] (aggPost.replace "gep v1 3.i256" "gep v1 3.i64")

/-! ## What the tier rejects -/

def narrowAddPre : String := "
func private %f(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = add v0 v1;
        return v2;
}
"
def narrowAddPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v5.i256 = add v0 v1;
        v6.i256 = and v5 18446744073709551615.i256;
        return v6;
}
"
-- tier C: narrow arithmetic is the 256-bit operation, then the mask
#guard accepts noTypes [narrowAddPre] narrowAddPost
-- a mask of another width, the operation another, the mask missing, the result id kept as the
-- unmasked word
#guard rejects "window differs" noTypes [narrowAddPre] (narrowAddPost.replace "18446744073709551615" "4294967295")
#guard rejects "window differs" noTypes [narrowAddPre] (narrowAddPost.replace "= add" "= sub")
#guard rejects "window differs" noTypes [narrowAddPre] "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v5.i256 = add v0 v1;
        return v5;
}
"
#guard rejects "window differs" noTypes [narrowAddPre] (narrowAddPost.replace "and v5" "and v0")

def narrowLoadPre : String := "
func private %f(v0.*i64) -> i64 {
    block0:
        v1.i64 = mload v0 i64;
        return v1;
}
"
-- a narrow typed load is an `i256` one of the same cells (it differs only where the input is `ub`,
-- under the rule that a narrow load of the bytes of a pointer is `ub`)
#guard accepts noTypes [narrowLoadPre] "
func private %f(v0.*i256) -> i256 {
    block0:
        v1.i256 = mload v0 i256;
        return v1;
}
"
-- the type left narrow, or the result id replaced
#guard rejects "statement" noTypes [narrowLoadPre] "
func private %f(v0.*i256) -> i256 {
    block0:
        v1.i256 = mload v0 i64;
        return v1;
}
"
#guard rejects "window differs" noTypes [narrowLoadPre] "
func private %f(v0.*i256) -> i256 {
    block0:
        v2.i256 = mload v0 i256;
        return v2;
}
"
-- an `i1` typed load is an `i256` load, then `trunc_nuw` to `i1`
def i1LoadPre : String := "
func private %f(v0.*i1) -> i1 {
    block0:
        v1.i1 = mload v0 i1;
        return v1;
}
"
#guard accepts noTypes [i1LoadPre] "
func private %f(v0.*i1) -> i1 {
    block0:
        v5.i256 = mload v0 i256;
        v6.i1 = trunc_nuw v5 i1;
        return v6;
}
"
-- the `trunc_nuw` missing, or to another type
#guard rejects "window differs" noTypes [i1LoadPre] "
func private %f(v0.*i1) -> i1 {
    block0:
        v5.i256 = mload v0 i256;
        v6.i1 = bitcast v5 i1;
        return v6;
}
"

def truncNuwPre : String := "
func private %f(v0.i256) -> i64 {
    block0:
        v1.i64 = trunc_nuw v0 i64;
        return v1;
}
"
-- `trunc_nuw` of a word to a narrow integer drops the check: `or x 0` (the input is `ub` where a bit is
-- lost, and where `x` is a pointer)
#guard accepts noTypes [truncNuwPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v5.i256 = or v0 0.i256;
        return v5;
}
"
-- a mask where the check was, the result id kept, the instruction left narrow
#guard rejects "window differs" noTypes [truncNuwPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v5.i256 = and v0 18446744073709551615.i256;
        return v5;
}
"
#guard rejects "new id" noTypes [truncNuwPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = or v0 0.i256;
        return v1;
}
"
-- to `i1` it stays, on a word
#guard accepts noTypes ["
func private %f(v0.i256) -> i1 {
    block0:
        v1.i1 = trunc_nuw v0 i1;
        return v1;
}
"] "
func private %f(v0.i256) -> i1 {
    block0:
        v1.i1 = trunc_nuw v0 i1;
        return v1;
}
"
-- of a narrow operand it is outside the tier
#guard rejects "trunc_nuw" noTypes ["
func private %f(v0.i64) -> i8 {
    block0:
        v1.i8 = trunc_nuw v0 i8;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v5.i256 = or v0 0.i256;
        return v5;
}
"

-- narrow `sar`: the sign extension shifted, then masked
def sarPre : String := "
func private %f(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = sar v0 v1;
        return v2;
}
"
def sarPost : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v3.i256 = shl 192.i256 v1;
        v4.i256 = sar 192.i256 v3;
        v5.i256 = sar v0 v4;
        v6.i256 = and v5 18446744073709551615.i256;
        return v6;
}
"
#guard accepts noTypes [sarPre] sarPost
#guard rejects "window differs" noTypes [sarPre] (sarPost.replace "sar 192.i256 v3" "shr 192.i256 v3")
#guard rejects "window differs" noTypes [sarPre] (sarPost.replace "sar v0 v4" "sar v4 v0")
#guard rejects "window differs" noTypes [sarPre] (sarPost.replace "shl 192" "shl 191")

-- `bswap`: a halving step per half, five statements each
def bswap16Pre : String := "
func private %f(v0.i16) -> i16 {
    block0:
        v1.i16 = bswap v0;
        return v1;
}
"
def bswap16Post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = shr 8.i256 v0;
        v3.i256 = and v2 255.i256;
        v4.i256 = and v0 255.i256;
        v5.i256 = shl 8.i256 v4;
        v6.i256 = or v3 v5;
        return v6;
}
"
def bswap64Pre : String := "
func private %f(v0.i64) -> i64 {
    block0:
        v1.i64 = bswap v0;
        return v1;
}
"
def bswap64Post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = shr 32.i256 v0;
        v3.i256 = and v2 4294967295.i256;
        v4.i256 = and v0 4294967295.i256;
        v5.i256 = shl 32.i256 v4;
        v6.i256 = or v3 v5;
        v7.i256 = shr 16.i256 v6;
        v8.i256 = and v7 281470681808895.i256;
        v9.i256 = and v6 281470681808895.i256;
        v10.i256 = shl 16.i256 v9;
        v11.i256 = or v8 v10;
        v12.i256 = shr 8.i256 v11;
        v13.i256 = and v12 71777214294589695.i256;
        v14.i256 = and v11 71777214294589695.i256;
        v15.i256 = shl 8.i256 v14;
        v16.i256 = or v13 v15;
        return v16;
}
"
#guard accepts noTypes [bswap16Pre] bswap16Post
#guard accepts noTypes [bswap64Pre] bswap64Post
#guard rejects "window differs" noTypes [bswap16Pre] (bswap16Post.replace "255.i256" "256.i256")
#guard rejects "window differs" noTypes [bswap16Pre] (bswap16Post.replace "shl 8.i256" "shr 8.i256")
#guard rejects "window differs" noTypes [bswap64Pre] (bswap64Post.replace "shr 16.i256" "shr 8.i256")
#guard rejects "window differs" noTypes [bswap64Pre] (bswap64Post.replace "or v13 v15" "or v15 v13")

-- narrow signed comparisons: both operands sign-extended, then `slt`/`sgt`; `sge`/`sle` add `is_zero`
def scmpSltPre : String := "
func private %f(v0.i64, v1.i64) -> i1 {
    block0:
        v2.i1 = slt v0 v1;
        return v2;
}
"
def scmpSltPost : String := "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v3.i256 = shl 192.i256 v0;
        v4.i256 = sar 192.i256 v3;
        v5.i256 = shl 192.i256 v1;
        v6.i256 = sar 192.i256 v5;
        v7.i1 = slt v4 v6;
        return v7;
}
"
def scmpSgtPre : String := "
func private %f(v0.i64, v1.i64) -> i1 {
    block0:
        v2.i1 = sgt v0 v1;
        return v2;
}
"
def scmpSgtPost : String := "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v3.i256 = shl 192.i256 v0;
        v4.i256 = sar 192.i256 v3;
        v5.i256 = shl 192.i256 v1;
        v6.i256 = sar 192.i256 v5;
        v7.i1 = sgt v4 v6;
        return v7;
}
"
def scmpSgePre : String := "
func private %f(v0.i32, v1.i32) -> i1 {
    block0:
        v2.i1 = sge v0 v1;
        return v2;
}
"
def scmpSgePost : String := "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v3.i256 = shl 224.i256 v0;
        v4.i256 = sar 224.i256 v3;
        v5.i256 = shl 224.i256 v1;
        v6.i256 = sar 224.i256 v5;
        v7.i1 = slt v4 v6;
        v8.i1 = is_zero v7;
        return v8;
}
"
def scmpSlePre : String := "
func private %f(v0.i32, v1.i32) -> i1 {
    block0:
        v2.i1 = sle v0 v1;
        return v2;
}
"
def scmpSlePost : String := "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v3.i256 = shl 224.i256 v0;
        v4.i256 = sar 224.i256 v3;
        v5.i256 = shl 224.i256 v1;
        v6.i256 = sar 224.i256 v5;
        v7.i1 = sgt v4 v6;
        v8.i1 = is_zero v7;
        return v8;
}
"
#guard accepts noTypes [scmpSltPre] scmpSltPost
#guard accepts noTypes [scmpSgtPre] scmpSgtPost
#guard accepts noTypes [scmpSgePre] scmpSgePost
#guard accepts noTypes [scmpSlePre] scmpSlePost
#guard rejects "window differs" noTypes [scmpSltPre] (scmpSltPost.replace "slt v4 v6" "slt v6 v4")
#guard rejects "window differs" noTypes [scmpSltPre] (scmpSltPost.replace "slt v4 v6" "lt v4 v6")
#guard rejects "window differs" noTypes [scmpSltPre] (scmpSltPost.replace "sar 192.i256 v5" "shr 192.i256 v5")
#guard rejects "window differs" noTypes [scmpSgePre] (scmpSgePost.replace "slt v4 v6" "sgt v4 v6")
#guard rejects "window differs" noTypes [scmpSlePre] (scmpSlePost.replace "is_zero v7" "is_zero v4")

-- `evm_mstore8` of a narrow value and narrow `evm_umod` are in place, widened
#guard accepts noTypes ["
func private %f(v0.i256, v1.i8) {
    block0:
        evm_mstore8 v0 v1;
        evm_stop;
}
"] "
func private %f(v0.i256, v1.i256) {
    block0:
        evm_mstore8 v0 v1;
        evm_stop;
}
"
#guard accepts noTypes ["
func private %f(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = evm_umod v0 v1;
        return v2;
}
"] "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_umod v0 v1;
        return v2;
}
"

-- `mstore` at `i1` stores the word the `i1` widens to
def storeBPre : String := "
func private %f(v0.*i1, v1.i1) {
    block0:
        mstore v0 v1 i1;
        mstore v0 1.i1 i1;
        evm_stop;
}
"
def storeBPost : String := "
func private %f(v0.*i1, v1.i1) {
    block0:
        v5.i256 = bitcast v1 i256;
        mstore v0 v5 i256;
        v6.i256 = bitcast 1.i1 i256;
        mstore v0 v6 i256;
        evm_stop;
}
"
#guard accepts noTypes [storeBPre] storeBPost
#guard rejects "window differs" noTypes [storeBPre] (storeBPost.replace "mstore v0 v5 i256" "mstore v0 v5 i1")
#guard rejects "window differs" noTypes [storeBPre] (storeBPost.replace "bitcast v1 i256" "zext v1 i256")

def ctzPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = ctz v0;
        return v1;
}
"
def ctzPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.i256 = not v0;
        v5.i256 = sub v0 1.i256;
        v6.i256 = and v5 v3;
        v7.i256 = clz v6;
        v9.i256 = sub 256.i256 v7;
        return v9;
}
"
#guard accepts noTypes [ctzPre] ctzPost
#guard rejects "window differs" noTypes [ctzPre] (ctzPost.replace "and v5 v3" "and v3 v5")
#guard rejects "window differs" noTypes [ctzPre] (ctzPost.replace "sub v0 1.i256" "add v0 1.i256")
#guard rejects "window differs" noTypes [ctzPre] (ctzPost.replace "sub 256.i256 v7" "sub 255.i256 v7")

-- narrow `ctz`: the complement within the width is `xor` with the mask
def ctzNPre : String := "
func private %f(v0.i64) -> i64 {
    block0:
        v1.i64 = ctz v0;
        return v1;
}
"
def ctzNPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = xor v0 18446744073709551615.i256;
        v3.i256 = sub v0 1.i256;
        v4.i256 = and v3 v2;
        v5.i256 = clz v4;
        v6.i256 = sub 256.i256 v5;
        return v6;
}
"
#guard accepts noTypes [ctzNPre] ctzNPost
#guard rejects "window differs" noTypes [ctzNPre] (ctzNPost.replace "18446744073709551615" "4294967295")
#guard rejects "window differs" noTypes [ctzNPre] (ctzNPost.replace "xor v0" "xor v3")

-- an unchanged full-width `clz` is in place (the pass leaves it; H traps on both sides before Osaka)
def clzPre : String := "
func private %f(v0.i256) -> i64 {
    block0:
        v1.i256 = clz v0;
        v2.i64 = trunc v1 i64;
        return v2;
}
"
#guard accepts noTypes [clzPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = clz v0;
        v4.i256 = and v1 18446744073709551615.i256;
        return v4;
}
"
#guard rejects "clz of a narrow" noTypes ["
func private %f(v0.i64) -> i64 {
    block0:
        v1.i64 = clz v0;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = clz v0;
        return v1;
}
"
-- before Osaka H traps at `clz` and `ctz` of every width, but the pass lowers them at `i1` to `is_zero`
-- (no trap): that shape is not a refinement, and the checker refuses `clz` and `ctz` at `i1`
#guard rejects "clz of a narrow" noTypes ["
func private %f(v0.i1) -> i1 {
    block0:
        v1.i1 = clz v0;
        return v1;
}
"] "
func private %f(v0.i1) -> i1 {
    block0:
        v1.i1 = is_zero v0;
        return v1;
}
"
#guard rejects "ctz" noTypes ["
func private %f(v0.i1) -> i1 {
    block0:
        v1.i1 = ctz v0;
        return v1;
}
"] "
func private %f(v0.i1) -> i1 {
    block0:
        v1.i1 = is_zero v0;
        return v1;
}
"

def selectPre : String := "
func private %f(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        v3.i256 = select v0 v1 v2;
        return v3;
}
"
#guard rejects "select" noTypes [selectPre] selectPre

def codeLoadPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = evm_code_load v0;
        return v2;
}
"
-- left alone, the `evm_code_load` keeps the id of a result the input has: the pass renames it
#guard rejects "new id" noTypes [codeLoadPre] codeLoadPre

/-! ## `evm_code_load`: `alloca`, `evm_code_copy`, `mload` (corpus v18, `-O0`) -/

def codeLoadPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*i256 = alloca i256;
        evm_code_copy v3 v0 32.i256;
        v5.i256 = mload v3 i256;
        return v5;
}
"
#guard accepts noTypes [codeLoadPre] codeLoadPost
-- an immediate offset, the result used afterwards
#guard accepts noTypes ["
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = evm_code_load 64.i256;
        v3.i256 = add v2 v0;
        return v3;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v4.*i256 = alloca i256;
        evm_code_copy v4 64.i256 32.i256;
        v5.i256 = mload v4 i256;
        v3.i256 = add v5 v0;
        return v3;
}
"
-- two loads, in two blocks
#guard accepts noTypes ["
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = evm_code_load v0;
        jump block1;

    block1:
        v3.i256 = evm_code_load v2;
        v4.i256 = add v3 v2;
        return v4;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v5.*i256 = alloca i256;
        evm_code_copy v5 v0 32.i256;
        v6.i256 = mload v5 i256;
        jump block1;

    block1:
        v7.*i256 = alloca i256;
        evm_code_copy v7 v6 32.i256;
        v8.i256 = mload v7 i256;
        v4.i256 = add v8 v6;
        return v4;
}
"
-- the scratch pointer is used after the window: hop 1 sees a statement the input lacks, and the third
-- hop alone refuses a scratch id that the input names
#guard rejects "statements differ" noTypes [codeLoadPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*i256 = alloca i256;
        evm_code_copy v3 v0 32.i256;
        v5.i256 = mload v3 i256;
        mstore v3 v5 i256;
        return v5;
}
"
def scratchIn : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 v0;
        v2.i256 = evm_code_load v0;
        v4.i256 = add v1 v2;
        return v4;
}
"
def scratchOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 v0;
        v1.*i256 = alloca i256;
        evm_code_copy v1 v0 32.i256;
        v2.i256 = mload v1 i256;
        v4.i256 = add v1 v2;
        return v4;
}
"
#guard (CodeLoad.whyFunc (outOf noTypes scratchIn) (outOf noTypes scratchOut)).any (has · "scratch id")
#guard (CodeLoad.whyFunc (outOf noTypes scratchIn) (outOf noTypes (scratchOut.replace "v1.*i256 = alloca" "v7.*i256 = alloca"
  |>.replace "copy v1 v0" "copy v7 v0" |>.replace "mload v1" "mload v7" |>.replace "add v1 v2" "add v1 v2"))).isNone
-- the copy reads another offset, copies another length, or the load another type
#guard rejects "differs" noTypes [codeLoadPre] (codeLoadPost.replace "evm_code_copy v3 v0 32.i256" "evm_code_copy v3 5.i256 32.i256")
#guard rejects "differs" noTypes [codeLoadPre] (codeLoadPost.replace "evm_code_copy v3 v0 32.i256" "evm_code_copy v3 v0 31.i256")
#guard rejects "differs" noTypes [codeLoadPre] (codeLoadPost.replace "alloca i256" "alloca i128")
-- the load reads another block than the copy wrote
#guard rejects "differs" noTypes [codeLoadPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v3.*i256 = alloca i256;
        v4.*i256 = alloca i256;
        evm_code_copy v3 v0 32.i256;
        v5.i256 = mload v4 i256;
        return v5;
}
"
-- an offset that is not below `2^256`, and a declaration of more than 256 bits, which the reader does
-- not parse: the check refuses them
#guard !CodeLoad.immOk (.imm 256 (2 ^ 256))
#guard CodeLoad.immOk (.imm 256 (2 ^ 256 - 1))
#guard (CodeLoad.bodyOk [CodeLoad.cl 1 (.imm 256 (2 ^ 256))]
    (CodeLoad.win 9 (.imm 256 (2 ^ 256)) 1)).toOption.isNone
#guard (CodeLoad.bodyOk [CodeLoad.cl 1 (.imm 256 5)] (CodeLoad.win 9 (.imm 256 5) 1)).toOption == some [9]
#guard !CodeLoad.declsWB ⟨"f", [(0, .int 257)], [], []⟩
#guard CodeLoad.declsWB ⟨"f", [(0, .int 256), (1, .ptr (.int 8))], [], []⟩


/-! ## Tier C: narrow operations, `sext`, narrow overflow operations -/

def sextPre : String := "
func private %f(v0.i8) -> i256 {
    block0:
        v1.i256 = sext v0 i256;
        return v1;
}
"
def sextPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v4.i256 = shl 248.i256 v0;
        v5.i256 = sar 248.i256 v4;
        return v5;
}
"
#guard accepts noTypes [sextPre] sextPost
#guard rejects "window differs" noTypes [sextPre] (sextPost.replace "248.i256 v0" "240.i256 v0")
#guard rejects "window differs" noTypes [sextPre] (sextPost.replace "sar 248" "shr 248")

-- a `sext` to a narrow type masks the result
#guard accepts noTypes ["
func private %f(v0.i8) -> i32 {
    block0:
        v1.i32 = sext v0 i32;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v4.i256 = shl 248.i256 v0;
        v5.i256 = sar 248.i256 v4;
        v6.i256 = and v5 4294967295.i256;
        return v6;
}
"
#guard rejects "window differs" noTypes ["
func private %f(v0.i8) -> i32 {
    block0:
        v1.i32 = sext v0 i32;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v4.i256 = shl 248.i256 v0;
        v5.i256 = sar 248.i256 v4;
        return v5;
}
"
-- a `sext` from an `i1` or a `sext` of a value that is not narrower is outside the tier
#guard rejects "sext" noTypes ["
func private %f(v0.i1) -> i256 {
    block0:
        v1.i256 = sext v0 i256;
        return v1;
}
"] "
func private %f(v0.i1) -> i256 {
    block0:
        v1.i256 = sext v0 i256;
        return v1;
}
"

-- narrow bitwise operations, `shr`, unsigned comparisons and `is_zero` stay in place, widened
#guard accepts noTypes ["
func private %f(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = and v0 v1;
        v3.i64 = or v2 v1;
        v4.i64 = xor v3 v0;
        v5.i64 = shr v0 v4;
        return v5;
}
"] "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = and v0 v1;
        v3.i256 = or v2 v1;
        v4.i256 = xor v3 v0;
        v5.i256 = shr v0 v4;
        return v5;
}
"
#guard accepts noTypes ["
func private %f(v0.i32, v1.i32) -> i1 {
    block0:
        v2.i1 = lt v0 v1;
        v3.i1 = is_zero v0;
        v4.i1 = or v2 v3;
        return v4;
}
"] "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v2.i1 = lt v0 v1;
        v3.i1 = is_zero v0;
        v4.i1 = or v2 v3;
        return v4;
}
"
-- a signed comparison of narrow operands needs the sign extensions, not the same compare on the widened words
#guard rejects "window differs" noTypes ["
func private %f(v0.i32, v1.i32) -> i1 {
    block0:
        v2.i1 = slt v0 v1;
        return v2;
}
"] "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v2.i1 = slt v0 v1;
        return v2;
}
"
-- the operands' types must be the same width
#guard rejects "comparison" noTypes ["
func private %f(v0.i32, v1.i64) -> i1 {
    block0:
        v2.i1 = lt v0 v1;
        return v2;
}
"] "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v2.i1 = lt v0 v1;
        return v2;
}
"

-- `not` of a narrow value is `xor` with the mask
#guard accepts noTypes ["
func private %f(v0.i8) -> i8 {
    block0:
        v1.i8 = not v0;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v3.i256 = xor v0 255.i256;
        return v3;
}
"
#guard rejects "window differs" noTypes ["
func private %f(v0.i8) -> i8 {
    block0:
        v1.i8 = not v0;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v3.i256 = not v0;
        return v3;
}
"

-- a narrow `mstore` stores the widened value at `i256`
#guard accepts noTypes ["
func private %f(v0.*i64, v1.i64) {
    block0:
        mstore v0 v1 i64;
        evm_stop;
}
"] "
func private %f(v0.*i256, v1.i256) {
    block0:
        mstore v0 v1 i256;
        evm_stop;
}
"

-- narrow `uaddo`, `usubo`, `umulo`
def ovfNPre (op : String) : String := "
func private %f(v0.i64, v1.i64) -> i64 {
    block0:
        (v2.i64, v3.i1) = OP v0 v1;
        br v3 block1 block2;

    block1:
        evm_stop;

    block2:
        return v2;
}
".replace "OP" op
def ovfNPost (op flag : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = OP v0 v1;
        v5.i256 = and v4 18446744073709551615.i256;
        v6.i1 = FLAG;
        br v6 block1 block2;

    block1:
        evm_stop;

    block2:
        return v5;
}
".replace "OP" op |>.replace "FLAG" flag
#guard accepts noTypes [ovfNPre "uaddo"] (ovfNPost "add" "ne v4 v5")
#guard accepts noTypes [ovfNPre "usubo"] (ovfNPost "sub" "lt v0 v1")
#guard accepts noTypes [ovfNPre "umulo"] (ovfNPost "mul" "ne v4 v5")
#guard rejects "window differs" noTypes [ovfNPre "uaddo"] (ovfNPost "add" "lt v4 v0")
#guard rejects "window differs" noTypes [ovfNPre "uaddo"] (ovfNPost "add" "ne v5 v4")
#guard rejects "window differs" noTypes [ovfNPre "usubo"] (ovfNPost "sub" "lt v1 v0")
#guard rejects "window differs" noTypes [ovfNPre "umulo"] (ovfNPost "add" "ne v4 v5")
-- `evm_udivo`: the quotient and `b = 0`
def udivoPre (ty : String) (b : String) : String := "
func private %f(v0.TY, v1.TY) -> TY {
    block0:
        (v2.TY, v3.i1) = evm_udivo v0 B;
        br v3 block1 block2;

    block1:
        evm_stop;

    block2:
        return v2;
}
".replace "TY" ty |>.replace "B" b
def udivoPost (ty b flag : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = evm_udiv v0 B;
        v5.i1 = FLAG;
        br v5 block1 block2;

    block1:
        evm_stop;

    block2:
        return v4;
}
".replace "B" b |>.replace "FLAG" flag
#guard accepts noTypes [udivoPre "i256" "v1"] (udivoPost "i256" "v1" "eq v1 0.i256")
#guard accepts noTypes [udivoPre "i64" "v1"] (udivoPost "i64" "v1" "eq v1 0.i256")
#guard accepts noTypes [udivoPre "i64" "8.i64"] (udivoPost "i64" "8.i256" "eq 8.i256 0.i256")
#guard rejects "window differs" noTypes [udivoPre "i256" "v1"] (udivoPost "i256" "v1" "eq v0 0.i256")
#guard rejects "window differs" noTypes [udivoPre "i256" "v1"] (udivoPost "i256" "v1" "ne v1 0.i256")
#guard rejects "window differs" noTypes [udivoPre "i64" "v1"] (udivoPost "i64" "v1" "eq v1 0.i64")
-- `evm_sdivo` is outside the tier
#guard rejects "evm_sdivo" noTypes [(udivoPre "i256" "v1").replace "evm_udivo" "evm_sdivo"]
  (udivoPost "i256" "v1" "eq v1 0.i256")
-- the signed overflow operation's window is not the unsigned one
#guard rejects "window differs" noTypes [ovfNPre "saddo"] (ovfNPost "add" "ne v4 v5")

-- `umulo` with only its product kept, and the flag's window missing
#guard rejects "window differs" noTypes ["
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = umulo v0 v1;
        return v2;
}
"] "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v5.i256 = mul v0 v1;
        return v5;
}
"

/-! ## The input must be well typed: it is stuck in H otherwise, and the widened output is not -/

/- A comparison of an `i8` with an `i16`. -/
#guard rejects "comparison" noTypes ["
func private %f(v0.i8, v1.i16) -> i1 {
    block0:
        v2.i1 = eq v0 v1;
        return v2;
}
"] "
func private %f(v0.i256, v1.i256) -> i1 {
    block0:
        v2.i1 = eq v0 v1;
        return v2;
}
"

/- An `i64` argument to an `i8` parameter. -/
#guard rejects "call's arguments" noTypes ["
func private %f(v0.i64) -> i8 {
    block0:
        v1.i8 = call %g v0;
        return v1;
}
", gStub] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = call %g v0;
        return v1;
}
"

/- A result of the wrong width at a call. -/
#guard rejects "call's arguments" noTypes ["
func private %f(v0.i8) -> i64 {
    block0:
        v1.i64 = call %g v0;
        return v1;
}
", gStub] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = call %g v0;
        return v1;
}
"

/- An `mstore` of an `i64` at `i256`. -/
#guard rejects "mstore" noTypes ["
func private %f(v0.*i256, v1.i64) {
    block0:
        mstore v0 v1 i256;
        evm_stop;
}
"] "
func private %f(v0.*i256, v1.i256) {
    block0:
        mstore v0 v1 i256;
        evm_stop;
}
"

/- A phi of an operand of another width. -/
#guard rejects "phi operand" noTypes ["
func private %f(v0.i1, v1.i8, v2.i16) -> i8 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i8 = phi (v1 block1) (v2 block2);
        return v3;
}
"] "
func private %f(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i256 = phi (v1 block1) (v2 block2);
        return v3;
}
"

/- A return of the wrong width. -/
#guard rejects "returned values" noTypes ["
func private %f(v0.i64) -> i8 {
    block0:
        return v0;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}
"

/- A use before its definition. -/
#guard rejects "strict SSA" noTypes ["
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v2 v0;
        v2.i256 = add v0 v0;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v2 v0;
        v2.i256 = add v0 v0;
        return v1;
}
"

/-! ## Sections -/

def secOf (types : List String) (text : String) : HSection :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => ⟨m, "main", []⟩
  | .error e => panic! e

def mainPre : String := "
func private %main() {
    block0:
        v0.i64 = call %g 7.i64;
        v1.i256 = zext v0 i256;
        evm_sstore 0.i256 v1;
        evm_stop;
}

func private %g(v0.i64) -> i64 {
    block0:
        return v0;
}
"
def mainPost : String := "
func private %main() {
    block0:
        v0.i256 = call %g 7.i256;
        v4.i256 = or v0 0.i256;
        evm_sstore 0.i256 v4;
        evm_stop;
}

func private %g(v0.i256) -> i256 {
    block0:
        return v0;
}
"
#guard secWhy (secOf noTypes mainPre) (secOf noTypes mainPost) == none
#guard (secWhy (secOf noTypes mainPre) (secOf noTypes (mainPost.replace "call %g 7.i256" "call %g 8.i256"))).any
  (·.2 == "a statement differs")
/- A function the input does not have. -/
#guard (secWhy (secOf noTypes mainPre) (secOf noTypes (mainPost ++ "
func private %extra() {
    block0:
        evm_stop;
}
"))).any (·.2 == "a function the input does not have")
/- A struct table that no function of the section reaches is left as it was, or widened. -/
#guard (secWhy (secOf ["type @S = {i1};"] mainPre) (secOf ["type @S = {i256};"] mainPost)).isNone
#guard (secWhy (secOf ["type @S = {i1};"] mainPre) (secOf ["type @S = {i1};"] mainPost)).isNone
#guard check ⟨secOf noTypes mainPre, secOf noTypes mainPre⟩ ⟨secOf noTypes mainPost, secOf noTypes mainPost⟩

/-! ## `uaddo` on a pointer

H's `uaddo` and `usubo` give what `add` and `sub` give as their first result, so a pointer operand
gives a pointer (`ptrBin`) in the input as in the output, and the window is a refinement. -/

def ptrPre : String := "
func private %f() {
    block0:
        v0.*i256 = evm_malloc 64.i256;
        v1.*i256 = evm_malloc 64.i256;
        (v2.i256, v3.i1) = uaddo v1 0.i256;
        v4.i256 = add v0 v2;
        v5.i256 = mload v4 i256;
        evm_stop;
}
"
def ptrPost : String := "
func private %f() {
    block0:
        v0.*i256 = evm_malloc 64.i256;
        v1.*i256 = evm_malloc 64.i256;
        v7.i256 = add v1 0.i256;
        v8.i1 = lt v7 v1;
        v4.i256 = add v0 v7;
        v5.i256 = mload v4 i256;
        evm_stop;
}
"
#guard accepts noTypes [ptrPre] ptrPost

/-- Two blocks of 64 bytes, at the address words 1000 and 8. -/
def twoBlocks : H.State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    blocks := #[⟨64, Array.replicate 64 (.byte 0), 1000, .malloc⟩,
      ⟨64, Array.replicate 64 (.byte 0), 8, .malloc⟩] }

/-- `v4 = add v0 v2; mload v4 i256`: how it ends. -/
def addLoad (v0 v2 : H.Val) : String :=
  let ctx : H.Ctx := ⟨fun _ => none, ([] : List (String × List Ty)), []⟩
  let env : H.HEnv := (({} : H.HEnv).insert 0 v0).insert 2 v2
  match stepInst ctx default env twoBlocks (.base (.bin .add (.var 0) (.var 2))) with
  | .ok [v4] st =>
    match stepInst ctx default (env.insert 4 v4) st (.base (.mload (.var 4) (.int 256))) with
    | .ok .. => "ok"
    | .ub => "ub"
    | _ => "other"
  | _ => "stuck"

/-- The sum `uaddo`/`add` gives of the pointer `v1` and 0. -/
def sumOf (i : HInst) : Option H.Val :=
  let ctx : H.Ctx := ⟨fun _ => none, ([] : List (String × List Ty)), []⟩
  match stepInst ctx default ((({} : H.HEnv).insert 1 (H.Val.ptr 1 0))) twoBlocks i with
  | .ok (v :: _) _ => some v
  | _ => none

-- the sums: a pointer in the input and in the output
#guard sumOf (.base (.ovf .uaddo (.var 1) (.imm 256 0))) == some (H.Val.ptr 1 0)
#guard sumOf (.base (.bin .add (.var 1) (.imm 256 0))) == some (H.Val.ptr 1 0)
-- a pointer and an integer give a pointer into the block: the load is defined
#guard addLoad (H.Val.ptr 0 0) (H.Val.int 256 8) == "ok"
-- a pointer and the pointer sum give an integer outside the blocks: the load is `ub`, in the input as
-- in the output
#guard addLoad (H.Val.ptr 0 0) (H.Val.ptr 1 0) == "ub"

-- an overflow operation that reads its own result is not a window (the second statement would read
-- the first's value), one that does not is
#guard (classify noStructs [(1, .int 256), (3, .int 256), (4, .int 1)]
  ⟨[(3, .int 256), (4, .int 1)], .base (.ovf .uaddo (.var 3) (.var 1))⟩).toOption.isNone
#guard (classify noStructs [(1, .int 256), (3, .int 256), (4, .int 1)]
  ⟨[(3, .int 256), (4, .int 1)], .base (.ovf .uaddo (.var 1) (.var 1))⟩).toOption.isSome

/-! ## `umulo` of a small operand by a power of two: the flag folded to `0.i1` (corpus v18, `-O0`) -/

-- an immediate below `2^(256 - k)`: the code-backed contracts' `init`
def foldImmPre : String := "
func private %f() {
    block0:
        (v1.i256, v2.i1) = umulo 0.i256 32.i256;
        br v2 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"
def foldImmPost : String := "
func private %f() {
    block0:
        v5.i256 = shl 5.i256 0.i256;
        br 0.i1 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"
#guard accepts noTypes [foldImmPre] foldImmPost
-- the flag branch kept as it is, the product as the pass would write it without the fold
#guard rejects "differs" noTypes [foldImmPre] (foldImmPost.replace "br 0.i1 block1" "br 1.i1 block1")
-- an immediate that is not below `2^(256 - k)` is not folded: the flag is not `0`
#guard rejects "differs" noTypes [foldImmPre.replace "umulo 0.i256 32.i256" "umulo 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256 32.i256"] foldImmPost
-- a branch on another constant than the flag's
#guard rejects "differs" noTypes [foldImmPre] (foldImmPost.replace "shl 5.i256 0.i256" "shl 6.i256 0.i256")

-- an operand known below `2^64` by its `zext`: `Lanes`, `Packed`, `C`
def foldZextPre : String := "
func private %f(v0.i64) {
    block0:
        v1.i256 = zext v0 i256;
        (v2.i256, v3.i1) = umulo v1 65536.i256;
        br v3 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"
def foldZextPost : String := "
func private %f(v0.i256) {
    block0:
        v5.i256 = or v0 0.i256;
        v6.i256 = shl 16.i256 v5;
        br 0.i1 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"
#guard accepts noTypes [foldZextPre] foldZextPost
-- the operand is an unbounded word (a load): the pass keeps the check, and the folded flag would be wrong
#guard rejects "differs" noTypes ["
func private %f() {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        (v2.i256, v3.i1) = umulo v1 65536.i256;
        br v3 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"] "
func private %f() {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v6.i256 = shl 16.i256 v1;
        br 0.i1 block1 block2;

    block1:
        evm_revert 0.i256 0.i256;

    block2:
        evm_stop;
}
"

/-! ## `umulo` at 256 bits (corpus v18, `-O0`: the pass's two windows) -/

def mulPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = umulo v0 100.i256;
        v3.i256 = zext v2 i256;
        v4.i256 = add v1 v3;
        return v4;
}
"
-- `mul`, `ne rhs 0`, `evm_udiv`, `ne`, `and`: the product's flag from a division
def mulPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v11.i256 = mul v0 100.i256;
        v13.i1 = ne 100.i256 0.i256;
        v14.i256 = evm_udiv v11 100.i256;
        v15.i1 = ne v14 v0;
        v16.i1 = and v13 v15;
        v17.i256 = bitcast v16 i256;
        v4.i256 = add v11 v17;
        return v4;
}
"
#guard accepts noTypes [mulPre] mulPost
-- the division by the left operand, the flag from `eq`, a dropped `ne b 0`
#guard rejects "differs" noTypes [mulPre] (mulPost.replace "evm_udiv v11 100.i256" "evm_udiv v11 v0")
#guard rejects "differs" noTypes [mulPre] (mulPost.replace "ne v14 v0" "eq v14 v0")
#guard rejects "differs" noTypes [mulPre] (mulPost.replace "v16.i1 = and v13 v15" "v16.i1 = and v15 v15")

def mulVarPre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = umulo v0 v1;
        v4.i256 = zext v3 i256;
        v5.i256 = add v2 v4;
        return v5;
}
"
#guard accepts noTypes [mulVarPre] "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v12.i256 = mul v0 v1;
        v13.i1 = ne v1 0.i256;
        v14.i256 = evm_udiv v12 v1;
        v15.i1 = ne v14 v0;
        v16.i1 = and v13 v15;
        v17.i256 = bitcast v16 i256;
        v5.i256 = add v12 v17;
        return v5;
}
"

def mulpPre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = umulo v0 8.i256;
        v3.i256 = zext v2 i256;
        v4.i256 = add v1 v3;
        return v4;
}
"
-- `shl k x`, `shr (256 - k) x`, `ne _ 0`: the constant a power of two
def mulpPost : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v11.i256 = shl 3.i256 v0;
        v12.i256 = shr 253.i256 v0;
        v13.i1 = ne v12 0.i256;
        v17.i256 = bitcast v13 i256;
        v4.i256 = add v11 v17;
        return v4;
}
"
#guard accepts noTypes [mulpPre] mulpPost
-- the constant on the left: the same window
#guard accepts noTypes [mulpPre.replace "umulo v0 8.i256" "umulo 8.i256 v0"] mulpPost
-- the shifts by the wrong amounts, the general window where the pass writes the power of two's
#guard rejects "differs" noTypes [mulpPre] (mulpPost.replace "shl 3.i256 v0" "shl 4.i256 v0")
#guard rejects "differs" noTypes [mulpPre] (mulpPost.replace "shr 253.i256 v0" "shr 252.i256 v0")
#guard rejects "differs" noTypes [mulpPre] mulPost
-- a flag the pass folds to the constant `0` is not read yet (it needs the input's dominance)
#guard rejects "differs" noTypes [mulpPre] "
func private %f(v0.i256) -> i256 {
    block0:
        v11.i256 = shl 3.i256 v0;
        v17.i256 = bitcast 0.i1 i256;
        v4.i256 = add v11 v17;
        return v4;
}
"
-- an overflow operation that reads its own result, and `smulo`
#guard rejects "overflow operation" noTypes ["
func private %f(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = smulo v0 v0;
        return v1;
}
"] "
func private %f(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = smulo v0 v0;
        return v1;
}
"

/-! ## Signed overflow and `evm_sdivo` (corpus v18, `-O0`) -/

-- `negate` of `storage_packing/Edges`: `ssubo 0 x` at `i8`
def negPre : String := "
func private %negate(noalias v0.*i8) {
    block0:
        jump block1;

    block1:
        v2.i8 = mload v0 i8;
        (v4.i8, v5.i1) = ssubo 0.i8 v2;
        br v5 block2 block3;

    block2:
        evm_revert_word 1313373041.i32 17.i256;

    block3:
        mstore v0 v4 i8;
        return;
}
"
def negPost : String := "
func private %negate(noalias v0.*i256) {
    block0:
        jump block1;

    block1:
        v2.i256 = mload v0 i256;
        v10.i256 = shl 248.i256 0.i256;
        v11.i256 = sar 248.i256 v10;
        v12.i256 = shl 248.i256 v2;
        v13.i256 = sar 248.i256 v12;
        v14.i256 = sub v11 v13;
        v16.i256 = and v14 255.i256;
        v17.i256 = shl 248.i256 v16;
        v18.i256 = sar 248.i256 v17;
        v19.i1 = ne v18 v14;
        br v19 block2 block3;

    block2:
        evm_revert_word 1313373041.i256 17.i256;

    block3:
        mstore v0 v16 i256;
        return;
}
"
#guard accepts noTypes [negPre] negPost
-- `saddo` is the same window with `add`
#guard accepts noTypes [negPre.replace "ssubo" "saddo"] (negPost.replace "sub v11 v13" "add v11 v13")
-- the wrong operation, the flag against the raw sum, the mask, the second extension, the first operand
#guard rejects "window differs" noTypes [negPre] (negPost.replace "sub v11 v13" "add v11 v13")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "ne v18 v14" "eq v18 v14")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "ne v18 v14" "ne v18 v16")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "and v14 255.i256" "and v14 127.i256")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "v18.i256 = sar 248.i256 v17" "v18.i256 = shr 248.i256 v17")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "v11.i256 = sar 248.i256 v10" "v11.i256 = shr 248.i256 v10")
#guard rejects "window differs" noTypes [negPre] (negPost.replace "shl 248.i256 0.i256" "shl 248.i256 1.i256")

-- a 256-bit `saddo` and `ssubo`
def sov256Pre : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = saddo v0 v1;
        br v3 block1 block2;

    block1:
        evm_stop;

    block2:
        return v2;
}
"
def sov256Post : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = add v0 v1;
        v5.i1 = slt v0 0.i256;
        v6.i1 = slt v1 0.i256;
        v7.i1 = slt v4 0.i256;
        v8.i1 = eq v5 v6;
        v9.i1 = ne v7 v5;
        v10.i1 = and v8 v9;
        br v10 block1 block2;

    block1:
        evm_stop;

    block2:
        return v4;
}
"
#guard accepts noTypes [sov256Pre] sov256Post
#guard accepts noTypes [sov256Pre.replace "saddo" "ssubo"]
  (sov256Post.replace "add v0 v1" "sub v0 v1" |>.replace "eq v5 v6" "ne v5 v6")
#guard rejects "window differs" noTypes [sov256Pre] (sov256Post.replace "eq v5 v6" "ne v5 v6")
#guard rejects "window differs" noTypes [sov256Pre.replace "saddo" "ssubo"]
  (sov256Post.replace "add v0 v1" "sub v0 v1")
#guard rejects "window differs" noTypes [sov256Pre] (sov256Post.replace "ne v7 v5" "ne v7 v6")
#guard rejects "window differs" noTypes [sov256Pre] (sov256Post.replace "slt v4 0.i256" "slt v0 0.i256")
#guard rejects "window differs" noTypes [sov256Pre] (sov256Post.replace "and v8 v9" "or v8 v9")
#guard rejects "window differs" noTypes [sov256Pre] (sov256Post.replace "slt v1 0.i256" "slt v1 1.i256")

-- `halve` of `storage_packing/Layouts`: `evm_sdivo` at `i16`
def halvePre : String := "
func private %halve(noalias v0.*i16) {
    block0:
        jump block1;

    block1:
        v2.i16 = mload v0 i16;
        v5.i1 = eq 2.i16 0.i16;
        br v5 block2 block3;

    block2:
        evm_revert_word 1313373041.i32 18.i256;

    block3:
        (v8.i16, v9.i1) = evm_sdivo v2 2.i16;
        br v9 block4 block5;

    block4:
        evm_revert_word 1313373041.i32 17.i256;

    block5:
        mstore v0 v8 i16;
        return;
}
"
def halvePost : String := "
func private %halve(noalias v0.*i256) {
    block0:
        jump block1;

    block1:
        v2.i256 = mload v0 i256;
        v5.i1 = eq 2.i256 0.i256;
        br v5 block2 block3;

    block2:
        evm_revert_word 1313373041.i256 18.i256;

    block3:
        v13.i256 = shl 240.i256 v2;
        v14.i256 = sar 240.i256 v13;
        v15.i256 = shl 240.i256 2.i256;
        v16.i256 = sar 240.i256 v15;
        v17.i256 = evm_sdiv v14 v16;
        v19.i256 = and v17 65535.i256;
        v21.i1 = eq 2.i256 0.i256;
        v22.i1 = eq v2 32768.i256;
        v23.i1 = eq 2.i256 65535.i256;
        v24.i1 = and v22 v23;
        v25.i1 = or v21 v24;
        br v25 block4 block5;

    block4:
        evm_revert_word 1313373041.i256 17.i256;

    block5:
        mstore v0 v19 i256;
        return;
}
"
#guard accepts noTypes [halvePre] halvePost
-- the minimum, the all-ones divisor, the combination of the two tests, the zero test, the signed division
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "32768.i256" "32767.i256")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "65535.i256;\n        v24" "65534.i256;\n        v24")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "and v22 v23" "or v22 v23")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "or v21 v24" "and v21 v24")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "v21.i1 = eq 2.i256 0.i256" "v21.i1 = eq 2.i256 1.i256")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "evm_sdiv v14 v16" "evm_udiv v14 v16")
#guard rejects "window differs" noTypes [halvePre] (halvePost.replace "v14.i256 = sar 240.i256 v13" "v14.i256 = shr 240.i256 v13")
-- a 256-bit `evm_sdivo` is outside the tier
#guard rejects "evm_sdivo" noTypes [(udivoPre "i256" "v1").replace "evm_udivo" "evm_sdivo"]
  (udivoPost "i256" "v1" "eq v1 0.i256")

/-! ## Aggregates with narrow and `i1` members (tier A)

The pass widens the members of a struct type that a value reaches, `i1` ones too (`i256`), and
rewrites an `agg.make` with an `i1` operand to widen it through a `bitcast` first, and an
`extract_value` of an `i1` member to read the word and `bitcast` it to `i1`. -/

def sPre : String := "
func private %f(v0.i1, v1.i8, v2.*@S) -> i1 {
    block0:
        v3.@S = agg.make @S v0 v1;
        mstore v2 v3 @S;
        v4.i1 = extract_value v3 0.i256;
        v5.i8 = extract_value v3 1.i256;
        v6.i256 = zext v5 i256;
        return v4;
}
"
def sPost : String := "
func private %f(v0.i1, v1.i256, v2.*@S) -> i1 {
    block0:
        v10.i256 = bitcast v0 i256;
        v3.@S = agg.make @S v10 v1;
        mstore v2 v3 @S;
        v11.i256 = extract_value v3 0.i256;
        v12.i1 = bitcast v11 i1;
        v5.i256 = extract_value v3 1.i256;
        v13.i256 = or v5 0.i256;
        return v12;
}
"
def sTypes : List String := ["type @S = {i1, i8};"]
def sTypesPost : List String := ["type @S = {i256, i256};"]
def mainFn : String := "
func private %main() {
    block0:
        evm_stop;
}
"
#guard (secWhy (secOf sTypes (sPre ++ mainFn)) (secOf sTypesPost (sPost ++ mainFn))).isNone
#guard check ⟨secOf sTypes (sPre ++ mainFn), secOf sTypes (sPre ++ mainFn)⟩
  ⟨secOf sTypesPost (sPost ++ mainFn), secOf sTypesPost (sPost ++ mainFn)⟩
-- the struct table not widened where the function reaches it
#guard (secWhy (secOf sTypes (sPre ++ mainFn)) (secOf sTypes (sPost ++ mainFn))).any
  (has ·.2 "left as it was")
#guard (secWhy (secOf sTypes (sPre ++ mainFn)) (secOf ["type @S = {i1, i256};"] (sPost ++ mainFn))).any
  (has ·.2 "left as it was")
-- the `i1` operand of the `agg.make` not widened, the `i1` member read without the `bitcast`
#guard (secWhy (secOf sTypes (sPre ++ mainFn))
    (secOf sTypesPost (sPost.replace "agg.make @S v10 v1" "agg.make @S v0 v1" ++ mainFn))).any
  (has ·.2 "differs")
#guard (secWhy (secOf sTypes (sPre ++ mainFn))
    (secOf sTypesPost (sPost.replace "v12.i1 = bitcast v11 i1" "v12.i1 = and v11 1.i256" ++ mainFn))).any
  (has ·.2 "differs")
-- a load of an aggregate with narrow members is the same load over the widened table
#guard (secWhy (secOf sTypes ("
func private %f(v0.*@S) -> i256 {
    block0:
        v1.@S = mload v0 @S;
        v2.i8 = extract_value v1 1.i256;
        v3.i256 = zext v2 i256;
        return v3;
}
" ++ mainFn)) (secOf sTypesPost ("
func private %f(v0.*@S) -> i256 {
    block0:
        v1.@S = mload v0 @S;
        v2.i256 = extract_value v1 1.i256;
        v4.i256 = or v2 0.i256;
        return v4;
}
" ++ mainFn))).isNone
-- its result renamed
#guard (secWhy (secOf sTypes ("
func private %f(v0.*@S) -> i256 {
    block0:
        v1.@S = mload v0 @S;
        v2.i8 = extract_value v1 1.i256;
        v3.i256 = zext v2 i256;
        return v3;
}
" ++ mainFn)) (secOf sTypesPost ("
func private %f(v0.*@S) -> i256 {
    block0:
        v5.@S = mload v0 @S;
        v2.i256 = extract_value v5 1.i256;
        v4.i256 = or v2 0.i256;
        return v4;
}
" ++ mainFn))).any
  (has ·.2 "differs")
-- a global whose bytes depend on a widened struct, and that the section's symbol table emits: the Lean encoder
-- packs `i8` members
#guard (secWhy ⟨{ modOf sTypes [mainFn] with globals := [⟨"$g", .struct "S", .struct [.int 1, .int 8]⟩] }, "main",
      [("$g", 0, 9)]⟩
    ⟨{ modOf sTypesPost [mainFn] with globals := [⟨"$g", .struct "S", .struct [.int 1, .int 8]⟩] }, "main",
      [("$g", 0, 9)]⟩).any (has ·.2 "global")
-- the same global with no symbol is a dead declaration (`const_data` leaves them): nothing is emitted for it and
-- no code can name it, so its bytes may change with the struct table
#guard (secWhy ⟨{ modOf sTypes [mainFn] with globals := [⟨"$g", .struct "S", .struct [.int 1, .int 8]⟩] }, "main", []⟩
    ⟨{ modOf sTypesPost [mainFn] with globals := [⟨"$g", .struct "S", .struct [.int 1, .int 8]⟩] }, "main", []⟩).isNone

end Fe.Sonatina.Stage3.Place.EvmLeg.Tests
