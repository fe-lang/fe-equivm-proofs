import Fe.Sonatina.Stage3.Steps.EvmLegSec

/-!
# EVM legalization, core tier: the kernel decides real pairs (`s3/s7a`)

Two pairs of corpus v18 (`-O0`, FeConstant's runtime), as terms: `impl_trait_u64__from_word`
(`trunc v0 i64` becomes `and v0 0xffffffffffffffff`, the result `i64` becomes `i256`) and
`downcast_truncate` (calls, a phi of `i64`s that becomes `i256`, the callees' headers as the module
of the input), each accepted by `whyFunc`, and a section with the first as `checkUpdate`'s functions
put back.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg.Kernel

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

def mask64 : Nat := 18446744073709551615

def fromWordPre : HFunc :=
  ⟨"impl_trait_u64__from_word", [(0, .int 256)], [.int 64],
    [⟨0, [], [], .base (.jump 1)⟩,
     ⟨1, [], [⟨[(2, .int 64)], .base (.cast .trunc (.var 0) (.int 64))⟩], .base (.ret [.var 2])⟩]⟩

def fromWordPost : HFunc :=
  ⟨"impl_trait_u64__from_word", [(0, .int 256)], [.int 256],
    [⟨0, [], [], .base (.jump 1)⟩,
     ⟨1, [], [⟨[(4, .int 256)], .base (.bin .and (.var 0) (.imm 256 mask64))⟩],
      .base (.ret [.var 4])⟩]⟩

def structsNone : List (String × List Ty) := []

example : checkFunc ⟨structsNone, [fromWordPre], none, []⟩ fromWordPre fromWordPost = true := by
  decide +kernel

/-- The result is still `i64`: the pass left the signature's type behind. -/
example : checkFunc ⟨structsNone, [fromWordPre], none, []⟩ fromWordPre
    { fromWordPost with rets := [.int 64] } = false := by decide +kernel

/-- The mask is the wrong width. -/
example : checkFunc ⟨structsNone, [fromWordPre], none, []⟩ fromWordPre
    { fromWordPost with blocks :=
      [⟨0, [], [], .base (.jump 1)⟩,
       ⟨1, [], [⟨[(4, .int 256)], .base (.bin .and (.var 0) (.imm 256 4294967295))⟩],
        .base (.ret [.var 4])⟩] } = false := by decide +kernel

/-- The callees, as headers (the checker reads their signatures only). -/
def toWord : HFunc := ⟨"to_word", [(0, .int 256)], [.int 256], []⟩
def signExtend : HFunc := ⟨"sign_extend", [(0, .int 256), (1, .int 256), (2, .int 256)], [.int 256], []⟩

def downcastPre : HFunc :=
  ⟨"downcast_truncate", [(0, .int 256)], [.int 64],
    [⟨0, [], [], .base (.jump 1)⟩,
     ⟨1, [], [⟨[(2, .int 256)], .base (.call "to_word" [.var 0])⟩],
      .base (.br (.imm 1 0) 2 3)⟩,
     ⟨2, [],
      [⟨[(7, .int 256)], .base (.call "sign_extend" [.var 2, .imm 256 mask64, .imm 256 0])⟩,
       ⟨[(8, .int 64)], .base (.call "impl_trait_u64__from_word" [.var 7])⟩],
      .base (.jump 4)⟩,
     ⟨3, [],
      [⟨[(10, .int 256)], .base (.bin .and (.var 2) (.imm 256 mask64))⟩,
       ⟨[(11, .int 64)], .base (.call "impl_trait_u64__from_word" [.var 10])⟩],
      .base (.jump 4)⟩,
     ⟨4, [⟨12, .int 64, [(.var 8, 2), (.var 11, 3)]⟩], [], .base (.ret [.var 12])⟩]⟩

def downcastPost : HFunc :=
  ⟨"downcast_truncate", [(0, .int 256)], [.int 256],
    [⟨0, [], [], .base (.jump 1)⟩,
     ⟨1, [], [⟨[(2, .int 256)], .base (.call "to_word" [.var 0])⟩],
      .base (.br (.imm 1 0) 2 3)⟩,
     ⟨2, [],
      [⟨[(7, .int 256)], .base (.call "sign_extend" [.var 2, .imm 256 mask64, .imm 256 0])⟩,
       ⟨[(8, .int 256)], .base (.call "impl_trait_u64__from_word" [.var 7])⟩],
      .base (.jump 4)⟩,
     ⟨3, [],
      [⟨[(10, .int 256)], .base (.bin .and (.var 2) (.imm 256 mask64))⟩,
       ⟨[(11, .int 256)], .base (.call "impl_trait_u64__from_word" [.var 10])⟩],
      .base (.jump 4)⟩,
     ⟨4, [⟨12, .int 256, [(.var 8, 2), (.var 11, 3)]⟩], [], .base (.ret [.var 12])⟩]⟩

def downcastModule : HModule :=
  ⟨structsNone, [toWord, signExtend, fromWordPre, downcastPre], none, []⟩

example : checkFunc downcastModule downcastPre downcastPost = true := by decide +kernel

/-- Block 2 with a call result that keeps the callee's `i64` type: the pass widened the callee's. -/
def block2Bad : HBlock :=
  ⟨2, [],
    [⟨[(7, .int 256)], .base (.call "sign_extend" [.var 2, .imm 256 mask64, .imm 256 0])⟩,
     ⟨[(8, .int 64)], .base (.call "impl_trait_u64__from_word" [.var 7])⟩],
    .base (.jump 4)⟩

example : checkFunc downcastModule downcastPre
    { downcastPost with blocks := downcastPost.blocks.set 2 block2Bad } = false := by decide +kernel

/-- A section whose entry takes no parameters, with `fromWord` and `downcast`'s callees changed or
    unchanged: `main` calls `fromWord` on a constant. -/
def mainPre : HFunc :=
  ⟨"main", [], [.int 64],
    [⟨0, [], [⟨[(1, .int 64)], .base (.call "impl_trait_u64__from_word" [.imm 256 5])⟩],
      .base (.ret [.var 1])⟩]⟩

def mainPost : HFunc :=
  ⟨"main", [], [.int 256],
    [⟨0, [], [⟨[(1, .int 256)], .base (.call "impl_trait_u64__from_word" [.imm 256 5])⟩],
      .base (.ret [.var 1])⟩]⟩

/-- The section after the pass, and the functions before it: the kernel decides `secCheckUpdate`. -/
example : secCheckUpdate ⟨⟨structsNone, [fromWordPost, mainPost], none, []⟩, "main", []⟩
    [fromWordPre, mainPre] = true := by decide +kernel

end Fe.Sonatina.Stage3.Place.EvmLeg.Kernel
