import Fe.Sonatina.Cfg.MiniAdceD
import Fe.Sonatina.Cfg.DefinedHTests

/-!
# A removal `MiniAdceD` accepts and `MiniAdce` does not

The removed `trunc_nuw` of block 1 takes a value block 0 defines: `Cfg/MiniAdce.lean` requires the
operand to come from the removed statement's own block, `RmSpecD` asks `hPre` of the input.
-/

namespace Fe.Sonatina.Cfg.MiniAdceDTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedHTests

/-- `v2 = trunc_nuw v1 i8`, dead, of a value of the entry block. -/
def trunc : HStmt := ⟨[(2, .int 8)], .truncNuw (v 1) (.int 8)⟩

def input : HFunc := func [blk 0 [add 1 (k 1) (k 2)] (jump 1), blk 1 [trunc] stop]
def output : HFunc := func [blk 0 [add 1 (k 1) (k 2)] (jump 1), blk 1 [] stop]

#guard hPre input

theorem rmD_example : RmSpecD output input where
  pre := by decide
  rm := by
    refine ⟨rfl, .cons ⟨rfl, rfl, rfl, .inl rfl⟩ (.cons ⟨rfl, rfl, rfl, .inr ?_⟩ .nil)⟩
    refine ⟨[], trunc, [], rfl, rfl, ⟨v 1, 8, 2, rfl, by decide, rfl⟩, ?_⟩
    intro d hd hdef
    have : d = (2, .int 8) := by simpa [hSyn, trunc] using hd
    subst this
    simp [Defines, hSyn, output, func, blk, add] at hdef
  scalar := by
    intro b hb s hs _ a n hi w hw
    simp only [input, func, blk, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      simp [add] at hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      simp only [trunc, HInst.truncNuw.injEq] at hi
      obtain ⟨rfl, -⟩ := hi
      have : w = 1 := by simpa [v] using hw.symm
      subst this
      exact ⟨.int 256, by simp [HFunc.Decl, HFunc.decls, H.Parse.declTypes, input, func, blk, add, i256],
        by decide⟩

end Fe.Sonatina.Cfg.MiniAdceDTests
