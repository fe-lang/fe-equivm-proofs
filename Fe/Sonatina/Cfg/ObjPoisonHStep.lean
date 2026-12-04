import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Cfg.ObjPoisonStep

/-!
# A statement of the lowered code against a statement of the objects (`s3/enumtier`, step 2)

`hstep_P` is `hstep_erase` (`Stage3/Steps/ObjLowerExec.lean`) for the poison relation: a step of the output from a state
`st'` that `StP` relates to `st` is matched by a step of the input from `st`, or the input is `ub`, and where both go on their states
are related.  The statement is a kept one: no `obj.alloc`, `obj.load`, `enum.get_tag`, `enum.assert_variant_ref` or `obj.store` at an enum.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The result of a statement of the input against the output's: `ub` of the input excuses any. -/
def SResP : SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .halt .ub, _ => True
  | .ok vs st, .ok vs' st' => vs = vs' ∧ H.StP st' st
  | .halt x, .halt x' => x = x'
  | _, _ => False

theorem hstep_P {c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st' st : H.State} (h : H.StP st' st)
    {s : H.HStmt} {r' : SRes H.Val H.State H.Outcome} (hna : ∀ ty, s.inst ≠ .objAlloc ty)
    (hnl : ∀ ty o, s.inst ≠ .objLoad ty o) (hnt : ∀ n o, s.inst ≠ .enumGetTag n o)
    (hnv : ∀ n o v, s.inst ≠ .enumAssertVariantRef n o v) (hns : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (hst : HStep c I env st' s r') : ∃ r, HStep c I env st s r ∧ SResP r r' := by
  have hP := H.stepInst_P c I env h s.inst hns hnl hnt hnv
  cases hst with
  | ok hi =>
    rw [hi] at hP
    cases hri : H.stepInst c I env st s.inst with
    | ub => exact ⟨.halt .ub, .ub hri, trivial⟩
    | ok vs st1 =>
      rw [hri] at hP
      obtain ⟨rfl, hs⟩ := hP
      exact ⟨.ok vs st1, .ok hri, rfl, hs⟩
    | exit e => rw [hri] at hP; exact hP.elim
    | stuck w => rw [hri] at hP; exact hP.elim
    | diverge => rw [hri] at hP; exact hP.elim
  | exit hi =>
    rw [hi] at hP
    cases hri : H.stepInst c I env st s.inst with
    | ub => exact ⟨.halt .ub, .ub hri, trivial⟩
    | exit e =>
      rw [hri] at hP
      cases hP
      exact ⟨_, .exit hri, rfl⟩
    | ok vs st1 => rw [hri] at hP; exact hP.elim
    | stuck w => rw [hri] at hP; exact hP.elim
    | diverge => rw [hri] at hP; exact hP.elim
  | ub hi =>
    rw [hi] at hP
    cases hri : H.stepInst c I env st s.inst with
    | ub => exact ⟨.halt .ub, .ub hri, trivial⟩
    | ok vs st1 => rw [hri] at hP; exact hP.elim
    | exit e => rw [hri] at hP; exact hP.elim
    | stuck w => rw [hri] at hP; exact hP.elim
    | diverge => rw [hri] at hP; exact hP.elim
  | alloca hs hn ha hf =>
    exact ⟨_, .alloca hs hn ha hf, by rw [h.size], h.alloc .alloca rfl _ _ _⟩
  | objAlloc hs hn ha hf => exact absurd hs (hna _)
  | malloc hs hv hsc hbud ha hf =>
    rename_i v addr fresh
    have hw : st'.word v = st.word v := h.word_apply v
    have hbud' : st.heapReq + H.align32 (st.word v) < H.heapBudget := by rw [← h.heapReq, ← hw]; exact hbud
    refine ⟨_, .malloc hs hv hsc hbud' (by rw [← hw]; exact ha) (by rw [← hw]; exact hf), ?_⟩
    have hA := h.alloc .malloc rfl (st.word v) addr fresh
    show [H.Val.ptr st.blocks.size 0] = [H.Val.ptr st'.blocks.size 0] ∧ _
    rw [hw, h.heapReq, h.size]
    exact ⟨rfl, hA.world, rfl, hA.size, hA.blocks, hA.pf⟩
  | exhausted hs hv hsc hbud =>
    rw [h.word_apply, h.heapReq] at hbud
    exact ⟨.halt .exhausted, .exhausted hs hv hsc hbud, rfl⟩

end Fe.Sonatina.Cfg
