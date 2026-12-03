import Fe.Sonatina.Cfg.ConvInjWBefore

/-!
# A statement's frame on both sides (`s3/s4b2`)

`hstep_relW_frame2` is `hstep_relW_frame` for a statement whose input environment holds only values related
to the output's: besides what `SResFrame` says, the watermarks are as they were and the input's blocks out of
the range of the injection are unchanged (an entry fold's root, allocated by the input alone, is kept
whole until the store that pairs it).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- `SResFrame`, with the watermarks as they were and the input's unmapped blocks unchanged. -/
def SResFrame2 (w : InjW) (st' st : H.State) :
    SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vs' st₁', .ok vs st₁ =>
    ∃ w', InjW.le w w' ∧ w'.priv = w.priv ∧ w'.nL = w.nL ∧ w'.nR = w.nR ∧
      List.Forall₂ (ValRel w'.inj) vs' vs ∧ StRelW w' st₁' st₁ ∧
      (∀ b', b' < st'.blocks.size → w.inj.map b' = none →
        st₁'.blocks[b']? = st'.blocks[b']? ∧ w'.inj.map b' = none) ∧
      (∀ b, b < st.blocks.size → (∀ x', w.inj.map x' ≠ some b) →
        st₁.blocks[b]? = st.blocks[b]? ∧ ∀ x', w'.inj.map x' ≠ some b)
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- An input value related to an output value does not resolve into a block outside the range. -/
theorem StRelW.safe_in {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {a' a : H.Val}
    (hva : ValRel w.inj a' a) : Safe (fun b => ∀ x', w.inj.map x' ≠ some b) st a := by
  intro len d off hr hU
  have := hs.base.range_rel hva len
  rw [hr] at this
  generalize st'.range a' len = r' at this
  cases this with
  | some hr' =>
    cases hr' with
    | «at» hm => exact hU _ hm

theorem hstep_relW_frame2 {c : H.Ctx} {I : ExecutionEnv} {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {e' e : H.HEnv} (he : EnvRel w.inj e' e)
    (heR : ∀ (x : Nat) (v : H.Val), e[x]? = some v → ∃ v', e'[x]? = some v' ∧ ValRel w.inj v' v) {s : H.HStmt}
    {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ SResFrame2 w st' st r' r := by
  have hsafe : ∀ (o : Operand) (a : H.Val), H.evalOp e o = some a →
      Safe (fun b => ∀ x', w.inj.map x' ≠ some b) st a := by
    intro o a ho
    cases o with
    | imm n x =>
      have h2 : H.evalOp e (.imm n x) = some (.int n x) := rfl
      rw [h2] at ho
      obtain rfl := Option.some.inj ho
      exact hs.safe_in .int
    | var x =>
      obtain ⟨v', -, hv⟩ := heR x a ho
      exact hs.safe_in hv
  cases h with
  | ok hi =>
    have key := stepInst_relW c I hs he s.inst
    have hfr := stepInst_preserves_unmapped c I hs he hi
    have hfi := stepInst_frame c I hsafe s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key hfi <;>
      simp only [IResRelW] at key
    exact ⟨_, .ok hy, w, InjW.le_refl w, rfl, rfl, rfl, key.1, key.2, fun b' _ hn => ⟨hfr.2 b' hn, hn⟩,
      fun b _ hn => ⟨hfi.2 b hn, hn⟩⟩
  | exit hi =>
    have key := stepInst_relW c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRelW] at key
    subst key
    exact ⟨_, .exit hy, rfl⟩
  | ub hi =>
    have key := stepInst_relW c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRelW] at key
    exact ⟨_, .ub hy, rfl⟩
  | alloca hsi hn ha hf =>
    rename_i n addr fresh
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .alloca .alloca n addr fresh
    exact ⟨_, .alloca hsi hn ha hf, w.extend hs, hle, rfl, rfl, rfl, .cons hptr .nil, hst,
      fun b' hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_right hb hn⟩⟩
  | objAlloc hsi hn ha hf =>
    rename_i n addr fresh
    obtain ⟨hle, hst, hptr⟩ := hs.allocObj_both n addr fresh
    exact ⟨_, .objAlloc hsi hn ha hf, w.extend hs, hle, rfl, rfl, rfl, .cons hptr .nil, hst,
      fun b' hb hn => ⟨allocObj_get?_lt _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => ⟨allocObj_get?_lt _ _ _ _ hb, hs.extend_unmapped_right hb hn⟩⟩
  | malloc hsi hv hsc hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs.base
    have hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget := by
      rw [← hw, ← hs.base.heapReq]
      exact hbud
    refine ⟨_, .malloc hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) hbud2 (hw ▸ ha) (hw ▸ hf), ?_⟩
    rw [hw]
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .malloc .malloc (st.word v) addr fresh
    exact ⟨w.extend hs, hle, rfl, rfl, rfl, .cons hptr .nil, hst.setHeapReq (by rw [hs.base.heapReq]),
      fun b' hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_right hb hn⟩⟩
  | exhausted hsi hv hsc hbud =>
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs.base
    refine ⟨_, .exhausted hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) ?_, rfl⟩
    rw [← hw, ← hs.base.heapReq]
    exact hbud

end Fe.Sonatina.Cfg
