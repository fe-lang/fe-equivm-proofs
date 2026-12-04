import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.H.RunFacts

/-!
# A run never resizes a block: the runs of the control-flow semantics

`H/RunFacts.lean`'s `State.Ext` along `HStep`, a run of statements, of blocks and of a function, calls answered by
a relation `C` that keeps it (`ExecBodyO.ext`, `OneBlock.ext`, `ExecBlocksO.ext`), and by the module's own calls
(`ExecFunc.ext`: by call depth).  A rule of `HStep` takes one arm in `HStep.ext`.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A statement of H that goes on gives a state with the blocks of the one it started from. -/
theorem HStep.ext {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) : st.Ext st' := by
  cases h with
  | ok h =>
    have := H.stepInst_ext c I env st s.inst
    rw [h] at this
    exact this
  | alloca hs hn ha hf => exact (H.State.Ext.refl st).alloc _ _ _ _
  | objAlloc hs hn ha hf => exact (H.State.Ext.refl st).allocObj _ _ _
  | malloc hs hv hsc hbud ha hf => exact ((H.State.Ext.refl st).alloc _ _ _ _).heapReq _

/-- A call relation that keeps the blocks of the state it is called in. -/
def CallExt (C : CallRel (HLang c I)) : Prop :=
  ∀ g vs st rs st', C g vs st (.ret rs st') → st.Ext st'

theorem ExecBodyO.ext {C : CallRel (HLang c I)} (hC : CallExt C) {env : (HLang c I).Env} {body : List H.HStmt}
    {st : (HLang c I).St} {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C env body st o) :
    ∀ env' st', o = .cont env' st' → st.Ext st' := by
  induction h with
  | nil => intro env' st' h; cases h; exact H.State.Ext.refl _
  | step hs hb _ ih =>
    intro env' st' h
    exact (HStep.ext hs).trans (ih env' st' h)
  | halt hs => intro env' st' h; cases h
  | call hs ha hc hb _ ih =>
    intro env' st' h
    exact (hC _ _ _ _ _ hc).trans (ih env' st' h)
  | callHalt hs ha hc => intro env' st' h; cases h

/-- A block of the function that goes on or returns gives a state with the blocks of the one it started from. -/
theorem OneBlock.ext {C : CallRel (HLang c I)} (hC : CallExt C) {f : H.HFunc}
    {s : (HLang c I).BState} {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n) :
    (∀ t, n = .next t → s.2.2.2.Ext t.2.2.2) ∧ (∀ vs st', n = .done (.ret vs st') → s.2.2.2.Ext st') := by
  cases h with
  | goto hb he hbody ht =>
    refine ⟨fun t h => ?_, fun vs st' h => (by cases h)⟩
    cases h
    exact (ExecBodyO.ext hC hbody _ _ rfl).trans
      (by rw [(hTRes_goto ht).2]; exact H.State.Ext.refl _)
  | ret hb he hbody ht =>
    refine ⟨fun t h => (by cases h), fun vs st' h => ?_⟩
    cases h
    exact (ExecBodyO.ext hC hbody _ _ rfl).trans
      (by rw [(hTRes_ret ht).2]; exact H.State.Ext.refl _)
  | halt hb he hbody ht => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩
  | bodyHalt hb he hbody => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩

theorem ExecBlocksO.ext {C : CallRel (HLang c I)} (hC : CallExt C) {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
    ∀ rs st', o = .ret rs st' → s.2.2.2.Ext st' := by
  induction h with
  | next h₁ _ ih =>
    intro rs st' ho
    exact ((OneBlock.ext hC h₁).1 _ rfl).trans (ih rs st' ho)
  | done h₁ => intro rs st' ho; subst ho; exact (OneBlock.ext hC h₁).2 _ _ rfl

/-- Calls of the module `P` answered within depth `n` keep the blocks. -/
theorem depth_ext {P : String → Option H.HFunc} :
    ∀ n, CallExt (c := c) (I := I) (Depth (HLang c I) P n)
  | 0, _, _, _, _, _, h => h.elim
  | n + 1, _, _, _, rs, st', ⟨_, _, _, _, _, _, hr⟩ =>
    ExecBlocksO.ext (depth_ext n) hr rs st' rfl

/-- The module's own runs keep the blocks of the state a call is made in. -/
theorem ExecFunc.ext_calls {P : String → Option H.HFunc} :
    CallExt (c := c) (I := I) (ExecFunc (HLang c I) P) := by
  intro g vs st rs st' h
  obtain ⟨n, hd⟩ := h.depth
  exact depth_ext n g vs st rs st' hd

/-! ## The words of pointers into blocks that exist -/

/-- A statement that goes on keeps the word of a value that is no pointer to a block that does not exist yet. -/
theorem HStep.word_eq {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) {v : H.Val} (hv : v.inBlocks st.blocks.size) : st'.word v = st.word v :=
  (HStep.ext h).word hv

theorem ExecBodyO.word_eq {C : CallRel (HLang c I)} (hC : CallExt C) {env : (HLang c I).Env} {body : List H.HStmt}
    {st : (HLang c I).St} {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C env body st o) {env' : (HLang c I).Env}
    {st' : (HLang c I).St} (ho : o = .cont env' st') {v : H.Val} (hv : v.inBlocks st.blocks.size) :
    st'.word v = st.word v :=
  (ExecBodyO.ext hC h env' st' ho).word hv

theorem ExecBlocksO.word_eq {C : CallRel (HLang c I)} (hC : CallExt C) {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) {rs : List H.Val}
    {st' : (HLang c I).St} (ho : o = .ret rs st') {v : H.Val} (hv : v.inBlocks s.2.2.2.blocks.size) :
    st'.word v = s.2.2.2.word v :=
  (ExecBlocksO.ext hC h rs st' ho).word hv

end run

end Fe.Sonatina.Cfg
