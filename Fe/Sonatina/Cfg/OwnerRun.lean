import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.H.Owner

/-!
# The code owner's account along a run

`HStep.owner`, `ExecBodyO.owner`, `OneBlock.owner`, `ExecBlocksO.owner`, `depth_owner`,
`ExecFunc.owner_calls`: the pattern of `Cfg/PtrValidRun.lean`, with `OwnerExists` for pointer
validity.  A statement of H that goes on keeps every account (`stepInst_owner`, Lemma K), so a
run that starts where the code owner's account exists goes on only to states where it exists.
Calls are answered by a relation `C` with `CallOwner C`: a call that returns, made where the
account exists, returns where it exists.  The module's own `ExecFunc`s are such
(`ExecFunc.owner_calls`: by the depth of the call).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Ethereum.EVM.Invariant Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A statement of H that goes on keeps every account. -/
theorem HStep.keeps {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) : KeepsKeys st.world.accounts st'.world.accounts := by
  cases h with
  | ok h => exact stepInst_owner h
  | alloca => exact .refl _
  | objAlloc => exact .refl _
  | malloc => exact .refl _

/-- A statement of H that goes on keeps the code owner's account. -/
theorem HStep.owner {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) (ho : OwnerExists st.world.accounts I) :
    OwnerExists st'.world.accounts I :=
  ho.of_keeps h.keeps

/-- A call relation whose returns keep the code owner's account. -/
def CallOwner (C : CallRel (HLang c I)) : Prop :=
  ∀ g vs st rs st', C g vs st (.ret rs st') → OwnerExists st.world.accounts I →
    OwnerExists st'.world.accounts I

/-- A run of statements keeps the code owner's account. -/
theorem ExecBodyO.owner {C : CallRel (HLang c I)} (hC : CallOwner C) {env : (HLang c I).Env}
    {body : List H.HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C env body st o) :
    OwnerExists st.world.accounts I → ∀ env' st', o = .cont env' st' →
      OwnerExists st'.world.accounts I := by
  induction h with
  | nil => intro ho env' st' h; cases h; exact ho
  | step hs _ _ ih => intro ho env' st' h; exact ih (HStep.owner hs ho) env' st' h
  | halt => intro _ _ _ h; cases h
  | call _ _ hc _ _ ih => intro ho env' st' h; exact ih (hC _ _ _ _ _ hc ho) env' st' h
  | callHalt => intro _ _ _ h; cases h

/-- A block of the function that goes on or returns keeps the code owner's account. -/
theorem OneBlock.owner {C : CallRel (HLang c I)} (hC : CallOwner C) {f : H.HFunc}
    {s : (HLang c I).BState} {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n)
    (ho : OwnerExists s.2.2.2.world.accounts I) :
    (∀ t, n = .next t → OwnerExists t.2.2.2.world.accounts I) ∧
      (∀ vs st', n = .done (.ret vs st') → OwnerExists st'.world.accounts I) := by
  cases h with
  | goto hb hen hbody ht =>
    refine ⟨fun t ht' => ?_, fun vs st' h => (by cases h)⟩
    cases ht'
    rw [(hTRes_goto ht).2]
    exact ExecBodyO.owner hC hbody ho _ _ rfl
  | ret hb hen hbody ht =>
    refine ⟨fun t h => (by cases h), fun vs st' h => ?_⟩
    cases h
    rw [(hTRes_ret ht).2]
    exact ExecBodyO.owner hC hbody ho _ _ rfl
  | halt => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩
  | bodyHalt => exact ⟨fun t h => (by cases h), fun vs st' h => (by cases h)⟩

/-- The blocks of a function that return keep the code owner's account. -/
theorem ExecBlocksO.owner {C : CallRel (HLang c I)} (hC : CallOwner C) {f : H.HFunc}
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
    OwnerExists s.2.2.2.world.accounts I → ∀ rs st', o = .ret rs st' →
      OwnerExists st'.world.accounts I := by
  induction h with
  | next h₁ _ ih =>
    intro ho rs st' h
    exact ih ((OneBlock.owner hC h₁ ho).1 _ rfl) rs st' h
  | done h₁ =>
    intro ho rs st' h
    subst h
    exact (OneBlock.owner hC h₁ ho).2 _ _ rfl

/-- Calls of the module `P` answered within depth `n` keep the code owner's account. -/
theorem depth_owner {P : String → Option H.HFunc} :
    ∀ n, CallOwner (c := c) (I := I) (Depth (HLang c I) P n)
  | 0, _, _, _, _, _, h => h.elim
  | n + 1, _, _, _, rs, st', ⟨_, _, _, _, _, _, hr⟩ => fun ho =>
    ExecBlocksO.owner (depth_owner n) hr ho rs st' rfl

/-- The module's own runs keep the code owner's account, in the state a call is made in. -/
theorem ExecFunc.owner_calls {P : String → Option H.HFunc} :
    CallOwner (c := c) (I := I) (ExecFunc (HLang c I) P) := by
  intro g vs st rs st' h
  obtain ⟨n, hd⟩ := h.depth
  exact depth_owner n g vs st rs st' hd

/-- H's own `ExecFunc` keeps the code owner's account: a function that returns, called where
    the account exists, returns where it exists. -/
theorem execFunc_owner {P : H.HSection} {g : String} {vs : List H.Val} {st : H.State}
    {rs : List H.Val} {st' : H.State} (h : H.ExecFunc P I g vs st (.ret rs st'))
    (ho : OwnerExists st.world.accounts I) : OwnerExists st'.world.accounts I :=
  ExecFunc.owner_calls (c := P.ctx) (P := P.module.func?) g vs st rs st' (execFunc_gen h) ho

end run

end Fe.Sonatina.Cfg
