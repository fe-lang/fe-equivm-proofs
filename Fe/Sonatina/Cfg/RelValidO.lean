import Fe.Sonatina.Cfg.RelValid
import Fe.Sonatina.Cfg.OwnerRun

/-!
# A simulation relation that carries the code owner's account (`Rel.eqSubVO`)

`Rel.eqSubV` (`Cfg/RelValid.lean`) with one more conjunct on the states: the code owner's account
exists (`OwnerExists s.world.accounts I`).  Under it a load of storage after a store to the same slot
reads the stored word (`slotWord_storeWord`, transient `tslotWord_tstoreWord`), which no simulation at
`eqSubV` can use: there a world without the account drops the store and the load reads 0.

- `Rel.eqSubVO_fund`: `Rel.eqSubV_fund`, and a statement that goes on keeps the account (`HStep.owner`,
  Lemma K); a terminator keeps the state.
- `CallLe.eqSubVO_of_owner`: the call relations that keep pointers valid (`CallValid`) and the account
  (`CallOwner`) answer related calls relatedly.
- `FuncSimVO c I f' f`: `FuncSimAt` at `eqSubVO` for such call relations (`ExecFunc.valid_calls`,
  `ExecFunc.owner_calls` for the module's own).
- `FuncSimV.toVO`: a simulation at `eqSubV` is one at `eqSubVO`.  The output's run is replayed by the
  fundamental lemma at `eqSubVO` under the input's call relation, which gives it the account at its
  returns; the simulation at `eqSubV` then relates that replay to the input's run.
- `FuncSimVO.trans`: composition, the middle call relation being `C` itself.
- `secRefinesQH_of_funcSimVO`: the section lift to `H.SecRefinesQ`, whose world has the account: the
  entry's world is `0` (`MemValid.init`) and the state has the account (`ho`), through
  `secRefinesH_at_of_conv` at one environment and one world.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- `eqSubV` where the states also have the code owner's account. -/
def Rel.eqSubVO (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) :=
  { Rel.eqSubV c I with st := fun n s' s => (Rel.eqSubV c I).st n s' s ∧ OwnerExists s.world.accounts I }

section eqSubVO

variable {c : H.Ctx} {I : ExecutionEnv}

/-- Outcomes related by `eqSubVO` are related by `eqSubV`. -/
theorem Rel.eqSubVO_fres {ρ : Nat} {o' o : (HLang c I).FO} (h : (Rel.eqSubVO c I).fres ρ o' o) :
    (Rel.eqSubV c I).fres ρ o' o := by
  cases o' <;> cases o
  · obtain ⟨ρ', hle, hv, hs, -⟩ := h
    exact ⟨ρ', hle, hv, hs⟩
  all_goals exact h

theorem Rel.eqSubVO_ref {ρ : Nat} {o' o : (HLang c I).FO} (h : (Rel.eqSubVO c I).ref ρ o' o) :
    (Rel.eqSubV c I).ref ρ o' o :=
  h.imp id Rel.eqSubVO_fres

/-- A result related at `eqSubVO`, then one related at `eqSubV` (which relates equal results or excuses the second):
    related at `eqSubVO`. -/
theorem Rel.eqSubVO_ref_trans {ρ : Nat} {o' om o : (HLang c I).FO} (h₁ : (Rel.eqSubVO c I).ref ρ o' om)
    (h₂ : (Rel.eqSubV c I).ref ρ om o) : (Rel.eqSubVO c I).ref ρ o' o := by
  rcases h₂ with hx | h₂
  · exact .inl hx
  · obtain rfl := Rel.eqSubV_fres h₂
    exact h₁

/-- H's primitives respect `eqSubVO`: those of `eqSubV` (`Rel.eqSubV_fund`), and a statement that goes on keeps the code
    owner's account (`HStep.owner`); a terminator keeps the state (`hTRes_goto`, `hTRes_ret`). -/
theorem Rel.eqSubVO_fund (c : H.Ctx) (I : ExecutionEnv) : (Rel.eqSubVO c I).Fund where
  env_mono := (Rel.eqSubV_fund c I).env_mono
  env_empty := (Rel.eqSubV_fund c I).env_empty
  evalOp := (Rel.eqSubV_fund c I).evalOp
  bindV := (Rel.eqSubV_fund c I).bindV
  stmt he hs h := by
    obtain ⟨hs, ho⟩ := hs
    obtain ⟨r, hr, hres⟩ := (Rel.eqSubV_fund c I).stmt he hs h
    refine ⟨r, hr, ?_⟩
    rename_i r'
    cases r with
    | ok vs st₁ =>
      cases r' with
      | ok vs' st₁' =>
        obtain ⟨ρ', hle, hv, hst⟩ := hres
        exact ⟨ρ', hle, hv, hst, HStep.owner hr ho⟩
      | halt x => exact hres.elim
    | halt x => cases r' <;> exact hres
  term he hs h := by
    obtain ⟨hs, ho⟩ := hs
    obtain ⟨r, hr, hres⟩ := (Rel.eqSubV_fund c I).term he hs h
    refine ⟨r, hr, ?_⟩
    rename_i r'
    cases r with
    | goto d st₁ =>
      obtain ⟨-, rfl⟩ := hTRes_goto hr
      cases r' with
      | goto d' st₁' =>
        obtain ⟨hd, ρ', hle, hst⟩ := hres
        exact ⟨hd, ρ', hle, hst, ho⟩
      | ret => exact hres.elim
      | halt => exact hres.elim
    | ret vs st₁ =>
      obtain ⟨-, rfl⟩ := hTRes_ret hr
      cases r' with
      | ret vs' st₁' =>
        obtain ⟨ρ', hle, hv, hst⟩ := hres
        exact ⟨ρ', hle, hv, hst, ho⟩
      | goto => exact hres.elim
      | halt => exact hres.elim
    | halt x => cases r' <;> exact hres

/-- The call relations that keep pointers valid (`CallValid`) and the code owner's account (`CallOwner`) answer related
    calls relatedly. -/
theorem CallLe.eqSubVO_of_owner {C : CallRel (HLang c I)} (hC : CallValid C) (hO : CallOwner C) :
    CallLe (Rel.eqSubVO c I) C C := by
  intro ρ g vs' vs st' st o' hv hs hc
  obtain ⟨hs, ho⟩ := hs
  obtain ⟨o, hco, hr⟩ := CallLe.eqSubV_of_valid hC ρ g vs' vs st' st o' hv hs hc
  refine ⟨o, hco, hr.imp id fun hr => ?_⟩
  cases o' <;> cases o
  · obtain ⟨ρ', hle, hv', hst⟩ := hr
    exact ⟨ρ', hle, hv', hst, hO _ _ _ _ _ hco ho⟩
  all_goals exact hr

end eqSubVO

/-- `FuncSimV` at `eqSubVO`: for the call relations that keep pointers valid and the code owner's account (`CallValid`,
    `CallOwner`: `ExecFunc.valid_calls` and `ExecFunc.owner_calls` for the module's own). -/
def FuncSimVO (c : H.Ctx) (I : ExecutionEnv) (f' f : H.HFunc) : Prop :=
  ∀ C : CallRel (HLang c I), CallValid C → CallOwner C → FuncSimAt (HLang c I) (Rel.eqSubVO c I) C f' f

/-- A simulation at `eqSubV` is one at `eqSubVO`.  The output's run under `C'` is replayed by the fundamental lemma at
    `eqSubVO` under `C`, which relates it to a run of the same function under `C` whose returns have the account; the
    simulation at `eqSubV` relates that run to the input's, under `C` on both sides (`CallLe.eqSubV_of_valid`). -/
theorem FuncSimV.toVO {c : H.Ctx} {I : ExecutionEnv} {f' f : H.HFunc} (h : FuncSimV c I f' f) :
    FuncSimVO c I f' f := by
  intro C hC _ C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨om, hom, hr₁⟩ := FuncSim.refl (Rel.eqSubVO_fund c I) f' C C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨rfl, hv⟩ := Rel.eqSubV_vals (c := c) (I := I) ha
  obtain ⟨⟨rfl, hst⟩, -⟩ := hs
  obtain ⟨o, hoC, hr₂⟩ :=
    h C hC C (CallLe.eqSubV_of_valid hC) _ args' args' _ _ om (Rel.eqSubV_forall₂ hv) ⟨rfl, hst⟩ hom
  exact ⟨o, hoC, Rel.eqSubVO_ref_trans hr₁ hr₂⟩

/-- Composition (the middle call relation is `C` itself, which keeps pointers valid and the account). -/
theorem FuncSimVO.trans {c : H.Ctx} {I : ExecutionEnv} {f₃ f₂ f₁ : H.HFunc}
    (h₁ : FuncSimVO c I f₃ f₂) (h₂ : FuncSimVO c I f₂ f₁) : FuncSimVO c I f₃ f₁ := by
  intro C hC hO C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨om, hom, hr₁⟩ := h₁ C hC hO C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨rfl, hv⟩ := Rel.eqSubV_vals (c := c) (I := I) ha
  obtain ⟨⟨rfl, hst⟩, hown⟩ := hs
  obtain ⟨o, ho₁, hr₂⟩ := h₂ C hC hO C (CallLe.eqSubVO_of_owner hC hO) _ args' args' _ _ om
    (Rel.eqSubV_forall₂ hv) ⟨⟨rfl, hst⟩, hown⟩ hom
  exact ⟨o, ho₁, Rel.eqSubVO_ref_trans hr₁ (Rel.eqSubVO_ref hr₂)⟩

/-- The section lift at `eqSubVO`: the entry's world is `0` (a section starts in a state with no block, whose memory is
    valid) and its state has the code owner's account (`H.SecRefinesQ`'s premise); the module's own `ExecFunc` keeps
    pointers valid and the account (`ExecFunc.valid_calls`, `ExecFunc.owner_calls`). -/
theorem secRefinesQH_of_funcSimVO {Q : ExecutionEnv → Prop} {S S' : H.HSection}
    (hentry : S'.entry = S.entry) (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I, Q I → FuncSimVO S.ctx I f' f) :
    H.SecRefinesQ Q S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  intro I w out hQ ho h
  refine secRefinesH_at_of_conv hctx rfl (fun _ => Conv.id (Rel.eqSubVO S.ctx I).toRel2) (0 : Nat)
    ⟨.nil, ⟨rfl, rfl, MemValid.init w⟩, ho⟩ (fun out out₀ hh => ?_) hentry (fun g f' hg => ?_) h
  · have : out = out₀ := hh
    subst this
    exact H.OutRefines.refl _
  · obtain ⟨f, hfS, hsim⟩ := hf g f' hg
    exact .inr ⟨f, hfS, (funcSimAt_iff _ g _ f' f).mpr
      (hsim I hQ _ ExecFunc.valid_calls ExecFunc.owner_calls)⟩

end Fe.Sonatina.Cfg
