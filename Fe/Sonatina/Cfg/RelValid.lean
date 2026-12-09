import Fe.Sonatina.Cfg.PtrValidRun
import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.Compose

/-!
# A simulation relation that carries pointer validity (`Rel.eqSubV`)

`Rel.eqSub` relates values, states and outcomes by equality, and the output's environment to the
input's where it binds less; its simulations quantify over every state, valid or not.  `Rel.eqSubV`
is the same relation at the states of a run of H: the world is the number of blocks of the state, a
value is related to itself when it is `Val.Valid` at that world, a state to itself when it has that
many blocks and `MemValid` memory, an environment to a larger one when it is `EnvValid` (`Cfg/PtrValid.lean`).

- `Rel.eqSubV_fund`: H's primitives respect it (`HStep.valid`, `HStep.ext`, `bindVals_valid`,
  `stepTerm_ret_valid`: nothing new is needed of H).
- `FuncSimV c I f' f`: `FuncSimAt` at `eqSubV` for the call relations that answer valid calls with valid results
  (`CallValid`: `ExecFunc.valid_calls` for the module's own).
- `FuncSim.ofEqSub`: a simulation at `Rel.eqSub` is one at `Rel.eqSubV`.  The output's run is replayed
  by the fundamental lemma at `eqSubV` under the call relation `C'' := C ∩ (C' ∪ excusing halts)`, which
  is below `C` for equality, so that the `eqSub` simulation applies to it.
- `FuncSimV.trans`: composition at `eqSubV`, the middle call relation being `C` itself (`CallLe.eqSubV_of_valid`).
- `secRefinesIfH_of_funcSimV`: `secRefinesIfH_of_funcSim_conv` at `eqSubV` with the entry's world `0`
  (`MemValid.init`); the module's own `ExecFunc` answers valid calls (`ExecFunc.valid_calls`).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

variable {F B S T : Type} {Y : Syn F B S T}

/-- Equality of values, states and outcomes where the states are valid: the worlds are the number of blocks of the state. -/
def Rel.eqSubV (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) where
  W := Nat
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  val n v' v := v' = v ∧ v.Valid n
  st n s' s := s' = s ∧ s.blocks.size = n ∧ MemValid s
  halt := Eq
  env n e' e := Rel.subEnv (HLang c I) e' e ∧ EnvValid n e'
  val_mono := fun h ⟨he, hv⟩ => ⟨he, Val.Valid.mono h _ hv⟩

section eqSubV

variable {c : H.Ctx} {I : ExecutionEnv}

/-- Values related at a world are equal and valid there. -/
theorem Rel.eqSubV_vals {n : Nat} :
    ∀ {vs' vs : List H.Val}, List.Forall₂ ((Rel.eqSubV c I).val n) vs' vs →
      vs' = vs ∧ ∀ v ∈ vs, v.Valid n
  | [], [], .nil => ⟨rfl, by simp⟩
  | a :: as, b :: bs, .cons h hs => by
    obtain ⟨hab, hb⟩ : a = b ∧ b.Valid n := h
    obtain ⟨hl, hv⟩ := Rel.eqSubV_vals hs
    subst hab hl
    exact ⟨rfl, by simpa [List.forall_mem_cons] using And.intro hb hv⟩

/-- Valid values are related to themselves. -/
theorem Rel.eqSubV_forall₂ {n : Nat} :
    ∀ {vs : List H.Val}, (∀ v ∈ vs, v.Valid n) → List.Forall₂ ((Rel.eqSubV c I).val n) vs vs
  | [], _ => .nil
  | v :: _, h =>
    .cons ⟨rfl, h v (List.mem_cons_self ..)⟩
      (Rel.eqSubV_forall₂ fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- Outcomes related by `eqSubV` are equal. -/
theorem Rel.eqSubV_fres {ρ : Nat} {o' o : (HLang c I).FO} (h : (Rel.eqSubV c I).fres ρ o' o) :
    o' = o := by
  cases o' with
  | ret vs' st' =>
    cases o with
    | ret _ _ =>
      obtain ⟨_, _, hv, hs⟩ := h
      obtain ⟨hvs, _⟩ := Rel.eqSubV_vals hv
      obtain ⟨hst, _⟩ := hs
      rw [hvs, hst]
    | halt x => exact h.elim
  | halt x' =>
    cases o with
    | ret vs st => exact h.elim
    | halt x =>
      have h' : x' = x := h
      rw [h']

theorem Rel.eqSubV_ref_trans {ρ : Nat} {o' om o : (HLang c I).FO}
    (h₁ : (Rel.eqSubV c I).ref ρ o' om) (h₂ : (Rel.eqSubV c I).ref ρ om o) :
    (Rel.eqSubV c I).ref ρ o' o := by
  rcases h₁ with ⟨x, rfl, hx⟩ | h₁
  · rcases h₂ with ⟨y, rfl, hy⟩ | h₂
    · exact .inl ⟨y, rfl, hy⟩
    · exact .inl ⟨x, (Rel.eqSubV_fres h₂).symm, hx⟩
  · rcases h₂ with hy | h₂
    · exact .inl hy
    · obtain rfl := Rel.eqSubV_fres h₁
      exact .inr h₂

/-- H's primitives respect `eqSubV`: the output's environment binds less (`hstep_mono`, `hterm_mono`), and the results are
    valid (`HStep.valid`, `bindVals_valid`, `stepTerm_ret_valid`) in states that have at least the blocks of the first (`HStep.ext`). -/
theorem Rel.eqSubV_fund (c : H.Ctx) (I : ExecutionEnv) : (Rel.eqSubV c I).Fund where
  env_mono hle he := ⟨he.1, he.2.mono hle⟩
  env_empty n := ⟨fun k v hk => by simp at hk, EnvValid.empty n⟩
  evalOp he h :=
    ⟨_, evalOp_mono (Rel.eqSub_env (L := HLang c I) (ρ := ()) he.1) h, rfl, evalOp_valid he.2 h⟩
  bindV he hvs h := by
    obtain ⟨rfl, hv⟩ := Rel.eqSubV_vals hvs
    obtain ⟨e₁, h₁, hle⟩ := bindVals_mono (Rel.eqSub_env (L := HLang c I) (ρ := ()) he.1) h
    exact ⟨e₁, h₁, Rel.eqSub_env_of (L := HLang c I) (ρ := ()) hle, bindVals_valid he.2 hv h⟩
  stmt he hs h := by
    obtain ⟨rfl, rfl, hm⟩ := hs
    refine ⟨_, hstep_mono (Rel.eqSub_env (L := HLang c I) (ρ := ()) he.1) h, ?_⟩
    rename_i r'
    cases r' with
    | halt x => exact rfl
    | ok vals st₁ =>
      obtain ⟨hv, hm₁⟩ := HStep.valid h he.2 hm
      exact ⟨st₁.blocks.size, (HStep.ext h).size_le, Rel.eqSubV_forall₂ hv, rfl, rfl, hm₁⟩
  term he hs h := by
    obtain ⟨rfl, rfl, hm⟩ := hs
    refine ⟨_, hterm_mono (Rel.eqSub_env (L := HLang c I) (ρ := ()) he.1) h, ?_⟩
    rename_i r'
    cases r' with
    | halt x => exact rfl
    | goto d st₁ =>
      obtain ⟨-, rfl⟩ := hTRes_goto h
      exact ⟨rfl, _, Nat.le_refl _, rfl, rfl, hm⟩
    | ret vs st₁ =>
      obtain ⟨hr, rfl⟩ := hTRes_ret h
      exact ⟨_, Nat.le_refl _, Rel.eqSubV_forall₂ (stepTerm_ret_valid he.2 hr), rfl, rfl, hm⟩

/-- The call relations that keep pointers valid (`CallValid`) answer related calls relatedly. -/
theorem CallLe.eqSubV_of_valid {C : CallRel (HLang c I)} (hC : CallValid C) :
    CallLe (Rel.eqSubV c I) C C := by
  intro ρ g vs' vs st' st o' hv hs hc
  obtain ⟨rfl, hvs⟩ := Rel.eqSubV_vals hv
  obtain ⟨rfl, rfl, hm⟩ := hs
  refine ⟨o', hc, .inr ?_⟩
  cases o' with
  | halt x => exact rfl
  | ret rs st₁ =>
    obtain ⟨hext, hrs, hm₁, -⟩ := hC g _ _ rs st₁ hc hvs hm
    exact ⟨st₁.blocks.size, hext.size_le, Rel.eqSubV_forall₂ hrs, rfl, rfl, hm₁⟩

end eqSubV

/-- The state-aware function simulation: for the call relations that answer valid calls with valid results and a state that extends
    (`CallValid`, `PtrValidRun`: `ExecFunc.valid_calls` for the module's own).  `CallLe R C C` does not replace it: it holds of a
    relation that answers an invalid result and also an excusing `halt`, so it says nothing of the results. -/
def FuncSimV (c : H.Ctx) (I : ExecutionEnv) (f' f : H.HFunc) : Prop :=
  ∀ C : CallRel (HLang c I), CallValid C → FuncSimAt (HLang c I) (Rel.eqSubV c I) C f' f

/-- A simulation at `eqSub` is one at `eqSubV`.  The output's run under `C'` (below `C` for `eqSubV`) is replayed by the
    fundamental lemma at `eqSubV`, which relates it to a run under `C'' := C ∩ (C' ∪ excusing halts)`: a call `C'` answers
    validly is answered by `C` the same way, and one it answers invalidly is excused (`C` has an excusing halt there).
    `C''` is below `C` for equality, so the simulation at `eqSub` applies to the replayed run. -/
theorem FuncSim.ofEqSub {c : H.Ctx} {I : ExecutionEnv} {f' f : H.HFunc}
    (h : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f) : FuncSimV c I f' f := by
  intro C _ C' hC ρ args' args st' st o' ha hs ho
  let C'' : CallRel (HLang c I) := fun g vs st o =>
    C g vs st o ∧ (C' g vs st o ∨ ∃ x, (HLang c I).Excuse x ∧ o = .halt x)
  have hC'' : CallLe (Rel.eqSubV c I) C' C'' := by
    intro ρ g vs' vs st' st o' hv hs hc
    obtain ⟨o, hcC, hro⟩ := hC ρ g vs' vs st' st o' hv hs hc
    refine ⟨o, ⟨hcC, ?_⟩, hro⟩
    rcases hro with ⟨x, rfl, hx⟩ | hro
    · exact .inr ⟨x, hx, rfl⟩
    · obtain rfl := Rel.eqSubV_fres hro
      obtain ⟨rfl, -⟩ := Rel.eqSubV_vals hv
      obtain ⟨rfl, -⟩ := hs
      exact .inl hc
  have hle : CallLe (Rel.eqSub (HLang c I)) C'' C := by
    intro ρ g vs' vs st' st o' hv hs hc
    obtain rfl := Rel.eqWith_vals hv
    obtain rfl : st' = st := hs
    exact ⟨o', hc.1, .inr (Rel.eqWith_fres_refl o')⟩
  obtain ⟨o'', ho'', hr''⟩ := FuncSim.refl (Rel.eqSubV_fund c I) f' C'' C' hC'' ρ args' args st' st o' ha hs ho
  obtain ⟨hargs, -⟩ := Rel.eqSubV_vals ha
  obtain ⟨rfl, -⟩ := hs
  subst hargs
  obtain ⟨o, hoC, hr⟩ := h C C'' hle () args' args' st' st' o'' (Rel.forall₂_eq _) rfl ho''
  refine ⟨o, hoC, ?_⟩
  rcases Rel.eqWith_ref.1 hr with hx | rfl
  · exact .inl hx
  · exact hr''

/-- Composition (the middle call relation is `C` itself, which is valid). -/
theorem FuncSimV.trans {c : H.Ctx} {I : ExecutionEnv} {f₃ f₂ f₁ : H.HFunc}
    (h₁ : FuncSimV c I f₃ f₂) (h₂ : FuncSimV c I f₂ f₁) : FuncSimV c I f₃ f₁ := by
  intro C hC C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨om, hom, hr₁⟩ := h₁ C hC C' hC' ρ args' args st' st o' ha hs ho
  obtain ⟨rfl, hv⟩ := Rel.eqSubV_vals ha
  obtain ⟨rfl, rfl, hm⟩ := hs
  obtain ⟨o, ho₁, hr₂⟩ := h₂ C hC C (CallLe.eqSubV_of_valid hC) _ args' args' _ _ om (Rel.eqSubV_forall₂ hv) ⟨rfl, rfl, hm⟩ hom
  exact ⟨o, ho₁, Rel.eqSubV_ref_trans hr₁ hr₂⟩

/-- `secRefinesIfH_of_funcSim_conv` at `eqSubV`: the entry's world is `0` (a section starts in a state with no block, whose memory
    is valid), and the module's own `ExecFunc` answers valid calls (`ExecFunc.valid_calls`), so the simulation at
    `FuncSimV` applies to it. -/
theorem secRefinesIfH_of_funcSimV {Q : ExecutionEnv → Prop} {S S' : H.HSection}
    (hentry : S'.entry = S.entry) (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I, Q I → FuncSimV S.ctx I f' f) :
    H.SecRefinesIf Q S S' := by
  refine secRefinesIfH_of_funcSim_conv (R := fun I _ => Rel.eqSubV S.ctx I) (fun _ _ _ => (0 : Nat))
    (fun _ _ w => ⟨rfl, rfl, MemValid.init w⟩)
    (fun I _ out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) hentry hsym hstr hglob fun g f' hg => ?_
  obtain ⟨f, hfS, hsim⟩ := hf g f' hg
  exact ⟨f, hfS, fun I hQ =>
    hsim I hQ _ (ExecFunc.valid_calls (c := S.ctx) (I := I) (P := S.module.func?))⟩

end Fe.Sonatina.Cfg
