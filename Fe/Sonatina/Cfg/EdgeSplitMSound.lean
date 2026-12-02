import Fe.Sonatina.Cfg.EdgeSplitM
import Fe.Sonatina.Steps.Validate

/-!
# `edge_split` is sound, from the shared layer (`s3/slice2/SHARED.md` §1.6, §1.8)

The generic proof (`Cfg/EdgeSplit.lean`) at the machine IR with the equality relation `Rel.eq`:
values, states, outcomes and environments equal.  The check it is of is `checkEdgeSplit mSyn mPre`
(`Cfg/EdgeSplitM.lean`).

- The edge-split laws (`esLangM`, `esLawsM`): the terminator law from `approx_runTerm`
  (`Steps/EdgeSplit.lean`) under the definedness invariant `BlockInv` (`Defined.lean`), which the
  collapse of a branch to a `jump` needs, read through adequacy; and `BlockInv` along the input's
  blocks.
- `FuncRef.of_gen`: a generic per-function refinement for equality, under the oracle's relation,
  gives `FuncRef`, through adequacy in both directions and `FuncRef.refl` on the input.
- `edgeSplit_funcRef`: an accepted edge split of a well-formed function is a `FuncRef`.
- `edgeSplit_stepSound`: `StepSound .edgeSplit`.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.Steps

/-! ## The edge-split laws -/

theorem esLangM (c : Ctx) (I : ExecutionEnv) : ESLang (MLang c I) where
  bindV_nil e := rfl
  jump {t k} h := by
    cases t with
    | jump d =>
      refine ⟨d, h, fun e w r hr => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hr
      simp only [runTerm, Fe.M.exec_pure, Option.some.injEq] at hx
      subst hx
      rfl
    | _ => cases h

/-- Goes on: a `jump`, `br` or `br_table`. -/
def IsGoto (t : Term) : Prop :=
  (∃ d, t = .jump d) ∨ (∃ c nz z, t = .br c nz z) ∨ ∃ s d cs, t = .brTable s d cs

/-- Terminators `termRel` relates: the same, with no targets, or both go on. -/
theorem termRel_kind {P : Nat → Nat → Bool} {t' t : Term} (h : termRel P t' t = true) :
    (t' = t ∧ t.succs = []) ∨ (IsGoto t' ∧ IsGoto t) := by
  cases t' <;> cases t <;> simp_all [termRel, Term.succs, IsGoto]

/-- `x` ends, if at all, with a value satisfying `P` in the world it started in. -/
def Stays {α : Type} (P : α → Prop) (x : FeM α) : Prop :=
  ∀ I w r, x.exec I w = some r → ∃ a, r = .ok (a, w) ∧ P a

namespace Stays

variable {α β : Type}

theorem of_pure {P : α → Prop} {a : α} (h : P a) : Stays P (pure a) := by
  intro I w r hr
  simp only [Fe.M.exec_pure, Option.some.injEq] at hr
  exact ⟨a, hr.symm, h⟩

theorem of_bind {P : α → Prop} {Q : β → Prop} {x : FeM α} {k : α → FeM β} (h : Stays P x)
    (hk : ∀ a, P a → Stays Q (k a)) : Stays Q (x >>= k) := by
  intro I w r hr
  rw [Fe.M.exec_bind] at hr
  rcases hx : x.exec I w with _ | r₁ <;> rw [hx] at hr
  · cases hr
  · obtain ⟨a, rfl, ha⟩ := h I w _ hx
    exact hk a ha I w r hr

theorem of_lift {P : α → Prop} {x : Option α} (h : ∀ a, x = some a → P a) :
    Stays P (Steps.lift x) := by
  cases x with
  | none => intro I w r hr; simp [Steps.lift, stuck] at hr
  | some a => exact of_pure (h a rfl)

theorem of_stuck {P : α → Prop} : Stays P (stuck : FeM α) := by
  intro I w r hr; simp [stuck] at hr

theorem of_mapM {γ : Type} {f : γ → FeM α} (hf : ∀ a, Stays (fun _ => True) (f a)) :
    ∀ l : List γ, Stays (fun _ => True) (l.mapM f)
  | [] => of_pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact of_bind (hf a) fun _ _ => of_bind (of_mapM hf l) fun _ _ => of_pure trivial

end Stays

/-- A `jump`, `br` or `br_table` goes on, keeping its environment, in the world it started in. -/
theorem goto_stays (env : Env) {t : Term} (ht : IsGoto t) :
    Stays (fun n => ∃ d, n = .goto env d) (runTerm env t) := by
  have hi : ∀ o, Stays (fun _ => True) (Fe.Sonatina.evalInt env o) := fun o => by
    rw [evalInt_eq]; exact Stays.of_lift fun _ _ => trivial
  rcases ht with ⟨d, rfl⟩ | ⟨c, nz, z, rfl⟩ | ⟨s, d, cs, rfl⟩
  · exact Stays.of_pure ⟨d, rfl⟩
  · exact Stays.of_bind (hi c) fun _ _ => Stays.of_pure ⟨_, rfl⟩
  · refine Stays.of_bind (hi s) fun _ _ => Stays.of_bind (Stays.of_mapM (fun _ =>
      Stays.of_bind (hi _) fun _ _ => Stays.of_pure trivial) _) fun _ _ => ?_
    split
    · exact Stays.of_pure ⟨_, rfl⟩
    · exact Stays.of_stuck

/-- The edge-split laws of the machine IR, for equality, with the oracle's calls and the
    definedness invariant `BlockInv` of the input: the terminator law from `approx_runTerm` (a
    collapsed branch's condition is a word, by `term_defined` at the end of the input's
    statements, read through adequacy), and `BlockInv` along the input's blocks
    (`stepBlock_inv`, through adequacy). -/
theorem esLawsM {sig : Sigs} {syms : List String} {o : Oracle} (hoi : o.IntRet) (c : Ctx)
    (I : ExecutionEnv) {f : Func} (hwf : f.wf sig syms = true)
    (hv : (domTree f).valid f = true) (hs : ssa f (domTree f) = true) :
    ESLaws (MLang c I) (Rel.eq _) (orel o c I) f
      (fun s => BlockInv f (domTree f) (s.1, s.2.1, s.2.2.1)) where
  fund := Rel.eq_fund _
  term := by
    intro P ρ e e₁ e₂ e₂' prev id w w₂ w₂' b t' r' hinv hb he hbody hrel henv hst ht'
    have hw : w₂' = w₂ := hst
    subst w₂'
    have hee : e₂' = e₂ := henv
    subst hee
    -- The input's point after its statements.
    have h0 : PointInv f (domTree f) id 0 e₁ := by
      have := point_zero hwf hv hinv hb
      rw [enter_eq, show enterOpt e prev b = some e₁ from he] at this
      exact returns_lift_some this
    obtain ⟨y, hy, hym⟩ := gen_runBodyO hbody
    rcases y with _ | ⟨e₃, w₃⟩
    · cases hym
    simp only [mBOut, BOut.cont.injEq] at hym
    obtain ⟨he₃, hw₃⟩ := hym
    subst e₃
    subst w₃
    have hpi : PointInv f (domTree f) id b.body.length e₂' := by
      have ht := point_take hwf hoi c hb h0 b.body.length le_rfl
      rw [List.take_length] at ht
      exact ht I w _ _ hy
    obtain ⟨x', hx', rfl⟩ := ht'
    rcases termRel_kind hrel with ⟨rfl, hsucc⟩ | ⟨hk', hk⟩
    · -- The input's own terminator, with no targets: it ends as the output's.
      refine ⟨_, ⟨x', hx', rfl⟩, ?_⟩
      rcases x' with ex | ⟨n, w₃⟩
      · exact rfl
      cases n with
      | goto e₄ d =>
        exfalso
        obtain ⟨-, hd⟩ := returns_runTerm hpi.1.int _ I _ _ _ hx'
        rw [hsucc] at hd
        cases hd
      | done vs => exact ⟨(), trivial, Rel.forall₂_eq vs, rfl⟩
    · -- Both go on: targets by `approx_runTerm`, both in the world they started in.
      have hdef : ∀ op ∈ b.term.args, ∃ v, intVal e₂' op = some v := fun op hop => by
        obtain ⟨n, hn⟩ := term_defined hwf hs hb hinv.2.2.1 hpi op hop
        exact ⟨_, hn⟩
      have hA := approx_runTerm P (EnvSub.refl _) t' b.term hrel hdef I w₂ w₂ (WRel.refl _)
      obtain ⟨_, rfl, d', rfl⟩ := goto_stays e₂' hk' I w₂ _ hx'
      rw [hx'] at hA
      rcases hx : (runTerm e₂' b.term).exec I w₂ with _ | x <;> rw [hx] at hA
      · exact hA.elim
      obtain ⟨_, rfl, d, rfl⟩ := goto_stays e₂' hk I w₂ _ hx
      exact ⟨_, ⟨_, hx, rfl⟩, hA.1.2, (), trivial, rfl⟩
  inv := by
    rintro ⟨e, p, id, w⟩ ⟨e', p', id', w'⟩ hinv h
    obtain ⟨x, hx, hn⟩ := gen_stepBlock h
    rcases x with ex | ⟨n, w₁⟩
    · simp [mNext] at hn
    cases n with
    | done vs => simp [mNext] at hn
    | goto env d =>
      simp only [mNext, Cfg.Next.next.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hn
      exact stepBlock_inv hwf hv hoi c hinv I w _ _ hx

/-! ## `edge_split` is sound -/

theorem CallLe.eq_refl {F B S T : Type} {Y : Syn F B S T} {L : Lang Y} (C : CallRel L) :
    CallLe (Rel.eq L) C C := by
  intro ρ g vs' vs st' st o' hv hs hc
  obtain rfl := Rel.eqWith_vals hv
  have hs' : st' = st := hs
  subst hs'
  refine ⟨o', hc, .inr ?_⟩
  cases o' with
  | ret vs st => exact ⟨(), trivial, Rel.forall₂_eq vs, rfl⟩
  | halt x => exact rfl

theorem mFOut_inj {x y : Except (Exit World) (List Val × World)} (h : mFOut x = mFOut y) :
    x = y := by
  rcases x with e | ⟨vs, w⟩ <;> rcases y with e' | ⟨vs', w'⟩ <;>
    simp only [mFOut, reduceCtorEq, FOut.halt.injEq, FOut.ret.injEq] at h
  · rw [h]
  · rw [h.1, h.2]

/-- A per-function refinement of the shared layer, at the machine IR for equality, with calls
    by the oracle, gives link 4's `FuncRef`: the output's run in the output's world is the
    input's in that world, by adequacy both ways, and that is related to the input's run in the
    input's world by `FuncRef.refl` on the input (where the oracle's `Mono` and `IntRet` are
    used). -/
theorem FuncRef.of_gen {o : Oracle} (ho : Oracle.Mono o) (hoi : o.IntRet) (c : Ctx)
    {f' f : Func} (hf : f.machine = true)
    (h : ∀ I w args, IntVals args → ∀ out, ExecFuncO (MLang c I) (orel o c I) f' args w out →
      ExecFuncO (MLang c I) (orel o c I) f args w out) :
    FuncRef o c (some f') (some f) := by
  intro args hargs I w' w hw
  rcases h' : (runFuncO o c (some f') args).exec I w' with _ | r'
  · exact trivial
  obtain ⟨x, hx, hxm⟩ := gen_runFuncO (h I w' args hargs _ (runFuncO_gen h'))
  obtain rfl := mFOut_inj hxm
  have hrefl := FuncRef.refl ho hoi c hf args hargs I w' w hw
  rwa [hx] at hrefl

/-- An accepted edge split of a well-formed function to a machine function. -/
theorem edgeSplit_funcRef {sig : Sigs} {syms : List String} {o : Oracle} (ho : Oracle.Mono o)
    (hoi : o.IntRet) (c : Ctx) {f f' : Func} (hwf : f.wf sig syms = true)
    (h : checkEdgeSplit mSyn mPre f f' = true) : FuncRef o c (some f') (some f) := by
  have hpre := h
  simp only [checkEdgeSplit, mPre, Bool.and_eq_true] at hpre
  obtain ⟨⟨-, hv, hs⟩, -⟩ := hpre
  refine FuncRef.of_gen ho hoi c (Func.wf_machine hwf) fun I w args hargs out hx => ?_
  obtain ⟨out₀, h₀, hr⟩ := edgeSplit_sim h (esLangM c I) (CallLe.eq_refl _)
    (esLawsM hoi c I hwf hv hs) (ρ := ()) (Rel.forall₂_eq args) rfl
    (fun e env he hb => by
      have := entry_inv hwf hv he hargs
      rw [bind_eq_lift, show mBind {} f.params args = some env from hb] at this
      have h₀ := returns_lift_some (P := fun env => BlockInv f (domTree f) (env, none, e.id)) this
      exact h₀) hx
  rcases hr with ⟨x, _, hx⟩ | hr
  · exact hx.elim
  · rw [Rel.eqWith_fres hr]
    exact h₀

end Fe.Sonatina.Cfg

namespace Fe.Sonatina.Steps

/-- `edge_split` is sound: the check is the shared layer's at the machine IR. -/
theorem edgeSplit_stepSound : StepSound .edgeSplit :=
  StepSound.of_func fun _ _ _ _ c ho hoi _ _ _ _ _ hw h =>
    Cfg.edgeSplit_funcRef ho hoi c hw (by simp only [checkFunc, Bool.and_eq_true] at h; exact h.2)

end Fe.Sonatina.Steps
