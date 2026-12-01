import Fe.Sonatina.Cfg.EdgeSplit
import Fe.Sonatina.Cfg.MInst
import Fe.Sonatina.Steps.Validate

/-!
# Edge split on the machine IR through the shared layer (`s3/slice2/SHARED.md` §1.6, §1.8)

Link 4's `edge_split` proved a second time, from the generic check and proof
(`Cfg/EdgeSplit.lean`), at the machine IR with the equality relation `Rel.eq`: values, states,
outcomes and environments equal.

- The edge-split laws (`esLangM`, `esLawsM`): the terminator law from link 4's `approx_runTerm`
  under the definedness invariant `BlockInv` (`Defined.lean`), which the collapse of a branch to a
  `jump` needs, read through adequacy; and `BlockInv` along the input's blocks.
- `checkEdgeSplit_eq`: link 4's check is the generic one at the machine IR, with the dominator
  tree and strict SSA as the check of the input alone.
- `FuncRef.of_gen`: a generic per-function refinement for equality, under the oracle's
  relation, gives link 4's `FuncRef`, through adequacy in both directions and `FuncRef.refl`.
- `edgeSplit_stepSound'`: `StepSound .edgeSplit`, the statement of `edgeSplit_stepSound`.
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

/-! ## The check, and link 4's statement -/

/-- The machine IR's check of the input alone: its dominator tree valid, and strict SSA on it. -/
def mPre (f : Func) : Bool := (domTree f).valid f && ssa f (domTree f)

theorem eraseDups_eq_nil {l : List Nat} : l.eraseDups = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a as => rw [List.eraseDups_cons]; simp

/-- A list whose duplicates are erased is one element exactly when it has that element and no
    other. -/
theorem eraseDups_eq_singleton {l : List Nat} {p : Nat} :
    l.eraseDups = [p] ↔ p ∈ l ∧ ∀ q ∈ l, q = p := by
  cases l with
  | nil => simp
  | cons a as =>
    rw [List.eraseDups_cons, List.cons.injEq, eraseDups_eq_nil, List.filter_eq_nil_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨Or.inl rfl, rfl, h⟩
    · rintro ⟨-, rfl, h⟩
      exact ⟨rfl, h⟩

theorem option_ext_some {x y : Option Nat} (h : ∀ p, x = some p ↔ y = some p) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some q => exact absurd ((h q).2 rfl) (by simp)
  | some p => exact ((h p).1 rfl).symm

/-- Link 4's one block with output slots to `n` is the generic one. -/
theorem predOf_eq (f f' : Func) (n : Nat) :
    (Steps.ESCtx.of f f').predOf n = (ESCtx.of mSyn f f').predOf n := by
  refine option_ext_some fun p => ?_
  rw [ESCtx.predOf_of]
  have key : ∀ q, q ∈ (((Steps.ESCtx.of f f').slots.filter (·.2 == n)).map (·.1)) ↔
      (q, n) ∈ (mSyn.blocks f').flatMap (fun b => (mSyn.succs (mSyn.term b)).map (mSyn.bid b, ·)) :=
    fun q => by
    show _ ↔ (q, n) ∈ (Steps.ESCtx.of f f').slots
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hm, hb⟩, rfl⟩
      simp only at hb
      subst hb
      exact hm
    · intro h
      exact ⟨(q, n), ⟨h, rfl⟩, rfl⟩
  have hE := eraseDups_eq_singleton (p := p)
    (l := ((Steps.ESCtx.of f f').slots.filter (·.2 == n)).map (·.1))
  simp only [key] at hE
  refine Iff.trans ?_ hE
  unfold Steps.ESCtx.predOf
  generalize (((Steps.ESCtx.of f f').slots.filter (·.2 == n)).map (·.1)).eraseDups = l
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

theorem lab_eq (f f' : Func) : (Steps.ESCtx.of f f').lab = (ESCtx.of mSyn f f').lab := by
  funext p
  simp only [Steps.ESCtx.lab, ESCtx.lab, predOf_eq]
  rfl

/-- The two `jump` matches are not unfolded by elaboration's definitional check (the rest is),
    so the parts of the check that hold one are equal by cases on the terminator. -/
theorem split_eq (f f' : Func) :
    (Steps.ESCtx.of f f').split = (ESCtx.of mSyn f f').split mSyn := by
  funext n t
  unfold Steps.ESCtx.split ESCtx.split
  rcases hb : (Steps.ESCtx.of f f').B'.find? n with _ | ⟨id, phis, body, term⟩
  · rw [show (ESCtx.of mSyn f f').B'.find? n = none from hb]; rfl
  · rw [show (ESCtx.of mSyn f f').B'.find? n = some ⟨id, phis, body, term⟩ from hb]
    cases term <;> rfl

theorem tgt_eq (f f' : Func) : (Steps.ESCtx.of f f').tgt = (ESCtx.of mSyn f f').tgt mSyn := by
  funext b t' t
  simp only [Steps.ESCtx.tgt, ESCtx.tgt, split_eq, predOf_eq]
  rfl

theorem phisOk_eq (f f' : Func) : ∀ ps' ps : List Phi,
    (Steps.ESCtx.of f f').phisOk ps' ps = (ESCtx.of mSyn f f').phisOk ps' ps
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p' :: ps', p :: ps => by
    simp only [Steps.ESCtx.phisOk, ESCtx.phisOk, Steps.ESCtx.phiOk, ESCtx.phiOk, lab_eq,
      phisOk_eq f f' ps' ps]
    rfl

theorem blockOk_eq (f f' : Func) :
    (Steps.ESCtx.of f f').blockOk = (ESCtx.of mSyn f f').blockOk mSyn := by
  funext b'
  rcases b' with ⟨id, phis, body, term⟩
  unfold Steps.ESCtx.blockOk ESCtx.blockOk
  simp only [tgt_eq, split_eq, phisOk_eq, predOf_eq]
  rcases hb : (Steps.ESCtx.of f f').B.find? id with _ | b
  · rw [show (ESCtx.of mSyn f f').B.find? (mSyn.bid ⟨id, phis, body, term⟩) = none from hb]
    cases term <;> rfl
  · rw [show (ESCtx.of mSyn f f').B.find? (mSyn.bid ⟨id, phis, body, term⟩) = some b from hb]
    rfl

/-- Link 4's edge-split check is the generic one at the machine IR. -/
theorem checkEdgeSplit_eq : Steps.checkEdgeSplit = Cfg.checkEdgeSplit mSyn mPre := by
  funext f f'
  simp only [Steps.checkEdgeSplit, Cfg.checkEdgeSplit, mPre, Bool.and_assoc, blockOk_eq]
  rw [show (mSyn.blocks f).head? = f.blocks.head? from rfl,
    show (mSyn.blocks f').head? = f'.blocks.head? from rfl]
  rcases f.blocks.head? with _ | e <;> rcases f'.blocks.head? with _ | e' <;> rfl

/-! ## Link 4's statement -/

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
    by the oracle, gives link 4's `FuncRef`: from `WRel`-related worlds, by `FuncRef.refl` on the
    output (where the oracle's `Mono` and `IntRet` are used) and adequacy both ways. -/
theorem FuncRef.of_gen {o : Oracle} (ho : Oracle.Mono o) (hoi : o.IntRet) (c : Ctx)
    {f' f : Func} (hf' : f'.machine = true)
    (h : ∀ I w args, IntVals args → ∀ out, ExecFuncO (MLang c I) (orel o c I) f' args w out →
      ExecFuncO (MLang c I) (orel o c I) f args w out) :
    FuncRef o c (some f') (some f) := by
  intro args hargs I w' w hw
  have hrefl := FuncRef.refl ho hoi c hf' args hargs I w' w hw
  rcases h' : (runFuncO o c (some f') args).exec I w' with _ | r'
  · exact trivial
  rw [h'] at hrefl
  rcases h'' : (runFuncO o c (some f') args).exec I w with _ | r''
  · rw [h''] at hrefl; simp [ResRel] at hrefl
  rw [h''] at hrefl
  obtain ⟨x, hx, hxm⟩ := gen_runFuncO (h I w args hargs _ (runFuncO_gen h''))
  obtain rfl := mFOut_inj hxm
  rw [hx]
  exact hrefl

/-- Link 4's `edgeSplit_sound` from the generic proof: an accepted edge split of a well-formed
    function to a machine function. -/
theorem edgeSplit_funcRef {sig : Sigs} {syms : List String} {o : Oracle} (ho : Oracle.Mono o)
    (hoi : o.IntRet) (c : Ctx) {f f' : Func} (hwf : f.wf sig syms = true)
    (hm' : f'.machine = true) (h : Steps.checkEdgeSplit f f' = true) :
    FuncRef o c (some f') (some f) := by
  rw [checkEdgeSplit_eq] at h
  have hpre := h
  simp only [Cfg.checkEdgeSplit, mPre, Bool.and_eq_true] at hpre
  obtain ⟨⟨-, hv, hs⟩, -⟩ := hpre
  refine FuncRef.of_gen ho hoi c hm' fun I w args hargs out hx => ?_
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

/-- `edge_split` is sound, by the shared layer: the statement of `edgeSplit_stepSound`. -/
theorem edgeSplit_stepSound' : StepSound .edgeSplit := by
  intro syms O M I fs hM hc o c _ ho hoi _ name
  rw [stepOut, Module.update_func?]
  cases hg : M.func? name with
  | none => exact FuncRef.none o c
  | some g =>
    have hgw := Module.wf_func hM hg
    dsimp only [Option.map]
    rcases stepOut_func hc hg with hr | ⟨s, _, hr, _, _, hw', hck⟩
    · rw [hr]; exact FuncRef.refl ho hoi c (Func.wf_machine hgw)
    · rw [hr]
      exact edgeSplit_funcRef ho hoi c hgw (Func.wf_machine hw')
        (by simp only [checkFunc, Bool.and_eq_true] at hck; exact hck.2)

/-- The two theorems have one statement: this is `rfl` only if their types are the same. -/
example : @edgeSplit_stepSound' = @edgeSplit_stepSound := rfl

end Fe.Sonatina.Cfg
