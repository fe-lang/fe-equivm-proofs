import Fe.Sonatina.Steps.SpillStepSound
import Fe.Sonatina.Steps.SpillSchemas
import Fe.Sonatina.Steps.GvnInsert

/-!
# `gvn_rewrite` on `ExecSp`

The checker (`GvnRewrite.lean`) adds the inserted phis to the input (`insPhis`) and checks the
rewrite from there in the schema checkers' `gvn` mode, whose simulation (`SF.sim_sp`) carries GVN's
classes and the inserted phis' terms as invariants of the run of the input with the phis (`f₁`).
`f₁` runs block for block as the input does (`insPhis_lock`): the same statements, calls and
worlds, in an environment that agrees with the input's on every value the input mentions and
binds the inserted phis besides (their results are no value of the input, `insOk`).  The two
compose (`FuncSimSpR.lock`).
-/

namespace Fe.Sonatina.Steps.Schemas

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

variable {sig : Sigs} {syms : List String}

/-- Two outcomes of statements alike: environments that agree, at one world, or one exit. -/
def AgreeOut (X : LSCtx) : Except (Exit World) (Env × World) → Except (Exit World) (Env × World) →
    Prop
  | .ok (a₁, w₁), .ok (a, w₂) => X.Agree a₁ a ∧ w₁ = w₂
  | .error x₁, .error x => x₁ = x
  | _, _ => False

/-- Statements run from agreeing environments, with the same calls and worlds, to agreeing
    environments. -/
theorem ExecSpBody.agree {X : LSCtx} {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat}
    {e₁ : Env} {ss : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh e₁ ss w out₁) (hv : ∀ s ∈ ss, ∀ a ∈ s.inst.args, X.inV a) :
    ∀ e, X.Agree e₁ e → ∃ out, ExecSpBody E Cl fn inh e ss w out ∧ AgreeOut X out₁ out :=
  match D with
  | .nil => fun e ha => ⟨_, .nil, ha, rfl⟩
  | .havoc hh h => fun e ha => by
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h hv e ha
    exact ⟨out, .havoc hh hout, hres⟩
  | .step (s := s) hc hr hk hb h => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hs o ho)] at hr
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h (fun s' hs' => hv s' (List.mem_cons_of_mem _ hs'))
      _ (hfold ▸ ha.fold _)
    exact ⟨out, .step hc hr hk (bind_exec_of hl) hout, hres⟩
  | .exit (s := s) hc hr => fun e ha => by
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hv s (List.mem_cons_self ..) o ho)] at hr
    exact ⟨_, .exit hc hr, rfl⟩
  | .clobber (s := s) hc hr hk => fun e ha => by
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hv s (List.mem_cons_self ..) o ho)] at hr
    exact ⟨_, .clobber hc hr hk, rfl⟩
  | .call (s := s) (args := args) hi ha' hws hdis hg hb h => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    simp only [hi, Inst.args] at hs
    rw [mapM_congr' fun a hm => (ev_congr_env (ha.opVal (hs a hm))).1] at ha'
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h (fun s' hs' => hv s' (List.mem_cons_of_mem _ hs'))
      _ (hfold ▸ ha.fold _)
    exact ⟨out, .call hi ha' hws hdis hg (bind_exec_of hl) hout, hres⟩
  | .callExit (s := s) (args := args) hi ha' hws hdis hg => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    simp only [hi, Inst.args] at hs
    rw [mapM_congr' fun a hm => (ev_congr_env (ha.opVal (hs a hm))).1] at ha'
    exact ⟨_, .callExit hi ha' hws hdis hg, rfl⟩

/-- The input with unused phis inserted runs block for block as the input. -/
theorem insPhis_lock {f : Func} {news : List (List Phi)} (h : insOk f news = true) (E : SpEnv)
    (Cl : SpCallRel) :
    Lock E Cl (insPhis f news) f
      (fun s₁ s => s₁.2 = s.2 ∧ (LSCtx.of f (insPhis f news)).Agree s₁.1 s.1) := by
  obtain ⟨hl, hn, _, _⟩ := insOk_spec h
  have hfresh : ∀ nw ∈ news, ∀ φ ∈ nw, (LSCtx.of f (insPhis f news)).fresh φ.dst = true := by
    intro nw hnw φ hφ
    show ((NatMap.ofList ((funcVars f).map (·, ()))).find? φ.dst).isNone = true
    rw [NatMap.find?_ofList, Option.isNone_iff_eq_none, List.lookup_eq_none_iff]
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    simp only [bne_iff_ne, ne_eq]
    intro hpe
    exact (hn nw hnw φ hφ).1 (hpe ▸ hu)
  rintro ⟨env₁, prev, b⟩ ⟨env, prev₀, b₀⟩ ⟨he, ha⟩ inh w r₁ ⟨ob, e₁, hob, hen, out₁, hbody, hterm⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  dsimp only at ha hob hen hbody hterm ⊢
  rcases insPhis_block hl b with ⟨h1, _⟩ | ⟨bk, nw, h1, hnw, h2⟩
  · rw [h1] at hob; cases hob
  rw [h2] at hob
  cases hob
  have hbm := List.mem_of_find?_eq_some h1
  obtain ⟨e, hen', ha₁⟩ := enter_of_approx (approx_enter_ins (hfresh nw hnw)
    (fun φ hφ p hp u hu => LSCtx.of_V (vars_phi hbm hφ hp hu)) ha prev) (WRel.refl w) hen
  obtain ⟨out, hbody', hres⟩ := ExecSpBody.agree hbody
    (fun s hs a ha' u hu => LSCtx.of_V (vars_stmt hbm hs ha' hu)) e ha₁
  rcases out₁ with x₁ | ⟨a₁, w₁⟩ <;> rcases out with x | ⟨a, w₂⟩ <;> simp only [AgreeOut] at hres
  · subst hres
    simp only at hterm
    subst hterm
    exact ⟨.error x₁, ⟨bk, e, h1, hen', _, hbody', rfl⟩, rfl⟩
  obtain ⟨ha₂, rfl⟩ := hres
  have ht := runTerm_congr bk.term fun o ho => ha₂.opVal fun u hu => LSCtx.of_V (vars_term hbm ho hu)
  simp only at hterm
  rw [ht, Fe.M.exec_bind] at hterm
  rcases hx : (runTerm a bk.term).exec E.I w₁ with _ | (x | ⟨n, w₂⟩) <;> rw [hx] at hterm
  · cases hterm
  · cases hterm
    exact ⟨.error x, ⟨bk, e, h1, hen', _, hbody', hx⟩, rfl⟩
  simp only [Fe.M.exec_pure, Option.some.injEq] at hterm
  subst hterm
  refine ⟨.ok (n, w₂), ⟨bk, e, h1, hen', _, hbody', hx⟩, ?_⟩
  obtain ⟨rfl, hq⟩ := runTerm_okQ a bk.term E.I w₁ n w₂ hx
  cases n with
  | goto e' d =>
    obtain rfl := hq e' d rfl
    exact ⟨rfl, rfl, ha₂⟩
  | done v => exact ⟨rfl, rfl⟩

/-- A `gvn_rewrite` step the checker accepts, in a context with the section's symbols (a deleted
    symbol instruction runs there): the output is simulated by the well-formed input. -/
theorem gvnRewrite_funcSim {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : checkGvnRewrite f ids s F = true)
    (E : SpEnv) (hc : E.c.Has syms) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl s.func f R := by
  unfold checkGvnRewrite gvnRewriteReject at h
  rcases ids with _ | is
  · simp at h
  rcases hG : F.gvn with _ | G
  · simp [hG] at h
  simp only [hG] at h
  split at h
  · simp at h
  split at h
  · simp at h
  generalize hp : gvnPrep f is s F G = P at h
  obtain ⟨ps, f₁, is₁, m⟩ := P
  simp only at h
  split at h
  · simp at h
  next hins =>
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hins
  have hal : aliasReject m f₁ (some is₁) s F = none := by
    cases hr : aliasReject m f₁ (some is₁) s F with
    | none => rfl
    | some r => rw [hr] at h; simp at h
  simp only [gvnPrep, Prod.mk.injEq] at hp
  obtain ⟨hps, hf₁, _, rfl⟩ := hp
  rw [hps] at hf₁
  subst hf₁
  obtain ⟨R, hR⟩ := aliasReject_funcSim (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))
    (insPhis_wf hwf hins) hal (fun h' => by cases h') E fun _ => hc
  obtain ⟨hl, -⟩ := insOk_spec hins
  refine ⟨fun s' s₀ => ∃ s₁, R s' s₁ ∧ s₁.2 = s₀.2 ∧ (LSCtx.of f (insPhis f ps)).Agree s₁.1 s₀.1,
    fun Cl' Cl hcall => ((hR Cl' Cl hcall).lock (insPhis_lock hins E Cl) rfl fun e₁ he₁ => ?_).funcSimSp⟩
  cases he : f.blocks.head? with
  | none =>
    exfalso
    unfold insPhis at he₁
    cases hb : f.blocks with
    | nil => rw [hb] at he₁; simp at he₁
    | cons x l => rw [hb] at he; cases he
  | some e =>
    obtain ⟨e₂, he₂, hid⟩ := insPhis_head hl he
    rw [he₁] at he₂
    cases he₂
    exact ⟨e, rfl, fun _ _ _ _ _ _ _ => ⟨by dsimp only; rw [hid], fun _ _ => rfl⟩⟩

theorem gvnRewrite_stepSp : StepSp .gvnRewrite :=
  StepSp.of_func fun _ _ _ E _ _ _ _ hE hw h _ => by
    obtain ⟨R, hR⟩ := gvnRewrite_funcSim hw (by simpa only [checkFunc] using h) E hE
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

theorem gvnRewrite_stepSound : StepSound .gvnRewrite := stepSound_of_stepSp gvnRewrite_stepSp

end Fe.Sonatina.Steps.Schemas
