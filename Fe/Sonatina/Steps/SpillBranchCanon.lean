import Fe.Sonatina.Steps.SpillStepSound

/-!
# `branch_canonicalize` and `branch_conditions` on `ExecSp`

The output has the input's blocks; the simulation (`BR`, `BranchCanonSound.lean`) relates the
output and the input at the same block entered from the same block.  In a block an output statement
steps with the same input statement (`ExecSpBody.step_map`), and the input steps alone through a
deleted `is_zero` (total on the words the definedness invariant gives, it leaves the world as it
was).  A peeled branch reads, in the input, the value of `is_zero^k c'`, which L2 unfolds at the
branch to `c'`'s value (`peel_sound`), so the terminators go to one target (`bc_term_approx`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

section bc

variable {sig : Sigs} {syms : List String} {f f' : Func}

theorem deletable_slot {OD : NatMap Def} {s : Stmt} (h : deletable OD s = true) :
    s.slotWrite = false := by
  unfold deletable at h
  split at h
  · next a u ty hi hd => simp [Stmt.slotWrite, hi, Inst.memDest]
  · cases h

/-- The input's statements write at an immediate address below `64` where the output's do: the
    deleted ones are `is_zero`s. -/
theorem bodyOk_slot {OD : NatMap Def} : ∀ (os is : List Stmt), bodyOk OD os is = true →
    is.any Stmt.slotWrite = true → os.any Stmt.slotWrite = true
  | [], [], _, h => by simp at h
  | [], s :: is, hok, h => by
    simp only [bodyOk, Bool.and_eq_true] at hok
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [deletable_slot hok.1] at h; cases h
    · exact bodyOk_slot [] is hok.2 h
  | _ :: _, [], hok, _ => by simp [bodyOk] at hok
  | s' :: os, s :: is, hok, h => by
    simp only [bodyOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, hok⟩ | ⟨hdel, hok⟩
    · simp only [List.any_cons, Bool.or_eq_true] at h ⊢
      exact h.imp_right (bodyOk_slot os is hok)
    · simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [deletable_slot hdel] at h; cases h
      · exact bodyOk_slot (s' :: os) is hok h

theorem termOk_memFree {X : BCtx} {t' t : Term} (h : X.termOk t' t = true) :
    t'.memFree = t.memFree := by
  unfold BCtx.termOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact termRel_memFree h
  · split at h
    · rfl
    · cases h

/-- An output block's statements against the input block's, from point `k`. -/
theorem bc_stmts_sp (hwf : f.wf sig syms = true) (F : BCFacts f f') {E : SpEnv}
    {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {fn : String} {inh : List Nat} {b : Nat}
    {blk : Block} (hb : f.block? b = some blk) {ob : Block} (hob : ob ∈ f'.blocks) :
    ∀ (is os : List Stmt) (k : Nat) (e' e : Env) (sl : Bool), blk.body.drop k = is →
      k ≤ blk.body.length → bodyOk (BCtx.of f f').OD os is = true → (∀ s ∈ os, s ∈ ob.body) →
      BMid f f' e' e b k → ∀ w' w, WRel w' w → ∀ out', ExecSpBody E Cl' fn inh sl e' os w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl e is w out ∧
          SpResV (fun e₂' e₂ => BMid f f' e₂' e₂ b blk.body.length) out' out
  | [], os, k, e', e, _, hd, hk, hok, _, hm, w', w, hw, out', D => by
    have hkl : k = blk.body.length := by
      have := List.drop_eq_nil_iff.mp hd; omega
    subst hkl
    cases os with
    | nil =>
      obtain ⟨w1, hv, rfl⟩ := ExecSpBody.nil_inv D
      obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
      exact ⟨_, .havoc hvi .nil, Or.inr ⟨hm, hw1⟩⟩
    | cons _ _ => simp [bodyOk] at hok
  | s :: is, os, k, e', e, sl, hd, hk, hok, hin, hm, w', w, hw, out', D => by
    have hlt : k < blk.body.length := by
      rcases Nat.lt_or_ge k blk.body.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hd; cases hd
    have hsk : blk.body[k]? = some s := by
      rw [List.drop_eq_getElem_cons hlt] at hd
      simp only [List.cons.injEq] at hd
      rw [List.getElem?_eq_getElem hlt, hd.1]
    have hdk : blk.body.drop (k + 1) = is := by
      rw [List.drop_eq_getElem_cons hlt] at hd
      simp only [List.cons.injEq] at hd
      exact hd.2
    obtain ⟨hes, hds, hpi, hpu, hr⟩ := hm
    have hmach : s.inst.machine = true :=
      Func.machine_block (Func.wf_machine hwf) hb s (List.mem_of_getElem? hsk)
    -- the input's statement with its results
    have step_in : ∀ vals, IntVals vals → (s.inst.pure = true → pureVals e s.inst = some vals) →
        s.dsts.length = vals.length →
        PointInv f (domTree f) b (k + 1) ((s.dsts.zip vals).foldl bindStep e) ∧
          PureInv f (domTree f) b (k + 1) ((s.dsts.zip vals).foldl bindStep e) :=
      fun vals hiv hpv hl => ⟨point_succ' hwf hb hsk hpi hiv hl,
        pureInv_stmt hwf F.valid F.ssa hb hr hsk hpu hpv hl⟩
    -- the input alone through a deleted statement
    have deleted : deletable (BCtx.of f f').OD s = true →
        ∀ os', bodyOk (BCtx.of f f').OD os' is = true → (∀ s ∈ os', s ∈ ob.body) →
        ExecSpBody E Cl' fn inh sl e' os' w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl e (s :: is) w out ∧
          SpResV (fun e₂' e₂ => BMid f f' e₂' e₂ b blk.body.length) out' out := by
      intro hdel os' hok' hin' D'
      unfold deletable at hdel
      split at hdel
      · next a u ty hi hd =>
        simp only [Option.isNone_iff_eq_none] at hdel
        obtain ⟨n, hn⟩ : ∃ n, intVal e a = some (256, n) := by
          have := uses_defined hwf F.ssa hb hr (Nat.le_of_lt hlt) hpi a (by
            unfold usesAt; rw [hsk]; simp only [hi, Inst.args]; exact List.mem_singleton_self _)
          exact this
        have hpv : pureVals e s.inst = some [bool (n == 0)] := by
          rw [hi]; simp only [pureVals, hn, Option.map_some]
        have hx : (runInst E.c e s.inst).exec E.I w = some (.ok ([bool (n == 0)], w)) := by
          rw [runInst_pure E.c e _ (by rw [hi]; rfl), hpv]
          simp only [lift, Fe.M.exec_pure]
        have hsd := step_in [bool (n == 0)] (by simp [IntVals, bool, Val.isInt])
          (fun _ => hpv) (by rw [hd]; rfl)
        have hsub : EnvSub e' ((s.dsts.zip [bool (n == 0)]).foldl bindStep e) := by
          intro x v hxv
          rw [fold_get_not _ _ _ ?_]
          · exact hes x v hxv
          intro hxm
          rw [hd] at hxm
          simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
            List.mem_singleton] at hxm
          subst hxm
          have := hds _ (by rw [hxv]; rfl)
          have hdel' : (defsOf f').find? x = none := hdel
          rw [hdel'] at this; cases this
        obtain ⟨out, hout, hres⟩ := bc_stmts_sp hwf F hcall hb hob is os' (k + 1) e' _ sl hdk
          (by omega) hok' hin' ⟨hsub, hds, hsd.1, hsd.2, hr⟩ w' w hw out' D'
        have hsw : s.slotWrite = false := by simp [Stmt.slotWrite, hi, Inst.memDest]
        exact ⟨out, ExecSpBody.cons_quiet (fun g args h => by rw [hi] at h; cases h) hx
          (by rw [hd]; rfl) (by rw [hsw, Bool.not_false, Bool.and_true]; exact hout), hres⟩
      · cases hdel
    cases os with
    | nil =>
      simp only [bodyOk, Bool.and_eq_true] at hok
      exact deleted hok.1 [] hok.2 (fun _ h => nomatch h) D
    | cons s' os =>
      simp only [bodyOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨rfl, hok⟩ | ⟨hdel, hok⟩
      · -- the same statement on both sides
        have hsob : s' ∈ ob.body := hin s' (List.mem_cons_self ..)
        rw [← Stmt.mapOps_id s'] at D
        refine ExecSpBody.step_map (g := id) hcall (fun _ _ => rfl) hes hpi.1.int hmach
          (by simp only [Stmt.mapOps, Inst.mapOps_id]; exact hmach)
          (fun _ _ => rfl) (fun vals w₂' w₂ out'' hiv hl hret _ hw₂ D'' => ?_) hw D
        obtain ⟨-, hpv⟩ := hret _ fun o hoi => returns_runStmtO_pure hoi E.c hpi.1.int hmach
        have hsd := step_in vals hiv hpv hl
        exact bc_stmts_sp hwf F hcall hb hob is os (k + 1) _ _ _ hdk (by omega) hok
          (fun s hs => hin s (List.mem_cons_of_mem _ hs))
          ⟨EnvSub.fold hes _, fun k' hk' => by
            obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hk'
            rcases fold_get_cases _ _ _ _ hv' with ⟨x, hx, rfl, _⟩ | ⟨he, _⟩
            · exact out_stmt_def hob hsob (List.of_mem_zip hx).1
            · exact hds k' (by rw [he]; rfl), hsd.1, hsd.2, hr⟩ w₂' w₂ hw₂ out'' D''
      · exact deleted hdel (s' :: os) hok hin D

/-- The terminators of a block the check accepts: the output's goes where the input's does. -/
theorem bc_term_approx (hwf : f.wf sig syms = true) (F : BCFacts f f') {b : Nat} {blk : Block}
    (hb : f.block? b = some blk) {t' : Term} (ht : (BCtx.of f f').termOk t' blk.term = true)
    {e' e : Env} (hm : BMid f f' e' e b blk.body.length) :
    Approx (NextTgt (fun a c => a = e' ∧ c = e) fun d' d => d' = d) (runTerm e' t')
      (runTerm e blk.term) := by
  obtain ⟨hes, hds, hpi, hpu, hr⟩ := hm
  have hdef : ∀ op ∈ blk.term.args, ∃ v, intVal e op = some v := fun op hop => by
    obtain ⟨n, hn⟩ := term_defined hwf F.ssa hb hr hpi op hop
    exact ⟨_, hn⟩
  unfold BCtx.termOk at ht
  simp only [Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact Approx.mono (approx_runTerm _ hes t' blk.term ht hdef) fun n' n h => by
      cases n' <;> cases n <;> simp only [NextTgt] at h ⊢
      · exact ⟨h.1, by simpa using h.2⟩
      · exact h
  · split at ht
    · next c' a' b' cnd ta tb ht' =>
      have hmem := List.mem_of_find?_eq_some hb
      have hid : blk.id = b := by simpa using List.find?_some hb
      obtain ⟨vc, hvc⟩ := hdef cnd (by rw [ht']; exact List.mem_singleton_self _)
      have huse : UseAt f (domTree f) b blk.body.length cnd := by
        cases cnd with
        | var u =>
          intro d j hdef'
          have := (ssa_block F.ssa hmem (hid ▸ hr)).2.2 _ (by rw [ht']; exact List.mem_singleton_self _)
          rw [hid] at this
          have hU := UniqueDefs.of_ssa F.ssa
          rcases useOkE_sound_of_check (Func.wf_ids hwf) (ssa_euler F.ssa) this with hp | ⟨blk', hb', hph | ⟨j', hj', s', hs', hv'⟩⟩ |
            ⟨d', hne', ha', hdefd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            cases hU.fn (param_def hq) hdef'
          · rw [hb] at hb'; cases hb'
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            cases hU.fn (hid ▸ phi_def hmem hφ) hdef'
          · rw [hb] at hb'; cases hb'
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv'
            have := hU.fn (hid ▸ stmt_def hmem hs' hdd) hdef'
            simp only [Def.stmt.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            exact Or.inr ⟨rfl, hj'⟩
          · rcases definedIn_def hdefd with h' | ⟨j'', h'⟩
            · cases hU.fn h' hdef'
            · have := (Def.stmt.inj (hU.fn h' hdef')).1
              subst this
              exact Or.inl ⟨hne', ha'⟩
        | imm => trivial
      obtain ⟨v', hv', htg⟩ := peel_sound hwf F hb hr hpu _ cnd ta tb ht huse vc hvc
      rw [ht']
      unfold runTerm
      dsimp only
      rw [evalInt_eq, evalInt_eq, lift_bind, lift_bind, hvc]
      rcases hc' : intVal e' c' with _ | v''
      · exact Approx.stuck _
      · have := hes.intVal hc'
        rw [hv'] at this
        cases this
        rcases v' with ⟨_, x'⟩
        rcases vc with ⟨_, xc⟩
        exact Approx.pure ⟨⟨rfl, rfl⟩, htg.symm⟩
    · cases ht

/-- `BR` is a simulation of the input by the output of a `branch_canonicalize` check. -/
theorem bc_sim_sp (hwf : f.wf sig syms = true) (F : BCFacts f f') {E : SpEnv} {Cl' Cl : SpCallRel}
    (hcall : CallLift Cl' Cl) (hname : f'.name = f.name) : SimSpR E Cl' Cl f' f (BR f f') := by
  rintro ⟨env', prev', b⟩ ⟨env, prev, b₀⟩ hR inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out', hbody', hterm'⟩
  obtain ⟨hbb, hes, hds, hbi, hbp⟩ := hR
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨rfl, rfl⟩ := hbb
  simp only at hes hds hbi hbp hob he' ⊢
  have hobm := List.mem_of_find?_eq_some hob
  obtain ⟨ib, hib, _, hph, hbody, hterm⟩ := bc_block F hob
  have happ : Approx (fun e₁' e₁ => BMid f f' e₁' e₁ b 0) (enter env' prev' ob)
      (enter env prev' ib) := by
    rw [enter_eq, enter_eq]
    refine Approx.lift fun e₁' he₁' => ?_
    have he₁'' : enterOpt env' prev' ib = some e₁' := by
      unfold enterOpt at he₁' ⊢; rw [← hph]; exact he₁'
    obtain ⟨e₁, he₁, hes₁, hk⟩ := enterOpt_sub hes he₁''
    refine ⟨e₁, he₁, hes₁, fun k hk' => ?_,
      returns_lift_some (P := PointInv f (domTree f) b 0)
        (by rw [← he₁, ← enter_eq]; exact point_zero hwf F.valid hbi hib),
      returns_lift_some (P := PureInv f (domTree f) b 0)
        (by rw [← he₁, ← enter_eq]; exact pureInv_enter hwf F.valid F.ssa hbi hbp hib),
      hbi.2.2.1⟩
    rcases hk k hk' with h | h
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp h
      rw [← hph] at hφ
      exact defsOf_isSome (phi_def hobm hφ)
    · exact hds k h
  obtain ⟨e₁, hex, hmid₀⟩ := enter_of_approx happ hw he'
  obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
  obtain ⟨out, hbody_in, hres⟩ := bc_stmts_sp hwf F hcall hib hobm ib.body ob.body 0 env₁' e₁ true
    rfl (Nat.zero_le _) hbody (fun _ h => h) hmid₀ w₀' w₀ hw₀ out' hbody'
  have hbody_in : ExecSpBody E Cl f.name inh true e₁ ib.body w₀ out := by
    rw [← hname]; exact hbody_in
  have hs₀ : SlotHavoc E f.name inh w w₀ := by rw [← hname]; exact hs₀
  refine SimOut.of_body (fun ob out hb ha => spFrom_of_body hib hex hs₀ hb ha)
    (fun ob t w₁ hb ha => reach_of_body hib hex hs₀ hb ha) hbody_in hres
    (fun h => by
      unfold Block.slotFree at h ⊢
      rw [termOk_memFree hterm]
      cases hi : ib.body.any Stmt.slotWrite
      · rw [hi] at h; simp only [Bool.not_false, Bool.true_and] at h; simp [h]
      · simp [bodyOk_slot _ _ hbody hi])
    (by rcases out' with _ | ⟨_, _⟩ <;> exact hname ▸ hterm')
    fun e₂' e₂ w₂' w₂ r' hm hw₂ hr' => SimOut.of_term hw₂ (bc_term_approx hwf F hib hterm hm)
      hm.2.2.1.1.int (S := fun _ => True) (fun _ _ _ _ _ => trivial) (fun d' d hdd _ hd w₃ => ?_) hr'
  subst hdd
  obtain ⟨hes₂, hds₂, hpi₂, hpu₂, hr₂⟩ := hm
  exact ⟨(e₂, some b, d'), .refl _ _, rfl, hes₂, hds₂,
    blockInv_of_point F.valid hib hr₂ hpi₂ hd, fun pblk hp => by rw [hib] at hp; cases hp; exact hpu₂⟩

/-- A function a `branch_canonicalize` check accepts is simulated by the input. -/
theorem bc_funcSim (hwf : f.wf sig syms = true) (F : BCFacts f f') (E : SpEnv)
    (hname : f'.name = f.name) : ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl f' f R :=
  ⟨BR f f', fun Cl' Cl hcall => ⟨F.params, (bc_sim_sp hwf F hcall hname).simSp, fun entry' he' => by
    obtain ⟨e, he, hid⟩ := bc_head F he'
    refine ⟨e, he, fun args hargs I w w₁ env hb => ?_⟩
    have hbi := (entry_inv hwf F.valid he hargs) I w env w₁ hb
    have hfold := (returns_bind {} f.params args) I w env w₁ hb
    rw [hid]
    refine ⟨rfl, EnvSub.refl _, fun k hk => ?_, hbi, trivial⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    rw [hfold.2] at hv
    rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
    · exact defsOf_isSome (param_def (F.params ▸ (List.of_mem_zip hx).1))
    · simp at he₀⟩⟩

end bc

theorem branchCanon_stepSp : StepSp .branchCanonicalize :=
  StepSp.of_func fun _ _ _ E f _ s _ _ hw h hname => by
    simp only [checkFunc, Bool.and_eq_true] at h
    obtain ⟨R, hR⟩ := bc_funcSim hw (checkBranchCanon_facts h.2) E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

theorem branchConditions_stepSp : StepSp .branchConditions :=
  StepSp.of_func fun _ _ _ E f _ s _ _ hw h hname => by
    simp only [checkFunc, Bool.and_eq_true] at h
    obtain ⟨R, hR⟩ := bc_funcSim hw (checkBranchCanon_facts h.2) E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

theorem branchCanon_stepSound : StepSound .branchCanonicalize := stepSound_of_stepSp branchCanon_stepSp

theorem branchConditions_stepSound : StepSound .branchConditions :=
  stepSound_of_stepSp branchConditions_stepSp

end Fe.Sonatina.Steps
