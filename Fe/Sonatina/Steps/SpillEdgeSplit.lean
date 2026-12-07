import Fe.Sonatina.Steps.SpillSteps

/-!
# `edge_split` on `ExecSp`

The simulation of `Cfg/EdgeSplit.lean` against runs with havocs.  The output's block states are the
input's, entered from the block each predecessor stands for (`ESCtx.lab`), or a new block that only
jumps: the input stays put, and the new block's havocs are the input's before the block it jumps
to (`ExecSpBlocks.havoc_front`).  The statements of an input block are the output's, so they are
lifted by `ExecSpBody.refl_inv`, with the input's definedness invariant (`PointInv`) as the
invariant; the terminators are related by `approx_runTerm`.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps Fe.Sonatina.Cfg

section edgeSplit

variable {sig : Sigs} {syms : List String} {f f' : Func}

/-- The simulation of an edge split: the output at an input block, entered from the block its
    predecessor stands for, or at a new block that only jumps to the input's block, entered from
    its one predecessor. -/
def ESQ (f : Func) (X : ESCtx Block) (s' s : BState) : Prop :=
  s'.1 = s.1 ∧ BlockInv f (domTree f) s ∧
    ((X.orig s'.2.2 = true ∧ s.2.2 = s'.2.2 ∧ s'.2.1.bind X.lab = s.2.1) ∨
      ∃ q, X.split mSyn s'.2.2 s.2.2 = true ∧ X.predOf s'.2.2 = some q ∧ s'.2.1 = some q ∧
        s.2.1 = some q)

/-- What `checkEdgeSplit` accepts. -/
theorem edgeSplit_facts (hc : checkEdgeSplit mSyn mPre f f' = true) :
    f'.params = f.params ∧
      (∀ e', f'.blocks.head? = some e' → ∃ e, f.blocks.head? = some e ∧ e.id = e'.id) ∧
      (domTree f).valid f = true ∧ ssa f (domTree f) = true ∧
      ∀ ob ∈ f'.blocks, (ESCtx.of mSyn f f').blockOk mSyn ob = true := by
  simp only [checkEdgeSplit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hparams⟩, hentry⟩, hpre⟩, hblocks⟩ := hc
  refine ⟨hparams, fun e' he' => ?_, ?_, ?_, hblocks⟩
  · have h' : (mSyn.blocks f').head? = some e' := he'
    rw [h'] at hentry
    rcases hh : (mSyn.blocks f).head? with _ | e
    · rw [hh] at hentry; simp at hentry
    · rw [hh] at hentry
      dsimp only at hentry
      simp only [beq_iff_eq] at hentry
      exact ⟨e, hh, hentry⟩
  · simp only [mPre, Bool.and_eq_true] at hpre; exact hpre.1
  · simp only [mPre, Bool.and_eq_true] at hpre; exact hpre.2

/-- `edge_split` is a simulation on `ExecSp`. -/
theorem es_sim_sp (hwf : f.wf sig syms = true) (hc : checkEdgeSplit mSyn mPre f f' = true)
    {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) (hname : f'.name = f.name) :
    SimSp E Cl' Cl f' f (ESQ f (ESCtx.of mSyn f f')) := by
  obtain ⟨hparams, hentry, hvalid, hssa, hblocks⟩ := edgeSplit_facts hc
  rintro ⟨env', prev', b'⟩ ⟨env, prev, b⟩ ⟨hee, hinv, hpos⟩ inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out, hbody', hterm'⟩
  simp only at hee hinv hpos hob he' ⊢
  subst hee
  rw [hname] at hs₀'
  obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
  rcases hpos with ⟨horig, hbe, hprev⟩ | ⟨q, hsplit, hpred, rfl, rfl⟩
  · -- an input block: its statements, and its terminator slot by slot
    obtain rfl : b = b' := hbe
    subst hprev
    have hobid : ob.id = b := by simpa using List.find?_some hob
    have horig' := horig
    unfold ESCtx.orig at horig'
    obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp horig'
    have hok := hblocks ob (List.mem_of_find?_eq_some hob)
    obtain ⟨hbody, hphis, hterm⟩ := ESCtx.blockOk_orig hok
      (by show (ESCtx.of mSyn f f').B.find? ob.id = some ib; rw [hobid]; exact hib)
    have hib' : f.block? b = some ib := by
      have := ESCtx.find_B (Y := mSyn) f f' b
      rw [hib] at this
      exact this.symm
    have hibid : ib.id = b := by simpa using List.find?_some hib'
    have hterm : termRel ((ESCtx.of mSyn f f').tgt mSyn b) ob.term ib.term = true := by
      rw [← hibid]; exact hterm
    have hbody : ob.body = ib.body := hbody
    -- entering
    rw [enter_eq] at he'
    cases hen : enterOpt env' prev' ob with
    | none => rw [hen] at he'; simp [lift, stuck] at he'
    | some e =>
    rw [hen] at he'
    simp only [lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq,
      and_true] at he'
    subst he'
    obtain ⟨e₁, he₁, hr₁⟩ := ESCtx.enter_rel (L := MLang E.c E.I) (R := Rel.eq _)
      (Rel.eq_fund _) (ρ := ()) hphis (show env' = env' from rfl) prev' (show (MLang E.c E.I).enter env' prev' ob = some e from hen)
    have hex : (enter env' (prev'.bind (ESCtx.of mSyn f f').lab) ib).exec E.I w =
        some (.ok (e₁, w)) := by
      rw [enter_eq]
      have : enterOpt env' (prev'.bind (ESCtx.of mSyn f f').lab) ib = some e₁ := he₁
      rw [this]; simp [lift, Fe.M.exec_pure]
    have hr₁' : e = e₁ := hr₁
    subst hr₁'
    have hpi₀ : PointInv f (domTree f) b 0 e :=
      (point_zero hwf hvalid hinv hib') E.I w e w hex
    have hmach : ∀ s ∈ ib.body, s.inst.machine = true :=
      Func.machine_block (Func.wf_machine hwf) hib'
    -- the statements: the same, the input's point invariant along them
    let Inv : List Stmt → Env → Prop := fun ss e =>
      ∃ k, ib.body.drop k = ss ∧ k ≤ ib.body.length ∧ PointInv f (domTree f) b k e
    have hIE : ∀ ss e, Inv ss e → EnvInt e := fun _ _ ⟨_, _, _, hp⟩ => hp.1.int
    have hstep : ∀ s ss e vals, Inv (s :: ss) e → IntVals vals → s.dsts.length = vals.length →
        Inv ss ((s.dsts.zip vals).foldl bindStep e) := by
      rintro s ss e vals ⟨k, hk, hkle, hp⟩ hv hl
      have hlt : k < ib.body.length := by
        rcases Nat.lt_or_ge k ib.body.length with h | h
        · exact h
        · rw [List.drop_eq_nil_of_le h] at hk; cases hk
      have hsk : ib.body[k]? = some s := by
        rw [List.drop_eq_getElem_cons hlt] at hk
        simp only [List.cons.injEq] at hk
        rw [List.getElem?_eq_getElem hlt, hk.1]
      have hdk : ib.body.drop (k + 1) = ss := by
        rw [List.drop_eq_getElem_cons hlt] at hk
        simp only [List.cons.injEq] at hk
        exact hk.2
      exact ⟨k + 1, hdk, by omega, point_succ' hwf hib' hsk hp hv hl⟩
    rw [hbody] at hbody'
    obtain ⟨out_in, hbody_in, hres⟩ := ExecSpBody.refl_inv hcall Inv hIE hstep hbody' hmach w₀ hw₀
      ⟨0, rfl, Nat.zero_le _, hpi₀⟩
    have hbody_in : ExecSpBody E Cl f.name inh true e ib.body w₀ out_in := by
      rw [← hname]; exact hbody_in
    rcases out with ex | ⟨e₂, w₂''⟩
    · simp only at hterm'
      subst hterm'
      rcases hres with rfl | hres
      · exact Or.inl (.bodyExit hib' hex hs₀ hbody_in)
      · rcases out_in with ey | ⟨a, wa⟩
        · exact Or.inr ⟨ey, .bodyExit hib' hex hs₀ hbody_in, hres⟩
        · exact hres.elim
    · simp only at hterm'
      rcases hres with rfl | hres
      · exact Or.inl (.bodyExit hib' hex hs₀ hbody_in)
      rcases out_in with ey | ⟨e₂i, w₂⟩
      · exact hres.elim
      obtain ⟨⟨rfl, hI₂⟩, hw₂'⟩ := hres
      rw [hname] at hterm'
      obtain ⟨w₂', hs₂', hsf', hterm'⟩ := hterm'
      obtain ⟨w₂, hs₂, hsf, hw₂⟩ := WRel.slotHavoc
        (fun h => by rwa [Block.slotFree_eq hbody (termRel_memFree hterm)]) hw₂' hs₂' hsf'
      obtain ⟨k₂, hk₂, hk₂le, hpi₂⟩ := hI₂
      have hk2 : k₂ = ib.body.length := by
        have := List.drop_eq_nil_iff.mp hk₂; omega
      subst hk2
      have hdef : ∀ op ∈ ib.term.args, ∃ v, intVal e₂ op = some v := fun op hop => by
        obtain ⟨n, hn⟩ := term_defined hwf hssa hib' hinv.2.2.1 hpi₂ op hop
        exact ⟨_, hn⟩
      have happ := approx_runTerm ((ESCtx.of mSyn f f').tgt mSyn b) (EnvSub.refl e₂) ob.term
        ib.term hterm hdef
      have ht := happ E.I w₂' w₂ hw₂
      rw [hterm'] at ht
      rcases r' with ex | ⟨n', w₁'⟩
      · rcases hx : (runTerm e₂ ib.term).exec E.I w₂ with _ | (ey | ⟨n, w₃⟩)
        · rw [hx] at ht; exact ht.elim
        · rw [hx] at ht
          exact Or.inr ⟨ey, .termExit hib' hex hs₀ hbody_in hs₂ hsf hx, ht⟩
        · rw [hx] at ht; exact ht.elim
      · rcases hx : (runTerm e₂ ib.term).exec E.I w₂ with _ | (ey | ⟨n, w₃⟩)
        · rw [hx] at ht; exact ht.elim
        · rw [hx] at ht; exact ht.elim
        rw [hx] at ht
        obtain ⟨hn, hw₃⟩ := ht
        obtain ⟨rfl, hnok⟩ := runTerm_okQ e₂ ib.term E.I w₂ n w₃ hx
        have hok := (returns_runTerm hpi₂.1.int ib.term) E.I _ _ _ hx
        right
        cases n' with
        | goto e₃ d' =>
          cases n with
          | goto e₄ d =>
            simp only [NextTgt] at hn
            obtain ⟨⟨rfl, rfl⟩, htg⟩ := hn
            obtain ⟨-, hd⟩ := hok
            exact ⟨(_, some b, d), w₃, fun out h => .goto hib' hex hs₀ hbody_in hs₂ hsf hx h,
              ⟨rfl, blockInv_of_point hvalid hib' hinv.2.2.1 hpi₂ hd,
                ESCtx.pos_of_tgt horig htg⟩, hw₃⟩
          | done v => exact hn.elim
        | done v' =>
          cases n with
          | goto e₄ d => exact hn.elim
          | done v =>
            simp only [NextTgt] at hn
            subst hn
            exact ⟨w₃, .done hib' hex hs₀ hbody_in hs₂ hsf hx, hw₃, hok⟩
  · -- a new block, entered from its one predecessor: the input stays put
    have hs' := hsplit
    simp only [ESCtx.split, Bool.and_eq_true, Bool.not_eq_true'] at hs'
    obtain ⟨⟨hno, hobig⟩, hfind⟩ := hs'
    have hB' : (ESCtx.of mSyn f f').B'.find? b' = some ob := by
      rw [ESCtx.find_B']; exact hob
    rw [hB'] at hfind
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hfind
    obtain ⟨⟨hph, hbo⟩, hj⟩ := hfind
    have hph' : ob.phis = [] := hph
    have hbo' : ob.body = [] := hbo
    obtain ⟨d, hT, hdb⟩ : ∃ d, ob.term = .jump d ∧ d = b := by
      cases hT : ob.term with
      | jump d =>
        have : mSyn.jumpTo ob.term (· == b) = true := hj
        rw [hT] at this
        exact ⟨d, rfl, by simpa [mSyn] using this⟩
      | _ => have : mSyn.jumpTo ob.term (· == b) = true := hj; rw [hT] at this; simp [mSyn] at this
    subst hdb
    have henter : env₁' = env' := by
      rw [enter_eq] at he'
      have : enterOpt env' (some q) ob = some env' := by
        unfold enterOpt; rw [hph']; simp
      rw [this] at he'
      simp only [lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq,
        and_true] at he'
      exact he'.symm
    subst henter
    rw [hbo'] at hbody'
    obtain ⟨w1, hv, rfl⟩ := ExecSpBody.nil_inv hbody'
    simp only at hterm'
    obtain ⟨w₃', hs₂', -, hterm'⟩ := hterm'
    rw [hT] at hterm'
    simp only [runTerm, Fe.M.exec_pure, Option.some.injEq] at hterm'
    subst hterm'
    rw [hname] at hv hs₂'
    obtain ⟨wi, hvi, hw1⟩ := WRel.havoc hw ((hs₀'.trans hv.slot).trans hs₂')
    right
    exact ⟨(env₁', some q, d), wi, fun out h => ExecSpBlocks.havoc_front hvi h,
      ⟨rfl, hinv, Or.inl ⟨hobig, rfl, by simp [ESCtx.lab, hno, hpred]⟩⟩, hw1⟩

/-- A function an accepted `edge_split` check relates is simulated by the input. -/
theorem es_funcSim (hwf : f.wf sig syms = true) (hc : checkEdgeSplit mSyn mPre f f' = true)
    (E : SpEnv) (hname : f'.name = f.name) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl f' f R := by
  obtain ⟨hparams, hentry, hvalid, hssa, hblocks⟩ := edgeSplit_facts hc
  refine ⟨ESQ f (ESCtx.of mSyn f f'), fun Cl' Cl hcall =>
    ⟨hparams, es_sim_sp hwf hc hcall hname, fun entry' he' => ?_⟩⟩
  obtain ⟨e, hh, hid⟩ := hentry entry' he'
  refine ⟨e, hh, fun args hargs I w w₁ env hb => ?_⟩
  have hbi := (entry_inv hwf hvalid hh hargs) I w env w₁ hb
  refine ⟨rfl, hbi, Or.inl ⟨?_, hid, rfl⟩⟩
  have : (mSyn.block? f e.id).isSome = true :=
    List.find?_isSome.mpr ⟨e, List.mem_of_mem_head? hh, by simp [mSyn]⟩
  rw [ESCtx.orig, ESCtx.find_B, ← hid]
  exact this

theorem edgeSplit_stepSp : StepSp .edgeSplit :=
  StepSp.of_func fun _ _ _ E f _ s _ _ hw h hname => by
    simp only [Steps.checkFunc, Bool.and_eq_true] at h
    obtain ⟨R, hR⟩ := es_funcSim hw h.2 E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

end edgeSplit

end Fe.Sonatina
