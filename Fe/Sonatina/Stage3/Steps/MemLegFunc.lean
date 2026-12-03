import Fe.Sonatina.Stage3.Steps.MemLegBlock

/-!
# An accepted pair of functions (`s3/memleg2a`)

`memleg_funcSimAt`: every run of the output from related arguments and states is matched by a run
of the input, whose result relates (or which is `ub`).  The simulation of blocks (`Sim`) carries,
for the block states, either the function's start (nothing allocated yet, the input's entry
condition) or the invariant at the end of the block the run came from; one block is the
statements of `body_sim` and the terminator through `hterm_relW`.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem cfgOk_no_entry_edge {F : Func} (h : F.cfgOk = true) {e : Block}
    (he : F.blocks.head? = some e) {blk : Block} (hblk : blk ∈ F.blocks) {t : Nat}
    (ht : t ∈ blk.term.succs) : t ≠ e.id := by
  unfold Func.cfgOk at h
  rw [he] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := ((h.2 blk hblk).1 t ht).1
  simpa using this

theorem no_entry_edge {f : HFunc} (hP : hPre f = true) {e : HBlock} (he : f.blocks.head? = some e)
    {pblk : HBlock} (hp : pblk ∈ f.blocks) {t : Nat} (ht : t ∈ pblk.term.succs) : t ≠ e.id := by
  have := cfgOk_no_entry_edge (hPre_cfgOk hP) (skel_head f he) (List.mem_map_of_mem hp) (t := t)
    (by simpa [H.HBlock.skel, skel_succs] using ht)
  simpa [H.HBlock.skel] using this

section func

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and
    states, is matched by a run of `f` from them, whose result relates (or which is `ub`). -/
theorem memleg_funcSimAt (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    (C : CallRel (HLang c I)) : FuncSimAt (HLang c I) (Rel.injW c I) C f' f := by
  subst hc
  have hF := G.blocks
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧ ∃ w, InjW.le ρ w ∧ StRelW w st' st ∧
      ((p = none ∧ EnvM (keys0 f m) (m.rn) w.inj e' e ∧
          NoAgg ((aggDefs f).map (·.1)) e' ∧ BlockInv f c.structs e none b ∧
          ∃ e₀ : HBlock, f'.blocks.head? = some e₀ ∧ e₀.id = b) ∨
        ∃ pb pblk, p = some pb ∧ f.block? pb = some pblk ∧ b ∈ pblk.term.succs ∧
          Inv c f m w pb pblk.body.length e' e st' st)
  have sim : Sim (HLang c I) C' C f' f Q ((Rel.injW c I).fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp₀, hid, w, hρw, hstw, hq⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, fl, hbb, hspec, hfl, hflh⟩ := blks_find hF hob
    have hbb' : f.block? id = some bb := hbb
    have hobm : ob ∈ f'.blocks := List.mem_of_find?_eq_some hob
    have hkb := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hbb)
    have hkb' := Cfg.HFunc.blockIn hobm
    have hdst' : ∀ φ ∈ ob.phis, φ.dst ∈ f'.ids := hkb'.phiDst
    have hob' : f'.blocks.find? (·.id == id) = some ob := hob
    have hobid : ob.id = id := by simpa using List.find?_some hob'
    obtain ⟨e₁, hen₁, rest', r, hbo, hgeps, hldss, hsubr, hstart⟩ : ∃ e₁,
        (HLang c I).enter e p bb = some e₁ ∧
        ∃ (rest' : List HStmt) (r : Found),
          bodyOk c.structs f.decls (aggDefs f) m bb.body rest' = .ok r ∧
          (∀ g ∈ r.geps, g ∈ geps) ∧ (∀ x ∈ r.lds, x ∈ lds) ∧
            (∀ s' ∈ rest', ∀ d ∈ s'.dsts, d.1 ∈ f'.ids) ∧
          ∀ o₂ : BOut H.Val H.State H.Outcome,
            ExecBodyO (HLang c I) C' e₁' ob.body st₁' o₂ →
            ∃ e₂' st₂', ExecBodyO (HLang c I) C' e₂' rest' st₂' o₂ ∧
              Inv c f m w id 0 e₂' e₁ st₂' st₁ := by
      rcases hq with ⟨hp, henv, hna, hbinv, e₀, hhead, hid'⟩ | ⟨pb, pblk, hp, hpb, hd, hinv⟩
      · subst hp
        have hfl' : fl = true := hflh e₀ hhead hid'
        subst hfl'
        obtain ⟨e₁, hen₁, hrun⟩ := inv_entry G hbb' hspec.phis hdst' henv hna hbinv hstw he₁'
        obtain ⟨r, hbo, hg, hlg⟩ := hspec.body
        rw [ite_eq_left rfl] at hbo
        refine ⟨e₁, hen₁, ob.body.drop m.slots.length, r, hbo, hg, hlg,
          fun s' hs' d hd => hkb'.dsts s' (List.mem_of_mem_drop hs') d hd, fun o₂ hh => ?_⟩
        have hpre := hspec.pre rfl
        have hsplit : ob.body = slotStmts m.slots ++ ob.body.drop m.slots.length := by
          rw [← hpre]
          exact (List.take_append_drop _ _).symm
        rw [hsplit] at hh
        exact hrun hh
      · subst hp
        have hfl' : fl = false := by
          cases hf : fl with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨-, hh⟩ := hfl hf
            obtain ⟨e, he, -, hide⟩ := blks_head hF hh
            exact no_entry_edge G.hP he (List.mem_of_find?_eq_some hpb) hd
              (hobid.symm.trans hide)
        subst hfl'
        obtain ⟨e₁, hen₁, hinv₁⟩ := inv_enter G hpb hbb' hd hspec.phis hdst' hinv he₁'
        obtain ⟨r, hbo, hg, hlg⟩ := hspec.body
        rw [ite_eq_right (by simp)] at hbo
        exact ⟨e₁, hen₁, ob.body, r, hbo, hg, hlg, fun s' hs' d hd' => hkb'.dsts s' hs' d hd',
          fun o₂ hh => ⟨e₁', st₁', hh, hinv₁⟩⟩
    have hbody := fun (o₂ : BOut H.Val H.State H.Outcome)
        (hh : ExecBodyO (HLang c I) C' e₁' ob.body st₁' o₂) =>
      let ⟨e₂', st₂', hrun, hinv₂⟩ := hstart o₂ hh
      body_sim G hC hbb' bb.body 0 List.drop_zero rest' r hbo hgeps hldss hsubr w e₂' e₁
        st₂' st₁ o₂ hinv₂ hrun
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨b₀, hbo₀, hbr⟩ := hbody (.halt x') hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' hen₁ hbo₀)⟩
      cases b₀ with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb' hen₁ hbo₀), hbr⟩
    · obtain ⟨b₀, hbo₀, hbr⟩ := hbody (.cont e₂' st₂') hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' hen₁ hbo₀)⟩
      cases b₀ with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨w₂, hle₂, hinv₃⟩ := hbr
        have hinv₃' : Inv c f m w₂ id bb.body.length e₂' e₂ st₂' st₂ := by simpa using hinv₃
        have hk : KeysOps (bb.term.ops.flatMap Operand.ids) bb.term.ops :=
          fun o ho x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩
        have henvT := Inv.envTerm G hbb' hinv₃'
        have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂'
            (bb.term.mapOps (renOp (m.rn)))) = some r' := by
          rw [← hspec.term]
          exact ht'
        rw [stepTerm_mapOps I st₂' (renOp (m.rn)) bb.term
          (fun o ho => (evalOp_pull (hk o ho)).symm)] at ht''
        obtain ⟨r₀, hr, hrr⟩ := hterm_relW
          (env := Rel.envSub (L := HLang c I) fun w => ValRel w.inj) hinv₃'.stw
          henvT.pull ht''
        cases r' with
        | goto d' st₃' =>
          cases r₀ with
          | goto d st₃ =>
            obtain ⟨hdd, -⟩ := hrr
            have hst₃ : st₃ = st₂ := (hTRes_goto hr).2
            have hst₃' : st₃' = st₂' := (hTRes_goto ht').2
            have hsucc : d ∈ bb.term.succs := stepTerm_goto (hTRes_goto hr).1
            exact .inr ⟨(e₂, some id, d, st₃), ⟨rfl, hdd, w₂, InjW.le_trans hρw hle₂,
              by rw [hst₃, hst₃']; exact hinv₃'.stw,
              Or.inr ⟨id, bb, rfl, hbb', hsucc, by rw [hst₃, hst₃']; exact hinv₃'⟩⟩,
              fun o ho => .next (.goto hbb' hen₁ hbo₀ hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r₀ with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb' hen₁ hbo₀ hr), ρ₃,
              InjW.le_trans hρw (InjW.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r₀ with
          | halt x => exact .inr ⟨_, .done (.halt hbb' hen₁ hbo₀ hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  have hplain : ∀ d ∈ f.params, Plain (keys0 f m) (m.rn) d.1 := fun d hd =>
    G.plain (HFunc.param_mem hd) (HFunc.param_mem (G.params ▸ hd))
  have hp'' : H.bindVals c.structs {} f.params args' = some env' := by
    rw [← G.params]
    exact hp'
  obtain ⟨env, hpe, henv⟩ :=
    (EnvM.empty (keys0 f m) (m.rn) ρ.inj).bindVals c.structs hargs hplain hp''
  obtain ⟨e₀, hh, hbs₀, hid⟩ := blks_head hF he₀'
  have hna : NoAgg ((aggDefs f).map (·.1)) env' := by
    intro a ha
    rw [(bindVals_get hp').1 a (fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact G.repK p.1 (List.mem_append_left _ ha) (HFunc.param_mem hp))]
    simp
  have hbinv := entry_inv G.hP hh hpe
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st)
    ⟨rfl, hid, ρ, InjW.le_refl ρ, hst, Or.inl ⟨rfl, henv, hna, hbinv, e₀', he₀', hid⟩⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

end func

end Fe.Sonatina.Stage3.Place.MemLeg
