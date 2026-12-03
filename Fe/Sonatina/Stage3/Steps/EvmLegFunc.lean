import Fe.Sonatina.Stage3.Steps.EvmLegWhy
import Fe.Sonatina.Stage3.Steps.EvmLegTerm

/-!
# EVM legalization, core tier: a function (`s3/s7a`)

`func_sim`: an accepted pair of functions is a `FuncSimConv` at the convention of the input's
function: from the output's run, block by block (`Sim`), the input's run.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem forall₂_find {P : HBlock → HBlock → Prop} (hid : ∀ a b, P a b → a.id = b.id) {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ P l' l → ∀ {b' : HBlock},
      l'.find? (·.id == id) = some b' → ∃ b, l.find? (·.id == id) = some b ∧ P b' b
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hi : (a'.id == id) = (a.id == id) := by rw [hid a' a hr]
    rw [hi] at hb
    cases hh : (a.id == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact forall₂_find hid hl hb

theorem F3_params {structs : List (String × List Ty)} {ps : List (Nat × Ty)} {as' as : List H.Val}
    (h : F3 (fun (p : Nat × Ty) a' a => a' = norm a ∧ a.fitsIn structs p.2 = true) ps as' as) :
    as' = as.map norm ∧ ps.length = as.length ∧ ∀ z ∈ ps.zip as, z.2.fitsIn structs z.1.2 = true := by
  induction h with
  | nil => exact ⟨rfl, rfl, fun z hz => by simp at hz⟩
  | cons hp _ ih =>
    refine ⟨by simp [hp.1, ih.1], by simp [ih.2.1], fun z hz => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hp.2
    · exact ih.2.2 z hz

theorem forall₂_head {P : HBlock → HBlock → Prop} (hid : ∀ a b, P a b → a.id = b.id) :
    ∀ {l' l : List HBlock}, List.Forall₂ P l' l → ∀ {b' : HBlock}, l'.head? = some b' →
      ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by simp at h
  | _ :: _, _ :: _, .cons hr _, _, h => by
    cases h
    exact ⟨_, rfl, hid _ _ hr⟩

/-- An accepted pair of functions: the output's run is the input's, at the input's convention. -/
theorem func_sim (hovf : OvfStep) {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv}
    {M : HModule} {f f' : HFunc}
    {m : List (Nat × Nat)} {T : List Nat} (hS : LegSpec M f f' m T) (hc : c.structs = M.structs)
    (hTy : FnTyIn c'.structs c.structs f)
    (g : String) (hK : K c' c I M g = kConv c' c I f) :
    FuncSimConv (K c' c I M) g (ExecFunc (HLang c I) M.func?) f' f := by
  intro C' hC w cl o' hpre ⟨e₀', env', he₀', hp', hr'⟩
  rw [hK] at hpre ⊢
  obtain ⟨hF3, hst⟩ := hpre
  have hU : DeclUnique f := hPre_declUnique hS.pre
  have hinj := hS.ren.inj
  have hblocks : List.Forall₂ (BlockPair c.structs M f.decls f (renId m) m T) f'.blocks f.blocks := by
    rw [hc]; exact hS.blocks
  have hD : ∀ b ∈ f.blocks, ∀ s ∈ b.body, ∀ d ∈ s.dsts,
      f.decls.lookup d.1 = some d.2 ∧ d.1 ∈ f.decls.map (·.1) := by
    intro b hb s hs d hd
    have hdec := decl_dst hb hs hd
    exact ⟨lookup_decl hU hdec, List.mem_map_of_mem (f := (·.1)) (show (d.1, d.2) ∈ f.decls from hdec)⟩
  let Q : (HLang c' I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ EnvT c.structs f.decls (renId m) e' e ∧ st' = st
  have sim : Sim2 (HLang c' I) (HLang c I) C' (ExecFunc (HLang c I) M.func?) f' f Q
      (fun o' o => (kConv c' c I f).post () cl o' o) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hE, hstt⟩ h₁
    subst hp
    subst hid
    have hst₁ : st₁' = st₁ := hstt
    subst hst₁
    obtain ⟨b', e₁', hb', he₁', hrest⟩ := h₁.parts
    obtain ⟨b, hb, hpair⟩ := forall₂_find (fun a b h => h.1) hblocks
      (show f'.blocks.find? (·.id == id) = some b' from hb')
    obtain ⟨hid', ⟨r, hbody, hr, ht, hndr⟩, hphis, hterm⟩ := hpair
    have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hbS : hSyn.block? f id = some b := hb
    have hb'm : b' ∈ f'.blocks := List.mem_of_find?_eq_some hb'
    obtain ⟨hphis_eq, hq⟩ := phisWhy_facts hphis
    have hdphi : ∀ φ ∈ b.phis, f.decls.lookup φ.dst = some φ.ty ∧ renId m φ.dst = φ.dst ∧
        φ.dst ∈ f.decls.map (·.1) := by
      intro φ hφ
      have hdec := decl_phi hbm hφ
      have hmem : φ.dst ∈ f'.ids := by
        have : ({ mapPhi (wop (renId m)) φ with ty := legalTy φ.ty } : Phi) ∈ b'.phis := by
          rw [hphis_eq]; exact List.mem_map_of_mem hφ
        exact ids_phi hb'm (φ := ({ mapPhi (wop (renId m)) φ with ty := legalTy φ.ty } : Phi)) this
      exact ⟨lookup_decl hU hdec, renId_fix (hS.fix _ hmem),
        List.mem_map_of_mem (f := (·.1)) (show (φ.dst, φ.ty) ∈ f.decls from hdec)⟩
    obtain ⟨e₁, he₁, hE₁⟩ := enter_wide hinj hE hphis_eq hq hdphi he₁'
    have hout : ∀ w ∈ b'.body, ∀ d ∈ w.dsts, d.1 ∉ m.map (·.1) :=
      fun w hw d hd => hS.fix d.1 (ids_dst hb'm hw hd)
    have hDb := hD b hbm
    rcases hrest with ⟨x, hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', hterm', rfl⟩
    · rcases body_sim hovf hcc hC hS.ren hTy.1 b.body b'.body [] r e₁' e₁ st₁' (.halt x) hbody hr ht hndr hout hDb
        (fun s hs => hTy.2 b hbm s hs) hE₁ (by intro p hp; simp at hp) hbody' with ⟨x', hx', hbi⟩ | ⟨x', hxx, hbi⟩ | ⟨_, _, _, hh, _⟩
      · exact .inl ⟨x', hx', .done (.bodyHalt hbS he₁ hbi)⟩
      · cases hxx
        exact .inr ⟨.halt x, .done (.bodyHalt hbS he₁ hbi), rfl⟩
      · cases hh
    · rcases body_sim hovf hcc hC hS.ren hTy.1 b.body b'.body [] r e₁' e₁ st₁' (.cont e₂' st₂') hbody hr ht hndr hout
        hDb (fun s hs => hTy.2 b hbm s hs) hE₁ (by intro p hp; simp at hp) hbody' with
        ⟨x', hx', hbi⟩ | ⟨x', hxx, _⟩ | ⟨e'₁, e₂, st₂, hcont, hE₂, hbi⟩
      · exact .inl ⟨x', hx', .done (.bodyHalt hbS he₁ hbi)⟩
      · cases hxx
      · cases hcont
        obtain ⟨rr, hrr, hrel⟩ := term_sim (I := I) hE₂ hterm hterm'
        have hti : (HLang c I).term e₂ st₂' (hSyn.term b) rr := hrr
        cases r' with
        | goto d' st₃' =>
          cases rr with
          | goto d st₃ =>
            obtain ⟨rfl, rfl⟩ := hrel
            exact .inr ⟨(e₂, some id, d', st₃'), ⟨rfl, rfl, hE₂, rfl⟩,
              fun o ho => .next (OneBlock.of_term hbS he₁ hbi hti) ho⟩
          | ret _ _ => exact hrel.elim
          | halt _ => exact hrel.elim
        | ret vs' st₃' =>
          cases rr with
          | ret vs st₃ =>
            obtain ⟨hst₃, hF⟩ := hrel
            exact .inr ⟨.ret vs st₃, .done (OneBlock.of_term hbS he₁ hbi hti), (), trivial, hst₃, hF⟩
          | goto _ _ => exact hrel.elim
          | halt _ => exact hrel.elim
        | halt x' =>
          cases rr with
          | halt x =>
            cases hrel
            exact .inr ⟨.halt x', .done (OneBlock.of_term hbS he₁ hbi hti), rfl⟩
          | goto _ _ => exact hrel.elim
          | ret _ _ => exact hrel.elim
  have hpar := F3_params hF3
  have hp'' : H.bindVals c'.structs {} f'.params cl.args' = some env' := hp'
  rw [hS.params] at hp''
  have hE₀ : EnvT c.structs f.decls (renId m) ({} : HEnv) {} :=
    fun x _ => ⟨by simp, fun v hv => by simp at hv⟩
  obtain ⟨env, hbind, hEnv⟩ := bindVals_input hinj hE₀ hpar.1 hpar.2.2 hpar.2.1
    (fun d hd => by
      have hdec := decl_param hd
      have hmem : (d.1, legalTy d.2) ∈ f'.params := by
        rw [hS.params]; exact List.mem_map_of_mem (f := fun p => (p.1, legalTy p.2)) hd
      exact ⟨lookup_decl hU hdec, renId_fix (hS.fix _ (ids_param (p := (d.1, legalTy d.2)) hmem)),
        List.mem_map_of_mem (f := (·.1)) (show (d.1, d.2) ∈ f.decls from hdec)⟩) hp''
  obtain ⟨e₀, he₀, hid₀⟩ := forall₂_head (fun a b h => h.1) hblocks he₀'
  obtain ⟨o, ho, hor⟩ := Sim2.run sim hr' (env, none, hSyn.bid e₀, cl.st) ⟨rfl, hid₀, hEnv, hst⟩
  exact ⟨o, ⟨e₀, env, he₀, hbind, ho⟩, hor⟩

end Fe.Sonatina.Stage3.Place.EvmLeg
