import Fe.Sonatina.Cfg.MergePath

/-!
# Merging and removing blocks is a refinement (`s3/merge`)

`merge_sim`: an accepted pair (`checkMerge`, `Cfg/MergeCheck.lean`) is a refinement, in any language
that has the laws of `MergeLang` and of edge split (`ESLaws`, at the relation `Rel.eqSub`: equal
values and states, the output's environment binds a subset of the input's).  The simulation relates
an output block entered from `q` to the input at the block that starts the path through the removed
blocks `q`'s slot leads to: the output enters the target `t` from `q`, the input from `last`.  The
output block's run is matched by the input's run of the path, then of the chain of blocks it stands
for.  `merge_funcSim` is the `FuncSim`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

section arrive

variable {L : Lang Y} {C : CallRel L} {f f' : F} {X : MCtx B}

/-- Entering the output's block `t` from `q` through the removed blocks of a path from `qlast`'s slot:
    the input enters its block `t` from `last`, at an environment that has the output's, and gets one
    that has the output's after the entry. -/
theorem arrive (hL : MergeLang L) (hF : (Rel.eqSub L).Fund)
    (hB : ∀ id, X.B.find? id = Y.block? f id)
    (hfresh : ∀ rb, Y.block? f (Y.bid rb) = some rb → removedFresh Y X f' rb = true)
    {e' E : L.Env} (hdom : DomOf Y f' e')
    (hle : ∀ (k : Nat) (v : L.V), e'[k]? = some v → E[k]? = some v)
    {st : L.St} {q qlast d last t : Nat} {hops : List (B × Nat)}
    (hpath : PathOK (Y := Y) X qlast d hops last t) (hedge : X.edgeOk Y q last t hops = true)
    {ob : B} (hob : X.B'.find? t = some ob) {e₁' : L.Env}
    (hen : L.enter e' (some q) ob = some e₁') :
    ∃ (ib : B) (E' e₁ : L.Env), X.B.find? t = some ib ∧
      phisAligned (Y.phis ob) (Y.phis ib) = true ∧
      (∀ (k : Nat) (v : L.V), e'[k]? = some v → E'[k]? = some v) ∧
      (∀ o, ExecBlocksO L C f (E', some last, t, st) o →
        ExecBlocksO L C f (E, some qlast, d, st) o) ∧
      L.enter E' (some last) ib = some e₁ ∧
      (∀ (k : Nat) (v : L.V), e₁'[k]? = some v → e₁[k]? = some v) := by
  obtain ⟨tb', tb, hf', hf, hal, hag, hok⟩ := X.edgeOk_spec (Y := Y) hedge
  rw [hob] at hf'
  obtain rfl := Option.some.inj hf'
  obtain ⟨Fits, hFits⟩ := hL.fits
  unfold Lang.enter at hen
  rcases hm : (Y.phis ob).mapM (fun φ => (some q) >>= Steps.inc φ >>= L.evalOp e') with _ | vs
  · rw [hm] at hen; simp at hen
  rw [hm] at hen
  simp only [Option.bind_eq_bind, Option.bind_some] at hen
  have hF₂ := mg_mapM_forall₂.1 hm
  have hagr := phisAgreeR_forall₂ hag
  have hds := phisAligned_dsts hal
  have hfits' := ((hFits e' _ vs).1 ⟨e₁', hen⟩).2
  rw [hds] at hfits'
  have hfit : List.Forall₂ (fun ψ v => Fits ψ.ty v) (Y.phis tb) vs := by
    rw [List.forall₂_map_left_iff] at hfits'
    exact hfits'
  have hevE : ∀ y v, L.evalOp e' y = some v → L.evalOp E y = some v := fun y v h => by
    obtain ⟨v₂, h₂, hv⟩ := hF.evalOp (ρ := ()) (Rel.eqSub_env_of (ρ := ()) hle) h
    have : v = v₂ := hv
    rw [this]; exact h₂
  have key : ∀ {ps' ps : List Phi} {vs : List L.V},
      List.Forall₂ (fun p' p => (Steps.inc p last).bind (resolveOp Y hops) = Steps.inc p' q) ps' ps →
      List.Forall₂ (fun φ' v => (some q) >>= Steps.inc φ' >>= L.evalOp e' = some v) ps' vs →
      List.Forall₂ (fun ψ v => ∃ x y, Steps.inc ψ last = some x ∧ resolveOp Y hops x = some y ∧
        L.evalOp E y = some v) ps vs := by
    intro ps' ps vs h
    induction h generalizing vs with
    | nil => intro h2; cases h2; exact .nil
    | @cons p' p ps' ps hag₁ _ ih =>
      intro h2
      cases h2 with
      | cons h2 h2s =>
        refine .cons ?_ (ih h2s)
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h2
        obtain ⟨y, hy, hv⟩ := h2
        rw [hy] at hag₁
        simp only [Option.bind_eq_some_iff] at hag₁
        obtain ⟨x, hx, hxy⟩ := hag₁
        exact ⟨x, y, hx, hxy, hevE y _ hv⟩
  have hdem := key hagr hF₂
  obtain ⟨E', hle', himp, hfin⟩ := path_run hL hFits hB hfresh hdom hpath hok hle hfit hdem (st := st)
  have hmap' : (Y.phis tb).mapM (fun φ => (some last) >>= Steps.inc φ >>= L.evalOp E') = some vs := by
    refine mg_mapM_forall₂.2 (hfin.imp fun ψ v h => ?_)
    obtain ⟨x, hx, hv⟩ := h
    simp only [Option.bind_eq_bind, Option.bind_some, hx]
    exact hv
  rw [hds] at hen
  obtain ⟨e₁, hb₁, henv⟩ := hF.bindV (ρ := ()) (Rel.eqSub_env_of hle') (Rel.forall₂_eq vs) hen
  refine ⟨tb, E', e₁, hf, hal, hle', himp, ?_, Rel.eqSub_env henv⟩
  unfold Lang.enter
  rw [hmap']
  simpa using hb₁

end arrive

/-! ## The relation of the simulation -/

section sim

variable {L : Lang Y}

/-- The output at the block `b'`, entered from `q` (or from nowhere), and the input at the first block
    of the path through the removed blocks from `qlast`'s slot that leads to `b'`: the output's
    environment defines only what the output defines and the input's has all its values. -/
def MQ (Y : Syn F B S T) (L : Lang Y) (X : MCtx B) (f' : F) : L.BState → L.BState → Prop :=
  fun s' s => DomOf Y f' s'.1 ∧ (∀ (k : Nat) (v : L.V), s'.1[k]? = some v → s.1[k]? = some v) ∧
    s'.2.2.2 = s.2.2.2 ∧
    ((s'.2.1 = none ∧ s.2.1 = none ∧ s.2.2.1 = s'.2.2.1) ∨
      ∃ q qlast last hops, s'.2.1 = some q ∧ s.2.1 = some qlast ∧
        X.chase Y X.fuel qlast s.2.2.1 = some (s'.2.2.1, last, hops) ∧
        X.edgeOk Y q last s'.2.2.1 hops = true)

theorem dom_enter (hL : MergeLang L) {f' : F} {e e₁ : L.Env} {p : Option Nat} {b : B}
    (h : L.enter e p b = some e₁) (hds : ∀ φ ∈ Y.phis b, defsB Y f' φ.dst = true)
    (hd : DomOf Y f' e) : DomOf Y f' e₁ := by
  unfold Lang.enter at h
  rcases hm : (Y.phis b).mapM (fun φ => p >>= Steps.inc φ >>= L.evalOp e) with _ | vals
  · rw [hm] at h; simp at h
  rw [hm] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  refine dom_bind hL h (fun d hd' => ?_) hd
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hd'
  exact hds φ hφ

end sim

section run

variable {L : Lang Y} [DecidableEq S]

/-- An accepted merging of blocks is a refinement, from equal arguments and states, with calls related by
    equality (the output's environment binding less), where the laws hold. -/
theorem merge_sim {f f' : F} (hc : checkMerge Y f f' = true) (hL : MergeLang L)
    (hF : (Rel.eqSub L).Fund) {C' C : CallRel L} (hC : CallLe (Rel.eqSub L) C' C)
    (hw : ESLaws L (Rel.eqSub L) C f fun _ => True)
    {args : List L.V} {st : L.St} {o' : L.FO} (h : ExecFuncO L C' f' args st o') :
    ∃ o, ExecFuncO L C f args st o ∧ ((∃ x, o = .halt x ∧ L.Excuse x) ∨ o' = o) := by
  simp only [checkMerge, removedFreshAll_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hparams⟩, hentry⟩, hfr⟩, hblocks⟩ := hc
  generalize hX : MCtx.of Y f f' = X at hfr hblocks
  have hB : ∀ id, X.B.find? id = Y.block? f id := fun id => by
    rw [← hX]; simp only [MCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]
  have hB' : ∀ id, X.B'.find? id = Y.block? f' id := fun id => by
    rw [← hX]; simp only [MCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]
  have hfresh : ∀ rb, Y.block? f (Y.bid rb) = some rb → removedFresh Y X f' rb = true :=
    fun rb hrb => hfr rb (Syn.block?_mem hrb)
  have hdsB : ∀ ob, ob ∈ Y.blocks f' → (∀ φ ∈ Y.phis ob, defsB Y f' φ.dst = true) ∧
      ∀ s ∈ Y.body ob, ∀ d ∈ Y.dsts s, defsB Y f' d.1 = true := fun ob hob => by
    refine ⟨fun φ hφ => ?_, fun s hs d hd => ?_⟩
    · simp only [defsB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact .inr ⟨ob, hob, .inl ⟨φ, hφ, rfl⟩⟩
    · simp only [defsB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact .inr ⟨ob, hob, .inr ⟨s, hs, d, hd, rfl⟩⟩
  have sim : Sim L C' C f' f (MQ Y L X f') Eq := by
    rintro ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ n' ⟨hdom, hle, hst, hq⟩ h₁
    simp only at hdom hle hst hq
    subst hst
    obtain ⟨ob, e₁', hob, hen, hrest⟩ := h₁.parts
    have hobid : Y.bid ob = b' := Syn.block?_bid hob
    have hob' : X.B'.find? b' = some ob := by rw [hB']; exact hob
    obtain ⟨hdφ, hdb⟩ := hdsB ob (Syn.block?_mem hob)
    obtain ⟨ib, ss, l, hib, hchain, hbody, hal, hterm⟩ := MCtx.blockOk_spec (hblocks ob (Syn.block?_mem hob))
    rw [hobid] at hib hterm
    have hibblk : Y.block? f b' = some ib := by rw [← hB]; exact hib
    have hibid : Y.bid ib = b' := Syn.block?_bid hibblk
    have hibblk' : Y.block? f (Y.bid ib) = some ib := by rw [hibid]; exact hibblk
    have hch := MCtx.chain_spec (Y := Y) hchain
    -- the input arrives at its block
    obtain ⟨pi, E', e₁, hle', himp, hen₁, hle₁⟩ : ∃ (pi : Option Nat) (E' e₁ : L.Env),
        (∀ (k : Nat) (v : L.V), e'[k]? = some v → E'[k]? = some v) ∧
        (∀ o, ExecBlocksO L C f (E', pi, b', st') o → ExecBlocksO L C f (e, p, b, st') o) ∧
        L.enter E' pi ib = some e₁ ∧ (∀ (k : Nat) (v : L.V), e₁'[k]? = some v → e₁[k]? = some v) := by
      rcases hq with ⟨hp', hp, hb⟩ | ⟨q, qlast, last, hops, hp', hp, hch₂, hedge⟩
      · subst hp' hp hb
        obtain ⟨hph, rfl⟩ := enter_none hL.toTunLang hen
        rw [hph] at hal
        have hph' : Y.phis ib = [] := List.length_eq_zero_iff.1 (phisAligned_length hal).symm
        exact ⟨none, e, e, hle, fun o ho => ho, enter_nil_phis hL.toTunLang hph', hle⟩
      · subst hp' hp
        obtain ⟨ib₂, E', e₁, hf₂, -, hle', himp, hen₂, hle₂⟩ :=
          arrive hL hF hB hfresh hdom hle (st := st') (MCtx.chase_spec hch₂) hedge hob' hen
        rw [hib] at hf₂
        obtain rfl := Option.some.inj hf₂
        exact ⟨some last, E', e₁, hle', himp, hen₂, hle₂⟩
    have hdom₁ : DomOf Y f' e₁' := dom_enter hL hen hdφ hdom
    have hdb' : ∀ s ∈ ss, ∀ d ∈ Y.dsts s, defsB Y f' d.1 = true := by rw [← hbody]; exact hdb
    have hhalt : ∀ {x : L.H}, ExecBodyO L C e₁ ss st' (.halt x) →
        ExecBlocksO L C f (e, p, b, st') (.halt x) := fun hh => by
      have := chain_halt hL.toTunLang hB hch hibblk' hen₁ hh
      rw [hibid] at this
      exact himp _ this
    -- the input's run of the chain, from the output's statements
    rcases hrest with ⟨x, hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
    · rw [hbody] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund hF hC () e₁ st' (Rel.eqSub_env_of hle₁) rfl
      rcases hbr with ⟨x', rfl, hx'⟩ | hbr
      · exact .inl ⟨x', hx', hhalt hbo⟩
      cases bo with
      | cont _ _ => simp [Rel.bres] at hbr
      | halt x' =>
        have hx : x = x' := hbr
        subst hx
        exact .inr ⟨_, hhalt hbo, rfl⟩
    · rw [hbody] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund hF hC () e₁ st' (Rel.eqSub_env_of hle₁) rfl
      rcases hbr with ⟨x', rfl, hx'⟩ | hbr
      · exact .inl ⟨x', hx', hhalt hbo⟩
      cases bo with
      | halt x => simp [Rel.bres] at hbr
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, -, he₂, hst₂⟩ := hbr
        have hst₂' : st₂' = st₂ := hst₂
        subst hst₂'
        obtain ⟨pl, el, stl, e₁l, hl, hel, hbl, hcont⟩ :=
          chain_run hL.toTunLang hB hch hibblk' hen₁ hbo
        have hdom₂ : DomOf Y f' e₂' := dom_body hL hbody' rfl hdb' hdom₁
        have hcont' : ∀ r, L.term e₂ st₂' (Y.term l) r → ∀ {o : L.FO},
            ExecNext L C f (Next.ofT (Y.bid l) e₂ r) o → ExecBlocksO L C f (e, p, b, st') o :=
          fun r hr o ho => by
            have := hcont r hr ho
            rw [hibid] at this
            exact himp _ this
        obtain ⟨r, hr, hrr⟩ := hw.term trivial hl hel hbl hterm he₂ rfl ht'
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hP, ρ₃, -, hst₃⟩ := hrr
            obtain ⟨last₂, hops₂, hch₂, hedge₂⟩ := MCtx.tgt_spec hP
            have hst₃' : st₃' = st₃ := hst₃
            subst hst₃'
            refine .inr ⟨(e₂, some (Y.bid l), d, st₃'), ⟨hdom₂, Rel.eqSub_env he₂, rfl,
              .inr ⟨b', Y.bid l, last₂, hops₂, rfl, rfl, hch₂, hedge₂⟩⟩, fun o ho => ?_⟩
            exact hcont' _ hr (o := o) ho
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, -, hvs, hst₃⟩ := hrr
            have hvs' := Rel.eqWith_vals hvs
            have hst₃' : st₃' = st₃ := hst₃
            subst hvs' hst₃'
            exact .inr ⟨_, hcont' _ hr (o := .ret vs' st₃') rfl, rfl⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x =>
            have hx : x' = x := hrr
            subst hx
            exact .inr ⟨_, hcont' _ hr (o := .halt x') rfl, rfl⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  rcases hh : (Y.blocks f).head? with _ | e₀
  · rw [hh] at hentry; simp at hentry
  rw [hh, he₀'] at hentry
  simp only [beq_iff_eq] at hentry
  rw [hparams] at hp'
  have hdom₀ : DomOf Y f' env' := by
    refine dom_bind hL hp' (fun d hd => ?_) (fun k v hk => by simp at hk)
    simp only [defsB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    exact .inl ⟨d, by rw [hparams]; exact hd, rfl⟩
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, Y.bid e₀, st)
    ⟨hdom₀, fun k v hk => hk, rfl, .inl ⟨rfl, rfl, hentry⟩⟩
  exact ⟨o, ⟨e₀, env', hh, hp', ho⟩, hor⟩

/-- Where the laws hold for every call relation, an accepted merging of blocks is a `FuncSim` at
    equality with the output's environment binding less. -/
theorem merge_funcSim {f f' : F} (hc : checkMerge Y f f' = true) (hL : MergeLang L)
    (hF : (Rel.eqSub L).Fund) (hw : ∀ C, ESLaws L (Rel.eqSub L) C f fun _ => True) :
    FuncSim L (Rel.eqSub L) f' f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := merge_sim hc hL hF hC (hw C) h
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

end run

end Fe.Sonatina.Cfg
