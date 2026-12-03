import Fe.Sonatina.Cfg.AdceAlloc
import Fe.Sonatina.Cfg.AdceHSim

/-!
# Removing dead `alloca`s is a refinement at the block injection (`s3/adce2`)

`checkFunc_sound`: an `f'` that `AdceAlloc.checkFunc` accepts against `f` is a `FuncSim` of `f` at
`Rel.injSub`.  The simulation is `AdceHSim.adce_sim`'s with the world: `Q` carries the output's
`OutDef`, an extension `ρ'` of the world, the environments related by `EnvRel ρ'` (the output binds
a subset of the input's) and the states by `StRel ρ'`.  A kept statement is run by the input
through `ExecBodyO.fund` and `fundInjSub` (the world grows at an allocation both make); a removed
`alloca` is run by the input alone: it allocates (`StRel.alloc_right`: the world is the same, the
new block is outside the range of the bijection), binds a pointer to it to a value the output never
binds, and the relation holds again.  Nothing is asked of the input's definedness: an `alloca` has
no operand.
-/

namespace Fe.Sonatina.Cfg.AdceAlloc

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f' : HFunc}

/-- The input runs a removed `alloca`: a block, the pointer to it bound to the one result, which the
    output never binds. -/
theorem alloca_run {s : HStmt} (h : allocaOk c.structs s = true) (env : HEnv) (st : H.State) :
    ∃ d e₂ n fresh, s.dsts.map (·.1) = [d] ∧
      HStep c I env st s (.ok [.ptr st.blocks.size 0] (st.alloc .alloca n 1 fresh)) ∧
      H.bindVals c.structs env s.dsts [.ptr st.blocks.size 0] = some e₂ := by
  rcases s with ⟨dsts, inst⟩
  unfold allocaOk at h
  split at h
  · next d τ ty hd hinst =>
    simp only at hd hinst
    subst hd hinst
    cases hn : H.sizeOf c.structs H.sizeFuel ty with
    | none => simp [hn] at h
    | some n =>
      simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at h
      have hfit : (H.Val.ptr st.blocks.size 0).fitsIn c.structs τ = true := by
        cases τ <;> simp_all [gepDst, Val.fitsIn]
      refine ⟨d, env.insert d (H.Val.ptr st.blocks.size 0), n, List.replicate n 0, rfl,
        .alloca rfl hn ⟨le_refl 1, h.2⟩ (by simp), ?_⟩
      simp [H.bindVals, hfit]
  · cases h

/-- The input runs a run of removed `alloca`s: its environment still contains the output's, and the
    states are still related at the same world. -/
theorem drops_run {ρ : Inj} {st' : H.State} {e' : HEnv} (hod : OutD c I f' e') :
    ∀ (ds : List HStmt), (∀ d ∈ ds, RmAlloca c.structs f' d) → ∀ {e : HEnv} {st : H.State},
      EnvRel ρ e' e → StRel ρ st' st →
      ∃ e₂ st₂, ExecBodyO (HLang c I) C e ds st (.cont e₂ st₂) ∧ EnvRel ρ e' e₂ ∧ StRel ρ st' st₂
  | [], _, e, st, he, hs => ⟨e, st, .nil, he, hs⟩
  | s :: ds, hds, e, st, he, hs => by
    obtain ⟨hok, hfresh⟩ := hds s (List.mem_cons_self ..)
    obtain ⟨d, e₂, n, fresh, hd, hst, hbind⟩ := alloca_run (c := c) (I := I) hok e st
    have he₂ : EnvRel ρ e' e₂ := fun k v hk => by
      have hnot : k ∉ s.dsts.map (·.1) := fun hm => by
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hm
        rw [outDef_ids hod _ (hfresh dd hdd)] at hk
        cases hk
      rw [(DefinedH.bindVals_get hbind).1 k hnot]
      exact he k v hk
    obtain ⟨e₃, st₃, hrun, he₃, hs₃⟩ := drops_run hod ds
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) he₂ (hs.alloc_right .alloca n 1 fresh)
    exact ⟨e₃, st₃, .step hst hbind hrun, he₃, hs₃⟩

/-- A block's statements with removed `alloca`s: from the output's run, the input's run relates to
    it at an extension of the world. -/
theorem body_sim {C' : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C) :
    ∀ {out inp : List HStmt}, Merge (RmAlloca c.structs f') out inp →
      (∀ s ∈ out, ∀ d ∈ s.dsts, Defines hSyn f' d.1) →
      ∀ {ρ : Inj} {e' e : (HLang c I).Env} {st' st : (HLang c I).St}, OutD c I f' e' →
      EnvRel ρ e' e → StRel ρ st' st → ∀ {bo' : (HLang c I).BO},
      ExecBodyO (HLang c I) C' e' out st' bo' →
        ∃ bo, ExecBodyO (HLang c I) C e inp st bo ∧ (Rel.injSub c I).bref ρ bo' bo
  | _, _, .last hds, _, ρ, e', e, st', st, hod, he, hs, bo', h => by
    cases h
    obtain ⟨e₂, st₂, hrun, he₂, hs₂⟩ := drops_run (C := C) hod _ hds he hs
    exact ⟨_, hrun, .inr ⟨ρ, Inj.le_refl ρ, he₂, hs₂⟩⟩
  | _, _, .cons (ds := ds) (a := a) (out := out) (inp := inp) hds hm, hdef, ρ, e', e, st', st,
      hod, he, hs, bo', h => by
    have hF := fundInjSub c I
    obtain ⟨e₂, st₂, hdr, he₂, hs₂⟩ := drops_run (C := C) hod ds hds he hs
    rcases ExecBodyO.split (l₁ := [a]) (l₂ := out) h with
      ⟨x', rfl, h₁⟩ | ⟨e₁', st₁', h₁, h₂⟩
    · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e₂ st₂ he₂ hs₂
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inl ⟨x, rfl, hx⟩⟩
      · cases bo with
        | cont _ _ => exact hbr.elim
        | halt x => exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inr hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e₂ st₂ he₂ hs₂
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inl ⟨x, rfl, hx⟩⟩
      · cases bo with
        | halt x => exact hbr.elim
        | cont e₃ st₃ =>
          obtain ⟨ρ₃, hle₃, he₃, hs₃⟩ := hbr
          have hod₃ : OutD c I f' e₁' :=
            OutDef.body (rmLawsH c I) h₁ (fun s' hs' => hdef s' (by
              have : s' = a := by simpa using hs'
              subst this
              exact List.mem_cons_self ..)) hod
          obtain ⟨bo, hrun, hbr⟩ := body_sim hC hm
            (fun s' hs' => hdef s' (List.mem_cons_of_mem _ hs')) hod₃ he₃ hs₃ h₂
          exact ⟨bo, ExecBodyO.append hdr (ExecBodyO.append hbo hrun),
            Rel.bref_weaken hle₃ hbr⟩

end run

theorem blocks_find {structs : List (String × List Ty)} {f' : HFunc} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRm structs f') l' l → ∀ {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ BlockRm structs f' b' b
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {structs : List (String × List Ty)} {f' : HFunc} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRm structs f') l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-- An accepted pair is a refinement at the block injection, at every call relation. -/
theorem alloc_sim {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} (hs : Spec c.structs f f') :
    FuncSim (HLang c I) (Rel.injSub c I) f' f := by
  intro C C' hC ρ args' args st' st o' ha hst ⟨e₀', env', he₀', hp', hr'⟩
  have hF := fundInjSub c I
  have hL := rmLawsH c I
  have hdefB : ∀ b ∈ hSyn.blocks f', (∀ φ ∈ hSyn.phis b, Defines hSyn f' φ.dst) ∧
      ∀ s ∈ hSyn.body b, ∀ d ∈ hSyn.dsts s, Defines hSyn f' d.1 := fun b hb =>
    ⟨fun φ hφ => .inr ⟨b, hb, .inl (List.mem_map_of_mem hφ)⟩,
     fun s hs d hd => .inr ⟨b, hb, .inr ⟨s, hs, List.mem_map_of_mem hd⟩⟩⟩
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ OutD c I f' e' ∧ ∃ ρ', Inj.le ρ ρ' ∧ EnvRel ρ' e' e ∧ StRel ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q ((Rel.injSub c I).fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hod, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, hph, htm, hbody⟩ := blocks_find hs.blocks hob
    have hobm := List.mem_of_find?_eq_some hob
    have he₁'' : (HLang c I).enter e' p bb = some e₁' := by
      have hph' : hSyn.phis ob = hSyn.phis bb := hph
      unfold Lang.enter at he₁' ⊢
      rw [← hph']
      exact he₁'
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter he p bb he₁''
    have hod₁ : OutD c I f' e₁' := by
      unfold Lang.enter at he₁'
      rcases hm : (hSyn.phis ob).mapM (fun φ => p >>= Steps.inc φ >>= (HLang c I).evalOp e') with
        _ | vs
      · rw [hm] at he₁'; cases he₁'
      rw [hm] at he₁'
      refine OutDef.bind hL hod (fun d hd => ?_) he₁'
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact (hdefB ob hobm).1 φ hφ
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨bo, hbo, hbr⟩ := body_sim hC hbody (hdefB ob hobm).2 hod₁ hr₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := body_sim hC hbody (hdefB ob hobm).2 hod₁ hr₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
        have ht'' : (HLang c I).term e₂' st₂' ob.term r' := ht'
        rw [htm] at ht''
        obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht''
        have hod₂ : OutD c I f' e₂' := OutDef.body hL hb' (hdefB ob hobm).2 hod₁
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            exact .inr ⟨(e₂, some id, d', st₃), ⟨rfl, rfl, hod₂, ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), EnvRel.mono hle₃ he₂, hst₃⟩,
              fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  have hod₀ : OutD c I f' env' :=
    OutDef.bind hL (fun k _ => by simp) (fun d hd => .inl (List.mem_map_of_mem hd)) hp'
  have hp₂ : (HLang c I).bindV ∅ (hSyn.params f) args' = some env' := by
    show H.bindVals c.structs ∅ f.params args' = some env'
    rw [← hs.params]
    exact hp'
  obtain ⟨env, hp, henv⟩ := hF.bindV (hF.env_empty ρ) ha hp₂
  obtain ⟨e₀, hh, hid⟩ := blocks_head hs.blocks he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, hSyn.bid e₀, st)
    ⟨rfl, hid, hod₀, ρ, Inj.le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

theorem checkFunc_sound {structs : List (String × List Ty)} {f f' : HFunc}
    (h : checkFunc structs f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) : FuncSim (HLang c I) (Rel.injSub c I) f' f := by
  subst hc
  exact alloc_sim (checkFunc_spec h)

end Fe.Sonatina.Cfg.AdceAlloc
