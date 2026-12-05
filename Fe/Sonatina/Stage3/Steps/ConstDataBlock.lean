import Fe.Sonatina.Stage3.Steps.ConstDataWalk

/-!
# One block (`s3/constdata`, stage 3)

The output's phis and terminator are the input's with the final state's renaming applied (`checkEnds`): `phis_step` and `term_step`
relate them to the input's through the environment that reads each operand through the renaming (`vEnvS_rel`).  `block_sim` is one
block of the output against the input's: phis, body (`walkBody_sim`), terminator.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

section block

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {C : CallRel (HLang c I)}
  {S : St}

/-- The values of the operands, read through the final state's renaming, are related to the input's. -/
theorem vEnvS_rel {st : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ)
    (hF : Final fx S) {ops : List Operand} (hfr : ∀ o ∈ ops, ∀ x, o = .var x → fx.fresh x = false)
    (hno : ∀ o ∈ ops, ∀ x, o = .var x → (S.org.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true) :
    Fe.Sonatina.Cfg.EnvRel ρ.inj (vEnv S.subOp e' ops) e := by
  intro k v' hk
  obtain ⟨hmem, hval⟩ := vEnv_some hk
  simp only [St.subOp] at hval
  cases hl : S.sub.lookup k with
  | some op =>
    rw [hl] at hval
    exact hinv.sub k op hl v' hval
  | none =>
    rw [hl] at hval
    simp only [Option.getD_none] at hval
    have hk' : e'[k]? = some v' := hval
    have hnp : k ∉ fx.refParams := fun hp => by
      obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp (hF.paramsOrg k hp)
      have h2 := (hno _ hmem k rfl).1
      rw [ho₀] at h2
      cases h2
    exact hinv.kept k v' hk' (hfr _ hmem k rfl) hnp

theorem phiVals_rel {ρ : Inj} {e₁ e : HEnv} (hrel : Fe.Sonatina.Cfg.EnvRel ρ e₁ e) (prev : Option Nat) :
    ∀ (phis : List Phi) (vs' : List H.Val), phis.mapM (phiVal e₁ prev) = some vs' →
      ∃ vs, phis.mapM (phiVal e prev) = some vs ∧ List.Forall₂ (ValRel ρ) vs' vs
  | [], vs', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, vs', h => by
    simp only [List.mapM_cons] at h
    cases hp : phiVal e₁ prev φ with
    | none => simp [hp] at h
    | some v' =>
      cases hr : phis.mapM (phiVal e₁ prev) with
      | none => simp [hp, hr] at h
      | some ws' =>
        simp [hp, hr] at h
        subst h
        obtain ⟨ws, hws, hrel'⟩ := phiVals_rel hrel prev phis ws' hr
        have hv : ∃ v, phiVal e prev φ = some v ∧ ValRel ρ v' v := by
          cases prev with
          | none =>
            unfold phiVal at hp
            cases hp
          | some p =>
            have hp' : (φ.incoming.find? (·.2 == p)).bind (fun x => H.evalOp e₁ x.1) = some v' := hp
            show ∃ v, (φ.incoming.find? (·.2 == p)).bind (fun x => H.evalOp e x.1) = some v ∧ ValRel ρ v' v
            cases hf : φ.incoming.find? (·.2 == p) with
            | none => rw [hf] at hp'; cases hp'
            | some q =>
              obtain ⟨o, n⟩ := q
              rw [hf] at hp'
              simp only [Option.bind_some] at hp' ⊢
              cases o with
              | imm b n' =>
                simp only [H.evalOp, Option.some.injEq] at hp'
                subst hp'
                exact ⟨_, rfl, .int⟩
              | var x => exact hrel x v' hp'
        obtain ⟨v, hv1, hv2⟩ := hv
        exact ⟨v :: ws, by simp [List.mapM_cons, hv1, hws], .cons hv2 hrel'⟩


/-- The output's phis are the input's with the final state's renaming applied: entering the block from `prev` binds related values. -/
theorem phis_step (hstruct : S'.ctx.structs = c.structs) (hF : Final fx S) {st : St} {b b' : HBlock} {prev : Option Nat}
    {ρ : InjW} {e' e e'₁ : HEnv} {σ' σ : H.State} (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hlk : ∀ k, (st.lin.lookup k).isSome = true → k ∈ S.ids)
    (hphis : b'.phis = b.phis.map (mapPhi S.subOp))
    (hfr : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x → fx.fresh x = false)
    (hno : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x →
      (S.org.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true)
    (hds : ∀ φ ∈ b.phis, fx.fresh φ.dst = false ∧ ¬ S.erased φ.dst) (hfz : ∀ q ∈ st.fz, fx.fresh q = false)
    (hfzp : ∀ φ ∈ b.phis, φ.dst ∉ st.fz)
    (hout : (HLang S'.ctx I).enter e' prev b' = some e'₁) :
    ∃ e₁, (HLang c I).enter e prev b = some e₁ ∧ Inv fx S'.ctx c S st ρ e'₁ e₁ σ' σ := by
  rw [← enter_eq] at hout ⊢
  rw [enter_phiVals] at hout ⊢
  unfold phiVals at hout ⊢
  cases hv' : b'.phis.mapM (phiVal e' prev) with
  | none => rw [hv'] at hout; cases hout
  | some vs' =>
    rw [hv'] at hout
    simp only [Option.bind_some] at hout
    set ops : List Operand := b.phis.flatMap (·.incoming.map (·.1)) with hops
    have hmem : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, q.1 ∈ ops := fun φ hφ q hq => by
      simp only [hops, List.mem_flatMap, List.mem_map]
      exact ⟨φ, hφ, q, hq, rfl⟩
    have hev : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, H.evalOp e' (S.subOp q.1) = H.evalOp (vEnv S.subOp e' ops) q.1 :=
      fun φ hφ q hq => (vEnv_eval (fun _ _ => rfl) e' (hmem φ hφ q hq)).symm
    have hmap : (b.phis.map (mapPhi S.subOp)).mapM (phiVal e' prev) = b.phis.mapM (phiVal (vEnv S.subOp e' ops) prev) :=
      phiVals_mapOps (g := S.subOp) (e₁ := e') (e₂ := vEnv S.subOp e' ops) prev b.phis hev
    rw [hphis, hmap] at hv'
    have hrel := vEnvS_rel hinv hF (ops := ops)
      (fun o ho x hx => by
        obtain ⟨φ, hφ, q, hq, rfl⟩ : ∃ φ ∈ b.phis, ∃ q ∈ φ.incoming, q.1 = o := by simpa [hops] using ho
        exact hfr φ hφ q hq x hx)
      (fun o ho x hx => by
        obtain ⟨φ, hφ, q, hq, rfl⟩ : ∃ φ ∈ b.phis, ∃ q ∈ φ.incoming, q.1 = o := by simpa [hops] using ho
        exact hno φ hφ q hq x hx)
    obtain ⟨vs, hvs, hrelv⟩ := phiVals_rel hrel prev b.phis vs' hv'
    rw [hvs]
    simp only [Option.bind_some]
    have hdsts : b'.phis.map (fun phi => (phi.dst, phi.ty)) = b.phis.map (fun phi => (phi.dst, phi.ty)) := by
      rw [hphis]; simp [List.map_map, Function.comp_def, mapPhi]
    rw [hdsts] at hout
    obtain ⟨e₁, hb1, -⟩ := bindVals_relOn (structs := S'.ctx.structs) (P := fun _ => False) (ρ := ρ.inj) (e' := e') (e := e)
      (fun _ _ _ h => h.elim) hrelv hout
    rw [hstruct] at hb1
    refine ⟨e₁, hb1, hinv.bind_both hF hlk hstruct (InjW.le_refl ρ) hinv.rel hrelv hout hb1 ?_ hfz (H.State.Ext.refl _) ?_⟩
    · intro d hd
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hds φ hφ
    · intro q hq hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hfzp φ hφ hq

/-- The output's terminator is the input's with the final state's renaming applied. -/
theorem term_step {st : St} {b b' : HBlock} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {r' : TRes H.Val H.State H.Outcome} (hF : Final fx S) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ)
    (hterm : b'.term = b.term.mapOps S.subOp)
    (hfr : ∀ o ∈ b.term.ops, ∀ x, o = .var x → fx.fresh x = false)
    (hno : ∀ o ∈ b.term.ops, ∀ x, o = .var x → (S.org.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true)
    (hout : (HLang S'.ctx I).term e' σ' b'.term r') :
    ∃ r, (HLang c I).term e σ b.term r ∧ (Rel.injWWith c I (fun _ _ _ => True)).tres ρ r' r := by
  have hrel := vEnvS_rel hinv hF (ops := b.term.ops) hfr hno
  have hev : ∀ o ∈ b.term.ops, H.evalOp e' (S.subOp o) = H.evalOp (vEnv S.subOp e' b.term.ops) o :=
    fun o ho => (vEnv_eval (fun _ _ => rfl) e' ho).symm
  have hh : hTRes σ' (H.stepTerm I e' σ' b'.term) = some r' := hout
  rw [hterm, stepTerm_mapOps I σ' S.subOp b.term hev] at hh
  obtain ⟨r, hr, htres⟩ := hterm_relW (env := fun _ _ _ => True) hinv.rel hrel hh
  exact ⟨r, hr, htres⟩


/-- What the checker established of a pair of blocks: the walk's states before and after the body, the phis and terminator with the
    final renaming, and that the ids they read are the input's and not removed. -/
structure BlockFacts (fx : Fx) (S : St) (blk blk' : HBlock) (st_in st_out : St) : Prop where
  good : Good fx st_in
  goodOut : Good fx st_out
  extIn : st_in.Ext S
  extOut : st_out.Ext S
  walk : walkBody fx { st_in with fz := fzStart fx blk } blk.body blk'.body = .ok (st_out, [])
  phis : blk'.phis = blk.phis.map (mapPhi S.subOp)
  term : blk'.term = blk.term.mapOps S.subOp
  phiFr : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x → fx.fresh x = false
  phiNo : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x →
    (S.org.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true
  phiDst : ∀ φ ∈ blk.phis, fx.fresh φ.dst = false ∧ ¬ S.erased φ.dst
  termFr : ∀ o ∈ blk.term.ops, ∀ x, o = .var x → fx.fresh x = false
  termNo : ∀ o ∈ blk.term.ops, ∀ x, o = .var x → (S.org.lookup x).isNone = true ∧ (S.agg.lookup x).isNone = true
  stmts : ∀ s ∈ blk.body, (∀ d ∈ s.dsts, DstOk fx d.1) ∧ (∀ o ∈ s.inst.ops, ∀ x, o = .var x → fx.fresh x = false) ∧
    (∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → n ∉ fx.cx.blobs)
  /-- The statements bind distinct ids, none frozen where the walk starts (a phi's result or an id the block does not define). -/
  bodyFz : ∀ s ∈ blk.body, ∀ d ∈ s.dsts, d.1 ∉ fzStart fx blk
  bodyNd : (blk.body.flatMap fun s => s.dsts.map (·.1)).Nodup
  fzIn : st_in.fz = fzOf fx blk
  /-- No id is recorded as an integer where the block starts. -/
  intsIn : st_in.ints = []
  phiFz : ∀ φ ∈ blk.phis, φ.dst ∉ fzOf fx blk
  out : ∀ s' ∈ blk'.body, ∀ d ∈ s'.dsts, ¬ S.erased d.1

/-- Where the output's block goes, and where the input's goes with it. -/
def BlockOut (fx : Fx) (c' c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (S st_out : St) (ρ : InjW) (f : HFunc)
    (id : Nat) (e : HEnv) (σ : H.State) (prev : Option Nat) : Next (HLang c' I) → Prop
  | .next (e'₂, p', d, σ'₃) => p' = some id ∧ ∃ (ρ' : InjW) (e₂ : HEnv) (σ₃ : H.State), InjW.le ρ ρ' ∧
      OneBlock (HLang c I) C f (e, prev, id, σ) (.next (e₂, some id, d, σ₃)) ∧
      Inv fx c' c S st_out ρ' e'₂ e₂ σ'₃ σ₃ ∧ BlockInv f c.structs e₂ (some id) d
  | .done (.ret vs' σ'₃) => ∃ (ρ' : InjW) (vs : List H.Val) (σ₃ : H.State), InjW.le ρ ρ' ∧
      OneBlock (HLang c I) C f (e, prev, id, σ) (.done (.ret vs σ₃)) ∧ List.Forall₂ (ValRel ρ'.inj) vs' vs ∧ StRelW ρ' σ'₃ σ₃
  | .done (.halt x) => OneBlock (HLang c I) C f (e, prev, id, σ) (.done (.halt x))

/-- One block of the output against the input's: the phis, the body along the walk, the terminator. -/
theorem block_sim (W : WalkCtx fx S' c I C' C S) {f f' : HFunc} (hP : hPre f = true) (hfd : fx.decls = f.decls) {id : Nat} {blk blk' : HBlock}
    (hb : f.block? id = some blk) (hb' : f'.block? id = some blk') (hr : (f.dom.reach.find? id).isSome = true)
    {st_in st_out : St} (BF : BlockFacts fx S blk blk' st_in st_out) {prev : Option Nat} {ρ : InjW} {e' e : HEnv}
    {σ' σ : H.State} (hinv : Inv fx S'.ctx c S st_in ρ e' e σ' σ) (hbi : BlockInv f c.structs e prev id)
    {n' : Next (HLang S'.ctx I)} (h : OneBlock (HLang S'.ctx I) C' f' (e', prev, id, σ') n') :
    (∃ x, (HLang c I).Excuse x ∧ ExecBlocksO (HLang c I) C f (e, prev, id, σ) (.halt x)) ∨
      BlockOut fx S'.ctx c I C S st_out ρ f id e σ prev n' := by
  have hF := W.final
  have hwo : WalkOk fx S st_in := BF.good.walkOk hF W.dyn BF.extIn
  have hfzO : ∀ q ∈ st_out.fz, fx.fresh q = false := BF.goodOut.fzFresh
  -- the input's block entry, the body's relation, the end
  have common : ∀ {e'₁ : HEnv} {o' : BOut H.Val H.State H.Outcome}, (HLang S'.ctx I).enter e' prev blk' = some e'₁ →
      ExecBodyO (HLang S'.ctx I) C' e'₁ blk'.body σ' o' →
      ∃ e₁, (HLang c I).enter e prev blk = some e₁ ∧
        ((∃ x, (HLang c I).Excuse x ∧ OneBlock (HLang c I) C f (e, prev, id, σ) (.done (.halt x))) ∨
          (∃ x, ExecBodyO (HLang c I) C e₁ blk.body σ (.halt x) ∧ o' = .halt x) ∨
          ∃ (e₂ : HEnv) (e'₂ : HEnv) (σ₂ : H.State) (σ'₂ : H.State) (ρ' : InjW), InjW.le ρ ρ' ∧
            ExecBodyO (HLang c I) C e₁ blk.body σ (.cont e₂ σ₂) ∧ Inv fx S'.ctx c S st_out ρ' e'₂ e₂ σ'₂ σ₂ ∧
            o' = .cont e'₂ σ'₂) := by
    intro e'₁ o' hen hbody
    obtain ⟨e₁, hen₁, hinv₁⟩ := phis_step W.sg.structs hF hinv (fun k hk => BF.extIn.ids (BF.good.linOwned k hk)) BF.phis BF.phiFr BF.phiNo BF.phiDst
      BF.good.fzFresh (fun φ hφ hq => BF.phiFz φ hφ (BF.fzIn ▸ hq)) hen
    refine ⟨e₁, hen₁, ?_⟩
    have hpi := point_zero (I := I) hP hbi hb hen₁
    have hfzS : ({ st_in with fz := blk.phis.map (·.dst) ++ st_in.fz } : St) = { st_in with fz := fzStart fx blk } := by
      rw [BF.fzIn]; rfl
    have hinvW : Inv fx S'.ctx c S { st_in with fz := fzStart fx blk } ρ e'₁ e₁ σ' σ := by
      rw [← hfzS]
      exact hinv₁.fz_extend (fun q hq => by
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hq
          exact (BF.phiDst φ hφ).1)
        (fun k hk => hF.ownedFresh k (BF.extIn.ids (BF.good.linOwned k hk)))
    have hgW : Good fx { st_in with fz := fzStart fx blk } :=
      BF.good.with_start BF.good.linND BF.good.linOwned fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hq
          exact (BF.phiDst φ hφ).1
        · exact BF.good.fzFresh q (BF.fzIn ▸ hq)
    rcases walkBody_sim W hP hb hr hfd BF.stmts blk.body 0 rfl blk'.body { st_in with fz := fzStart fx blk } st_out ρ e'₁ e₁ σ' σ o'
      BF.walk hgW BF.bodyFz BF.bodyNd BF.extOut BF.out hpi
      ⟨fun x hx => absurd hx (by simp [BF.intsIn]), fun x hx => absurd hx (by simp [BF.intsIn])⟩ hinvW hbody with ⟨x, hx, hh⟩ | ⟨x, hh, ho⟩ | ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩
    · exact .inl ⟨x, hx, .bodyHalt hb hen₁ hh⟩
    · exact .inr (.inl ⟨x, hh, ho⟩)
    · exact .inr (.inr ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩)
  cases h with
  | goto hb₀ he hbody ht =>
    obtain rfl := Option.some.inj (hb₀.symm.trans hb')
    obtain ⟨e₁, hen₁, hres⟩ := common he hbody
    rcases hres with ⟨x, hx, hone⟩ | ⟨x, -, ho⟩ | ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩
    · exact .inl ⟨x, hx, .done hone⟩
    · cases ho
    · cases ho
      obtain ⟨r, hr₀, htres⟩ := term_step hF hinv₂ BF.term BF.termFr BF.termNo ht
      cases r with
      | goto d σ₃ =>
        obtain ⟨hdd, ρ'', hle', hst⟩ := htres
        subst hdd
        have hone : OneBlock (HLang c I) C f (e, prev, id, σ) (.next (e₂, some id, _, σ₃)) := .goto hb hen₁ hrun hr₀
        exact .inr ⟨rfl, ρ'', e₂, σ₃, InjW.le_trans hle hle', hone,
          hinv₂.world hF hfzO (by rw [(hTRes_goto ht).2]; exact H.State.Ext.refl _) hle' hst,
          oneBlock_inv hP hbi hone⟩
      | ret vs σ₃ => exact htres.elim
      | halt x => exact htres.elim
  | ret hb₀ he hbody ht =>
    obtain rfl := Option.some.inj (hb₀.symm.trans hb')
    obtain ⟨e₁, hen₁, hres⟩ := common he hbody
    rcases hres with ⟨x, hx, hone⟩ | ⟨x, -, ho⟩ | ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩
    · exact .inl ⟨x, hx, .done hone⟩
    · cases ho
    · cases ho
      obtain ⟨r, hr₀, htres⟩ := term_step hF hinv₂ BF.term BF.termFr BF.termNo ht
      cases r with
      | ret vs σ₃ =>
        obtain ⟨ρ'', hle', hv, hst⟩ := htres
        exact .inr ⟨ρ'', vs, σ₃, InjW.le_trans hle hle', .ret hb hen₁ hrun hr₀, hv, hst⟩
      | goto d σ₃ => exact htres.elim
      | halt x => exact htres.elim
  | halt hb₀ he hbody ht =>
    obtain rfl := Option.some.inj (hb₀.symm.trans hb')
    obtain ⟨e₁, hen₁, hres⟩ := common he hbody
    rcases hres with ⟨x, hx, hone⟩ | ⟨x, -, ho⟩ | ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩
    · exact .inl ⟨x, hx, .done hone⟩
    · cases ho
    · cases ho
      obtain ⟨r, hr₀, htres⟩ := term_step hF hinv₂ BF.term BF.termFr BF.termNo ht
      cases r with
      | halt y =>
        have hxy : _ = y := htres
        subst hxy
        exact .inr (.halt hb hen₁ hrun hr₀)
      | goto d σ₃ => exact htres.elim
      | ret vs σ₃ => exact htres.elim
  | bodyHalt hb₀ he hbody =>
    obtain rfl := Option.some.inj (hb₀.symm.trans hb')
    obtain ⟨e₁, hen₁, hres⟩ := common he hbody
    rcases hres with ⟨x, hx, hone⟩ | ⟨x, hh, ho⟩ | ⟨e₂, e'₂, σ₂, σ'₂, ρ', hle, hrun, hinv₂, ho⟩
    · exact .inl ⟨x, hx, .done hone⟩
    · have hxx : _ = x := (BOut.halt.inj ho)
      subst hxx
      exact .inr (.bodyHalt hb hen₁ hh)
    · cases ho

end block

end Fe.Sonatina.Stage3.Place.ConstData
