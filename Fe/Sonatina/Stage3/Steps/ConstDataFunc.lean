import Fe.Sonatina.Stage3.Steps.ConstDataEntry

/-!
# A changed function (`s3/constdata`, stage 3)

`kOf`: the conventions of the functions of the input: a function with `constref` parameters is called with their addresses
(`ArgsRel`), every other one with related values.  `funcSim_changed`: the output of a changed function refines the input's at its
convention, block by block (`block_sim`), from the entry (`Inv.entry`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-! ## The conventions -/

/-- The convention of the callee `g`, by the parameter types the input declares it with: its `constref` parameters get addresses,
    a function without gets related values. -/
def kOf (c' c : H.Ctx) (I : ExecutionEnv) (cp : String → Option (List Ty)) (g : String) : Conv (Rel2.injW c' c I) :=
  match cp g with
  | some ps =>
    if ps.any hasRef then
      { pre := fun ρ cl => ArgsRel c' c ρ ps cl.args' cl.args ∧ StRelW ρ cl.st' cl.st
        rv := fun _ ρ₁ _ r => List.Forall₂ (ValRel ρ₁.inj) r.vals' r.vals }
    else Conv.id _
  | none => Conv.id _

theorem ArgsRel.forall₂ {c' c : H.Ctx} {ρ : InjW} :
    ∀ {ps : List Ty} {vs' vs : List H.Val}, ArgsRel c' c ρ ps vs' vs → ps.any hasRef = false →
      List.Forall₂ (ValRel ρ.inj) vs' vs
  | [], [], [], _, _ => .nil
  | [], [], _ :: _, h, _ => by simp [ArgsRel] at h
  | [], _ :: _, _, h, _ => by simp [ArgsRel] at h
  | _ :: _, [], _, h, _ => by simp [ArgsRel] at h
  | _ :: _, _ :: _, [], h, _ => by simp [ArgsRel] at h
  | T :: ps, v' :: vs', v :: vs, h, hr => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hr
    simp only [ArgsRel] at h
    refine .cons (ArgRel.valRel h.1 fun t ht => ?_) (ArgsRel.forall₂ h.2 hr.2)
    subst ht
    simp [hasRef] at hr

theorem ArgsRel.of_forall₂ {c' c : H.Ctx} {ρ : InjW} :
    ∀ {ps : List Ty} {vs' vs : List H.Val}, List.Forall₂ (ValRel ρ.inj) vs' vs → ps.any hasRef = false →
      vs'.length = ps.length → ArgsRel c' c ρ ps vs' vs
  | [], [], [], _, _, _ => trivial
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | T :: ps, v' :: vs', v :: vs, .cons hv hrest, hr, hl => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hr
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    refine ⟨ArgRel_of_ne (fun t ht => ?_) hv, ArgsRel.of_forall₂ hrest hr.2 hl⟩
    subst ht
    simp [hasRef] at hr
  | [], [], _ :: _, h, _, _ => by cases h
  | _ :: _, _ :: _, [], h, _, _ => by cases h

theorem callOk_of_table {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    (hC : CallLeConv (kOf c' c I fx.cx.calleeParams) C' C) : CallOk fx c' c I C' C where
  known g ps hps := by
    refine ⟨kOf c' c I fx.cx.calleeParams g, hC g, fun ρ cl h1 h2 => ?_, fun ρ ρ₁ cl r h => ?_⟩
    · unfold kOf
      rw [hps]
      by_cases hr : ps.any hasRef = true
      · simp only [hr, if_true]
        exact ⟨h1, h2⟩
      · simp only [hr, if_false]
        exact ⟨h1.forall₂ (by simpa using hr), h2⟩
    · unfold kOf at h
      rw [hps] at h
      by_cases hr : ps.any hasRef = true
      · simp only [hr, if_true] at h
        exact h
      · simp only [hr, if_false] at h
        exact h
  other g hn := by
    refine ⟨kOf c' c I fx.cx.calleeParams g, hC g, fun n ρ cl h1 h2 => ?_, fun ρ ρ₁ cl r h => ?_⟩
    · unfold kOf
      rw [hn]
      refine ⟨h1.forall₂ ?_, h2⟩
      simp [hasRef]
    · unfold kOf at h
      rw [hn] at h
      exact h

theorem kOf_rv {c' c : H.Ctx} {I : ExecutionEnv} {cp : String → Option (List Ty)} {g : String} {ρ ρ₁ : InjW}
    {cl : Call (HLang c' I) (HLang c I)} {r : Ret (HLang c' I) (HLang c I)} :
    (kOf c' c I cp g).rv ρ ρ₁ cl r ↔ List.Forall₂ (ValRel ρ₁.inj) r.vals' r.vals := by
  unfold kOf
  split
  · split <;> exact Iff.rfl
  · exact Iff.rfl

theorem kOf_pre {c' c : H.Ctx} {I : ExecutionEnv} {cp : String → Option (List Ty)} {g : String} {ps : List Ty}
    (hps : cp g = some ps) {ρ : InjW} {cl : Call (HLang c' I) (HLang c I)} (h : (kOf c' c I cp g).pre ρ cl)
    (hl : cl.args'.length = ps.length) : ArgsRel c' c ρ ps cl.args' cl.args ∧ StRelW ρ cl.st' cl.st := by
  unfold kOf at h
  rw [hps] at h
  by_cases hr : ps.any hasRef = true
  · simp only [hr, if_true] at h
    exact h
  · simp only [hr, if_false] at h
    exact ⟨ArgsRel.of_forall₂ h.1 (by simpa using hr) hl, h.2⟩

theorem bindVals_len {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) : ds.length = vs.length := by
  unfold H.bindVals at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  · cases h

/-! ## The blocks of the two functions -/

theorem block_pair : ∀ (l l' : List HBlock), l.map (·.id) = l'.map (·.id) → ∀ {id : Nat} {blk' : HBlock},
    l'.find? (·.id == id) = some blk' → ∃ blk, l.find? (·.id == id) = some blk ∧ (blk, blk') ∈ l.zip l'
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | b :: bs, b' :: bs', h, id, blk', hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hb : (b'.id == id) = true
    · simp only [List.find?_cons, hb] at hf
      cases hf
      refine ⟨b, ?_, by simp⟩
      simp only [List.find?_cons, h.1, hb]
    · simp only [List.find?_cons, hb] at hf
      obtain ⟨blk, hblk, hmem⟩ := block_pair bs bs' h.2 hf
      refine ⟨blk, ?_, by simp [hmem]⟩
      simp only [List.find?_cons, h.1, hb]
      exact hblk

theorem oneBlock_block {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : HFunc} {s : (HLang c I).BState}
    {n : Next (HLang c I)} (h : OneBlock (HLang c I) C f s n) : ∃ blk, f.block? s.2.2.1 = some blk := by
  cases h with
  | goto hb => exact ⟨_, hb⟩
  | ret hb => exact ⟨_, hb⟩
  | halt hb => exact ⟨_, hb⟩
  | bodyHalt hb => exact ⟨_, hb⟩

/-- What a block's walk starts from besides its forms: no locals, frozen ids that are the input's, and the reference parameters among
    them. -/
def StartOk (fx : Fx) (st : St) : Prop :=
  st.loc = [] ∧ (∀ q ∈ st.fz, fx.fresh q = false) ∧ ∀ p ∈ fx.refParams, p ∈ st.fz

/-- What the check of a changed function gives the simulation. -/
structure FuncFacts (fx : Fx) (S : St) (f f' : HFunc) : Prop where
  fx_f : fx.f = f
  fresh : ∀ x, fx.fresh x = !f.ids.contains x
  refs : fx.refParams = (org0Of f).map (·.1)
  hP : hPre f = true
  params : f'.params = f.params.map fun q => (q.1, paramOut q.2)
  ids : f.blocks.map (·.id) = f'.blocks.map (·.id)
  decls : fx.decls = f.decls
  final : Final fx S
  dyn : FinalDyn fx S
  org : ∀ p o, S.org.lookup p = some o → p ∈ fx.refParams →
    ∃ t, (p, Ty.constRef t) ∈ f.params ∧ o.ty = t ∧ o.root = .param p ∧ o.exp = .ok ⟨none, 0, [(p, 1)]⟩
  /-- The state each block's walk starts and ends in, by block id; the entry starts with no forms and a block with forms its
      predecessors end with. -/
  recs : ∃ stIn stOut : Nat → St,
    (∀ blk blk', (blk, blk') ∈ f.blocks.zip f'.blocks → BlockFacts fx S blk blk' (stIn blk.id) (stOut blk.id)) ∧
    (∀ e, f.blocks.head? = some e → (stIn e.id).lin = [] ∧ StartOk fx (stIn e.id)) ∧
    (∀ a d blk, f.block? a = some blk → (f.dom.reach.find? a).isSome = true → Steps.Edge f.skel a d →
      (∀ k l, (stIn d).lin.lookup k = some l → (stOut a).lin.lookup k = some l ∧ l.stable fx.refParams = true) ∧
        StartOk fx (stIn d))

theorem stableLin_lookup (fx : Fx) {l : List (Nat × Lin)} (hnd : (l.map (·.1)).Nodup) {k : Nat} {f : Lin}
    (h : (stableLin fx l).lookup k = some f) : l.lookup k = some f ∧ f.stable fx.refParams = true := by
  induction l with
  | nil => simp [stableLin] at h
  | cons a l ih =>
    obtain ⟨k₀, v⟩ := a
    have hnd2 : k₀ ∉ l.map (·.1) ∧ (l.map (·.1)).Nodup := List.nodup_cons.mp hnd
    by_cases hv : v.stable fx.refParams = true
    · have hs : stableLin fx ((k₀, v) :: l) = (k₀, v) :: stableLin fx l := by simp [stableLin, hv]
      rw [hs] at h
      by_cases hk : k = k₀
      · subst hk
        simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at h ⊢
        subst h
        exact ⟨rfl, hv⟩
      · have hkb : (k == k₀) = false := by simp [hk]
        simp only [List.lookup, hkb, Bool.false_eq_true, ite_false] at h ⊢
        exact ih hnd2.2 h
    · have hf : v.stable fx.refParams = false := by simpa using hv
      have hs : stableLin fx ((k₀, v) :: l) = stableLin fx l := by simp [stableLin, List.filter_cons, hf]
      rw [hs] at h
      have hk : k ≠ k₀ := by
        intro hk
        subst hk
        exact hnd2.1 (mem_keys_of_lookup (ih hnd2.2 h).1)
      have hkb : (k == k₀) = false := by simp [hk]
      simp only [List.lookup, hkb, Bool.false_eq_true, ite_false]
      exact ih hnd2.2 h

theorem lookup_stableLin (fx : Fx) {l : List (Nat × Lin)} {k : Nat} {f : Lin} (h : l.lookup k = some f)
    (hs : f.stable fx.refParams = true) : (stableLin fx l).lookup k = some f := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨k₀, v⟩ := a
    by_cases hk : k = k₀
    · subst hk
      simp only [List.lookup, beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      simp [stableLin, hs, List.lookup]
    · have hkb : (k == k₀) = false := by simp [hk]
      simp only [List.lookup, hkb, Bool.false_eq_true, ite_false] at h
      by_cases hv : v.stable fx.refParams = true
      · simp only [stableLin, List.filter, hv, List.lookup, hkb, Bool.false_eq_true, ite_false]
        exact ih h
      · have hf : v.stable fx.refParams = false := by simpa using hv
        simp only [stableLin, List.filter, hf]
        exact ih h

theorem Lin.stable_mono {l : Lin} {p q : List Nat} (h : l.stable p = true) (hsub : ∀ x ∈ p, x ∈ q) : l.stable q = true :=
  stable_iff.mpr fun t ht => hsub _ (stable_iff.mp h t ht)

/-- A block entered from another starts with forms of the other's, each stable. -/
theorem Inv.enter_block {fx : Fx} {c' c : H.Ctx} {S st st₂ : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    (h : Inv fx c' c S st ρ e' e σ' σ) (hlk : ∀ k l, st₂.lin.lookup k = some l → st.lin.lookup k = some l)
    (hstab : ∀ k l, st₂.lin.lookup k = some l → l.stable fx.refParams = true)
    (hkeys : ∀ k, (st.lin.lookup k).isSome = true → fx.fresh k = true) (hloc : st₂.loc = [])
    (hfz : ∀ q ∈ st₂.fz, fx.fresh q = false) (hrp : ∀ p ∈ fx.refParams, p ∈ st₂.fz) : Inv fx c' c S st₂ ρ e' e σ' σ where
  rel := h.rel
  kept := h.kept
  keptRev := h.keptRev
  hide := h.hide
  sub := h.sub
  org x o ho hg v hv := h.org x o ho (hg.imp id fun hx => by rw [hloc] at hx; cases hx) v hv
  agg x ty o ho hg v hv := h.agg x ty o ho (hg.imp id fun hx => by rw [hloc] at hx; cases hx) v hv
  lin :=
    { ok := fun k l' hl' v hv => h.lin.ok k l' (hlk k l' hl') v hv
      stable := fun k l' hl' => Lin.stable_mono (hstab k l' hl') hrp
      fresh := fun k hk hkz => by
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hk
        have := hkeys k (by rw [hlk k f hf]; rfl)
        rw [hfz k hkz] at this
        cases this
      params := h.lin.params
      rpfz := hrp }
  locFz x hx := by rw [hloc] at hx; cases hx

/-! ## Simulation against the module's own runs

The walk needs the output's calls to keep the blocks of the state they are called in; the module's own runs do (`depth_ext`), so a
function is simulated against the call relations that do. -/

section ext

variable {c' c : H.Ctx} {I : ExecutionEnv} {R : Rel2 (HLang c' I) (HLang c I)}

/-- `FuncSimConv` for the call relations that keep the blocks of the state a call is made in. -/
def FuncSimConvE (K : String → Conv R) (g : String) (C : CallRel (HLang c I)) (f' f : HFunc) : Prop :=
  ∀ C', CallExt C' → CallLeConv K C' C → ∀ ρ (cl : Call (HLang c' I) (HLang c I)) o', (K g).pre ρ cl →
    ExecFuncO (HLang c' I) C' f' cl.args' cl.st' o' → ∃ o, ExecFuncO (HLang c I) C f cl.args cl.st o ∧ (K g).ref ρ cl o' o

theorem FuncSimConv.toE {K : String → Conv R} {g : String} {C : CallRel (HLang c I)} {f' f : HFunc}
    (h : FuncSimConv K g C f' f) : FuncSimConvE K g C f' f := fun C' _ hC => h C' hC

/-- `ExecFunc.of_funcs_conv` for `FuncSimConvE`. -/
theorem ExecFunc.of_funcs_conv_ext {K : String → Conv R} {P P' : String → Option HFunc}
    (hP : ∀ g f', P' g = some f' → (K g).Dead ∨ ∃ f, P g = some f ∧ FuncSimConvE K g (ExecFunc (HLang c I) P) f' f) :
    CallLeConv K (ExecFunc (HLang c' I) P') (ExecFunc (HLang c I) P) := by
  have key : ∀ n, CallLeConv K (Depth (HLang c' I) P' n) (ExecFunc (HLang c I) P) := by
    intro n
    induction n with
    | zero => intro g ρ cl o' _ h; exact h.elim
    | succ n ih =>
      intro g ρ cl o' hpre ⟨f', hf', hx⟩
      rcases hP g f' hf' with hd | ⟨f, hf, hsim⟩
      · exact (hd ρ cl hpre).elim
      · obtain ⟨o, ho, hr⟩ := hsim _ (depth_ext n) ih ρ cl o' hpre hx
        exact ⟨o, ho.inline hf, hr⟩
  intro g ρ cl o' hpre h
  obtain ⟨n, hd⟩ := h.depth
  exact key n g ρ cl o' hpre hd

/-- `secRefinesIfH_of_conv` for `FuncSimConvE`. -/
theorem secRefinesIfH_of_convE {Q : ExecutionEnv → Prop} {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c')
    (hc : S.ctx = c) {R : ∀ I, Q I → Rel2 (HLang c' I) (HLang c I)}
    (K : ∀ I (hQ : Q I), String → Conv (R I hQ))
    (ρ₀ : ∀ I (hQ : Q I) (_ : World), (R I hQ).W)
    (hρ₀ : ∀ I (hQ : Q I) (w : World), (K I hQ S.entry).pre (ρ₀ I hQ w)
      ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ I (hQ : Q I) (out out₀ : H.Outcome), (R I hQ).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (∀ I hQ, (K I hQ g).Dead) ∨
      ∃ f, S.module.func? g = some f ∧
        ∀ I hQ, FuncSimConvE (K I hQ) g (ExecFunc (HLang c I) S.module.func?) f' f) :
    H.SecRefinesIf Q S S' := by
  subst hc' hc
  intro I w out hQ h
  have h' := execFunc_gen h
  rw [hentry] at h'
  have hC := ExecFunc.of_funcs_conv_ext (K := K I hQ) (P := S.module.func?) (P' := S'.module.func?)
    fun g f' hg => (hf g f' hg).imp (fun hd => hd I hQ) fun ⟨f, hfS, hsim⟩ => ⟨f, hfS, hsim I hQ⟩
  obtain ⟨o₀, h₀, hr⟩ := hC S.entry (ρ₀ I hQ w) ⟨[], H.State.init w, [], H.State.init w⟩ (.halt out)
    (hρ₀ I hQ w) h'
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact ⟨.ub, gen_execFunc h₀, .inl rfl⟩
  · exact ⟨.exhausted, gen_execFunc h₀, .inr (.inl rfl)⟩
  · cases o₀ with
    | ret _ _ => exact hr.elim
    | halt out₀ => exact ⟨out₀, gen_execFunc h₀, hres I hQ out out₀ hr⟩

end ext

section changed

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {S : St} {f f' : HFunc}

theorem funcSim_changed {g : String} (FF : FuncFacts fx S f f') (hps : fx.cx.calleeParams g = some (f.params.map (·.2)))
    (hsg : SecGood S'.ctx c fx.cx) (hcode : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail)
    (hfit : fx.cx.allowZeroFill = true → I.code.size < 2 ^ 256) (hsym : ∀ n, n ∉ fx.cx.blobs → S'.ctx.symbol n = c.symbol n)
    (C : CallRel (HLang c I)) : FuncSimConvE (kOf S'.ctx c I fx.cx.calleeParams) g C f' f := by
  intro C' hCE hC ρ₀ cl o' hpre ⟨e', env', he', hp', hr'⟩
  have hp'' : H.bindVals S'.ctx.structs {} (f.params.map fun q => (q.1, paramOut q.2)) cl.args' = some env' := by
    rw [← FF.params]; exact hp'
  obtain ⟨hargs, hst⟩ := kOf_pre hps hpre (by
    have := bindVals_len hp''
    simpa using this.symm)
  obtain ⟨env, hb⟩ := bind_entry hsg.structs hargs hp''
  have he'' : f'.blocks.head? = some e' := he'
  obtain ⟨e₀, he₀, he₀id⟩ : ∃ e₀, f.blocks.head? = some e₀ ∧ e₀.id = e'.id := by
    have := FF.ids
    cases hf : f.blocks with
    | nil =>
      rw [hf] at this
      cases hf' : f'.blocks with
      | nil => rw [hf'] at he''; cases he''
      | cons => rw [hf'] at this; simp at this
    | cons b bs =>
      cases hf' : f'.blocks with
      | nil => rw [hf'] at he''; cases he''
      | cons b' bs' =>
        rw [hf, hf'] at this
        rw [hf'] at he''
        cases he''
        exact ⟨b, rfl, (List.cons.inj this).1⟩
  obtain ⟨stIn, stOut, hBF, hentry, hedge⟩ := FF.recs
  have hbi := entry_inv FF.hP he₀ hb
  have hinv := Inv.entry (st₀ := stIn e₀.id) (hentry e₀ he₀).1 (hentry e₀ he₀).2.1 (hentry e₀ he₀).2.2.2 FF.fx_f FF.fresh FF.refs FF.hP FF.final FF.org hst hargs hp'' hb
  have W : WalkCtx fx S' c I C' C S :=
    { final := FF.final, dyn := FF.dyn, callExt := hCE, sg := hsg, code := hcode, fit := hfit, calls := callOk_of_table hC, sym := hsym }
  have sim : Sim2 (HLang S'.ctx I) (HLang c I) C' C f' f
      (fun s' s => ∃ ρ, InjW.le ρ₀ ρ ∧ s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ Inv fx S'.ctx c S (stIn s.2.2.1) ρ s'.1 s.1 s'.2.2.2 s.2.2.2 ∧
        BlockInv f c.structs s.1 s.2.1 s.2.2.1)
      (fun o' o => (kOf S'.ctx c I fx.cx.calleeParams g).post ρ₀ cl o' o) := by
    intro ⟨e'₁, prev', id', σ'₁⟩ ⟨e₁, prev, id, σ₁⟩ n' ⟨ρ, hle₀, hprev, hid, hinv, hbi⟩ h
    simp only at hprev hid hinv hbi
    subst hprev hid
    obtain ⟨blk', hb'⟩ := oneBlock_block h
    obtain ⟨blk, hb, hpair⟩ := block_pair f.blocks f'.blocks FF.ids hb'
    have BF := hBF blk blk' hpair
    have hid : blk.id = id' := by simpa using List.find?_some hb
    rw [hid] at BF
    rcases block_sim W FF.hP FF.decls hb hb' hbi.reach BF hinv hbi h with ⟨x, hx, hex⟩ | hout
    · exact .inl ⟨x, hx, hex⟩
    · right
      cases n' with
      | next t' =>
        obtain ⟨e'₂, p', d, σ'₃⟩ := t'
        obtain ⟨hp, ρ', e₂, σ₃, hle, hone, hinv₂, hbi₂⟩ := hout
        exact ⟨(e₂, some id', d, σ₃), ⟨ρ', InjW.le_trans hle₀ hle, hp, rfl,
          (hedge id' d blk hb hbi.reach hbi₂.2.2.2.1).elim fun hl ⟨hloc, hfz, hrp⟩ =>
            hinv₂.enter_block (fun k l h => (hl k l h).1) (fun k l h => (hl k l h).2)
              (fun k hk => BF.goodOut.final.ownedFresh k (BF.goodOut.linOwned k hk)) hloc hfz hrp, hbi₂⟩, fun o ho => .next hone ho⟩
      | done o'' =>
        cases o'' with
        | ret vs' σ'₃ =>
          obtain ⟨ρ', vs, σ₃, hle, hone, hv, hst₃⟩ := hout
          refine ⟨.ret vs σ₃, .done hone, ?_⟩
          show (kOf S'.ctx c I fx.cx.calleeParams g).post ρ₀ cl (.ret vs' σ'₃) (.ret vs σ₃)
          exact ⟨ρ', InjW.le_trans hle₀ hle, hst₃, kOf_rv.mpr hv⟩
        | halt x =>
          refine ⟨.halt x, .done hout, ?_⟩
          show (kOf S'.ctx c I fx.cx.calleeParams g).post ρ₀ cl (.halt x) (.halt x)
          exact rfl
  obtain ⟨o, ho, hres⟩ := sim.run hr' (env, none, e₀.id, cl.st)
    ⟨ρ₀, InjW.le_refl ρ₀, rfl, he₀id.symm, hinv, hbi⟩
  exact ⟨o, ⟨e₀, env, he₀, hb, ho⟩, hres⟩

end changed

end Fe.Sonatina.Stage3.Place.ConstData
