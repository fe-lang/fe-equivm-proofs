import Fe.Sonatina.Stage3.Steps.ConstDataTable
import Fe.Sonatina.Cfg.DefinedH

/-!
# The simulation along a block's walk (`s3/constdata`, stage 3)

`walkBody_sim`: the output's run of a block's body against the input's, statement by statement along the checker's walk
(`walkBody`): each statement of the input is matched by its window (`stmt_step`), after the address statements the walk takes
(`skip_step`).  The relation after each step is `Inv`; the input's operands are bound by the definedness invariant (`PointInv`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Stage3.Place.S11a
open Fe.Sonatina.Cfg.IntVars (IntVars intVars_bind)

/-! ## The ids the walk records as integers -/

/-- A `bin` that keeps no pointer's origin gives an integer, whatever its operands are. -/
theorem binVal_int_of_keepsPtr {st : H.State} {op : BinOp} (hk : op.keepsPtr = false) {x y v : H.Val}
    (h : H.binVal st op x y = some v) : ∃ bits n, v = .int bits n := by
  have hp : ∀ b o k pf, H.ptrBin op b o k pf = none := by
    intro b o k pf
    cases op <;> simp [BinOp.keepsPtr] at hk <;> simp [H.ptrBin]
  unfold H.binVal at h
  split at h
  · cases h
  · split at h
    · simp only [Option.some.injEq] at h
      exact ⟨_, _, h.symm⟩
    · simp only [hp, Option.getD_none, Option.some.injEq] at h
      exact ⟨_, _, h.symm⟩
    · simp only [hp, Option.getD_none, Option.some.injEq] at h
      exact ⟨_, _, h.symm⟩
    · simp only [Option.some.injEq] at h
      exact ⟨_, _, h.symm⟩
    · cases h

/-- The result of a statement the walk records as an integer is one in the input's run. -/
theorem bin_run_int {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {σ σ₁ : H.State} {op : BinOp} {a b : Operand} {d : Nat}
    {vs : List H.Val} (hk : op.keepsPtr = false) (hs : HStep c I e σ ⟨[(d, .int 256)], .base (.bin op a b)⟩ (.ok vs σ₁))
    (hb : H.bindVals c.structs e [(d, .int 256)] vs = some e₁) : ∃ n, e₁[d]? = some (.int 256 n) := by
  cases hs with
  | alloca hs' => simp at hs'
  | objAlloc hs' => simp at hs'
  | malloc hs' => simp at hs'
  | ok hi =>
    obtain ⟨⟨va, hea, hsa⟩, ⟨vb, heb, hsb⟩⟩ := bin_bound hi
    simp only [H.stepInst, hea, heb, hsa, hsb, ite_true] at hi
    rcases hv : H.binVal σ op va vb with _ | v
    · simp [hv] at hi
    · simp only [hv] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨bits, n, rfl⟩ := binVal_int_of_keepsPtr hk hv
      have hfit : (H.Val.int bits n).fitsIn c.structs (.int 256) = true := by
        unfold H.bindVals at hb
        split at hb
        · next hc => simpa using hc
        · cases hb
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hfit
      rw [bindVals_single_eq hb, hfit.1]
      exact ⟨n, by simp [insert_get]⟩

/-- The ids a statement records as integers: the result of a `bin` that keeps no pointer's origin. -/
theorem intIds_cases {s : HStmt} {x : Nat} (h : x ∈ intIds s) :
    ∃ d op a b, s = ⟨[(d, .int 256)], .base (.bin op a b)⟩ ∧ op.keepsPtr = false ∧ x = d := by
  rcases s with ⟨ds, inst⟩
  unfold intIds at h
  split at h
  · next _ d op a b heq =>
    cases heq
    by_cases hk : op.keepsPtr = true
    · simp [hk] at h
    · have hk' : op.keepsPtr = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ite_false, List.mem_singleton] at h
      exact ⟨d, op, a, b, rfl, hk', h⟩
  · simp at h

theorem intIds_keptIds {s : HStmt} {x : Nat} (h : x ∈ intIds s) : x ∈ keptIds s := by
  obtain ⟨d, op, a, b, rfl, -, rfl⟩ := intIds_cases h
  have : (⟨[(x, .int 256)], .base (.bin op a b)⟩ : HStmt).inst.isConst = false := rfl
  simp [keptIds, this]

/-- The ids recorded as integers stay so after a statement of the input that binds none of the ids frozen, and the statement's own
    recorded results are integers: the input's step is the one that bound them. -/
theorem IntsHold.step {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {st st3 : St} {s : HStmt} {e e₁ : HEnv}
    {σ σ₁ : H.State} {vs : List H.Val} (hih : IntsHold st e) (hfzds : ∀ q ∈ st.fz, q ∉ s.dsts.map (·.1))
    (hints : ∀ x ∈ st3.ints, x ∈ st.ints ∨ (x ∈ intIds s ∧ x ∈ st3.fz)) (hfz : ∀ q ∈ st.fz, q ∈ st3.fz)
    (hb : H.bindVals c.structs e s.dsts vs = some e₁)
    (hcont : ∀ rest o, ExecBodyO (HLang c I) C e₁ rest σ₁ o → ExecBodyO (HLang c I) C e (s :: rest) σ o) :
    IntsHold st3 e₁ := by
  refine ⟨fun x hx => ?_, fun x hx v hv => ?_⟩
  · rcases hints x hx with h | ⟨-, hxz⟩
    · exact hfz x (hih.1 x h)
    · exact hxz
  · rcases hints x hx with h | ⟨h, -⟩
    · refine (intVars_bind hih.2 (fun z hz hzX => ?_) hb) x h v hv
      exact absurd (List.mem_map_of_mem (f := (·.1)) (List.of_mem_zip hz).1) (hfzds _ (hih.1 _ hzX))
    · obtain ⟨d, op, a, b, rfl, hk, rfl⟩ := intIds_cases h
      have hnc : ∀ g as, (⟨[(x, .int 256)], .base (.bin op a b)⟩ : HStmt).inst ≠ .base (.call g as) := by
        intro g as hc
        cases hc
      rcases execBody_cons hnc (hcont [] (.cont e₁ σ₁) .nil) with ⟨vs', σ₂, e₂, hst, hb₂, hr⟩ | ⟨y, -, hy⟩
      · have he₂ : e₁ = e₂ := by
          have := ConvTests.execBodyO_nil.mp hr
          exact (BOut.cont.inj this).1
        subst he₂
        obtain ⟨n, hn⟩ := bin_run_int hk hst hb₂
        rw [hn] at hv
        exact ⟨n, (Option.some.inj hv).symm⟩
      · cases hy


/-- The callees' conventions: each callee of the input has one, for the table of the walk's calls. -/
structure CallOk (fx : Fx) (c' c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) : Prop where
  known : ∀ g ps, fx.cx.calleeParams g = some ps → ∃ K : Conv (Rel2.injW c' c I),
    (∀ ρ (cl : Call (HLang c' I) (HLang c I)) o', K.pre ρ cl → C' g cl.args' cl.st' o' → ∃ o, C g cl.args cl.st o ∧ K.ref ρ cl o' o) ∧
    (∀ ρ (cl : Call (HLang c' I) (HLang c I)), ArgsRel c' c ρ ps cl.args' cl.args → StRelW ρ cl.st' cl.st → K.pre ρ cl) ∧
    (∀ ρ ρ₁ (cl : Call (HLang c' I) (HLang c I)) (r : Ret (HLang c' I) (HLang c I)), K.rv ρ ρ₁ cl r →
      List.Forall₂ (ValRel ρ₁.inj) r.vals' r.vals)
  other : ∀ g, fx.cx.calleeParams g = none → ∃ K : Conv (Rel2.injW c' c I),
    (∀ ρ (cl : Call (HLang c' I) (HLang c I)) o', K.pre ρ cl → C' g cl.args' cl.st' o' → ∃ o, C g cl.args cl.st o ∧ K.ref ρ cl o' o) ∧
    (∀ n ρ (cl : Call (HLang c' I) (HLang c I)), ArgsRel c' c ρ (List.replicate n Ty.unit) cl.args' cl.args →
      StRelW ρ cl.st' cl.st → K.pre ρ cl) ∧
    (∀ ρ ρ₁ (cl : Call (HLang c' I) (HLang c I)) (r : Ret (HLang c' I) (HLang c I)), K.rv ρ ρ₁ cl r →
      List.Forall₂ (ValRel ρ₁.inj) r.vals' r.vals)

/-- What a walk of a function needs of the sections, the code and the callees. -/
structure WalkCtx (fx : Fx) (S' : HSection) (c : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang S'.ctx I))
    (C : CallRel (HLang c I)) (S : St) : Prop where
  final : Final fx S
  dyn : FinalDyn fx S
  callExt : CallExt C'
  sg : SecGood S'.ctx c fx.cx
  code : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail
  fit : fx.cx.allowZeroFill = true → I.code.size < 2 ^ 256
  calls : CallOk fx S'.ctx c I C' C
  sym : ∀ n, n ∉ fx.cx.blobs → S'.ctx.symbol n = c.symbol n

section walk

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {C : CallRel (HLang c I)}
  {S : St}

/-- The output's leading address statements the walk takes are run, and the relation holds after them. -/
theorem skip_step (W : WalkCtx fx S' c I C' C S) {st : St} (bo : List HStmt) {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hext : (skipFresh fx st bo).1.Ext S) (hfz : ∀ q ∈ st.fz, fx.fresh q = false)
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    ∃ e'₁, ExecBodyO (HLang S'.ctx I) C' e'₁ (skipFresh fx st bo).2 σ' o' ∧
      Inv fx S'.ctx c S (skipFresh fx st bo).1 ρ e'₁ e σ' σ := by
  obtain ⟨e₁, hrun, hli, -, L, new, hL, hnew, hag, hlk⟩ := skipFresh_run (c' := S'.ctx) (I := I) (C' := C')
    (fz := st.fz) hfz (fun b hb => W.sg.blobSym b hb) bo st e' σ' o' rfl hinv.lin h
  refine ⟨e₁, hrun, Inv.fresh_window hinv W.final (fun x hx => hag x fun hxn => hx ?_) (InjW.le_refl ρ) hinv.rel
    (by rw [hL] at hli ⊢; exact hli) hfz (H.State.Ext.refl σ') (by rw [hL]) (by rw [hL])⟩
  refine ⟨x, hext.owned (x, x) ?_, (hnew x hxn).1⟩
  rw [hL]
  simp [hxn]


theorem argsOk_keep {fx : Fx} {st : St} : ∀ (args : List Operand),
    (∀ x, Operand.var x ∈ args → ((st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone)) = false) →
    ArgsOk fx.refParams st args (args.map st.subOp) (List.replicate args.length Ty.unit)
  | [], _ => trivial
  | a :: as, h => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ, ArgsOk]
    refine ⟨?_, argsOk_keep as (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    cases a with
    | var x =>
      have h1 := h x (List.mem_cons_self ..)
      simp [argOk, h1]
    | imm b n => simp [argOk, St.subOp]

/-- One statement of the input against the output's window for it: the three ways the pair of runs can go on. -/
theorem stmt_step (W : WalkCtx fx S' c I C' C S) {st st2 : St} {s : HStmt} {bo bo2 : List HStmt} {ρ : InjW} {e' e : HEnv}
    {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome} (hspec : StmtSpec fx st s bo st2 bo2)
    (hok : WalkOk fx S st) (hok2 : WalkOk fx S st2) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hint : IntsHold st e)
    (hbound : ∀ x, Operand.var x ∈ s.inst.ops → ∃ v, e[x]? = some v)
    (hdsF : ∀ d ∈ s.dsts, DstOk fx d.1) (hopsF : ∀ o ∈ s.inst.ops, ∀ x, o = .var x → fx.fresh x = false)
    (hfzds : ∀ q ∈ st.fz, q ∉ s.dsts.map (·.1))
    (hsymF : ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → n ∉ fx.cx.blobs)
    (hOut : ∀ s' ∈ bo, ∀ d ∈ s'.dsts, ¬ S.erased d.1)
    (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    BodyStep fx S'.ctx c I C' C S st2 e σ s ρ bo2 o' := by
  cases hspec with
  | scalar hs ho hv hstep =>
    subst hs
    obtain ⟨bits, p, d', a, st1, exp, hty, hw, hoty, hexp, hbo, hcl, hfp, hfd, hlin, hao, hnk, hst'⟩ := stepLoadScalar_spec hstep
    subst hty
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    exact (scalar_sim hstep ho hinv hok hok2 W.sg W.code (hbound x (by simp [HInst.ops])) h).toBodyStep
  | @affine d ty r o st' rest hs ho hv hstep =>
    subst hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hty, -⟩ := stepLoadAffine_spec hstep
    subst hty
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    exact (affine_sim hstep ho hinv hok hok2 W.sg (hbound x (by simp [HInst.ops])) h).toBodyStep
  | @affine1 d ty r o st' rest hs ho hv hstep =>
    subst hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hty, -⟩ := stepLoadAffine1_spec hstep
    subst hty
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    exact (affine1_sim hstep ho hinv hok hok2 W.sg (hbound x (by simp [HInst.ops])) hint h).toBodyStep
  | @table d ty r o st' rest hs ho hv hstep =>
    subst hs
    obtain ⟨-, -, -, N, -, -, -, -, -, -, hty, -⟩ := stepLoadTable_spec hstep
    subst hty
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    exact (table_sim hstep ho hinv hok hok2 W.sg (hbound x (by simp [HInst.ops])) h).toBodyStep
  | @agg d ty r o st' rest hs ho hv hstep =>
    subst hs
    obtain ⟨x, rfl, hx⟩ := originOf_var ho
    have hvx := hbound x (by simp [HInst.ops])
    cases stepLoadAgg_spec hstep with
    | @defer hty hnk hso hroot hdef =>
      refine (aggDefer_sim (x := x) (o := o) (hok := hok2) (hinv := hinv) (hsg := W.sg)
        (hd := by simp [lookup_cons_self]) (hox := hx) (hoty := hty) (hdef := ?_) (hsn := by simpa using (St.newKey_iff.mp hnk).2.1) (hl := rfl) (hf := rfl)
        (hlc := fun y hy => by
          simp only at hy
          split at hy
          · exact .inr hy
          · rcases List.mem_cons.mp hy with h | h
            · exact .inl h
            · exact .inr h)
        (hg := originOf_guard ho) (hv := hvx) (h := h)).toBodyStep
      rcases hdef with hd | hd
      · exact .inl (Option.isSome_iff_exists.mp hd)
      · exact .inr hd
    | @build linit r st1 bo1 hty hnk hso hleaf hm =>
      exact (aggBuild_sim hinv hok hok2 W.sg hx hty hleaf hm (originOf_guard ho) hvx h).toBodyStep
    | alloc hty hnk hso hal =>
      exact (alloc_sim hal hx hty (originOf_guard ho) hinv hok hok2 hnk W.sg W.code W.fit hvx h).toBodyStep
  | @store ty aty dst v o st' rest hs hagg hloc hno hstep =>
    subst hs
    have hdst : ∀ x, dst = .var x → x ∉ fx.refParams ∧ fx.fresh x = false := by
      intro x hx
      refine ⟨fun hp => ?_, hopsF dst (by simp [HInst.ops]) x hx⟩
      obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp (hok.paramsOrg x hp)
      have hdyn := hok.final.paramsStatic x hp o₀ (hok.orgExt x o₀ ho₀)
      rw [hx] at hno
      simp [originOf, ho₀, hdyn] at hno
    exact (store_sim (stepStore_spec hstep) hinv hok hok2 W.sg W.code W.fit hagg (by simpa using hloc) hdst
      (hbound _ (by simp [HInst.ops])) h).toBodyStep
  | call hs hps hstep =>
    obtain ⟨dsts, inst⟩ := s
    obtain ⟨args', hbo, rfl, hargs⟩ := stepCall_spec hstep
    obtain ⟨K, hCK, hKpre, hKrv⟩ := W.calls.known _ _ hps
    simp only at hs
    subst hs
    refine call_sim hCK hKpre hKrv hinv hok hargs (fun x hx => hbound x ?_) (fun x hx => hopsF _ ?_ x rfl) ?_
      (W.sg.structs) W.callExt (fun q hq => hfzds q hq) ?_
    · simpa [HInst.ops, Inst.args] using hx
    · simpa [HInst.ops, Inst.args] using hx
    · exact fun d hd => ⟨(hdsF d hd).1, hOut _ (by rw [hbo]; exact List.mem_cons_self ..) d hd⟩
    · rw [hbo] at h; exact h
  | keep hkeepCall hk =>
    obtain ⟨hrefs, hnc, rest0, hbo, hrest, hst⟩ := keep_spec hk
    subst hrest
    rw [hst]
    by_cases hcall : ∃ g as, s.inst = .base (.call g as)
    · obtain ⟨g, args, hs⟩ := hcall
      obtain ⟨K, hCK, hKpre, hKrv⟩ := W.calls.other g (hkeepCall g args hs)
      have hma : s.mapOps st.subOp = ⟨s.dsts, .base (.call g (args.map st.subOp))⟩ := by
        simp [HStmt.mapOps, hs, HInst.mapOps, Inst.mapOps]
      have hno : ∀ x, Operand.var x ∈ args → ((st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone)) = false := by
        intro x hx
        have h1 := List.findSome?_eq_none_iff.mp hrefs (.var x) (by simpa [hs, HInst.ops, Inst.args] using hx)
        dsimp only at h1
        by_cases hb : ((st.org.lookup x).isSome || ((st.agg.lookup x).isSome && (st.sub.lookup x).isNone)) = true
        · rw [if_pos hb] at h1
          cases h1
        · exact Bool.eq_false_iff.mpr hb
      have hbo' : ExecBodyO (HLang S'.ctx I) C' e' (⟨s.dsts, .base (.call g (args.map st.subOp))⟩ :: bo2) σ' o' := by
        rw [hbo, hma] at h; exact h
      have key : BodyStep fx S'.ctx c I C' C S st e σ ⟨s.dsts, .base (.call g args)⟩ ρ bo2 o' :=
        call_sim (ps := List.replicate args.length Ty.unit) hCK (fun ρ cl hr hs' => hKpre args.length ρ cl hr hs') hKrv hinv hok
          (argsOk_keep args hno) (fun x hx => hbound x (by simpa [hs, HInst.ops, Inst.args] using hx))
          (fun x hx => hopsF _ (by simpa [hs, HInst.ops, Inst.args] using hx) x rfl)
          (fun d hd => ⟨(hdsF d hd).1, hOut (s.mapOps st.subOp) (by rw [hbo]; exact List.mem_cons_self ..) d
            (by simpa [HStmt.mapOps] using hd)⟩) W.sg.structs W.callExt hfzds hbo'
      have hs' : (⟨s.dsts, .base (.call g args)⟩ : HStmt) = s := by
        obtain ⟨d0, i0⟩ := s
        simp only at hs ⊢
        rw [hs]
      rw [hs'] at key
      exact key
    · push_neg at hcall
      have hd' : ∀ d ∈ s.dsts, fx.fresh d.1 = false ∧ ¬ S.erased d.1 := fun d hd =>
        ⟨(hdsF d hd).1, hOut (s.mapOps st.subOp) (by rw [hbo]; exact List.mem_cons_self ..) d (by simpa [HStmt.mapOps] using hd)⟩
      exact (keep_sim hinv hok W.sg.structs hnc hcall (fun n hn => W.sym n (hsymF n hn)) hrefs hopsF hd' hfzds (by rw [hbo] at h; exact h)).toBodyStep


/-- A block's body against the output's, along the walk.  The ids the walk has frozen are not bound by the statements still to come: they
    are not among their results, which are distinct. -/
theorem walkBody_sim (W : WalkCtx fx S' c I C' C S) {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hfd : fx.decls = f.decls)
    (hF : ∀ s ∈ blk.body, (∀ d ∈ s.dsts, DstOk fx d.1) ∧
      (∀ o ∈ s.inst.ops, ∀ x, o = .var x → fx.fresh x = false) ∧
      (∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → n ∉ fx.cx.blobs)) :
    ∀ (body : List HStmt) (k : Nat), blk.body.drop k = body → ∀ (bo : List HStmt) (st st' : St) (ρ : InjW) (e' e : HEnv)
      (σ' σ : H.State) (o' : BOut H.Val H.State H.Outcome), walkBody fx st body bo = .ok (st', []) → Good fx st →
      (∀ s ∈ body, ∀ d ∈ s.dsts, d.1 ∉ st.fz) → (body.flatMap fun s => s.dsts.map (·.1)).Nodup →
      st'.Ext S → (∀ s' ∈ bo, ∀ d ∈ s'.dsts, ¬ S.erased d.1) → PointInv f c.structs b k e → IntsHold st e →
      Inv fx S'.ctx c S st ρ e' e σ' σ → ExecBodyO (HLang S'.ctx I) C' e' bo σ' o' →
      (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C e body σ (.halt x)) ∨
      (∃ x, ExecBodyO (HLang c I) C e body σ (.halt x) ∧ o' = .halt x) ∨
      ∃ (e₁ e'₁ : HEnv) (σ₁ σ'₁ : H.State) (ρ' : InjW), InjW.le ρ ρ' ∧
        ExecBodyO (HLang c I) C e body σ (.cont e₁ σ₁) ∧ Inv fx S'.ctx c S st' ρ' e'₁ e₁ σ'₁ σ₁ ∧ o' = .cont e'₁ σ'₁
  | [], k, hk, bo, st, st', ρ, e', e, σ', σ, o', hw, hg, hdisj, hnd, hext, hOut, hpi, hih, hinv, h => by
    have hsk := walkBody_nil_spec hw
    have hfst : (skipFresh fx st bo).1 = st' := by rw [hsk]
    obtain ⟨e'₁, hrun, hinv1⟩ := skip_step W bo (by rw [hfst]; exact hext) hg.fzFresh hinv h
    rw [hsk] at hrun
    rw [hfst] at hinv1
    exact .inr (.inr ⟨e, e'₁, σ, σ', ρ, InjW.le_refl ρ, .nil, hinv1, ConvTests.execBodyO_nil.mp hrun⟩)
  | s :: body', k, hk, bo, st, st', ρ, e', e, σ', σ, o', hw, hg, hdisj, hnd, hext, hOut, hpi, hih, hinv, h => by
    have hs : blk.body[k]? = some s := by
      have : (blk.body.drop k)[0]? = some s := by rw [hk]; rfl
      simpa [List.getElem?_drop] using this
    have hk' : blk.body.drop (k + 1) = body' := by rw [← List.tail_drop, hk]; rfl
    obtain ⟨hFd, hFo, hFs⟩ := hF s (List.mem_of_getElem? hs)
    have hds' : ∀ s' ∈ body', ∀ d ∈ s'.dsts, DstOk fx d.1 := fun s' hs' d hd =>
      (hF s' (List.mem_of_mem_drop (hk ▸ List.mem_cons_of_mem _ hs'))).1 d hd
    have hops := stmt_uses hP hb hr hs hpi
    have hbound : ∀ x, Operand.var x ∈ s.inst.ops → ∃ v, e[x]? = some v := fun x hx => by
      obtain ⟨val, hval, -⟩ := hops (.var x) (by rw [← MemLeg.HInst.ops_eq_args]; exact hx)
      exact ⟨val, hval⟩
    have hbound' : ∀ x, Operand.var x ∈ s.inst.ops → ∃ v, e[x]? = some v ∧
        ∀ ty, (x, ty) ∈ fx.decls → v.fitsIn c.structs ty = true := fun x hx => by
      obtain ⟨val, hval, hfit⟩ := hops (.var x) (by rw [← MemLeg.HInst.ops_eq_args]; exact hx)
      exact ⟨val, hval, fun ty hty => hfit x ty rfl (by rw [H.HFunc.Decl, ← hfd]; exact hty)⟩
    obtain ⟨st1, bo1, hsk, hcase⟩ := walkBody_cons_spec hw
    obtain ⟨hg1, he1⟩ := good_skipFresh (fx := fx) st bo hg
    have hfz1 : st1.fz = st.fz := by
      have := skipFresh_fz (fx := fx) st bo
      rw [hsk] at this
      exact this
    rw [hsk] at hg1 he1
    dsimp only at hg1 he1
    have hnd' : ((s.dsts.map (·.1)) ++ body'.flatMap fun s => s.dsts.map (·.1)).Nodup := by
      simpa [List.flatMap_cons] using hnd
    obtain ⟨hndS, hnd'', hsep⟩ := List.nodup_append.mp hnd'
    have hfzds : ∀ q ∈ st1.fz, q ∉ s.dsts.map (·.1) := fun q hq hm => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      exact hdisj s (List.mem_cons_self ..) d hd (hfz1 ▸ hq)
    have hsuf : bo1 <:+ bo := by
      have := skipFresh_suffix (fx := fx) bo st
      rw [hsk] at this
      exact this
    have hOut1 : ∀ s' ∈ bo1, ∀ d ∈ s'.dsts, ¬ S.erased d.1 := fun s' hs' d hd => hOut s' (hsuf.subset hs') d hd
    have hdisj' : ∀ s' ∈ body', ∀ d ∈ s'.dsts, d.1 ∉ st1.fz := fun s' hs' d hd hq =>
      hdisj s' (List.mem_cons_of_mem _ hs') d hd (hfz1 ▸ hq)
    have hint1 : st1.ints = st.ints := by
      have := skipFresh_ints (fx := fx) st bo
      rw [hsk] at this
      exact this
    have hih1 : IntsHold st1 e := ⟨fun x hx => hfz1 ▸ hih.1 x (hint1 ▸ hx), by rw [hint1]; exact hih.2⟩
    have fin : ∀ {st3 : St} {bo2 : List HStmt}, BodyStep fx S'.ctx c I C' C S st3 e σ s ρ bo2 o' →
        walkBody fx st3 body' bo2 = .ok (st', []) → Good fx st3 → (∀ s' ∈ body', ∀ d ∈ s'.dsts, d.1 ∉ st3.fz) →
        (∀ s' ∈ bo2, ∀ d ∈ s'.dsts, ¬ S.erased d.1) →
        (∀ (e₁ : HEnv) (σ₁ : H.State) (vs : List H.Val), H.bindVals c.structs e s.dsts vs = some e₁ →
          (∀ rest o, ExecBodyO (HLang c I) C e₁ rest σ₁ o → ExecBodyO (HLang c I) C e (s :: rest) σ o) → IntsHold st3 e₁) →
        (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C e (s :: body') σ (.halt x)) ∨
        (∃ x, ExecBodyO (HLang c I) C e (s :: body') σ (.halt x) ∧ o' = .halt x) ∨
        ∃ (e₁ e'₁ : HEnv) (σ₁ σ'₁ : H.State) (ρ' : InjW), InjW.le ρ ρ' ∧
          ExecBodyO (HLang c I) C e (s :: body') σ (.cont e₁ σ₁) ∧ Inv fx S'.ctx c S st' ρ' e'₁ e₁ σ'₁ σ₁ ∧
          o' = .cont e'₁ σ'₁ := by
      intro st3 bo2 hbs hw2 hg2 hdisj2 hOut2 hI
      rcases hbs with ⟨x, hx, hh⟩ | ⟨x, hh, rfl⟩ | ⟨e₁, e'₂, σ₁, σ'₂, ρ', hle, ⟨vs, hbind⟩, hcont, hinv2, hrun2⟩
      · exact .inl ⟨x, hx, hh body'⟩
      · exact .inr (.inl ⟨x, hh body', rfl⟩)
      · have hpi2 := point_succ hP hb hs hpi hbind
        have hih2 := hI e₁ σ₁ vs hbind hcont
        rcases walkBody_sim W hP hb hr hfd hF body' (k + 1) hk' bo2 st3 st' ρ' e'₂ e₁ σ'₂ σ₁ o' hw2 hg2 hdisj2 hnd'' hext hOut2 hpi2 hih2
          hinv2 hrun2 with ⟨x, hx, hh⟩ | ⟨x, hh, he⟩ | ⟨e₂, e'₃, σ₂, σ'₃, ρ'', hle', hrun, hinvF, ho'⟩
        · exact .inl ⟨x, hx, hcont _ _ hh⟩
        · exact .inr (.inl ⟨x, hcont _ _ hh, he⟩)
        · exact .inr (.inr ⟨e₂, e'₃, σ₂, σ'₃, ρ'', InjW.le_trans hle hle', hcont _ _ hrun, hinvF, ho'⟩)
    rcases hcase with ⟨st2, hr', hw2⟩ | ⟨hr', st2, bo2, hs2, hw2⟩
    · obtain ⟨hg2, he2⟩ := good_ref hg1 hFd (stepRef_spec hr')
      obtain ⟨-, heW⟩ := walkBody_good body' st2 bo1 st' [] hw2 hg2 hds'
      have hext2 : st2.Ext S := heW.trans hext
      obtain ⟨e'₁, hrun1, hinv1⟩ := skip_step W bo (by rw [hsk]; exact he2.trans hext2) hg.fzFresh hinv h
      rw [hsk] at hrun1 hinv1
      exact fin (ref_sim (stepRef_spec hr') hinv1 (hg2.walkOk W.final W.dyn hext2) W.sg hbound' hrun1).toBodyStep hw2 hg2
        (fun s' hs' d hd hq => hdisj' s' hs' d hd (by rw [← stepRef_fz hr']; exact hq)) hOut1
        (fun e₁ σ₁ vs hb hcont => IntsHold.step (st3 := st2) hih1 hfzds (fun x hx => Or.inl (by rwa [stepRef_ints hr'] at hx))
          (fun q hq => by rw [stepRef_fz hr']; exact hq) hb hcont)
    · have hspec := stepStmt_spec hs2
      obtain ⟨hg2, he2⟩ := good_stmt hg1 hFd hspec
      obtain ⟨-, heW⟩ := walkBody_good body' (st2.freeze s) bo2 st' [] hw2 (hg2.freeze hFd) hds'
      have hext2 : st2.Ext S := (St.Ext.freeze st2 s).trans heW |>.trans hext
      obtain ⟨e'₁, hrun1, hinv1⟩ := skip_step W bo (by rw [hsk]; exact he2.trans hext2) hg.fzFresh hinv h
      rw [hsk] at hrun1 hinv1
      have hstep := stmt_step W hspec (hg1.walkOk W.final W.dyn (he2.trans hext2)) (hg2.walkOk W.final W.dyn hext2) hinv1 hih1 hbound hFd hFo
        hfzds hFs hOut1 hrun1
      refine fin ((hstep.fz_extend (keptIds_fresh hFd) fun k hk => hg2.final.ownedFresh k (hg2.linOwned k hk)).ints (intIds s ++ st2.ints)) hw2
        (hg2.freeze hFd)
        (fun s' hs' d hd hq => ?_) (fun s' hs' => hOut1 s' ((StmtSpec.suffix hspec).subset hs'))
        (fun e₁ σ₁ vs hb hcont => IntsHold.step (st3 := st2.freeze s) hih1 hfzds (fun x hx => ?_)
          (fun q hq => List.mem_append_right _ (by rw [stmt_fz hspec]; exact hq)) hb hcont)
      rcases List.mem_append.mp hq with hq | hq
      · exact hsep d.1 (keptIds_sub d.1 hq) d.1 (List.mem_flatMap.mpr ⟨s', hs', List.mem_map_of_mem hd⟩) rfl
      · exact hdisj' s' hs' d hd (by rw [← stmt_fz hspec]; exact hq)
      · rcases List.mem_append.mp hx with h | h
        · exact Or.inr ⟨h, List.mem_append_left _ (intIds_keptIds h)⟩
        · exact Or.inl (by rwa [stmt_ints hspec] at h)

end walk

end Fe.Sonatina.Stage3.Place.ConstData
