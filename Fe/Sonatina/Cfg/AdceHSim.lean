import Fe.Sonatina.Cfg.AdceHRun
import Fe.Sonatina.Cfg.MiniAdce

/-!
# Dead code elimination on H is a refinement (`s3/adceh`)

`checkFuncS_sound`: an `f'` that `AdceH.Spec` relates to `f` (`f` with removable statements
and phis removed, `f` passing `hPre`) is a `FuncSim` of `f` at `Rel.eqSub`: the output's environment
binds a subset of the input's, to the same values, and the states are equal.  The context declares
the symbols the check was given (`SymsDeclared`); `checkFunc_sound` is the case of none.

The proof is `Cfg/MiniAdceD.lean`'s (`rmD_sim`: a simulation `Q` on block states, carrying the
input's `DefinedH.BlockInv`, and `OutDef`: the output never binds a value it does not define), with
three changes.  Any number of statements and phis are removed (`Merge`).  A removed statement is run
by the input before the next kept one (`drops_run`): it steps to values that bind in the same state,
or halts `ub` (`rmInstS_dead`, at the operands `DefinedH.stmt_uses` gives at that point; a dead `const.load` of a static
reference, `dead_constLoad`, also at `FoldRules.SRInv` for the table `SccpLoad.refsOf` of the input, which the run carries
beside `PointInv`: it holds once the parameters are bound, `srinv_params`, and is kept by a block entry, `srinv_enter`, and by
the statements, `srinv_body`).  A removed
phi is evaluated and bound by the input's `enter` (`enter_rm`), from the operand `DefinedH.phi_operand`
gives, which fits the phi's type because `rmPhi` checks every incoming operand does.

What the proof does not use: that no kept statement reads a removed value.  A read of a value the
output does not bind is stuck, and a stuck output has no run to match.  The check (`fresh`) makes it
anyway, so that the output is a function of H.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Stage3.Place

/-- The output's bindings are the input's. -/
abbrev Sub (e' e : HEnv) : Prop := ∀ (k : Nat) (v : H.Val), e'[k]? = some v → e[k]? = some v

/-! ## Environments -/

theorem sub_insert_removed {e' e : HEnv} (hle : Sub e' e) {k₀ : Nat} (hk₀ : e'[k₀]? = none)
    (v₀ : H.Val) : Sub e' (e.insert k₀ v₀) := by
  intro k v hk
  rw [insert_get]
  by_cases h : k₀ = k
  · subst h; rw [hk₀] at hk; cases hk
  · simp only [h, ↓reduceIte]; exact hle k v hk

theorem sub_insert {e' e : HEnv} (hle : Sub e' e) (k₀ : Nat) (v₀ : H.Val) :
    Sub (e'.insert k₀ v₀) (e.insert k₀ v₀) := by
  intro k v hk
  rw [insert_get] at hk ⊢
  by_cases h : k₀ = k
  · simp only [h, ↓reduceIte] at hk ⊢; exact hk
  · simp only [h, ↓reduceIte] at hk ⊢; exact hle k v hk

/-- Binding removed keys, which the output does not bind, keeps its bindings in. -/
theorem foldl_removed {g : HEnv → (Nat × Ty) × H.Val → HEnv}
    (hg : ∀ m x, g m x = m.insert x.1.1 x.2) {e' : HEnv} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) {e : HEnv}, Sub e' e → (∀ z ∈ zs, e'[z.1.1]? = none) →
      Sub e' (zs.foldl g e)
  | [], _, hle, _ => hle
  | z :: zs, e, hle, hz => by
    rw [List.foldl_cons]
    refine foldl_removed hg zs ?_ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
    rw [hg]
    exact sub_insert_removed hle (hz z (List.mem_cons_self ..)) _

theorem Merge.mem {α : Type} {rm : α → Prop} :
    ∀ {out inp : List α}, Merge rm out inp → ∀ z ∈ inp, z ∈ out ∨ rm z
  | _, _, .last hds, z, hz => .inr (hds z hz)
  | _, _, .cons hds hm, z, hz => by
    rcases List.mem_append.mp hz with h | h
    · exact .inr (hds z h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · rcases Merge.mem hm z h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

/-- Binding the merge of the output's keys and removed ones: the output's bindings stay in. -/
theorem foldl_merge {g : HEnv → (Nat × Ty) × H.Val → HEnv}
    (hg : ∀ m x, g m x = m.insert x.1.1 x.2) {ids : List Nat} {P : (Nat × Ty) × H.Val → Prop} :
    ∀ {zs' zs : List ((Nat × Ty) × H.Val)}, Merge (fun z => z.1.1 ∉ ids ∧ P z) zs' zs →
      (∀ z ∈ zs', z.1.1 ∈ ids) → ∀ {e' e : HEnv}, Sub e' e → (∀ k, k ∉ ids → e'[k]? = none) →
        Sub (zs'.foldl g e') (zs.foldl g e)
  | _, _, .last hds, _, e', e, hle, ho => by
    simp only [List.foldl_nil]
    exact foldl_removed hg _ hle (fun z hz => ho _ (hds z hz).1)
  | _, _, .cons (ds := ds) (a := a) hds hm, hk, e', e, hle, ho => by
    rw [List.foldl_append, List.foldl_cons, List.foldl_cons]
    have h1 := foldl_removed hg ds hle (fun z hz => ho _ (hds z hz).1)
    have hka := hk a (List.mem_cons_self ..)
    refine foldl_merge hg hm (fun z hz => hk z (List.mem_cons_of_mem _ hz)) ?_ ?_
    · rw [hg, hg]; exact sub_insert h1 _ _
    · intro k hkn
      rw [hg, insert_get]
      have : a.1.1 ≠ k := fun h => hkn (h ▸ hka)
      simp only [this, ↓reduceIte]
      exact ho k hkn

theorem bindVals_iff {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} : H.bindVals structs e ds vs = some e₁ ↔
      ds.length = vs.length ∧ (∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true) ∧
        e₁ = (ds.zip vs).foldl (fun env x => env.insert x.1.1 x.2) e := by
  unfold H.bindVals
  have hf : (fun (env : HEnv) (x : (Nat × Ty) × H.Val) => match x with | (d, v) => env.insert d.1 v) =
      fun env x => env.insert x.1.1 x.2 := by
    funext env x
    rcases x with ⟨⟨_, _⟩, _⟩
    rfl
  rw [hf]
  have hall : ((ds.zip vs).all fun (d, v) => v.fitsIn structs d.2) = true ↔
      ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true := by
    simp only [List.all_eq_true]
  by_cases hc : ds.length = vs.length ∧ ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true
  · have hg : (ds.length == vs.length && (ds.zip vs).all fun (d, v) => v.fitsIn structs d.2) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hc.1, hall.mpr hc.2⟩
    simp only [hg, ↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨hc.1, hc.2, rfl⟩
    · rintro ⟨-, -, rfl⟩; rfl
  · have hg : ¬(ds.length == vs.length && (ds.zip vs).all fun (d, v) => v.fitsIn structs d.2) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact fun h => hc ⟨h.1, hall.mp h.2⟩
    simp only [hg, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun h => hc ⟨h.1, h.2.1⟩

/-! ## The identifiers of the output -/

theorem defines_ids {f' : HFunc} {x : Nat} (h : Defines hSyn f' x) : x ∈ f'.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap, List.mem_map]
  rcases h with hp | ⟨b, hb, hphi | ⟨s, hs, hd⟩⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact Or.inl ⟨p, hp', rfl⟩
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hphi
    exact Or.inr ⟨b, hb, Or.inl (Or.inl ⟨φ, hφ, List.mem_cons_self ..⟩)⟩
  · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    exact Or.inr ⟨b, hb, Or.inl (Or.inr ⟨s, hs, Or.inl ⟨d, hd', rfl⟩⟩)⟩

/-- `OutDef` at H: the output binds only values it defines. -/
abbrev OutD (c : H.Ctx) (I : ExecutionEnv) (f' : HFunc) (e : HEnv) : Prop :=
  OutDef (L := HLang c I) hSyn f' e

theorem outDef_ids {c : H.Ctx} {I : ExecutionEnv} {f' : HFunc} {e' : HEnv} (h : OutD c I f' e') :
    ∀ k, k ∉ f'.ids → e'[k]? = none := fun k hk => h k fun hd => hk (defines_ids hd)

theorem phi_dst_ids {f' : HFunc} {b : HBlock} (hb : b ∈ f'.blocks) {φ : Phi} (hφ : φ ∈ b.phis) :
    φ.dst ∈ f'.ids := defines_ids (.inr ⟨b, hb, .inl (List.mem_map_of_mem hφ)⟩)

/-! ## Removed statements run -/

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f f' : HFunc}

/-- The input runs the removed statements `ds` from a point where its operands are bound (for any validated `T`):
    it halts `ub`, or its environment still contains the output's. -/
theorem drops_runW {syms : List String} (hsyms : SymsDeclared c syms) {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb) (hr : (T.reach.find? b).isSome = true) (st : H.State) {e' : HEnv}
    (hod : OutD c I f' e') :
    ∀ (ds : List HStmt), (∀ d ∈ ds, RmStmt c.structs c.globals syms f f' d) → ∀ {k : Nat} {rest : List HStmt},
      bb.body.drop k = ds ++ rest → ∀ {e : HEnv}, PointInvW f T c.structs b k e →
      FoldRules.SRInv (SccpLoad.refsOf c.structs f) e → Sub e' e →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e ds st (.halt x)) ∨
        ∃ e₂, ExecBodyO (HLang c I) C e ds st (.cont e₂ st) ∧
          PointInvW f T c.structs b (k + ds.length) e₂ ∧ FoldRules.SRInv (SccpLoad.refsOf c.structs f) e₂ ∧ Sub e' e₂
  | [], _, k, rest, hk, e, hpi, hsr, hle => .inr ⟨e, .nil, by simpa using hpi, hsr, hle⟩
  | d :: ds, hds, k, rest, hk, e, hpi, hsr, hle => by
    have hs : bb.body[k]? = some d := by
      have := congrArg (·[0]?) hk
      simpa [List.getElem?_drop] using this
    obtain ⟨hrm, hfresh⟩ := hds d (List.mem_cons_self ..)
    have hx := stmt_usesW hP hbb hr hs hpi
    have hdead : DeadAt c I e st d := by
      rcases hrm with hrm | hrm
      · exact rmInstS_dead hsyms hrm hx
      · exact dead_constLoad hrm hsr hx
    rcases hdead with ⟨vs, e₂, hst, hbind⟩ | ⟨x, hst, hx'⟩
    · have hpi₂ := point_succW hP hbb hs hpi hbind
      have hsr₂ := FoldRules.srinv_ok rfl (SccpLoad.refsOf_wf c.structs f) (List.mem_of_find?_eq_some hbb)
        (List.mem_of_getElem? hs) hsr hst hbind
      have hle₂ : Sub e' e₂ := fun k' v hk' => by
        have hnot : k' ∉ d.dsts.map (·.1) := fun hm => by
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hm
          rw [outDef_ids hod _ (hfresh dd hdd)] at hk'
          cases hk'
        rw [(bindVals_get hbind).1 k' hnot]
        exact hle k' v hk'
      have hk' : bb.body.drop (k + 1) = ds ++ rest := by
        have := congrArg (List.drop 1) hk
        rw [List.drop_drop] at this
        simpa [Nat.add_comm] using this
      rcases drops_runW hsyms hP hbb hr st hod ds (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) hk'
          hpi₂ hsr₂ hle₂ with ⟨x, hx, h⟩ | ⟨e₃, h, hpi₃, hsr₃, hle₃⟩
      · exact .inl ⟨x, hx, .step hst hbind h⟩
      · refine .inr ⟨e₃, .step hst hbind h, ?_, hsr₃, hle₃⟩
        have : k + 1 + ds.length = k + (d :: ds).length := by simp [Nat.add_comm, Nat.add_left_comm]
        rw [← this]
        exact hpi₃
    · exact .inl ⟨x, hx', .halt hst⟩

/-- The input runs the removed statements `ds` from a point where its operands are bound: it halts
    `ub`, or its environment still contains the output's. -/
theorem drops_run {syms : List String} (hsyms : SymsDeclared c syms) (hP : hPre f = true) {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) (st : H.State) {e' : HEnv}
    (hod : OutD c I f' e') :
    ∀ (ds : List HStmt), (∀ d ∈ ds, RmStmt c.structs c.globals syms f f' d) → ∀ {k : Nat} {rest : List HStmt},
      bb.body.drop k = ds ++ rest → ∀ {e : HEnv}, PointInv f c.structs b k e →
      FoldRules.SRInv (SccpLoad.refsOf c.structs f) e → Sub e' e →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e ds st (.halt x)) ∨
        ∃ e₂, ExecBodyO (HLang c I) C e ds st (.cont e₂ st) ∧
          PointInv f c.structs b (k + ds.length) e₂ ∧ FoldRules.SRInv (SccpLoad.refsOf c.structs f) e₂ ∧ Sub e' e₂ :=
  drops_runW hsyms hP hbb hr st hod

/-- A run of statements of a block of `f` that goes on keeps `SRInv`: a statement that gives its values (`FoldRules.srinv_ok`) or a
    call (`FoldRules.srinv_call`) binds no static variable but by its one statement. -/
theorem srinv_body {S : List FoldRules.SEntry} (hW : FoldRules.StaticWf f c.structs S) {bb : HBlock} (hbb : bb ∈ f.blocks)
    {l : List HStmt} {e e₂ : (HLang c I).Env} {st st₂ : (HLang c I).St} (h : ExecBodyO (HLang c I) C e l st (.cont e₂ st₂)) :
    (∀ s ∈ l, s ∈ bb.body) → FoldRules.SRInv S e → FoldRules.SRInv S e₂ := by
  generalize hbo : BOut.cont e₂ st₂ = bo at h
  induction h with
  | nil => intro _ hsr; cases hbo; exact hsr
  | step hs hbv _ ih =>
    intro hl hsr
    exact ih hbo (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
      (FoldRules.srinv_ok rfl hW hbb (hl _ (List.mem_cons_self ..)) hsr hs hbv)
  | halt => cases hbo
  | call hs _ _ hbv _ ih =>
    intro hl hsr
    exact ih hbo (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
      (FoldRules.srinv_call hW hbb (hl _ (List.mem_cons_self ..)) hsr (hSyn_call.mp hs) hbv)
  | callHalt => cases hbo

/-- A block's statements with the removed ones run by the input (for any validated `T`). -/
theorem body_simW {syms : List String} (hsyms : SymsDeclared c syms) {C' : CallRel (HLang c I)}
    (hC : CallLe (Rel.eqSub (HLang c I)) C' C) {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb) (hr : (T.reach.find? b).isSome = true) :
    ∀ {out inp : List HStmt}, Merge (RmStmt c.structs c.globals syms f f') out inp → ∀ {k : Nat},
      bb.body.drop k = inp → (∀ s ∈ out, ∀ d ∈ s.dsts, Defines hSyn f' d.1) →
      ∀ {e' e : (HLang c I).Env} {st : (HLang c I).St}, OutD c I f' e' →
      PointInvW f T c.structs b k e → FoldRules.SRInv (SccpLoad.refsOf c.structs f) e → Sub e' e →
      ∀ {bo' : (HLang c I).BO}, ExecBodyO (HLang c I) C' e' out st bo' →
        ∃ bo, ExecBodyO (HLang c I) C e inp st bo ∧ (Rel.eqSub (HLang c I)).bref () bo' bo
  | _, _, .last hds, k, hk, _, e', e, st, hod, hpi, hsr, hle, bo', h => by
    cases h
    rcases drops_runW hsyms hP hbb hr st hod _ hds (rest := []) (by simpa using hk) hpi hsr hle with
      ⟨x, hx, h⟩ | ⟨e₂, h, -, -, hle₂⟩
    · exact ⟨_, h, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨_, h, .inr ⟨(), trivial, Rel.eqSub_env_of hle₂, rfl⟩⟩
  | _, _, .cons (ds := ds) (a := a) (out := out) (inp := inp) hds hm, k, hk, hdef,
      e', e, st, hod, hpi, hsr, hle, bo', h => by
    have hF := fundH c I
    rcases drops_runW hsyms hP hbb hr st hod ds hds (rest := a :: inp) hk hpi hsr hle with
      ⟨x, hx, hdr⟩ | ⟨e₂, hdr, hpi₂, hsr₂, hle₂⟩
    · exact ⟨_, ExecBodyO.append_halt hdr, .inl ⟨x, rfl, hx⟩⟩
    have hk₂ : bb.body.drop (k + ds.length) = [a] ++ inp := by
      have := congrArg (List.drop ds.length) hk
      rw [List.drop_drop, List.drop_left] at this
      simpa [Nat.add_comm] using this
    rcases ExecBodyO.split (l₁ := [a]) (l₂ := out) h with
      ⟨x', rfl, h₁⟩ | ⟨e₁', st₁', h₁, h₂⟩
    · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC () e₂ st (Rel.eqSub_env_of hle₂) rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inl ⟨x, rfl, hx⟩⟩
      · cases bo with
        | cont _ _ => exact hbr.elim
        | halt x => exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inr hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC () e₂ st (Rel.eqSub_env_of hle₂) rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact ⟨_, ExecBodyO.append hdr (ExecBodyO.append_halt hbo), .inl ⟨x, rfl, hx⟩⟩
      · cases bo with
        | halt x => exact hbr.elim
        | cont e₃ st₃ =>
          obtain ⟨ρ₃, hle₃, he₃, hst₃⟩ := hbr
          have hst₃' : st₁' = st₃ := hst₃
          subst hst₃'
          have hpi₃ := execBody_invW hP hbb hbo (k := k + ds.length) (post := inp) hk₂ hpi₂
          have hsr₃ := srinv_body (SccpLoad.refsOf_wf c.structs f) (List.mem_of_find?_eq_some hbb) hbo
            (fun s' hs' => by
              have : s' = a := by simpa using hs'
              subst this
              have := congrArg (·[0]?) hk₂
              exact List.mem_of_getElem? (by simpa [List.getElem?_drop] using this)) hsr₂
          have hod₃ : OutD c I f' e₁' :=
            OutDef.body (rmLawsH c I) h₁ (fun s' hs' => hdef s' (by
              have : s' = a := by simpa using hs'
              subst this
              exact List.mem_cons_self ..)) hod
          obtain ⟨bo, hrun, hbr⟩ := body_simW hsyms hC hP hbb hr hm
            (k := k + ds.length + [a].length)
            (by
              have := congrArg (List.drop [a].length) hk₂
              rw [List.drop_drop, List.drop_left] at this
              simpa [Nat.add_comm] using this)
            (fun s' hs' => hdef s' (List.mem_cons_of_mem _ hs')) hod₃ hpi₃ hsr₃ (Rel.eqSub_env he₃) h₂
          exact ⟨bo, ExecBodyO.append hdr (ExecBodyO.append hbo hrun), hbr⟩

/-- A block's statements with the removed ones run by the input: from the output's run, the input's
    run halts `ub`, or relates to it (the same state; the output's bindings are in the input's). -/
theorem body_sim {syms : List String} (hsyms : SymsDeclared c syms) {C' : CallRel (HLang c I)}
    (hC : CallLe (Rel.eqSub (HLang c I)) C' C) (hP : hPre f = true) {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ {out inp : List HStmt}, Merge (RmStmt c.structs c.globals syms f f') out inp → ∀ {k : Nat},
      bb.body.drop k = inp → (∀ s ∈ out, ∀ d ∈ s.dsts, Defines hSyn f' d.1) →
      ∀ {e' e : (HLang c I).Env} {st : (HLang c I).St}, OutD c I f' e' →
      PointInv f c.structs b k e → FoldRules.SRInv (SccpLoad.refsOf c.structs f) e → Sub e' e →
      ∀ {bo' : (HLang c I).BO}, ExecBodyO (HLang c I) C' e' out st bo' →
        ∃ bo, ExecBodyO (HLang c I) C e inp st bo ∧ (Rel.eqSub (HLang c I)).bref () bo' bo :=
  body_simW hsyms hC hP hbb hr

end run

/-! ## Removed phis are bound -/

section phis

variable {c : H.Ctx} {f f' : HFunc}

/-- The value a phi takes from the block `p`. -/
def phiEval (e : HEnv) (p : Nat) (φ : Phi) : Option H.Val := Steps.inc φ p >>= H.evalOp e

/-- A removed phi's operand from `p` evaluates, to a value that fits the phi's type. -/
theorem phi_removed {e : HEnv} {p : Nat} {φ : Phi} (hφ : RmPhi c.structs f f' φ) {o : Operand}
    (ho : Steps.inc φ p = some o) (hok : OperandOk f c.structs e o) :
    ∃ v, phiEval e p φ = some v ∧ v.fitsIn c.structs φ.ty = true := by
  have harg := List.all_eq_true.mp hφ.1 (o, p) (Steps.inc_mem ho)
  obtain ⟨val, hval, hfit⟩ := hok
  refine ⟨val, by simp [phiEval, ho, hval], ?_⟩
  cases o with
  | var x => exact hfit x φ.ty rfl (decl_of_lookup (of_decide_eq_true harg))
  | imm b n =>
    simp only [H.evalOp, Option.some.injEq] at hval
    subst hval
    exact harg

theorem drops_phi_vals {e : HEnv} {p : Nat} :
    ∀ {ds : List Phi}, (∀ d ∈ ds, RmPhi c.structs f f' d) →
      (∀ φ ∈ ds, ∃ o, Steps.inc φ p = some o ∧ OperandOk f c.structs e o) →
      ∃ vals, ds.mapM (phiEval e p) = some vals ∧ vals.length = ds.length ∧
        ∀ z ∈ (ds.map fun φ => (φ.dst, φ.ty)).zip vals,
          z.1.1 ∉ f'.ids ∧ z.2.fitsIn c.structs z.1.2 = true
  | [], _, _ => ⟨[], rfl, rfl, fun z hz => by simp at hz⟩
  | d :: ds, hds, hpo => by
    obtain ⟨o, ho, hok⟩ := hpo d (List.mem_cons_self ..)
    obtain ⟨v, hv, hfit⟩ := phi_removed (hds d (List.mem_cons_self ..)) ho hok
    obtain ⟨vals, hvs, hl, hz⟩ := drops_phi_vals (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (fun φ hφ => hpo φ (List.mem_cons_of_mem _ hφ))
    refine ⟨v :: vals, by rw [List.mapM_cons, hv, hvs]; rfl, by simp [hl], ?_⟩
    intro z hmem
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact ⟨(hds d (List.mem_cons_self ..)).2, hfit⟩
    · exact hz z hmem

/-- The input's phis evaluate: the output's kept ones to the same values, the removed ones to
    values that fit; the pairs of dsts and values merge. -/
theorem phis_vals {p : Nat} {e' e : HEnv} (hle : Sub e' e) :
    ∀ {out inp : List Phi}, Merge (RmPhi c.structs f f') out inp →
      (∀ φ ∈ inp, ∃ o, Steps.inc φ p = some o ∧ OperandOk f c.structs e o) →
      ∀ {vals' : List H.Val}, out.mapM (phiEval e' p) = some vals' →
        ∃ vals, inp.mapM (phiEval e p) = some vals ∧ vals.length = inp.length ∧
          Merge (fun z : (Nat × Ty) × H.Val => z.1.1 ∉ f'.ids ∧ z.2.fitsIn c.structs z.1.2 = true)
            ((out.map fun φ => (φ.dst, φ.ty)).zip vals') ((inp.map fun φ => (φ.dst, φ.ty)).zip vals)
  | _, _, .last hds, hpo, vals', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨vals, hv, hl, hz⟩ := drops_phi_vals hds hpo
    exact ⟨vals, hv, hl, by simpa using Merge.last hz⟩
  | _, _, .cons (ds := ds) (a := a) (out := out) (inp := inp) hds hm, hpo, vals', h => by
    rw [List.mapM_cons] at h
    cases ha : phiEval e' p a with
    | none => rw [ha] at h; simp at h
    | some v' =>
      cases hr : out.mapM (phiEval e' p) with
      | none => rw [ha, hr] at h; simp at h
      | some vals₂' =>
        rw [ha, hr] at h
        simp at h
        subst h
        obtain ⟨vs, hvs, hvl, hz⟩ :=
          drops_phi_vals hds (fun φ hφ => hpo φ (List.mem_append_left _ hφ))
        obtain ⟨vals₂, hv₂, hl₂, hm₂⟩ := phis_vals hle hm
          (fun φ hφ => hpo φ (List.mem_append_right _ (List.mem_cons_of_mem _ hφ))) hr
        have hav : phiEval e p a = some v' := by
          cases hi : Steps.inc a p with
          | none => simp [phiEval, hi] at ha
          | some o =>
            simp only [phiEval, hi] at ha ⊢
            exact evalOp_mono hle ha
        refine ⟨vs ++ v' :: vals₂, ?_, by simp [hvl, hl₂], ?_⟩
        · rw [List.mapM_append, hvs]
          simp [List.mapM_cons, hav, hv₂]
        · simp only [List.map_append, List.map_cons]
          rw [List.zip_append (by simp [hvl])]
          exact Merge.cons hz hm₂

end phis

/-! ## Entering a block -/

/-- Entering a block (for any validated `T`): the input's `enter` binds what the output's does, and the removed phis. -/
theorem enter_rmW {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {b : Nat} {bb ob : HBlock} (hbb : f.block? b = some bb) (hob : ob ∈ f'.blocks)
    (hphis : Merge (RmPhi c.structs f f') ob.phis bb.phis) {prev : Option Nat} {e' e : HEnv}
    (hbi : BlockInvW f T c.structs e prev b) (hle : Sub e' e) (hod : ∀ k, k ∉ f'.ids → e'[k]? = none)
    (hnone : prev = none → bb.phis = []) {e₁' : HEnv}
    (h : (HLang c I).enter e' prev ob = some e₁') :
    ∃ e₁, (HLang c I).enter e prev bb = some e₁ ∧ Sub e₁' e₁ := by
  cases prev with
  | none =>
    have hob' : ob.phis = [] := by
      cases hp : ob.phis with
      | nil => rfl
      | cons φ rest => simp [Lang.enter, hSyn, hp] at h
    have hbp := hnone rfl
    refine ⟨e, ?_, ?_⟩
    · simp [Lang.enter, hbp, H.bindVals, hSyn]
    · simp [Lang.enter, hob', H.bindVals, hSyn] at h
      subst h
      exact hle
  | some p =>
    have hpo := phi_operandW hP hbi hbb
    change ((ob.phis.mapM (phiEval e' p)) >>= fun vals =>
      H.bindVals c.structs e' (ob.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁' at h
    cases hm : ob.phis.mapM (phiEval e' p) with
    | none => rw [hm] at h; cases h
    | some vals' =>
      rw [hm] at h
      have h : H.bindVals c.structs e' (ob.phis.map fun φ => (φ.dst, φ.ty)) vals' = some e₁' := h
      obtain ⟨vals, hvals, hlen, hmz⟩ := phis_vals hle hphis hpo hm
      rw [bindVals_iff] at h
      obtain ⟨hl', hfit', rfl⟩ := h
      refine ⟨((bb.phis.map fun φ => (φ.dst, φ.ty)).zip vals).foldl
        (fun env x => env.insert x.1.1 x.2) e, ?_, ?_⟩
      · change (bb.phis.mapM (phiEval e p) >>= fun vals =>
          H.bindVals c.structs e (bb.phis.map fun φ => (φ.dst, φ.ty)) vals) = _
        rw [hvals]
        refine bindVals_iff.mpr ⟨by simp [hlen], fun z hz => ?_, rfl⟩
        rcases Merge.mem hmz z hz with hz' | hz'
        · exact hfit' z hz'
        · exact hz'.2
      · refine foldl_merge (fun _ _ => rfl) hmz (fun z hz => ?_) hle hod
        obtain ⟨hz1, -⟩ := List.of_mem_zip hz
        obtain ⟨φ, hφ, hφz⟩ := List.mem_map.mp hz1
        rw [← hφz]
        exact phi_dst_ids hob hφ

/-- Entering a block: the input's `enter` binds what the output's does, and the removed phis. -/
theorem enter_rm {c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} (hP : hPre f = true) {b : Nat}
    {bb ob : HBlock} (hbb : f.block? b = some bb) (hob : ob ∈ f'.blocks)
    (hphis : Merge (RmPhi c.structs f f') ob.phis bb.phis) {prev : Option Nat} {e' e : HEnv}
    (hbi : BlockInv f c.structs e prev b) (hle : Sub e' e) (hod : ∀ k, k ∉ f'.ids → e'[k]? = none)
    (hnone : prev = none → bb.phis = []) {e₁' : HEnv}
    (h : (HLang c I).enter e' prev ob = some e₁') :
    ∃ e₁, (HLang c I).enter e prev bb = some e₁ ∧ Sub e₁' e₁ :=
  enter_rmW hP hbb hob hphis hbi hle hod hnone h

/-! ## The blocks -/

theorem blocks_find {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {f f' : HFunc} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRm structs globals syms f f') l' l → ∀ {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ BlockRm structs globals syms f f' b' b
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {f f' : HFunc} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRm structs globals syms f f') l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-- The entry has no phis (`cfgOk`), for any validated `T`. -/
theorem entry_phisW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {e : HBlock} (he : f.blocks.head? = some e) :
    e.phis = [] := by
  have hc := hPreWith_cfgOk hP
  unfold Func.cfgOk at hc
  rw [skel_head f he] at hc
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
  exact hc.1.1

/-- The entry has no phis (`cfgOk`). -/
theorem entry_phis {f : HFunc} (hP : hPre f = true) {e : HBlock} (he : f.blocks.head? = some e) :
    e.phis = [] :=
  entry_phisW hP he

/-! ## The function -/

/-- An accepted pair of functions with any validated dominator tree `T` is a refinement, at every call relation. -/
theorem adce_simW {c : H.Ctx} {I : ExecutionEnv} {syms : List String} {T : Steps.DomTree} {f f' : HFunc}
    (hsyms : SymsDeclared c syms) (hs : SpecW c.structs c.globals syms T f f') :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  intro C C' hC ρ args' args st' st o' ha hst ⟨e₀', env', he₀', hp', hr'⟩
  have hF := fundH c I
  have hL := rmLawsH c I
  have hst' : st' = st := hst
  subst hst'
  have hdefB : ∀ b ∈ hSyn.blocks f', (∀ φ ∈ hSyn.phis b, Defines hSyn f' φ.dst) ∧
      ∀ s ∈ hSyn.body b, ∀ d ∈ hSyn.dsts s, Defines hSyn f' d.1 := fun b hb =>
    ⟨fun φ hφ => .inr ⟨b, hb, .inl (List.mem_map_of_mem hφ)⟩,
     fun s hs d hd => .inr ⟨b, hb, .inr ⟨s, hs, List.mem_map_of_mem hd⟩⟩⟩
  have hW := SccpLoad.refsOf_wf c.structs f
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ OutD c I f' e' ∧ BlockInvW f T c.structs e p b ∧ FoldRules.SRInv (SccpLoad.refsOf c.structs f) e ∧
      (p = none → ∀ bb, f.block? b = some bb → bb.phis = []) ∧ Sub e' e ∧ st' = st
  have sim : Sim (HLang c I) C' C f' f Q ((Rel.eqSub (HLang c I)).fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hod, hbi, hsr, hnone, hle, hst₁⟩ h₁
    subst p₀
    subst id₀
    have hst₁' : st₁' = st₁ := hst₁
    subst hst₁'
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, htm, hphis, hbody⟩ := blocks_find hs.blocks hob
    have hobm := List.mem_of_find?_eq_some hob
    obtain ⟨e₁, he₁, hle₁⟩ := enter_rmW hs.pre hbb hobm hphis hbi hle (outDef_ids hod) (fun h => hnone h bb hbb) he₁'
    have hpi := point_zeroW hs.pre hbi hbb he₁
    have hbbm := List.mem_of_find?_eq_some hbb
    have hsr₁ := FoldRules.srinv_enter hW hbbm hsr ((enter_eq c I e p bb).trans he₁)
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
    · obtain ⟨bo, hbo, hbr⟩ := body_simW hsyms hC hs.pre hbb hbi.reach hbody (k := 0)
        (by simp) (hdefB ob hobm).2 hod₁ hpi hsr₁ hle₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := body_simW hsyms hC hs.pre hbb hbi.reach hbody (k := 0)
        (by simp) (hdefB ob hobm).2 hod₁ hpi hsr₁ hle₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
        have hst₂' : st₂' = st₂ := hst₂
        subst hst₂'
        have ht'' : (HLang c I).term e₂' st₂' ob.term r' := ht'
        rw [htm] at ht''
        obtain ⟨r, hr, hrr⟩ := hF.term he₂ rfl ht''
        have hod₂ : OutD c I f' e₂' := OutDef.body hL hb' (hdefB ob hobm).2 hod₁
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            have hst₃' : st₃' = st₃ := hst₃
            subst hst₃'
            exact .inr ⟨_, ⟨rfl, rfl, hod₂, oneBlock_invW hs.pre hbi (.goto hbb he₁ hbo hr),
              srinv_body hW hbbm hbo (fun _ h => h) hsr₁, fun h => by simp at h, Rel.eqSub_env he₂, rfl⟩,
              fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              (Rel.eqSub (HLang c I)).le_trans hle₂ hle₃, hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- The entry.
  have hod₀ : OutD c I f' env' :=
    OutDef.bind hL (fun k _ => by simp) (fun d hd => .inl (List.mem_map_of_mem hd)) hp'
  have hp₂ : (HLang c I).bindV ∅ (hSyn.params f) args' = some env' := by
    show H.bindVals c.structs ∅ f.params args' = some env'
    rw [← hs.params]
    exact hp'
  obtain ⟨env, hp, henv⟩ := hF.bindV (hF.env_empty ρ) ha hp₂
  obtain ⟨e₀, hh, hid⟩ := blocks_head hs.blocks he₀'
  have hfirst : ∀ bb, f.block? e₀.id = some bb → bb.phis = [] := by
    intro bb hbb
    have hf : f.block? e₀.id = some e₀ := by
      cases hfb : f.blocks with
      | nil => simp [hfb] at hh
      | cons x rest =>
        simp only [hfb, List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp [HFunc.block?, hfb]
    rw [hf] at hbb
    cases hbb
    exact entry_phisW hs.pre hh
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, hSyn.bid e₀, st')
    ⟨rfl, hid, hod₀, entry_invW hs.pre hh hp, FoldRules.srinv_params hW hp, fun _ => hfirst, Rel.eqSub_env henv, rfl⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

/-- An accepted pair of functions is a refinement, at every call relation: from the same
    arguments and state, the output's run is the input's, which halts `ub` or goes on to the same
    result. -/
theorem adce_sim {c : H.Ctx} {I : ExecutionEnv} {syms : List String} {f f' : HFunc}
    (hsyms : SymsDeclared c syms) (hs : Spec c.structs c.globals syms f f') :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  adce_simW (T := f.dom) hsyms ⟨hs.pre, hs.params, hs.blocks⟩

/-- Soundness of `checkFuncSNoPre` given any validated dominator tree `T` for `f`. -/
theorem checkFuncSNoPre_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {T : Steps.DomTree} {f f' : HFunc}
    (hpre : hPreWith f.skel T = true) (h : checkFuncSNoPre structs globals syms f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hsyms : SymsDeclared c syms) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  subst hc hg
  exact adce_simW hsyms (checkFuncSNoPre_spec hpre h)

/-- Soundness of `checkFuncNoPre` given any validated dominator tree `T` for `f`. -/
theorem checkFuncNoPre_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' : HFunc}
    (hpre : hPreWith f.skel T = true) (h : checkFuncNoPre structs globals f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkFuncSNoPre_sound hpre h c I hc hg fun _ hn => nomatch hn

/-- Soundness of `checkFuncSWithDom` for any supplied dominator tree `T`. -/
theorem checkFuncSWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {T : Steps.DomTree} {f f' : HFunc}
    (h : checkFuncSWithDom structs globals syms T f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hsyms : SymsDeclared c syms) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  subst hc hg
  exact adce_simW hsyms (checkFuncSWithDom_spec h)

/-- Soundness of `checkFuncWithDom` for any supplied dominator tree `T`. -/
theorem checkFuncWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' : HFunc} (h : checkFuncWithDom structs globals T f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkFuncSWithDom_sound h c I hc hg fun _ hn => nomatch hn

/-- An accepted pair, in a context that declares the symbols the check was given, is a refinement. -/
theorem checkFuncS_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {f f' : HFunc} (h : checkFuncS structs globals syms f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hsyms : SymsDeclared c syms) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  subst hc hg
  exact adce_sim hsyms (checkFuncS_spec h)

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  checkFuncS_sound h c I hc hg fun _ hn => nomatch hn

end Fe.Sonatina.Cfg.AdceH
