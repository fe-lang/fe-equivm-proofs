import Fe.Sonatina.Cfg.Collapse
import Fe.Sonatina.Cfg.AdceHOps

/-!
# A collapsed branch is a refinement (`s3/adce3`)

`Collapse.checkFunc g c` is a `FuncSim` of `g` at `Rel.eq`.  The proof is `Tunnel`'s (`tunnel_sim`), with a
terminator that is not related slot by slot: where `c` has `jump x` and `g` has a `br` or `br_table`, `g`
evaluates its operands, which are scalars (`local_scalar`: an immediate, or a value the block defines once
at a value type, bound to a value that fits it by the block's own `enter` and `bindVals`), goes to a target
that reaches `x`, and runs the empty blocks to `x` (`chase_run`: each keeps the environment and the state).
`c` enters `x` from the block `q`, `g` from the last empty block; the phis of `x` take the same operands.
-/

namespace Fe.Sonatina.Cfg.Collapse

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH

theorem phisAligned_refl : ∀ ps : List Phi, phisAligned ps ps = true
  | [] => rfl
  | p :: ps => by simp [phisAligned, phisAligned_refl ps]

theorem phisAgree_refl (q : Nat) : ∀ ps : List Phi, phisAgree q q ps ps = true
  | [] => rfl
  | p :: ps => by simp [phisAgree, phisAgree_refl q ps]

/-! ## A local operand is a scalar after the block's run -/

section locals

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem body_frame {v : Nat} :
    ∀ {ss : List HStmt} {e e' : (HLang c I).Env} {st st' : (HLang c I).St},
      ExecBodyO (HLang c I) C e ss st (.cont e' st') →
      (ss.flatMap (·.dsts)).filter (·.1 == v) = [] → e'[v]? = e[v]? := by
  intro ss e e' st st' h
  generalize hbo : BOut.cont e' st' = bo at h
  induction h with
  | nil => intro _; cases hbo; rfl
  | @step env₀ env₁ s rest st₀ st₁ vs o hs hbv hr ih =>
    intro hf
    simp only [List.flatMap_cons, List.filter_append, List.append_eq_nil_iff,
      List.filter_eq_nil_iff, beq_iff_eq] at hf
    have hv : v ∉ s.dsts.map (·.1) := fun hm => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      exact hf.1 d hd rfl
    have hrest : (rest.flatMap (·.dsts)).filter (·.1 == v) = [] := by
      simpa [List.filter_eq_nil_iff] using hf.2
    rw [ih hbo hrest]
    exact (DefinedH.bindVals_get hbv).1 v hv
  | halt => cases hbo
  | @call env₀ env₁ s rest st₀ st₁ g as vs rs o hs ha hc hbv hr ih =>
    intro hf
    simp only [List.flatMap_cons, List.filter_append, List.append_eq_nil_iff,
      List.filter_eq_nil_iff, beq_iff_eq] at hf
    have hv : v ∉ s.dsts.map (·.1) := fun hm => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      exact hf.1 d hd rfl
    have hrest : (rest.flatMap (·.dsts)).filter (·.1 == v) = [] := by
      simpa [List.filter_eq_nil_iff] using hf.2
    rw [ih hbo hrest]
    exact (DefinedH.bindVals_get hbv).1 v hv
  | callHalt => cases hbo

theorem body_get {v : Nat} {d : Nat × Ty} :
    ∀ {ss : List HStmt} {e e' : (HLang c I).Env} {st st' : (HLang c I).St},
      ExecBodyO (HLang c I) C e ss st (.cont e' st') →
      (ss.flatMap (·.dsts)).filter (·.1 == v) = [d] →
      ∃ val, e'[v]? = some val ∧ val.fitsIn c.structs d.2 = true := by
  intro ss e e' st st' h
  generalize hbo : BOut.cont e' st' = bo at h
  induction h with
  | nil => intro hf; simp at hf
  | @step env₀ env₁ s rest st₀ st₁ vs o hs hbv hr ih =>
    intro hf
    simp only [List.flatMap_cons, List.filter_append, List.append_eq_singleton_iff] at hf
    subst hbo
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih rfl h2
    · have hmem : d ∈ s.dsts.filter (·.1 == v) := h1 ▸ List.mem_singleton_self d
      have hdm : d ∈ s.dsts := (List.mem_filter.mp hmem).1
      have hdv : d.1 = v := beq_iff_eq.mp (List.mem_filter.mp hmem).2
      obtain ⟨val, d', hd', hd'1, hget, hfit⟩ := (DefinedH.bindVals_get hbv).2 d hdm
      have hd'f : d' ∈ s.dsts.filter (·.1 == v) :=
        List.mem_filter.mpr ⟨hd', beq_iff_eq.mpr (hd'1.trans hdv)⟩
      rw [h1] at hd'f
      have hdd : d' = d := List.mem_singleton.mp hd'f
      have hfr := body_frame hr h2
      refine ⟨val, ?_, hdd ▸ hfit⟩
      rw [hfr, ← hdv]
      exact hget
  | halt => cases hbo
  | @call env₀ env₁ s rest st₀ st₁ g as vs rs o hs ha hc hbv hr ih =>
    intro hf
    simp only [List.flatMap_cons, List.filter_append, List.append_eq_singleton_iff] at hf
    subst hbo
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih rfl h2
    · have hmem : d ∈ s.dsts.filter (·.1 == v) := h1 ▸ List.mem_singleton_self d
      have hdm : d ∈ s.dsts := (List.mem_filter.mp hmem).1
      have hdv : d.1 = v := beq_iff_eq.mp (List.mem_filter.mp hmem).2
      obtain ⟨val, d', hd', hd'1, hget, hfit⟩ := (DefinedH.bindVals_get hbv).2 d hdm
      have hd'f : d' ∈ s.dsts.filter (·.1 == v) :=
        List.mem_filter.mpr ⟨hd', beq_iff_eq.mpr (hd'1.trans hdv)⟩
      rw [h1] at hd'f
      have hdd : d' = d := List.mem_singleton.mp hd'f
      have hfr := body_frame hr h2
      refine ⟨val, ?_, hdd ▸ hfit⟩
      rw [hfr, ← hdv]
      exact hget
  | callHalt => cases hbo

/-- After the block's phis are bound and its statements run, an operand `localOp` accepts evaluates to a
    scalar. -/
theorem local_scalar {b : HBlock} {o : Operand} (ho : localOp b o = true) {prev : Option Nat}
    {e e₁ e₂ : HEnv} {st st₂ : H.State} (he : (HLang c I).enter e prev b = some e₁)
    (hbo : ExecBodyO (HLang c I) C e₁ b.body st (.cont e₂ st₂)) :
    ∃ x, H.evalOp e₂ o = some x ∧ x.isScalar = true := by
  cases o with
  | imm bits n => exact ⟨.int bits n, rfl, rfl⟩
  | var v =>
    rcases hf : (defs b).filter (·.1 == v) with _ | ⟨d, _ | ⟨d', rest⟩⟩
    · simp [localOp, hf] at ho
    swap
    · simp [localOp, hf] at ho
    simp only [localOp, hf] at ho
    have hmem : d ∈ (defs b).filter (·.1 == v) := hf ▸ List.mem_singleton_self d
    have hdv : d.1 = v := beq_iff_eq.mp (List.mem_filter.mp hmem).2
    have hscalar : ∀ val : H.Val, val.fitsIn c.structs d.2 = true → val.isScalar = true := fun val hv => by
      rw [Val.fitsIn_eq_fits_of_value ho] at hv
      exact Val.isScalar_of_fits hv
    simp only [defs, List.filter_append, List.append_eq_singleton_iff] at hf
    rcases hf with ⟨hphi, hbody⟩ | ⟨hphi, hbody⟩
    · -- no phi defines `v`, one statement does
      obtain ⟨val, hval, hfit⟩ := body_get hbo hbody
      exact ⟨val, hval, hscalar val hfit⟩
    · -- a phi defines `v`, no statement does
      have hfr := body_frame hbo hbody
      unfold Lang.enter at he
      change ((b.phis.mapM fun φ => prev >>= Steps.inc φ >>= H.evalOp e) >>= fun vals =>
        H.bindVals c.structs e (b.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁ at he
      cases hm : b.phis.mapM (fun φ => prev >>= Steps.inc φ >>= H.evalOp e) with
      | none => rw [hm] at he; cases he
      | some vals =>
        rw [hm] at he
        have he' : H.bindVals c.structs e (b.phis.map fun φ => (φ.dst, φ.ty)) vals = some e₁ := he
        have hmem' : d ∈ (b.phis.map fun φ => (φ.dst, φ.ty)).filter (·.1 == v) :=
          hphi ▸ List.mem_singleton_self d
        have hdm : d ∈ b.phis.map (fun φ => (φ.dst, φ.ty)) := (List.mem_filter.mp hmem').1
        obtain ⟨val, d', hd', hd'1, hget, hfit⟩ := (DefinedH.bindVals_get he').2 d hdm
        have hd'f : d' ∈ (b.phis.map fun φ => (φ.dst, φ.ty)).filter (·.1 == v) :=
          List.mem_filter.mpr ⟨hd', beq_iff_eq.mpr (hd'1.trans hdv)⟩
        rw [hphi] at hd'f
        have hdd : d' = d := List.mem_singleton.mp hd'f
        refine ⟨val, ?_, hscalar val (hdd ▸ hfit)⟩
        show e₂[v]? = some val
        rw [hfr, ← hdv]
        exact hget

end locals

/-! ## The terminator -/

theorem step_br {I : ExecutionEnv} {e : HEnv} {st : H.State} {cnd : Operand} {nz z : Nat} {x : H.Val}
    (hx : H.evalOp e cnd = some x) (hs : x.isScalar = true) :
    H.stepTerm I e st (.base (.br cnd nz z)) = .goto (if st.word x != 0 then nz else z) := by
  simp [H.stepTerm, hx, hs]

theorem mapM_caseEval {w : H.Val → Nat} {e : HEnv} :
    ∀ cs : List (Operand × Nat), (∀ k ∈ cs, ∃ y, H.evalOp e k.1 = some y ∧ y.isScalar = true) →
      ∃ vals, cs.mapM (H.caseEval w e) = some vals ∧ ∀ p ∈ vals, ∃ k ∈ cs, k.2 = p.2
  | [], _ => ⟨[], rfl, fun p hp => by simp at hp⟩
  | k :: cs, h => by
    obtain ⟨y, hy, hys⟩ := h k (List.mem_cons_self ..)
    obtain ⟨vals, hv, hm⟩ := mapM_caseEval cs (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    refine ⟨(w y, k.2) :: vals, ?_, ?_⟩
    · rw [List.mapM_cons, hv]
      simp [H.caseEval, hy, H.scalarWord, hys]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨k, List.mem_cons_self .., rfl⟩
      · obtain ⟨k', hk', h2⟩ := hm p hp
        exact ⟨k', List.mem_cons_of_mem _ hk', h2⟩

theorem step_brTable {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : Operand} {d₀ : Nat}
    {cs : List (Operand × Nat)} {x : H.Val} (hx : H.evalOp e s = some x) (hs : x.isScalar = true)
    (hk : ∀ k ∈ cs, ∃ y, H.evalOp e k.1 = some y ∧ y.isScalar = true) :
    ∃ dest, H.stepTerm I e st (.base (.brTable s (some d₀) cs)) = .goto dest ∧
      (dest = d₀ ∨ ∃ k ∈ cs, k.2 = dest) := by
  obtain ⟨vals, hv, hm⟩ := mapM_caseEval (w := st.word) cs hk
  rcases hf : vals.find? (·.1 == st.word x) with _ | p
  · exact ⟨d₀, by simp [H.stepTerm, hx, hv, hs, hf], .inl rfl⟩
  · obtain ⟨k, hk', h2⟩ := hm p (List.mem_of_find?_eq_some hf)
    exact ⟨p.2, by simp [H.stepTerm, hx, hv, hs, hf], .inr ⟨k, hk', h2⟩⟩

theorem reaches_spec {g : HFunc} {q d x : Nat} (h : reaches g q d x = true) :
    ∃ l, chaseEnd g x g.blocks.length q d = some l ∧
      ∀ bx, g.block? x = some bx → phisAgree q l bx.phis bx.phis = true := by
  unfold reaches at h
  rcases hc : chaseEnd g x g.blocks.length q d with _ | l
  · rw [hc] at h; cases h
  · rw [hc] at h
    refine ⟨l, rfl, fun bx hbx => ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact phisAgree_refl _ _
    · simpa [agreeAt, hbx] using h

/-- The input's terminator, when `termOk` accepts `jump x` for it other than by equality, and the operands
    it evaluates are scalars, goes to a target that reaches `x`. -/
theorem collapse_goes {g : HFunc} {b : HBlock} {x : Nat} (I : ExecutionEnv) {e : HEnv} {st : H.State}
    (hok : termOk g b (.base (.jump x)) = true) (hne : (HTerm.base (.jump x)) ≠ b.term)
    (hsc : ∀ o, localOp b o = true → ∃ y, H.evalOp e o = some y ∧ y.isScalar = true) :
    ∃ d, H.stepTerm I e st b.term = .goto d ∧ reaches g b.id d x = true := by
  unfold termOk at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | h
  · exact absurd h hne
  generalize b.term = t at h
  rcases t with t | _ | _
  · rcases t with _ | ⟨cnd, nz, z⟩ | ⟨s, dflt, cs⟩ | _ | _ | _ | _ | _ | _ | _
    · simp at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hl, h1⟩, h2⟩ := h
      obtain ⟨y, hy, hys⟩ := hsc cnd hl
      refine ⟨_, step_br hy hys, ?_⟩
      split <;> assumption
    · cases dflt with
      | none => simp at h
      | some d₀ =>
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨hl, h0⟩, hcs⟩ := h
        obtain ⟨y, hy, hys⟩ := hsc s hl
        obtain ⟨dest, hd, hr⟩ := step_brTable (I := I) (e := e) (st := st) (cs := cs) (d₀ := d₀) hy hys
          (fun k hk => hsc k.1 (by simpa using (hcs k hk).1))
        refine ⟨dest, hd, ?_⟩
        rcases hr with rfl | ⟨k, hk, rfl⟩
        · exact h0
        · simpa using (hcs k hk).2
    all_goals simp at h
  all_goals simp at h

/-- The terminator of the output is the input's, or the `jump` that `termOk` accepts for it. -/
theorem termOk_cases {g : HFunc} {b : HBlock} {t' : HTerm} (h : termOk g b t' = true) :
    t' = b.term ∨ ∃ x, t' = .base (.jump x) ∧ termOk g b (.base (.jump x)) = true ∧
      (HTerm.base (.jump x)) ≠ b.term := by
  by_cases heq : t' = b.term
  · exact .inl heq
  refine .inr ?_
  have h' := h
  unfold termOk at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · exact absurd h' heq
  rcases t' with t | _ | _ | _ | _
  · rcases t with d | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact ⟨d, rfl, h, heq⟩
    all_goals (generalize b.term = u at h'; rcases u with u | _ | _ | _ | _ <;> (try cases u) <;> simp at h')
  all_goals (generalize b.term = u at h'; rcases u with u | _ | _ | _ | _ <;> (try cases u) <;> simp at h')

/-! ## Running through the empty blocks -/

section chase

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- From the block `last`, which jumped to `d`: the empty blocks to `x`, entered from `l`, are runs from
    `d`. -/
theorem chase_run {g : HFunc} {x : Nat} :
    ∀ {n last d l : Nat}, chaseEnd g x n last d = some l →
      ∀ (e : HEnv) (st : H.State) {o : (HLang c I).FO},
        ExecBlocksO (HLang c I) C g (e, some l, x, st) o →
        ExecBlocksO (HLang c I) C g (e, some last, d, st) o
  | 0, _, _, _, h => by simp [chaseEnd] at h
  | n + 1, last, d, l, h => by
    intro e st o ho
    unfold chaseEnd at h
    by_cases hd : (d == x) = true
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hdx : d = x := beq_iff_eq.mp hd
      subst hdx
      exact ho
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      rcases hb : g.block? d with _ | r
      · simp [hb] at h
      · simp only [hb] at h
        by_cases he : (r.phis.isEmpty && r.body.isEmpty) = true
        · simp only [he, ↓reduceIte] at h
          simp only [Bool.and_eq_true, List.isEmpty_iff] at he
          obtain ⟨hph, hbd⟩ := he
          generalize hT : r.term = T at h
          rcases T with t | _ | _
          · rcases t with d₂ | _ | _ | _ | _ | _ | _ | _ | _ | _
            · simp only at h
              have hr := chase_run h e st ho
              refine .next (.goto (b := r) (env₁ := e) (st₂ := st) hb ?_ ?_ ?_) hr
              · simp [Lang.enter, hSyn, hph, H.bindVals]
              · show ExecBodyO (HLang c I) C e r.body st (.cont e st)
                rw [hbd]; exact .nil
              · show hTRes st (H.stepTerm I e st r.term) = _
                rw [hT]; simp [H.stepTerm, hTRes]
            all_goals simp at h
          all_goals simp at h
        · simp [he] at h

end chase

/-! ## The simulation -/

/-- The output enters a block from `q` where the input enters it from `last`: the same phis, so the same
    operands. -/
def PrevOk (g : HFunc) (p' p : Option Nat) (b : Nat) : Prop :=
  (p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧
    ∀ bx, g.block? b = some bx → phisAgree q last bx.phis bx.phis = true

theorem collapse_exec {c : H.Ctx} {I : ExecutionEnv} {g g' : HFunc} (hs : Spec g g')
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.eq (HLang c I)) C' C) {args : List H.Val}
    {st : H.State} {o' : (HLang c I).FO} (h : ExecFuncO (HLang c I) C' g' args st o') :
    ∃ o, ExecFuncO (HLang c I) C g args st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    e = e' ∧ st = st' ∧ b = b' ∧ PrevOk g p' p b
  have sim : Sim (HLang c I) C' C g' g Q Eq := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨rfl, rfl, rfl, hprev⟩ h₁
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hphis, hbody, hterm⟩ := blocks_find hs.blocks hob
    have hbbid : bb.id = b := by
      have h1 := List.find?_some hbb
      have h2 : (bb.id == b) = true := h1
      exact beq_iff_eq.mp h2
    have hbb' : g.block? b = some bb := hbb
    have hal : phisAligned (hSyn.phis ob) (hSyn.phis bb) = true := by
      show phisAligned ob.phis bb.phis = true
      rw [hphis]; exact phisAligned_refl _
    have hprev' : (p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧
        phisAgree q last (hSyn.phis ob) (hSyn.phis bb) = true := by
      rcases hprev with h | ⟨q, last, rfl, rfl, hag⟩
      · exact .inl h
      · refine .inr ⟨q, last, rfl, rfl, ?_⟩
        show phisAgree q last ob.phis bb.phis = true
        rw [hphis]; exact hag bb hbb'
    have he₁ : (HLang c I).enter e p bb = some e₁' := by rw [enter_agree hal hprev']; exact he₁'
    have hbd : hSyn.body ob = hSyn.body bb := hbody
    rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
    · rw [hbd] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | cont _ _ => simp [Rel.bres] at hbr
      | halt x =>
        have hx : x' = x := hbr
        subst hx
        exact .inr ⟨_, .done (.bodyHalt hbb' he₁ hbo), rfl⟩
    · rw [hbd] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | halt x => simp [Rel.bres] at hbr
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, -, he₂, hst₂⟩ := hbr
        have hee : e₂' = e₂ := he₂
        have hss : st₂' = st₂ := hst₂
        subst e₂'
        subst st₂'
        rcases termOk_cases hterm with heq | ⟨x, hx, hok, hne⟩
        · have ht'' : (HLang c I).term e₂ st₂ (hSyn.term bb) r' := by
            have : hSyn.term ob = hSyn.term bb := heq
            rw [← this]; exact ht'
          cases r' with
          | goto d' st₃' =>
            have hst₃ : st₃' = st₂ := by
              have := ht''
              simp only [HLang] at this
              rcases hh : H.stepTerm I e₂ st₂ (hSyn.term bb) <;> rw [hh] at this <;>
                simp [hTRes] at this
              exact this.2.symm
            subst hst₃
            exact .inr ⟨(e₂, some b, d', st₃'), ⟨rfl, rfl, rfl, .inr ⟨b, b, rfl, rfl,
              fun bx _ => phisAgree_refl _ _⟩⟩, fun o ho => .next (.goto hbb' he₁ hbo ht'') ho⟩
          | ret vs' st₃' => exact .inr ⟨_, .done (.ret hbb' he₁ hbo ht''), rfl⟩
          | halt x' => exact .inr ⟨_, .done (.halt hbb' he₁ hbo ht''), rfl⟩
        · have hobt : H.stepTerm I e₂ st₂ ob.term = .goto x := by rw [hx]; simp [H.stepTerm]
          have ht2 : hTRes st₂ (H.stepTerm I e₂ st₂ ob.term) = some r' := ht'
          rw [hobt] at ht2
          simp only [hTRes, Option.some.injEq] at ht2
          subst ht2
          have hsc : ∀ o, localOp bb o = true → ∃ y, H.evalOp e₂ o = some y ∧ y.isScalar = true :=
            fun o ho => local_scalar ho he₁ hbo
          obtain ⟨d, hstep, hreach⟩ := collapse_goes I (st := st₂) hok hne hsc
          obtain ⟨l, hch, hagree⟩ := reaches_spec hreach
          rw [hbbid] at hch hagree
          have hterm_in : (HLang c I).term e₂ st₂ (hSyn.term bb) (.goto d st₂) := by
            show hTRes st₂ (H.stepTerm I e₂ st₂ bb.term) = _
            rw [hstep]; rfl
          exact .inr ⟨(e₂, some l, x, st₂), ⟨rfl, rfl, rfl, .inr ⟨b, l, rfl, rfl, hagree⟩⟩,
            fun o ho => .next (.goto hbb' he₁ hbo hterm_in) (chase_run hch e₂ st₂ ho)⟩
  -- The entry.
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  obtain ⟨e₀, hh, hid⟩ := blocks_head hs.blocks he₀'
  have hparams : hSyn.params g' = hSyn.params g := hs.params
  rw [hparams] at hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, hSyn.bid e₀, st)
    ⟨rfl, rfl, hid.symm, .inl ⟨rfl, rfl⟩⟩
  exact ⟨o, ⟨e₀, env', hh, hp', ho⟩, hor⟩

/-- An accepted collapse is a `FuncSim` at equality, in every context. -/
theorem collapse_funcSim {g c' : HFunc} (h : checkFunc g c' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eq (HLang c I)) c' g := by
  intro C C' hC ρ args' args st' st o' ha hs h'
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := collapse_exec (checkFunc_spec h) hC h'
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)


/-! ## Collapsing branches with dominating value-typed conditions/keys -/

structure SpecDom (T : Steps.DomTree) (g c : HFunc) : Prop where
  hpre : hPreWith g.skel T = true
  params : c.params = g.params
  blocks : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
    termOkDomM (Steps.defsOf g.skel) T g.tyMap (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b b'.term = true)
    c.blocks g.blocks

theorem checkFuncDomWith_spec {T : Steps.DomTree} {g c : HFunc} (h : checkFuncDomWith T g c = true) : SpecDom T g c := by
  simp only [checkFuncDomWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hP, -⟩, hparams⟩, hlen⟩, hall⟩ := h
  refine ⟨hP, hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  obtain ⟨⟨⟨hid, hphis⟩, hbody⟩, hterm⟩ := hb
  exact ⟨hid, hphis, hbody, hterm⟩

theorem blocks_find_dom {T : Steps.DomTree} {g : HFunc} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOkDomM (Steps.defsOf g.skel) T g.tyMap (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b b'.term = true) l' l →
      ∀ {b' : HBlock}, l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOkDomM (Steps.defsOf g.skel) T g.tyMap (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b b'.term = true
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr.2⟩
    | false => rw [hh] at hb; exact blocks_find_dom hl hb

theorem blocks_head_dom {T : Steps.DomTree} {g : HFunc} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOkDomM (Steps.defsOf g.skel) T g.tyMap (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b b'.term = true) l' l →
      ∀ {b' : HBlock}, l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

theorem domOp_scalar {c : H.Ctx} {g : HFunc} {T : Steps.DomTree}
    (hP : hPreWith g.skel T = true) {b : Nat} {bb : HBlock} (hbb : g.block? b = some bb)
    {e₂ : HEnv} (hpi : DefinedH.PointInvW g T c.structs b bb.body.length e₂)
    {o : Operand} (ho : domOpM (Steps.defsOf g.skel) T g.tyMap bb o = true) :
    ∃ x, H.evalOp e₂ o = some x ∧ x.isScalar = true := by
  cases o with
  | imm bits n => exact ⟨.int bits n, rfl, rfl⟩
  | var v =>
    unfold domOpM at ho
    cases hty : g.tyMap.find? v with
    | none => simp [hty] at ho
    | some ty =>
      simp only [hty, Bool.and_eq_true] at ho
      obtain ⟨hval, huse⟩ := ho
      have hbbid : bb.id = b := by have h1 := List.find?_some hbb; exact beq_iff_eq.mp h1
      rw [hbbid] at huse
      have hdom : Steps.DomAt g.skel T b bb.body.length v :=
        Steps.useOk_sound (DefinedH.hPreWith_ids hP) huse
      obtain ⟨val, hget, hfit⟩ := hpi v hdom
      have hlk : g.decls.lookup v = some ty := by
        simpa [HFunc.tyMap, Steps.NatMap.find?_ofList] using hty
      have hf := hfit ty (DefinedH.decl_of_lookup hlk)
      rw [Val.fitsIn_eq_fits_of_value hval] at hf
      exact ⟨val, hget, Val.isScalar_of_fits hf⟩

theorem termOkDom_cases {D : Steps.NatMap Steps.Def} {T : Steps.DomTree} {tys : Steps.NatMap Ty}
    {B : Steps.NatMap HBlock} {n : Nat} {b : HBlock} {t' : HTerm}
    (h : termOkDomM D T tys B n b t' = true) :
    t' = b.term ∨ ∃ x, t' = .base (.jump x) ∧ termOkDomM D T tys B n b (.base (.jump x)) = true ∧
      (HTerm.base (.jump x)) ≠ b.term := by
  by_cases heq : t' = b.term
  · exact .inl heq
  refine .inr ?_
  have h' := h
  unfold termOkDomM at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · exact absurd h' heq
  rcases t' with t | _ | _ | _ | _
  · rcases t with d | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact ⟨d, rfl, h, heq⟩
    all_goals (generalize b.term = u at h'; rcases u with u | _ | _ | _ | _ <;> (try cases u) <;> simp at h')
  all_goals (generalize b.term = u at h'; rcases u with u | _ | _ | _ | _ <;> (try cases u) <;> simp at h')

theorem reachesM_eq (g : HFunc) (q d x : Nat) :
    reachesM (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length q d x = reaches g q d x := by
  unfold reachesM reaches agreeAtM agreeAt
  rw [chaseEndM_eq, Steps.NatMap.find?_ofListBy]; rfl

theorem collapse_goes_dom {g : HFunc} {T : Steps.DomTree} {b : HBlock} {x : Nat} (I : ExecutionEnv) {e : HEnv} {st : H.State}
    (hok : termOkDomM (Steps.defsOf g.skel) T g.tyMap (Steps.NatMap.ofListBy (·.id) g.blocks) g.blocks.length b (.base (.jump x)) = true)
    (hne : (HTerm.base (.jump x)) ≠ b.term)
    (hsc : ∀ o, (localOp b o || domOpM (Steps.defsOf g.skel) T g.tyMap b o) = true → ∃ y, H.evalOp e o = some y ∧ y.isScalar = true) :
    ∃ d, H.stepTerm I e st b.term = .goto d ∧ reaches g b.id d x = true := by
  unfold termOkDomM at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | h
  · exact absurd h hne
  generalize b.term = t at h
  rcases t with t | _ | _
  · rcases t with _ | ⟨cnd, nz, z⟩ | ⟨s, dflt, cs⟩ | _ | _ | _ | _ | _ | _ | _
    · simp at h
    · simp only [Bool.and_eq_true, reachesM_eq] at h
      obtain ⟨⟨hl, h1⟩, h2⟩ := h
      obtain ⟨y, hy, hys⟩ := hsc cnd hl
      refine ⟨_, step_br hy hys, ?_⟩
      split <;> assumption
    · cases dflt with
      | none => simp at h
      | some d₀ =>
        simp only [Bool.and_eq_true, List.all_eq_true, reachesM_eq] at h
        obtain ⟨⟨hl, h0⟩, hcs⟩ := h
        obtain ⟨y, hy, hys⟩ := hsc s hl
        obtain ⟨dest, hd, hr⟩ := step_brTable (I := I) (e := e) (st := st) (cs := cs) (d₀ := d₀) hy hys
          (fun k hk => hsc k.1 (by simpa using (hcs k hk).1))
        refine ⟨dest, hd, ?_⟩
        rcases hr with rfl | ⟨k, hk, rfl⟩
        · exact h0
        · simpa using (hcs k hk).2
    all_goals simp at h
  all_goals simp at h

theorem chase_invW {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {T : Steps.DomTree} (hP : hPreWith g.skel T = true) {x : Nat} :
    ∀ {n last d l : Nat}, chaseEnd g x n last d = some l →
      ∀ {e : HEnv}, DefinedH.BlockInvW g T c.structs e (some last) d →
        DefinedH.BlockInvW g T c.structs e (some l) x
  | 0, _, _, _, h, _, _ => by simp [chaseEnd] at h
  | n + 1, last, d, l, h, e, hi => by
    unfold chaseEnd at h
    by_cases hd : (d == x) = true
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hdx : d = x := beq_iff_eq.mp hd
      subst hdx
      exact hi
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      rcases hb : g.block? d with _ | r
      · simp [hb] at h
      · simp only [hb] at h
        by_cases he : (r.phis.isEmpty && r.body.isEmpty) = true
        · simp only [he, ↓reduceIte] at h
          simp only [Bool.and_eq_true, List.isEmpty_iff] at he
          obtain ⟨hph, hbd⟩ := he
          generalize hT : r.term = Tt at h
          rcases Tt with t | _ | _
          · rcases t with d₂ | _ | _ | _ | _ | _ | _ | _ | _ | _
            · simp only at h
              have hpi0 : DefinedH.PointInvW g T c.structs d 0 e :=
                DefinedH.point_zeroW (I := I) hP hi hb (by simp [Lang.enter, hSyn, hph, H.bindVals])
              have hpiEnd : DefinedH.PointInvW g T c.structs d r.body.length e := by
                simpa [hbd] using hpi0
              have hnext : DefinedH.BlockInvW g T c.structs e (some d) d₂ :=
                DefinedH.blockInv_of_pointW hP hb hi.reach hpiEnd (by rw [hT]; simp [HTerm.succs, Term.succs])
              exact chase_invW (I := I) hP h hnext
            all_goals simp at h
          all_goals simp at h
        · simp [he] at h

theorem collapse_exec_dom {c : H.Ctx} {I : ExecutionEnv} {T : Steps.DomTree} {g g' : HFunc} (hs : SpecDom T g g')
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.eq (HLang c I)) C' C) {args : List H.Val}
    {st : H.State} {o' : (HLang c I).FO} (h : ExecFuncO (HLang c I) C' g' args st o') :
    ∃ o, ExecFuncO (HLang c I) C g args st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    e = e' ∧ st = st' ∧ b = b' ∧ PrevOk g p' p b ∧ DefinedH.BlockInvW g T c.structs e p b
  have sim : Sim (HLang c I) C' C g' g Q Eq := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨rfl, rfl, rfl, hprev, hinv⟩ h₁
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hphis, hbody, hterm⟩ := blocks_find_dom hs.blocks hob
    have hbbid : bb.id = b := by have h1 := List.find?_some hbb; have h2 : (bb.id == b) = true := h1; exact beq_iff_eq.mp h2
    have hbb' : g.block? b = some bb := hbb
    have hal : phisAligned (hSyn.phis ob) (hSyn.phis bb) = true := by
      show phisAligned ob.phis bb.phis = true
      rw [hphis]; exact phisAligned_refl _
    have hprev' : (p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧
        phisAgree q last (hSyn.phis ob) (hSyn.phis bb) = true := by
      rcases hprev with h | ⟨q, last, rfl, rfl, hag⟩
      · exact .inl h
      · refine .inr ⟨q, last, rfl, rfl, ?_⟩
        show phisAgree q last ob.phis bb.phis = true
        rw [hphis]; exact hag bb hbb'
    have he₁ : (HLang c I).enter e p bb = some e₁' := by rw [enter_agree hal hprev']; exact he₁'
    have hbd : hSyn.body ob = hSyn.body bb := hbody
    rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
    · rw [hbd] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | cont _ _ => simp [Rel.bres] at hbr
      | halt x =>
        have hx : x' = x := hbr
        subst hx
        exact .inr ⟨_, .done (.bodyHalt hbb' he₁ hbo), rfl⟩
    · rw [hbd] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | halt x => simp [Rel.bres] at hbr
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, -, he₂, hst₂⟩ := hbr
        have hee : e₂' = e₂ := he₂
        have hss : st₂' = st₂ := hst₂
        subst e₂'
        subst st₂'
        have hpiEnd : DefinedH.PointInvW g T c.structs b bb.body.length e₂ :=
          DefinedH.prefix_invW hs.hpre hbb' (post := []) (List.append_nil _).symm hbo
            (DefinedH.point_zeroW hs.hpre hinv hbb' he₁)
        rcases termOkDom_cases hterm with heq | ⟨x, hx, hok, hne⟩
        · have ht'' : (HLang c I).term e₂ st₂ (hSyn.term bb) r' := by
            have : hSyn.term ob = hSyn.term bb := heq
            rw [← this]; exact ht'
          cases r' with
          | goto d' st₃' =>
            have hst₃ : H.stepTerm I e₂ st₂ bb.term = .goto d' ∧ st₃' = st₂ := by
              have := ht''
              simp only [HLang] at this
              rcases hh : H.stepTerm I e₂ st₂ (hSyn.term bb) <;> rw [hh] at this <;>
                simp [hTRes] at this
              exact ⟨hh.trans (by rw [this.1]), this.2.symm⟩
            obtain ⟨hstep_g, hst₃eq⟩ := hst₃
            have hinv' := DefinedH.blockInv_of_pointW hs.hpre hbb' hinv.reach hpiEnd (DefinedH.stepTerm_goto hstep_g)
            exact .inr ⟨(e₂, some b, d', st₃'), ⟨rfl, rfl, rfl, .inr ⟨b, b, rfl, rfl,
              fun bx _ => phisAgree_refl _ _⟩, hinv'⟩, fun o ho => .next (.goto hbb' he₁ hbo ht'') ho⟩
          | ret vs' st₃' => exact .inr ⟨_, .done (.ret hbb' he₁ hbo ht''), rfl⟩
          | halt x' => exact .inr ⟨_, .done (.halt hbb' he₁ hbo ht''), rfl⟩
        · have hobt : H.stepTerm I e₂ st₂ ob.term = .goto x := by rw [hx]; simp [H.stepTerm]
          have ht2 : hTRes st₂ (H.stepTerm I e₂ st₂ ob.term) = some r' := ht'
          rw [hobt] at ht2
          simp only [hTRes, Option.some.injEq] at ht2
          subst ht2
          have hsc : ∀ o, (localOp bb o || domOpM (Steps.defsOf g.skel) T g.tyMap bb o) = true →
              ∃ y, H.evalOp e₂ o = some y ∧ y.isScalar = true := fun o ho => by
            rcases Bool.or_eq_true_iff.mp ho with hloc | hdom
            · exact local_scalar hloc he₁ hbo
            · exact domOp_scalar hs.hpre hbb' hpiEnd hdom
          obtain ⟨d, hstep, hreach⟩ := collapse_goes_dom I (st := st₂) hok hne hsc
          obtain ⟨l, hch, hagree⟩ := reaches_spec hreach
          rw [hbbid] at hch hagree
          have hinvD := DefinedH.blockInv_of_pointW hs.hpre hbb' hinv.reach hpiEnd (DefinedH.stepTerm_goto hstep)
          have hinvX := chase_invW (I := I) hs.hpre hch hinvD
          have hterm_in : (HLang c I).term e₂ st₂ (hSyn.term bb) (.goto d st₂) := by
            show hTRes st₂ (H.stepTerm I e₂ st₂ bb.term) = _
            rw [hstep]; rfl
          exact .inr ⟨(e₂, some l, x, st₂), ⟨rfl, rfl, rfl, .inr ⟨b, l, rfl, rfl, hagree⟩, hinvX⟩,
            fun o ho => .next (.goto hbb' he₁ hbo hterm_in) (chase_run hch e₂ st₂ ho)⟩
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  obtain ⟨e₀, hh, hid⟩ := blocks_head_dom hs.blocks he₀'
  have hparams : hSyn.params g' = hSyn.params g := hs.params
  rw [hparams] at hp'
  have hinv0 : DefinedH.BlockInvW g T c.structs env' none e₀.id :=
    DefinedH.entry_invW hs.hpre hh hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, hSyn.bid e₀, st)
    ⟨rfl, rfl, hid.symm, .inl ⟨rfl, rfl⟩, hinv0⟩
  exact ⟨o, ⟨e₀, env', hh, hp', ho⟩, hor⟩

/-- An accepted dominating-operand collapse is a `FuncSim` at equality, in every context. -/
theorem collapseDomWith_funcSim {T : Steps.DomTree} {g c' : HFunc} (h : checkFuncDomWith T g c' = true)
    (c : H.Ctx) (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eq (HLang c I)) c' g := by
  intro C C' hC ρ args' args st' st o' ha hs h'
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := collapse_exec_dom (checkFuncDomWith_spec h) hC h'
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

theorem collapseDom_funcSim {g c' : HFunc} (h : checkFuncDom g c' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eq (HLang c I)) c' g :=
  collapseDomWith_funcSim h c I

end Fe.Sonatina.Cfg.Collapse
