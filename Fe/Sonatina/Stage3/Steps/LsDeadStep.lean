import Fe.Sonatina.Stage3.Steps.LsDeadStatic
import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.InjWFrame2

/-!
# One statement, one block entry, one terminator of the dead stores' hop (`s3/loops`, `load_store`)

`DRel D w e' e` and `StRelW w st' st` relate the runs of the output and the input.  A statement that names no value of `D` is run
by the input as the output runs it (`stmt_nonD`: `hstep_relW_frame` on the environment without the values of `D`).  A block entry
whose phis name none, and a terminator, the same (`enter_D`, `term_D`).
-/

namespace Fe.Sonatina.Stage3.Place.LsDeadStep

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsAvail Fe.Sonatina.Stage3.Place.LsDeadEnv Fe.Sonatina.Stage3.Place.LsDeadStatic
open Fe.Sonatina.Stage3.Place

theorem evalOp_eraseD {D : List Nat} {e' : HEnv} {o : Operand} (h : ∀ x ∈ o.ids, x ∉ D) :
    H.evalOp (eraseD D e') o = H.evalOp e' o := by
  cases o with
  | imm _ _ => rfl
  | var x =>
    simp only [H.evalOp]
    rw [eraseD_get, ite_eq_right (h x (by simp [Operand.ids]))]

/-- An operand that names no value of `D` is read to a related value. -/
theorem evalOp_D {D : List Nat} {w : InjW} {e' e : HEnv} (hD : DRel D w e' e) {o : Operand} (ho : ∀ x ∈ o.ids, x ∉ D)
    {v' : H.Val} (h : H.evalOp e' o = some v') : ∃ v, H.evalOp e o = some v ∧ ValRel w.inj v' v := by
  cases o with
  | imm b k =>
    simp only [H.evalOp, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, .int⟩
  | var x => exact hD.ok x v' (ho x (by simp [Operand.ids])) h

theorem mapM_evalOp_D {D : List Nat} {w : InjW} {e' e : HEnv} (hD : DRel D w e' e) :
    ∀ {os : List Operand}, (∀ o ∈ os, ∀ x ∈ o.ids, x ∉ D) → ∀ {vs' : List H.Val}, os.mapM (H.evalOp e') = some vs' →
      ∃ vs, os.mapM (H.evalOp e) = some vs ∧ List.Forall₂ (ValRel w.inj) vs' vs
  | [], _, vs', h => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | o :: os, hos, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : H.evalOp e' o with _ | v'
    · rw [ha] at h; simp at h
    rcases hl : os.mapM (H.evalOp e') with _ | ws'
    · rw [ha, hl] at h; simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := evalOp_D hD (hos o (List.mem_cons_self ..)) ha
    obtain ⟨ws, hws, hrs⟩ := mapM_evalOp_D hD (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho')) hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩

/-- A statement none of whose operands is a value of `D`, run by the output, is run by the input. -/
theorem stmt_nonD {c : H.Ctx} {I : ExecutionEnv} {D : List Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hD : DRel D w e' e) (hs : StRelW w st' st) {s : HStmt} (hops : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D)
    {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ SResFrame w st' st r' r := by
  have h'' : HStep c I (eraseD D e') st' s r' := by
    refine hstep_mapOps (g := fun o => o) (e₁ := e') (e₂ := eraseD D e') (fun o ho => ?_) ?_
    · exact (evalOp_eraseD (hops o ho)).symm
    · rw [AddFresh.hstmt_mapOps_id]; exact h
  exact hstep_relW_frame hs hD.envRel h''

/-- A terminator none of whose operands is a value of `D`, run by the output, is run by the input. -/
theorem term_D {c : H.Ctx} {I : ExecutionEnv} {D : List Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hD : DRel D w e' e) (hs : StRelW w st' st) {t : HTerm} (hops : ∀ o ∈ t.ops, ∀ x ∈ o.ids, x ∉ D)
    {r' : TRes H.Val H.State H.Outcome} (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injWWith c I (fun _ _ _ => True)).tres w r' r := by
  have h'' : hTRes st' (H.stepTerm I (eraseD D e') st' t) = some r' := by
    have := stepTerm_mapOps I st' (fun o => o) (e₁ := e') (e₂ := eraseD D e') t
      (fun o ho => (evalOp_eraseD (hops o ho)).symm)
    rw [AddFresh.hterm_mapOps_id] at this
    rw [← this]
    exact h
  exact hterm_relW hs hD.envRel h''

/-! ## Block entries -/

theorem phiVals_D {D : List Nat} {w : InjW} {e' e : HEnv} (hD : DRel D w e' e) (prev : Option Nat) :
    ∀ {phis : List Phi}, (∀ φ ∈ phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∉ D) → ∀ {vs' : List H.Val},
      phiVals e' prev phis = some vs' →
      ∃ vs, phiVals e prev phis = some vs ∧ List.Forall₂ (ValRel w.inj) vs' vs
  | [], _, vs', h => by
    simp only [phiVals, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, hph, vs', h => by
    simp only [phiVals, List.mapM_cons] at h
    rcases hv : phiVal e' prev φ with _ | v'
    · rw [hv] at h; simp at h
    rcases hl : phis.mapM (phiVal e' prev) with _ | ws'
    · rw [hv, hl] at h; simp at h
    rw [hv, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv2, hr⟩ : ∃ v, phiVal e prev φ = some v ∧ ValRel w.inj v' v := by
      cases prev with
      | none => unfold phiVal at hv; cases hv
      | some p =>
        rcases hf : φ.incoming.find? (·.2 == p) with _ | q
        · simp [phiVal, hf] at hv
        · have hq := List.mem_of_find?_eq_some hf
          have hv' : H.evalOp e' q.1 = some v' := by simpa [phiVal, hf] using hv
          obtain ⟨v, hvv, hr⟩ := evalOp_D hD (hph φ (List.mem_cons_self ..) q hq) hv'
          exact ⟨v, by simpa [phiVal, hf] using hvv, hr⟩
    obtain ⟨ws, hws, hrs⟩ := phiVals_D hD prev (fun φ' hφ' => hph φ' (List.mem_cons_of_mem _ hφ'))
      (by simpa only [phiVals] using hl)
    refine ⟨v :: ws, ?_, .cons hr hrs⟩
    simp only [phiVals] at hws ⊢
    simp [List.mapM_cons, hv2, hws]

/-- Entering a block whose phis name no value of `D` and define none. -/
theorem enter_D {D : List Nat} {w : InjW} {e' e : HEnv} (hD : DRel D w e' e) {structs : List (String × List Ty)}
    {prev : Option Nat} {blk : HBlock}
    (hph : ∀ φ ∈ blk.phis, φ.dst ∉ D ∧ ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∉ D) {e₁' : HEnv}
    (h : H.enter structs e' prev blk = some e₁') : ∃ e₁, H.enter structs e prev blk = some e₁ ∧ DRel D w e₁' e₁ := by
  rw [enter_phiVals] at h ⊢
  rcases hv : phiVals e' prev blk.phis with _ | vs'
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  obtain ⟨vs, hvs, hrel⟩ := phiVals_D hD prev (fun φ hφ q hq => (hph φ hφ).2 q hq) hv
  rw [hvs]
  simp only [Option.bind_some]
  exact hD.bind_nonD structs (fun d hd => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact (hph φ hφ).1) hrel h

/-! ## An address statement -/

/-- The offset an address statement gives a pointer. -/
def addrOff : AddrStep → Nat → Nat
  | .gep _ _ d, o => (o + d) % 2 ^ 256
  | .cast .., o => o

theorem addrVal_ptr (a : AddrStep) (b o : Nat) : addrVal a (.ptr b o) = some (.ptr b (addrOff a o)) := by
  cases a <;> simp [addrVal, addrOff, LsrVal.castV]

theorem stepInst_addr_of {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    {v w : H.Val} (ha : addrStep c.structs s = some a) (hv : e[a.base]? = some v) (hw : addrVal a v = some w) :
    H.stepInst c I e st s.inst = .ok [w] st := by
  rcases addrStep_spec ha with ⟨-, ⟨b, τ, idxs, d, hinst, rfl, hg⟩ | ⟨op, x, ty, hinst, rfl, hop⟩⟩
  · rw [hinst]
    unfold gepImm at hg
    cases hm : idxs.mapM immVal with
    | none => simp [hm] at hg
    | some vs =>
      simp only [hm] at hg
      obtain ⟨hmap, hint⟩ := mapM_imm e hm
      have hoff : H.gepOffset c.structs st.word (.ptr τ) vs = some d := by
        rw [GepFold.gepOffset_congr c.structs (w' := immWord) vs (.ptr τ) (fun v hv => by
          obtain ⟨b', k', rfl⟩ := hint v hv
          rfl)]
        exact hg
      have hall : vs.all H.Val.isScalar = true := by
        rw [List.all_eq_true]
        intro v hv
        obtain ⟨b', k', rfl⟩ := hint v hv
        rfl
      simp only [AddrStep.base] at hv
      cases v with
      | ptr blk o =>
        simp only [addrVal, Option.some.injEq] at hw
        subst hw
        simp [H.stepInst, H.evalOp, hmap, hv, hall, hoff, H.Val.isScalar]
      | int n k =>
        simp only [addrVal, Option.some.injEq] at hw
        subst hw
        simp [H.stepInst, H.evalOp, hmap, hv, hall, hoff, H.Val.isScalar]
      | agg _ => simp [addrVal] at hw
      | cref _ _ _ => simp [addrVal] at hw
  · rw [hinst]
    simp only [AddrStep.base] at hv
    have hsc : v.isScalar = true := by
      cases v <;> simp_all [addrVal, LsrVal.castV, H.Val.isScalar]
    have hc : H.castVal st op v ty = some w := by
      rw [castVal_addr _ hop]
      simpa [addrVal] using hw
    simp [H.stepInst, H.evalOp, hv, hsc, hc]

/-- An address statement is never `ub` and exits no run: it gives values or is stuck. -/
theorem stepInst_addr_noexit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    (ha : addrStep c.structs s = some a) :
    (∃ vals st', H.stepInst c I e st s.inst = .ok vals st') ∨ ∃ why, H.stepInst c I e st s.inst = .stuck why := by
  rcases addrStep_spec ha with ⟨-, ⟨b, τ, idxs, d, hinst, rfl, hg⟩ | ⟨op, x, ty, hinst, rfl, hop⟩⟩
  · rw [hinst]
    simp only [H.stepInst]
    repeat' split
    all_goals first | (left; exact ⟨_, _, rfl⟩) | (right; exact ⟨_, rfl⟩)
  · rw [hinst]
    simp only [H.stepInst]
    repeat' split
    all_goals first | (left; exact ⟨_, _, rfl⟩) | (right; exact ⟨_, rfl⟩)

theorem ptr_fitsIn_blk (structs : List (String × List Ty)) (b b' o : Nat) (ty : Ty) :
    (H.Val.ptr b o).fitsIn structs ty = (H.Val.ptr b' o).fitsIn structs ty := by
  cases ty <;> rfl

/-- A kept address statement with its base in `D`, run by the output, is run by the input; neither changes the state. -/
theorem stmt_addr_ok {c : H.Ctx} {I : ExecutionEnv} {D : List Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hD : DRel D w e' e) {s : HStmt} {a : AddrStep} (ha : addrStep c.structs s = some a) (hb : a.base ∈ D)
    (hdD : ∀ d ∈ s.dsts, d.1 ∈ D) {vs' : List H.Val} {st₁' : H.State}
    (h : HStep c I e' st' s (.ok vs' st₁')) {e₁' : HEnv} (hbv : H.bindVals c.structs e' s.dsts vs' = some e₁') :
    st₁' = st' ∧ ∃ vs e₁, HStep c I e st s (.ok vs st) ∧ H.bindVals c.structs e s.dsts vs = some e₁ ∧ DRel D w e₁' e₁ := by
  cases h with
  | ok hi =>
    obtain ⟨w', hw', rfl, rfl⟩ := stepInst_addr ha hi
    obtain ⟨v', hv', hav⟩ := Option.bind_eq_some_iff.mp hw'
    obtain ⟨b', bb, o, rfl, hbe, hlt', hm'⟩ := hD.left a.base v' hb hv'
    rw [addrVal_ptr] at hav
    obtain rfl := Option.some.inj hav
    obtain ⟨b₂, o₂, hptr, hlt, hm⟩ := hD.right a.base _ hb hbe
    obtain ⟨rfl, rfl⟩ : bb = b₂ ∧ o = o₂ := by simpa using hptr
    refine ⟨rfl, [.ptr bb (addrOff a o)], ?_⟩
    obtain ⟨y, τ, hy⟩ := (addrStep_spec ha).1
    have hyD : y ∈ D := by simpa [hy] using hdD (y, τ) (by simp [hy])
    have hin : HStep c I e st s (.ok [.ptr bb (addrOff a o)] st) :=
      .ok (stepInst_addr_of ha hbe (addrVal_ptr a bb o))
    rw [hy] at hbv
    obtain ⟨-, hfit, -⟩ := AdceH.bindVals_iff.mp hbv
    have hfit' : (H.Val.ptr bb (addrOff a o)).fitsIn c.structs τ = true := by
      rw [ptr_fitsIn_blk c.structs bb b' (addrOff a o)]
      exact hfit ((y, τ), .ptr b' (addrOff a o)) (by simp)
    have hbv' : H.bindVals c.structs e [(y, τ)] [.ptr bb (addrOff a o)] = some (e.insert y (.ptr bb (addrOff a o))) := by
      refine AdceH.bindVals_iff.mpr ⟨rfl, ?_, rfl⟩
      intro z hz
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hz
      subst hz
      exact hfit'
    refine ⟨_, hin, by rw [hy]; exact hbv', ?_⟩
    rw [DefFacts.bindVals_single hbv]
    exact hD.insert_D hyD hlt' hm' hlt hm
  | alloca hs' =>
    rcases (addrStep_spec ha).2 with ⟨_, _, _, _, hinst, -⟩ | ⟨_, _, _, hinst, -⟩ <;> rw [hinst] at hs' <;> cases hs'
  | objAlloc hs' =>
    rcases (addrStep_spec ha).2 with ⟨_, _, _, _, hinst, -⟩ | ⟨_, _, _, hinst, -⟩ <;> rw [hinst] at hs' <;> cases hs'
  | malloc hs' =>
    rcases (addrStep_spec ha).2 with ⟨_, _, _, _, hinst, -⟩ | ⟨_, _, _, hinst, -⟩ <;> rw [hinst] at hs' <;> cases hs'

/-- An address statement does not end a run. -/
theorem stmt_addr_nohalt {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    (ha : addrStep c.structs s = some a) {x : H.Outcome} (h : HStep c I e st s (.halt x)) : False := by
  cases h with
  | exit hi => rcases stepInst_addr_noexit (c := c) (I := I) (e := e) (st := st) ha with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hi <;> cases hi
  | ub hi => rcases stepInst_addr_noexit (c := c) (I := I) (e := e) (st := st) ha with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hi <;> cases hi
  | exhausted hs' =>
    rcases (addrStep_spec ha).2 with ⟨_, _, _, _, hinst, -⟩ | ⟨_, _, _, hinst, -⟩ <;> rw [hinst] at hs' <;> cases hs'

end Fe.Sonatina.Stage3.Place.LsDeadStep
