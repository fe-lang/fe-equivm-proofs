import Fe.Sonatina.Stage3.Steps.LsDeadStatic
import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.InjWFrame2
import Fe.Sonatina.Cfg.ConvInjWBefore

/-!
# One statement, one block entry, one terminator of the dead stores' hop (`s3/loops`, `load_store`)

`DRel D w e' e` and `StRelW w st' st` relate the runs of the output and the input.  A statement that names no value of `D` is run
by the input as the output runs it (`stmt_nonD`: `hstep_relW_frame` on the environment without the values of `D`).  A block entry
whose phis name none, and a terminator, the same (`enter_D`, `term_D`).
-/

namespace Fe.Sonatina.Stage3.Place.LsDeadStep

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsAvail Fe.Sonatina.Stage3.Place.LsDeadEnv Fe.Sonatina.Stage3.Place.LsDeadStatic
open Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.MemLeg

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
theorem term_D {c : H.Ctx} {I : ExecutionEnv} {env : InjW → HEnv → HEnv → Prop} {D : List Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hD : DRel D w e' e) (hs : StRelW w st' st) {t : HTerm} (hops : ∀ o ∈ t.ops, ∀ x ∈ o.ids, x ∉ D)
    {r' : TRes H.Val H.State H.Outcome} (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injWWith c I env).tres w r' r := by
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
  | .add _ k, o => (o + k) % 2 ^ 256

theorem addrVal_ptr (a : AddrStep) (b o : Nat) : addrVal a (.ptr b o) = some (.ptr b (addrOff a o)) := by
  cases a <;> simp [addrVal, addrOff, LsrVal.castV]

theorem stepInst_addr_of {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    {v w : H.Val} (ha : addrStep c.structs s = some a) (hv : e[a.base]? = some v) (hw : addrVal a v = some w) :
    H.stepInst c I e st s.inst = .ok [w] st :=
  (stepInst_addr_val ha).1 w (by simp [hv, hw])

/-- An address statement is never `ub` and exits no run: it gives values or is stuck. -/
theorem stepInst_addr_noexit {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    (ha : addrStep c.structs s = some a) :
    (∃ vals st', H.stepInst c I e st s.inst = .ok vals st') ∨ ∃ why, H.stepInst c I e st s.inst = .stuck why := by
  cases hw : (e[a.base]?).bind (addrVal a) with
  | none => exact .inr ((stepInst_addr_val ha).2 hw)
  | some w => exact .inl ⟨_, _, (stepInst_addr_val ha).1 w hw⟩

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
  | alloca hs' => exact absurd hs' ((addrStep_not_alloc ha).1 _)
  | objAlloc hs' => exact absurd hs' ((addrStep_not_alloc ha).2.1 _)
  | malloc hs' => exact absurd hs' ((addrStep_not_alloc ha).2.2 _)

/-- An address statement does not end a run. -/
theorem stmt_addr_nohalt {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s : HStmt} {a : AddrStep}
    (ha : addrStep c.structs s = some a) {x : H.Outcome} (h : HStep c I e st s (.halt x)) : False := by
  cases h with
  | exit hi => rcases stepInst_addr_noexit (c := c) (I := I) (e := e) (st := st) ha with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hi <;> cases hi
  | ub hi => rcases stepInst_addr_noexit (c := c) (I := I) (e := e) (st := st) ha with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hi <;> cases hi
  | exhausted hs' => exact absurd hs' ((addrStep_not_alloc ha).2.2 _)

/-! ## A root -/

theorem isRoot_inst {s : HStmt} (h : isRoot s = true) :
    (∃ ty, s.inst = .base (.alloca ty)) ∨ (∃ a, s.inst = .base (.malloc a)) ∨ ∃ ty, s.inst = .objAlloc ty := by
  unfold isRoot at h
  split at h
  · next d ty hd hi => exact .inl ⟨ty, hi⟩
  · next d a hd hi => exact .inr (.inl ⟨a, hi⟩)
  · next d ty hd hi => exact .inr (.inr ⟨ty, hi⟩)
  · cases h

/-- Both runs allocate a block, and the blocks are private: each is below its side's watermark and unmapped. -/
theorem dalloc {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (k : H.BlockKind) (n addr : Nat) (fresh : List UInt8) :
    ∃ w₁, InjW.le w w₁ ∧ StRelW w₁ (st'.alloc k n addr fresh) (st.alloc k n addr fresh) ∧
      st'.blocks.size < w₁.nL ∧ w₁.inj.map st'.blocks.size = none ∧ st.blocks.size < w₁.nR ∧
      ∀ x', w₁.inj.map x' ≠ some st.blocks.size := by
  obtain ⟨h1, -, hdom, -⟩ := hs.alloc_left k n addr fresh
  obtain ⟨h2, -, hrng⟩ := h1.alloc_right k n addr fresh
  obtain ⟨hle, h3⟩ := h2.bump
  refine ⟨_, hle, h3, ?_, hdom, ?_, hrng⟩
  · show st'.blocks.size < (st'.alloc k n addr fresh).blocks.size
    simp [H.State.alloc]
  · show st.blocks.size < (st.alloc k n addr fresh).blocks.size
    simp [H.State.alloc]

/-- Both runs allocate an object, and the blocks are private: each is below its side's watermark and unmapped. -/
theorem dallocObj {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (n addr : Nat) (fresh : List UInt8) :
    ∃ w₁, InjW.le w w₁ ∧ StRelW w₁ (st'.allocObj n addr fresh) (st.allocObj n addr fresh) ∧
      st'.blocks.size < w₁.nL ∧ w₁.inj.map st'.blocks.size = none ∧ st.blocks.size < w₁.nR ∧
      ∀ x', w₁.inj.map x' ≠ some st.blocks.size := by
  obtain ⟨h1, -, hdom, -⟩ := hs.allocObj_left n addr fresh
  obtain ⟨h2, -, hrng⟩ := h1.allocObj_right n addr fresh
  obtain ⟨hle, h3⟩ := h2.bump
  refine ⟨_, hle, h3, ?_, hdom, ?_, hrng⟩
  · show st'.blocks.size < (st'.allocObj n addr fresh).blocks.size
    simp [H.State.allocObj]
  · show st.blocks.size < (st.allocObj n addr fresh).blocks.size
    simp [H.State.allocObj]

/-- A kept root statement whose result is in `D`, run by the output, is run by the input, and the two blocks are private. -/
theorem stmt_root_ok {c : H.Ctx} {I : ExecutionEnv} {D : List Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hD : DRel D w e' e) (hs : StRelW w st' st) {s : HStmt} (hr : isRoot s = true) (hyD : ∀ d ∈ s.dsts, d.1 ∈ D)
    (hops : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D) {vs' : List H.Val} {st₁' : H.State}
    (h : HStep c I e' st' s (.ok vs' st₁')) {e₁' : HEnv} (hbv : H.bindVals c.structs e' s.dsts vs' = some e₁') :
    ∃ w₁ st₁ e₁, InjW.le w w₁ ∧ HStep c I e st s (.ok [.ptr st.blocks.size 0] st₁) ∧
      H.bindVals c.structs e s.dsts [.ptr st.blocks.size 0] = some e₁ ∧ DRel D w₁ e₁' e₁ ∧ StRelW w₁ st₁' st₁ := by
  obtain ⟨d, hd⟩ := isRoot_dsts hr
  obtain ⟨y, τ⟩ := d
  have hyD' : y ∈ D := by simpa [hd] using hyD (y, τ) (by simp [hd])
  -- the new bindings, from the blocks both runs allocate
  have key : ∀ {w₁ : InjW} {st₁' st₁ : H.State}, InjW.le w w₁ → StRelW w₁ st₁' st₁ →
      st'.blocks.size < w₁.nL → w₁.inj.map st'.blocks.size = none → st.blocks.size < w₁.nR →
      (∀ x', w₁.inj.map x' ≠ some st.blocks.size) →
      H.bindVals c.structs e' s.dsts [.ptr st'.blocks.size 0] = some e₁' →
      H.bindVals c.structs e s.dsts [.ptr st.blocks.size 0] = some (e.insert y (.ptr st.blocks.size 0)) ∧
        DRel D w₁ e₁' (e.insert y (.ptr st.blocks.size 0)) := by
    intro w₁ st₁' st₁ hle _ hlt' hm' hlt hm hbv'
    rw [hd] at hbv'
    obtain ⟨-, hfit, -⟩ := AdceH.bindVals_iff.mp hbv'
    have hfit' : (H.Val.ptr st.blocks.size 0).fitsIn c.structs τ = true := by
      rw [ptr_fitsIn_blk c.structs st.blocks.size st'.blocks.size 0]
      exact hfit ((y, τ), .ptr st'.blocks.size 0) (by simp)
    have hb1 : H.bindVals c.structs e s.dsts [.ptr st.blocks.size 0] = some (e.insert y (.ptr st.blocks.size 0)) := by
      rw [hd]
      refine AdceH.bindVals_iff.mpr ⟨rfl, ?_, rfl⟩
      intro z hz
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hz
      subst hz
      exact hfit'
    refine ⟨hb1, ?_⟩
    rw [DefFacts.bindVals_single hbv']
    exact (hD.mono hle).insert_D hyD' hlt' hm' hlt hm
  rcases isRoot_inst hr with ⟨ty, hinst⟩ | ⟨a₀, hinst⟩ | ⟨ty, hinst⟩
  · cases h with
    | ok hi => rw [hinst] at hi; simp [H.stepInst] at hi
    | alloca hs' hn ha hf =>
      obtain ⟨w₁, hle, hst, hlt', hm', hlt, hm⟩ := dalloc hs .alloca _ _ _
      obtain ⟨hb1, hb2⟩ := key hle hst hlt' hm' hlt hm hbv
      exact ⟨w₁, _, _, hle, .alloca hs' hn ha hf, hb1, hb2, hst⟩
    | objAlloc hs' => rw [hinst] at hs'; cases hs'
    | malloc hs' => rw [hinst] at hs'; cases hs'
  · cases h with
    | ok hi => rw [hinst] at hi; simp [H.stepInst] at hi
    | alloca hs' => rw [hinst] at hs'; cases hs'
    | objAlloc hs' => rw [hinst] at hs'; cases hs'
    | malloc hs' hv hsc hbud ha hf =>
      rename_i a₁ v₀ addr fresh
      obtain rfl : a₁ = a₀ := by
        have := hs'.symm.trans hinst
        simpa using this
      obtain ⟨v, hv2, hvr⟩ := evalOp_D hD (hops a₁ (by rw [hinst]; simp [HInst.ops, Inst.args])) hv
      have hw := hvr.word_eq hs.base
      have hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget := by
        rw [← hw, ← hs.base.heapReq]
        exact hbud
      have hin := HStep.malloc (c := c) (I := I) (env := e) hs' hv2 (by rw [← hvr.isScalar_eq]; exact hsc) hbud2
        (hw ▸ ha) (hw ▸ hf)
      rw [← hw] at hin
      obtain ⟨w₁, hle, hst, hlt', hm', hlt, hm⟩ := dalloc hs .malloc (st'.word v₀) addr fresh
      have hst' := hst.setHeapReq (h' := st'.heapReq + H.align32 (st'.word v₀))
        (h := st.heapReq + H.align32 (st'.word v₀)) (by rw [hs.base.heapReq])
      obtain ⟨hb1, hb2⟩ := key hle hst' hlt' hm' hlt hm hbv
      exact ⟨w₁, _, _, hle, hin, hb1, hb2, hst'⟩
  · cases h with
    | ok hi => rw [hinst] at hi; simp [H.stepInst] at hi
    | alloca hs' => rw [hinst] at hs'; cases hs'
    | objAlloc hs' hn ha hf =>
      obtain ⟨w₁, hle, hst, hlt', hm', hlt, hm⟩ := dallocObj hs _ _ _
      obtain ⟨hb1, hb2⟩ := key hle hst hlt' hm' hlt hm hbv
      exact ⟨w₁, _, _, hle, .objAlloc hs' hn ha hf, hb1, hb2, hst⟩
    | malloc hs' => rw [hinst] at hs'; cases hs'

/-! ## A removed store -/

theorem stepInst_mstore_total {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a v : Operand} {ty : Ty}
    {x y : H.Val} (hx : H.evalOp e a = some x) (hsc : x.isScalar = true) (hy : H.evalOp e v = some y)
    (hfit : (Ty.value ty = true ∧ y.fits ty = true) ∨
      (Ty.value ty = false ∧ Ty.hType c.structs H.sizeFuel ty = true ∧ y.fitsIn c.structs ty = true)) :
    H.stepInst c I e st (.base (.mstore a v ty)) = .ub ∨
      ∃ r n, H.stepInst c I e st (.base (.mstore a v ty)) = .ok [] (st.write r y.cells) ∧ st.range x n = some r := by
  rcases hfit with ⟨hv, hf⟩ | ⟨hv, hh, hf⟩
  · cases hr : st.range x 32 with
    | none => left; simp [H.stepInst, hx, hsc, hy, hv, hf, hr]
    | some r => right; exact ⟨r, 32, by simp [H.stepInst, hx, hsc, hy, hv, hf, hr], hr⟩
  · obtain ⟨n, hn⟩ := Ty.hType_sizeOf c.structs H.sizeFuel ty hh
    cases hr : st.range x n with
    | none => left; simp [H.stepInst, hx, hsc, hy, hv, hh, hf, hn, hr]
    | some r => right; exact ⟨r, n, by simp [H.stepInst, hx, hsc, hy, hv, hh, hf, hn, hr], hr⟩

theorem stepInst_objStore_total {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {a v : Operand} {ty : Ty}
    {x y : H.Val} (hx : H.evalOp e a = some x) (hsc : x.isScalar = true) (hy : H.evalOp e v = some y)
    (hh : Ty.hType c.structs H.sizeFuel ty = true) (hf : y.fitsIn c.structs ty = true) :
    H.stepInst c I e st (.objStore ty a v) = .ub ∨
      ∃ r n, H.stepInst c I e st (.objStore ty a v) = .ok [] (st.write r y.cells) ∧ st.range x n = some r := by
  obtain ⟨n, hn⟩ := Ty.hType_sizeOf c.structs H.sizeFuel ty hh
  cases hr : st.range x n with
  | none => left; simp [H.stepInst, hx, hsc, hy, hh, hf, hn, hr]
  | some r => right; exact ⟨r, n, by simp [H.stepInst, hx, hsc, hy, hh, hf, hn, hr], hr⟩

/-- A pointer's range is empty or the place it names. -/
theorem range_ptr_cases {st : H.State} {b o n : Nat} {r : H.Range} (h : st.range (.ptr b o) n = some r) :
    r = .empty ∨ r = .at b o := by
  by_cases hn : n = 0
  · subst hn
    left
    simpa [State.range] using h.symm
  · right
    exact (MemAvail.range_ptr h (by omega)).1

/-- A removed store: the input runs it, to `ub` or to a state that is related to the output's, the store being into a block of
    the input that the injection leaves out. -/
theorem drop_store {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {D : List Nat} {w : InjW}
    {e' e : HEnv} {st' st : H.State} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) (hD : DRel D w e' e)
    (hst : StRelW w st' st) (hpi : PointInv f c.structs b k e) (hdead : LsPlan.isDeadStore D s = true)
    (hok : LsDead.storeOk c.structs f.decls s = true) :
    HStep c I e st s (.halt .ub) ∨ ∃ st₂, HStep c I e st s (.ok [] st₂) ∧ StRelW w st' st₂ := by
  unfold LsDead.storeOk at hok
  split at hok
  · rename_i a v ty hd hinst
    unfold LsPlan.isDeadStore at hdead
    rw [hinst] at hdead
    simp only [LsPlan.inD] at hdead
    obtain ⟨xa, rfl⟩ : ∃ xa, a = .var xa := by
      cases a with
      | imm _ _ => simp at hdead
      | var xa => exact ⟨xa, rfl⟩
    have hxa : xa ∈ D := by simpa [List.contains_iff_mem] using hdead
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨hty, hv⟩ := hok
    have hu := DefinedH.stmt_uses hP hb hr hs hpi
    obtain ⟨x, hx, -⟩ := hu (.var xa) (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops, Inst.args])
    obtain ⟨y, hy, hyfit⟩ := hu v (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops, Inst.args])
    obtain ⟨bb, o, rfl, hlt, hm⟩ := hD.right xa x hxa (by simpa [H.evalOp] using hx)
    have hyf : y.fitsIn c.structs ty = true := by
      cases v with
      | var z =>
        have hl : f.decls.lookup z = some ty := by simpa [AdceH.argOk] using hv
        exact hyfit z ty rfl (decl_of_lookup hl)
      | imm n m =>
        have : H.evalOp e (.imm n m) = some (.int n m) := rfl
        rw [this] at hy
        obtain rfl := Option.some.inj hy
        simpa [AdceH.argOk] using hv
    have hfit : (Ty.value ty = true ∧ y.fits ty = true) ∨
        (Ty.value ty = false ∧ Ty.hType c.structs H.sizeFuel ty = true ∧ y.fitsIn c.structs ty = true) := by
      by_cases hvt : Ty.value ty = true
      · left
        exact ⟨hvt, by rwa [Val.fitsIn_eq_fits_of_value hvt] at hyf⟩
      · right
        have hvf : Ty.value ty = false := by simpa using hvt
        rcases hty with h | h
        · rw [hvf] at h; cases h
        · exact ⟨hvf, h, hyf⟩
    rcases stepInst_mstore_total (c := c) (I := I) (st := st) (a := .var xa) (v := v) (ty := ty) (x := .ptr bb o) (y := y)
        (by simpa [H.evalOp] using hx) rfl hy hfit with hub | ⟨r, n, hok', hrange⟩
    · left; exact .ub (by rw [hinst]; exact hub)
    · right
      refine ⟨_, .ok (by rw [hinst]; exact hok'), ?_⟩
      rcases range_ptr_cases hrange with rfl | rfl
      · exact hst
      · exact hst.write_unmapped_right hm o _
  · rename_i ty a v hd hinst
    unfold LsPlan.isDeadStore at hdead
    rw [hinst] at hdead
    simp only [LsPlan.inD] at hdead
    obtain ⟨xa, rfl⟩ : ∃ xa, a = .var xa := by
      cases a with
      | imm _ _ => simp at hdead
      | var xa => exact ⟨xa, rfl⟩
    have hxa : xa ∈ D := by simpa [List.contains_iff_mem] using hdead
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hh, hv⟩ := hok
    have hu := DefinedH.stmt_uses hP hb hr hs hpi
    obtain ⟨x, hx, -⟩ := hu (.var xa) (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops])
    obtain ⟨y, hy, hyfit⟩ := hu v (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops])
    obtain ⟨bb, o, rfl, hlt, hm⟩ := hD.right xa x hxa (by simpa [H.evalOp] using hx)
    have hyf : y.fitsIn c.structs ty = true := by
      cases v with
      | var z =>
        have hl : f.decls.lookup z = some ty := by simpa [AdceH.argOk] using hv
        exact hyfit z ty rfl (decl_of_lookup hl)
      | imm n m =>
        have : H.evalOp e (.imm n m) = some (.int n m) := rfl
        rw [this] at hy
        obtain rfl := Option.some.inj hy
        simpa [AdceH.argOk] using hv
    rcases stepInst_objStore_total (c := c) (I := I) (st := st) (a := .var xa) (v := v) (ty := ty) (x := .ptr bb o)
        (y := y) (by simpa [H.evalOp] using hx) rfl hy hh hyf with hub | ⟨r, n, hok', hrange⟩
    · left; exact .ub (by rw [hinst]; exact hub)
    · right
      refine ⟨_, .ok (by rw [hinst]; exact hok'), ?_⟩
      rcases range_ptr_cases hrange with rfl | rfl
      · exact hst
      · exact hst.write_unmapped_right hm o _
  · cases hok

end Fe.Sonatina.Stage3.Place.LsDeadStep
