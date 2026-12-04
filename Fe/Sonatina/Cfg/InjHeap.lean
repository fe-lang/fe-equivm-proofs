import Fe.Sonatina.Cfg.InjH

/-!
# The block injection at which the input may have requested more heap (`s3/adcex`)

`Rel.injSub` relates states with equal heap counters (`StRel`: `StRelH Eq`).  A pass that removes a dead
`evm_malloc` leaves the input with a request the output does not make: after the removed statement the
input's counter is larger.  `Rel.injLeSub` is `Rel.injSub` with the counters related by `≤`
(`StRelH (· ≤ ·)`): the input's is at least the output's.

What this costs, and why it is sound.  Where the output allocates (`evm_malloc n`, within the budget
`heapBudget`), the input, whose counter may be larger, may be past the budget: its run ends `exhausted`.
That is an excuse (`H.OutRefines`, `Matches`: the input's `exhausted` excuses any output; the run of the
bytes that the budget stands for does not fit in gas), and `Rel.sres` allows exactly it
(`.ok vs' st'` of the output against `.halt .exhausted` of the input).  Where the output is past the
budget, the input is too (`st'.heapReq ≤ st.heapReq`), and both end `exhausted`.  Everything else
(`stepInst`, the other allocations) keeps the counters, so the relation is kept as it stands.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- Memory-injection `Rel` on H with the input's heap counter at least the output's, with the
    environment relation a parameter (as `Rel.injWith`). -/
def Rel.injLeWith (c : H.Ctx) (I : ExecutionEnv) (env : Inj → H.HEnv → H.HEnv → Prop) :
    Rel (HLang c I) where
  W := Inj
  le := Inj.le
  le_refl := Inj.le_refl
  le_trans := Inj.le_trans
  val := ValRel
  st := StRelH (· ≤ ·)
  halt := Eq
  env := env
  val_mono := fun h hv => ValRel.mono h hv

/-- `Rel.injSub` with the heap counters related by `≤`. -/
abbrev Rel.injLeSub (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) :=
  Rel.injLeWith c I (Rel.envSub (L := HLang c I) ValRel)

/-- Two initial states of one world are related by the empty bijection. -/
theorem StRelH.init_le (w : World) :
    StRelH (· ≤ ·) Inj.empty (H.State.init w) (H.State.init w) :=
  ⟨rfl, Nat.le_refl _, fun {_ _} h => by cases h⟩

/-- Equal heap counters are related by `≤`. -/
theorem StRelH.le_of_eq {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) :
    StRelH (· ≤ ·) ρ st' st := ⟨hs.world, hs.heapReq.le, hs.blocks⟩

section rel

variable {c : H.Ctx} {I : ExecutionEnv} {ρ : Inj} {st' st : H.State}

theorem sres_ok_le {ρ' : Inj} (hle : Inj.le ρ ρ') {vs' vs : List H.Val} {st' st : H.State}
    (hv : List.Forall₂ (ValRel ρ') vs' vs) (hst : StRelH (· ≤ ·) ρ' st' st) :
    (Rel.injLeSub c I).sres ρ (.ok vs' st') (.ok vs st) := by
  simp only [Rel.sres]
  exact ⟨ρ', hle, hv, hst⟩

theorem sres_halt_le {o' o : H.Outcome} (h : o' = o) :
    (Rel.injLeSub c I).sres ρ (.halt o') (.halt o) := h

/-- A statement of the output (not a call) is matched by the same statement of the input, at an
    extension of the world, or the input exhausts the heap where the output allocates
    (`hstep_rel`, with the heap counters related by `≤`). -/
theorem hstep_rel_le (hs : StRelH (· ≤ ·) ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e)
    {s : H.HStmt} {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injLeSub c I).sres ρ r' r := by
  cases h with
  | ok hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · exact ⟨_, .ok hy, sres_ok_le (Inj.le_refl ρ) key.1 key.2⟩
  | exit hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · subst key
      exact ⟨_, .exit hy, sres_halt_le rfl⟩
  | ub hi =>
    have key := stepInst_rel c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRel] at key
    · exact ⟨_, .ub hy, sres_halt_le rfl⟩
  | alloca hsi hn ha hf =>
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .alloca .alloca _ _ _
    exact ⟨_, .alloca hsi hn ha hf, sres_ok_le hle (.cons hptr .nil) hst⟩
  | objAlloc hsi hn ha hf =>
    obtain ⟨hle, hst, hptr⟩ := hs.allocObj_both _ _ _
    exact ⟨_, .objAlloc hsi hn ha hf, sres_ok_le hle (.cons hptr .nil) hst⟩
  | malloc hsi hv hsc hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    have hsc2 : v.isScalar = true := by rw [← hvr.isScalar_eq]; exact hsc
    by_cases hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget
    · refine ⟨_, .malloc hsi hv2 hsc2 hbud2 (hw ▸ ha) (hw ▸ hf), ?_⟩
      rw [hw]
      obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .malloc .malloc (st.word v) addr fresh
      refine sres_ok_le hle (.cons hptr .nil) ⟨hst.world, ?_, hst.blocks⟩
      show st'.heapReq + _ ≤ st.heapReq + _
      exact Nat.add_le_add_right hs.heapReq _
    · exact ⟨_, .exhausted hsi hv2 hsc2 (Nat.not_lt.mp hbud2), Or.inr rfl⟩
  | exhausted hsi hv hsc hbud =>
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs
    refine ⟨_, .exhausted hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) ?_, sres_halt_le rfl⟩
    rw [← hw]
    exact Nat.le_trans hbud (Nat.add_le_add_right hs.heapReq _)

theorem tres_goto_le {d' d : Nat} {st' st : H.State} (hd : d' = d)
    (hst : StRelH (· ≤ ·) ρ st' st) :
    (Rel.injLeSub c I).tres ρ (.goto d' st') (.goto d st) := by
  simp only [Rel.tres]
  exact ⟨hd, ρ, Inj.le_refl ρ, hst⟩

theorem tres_ret_le {vs' vs : List H.Val} {st' st : H.State}
    (hv : List.Forall₂ (ValRel ρ) vs' vs) (hst : StRelH (· ≤ ·) ρ st' st) :
    (Rel.injLeSub c I).tres ρ (.ret vs' st') (.ret vs st) := by
  simp only [Rel.tres]
  exact ⟨ρ, Inj.le_refl ρ, hv, hst⟩

theorem tres_halt_le {o' o : H.Outcome} (h : o' = o) :
    (Rel.injLeSub c I).tres ρ (.halt o') (.halt o) := h

/-- A terminator of the output is matched by the same terminator of the input. -/
theorem hterm_rel_le (hs : StRelH (· ≤ ·) ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e)
    {t : H.HTerm} {r' : TRes H.Val H.State H.Outcome}
    (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injLeSub c I).tres ρ r' r := by
  have key := stepTerm_rel I hs he t
  rcases hx : H.stepTerm I e' st' t with d' | vs' | o' | why | _ <;> rw [hx] at key h
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_goto_le key hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_ret_le key hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨_, by simp only [hTRes], tres_halt_le key⟩
  · simp only [hTRes, reduceCtorEq] at h
  · simp only [hTRes, reduceCtorEq] at h

end rel

/-- The fundamental law of H for the injection with the input's heap counter at least the output's. -/
theorem fundInjLeSub (c : H.Ctx) (I : ExecutionEnv) : (Rel.injLeSub c I).Fund where
  env_mono hle he := EnvRel.mono hle he
  env_empty _ := fun k v hk => by simp at hk
  evalOp he h := evalOp_rel he h
  bindV he hv h := bindVals_rel c.structs he hv h
  stmt he hs h := hstep_rel_le hs he h
  term he hs h := hterm_rel_le hs he h

/-- Related halting outcomes of `Rel.injLeSub` are equal, so the input's refines the output's. -/
theorem Rel.injLeSub_halt (c : H.Ctx) (I : ExecutionEnv) {out out₀ : H.Outcome}
    (h : (Rel.injLeSub c I).halt out out₀) : H.OutRefines out₀ out := by
  obtain rfl : out = out₀ := h
  exact H.OutRefines.refl _

end Fe.Sonatina.Cfg
