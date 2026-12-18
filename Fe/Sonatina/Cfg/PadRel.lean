import Fe.Sonatina.Cfg.PadStep

/-!
# The block injection at which the output's blocks may be larger (`s3/relvalid/PLAN-promote.md`)

`Rel.injPadSub` is `Rel.injLeSub` (`Cfg/InjHeap.lean`) with the output's blocks allowed to be larger than the
input's: the output state is related to the input's through its own truncation to the input's sizes
(`StRelP`, `State.trunc` of `Cfg/PadTrunc.lean`), where the relation of equal sizes holds.  An access of the
output that reaches past the input's block is `ub` in the input (`stepInst_trunc`, `stepTerm_trunc`:
`Cfg/PadStep.lean`), which the relation excuses: an output statement that goes on against an input that halts
in an excuse (`Rel.sres`), and an output that halts against an input that halts `ub` (`halt` below).

- `StRelP`, `Rel.injPadWith`, `Rel.injPadSub`, `Rel.injPadSub_halt`;
- `hstep_rel_pad`, `hterm_rel_pad`: a statement or terminator of the output is matched by the same one of the
  input (`hstep_rel_le`, `hterm_rel_le` on the cut state), or the input is `ub`;
- `fundInjPadSub`: its fundamental law.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The output state, cut to the input's sizes, is related to the input's by the relation of equal sizes. -/
def StRelP (ρ : Inj) (st' st : H.State) : Prop :=
  ∃ sz : Nat → Nat, st'.Fits sz ∧ StRelH (· ≤ ·) ρ (st'.trunc sz) st

/-- `Rel.injLeWith` with the output's blocks possibly larger (`StRelP`), and an output that halts related to an
    input that halts `ub`. -/
def Rel.injPadWith (c : H.Ctx) (I : ExecutionEnv) (env : Inj → H.HEnv → H.HEnv → Prop) :
    Rel (HLang c I) where
  W := Inj
  le := Inj.le
  le_refl := Inj.le_refl
  le_trans := Inj.le_trans
  val := ValRel
  st := StRelP
  halt h' h := h' = h ∨ h = H.Outcome.ub
  env := env
  val_mono := fun h hv => ValRel.mono h hv

/-- `Rel.injPadWith` for a pass that drops bindings. -/
abbrev Rel.injPadSub (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) :=
  Rel.injPadWith c I (Rel.envSub (L := HLang c I) ValRel)

/-- Related halting outcomes of `Rel.injPadSub`: the input's refines the output's (an input `ub` excuses any). -/
theorem Rel.injPadSub_halt (c : H.Ctx) (I : ExecutionEnv) {out out₀ : H.Outcome}
    (h : (Rel.injPadSub c I).halt out out₀) : H.OutRefines out₀ out := by
  rcases h with rfl | rfl
  · exact H.OutRefines.refl _
  · exact .inl rfl

/-- Two initial states of one world are related by the empty bijection. -/
theorem StRelP.init (w : World) : StRelP Inj.empty (H.State.init w) (H.State.init w) :=
  ⟨fun _ => 0, fun b blk hb => by simp [H.State.init] at hb, StRelH.init_le w⟩

/-! ## Statements -/

/-- The result of a statement on the cut state: what the original's, cut at some sizes that fit. -/
inductive StepTrunc : SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | ok {vs : List H.Val} {st₁ : H.State} {sz₁ : Nat → Nat} :
      st₁.Fits sz₁ → StepTrunc (.ok vs st₁) (.ok vs (st₁.trunc sz₁))
  | halt {h : H.Outcome} : StepTrunc (.halt h) (.halt h)

section step

variable {c : H.Ctx} {I : ExecutionEnv} {e : H.HEnv} {st' : H.State} {sz : Nat → Nat}

/-- A statement of the output runs on its cut state to `ub`, or to its result, cut. -/
theorem hstep_trunc (hfit : st'.Fits sz) {s : H.HStmt} {r' : SRes H.Val H.State H.Outcome}
    (h : HStep c I e st' s r') :
    HStep c I e (st'.trunc sz) s (.halt .ub) ∨
      ∃ rT, HStep c I e (st'.trunc sz) s rT ∧ StepTrunc r' rT := by
  cases h with
  | ok hi =>
    rcases stepInst_trunc (c := c) (I := I) (e := e) hfit s.inst with hub | heq
    · exact Or.inl (.ub hub)
    · rw [hi] at heq
      have hext := stepInst_ext c I e st' s.inst
      have hsz := stepInst_blocks_size c I e st' s.inst
      rw [hi] at hext hsz
      exact Or.inr ⟨_, .ok heq, .ok (hfit.of_ext hext hsz)⟩
  | exit hi =>
    rcases stepInst_trunc (c := c) (I := I) (e := e) hfit s.inst with hub | heq
    · exact Or.inl (.ub hub)
    · rw [hi] at heq
      exact Or.inr ⟨_, .exit heq, .halt⟩
  | ub hi =>
    rcases stepInst_trunc (c := c) (I := I) (e := e) hfit s.inst with hub | heq
    · exact Or.inl (.ub hub)
    · rw [hi] at heq
      exact Or.inl (.ub heq)
  | alloca hs hn ha hf =>
    have h1 := HStep.alloca (c := c) (I := I) (env := e) (st := st'.trunc sz) hs hn ha hf
    rw [trunc_blocks_size, ← trunc_alloc .alloca _ _ _ hf] at h1
    exact Or.inr ⟨_, h1, .ok (hfit.alloc .alloca _ _ _ hf)⟩
  | objAlloc hs hn ha hf =>
    have h1 := HStep.objAlloc (c := c) (I := I) (env := e) (st := st'.trunc sz) hs hn ha hf
    rw [trunc_blocks_size, ← trunc_allocObj _ _ _ hf] at h1
    exact Or.inr ⟨_, h1, .ok (hfit.allocObj _ _ _ hf)⟩
  | malloc hs hv hsc hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    have h1 := HStep.malloc (c := c) (I := I) (st := st'.trunc sz) hs hv hsc
      (by simpa [trunc_word] using hbud) (by simpa [trunc_word] using ha) (by simpa [trunc_word] using hf)
    simp only [trunc_word, trunc_heapReq, trunc_blocks_size] at h1
    rw [← trunc_alloc .malloc _ _ _ (by simpa using hf)] at h1
    exact Or.inr ⟨_, h1, .ok (hfit.alloc .malloc _ _ _ hf)⟩
  | exhausted hs hv hsc hbud =>
    have h1 := HStep.exhausted (c := c) (I := I) (st := st'.trunc sz) hs hv hsc
      (by simpa [trunc_word] using hbud)
    exact Or.inr ⟨_, h1, .halt⟩

/-- The result of a terminator on the cut state: the original's, its state cut at sizes that fit. -/
inductive TermTrunc : Cfg.TRes H.Val H.State H.Outcome → Cfg.TRes H.Val H.State H.Outcome → Prop
  | goto {d : Nat} {st₁ : H.State} {sz₁ : Nat → Nat} :
      st₁.Fits sz₁ → TermTrunc (.goto d st₁) (.goto d (st₁.trunc sz₁))
  | ret {vs : List H.Val} {st₁ : H.State} {sz₁ : Nat → Nat} :
      st₁.Fits sz₁ → TermTrunc (.ret vs st₁) (.ret vs (st₁.trunc sz₁))
  | halt {h : H.Outcome} : TermTrunc (.halt h) (.halt h)

/-- A terminator of the output runs on its cut state to `halt ub` where it halted, or to its result, cut. -/
theorem hterm_trunc (hfit : st'.Fits sz) {t : H.HTerm} {r' : Cfg.TRes H.Val H.State H.Outcome}
    (h : hTRes st' (H.stepTerm I e st' t) = some r') :
    ((∃ o, r' = .halt o) ∧ hTRes (st'.trunc sz) (H.stepTerm I e (st'.trunc sz) t) = some (.halt .ub)) ∨
      ∃ rT, hTRes (st'.trunc sz) (H.stepTerm I e (st'.trunc sz) t) = some rT ∧ TermTrunc r' rT := by
  rcases stepTerm_trunc (I := I) (e := e) hfit t with ⟨hub, o, ho⟩ | heq
  · left
    rw [ho] at h
    simp only [hTRes, Option.some.injEq] at h
    exact ⟨⟨o, h.symm⟩, by rw [hub]; rfl⟩
  · right
    rw [heq]
    cases hx : H.stepTerm I e st' t with
    | goto d =>
      rw [hx] at h
      simp only [hTRes, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, .goto hfit⟩
    | ret vs =>
      rw [hx] at h
      simp only [hTRes, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, .ret hfit⟩
    | halt o =>
      rw [hx] at h
      simp only [hTRes, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, .halt⟩
    | stuck why => rw [hx] at h; simp [hTRes] at h
    | diverge => rw [hx] at h; simp [hTRes] at h

end step

section rel

variable {c : H.Ctx} {I : ExecutionEnv} {ρ : Inj} {st' st : H.State}

theorem sres_pad_of_le {r' rT r : SRes H.Val H.State H.Outcome} (htr : StepTrunc r' rT)
    (h : (Rel.injLeSub c I).sres ρ rT r) : (Rel.injPadSub c I).sres ρ r' r := by
  cases htr with
  | ok hfit =>
    cases r with
    | ok vs st₂ =>
      simp only [Rel.sres] at h ⊢
      obtain ⟨ρ', hle, hvs, hst⟩ := h
      exact ⟨ρ', hle, hvs, _, hfit, hst⟩
    | halt x => exact h
  | halt =>
    cases r with
    | ok vs st₂ => exact h.elim
    | halt x => exact Or.inl h

/-- A statement of the output is matched by the same statement of the input, or the input is `ub`. -/
theorem hstep_rel_pad (hs : StRelP ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e)
    {s : H.HStmt} {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injPadSub c I).sres ρ r' r := by
  obtain ⟨sz, hfit, hT⟩ := hs
  rcases hstep_trunc hfit h with hub | ⟨rT, hrT, htr⟩
  · obtain ⟨r, hr, hrel⟩ := hstep_rel_le hT he hub
    cases r with
    | ok vs st₂ => exact hrel.elim
    | halt x =>
      have hx : H.Outcome.ub = x := hrel
      subst hx
      refine ⟨_, hr, ?_⟩
      cases r' with
      | ok vs st₁ => exact Or.inl rfl
      | halt h' => exact Or.inr rfl
  · obtain ⟨r, hr, hrel⟩ := hstep_rel_le hT he hrT
    exact ⟨r, hr, sres_pad_of_le htr hrel⟩

theorem tres_pad_of_le {r' rT r : Cfg.TRes H.Val H.State H.Outcome} (htr : TermTrunc r' rT)
    (h : (Rel.injLeSub c I).tres ρ rT r) : (Rel.injPadSub c I).tres ρ r' r := by
  cases htr with
  | goto hfit =>
    cases r with
    | goto d₂ st₂ =>
      simp only [Rel.tres] at h ⊢
      obtain ⟨hd, ρ', hle, hst⟩ := h
      exact ⟨hd, ρ', hle, _, hfit, hst⟩
    | ret _ _ => exact h.elim
    | halt _ => exact h.elim
  | ret hfit =>
    cases r with
    | goto _ _ => exact h.elim
    | ret vs₂ st₂ =>
      simp only [Rel.tres] at h ⊢
      obtain ⟨ρ', hle, hvs, hst⟩ := h
      exact ⟨ρ', hle, hvs, _, hfit, hst⟩
    | halt _ => exact h.elim
  | halt =>
    cases r with
    | goto _ _ => exact h.elim
    | ret _ _ => exact h.elim
    | halt x => exact Or.inl h

/-- A terminator of the output is matched by the same terminator of the input, or the input halts `ub`. -/
theorem hterm_rel_pad (hs : StRelP ρ st' st) {e' e : H.HEnv} (he : EnvRel ρ e' e) {t : H.HTerm}
    {r' : Cfg.TRes H.Val H.State H.Outcome} (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injPadSub c I).tres ρ r' r := by
  obtain ⟨sz, hfit, hT⟩ := hs
  rcases hterm_trunc hfit h with ⟨⟨o, ho⟩, hub⟩ | ⟨rT, hrT, htr⟩
  · obtain ⟨r, hr, hrel⟩ := hterm_rel_le (c := c) hT he hub
    cases r with
    | goto d st₂ => exact hrel.elim
    | ret vs st₂ => exact hrel.elim
    | halt x =>
      have hx : H.Outcome.ub = x := hrel
      subst hx
      subst ho
      exact ⟨_, hr, Or.inr rfl⟩
  · obtain ⟨r, hr, hrel⟩ := hterm_rel_le (c := c) hT he hrT
    exact ⟨r, hr, tres_pad_of_le htr hrel⟩

/-- The site of `promote_mallocs`: the output allocates a block of `n` bytes, the input one of `m ≤ n` bytes (with the
    first `m` of the output's bytes, the same address word), and counts it in the heap budget; the two new pointers are
    related. -/
theorem StRelP.site (hs : StRelP ρ st' st) (k' k : H.BlockKind) (n m addr : Nat) (fresh : List UInt8)
    (hf : fresh.length = n) (hm : m ≤ n) :
    ∃ ρ', Inj.le ρ ρ' ∧ ValRel ρ' (.ptr st'.blocks.size 0) (.ptr st.blocks.size 0) ∧
      StRelP ρ' (st'.alloc k' n addr fresh)
        { st.alloc k m addr (fresh.take m) with heapReq := st.heapReq + H.align32 m } := by
  obtain ⟨sz, hfit, hT⟩ := hs
  obtain ⟨hle, hst, hptr⟩ := hT.alloc_both k' k m addr (fresh.take m)
  generalize (ρ.extend (st'.trunc sz).blocks.size st.blocks.size hT.dom_fresh hT.rng_fresh) = ρ'' at hle hst hptr
  rw [trunc_blocks_size] at hptr
  refine ⟨ρ'', hle, hptr, szPush st' sz m, hfit.alloc_cut k' n m addr fresh hf hm, ?_⟩
  rw [trunc_alloc_cut k' n m addr fresh hf hm]
  exact ⟨hst.world, Nat.le_add_right_of_le hT.heapReq, hst.blocks⟩

/-- A dead allocation in the input alone (removed in the output): the output state is unchanged,
    the input appends a new block and increases `heapReq`; all existing mapped blocks are
    preserved under the same injection `ρ`. -/
theorem StRelP.alloc_right (hs : StRelP ρ st' st) (k : H.BlockKind) (m addr : Nat)
    (fresh : List UInt8) :
    StRelP ρ st' { st.alloc k m addr fresh with heapReq := st.heapReq + H.align32 m } := by
  obtain ⟨sz, hfit, hT⟩ := hs
  have h := hT.alloc_right k m addr fresh
  exact ⟨sz, hfit, h.world, Nat.le_add_right_of_le hT.heapReq, h.blocks⟩

end rel

/-- The fundamental law of H for the injection at which the output's blocks may be larger. -/
theorem fundInjPadSub (c : H.Ctx) (I : ExecutionEnv) : (Rel.injPadSub c I).Fund where
  env_mono hle he := EnvRel.mono hle he
  env_empty _ := fun k v hk => by simp at hk
  evalOp he h := evalOp_rel he h
  bindV he hv h := bindVals_rel c.structs he hv h
  stmt he hs h := hstep_rel_pad hs he h
  term he hs h := hterm_rel_pad hs he h

end Fe.Sonatina.Cfg
