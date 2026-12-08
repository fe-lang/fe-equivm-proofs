import Fe.Sonatina.Cfg.BrConst
import Fe.Sonatina.Cfg.HopSim

/-!
# A branch or a `br_table` on an immediate is a jump (`DESIGN-EXT-CONTROL.md` §4.4, P0, tip C8)

`BrConst` with one more terminator: a `br_table` whose scrutinee and keys are immediates goes to one target, the first case whose
key is the scrutinee's word, else the default (`Hop.tableDest`), whatever the state is.  `sccp_prune` folds it into the `jump` to
that target.  `checkFunc g c`: `c` is `g` with some terminators `br (imm w k) nz z` made `jump (if k ≠ 0 then nz else z)` (`BrConst`'s
`termOk`) and some `br_table (imm w k) d cs` with immediate keys made `jump t`, `t` the target `tableDest k d cs` gives, and nothing
else.  A table with no case of that key and no default is `ub` in the input; it is not accepted (`tableDest` is `none` there).

The relation is `Rel.eq` (`brConstX_funcSim`), the simulation `BrConst`'s: the same block, entered from the same block, with the
same environment and state; where the output's `jump` goes to `d`, the input's terminator goes to `d` in every environment and
state (`termOkX_step`).
-/

namespace Fe.Sonatina.Cfg.BrConstX

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The output's terminator `t'` is the `jump` to the target that `b`'s `br_table` on an immediate, with immediate keys, takes. -/
def tableOk (b : HBlock) (t' : HTerm) : Bool :=
  match b.term, t' with
  | .base (.brTable (.imm _ k) d cs), .base (.jump t) => Hop.tableDest k d cs == some t
  | _, _ => false

/-- The terminator `t'` of the output's block is the input block `b`'s, or the `jump` to the target that `b`'s `br` or `br_table`
    on an immediate takes. -/
def termOkX (b : HBlock) (t' : HTerm) : Bool := BrConst.termOk b t' || tableOk b t'

def blockOk (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termOkX b b'.term

/-- `c` is `g` with some branches and tables on an immediate made jumps to the target they take. -/
def checkFunc (g c : HFunc) : Bool :=
  c.name == g.name && decide (c.params = g.params) && c.blocks.length == g.blocks.length &&
    (c.blocks.zip g.blocks).all fun p => blockOk p.2 p.1

/-- Why `termOkX` refuses the `jump` `t'` that replaces the branch or table ending `b`; `none` when it accepts it, or when `t'` is no
    jump replacing a branch or table. -/
def whyJump (b : HBlock) (t' : HTerm) : Option String :=
  if termOkX b t' then none
  else match b.term, t' with
    | .base (.br (.imm ..) _ _), .base (.jump _) => some s!"block {b.id}: the jump is not to the target the branch takes"
    | .base (.brTable (.imm ..) _ cs), .base (.jump _) =>
      if Hop.allImm cs then some s!"block {b.id}: the jump is not to the target the table takes (or it takes none)"
      else some s!"block {b.id}: a key of the table is not an immediate"
    | .base (.br ..), .base (.jump _) | .base (.brTable ..), .base (.jump _) =>
      some s!"block {b.id}: the condition is not an immediate"
    | _, _ => none

/-- Why `checkFunc` refuses the pair, if it does. -/
def whyFunc (g c : HFunc) : Option String :=
  if c.name != g.name then some "the name differs"
  else if !decide (c.params = g.params) then some "the parameters differ"
  else if c.blocks.length != g.blocks.length then some "the block lists differ in length"
  else (c.blocks.zip g.blocks).findSome? fun p =>
    if p.1.id != p.2.id then some s!"block {p.2.id}: the ids differ"
    else if !decide (p.1.phis = p.2.phis) then some s!"block {p.2.id}: the phis differ"
    else if !decide (p.1.body = p.2.body) then some s!"block {p.2.id}: the statements differ"
    else if termOkX p.2 p.1.term then none
    else (whyJump p.2 p.1.term).getD
      s!"block {p.2.id}: the terminator differs and is not a branch or table on an immediate made a jump"

/-! ## What an accepted pair is -/

/-- The block relation of an accepted pair. -/
def BlockRel (b' b : HBlock) : Prop := b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧ termOkX b b'.term = true

structure Spec (g c : HFunc) : Prop where
  params : c.params = g.params
  blocks : List.Forall₂ BlockRel c.blocks g.blocks

theorem checkFunc_spec {g c : HFunc} (h : checkFunc g c = true) : Spec g c := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hparams⟩, hlen⟩, hall⟩ := h
  refine ⟨hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨hid, hphis⟩, hbody⟩, hterm⟩ := hb
  exact ⟨hid, hphis, hbody, hterm⟩

theorem blocks_find :
    ∀ {l' l : List HBlock}, List.Forall₂ BlockRel l' l → ∀ {id : Nat} {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' → ∃ b, l.find? (hSyn.bid · == id) = some b ∧ BlockRel b' b
  | _, _, .nil, _, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, id, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head :
    ∀ {l' l : List HBlock}, List.Forall₂ BlockRel l' l → ∀ {b' : HBlock}, l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## The terminator -/

/-- A `br_table` on an immediate whose keys are immediates goes to the target `tableDest` gives, in every environment and state. -/
theorem step_brTable_imm (I : ExecutionEnv) (e : HEnv) (st : H.State) (w k : Nat) (d : Option Nat) (cs : List (Operand × Nat))
    {t : Nat} (h : Hop.tableDest k d cs = some t) : H.stepTerm I e st (.base (.brTable (.imm w k) d cs)) = .goto t := by
  unfold Hop.tableDest at h
  split at h
  · rename_i hall
    simp only [H.stepTerm, H.evalOp, Hop.cases_imm st.word (fun _ _ => rfl) e cs hall, Val.isScalar, ↓reduceIte]
    simp only [State.word, Val.word] at h ⊢
    rw [h]
  · cases h

/-- The output's terminator is the input's, or a `jump` to the target the input's terminator goes to in every environment and
    state. -/
theorem termOkX_step {b : HBlock} {t' : HTerm} (h : termOkX b t' = true) :
    t' = b.term ∨ ∃ d, t' = .base (.jump d) ∧ ∀ I e st, H.stepTerm I e st b.term = .goto d := by
  unfold termOkX at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rcases BrConst.termOk_cases h with h | ⟨w, k, nz, z, hb, hx⟩
    · exact .inl h
    · exact .inr ⟨_, hx, fun I e st => by rw [hb]; rfl⟩
  · refine .inr ?_
    unfold tableOk at h
    split at h
    · rename_i w k d cs t hb _
      exact ⟨t, rfl, fun I e st => by rw [hb]; exact step_brTable_imm I e st w k d cs (beq_iff_eq.mp h)⟩
    · cases h

/-! ## The simulation -/

theorem brConstX_exec {c : H.Ctx} {I : ExecutionEnv} {g g' : HFunc} (hs : Spec g g')
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.eq (HLang c I)) C' C) {args : List H.Val}
    {st : H.State} {o' : (HLang c I).FO} (h : ExecFuncO (HLang c I) C' g' args st o') :
    ∃ o, ExecFuncO (HLang c I) C g args st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    e = e' ∧ st = st' ∧ b = b' ∧ p = p'
  have sim : Sim (HLang c I) C' C g' g Q Eq := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨rfl, rfl, rfl, rfl⟩ h₁
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, hphis, hbody, hterm⟩ := blocks_find hs.blocks hob
    have hbb' : g.block? b = some bb := hbb
    have he₁ : (HLang c I).enter e p bb = some e₁' := by
      have hph : hSyn.phis ob = hSyn.phis bb := hphis
      unfold Lang.enter at he₁' ⊢
      rw [hph] at he₁'
      exact he₁'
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
        rcases termOkX_step hterm with heq | ⟨d, hx, hgo⟩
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
            exact .inr ⟨(e₂, some b, d', st₃'), ⟨rfl, rfl, rfl, rfl⟩,
              fun o ho => .next (.goto hbb' he₁ hbo ht'') ho⟩
          | ret vs' st₃' => exact .inr ⟨_, .done (.ret hbb' he₁ hbo ht''), rfl⟩
          | halt x' => exact .inr ⟨_, .done (.halt hbb' he₁ hbo ht''), rfl⟩
        · have hobt : H.stepTerm I e₂ st₂ ob.term = .goto d := by
            rw [hx]; rfl
          have ht2 : hTRes st₂ (H.stepTerm I e₂ st₂ ob.term) = some r' := ht'
          rw [hobt] at ht2
          simp only [hTRes, Option.some.injEq] at ht2
          subst ht2
          have hterm_in : (HLang c I).term e₂ st₂ (hSyn.term bb) (.goto d st₂) := by
            show hTRes st₂ (H.stepTerm I e₂ st₂ bb.term) = _
            rw [hgo I e₂ st₂]; rfl
          exact .inr ⟨(e₂, some b, _, st₂), ⟨rfl, rfl, rfl, rfl⟩,
            fun o ho => .next (.goto hbb' he₁ hbo hterm_in) ho⟩
  -- The entry.
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  obtain ⟨e₀, hh, hid⟩ := blocks_head hs.blocks he₀'
  have hparams : hSyn.params g' = hSyn.params g := hs.params
  rw [hparams] at hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, hSyn.bid e₀, st)
    ⟨rfl, rfl, hid.symm, rfl⟩
  exact ⟨o, ⟨e₀, env', hh, hp', ho⟩, hor⟩

/-- An accepted fold is a `FuncSim` at equality, in every context. -/
theorem brConstX_funcSim {g c' : HFunc} (h : checkFunc g c' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eq (HLang c I)) c' g := by
  intro C C' hC ρ args' args st' st o' ha hs h'
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := brConstX_exec (checkFunc_spec h) hC h'
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

end Fe.Sonatina.Cfg.BrConstX
