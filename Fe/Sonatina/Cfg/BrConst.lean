import Fe.Sonatina.Cfg.Tunnel

/-!
# A branch on an immediate is a jump (`s3/prune`)

A `br` whose condition is an immediate goes to one target, the one its value picks, whatever the state is.
The optimizer folds it (`jump` to that target) and the block the branch did not take loses a predecessor.
`Cfg/Collapse.lean` accepts a `br` made a `jump` when both targets reach the same block; it does not
accept this one, whose targets differ.  `checkFunc g c` is the check of this fold alone: `c` is `g` with some
terminators `br (imm w k) nz z` replaced by `jump (if k ≠ 0 then nz else z)`, and nothing else (the same
name, parameters, block ids in the same order, phis and statements).

The target is the one the branch takes, so the output enters it from the same block as the input does and
the phis take the same operands: there is no chase through empty blocks and no phi check.  The condition is
an immediate, which evaluates to a scalar in every environment, so the input's `br` is never stuck: there is
no operand to be defined (`Collapse.localOp`).

The relation is `Rel.eq` (`brConst_funcSim`): equal environments, states and outcomes.  The simulation runs
block by block: the same block, entered from the same block, with the same environment and state; where the
output goes from `b` to `d` by its `jump`, the input's `br` goes to the same `d`.
-/

namespace Fe.Sonatina.Cfg.BrConst

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The terminator `t'` of the output's block is the input block `b`'s, or the `jump` to the target that
    `b`'s `br` on an immediate takes. -/
def termOk (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br (.imm _ k) nz z), .base (.jump d) => d == if k != 0 then nz else z
    | _, _ => false

def blockOk (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termOk b b'.term

/-- `c` is `g` with some branches on an immediate made jumps to the target they take. -/
def checkFunc (g c : HFunc) : Bool :=
  c.name == g.name && decide (c.params = g.params) && c.blocks.length == g.blocks.length &&
    (c.blocks.zip g.blocks).all fun p => blockOk p.2 p.1

/-- Why `checkFunc` refuses the pair, if it does. -/
def whyFunc (g c : HFunc) : Option String :=
  if c.name != g.name then some "the name differs"
  else if !decide (c.params = g.params) then some "the parameters differ"
  else if c.blocks.length != g.blocks.length then some "the block lists differ in length"
  else (c.blocks.zip g.blocks).findSome? fun p =>
    if p.1.id != p.2.id then some s!"block {p.2.id}: the ids differ"
    else if !decide (p.1.phis = p.2.phis) then some s!"block {p.2.id}: the phis differ"
    else if !decide (p.1.body = p.2.body) then some s!"block {p.2.id}: the statements differ"
    else if termOk p.2 p.1.term then none
    else match p.2.term, p.1.term with
      | .base (.br (.imm ..) _ _), .base (.jump _) =>
        some s!"block {p.2.id}: the jump is not to the target the branch takes"
      | .base (.br ..), .base (.jump _) =>
        some s!"block {p.2.id}: the branch's condition is not an immediate"
      | _, _ =>
        some s!"block {p.2.id}: the terminator differs and is not a branch on an immediate made a jump"

/-! ## What an accepted pair is -/

structure Spec (g c : HFunc) : Prop where
  params : c.params = g.params
  blocks : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
    termOk b b'.term = true) c.blocks g.blocks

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
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk b b'.term = true) l' l → ∀ {id : Nat} {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOk b b'.term = true
  | _, _, .nil, _, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, id, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr.2⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk b b'.term = true) l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## The terminator -/

/-- The output's terminator is the input's, or the `jump` to the target the input's `br` on an immediate
    takes. -/
theorem termOk_cases {b : HBlock} {t' : HTerm} (h : termOk b t' = true) :
    t' = b.term ∨ ∃ w k nz z, b.term = .base (.br (.imm w k) nz z) ∧
      t' = .base (.jump (if k != 0 then nz else z)) := by
  unfold termOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    split at h
    · rename_i w k nz z d hb
      exact ⟨w, k, nz, z, hb, by rw [beq_iff_eq.mp h]⟩
    · cases h

/-- A `br` on an immediate goes to the target its value picks, in every environment and state. -/
theorem step_br_imm (I : ExecutionEnv) (e : HEnv) (st : H.State) (w k nz z : Nat) :
    H.stepTerm I e st (.base (.br (.imm w k) nz z)) = .goto (if k != 0 then nz else z) := rfl

/-! ## The simulation -/

theorem brConst_exec {c : H.Ctx} {I : ExecutionEnv} {g g' : HFunc} (hs : Spec g g')
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.eq (HLang c I)) C' C) {args : List H.Val}
    {st : H.State} {o' : (HLang c I).FO} (h : ExecFuncO (HLang c I) C' g' args st o') :
    ∃ o, ExecFuncO (HLang c I) C g args st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    e = e' ∧ st = st' ∧ b = b' ∧ p = p'
  have sim : Sim (HLang c I) C' C g' g Q Eq := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨rfl, rfl, rfl, rfl⟩ h₁
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hphis, hbody, hterm⟩ := blocks_find hs.blocks hob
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
        rcases termOk_cases hterm with heq | ⟨w, k, nz, z, hb, hx⟩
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
        · have hobt : H.stepTerm I e₂ st₂ ob.term = .goto (if k != 0 then nz else z) := by
            rw [hx]; rfl
          have ht2 : hTRes st₂ (H.stepTerm I e₂ st₂ ob.term) = some r' := ht'
          rw [hobt] at ht2
          simp only [hTRes, Option.some.injEq] at ht2
          subst ht2
          have hterm_in : (HLang c I).term e₂ st₂ (hSyn.term bb)
              (.goto (if k != 0 then nz else z) st₂) := by
            show hTRes st₂ (H.stepTerm I e₂ st₂ bb.term) = _
            rw [hb, step_br_imm]; rfl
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
theorem brConst_funcSim {g c' : HFunc} (h : checkFunc g c' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eq (HLang c I)) c' g := by
  intro C C' hC ρ args' args st' st o' ha hs h'
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := brConst_exec (checkFunc_spec h) hC h'
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

end Fe.Sonatina.Cfg.BrConst
