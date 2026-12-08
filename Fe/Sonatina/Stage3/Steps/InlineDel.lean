import Fe.Sonatina.Stage3.Steps.InlineSim

/-!
# Deleting the region a never-returning callee leaves behind (`s4/inline`)

With a callee that never returns, the rebuild rule deletes the continuation and the blocks only it reaches, and the phi
operands those blocks gave to the blocks they jump to (`dropRegion`).  Deleting any set of blocks but the entry, and phi
operands whose incoming block is deleted, refines (`delete_funcSim`): a run of the output never enters a deleted block,
and enters a kept block from a kept one, whose operand is the input's.  No reachability is proved; the region is computed
only to match the compiler's text.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-- A block with the phi operands `keep` drops removed. -/
def prune (keep : HBlock → Operand × Nat → Bool) (B : HBlock) : HBlock :=
  { B with phis := B.phis.map fun φ => { φ with incoming := φ.incoming.filter (keep B) } }

theorem deleteBlocks_eq (bs : List HBlock) (D : List Nat) : ∃ keep : HBlock → Operand × Nat → Bool,
    deleteBlocks bs D = (bs.filter fun B => !D.contains B.id).map (prune keep) ∧
    ∀ B q, keep B q = false → D.contains q.2 = true := by
  refine ⟨fun B q => !(D.contains q.2 && (((bs.find? (·.id == q.2)).map (·.term.succs)).getD []).contains B.id),
    rfl, fun B q h => ?_⟩
  simp only [Bool.not_eq_false', Bool.and_eq_true] at h
  exact h.1

theorem find_filter_eq {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, q a = true → p a = true) →
    (l.filter p).find? q = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ih := find_filter_eq (l := l) fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    by_cases hq : q a = true
    · rw [List.filter_cons_of_pos (h a (List.mem_cons_self ..) hq), List.find?_cons_of_pos hq,
        List.find?_cons_of_pos hq]
    · rw [List.find?_cons_of_neg hq]
      by_cases hp : p a = true
      · rw [List.filter_cons_of_pos hp, List.find?_cons_of_neg hq, ih]
      · rw [List.filter_cons_of_neg hp, ih]

section del

variable {cx : H.Ctx} {I : Ethereum.ExecutionEnv}

/-- A block of the output, by its id: a kept block of the input, pruned. -/
theorem find_deleted {D : List Nat} {keep : HBlock → Operand × Nat → Bool} {bs : List HBlock} {x : Nat}
    {B' : HBlock} (h : ((bs.filter fun B => !D.contains B.id).map (prune keep)).find? (·.id == x) = some B') :
    ∃ B, bs.find? (·.id == x) = some B ∧ B' = prune keep B ∧ D.contains x = false := by
  rw [List.find?_map] at h
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp h
  have hB' : (bs.filter fun B => !D.contains B.id).find? (·.id == x) = some B := hB
  have hBx : B.id = x := by simpa using List.find?_some hB'
  have hBk : D.contains B.id = false := by
    have := List.mem_filter.mp (List.mem_of_find?_eq_some hB')
    simpa using this.2
  refine ⟨B, ?_, rfl, hBx ▸ hBk⟩
  rw [← find_filter_eq (p := fun B => !D.contains B.id) fun B₀ _ hB₀ => ?_]
  · exact hB'
  · simp only [beq_iff_eq] at hB₀
    rw [hB₀, ← hBx, hBk]; rfl

/-- Entering a pruned block from a kept block is entering the block. -/
theorem enter_pruned {D : List Nat} {keep : HBlock → Operand × Nat → Bool}
    (hdrop : ∀ B q, keep B q = false → D.contains q.2 = true) {B : HBlock} {env : H.HEnv} {prev : Option Nat}
    (hp : ∀ p, prev = some p → D.contains p = false) :
    (HLang cx I).enter env prev (prune keep B) = (HLang cx I).enter env prev B := by
  unfold Lang.enter
  simp only [hSyn, prune]
  have hds : (B.phis.map fun φ => ({ φ with incoming := φ.incoming.filter (keep B) } : Phi)).map
      (fun φ => (φ.dst, φ.ty)) = B.phis.map fun φ => (φ.dst, φ.ty) := by
    rw [List.map_map]; rfl
  have hm := mapM_map_agree (fun φ : Phi => ({ φ with incoming := φ.incoming.filter (keep B) } : Phi))
    (fun φ => prev >>= Steps.inc φ >>= H.evalOp env) (fun φ => prev >>= Steps.inc φ >>= H.evalOp env) B.phis
    (fun φ _ => by
      cases prev with
      | none => rfl
      | some p =>
        have hpD := hp p rfl
        simp only [Option.bind_eq_bind, Option.bind_some]
        unfold Steps.inc
        simp only
        rw [find_filter_eq fun q _ hq => ?_]
        cases hk : keep B q with
        | true => rfl
        | false =>
          have := hdrop B q hk
          simp only [beq_iff_eq] at hq
          rw [hq, hpD] at this
          cases this)
  rw [hm, hds]

/-- A block of the output with its blocks deleted is a block of the input, from a kept block. -/
theorem oneBlock_deleted {D : List Nat} {keep : HBlock → Operand × Nat → Bool}
    (hdrop : ∀ B q, keep B q = false → D.contains q.2 = true) {f : HFunc} {C : CallRel (HLang cx I)}
    {s : (HLang cx I).BState} {n : Next (HLang cx I)} (hp : ∀ p, s.2.1 = some p → D.contains p = false)
    (h : OneBlock (HLang cx I) C { f with blocks := (f.blocks.filter fun B => !D.contains B.id).map (prune keep) } s n) :
    OneBlock (HLang cx I) C f s n ∧ D.contains s.2.2.1 = false := by
  obtain ⟨env, prev, x, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨B, hB, rfl, hx⟩ := find_deleted hb
    rw [enter_pruned hdrop hp] at he
    exact ⟨.goto hB he hbody ht, hx⟩
  | ret hb he hbody ht =>
    obtain ⟨B, hB, rfl, hx⟩ := find_deleted hb
    rw [enter_pruned hdrop hp] at he
    exact ⟨.ret hB he hbody ht, hx⟩
  | halt hb he hbody ht =>
    obtain ⟨B, hB, rfl, hx⟩ := find_deleted hb
    rw [enter_pruned hdrop hp] at he
    exact ⟨.halt hB he hbody ht, hx⟩
  | bodyHalt hb he hbody =>
    obtain ⟨B, hB, rfl, hx⟩ := find_deleted hb
    rw [enter_pruned hdrop hp] at he
    exact ⟨.bodyHalt hB he hbody, hx⟩

theorem oneBlock_prev {f : HFunc} {C : CallRel (HLang cx I)} {s t : (HLang cx I).BState}
    (h : OneBlock (HLang cx I) C f s (.next t)) : t.2.1 = some s.2.2.1 := by
  cases h; rfl

/-- Deleting blocks other than the entry, and phi operands whose incoming block is deleted, refines. -/
theorem delete_funcSim {D : List Nat} {keep : HBlock → Operand × Nat → Bool}
    (hdrop : ∀ B q, keep B q = false → D.contains q.2 = true) {f : HFunc}
    (hentry : ∀ e, f.blocks.head? = some e → D.contains e.id = false) :
    FuncSim (HLang cx I) (Rel.eq _)
      { f with blocks := (f.blocks.filter fun B => !D.contains B.id).map (prune keep) } f := by
  intro C C' hC ρ args' args st' st o' hargs hst h
  obtain rfl := Rel.eqWith_vals hargs
  obtain rfl : st' = st := hst
  obtain ⟨e', env, he', hp, hr⟩ := h
  have sim : Sim (HLang cx I) C' C { f with blocks := (f.blocks.filter fun B => !D.contains B.id).map (prune keep) } f
      (fun s' s => s' = s ∧ ∀ p, s.2.1 = some p → D.contains p = false) (fun o' o => o' = o) := by
    intro s' s n' ⟨hss, hp'⟩ h1
    subst hss
    obtain ⟨h1', hx⟩ := oneBlock_deleted hdrop hp' h1
    rcases OneBlock.fund (Rel.eq_fund _) hC h1' () s' ⟨rfl, rfl, rfl, rfl⟩ with ⟨x, hx', h2⟩ | ⟨n, h2, hn⟩
    · exact .inl ⟨x, hx', .done h2⟩
    · right
      cases n' with
      | next t' =>
        cases n with
        | done o => exact hn.elim
        | next t =>
          simp only [Rel.next] at hn
          obtain ⟨ρ', hle, hcfg⟩ := hn
          obtain ⟨h₁, h₂, h₃, h₄⟩ := hcfg
          have ht : t' = t := Prod.ext h₃ (Prod.ext h₁ (Prod.ext h₂ h₄))
          subst ht
          refine ⟨t', ⟨rfl, fun p hp => ?_⟩, fun o ho => .next h2 ho⟩
          rw [oneBlock_prev h1'] at hp
          cases hp
          exact hx
      | done o' =>
        cases n with
        | next t => exact hn.elim
        | done o => exact ⟨o, .done h2, Rel.eqWith_fres hn⟩
  -- the entry is kept
  have hhead : ∀ e₀, f.blocks.head? = some e₀ →
      ((f.blocks.filter fun B => !D.contains B.id).map (prune keep)).head? = some (prune keep e₀) := by
    intro e₀ he₀
    cases hb : f.blocks with
    | nil => rw [hb] at he₀; cases he₀
    | cons B bs =>
      rw [hb] at he₀
      simp only [List.head?_cons, Option.some.injEq] at he₀
      subst he₀
      have hk := hentry B (by rw [hb]; rfl)
      rw [List.filter_cons_of_pos (by simpa using hk)]
      rfl
  have he'' : ((f.blocks.filter fun B => !D.contains B.id).map (prune keep)).head? = some e' := he'
  cases he₀ : f.blocks.head? with
  | none =>
    have : f.blocks = [] := List.head?_eq_none_iff.mp he₀
    rw [this] at he''
    cases he''
  | some e₀ =>
    rw [hhead e₀ he₀] at he''
    cases he''
    obtain ⟨o, ho, hor⟩ := sim.run hr (env, none, e₀.id, st') ⟨rfl, fun p hp => nomatch hp⟩
    refine ⟨o, ⟨e₀, env, he₀, hp, ho⟩, Rel.eqWith_ref.2 ?_⟩
    rcases hor with ⟨x, rfl, hx⟩ | rfl
    · exact .inl ⟨x, rfl, hx⟩
    · exact .inr rfl
end del

end Fe.Sonatina.Stage3.Place.Inline
