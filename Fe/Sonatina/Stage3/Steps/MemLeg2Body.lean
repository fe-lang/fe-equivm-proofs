import Fe.Sonatina.Stage3.Steps.MemLeg2Store

/-!
# The statements of a block (`s3/memleg2a`)

`body_sim`: the output's run of a block's statements, as `bodyOk` found them, is matched by the
input's run of its own, or the input halts with an excused outcome, or both halt alike.  By
induction on the input's statements: each statement is one of the cases of `StepOut`, and
`assemble` joins it with the rest.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg2

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem drop_cons_get {α : Type} {l : List α} {k : Nat} {s : α} {rest : List α}
    (h : l.drop k = s :: rest) : l[k]? = some s ∧ l.drop (k + 1) = rest := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun x => x[0]?) h
    simpa [List.getElem?_drop] using this
  · have h2 := congrArg (List.drop 1) h
    simpa using h2

/-- What follows a window is a part of the statements. -/
theorem copyWin_suffix {T : Ty} {dst : Operand} {ren : Nat → Nat} :
    ∀ (ls : List Leaf) (srcs : List LeafSrc) (body : List HStmt) (gs lds : List Nat)
      (rest : List HStmt), copyWin T dst ren ls srcs body = some (gs, lds, rest) →
      ∀ s ∈ rest, s ∈ body
  | [], srcs, body, gs, lds, rest, h => by
    obtain ⟨-, -, -, rfl⟩ := copyWin_nil_inv h
    exact fun s hs => hs
  | l :: ls, [], body, gs, lds, rest, h => by simp [copyWin] at h
  | l :: ls, .op o :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g, gs', body₂, rfl, -, hw⟩ := copyWin_op_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix ls srcs body₂ gs' lds rest hw s hs)
  | l :: ls, .slot sl sT k leaf :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g₁, g₂, ld, gs', lds', body₂, rfl, -, -, hw⟩ := copyWin_slot_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix ls srcs body₂ gs' lds' rest hw s hs)

section body

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

theorem body_sim (G : Spec c.structs f f' m geps lds)
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injW c I) C' C) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) :
    ∀ (rest : List HStmt) (k : Nat), blk.body.drop k = rest →
    ∀ (body' : List HStmt) (r : Found), bodyOk c.structs f.decls (aggDefs f) m rest body' = .ok r →
    (∀ g ∈ r.geps, g ∈ geps) → (∀ x ∈ r.lds, x ∈ lds) →
    (∀ s' ∈ body', ∀ d ∈ s'.dsts, d.1 ∈ f'.ids) →
    ∀ (w : InjW) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
    Inv c f m w b k e' e st' st → ExecBodyO (HLang c I) C' e' body' st' o' →
    ∃ b₀, ExecBodyO (HLang c I) C e rest st b₀ ∧
      ((∃ x, b₀ = .halt x ∧ (HLang c I).Excuse x) ∨
        BodyOut (c := c) f m b (k + rest.length) w o' b₀)
  | [], k, hk, body', r, hbo, hgs, hls, hsub, w, e', e, st', st, o', hinv, h => by
    obtain ⟨rfl, -⟩ := bodyOk_nil hbo
    obtain rfl := S11a.execBody_nil h
    exact ⟨.cont e st, .nil, .inr ⟨w, InjW.le_refl w, hinv⟩⟩
  | s :: rest, k, hk, body', r, hbo, hgs, hls, hsub, w, e', e, st', st, o', hinv, h => by
    obtain ⟨hs, hk'⟩ := drop_cons_get hk
    cases hcl : classify s with
    | make a T args =>
      obtain rfl := classify_make hcl
      obtain ⟨srcs, hlk, hsrc, hcase⟩ := bodyOk_make hbo hcl
      rcases hcase with ⟨hso, hbo'⟩ | ⟨sl, ls, gs, lds', body'', r', hso, hsl, hlay, hw, hbo', rfl⟩
      · exact assemble (make_virt G hb hs hlk hsrc hso hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb rest (k + 1) hk' body' r hbo' hgs hls hsub w₁ e₁' e₁ st₁' st₁ o'
              hinv₁ hr
      · exact assemble
          (make_slot G hb hs hlk hsrc hso hsl hlay hw
            (fun g hg => hgs g (List.mem_append_left _ hg))
            (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb rest (k + 1) hk' body'' r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ hg))
              (fun x hx => hls x (List.mem_append_right _ hx))
              (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | extract v τ a j =>
      obtain rfl := classify_extract hcl
      by_cases hτ : Ty.value τ = true
      · obtain ⟨d, sl, ls, off, g, l, rest', hlk, hso, hlay, hfo, hfj, hleaf, hsl, hren, hbody,
          r', hbo', rfl⟩ := bodyOk_extract_scalar hbo hcl hτ
        exact assemble
          (extract_scalar G hb hs hlk hso hlay hfo hfj hleaf hsl hren hbody
            (hgs g (List.mem_cons_self ..)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb rest (k + 1) hk' rest' r' hbo'
              (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
              (fun x hx => hls x hx)
              (fun s' hs' => hsub s' (by rw [hbody]; exact List.mem_append_right _ hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
      · have hτ' : Ty.value τ = false := by simpa using hτ
        obtain ⟨d, sl, dsl, ls, srcs, gs, lds', body'', r', hlk, hso, hlkv, hsov, hsl, hsl', hext,
          hw, hbo', rfl⟩ := bodyOk_extract_agg hbo hcl hτ'
        exact assemble
          (extract_agg G hb hs hτ' hlk hso hlkv hsov hsl hsl' hext hw
            (fun g hg => hgs g (List.mem_append_left _ hg))
            (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb rest (k + 1) hk' body'' r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ hg))
              (fun x hx => hls x (List.mem_append_right _ hx))
              (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | store dst a T =>
      obtain ⟨rfl, hvT⟩ := classify_store hcl
      obtain ⟨d, ls, srcs, gs, lds', body'', r', hlk, hdT, hvd, hlay, hsrc, hw, hbo',
        rfl⟩ := bodyOk_store hbo hcl
      exact assemble
        (store_step G hb hs hvT hlk hdT hvd hlay hsrc hw
          (fun g hg => hgs g (List.mem_append_left _ hg))
          (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hC hb rest (k + 1) hk' body'' r' hbo'
            (fun g hg => hgs g (List.mem_append_right _ hg))
            (fun x hx => hls x (List.mem_append_right _ hx))
            (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | plain =>
      obtain ⟨s', rest', rfl, hpl, hbo'⟩ := bodyOk_plain hbo hcl
      obtain ⟨rfl, -, -⟩ := plainOk_spec hpl
      exact assemble
        (plain_step G hC hb hs
          (fun d hd => hsub _ (List.mem_cons_self ..) d (by simpa [HStmt.mapOps] using hd))
          hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hC hb rest (k + 1) hk' rest' r hbo' hgs hls
            (fun s'' hs'' => hsub s'' (List.mem_cons_of_mem _ hs''))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr

end body

end Fe.Sonatina.Stage3.Place.MemLeg2
