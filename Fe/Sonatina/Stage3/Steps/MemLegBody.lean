import Fe.Sonatina.Stage3.Steps.MemLegStore

/-!
# The statements of a block (`s3/memleg`)

`body_sim`: the output's run of a block's statements, as `bodyOk` found them, is matched by the
input's run of its own, or the input halts with an excused outcome, or both halt alike.  By
induction on the input's statements: each statement is one of the cases of `StepOut`, and
`assemble` joins it with the rest.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem drop_cons_get {α : Type} {l : List α} {k : Nat} {s : α} {rest : List α}
    (h : l.drop k = s :: rest) : l[k]? = some s ∧ l.drop (k + 1) = rest := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun x => x[0]?) h
    simpa [List.getElem?_drop] using this
  · have h2 := congrArg (List.drop 1) h
    simpa using h2

section body

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps : List Nat}

theorem body_sim (G : Spec structs f f' m geps) (hc : c.structs = structs) (hNW : NoWrap)
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injW c I) C' C) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) :
    ∀ (rest : List HStmt) (k : Nat), blk.body.drop k = rest →
    ∀ (body' : List HStmt) (r : Found), bodyOk structs f.decls (aggTable f) m rest body' = .ok r →
    (∀ g ∈ r.geps, g ∈ geps) → (∀ s' ∈ body', ∀ d ∈ s'.dsts, d.1 ∈ f'.ids) →
    ∀ (w : InjW) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
    Inv c f m w b k e' e st' st → ExecBodyO (HLang c I) C' e' body' st' o' →
    ∃ b₀, ExecBodyO (HLang c I) C e rest st b₀ ∧
      ((∃ x, b₀ = .halt x ∧ (HLang c I).Excuse x) ∨
        BodyOut (c := c) f m b (k + rest.length) w o' b₀)
  | [], k, hk, body', r, hbo, hgs, hsub, w, e', e, st', st, o', hinv, h => by
    obtain ⟨rfl, -⟩ := bodyOk_nil hbo
    obtain rfl := S11a.execBody_nil h
    exact ⟨.cont e st, .nil, .inr ⟨w, InjW.le_refl w, hinv⟩⟩
  | s :: rest, k, hk, body', r, hbo, hgs, hsub, w, e', e, st', st, o', hinv, h => by
    obtain ⟨hs, hk'⟩ := drop_cons_get hk
    cases hcl : classify s with
    | make a T args =>
      obtain rfl := classify_make hcl
      obtain ⟨os, fs, hlk, hargs, hmk, hcase⟩ := bodyOk_make hbo hcl
      subst hargs
      rcases hcase with ⟨hso, hbo'⟩ | ⟨sl, gs, body'', r', hso, hsl, hw, hbo', rfl⟩
      · exact assemble (make_virt G hc hb hs hcl hlk rfl hmk hso hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hc hNW hC hb rest (k + 1) hk' body' r hbo' hgs hsub w₁ e₁' e₁ st₁' st₁ o'
              hinv₁ hr
      · obtain ⟨-, -, hbody'⟩ := storeWin_spec T (.var sl) 0 fs _ body' gs body'' hw
        exact assemble
          (make_slot G hc hb hs hlk hmk hso hsl hw (fun g hg => hgs g (List.mem_append_left _ hg))
            hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hc hNW hC hb rest (k + 1) hk' body'' r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ hg))
              (fun s' hs' => hsub s' (by rw [hbody']; exact List.mem_append_right _ hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | extract v τ a j =>
      obtain rfl := classify_extract hcl
      obtain ⟨T, os, fs, sl, g, l, rest', hlk, hso, hbody, hmk, hfj, hsl, hren, r', hbo',
        rfl⟩ := bodyOk_extract hbo hcl
      exact assemble
        (extract_step G hc hb hs hlk hso hbody hmk hfj hsl hren
          (hgs g (List.mem_cons_self ..)) hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hc hNW hC hb rest (k + 1) hk' rest' r' hbo'
            (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
            (fun s' hs' => hsub s' (by rw [hbody]; exact List.mem_append_right _ hs'))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | store dst a T =>
      obtain ⟨rfl, hvT⟩ := classify_store hcl
      obtain ⟨os, fs, gs, body'', r', hlk, hvd, hmk, hw, hbo', rfl⟩ := bodyOk_store hbo hcl
      obtain ⟨-, -, hbody'⟩ := storeWin_spec T _ 0 fs _ body' gs body'' hw
      exact assemble
        (store_step G hc hNW hb hs hvT hlk hvd hmk hw
          (fun g hg => hgs g (List.mem_append_left _ hg)) hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hc hNW hC hb rest (k + 1) hk' body'' r' hbo'
            (fun g hg => hgs g (List.mem_append_right _ hg))
            (fun s' hs' => hsub s' (by rw [hbody']; exact List.mem_append_right _ hs'))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | plain =>
      obtain ⟨s', rest', rfl, hpl, hbo'⟩ := bodyOk_plain hbo hcl
      obtain ⟨rfl, -, -⟩ := plainOk_spec hpl
      exact assemble
        (plain_step G hC hb hs
          (fun d hd => hsub _ (List.mem_cons_self ..) d (by simpa [HStmt.mapOps] using hd))
          hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hc hNW hC hb rest (k + 1) hk' rest' r hbo' hgs
            (fun s'' hs'' => hsub s'' (List.mem_cons_of_mem _ hs''))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr

end body

end Fe.Sonatina.Stage3.Place.MemLeg
