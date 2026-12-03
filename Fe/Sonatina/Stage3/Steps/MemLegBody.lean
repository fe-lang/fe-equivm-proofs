import Fe.Sonatina.Stage3.Steps.MemLegCopy

/-!
# The statements of a block (`s3/memleg2a`)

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

/-- What follows a window is a part of the statements. -/
theorem copyWin_suffix {T : Ty} {dst : Operand} {ren : Nat → Nat} :
    ∀ (ls : List Leaf) (srcs : List LeafSrc) (body : List HStmt) (gs lds : List Nat)
      (rest : List HStmt), copyWin T dst ren ls srcs body = some (gs, lds, rest) →
      ∀ s ∈ rest, s ∈ body
  | [], srcs, body, gs, lds, rest, h => by
    obtain ⟨-, -, -, rfl⟩ := copyWin_nil_inv h
    exact fun s hs => hs
  | l :: ls, [], body, gs, lds, rest, h => by simp [copyWin, copyWinZ] at h
  | l :: ls, .op o :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g, gs', body₂, rfl, -, hw⟩ := copyWin_op_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix ls srcs body₂ gs' lds rest hw s hs)
  | l :: ls, .snap sn :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g, gs', body₂, rfl, -, hw⟩ := copyWin_snap_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix ls srcs body₂ gs' lds rest hw s hs)
  | l :: ls, .slot sl sT k leaf :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g₁, g₂, ld, gs', lds', body₂, rfl, -, -, hw⟩ := copyWin_slot_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix ls srcs body₂ gs' lds' rest hw s hs)
  | l :: ls, .zeroHead n ty :: srcs, body, gs, lds, rest, h => by
    obtain ⟨g, gs', body₂, srcs', rfl, -, -, -, -, -, hw⟩ := copyWin_zero_inv h
    intro s hs
    exact List.mem_append_right _ (copyWin_suffix _ srcs' body₂ gs' lds rest hw s hs)
  | l :: ls, .zeroTail ty :: srcs, body, gs, lds, rest, h => by simp [copyWin, copyWinZ] at h
termination_by ls => ls.length

/-- What follows a window of loads is a part of the statements. -/
theorem loadWin_suffix {T : Ty} {base : Operand} {ls : List Leaf} :
    ∀ (pairs : List (Nat × Nat)) (body : List HStmt) (gs ids : List Nat) (rest : List HStmt),
      loadWin T base ls pairs body = some (gs, ids, rest) → ∀ s ∈ rest, s ∈ body
  | [], body, gs, ids, rest, h => by
    obtain ⟨-, -, rfl⟩ := loadWin_nil_inv h
    exact fun s hs => hs
  | (i, l) :: ps, body, gs, ids, rest, h => by
    obtain ⟨leaf, g, gs', ids', body₂, -, hbody, -, -, hw⟩ := loadWin_cons_inv h
    intro s hs
    rw [hbody]
    exact List.mem_append_right _ (loadWin_suffix ps body₂ gs' ids' rest hw s hs)

section body

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

theorem body_sim (G : Spec c.structs f f' m geps lds)
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injW c I) C' C) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {cp : List (Nat × Ty × Operand)}
    (hdomcp : ∀ cpi ∈ cp, ∀ x, cpi.2.2 = .var x → DomAt f.skel f.dom b blk.body.length x)
    (hnd : (cpSlots m cp).Nodup) :
    ∀ (rest : List HStmt) (k : Nat), blk.body.drop k = rest → k ≤ blk.body.length →
    ∀ (body' : List HStmt) (r : Found),
      bodyOk c.structs f.decls (aggDefs f) m cp rest body' = .ok r →
    (∀ g ∈ r.geps, g ∈ geps) → (∀ x ∈ r.lds, x ∈ lds) →
    (∀ s' ∈ body', ∀ d ∈ s'.dsts, d.1 ∈ f'.ids) →
    ∀ (w : InjW) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
    Inv c f m w b k e' e st' st → ExecBodyO (HLang c I) C' e' body' st' o' →
    ∃ b₀, ExecBodyO (HLang c I) C e rest st b₀ ∧
      ((∃ x, b₀ = .halt x ∧ (HLang c I).Excuse x) ∨
        BodyOut (c := c) f m cp b (k + rest.length) w o' b₀)
  | [], k, hk, hkl, body', r, hbo, hgs, hls, hsub, w, e', e, st', st, o', hinv, h => by
    have hk0 : k = blk.body.length := by
      have := List.length_drop (i := k) (l := blk.body)
      rw [hk] at this
      simp only [List.length_nil] at this
      omega
    subst hk0
    obtain ⟨e'', st'', rfl, hpost⟩ := copies_run G hb hinv hdomcp hnd cp [] [] body' r
      (by simp) (fun sl => by simp [cpSlots]) (bodyOk_nil hbo) hgs hls e' st' o'
      (PostCp.nil hinv.stw hinv.slots) h
    exact ⟨.cont e st, .nil, .inr ⟨w, e', st', InjW.le_refl w, hinv, hpost⟩⟩
  | s :: rest, k, hk, hkl, body', r, hbo, hgs, hls, hsub, w, e', e, st', st, o', hinv, h => by
    obtain ⟨hs, hk'⟩ := drop_cons_get hk
    have hkl' : k + 1 ≤ blk.body.length := (List.getElem?_eq_some_iff.mp hs).1
    cases hcl : classify s with
    | make a T args =>
      obtain rfl := classify_make hcl
      obtain ⟨srcs, hlk, hsrc, hcase⟩ := bodyOk_make hbo hcl
      rcases hcase with ⟨hso, hbo'⟩ | ⟨sl, ls, gs, lds', body'', r', hso, hsl, hlay, hw, hbo', rfl⟩
      · exact assemble (make_virt G hb hs hlk hsrc hso hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body' r hbo' hgs hls hsub w₁ e₁' e₁ st₁' st₁ o'
              hinv₁ hr
      · exact assemble
          (make_slot G hb hs hlk hsrc hso hsl hlay hw
            (fun g hg => hgs g (List.mem_append_left _ hg))
            (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body'' r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ hg))
              (fun x hx => hls x (List.mem_append_right _ hx))
              (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | extract v τ a j =>
      obtain rfl := classify_extract hcl
      by_cases hτ : Ty.value τ = true
      · rcases hpv : projView c.structs (aggDefs f) sizeFuel a with _ | ⟨rt, fl, cnt⟩
        · obtain ⟨d, sl, ls, off, g, l, rest', hlk, hso, hlay, hfo, hfj, hleaf, hsl, hren, hbody,
            r', hbo', rfl⟩ := bodyOk_extract_scalar hbo hcl hτ hpv
          exact assemble
            (extract_scalar G hb hs hlk hso hlay hfo hfj hleaf hsl hren hbody
              (hgs g (List.mem_cons_self ..)) hinv h)
            fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
              body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' rest' r' hbo'
                (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
                (fun x hx => hls x hx)
                (fun s' hs' => hsub s' (by rw [hbody]; exact List.mem_append_right _ hs'))
                w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
        · obtain ⟨d, ls, off, pairs, l, rT, ad, r', hlk, hfj, hlay, hfo, hleaf, hsn, -, hl, hview,
            hbo', rfl⟩ := bodyOk_extract_vscalar hbo hcl hτ hpv
          exact assemble
            (vscalar_step G hb hs hpv hlk hfj hlay hfo hleaf hsn hl hview hinv h)
            fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
              body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body' r' hbo' hgs hls hsub
                w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
      · have hτ' : Ty.value τ = false := by simpa using hτ
        rcases hpv : projView c.structs (aggDefs f) sizeFuel a with _ | ⟨rt, fl, cnt⟩
        · obtain ⟨d, sl, dsl, ls, srcs, gs, lds', body'', r', hlk, hso, hlkv, hsov, hsl, hsl', hext,
            hw, hbo', rfl⟩ := bodyOk_extract_agg hbo hcl hτ' hpv
          exact assemble
            (extract_agg G hb hs hτ' hlk hso hlkv hsov hsl hsl' hext hw
              (fun g hg => hgs g (List.mem_append_left _ hg))
              (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
            fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
              body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body'' r' hbo'
                (fun g hg => hgs g (List.mem_append_right _ hg))
                (fun x hx => hls x (List.mem_append_right _ hx))
                (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
                w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
        · obtain ⟨d, rt', fl', cnt', ls, hlk, hfj, hlkv, hpvv, hlayτ, hcase⟩ :=
            bodyOk_extract_vagg hbo hcl hτ' hpv
          rcases hcase with ⟨hsov, hbo'⟩ |
            ⟨sl, srcs, gs, lds', body'', r', hso, hsl, hsrcs, hw, hbo', rfl⟩
          · exact assemble
              (vagg_step G hb hs hτ' hlk hfj hlkv hsov (by simp [hpvv]) hinv h)
              fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
                body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body' r hbo' hgs hls hsub
                  w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
          · exact assemble
              (vagg_slot_step G hb hs hτ' hlk hfj hlkv hpvv hlayτ hso hsl hsrcs hw
                (fun g hg => hgs g (List.mem_append_left _ hg))
                (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
              fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
                body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body'' r' hbo'
                  (fun g hg => hgs g (List.mem_append_right _ hg))
                  (fun x hx => hls x (List.mem_append_right _ hx))
                  (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
                  w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | store dst a T =>
      obtain ⟨rfl, hvT⟩ := classify_store hcl
      obtain ⟨d, ls, snap, srcs, gs, lds', body'', r', hlk, hdT, hvd, hlay, hsrc, hw, hbo',
        rfl⟩ := bodyOk_store hbo hcl
      exact assemble
        (store_step G hb hs hvT hlk hdT hvd hlay hsrc hw
          (fun g hg => hgs g (List.mem_append_left _ hg))
          (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body'' r' hbo'
            (fun g hg => hgs g (List.mem_append_right _ hg))
            (fun x hx => hls x (List.mem_append_right _ hx))
            (fun s' hs' => hsub s' (copyWin_suffix ls srcs body' gs lds' body'' hw s' hs'))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | load rr T addr =>
      obtain ⟨rfl, hvT⟩ := classify_load hcl
      obtain ⟨ls, pairs, gs, ids, body'', hlk, hvd, hlay, hsn, hok, hw, hcase⟩ :=
        bodyOk_load hbo hcl
      rcases hcase with ⟨hso, r', hbo', rfl⟩ |
        ⟨sl, srcs, gs₂, lds₂, body₃, r', hso, hsl, hpr, hsrcs, hw₂, hbo', rfl⟩
      · exact assemble
          (load_step G hb hs hvT hlk hvd hso hlay hsn hok hw
            (fun g hg => hgs g (List.mem_append_left _ hg)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body'' r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ hg)) hls
              (fun s' hs' => hsub s' (loadWin_suffix pairs body' gs ids body'' hw s' hs'))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
      · exact assemble
          (load_slot_step G hb hs hvT hlk hvd hso hsl hlay hsn hok hw hsrcs hw₂
            (fun g hg => hgs g (List.mem_append_left _ hg))
            (fun g hg => hgs g (List.mem_append_right _ (List.mem_append_left _ hg)))
            (fun x hx => hls x (List.mem_append_left _ hx)) hinv h)
          fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
            body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' body₃ r' hbo'
              (fun g hg => hgs g (List.mem_append_right _ (List.mem_append_right _ hg)))
              (fun x hx => hls x (List.mem_append_right _ hx))
              (fun s' hs' => hsub s' (loadWin_suffix pairs body' gs ids body'' hw s'
                (copyWin_suffix ls srcs body'' gs₂ lds₂ body₃ hw₂ s' hs')))
              w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr
    | plain =>
      obtain ⟨s', rest', rfl, hpl, hbo'⟩ := bodyOk_plain hbo hcl
      obtain ⟨rfl, -, -⟩ := plainOk_spec hpl
      exact assemble
        (plain_step G hC hb hs
          (fun d hd => hsub _ (List.mem_cons_self ..) d (by simpa [HStmt.mapOps] using hd))
          hinv h)
        fun w₁ e₁' e₁ st₁' st₁ hinv₁ hr =>
          body_sim G hC hb hdomcp hnd rest (k + 1) hk' hkl' rest' r hbo' hgs hls
            (fun s'' hs'' => hsub s'' (List.mem_cons_of_mem _ hs''))
            w₁ e₁' e₁ st₁' st₁ o' hinv₁ hr

end body

end Fe.Sonatina.Stage3.Place.MemLeg
