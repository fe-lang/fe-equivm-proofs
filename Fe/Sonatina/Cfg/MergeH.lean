import Fe.Sonatina.Cfg.MergeSim

/-!
# Merging and removing blocks at H (`s3/merge`)

The laws of `Cfg/MergeRun.lean` and `ESLaws` at the relation `Rel.eqSub` hold in H's semantics
(`HLang c I`): `H.bindVals` inserts each value at its destination and succeeds when the numbers agree
and each value fits its type.  `checkMergeH` is the generic check at H's syntax, `mergeH_funcSim` its
`FuncSim` at `Rel.eqSub`, in every context.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## `bindVals` -/

section bind

/-- One step of `bindVals`'s fold. -/
private def bstep (env : H.HEnv) (x : (Nat × Ty) × H.Val) : H.HEnv := env.insert x.1.1 x.2

private theorem foldl_ne (k : Nat) : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : H.HEnv),
    k ∉ ds.map (·.1) → ((ds.zip vs).foldl bstep e)[k]? = e[k]?
  | [], vs, e, _ => by simp
  | d :: ds, [], e, _ => by simp
  | d :: ds, v :: vs, e, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_ne k ds vs _ h.2, bstep, insert_get]
    simp [Ne.symm h.1]

private theorem foldl_get : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : H.HEnv),
    (ds.map (·.1)).Nodup → ∀ {j : Nat} {d : Nat × Ty} {v : H.Val}, ds[j]? = some d → vs[j]? = some v →
      ((ds.zip vs).foldl bstep e)[d.1]? = some v
  | [], vs, e, _, j, d, v, hd, _ => by simp at hd
  | d₀ :: ds, [], e, _, j, d, v, _, hv => by simp at hv
  | d₀ :: ds, v₀ :: vs, e, hnd, 0, d, v, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv
    subst hd hv
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_ne _ ds vs _ hnd.1, bstep, insert_get]
    simp
  | d₀ :: ds, v₀ :: vs, e, hnd, j + 1, d, v, hd, hv => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hd hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_get ds vs _ hnd.2 hd hv

private theorem bindVals_iff (structs : List (String × List Ty)) (e : H.HEnv)
    (ds : List (Nat × Ty)) (vs : List H.Val) :
    (∃ e₁, H.bindVals structs e ds vs = some e₁) ↔
      (ds.length = vs.length ∧ List.Forall₂ (fun d v => v.fitsIn structs d.2) ds vs) := by
  have key : ∀ (ds : List (Nat × Ty)) (vs : List H.Val), ds.length = vs.length →
      ((ds.zip vs).all (fun x => x.2.fitsIn structs x.1.2) = true ↔
        List.Forall₂ (fun d v => v.fitsIn structs d.2) ds vs) := by
    intro ds
    induction ds with
    | nil => intro vs h; cases vs <;> simp at h ⊢
    | cons d ds ih =>
      intro vs h
      cases vs with
      | nil => simp at h
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
        rw [ih vs h]
        constructor
        · rintro ⟨h1, h2⟩; exact .cons (by simpa using h1) h2
        · intro hF; cases hF with
          | cons h1 h2 => exact ⟨by simpa using h1, h2⟩
  unfold H.bindVals
  constructor
  · rintro ⟨e₁, h⟩
    by_cases hc : (ds.length == vs.length && (ds.zip vs).all fun x => x.2.fitsIn structs x.1.2) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1, (key ds vs hc.1).1 hc.2⟩
    · have hc' := Bool.eq_false_iff.2 hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · rintro ⟨hl, hF⟩
    have hc : (ds.length == vs.length && (ds.zip vs).all fun x => x.2.fitsIn structs x.1.2) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hl, (key ds vs hl).2 hF⟩
    simp only [hc, ↓reduceIte]
    exact ⟨_, rfl⟩

end bind

/-! ## The laws -/

theorem mergeLangH (c : H.Ctx) (I : ExecutionEnv) : MergeLang (HLang c I) where
  toTunLang := tunLangH c I
  evalOp_var _ _ := rfl
  evalOp_imm _ _ _ _ := rfl
  bindV_ne {e ds vs e₁} h k hk := by
    change H.bindVals c.structs e ds vs = some e₁ at h
    unfold H.bindVals at h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact foldl_ne k ds vs e hk
    · cases h
  bindV_get {e ds vs e₁} h hnd j d v hd hv := by
    change H.bindVals c.structs e ds vs = some e₁ at h
    unfold H.bindVals at h
    split at h
    · cases h
      exact foldl_get ds vs e hnd hd hv
    · cases h
  fits := ⟨fun ty v => v.fitsIn c.structs ty, fun e ds vs => bindVals_iff c.structs e ds vs⟩

theorem esLawsHSub (c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (f : H.HFunc) :
    ESLaws (HLang c I) (Rel.eqSub _) C f fun _ => True where
  fund := fundH c I
  term := by
    intro P ρ e e₁ e₂ e₂' prev id st st₂ st₂' b t' r' _ _ _ _ hrel he hs ht'
    have hs' : st₂' = st₂ := hs
    subst st₂'
    change hTRes st₂ (H.stepTerm I e₂' st₂ t') = some r' at ht'
    have ht2 : hTRes st₂ (H.stepTerm I e₂ st₂ t') = some r' := hterm_mono (Rel.eqSub_env he) ht'
    have key := H.stepTerm_rel hrel I e₂ st₂
    rcases hx : H.stepTerm I e₂ st₂ t' with d' | vs | o | why | _ <;> rw [hx] at key ht2 <;>
      simp only [hTRes, reduceCtorEq, Option.some.injEq] at ht2 <;> subst ht2 <;>
      rcases hy : H.stepTerm I e₂ st₂ (hSyn.term b) with d | vs₂ | o₂ | why | _ <;>
      rw [hy] at key <;>
      simp only [H.TRes.Rel, reduceCtorEq, H.TRes.ret.injEq, H.TRes.halt.injEq] at key
    · exact ⟨.goto _ st₂, by change hTRes st₂ (H.stepTerm I e₂ st₂ (hSyn.term b)) = _; rw [hy]; rfl,
        key, (), trivial, rfl⟩
    · subst key
      exact ⟨.ret _ st₂, by change hTRes st₂ (H.stepTerm I e₂ st₂ (hSyn.term b)) = _; rw [hy]; rfl,
        (), trivial, Rel.forall₂_eq _, rfl⟩
    · subst key
      exact ⟨.halt _, by change hTRes st₂ (H.stepTerm I e₂ st₂ (hSyn.term b)) = _; rw [hy]; rfl, rfl⟩
  inv _ _ := trivial

/-! ## The check at H -/

/-- H's merging and removal of blocks: the generic check at H's syntax. -/
def checkMergeH (f f' : H.HFunc) : Bool := checkMerge hSyn f f'

/-- An accepted merging and removal of blocks at H is a `FuncSim` at equality, the output's
    environment binding less, in every context. -/
theorem mergeH_funcSim {f f' : H.HFunc} (hc : checkMergeH f f' = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub _) f' f :=
  merge_funcSim hc (mergeLangH c I) (fundH c I) fun C => esLawsHSub c I C f

end Fe.Sonatina.Cfg
