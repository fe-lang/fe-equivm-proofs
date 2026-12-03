import Fe.Sonatina.Stage3.Steps.ExpandAbiExec

/-!
# What an accepted pair of functions of the aggregate ABI expansion says (`s3/s5`)

`checkFuncE_spec`, `checkBlocks_find` and `checkBlock_spec` read the checker's `Except` do-blocks
back as facts: the input's and the output's functions are in strict SSA form, the entry window's
check, and for each block the output's block is the input's, with its phis renamed, its statements
checked by `checkBody` and its terminator renamed or, for a `return` of a function with a plan, the
leaves of its operands.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

-- the steps below unfold the checker's `Except` do-blocks with one simp set; each needs a part of it
set_option linter.unusedSimpArgs false

theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem checkFuncE_spec {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} {ren : List (Nat × Nat)} (h : checkFuncE structs sigMap f f' ren = .ok ()) :
    hPre f = true ∧ hPre f' = true ∧ f'.name = f.name ∧
      Steps.distinct (((Steps.defList f.skel).map (·.1)).map (S11a.renId ren)) = true ∧
      ∃ (e' : HBlock) (k₀ n : Nat), f'.blocks.head? = some e' ∧
        ((∃ (plan : SigPlan) (n₀ : Nat), sigMap.lookup f.name = some plan ∧
            f.params.map (·.2) = plan.inParams ∧ f.rets = plan.inRets ∧
            f'.params.map (·.2) = plan.outParams ∧ f'.rets = plan.outRets ∧
            checkParams (outOf structs ren f f') ren e'.body 0 f.params f'.params = .ok (k₀, n₀) ∧
            checkBlocks (outOf structs ren f f') f.decls ren sigMap (some plan) k₀ true f.blocks
              f'.blocks = .ok n) ∨
          (sigMap.lookup f.name = none ∧ f'.params = f.params ∧ f'.rets = f.rets ∧
            (∀ p ∈ f.params, (ren.lookup p.1).isNone = true) ∧ k₀ = 0 ∧
            checkBlocks (outOf structs ren f f') f.decls ren sigMap none 0 true f.blocks
              f'.blocks = .ok n)) := by
  unfold checkFuncE at h
  by_cases h1 : hPre f = true
  swap
  · simp [h1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind, except_ok_bind] at h
  by_cases h2 : hPre f' = true
  swap
  · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind, except_ok_bind] at h
  by_cases h3 : (f'.name == f.name) = true
  swap
  · simp [h1, h2, h3, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind, except_ok_bind] at h
  rcases hh : f'.blocks.head? with _ | e'
  · simp [h1, h2, h3, hh, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind, except_ok_bind] at h
  by_cases h4 : Steps.distinct (List.map (S11a.renId ren ∘ fun x => x.1) (Steps.defList f.skel)) = true
  swap
  · simp [h1, h2, h3, hh, h4, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
      except_ok_bind] at h
  have h4' : Steps.distinct (((Steps.defList f.skel).map (·.1)).map (S11a.renId ren)) = true := by
    simpa [List.map_map] using h4
  have h3' : f'.name = f.name := by simpa using h3
  rcases hl : sigMap.lookup f.name with _ | plan
  · simp only [hl] at h
    by_cases hs : (f'.params = f.params ∧ f'.rets = f.rets)
    swap
    · simp [h1, h2, h3, hh, h4, hs, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        except_error_bind, except_ok_bind] at h
    by_cases hpn : (f.params.all fun p => (ren.lookup p.1).isNone) = true
    swap
    · simp [h1, h2, h3, hh, h4, hs, hpn, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        except_error_bind, except_ok_bind] at h
    rcases hb : checkBlocks (outOf structs ren f f') f.decls ren sigMap none 0 true f.blocks f'.blocks
      with e | n
    · simp [h1, h2, h3, hh, h4, hs, hpn, hl, hb, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure, except_error_bind, except_ok_bind] at h
    exact ⟨h1, h2, h3', h4', e', 0, n, rfl, Or.inr ⟨rfl, hs.1, hs.2, List.all_eq_true.mp hpn, rfl, rfl⟩⟩
  · simp only [hl] at h
    by_cases hs : (((f.params.map (·.2) = plan.inParams ∧ f.rets = plan.inRets) ∧
        f'.params.map (·.2) = plan.outParams) ∧ f'.rets = plan.outRets)
    swap
    · simp [h1, h2, h3, hh, h4, hs, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        except_error_bind, except_ok_bind] at h
    rcases hp : checkParams (outOf structs ren f f') ren e'.body 0 f.params f'.params with e | ⟨k₀, n₀⟩
    · simp [h1, h2, h3, hh, h4, hs, hp, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        except_error_bind, except_ok_bind] at h
    rcases hb : checkBlocks (outOf structs ren f f') f.decls ren sigMap (some plan) k₀ true f.blocks
      f'.blocks with e | n
    · simp [h1, h2, h3, hh, h4, hs, hp, hl, hb, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
        except_error_bind, except_ok_bind] at h
    exact ⟨h1, h2, h3', h4', e', k₀, n, rfl, Or.inl ⟨plan, n₀, rfl, hs.1.1.1, hs.1.1.2, hs.1.2, hs.2, hp, hb⟩⟩

theorem checkBody_keep {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {blk : Nat} {body' : List HStmt} {k : Nat} {s : HStmt}
    {rest : List HStmt} {n : Nat} {r : Nat × Nat}
    (h : (match body'[k]? with
      | some s' =>
        if (decide (s' = s.mapOps (renOp (S11a.renId ren))) &&
            s.dsts.all fun d => (ren.lookup d.1).isNone) = true then
          checkBody X decls ren sigMap blk body' (k + 1) rest n
        else .error "a statement differs"
      | none => .error "the output lacks a statement") = .ok r) :
    ∃ s', body'[k]? = some s' ∧ s' = s.mapOps (renOp (S11a.renId ren)) ∧
      (∀ d ∈ s.dsts, (ren.lookup d.1).isNone = true) ∧
      checkBody X decls ren sigMap blk body' (k + 1) rest n = .ok r := by
  rcases hs : body'[k]? with _ | s'
  · rw [hs] at h; cases h
  rw [hs] at h
  simp only at h
  by_cases hc : (decide (s' = s.mapOps (renOp (S11a.renId ren))) &&
      s.dsts.all fun d => (ren.lookup d.1).isNone) = true
  swap
  · simp only [hc, ↓reduceIte] at h; cases h
  simp only [hc, ↓reduceIte] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨s', rfl, hc.1, hc.2, h⟩

theorem checkBody_cons {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {blk : Nat} {body' : List HStmt} {k : Nat} {s : HStmt}
    {rest : List HStmt} {n : Nat} {r : Nat × Nat}
    (h : checkBody X decls ren sigMap blk body' k (s :: rest) n = .ok r) :
    (∃ g args plan k' m, s.inst = .base (.call g args) ∧ sigMap.lookup g = some plan ∧
      matchCall X decls ren blk body' k s g args plan = .ok (k', m) ∧
      checkBody X decls ren sigMap blk body' k' rest (n + m) = .ok r) ∨
    (∃ s', body'[k]? = some s' ∧ s' = s.mapOps (renOp (S11a.renId ren)) ∧
      (∀ d ∈ s.dsts, (ren.lookup d.1).isNone = true) ∧
      (∀ g args plan, s.inst = .base (.call g args) → sigMap.lookup g = some plan → False) ∧
      checkBody X decls ren sigMap blk body' (k + 1) rest n = .ok r) := by
  unfold checkBody at h
  split at h
  · rename_i g args hI
    split at h
    · rename_i plan hl
      rcases hm : matchCall X decls ren blk body' k s g args plan with e | ⟨k', m⟩
      · simp [hm, except_error_bind] at h
      · simp only [hm, except_ok_bind] at h
        exact .inl ⟨g, args, plan, k', m, hI, hl, hm, h⟩
    · rename_i hl
      obtain ⟨s', h1, h2, h3, h4⟩ := checkBody_keep h
      have hno : ∀ g' args' plan', s.inst = .base (.call g' args') → sigMap.lookup g' = some plan' →
          False := by
        intro g' args' plan' hI' hl'
        rw [hI] at hI'
        cases hI'
        rw [hl] at hl'
        cases hl'
      exact .inr ⟨s', h1, h2, h3, hno, h4⟩
  · rename_i hnc
    obtain ⟨s', h1, h2, h3, h4⟩ := checkBody_keep h
    exact .inr ⟨s', h1, h2, h3, fun g' args' plan' hI' => (hnc g' args' hI').elim, h4⟩

theorem checkBlock_spec {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {b b' : HBlock} {k₀ n : Nat}
    (h : checkBlock X decls ren sigMap plan? b b' k₀ = .ok n) :
    b.id = b'.id ∧ b'.phis = b.phis.map (mapPhi (renOp (S11a.renId ren))) ∧
      (∀ φ ∈ b.phis, (ren.lookup φ.dst).isNone = true) ∧
      ∃ k n₁, checkBody X decls ren sigMap b.id b'.body k₀ b.body 0 = .ok (k, n₁) ∧
        ((∃ plan args k' ops, plan? = some plan ∧ b.term = .base (.ret args) ∧
            expandOps X decls ren b.id b'.body args plan.inRets (k, []) = .ok (k', ops) ∧
            k' = b'.body.length ∧ b'.term = .base (.ret ops)) ∨
          ((∀ plan args, plan? = some plan → b.term = .base (.ret args) → False) ∧
            k = b'.body.length ∧ b'.term = b.term.mapOps (renOp (S11a.renId ren)))) := by
  unfold checkBlock at h
  by_cases h1 : (b.id == b'.id) = true
  swap
  · simp [h1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
      except_ok_bind] at h
  by_cases h2 : (b'.phis == b.phis.map (mapPhi (renOp (S11a.renId ren))) &&
      b.phis.all fun φ => (ren.lookup φ.dst).isNone) = true
  swap
  · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
      except_ok_bind] at h
  simp only [h1, h2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
    except_ok_bind, ↓reduceIte] at h
  rcases hb : checkBody X decls ren sigMap b.id b'.body k₀ b.body 0 with e | ⟨k, n₁⟩
  · simp [hb, except_error_bind] at h
  simp only [hb, except_ok_bind] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1 h2
  refine ⟨h1, h2.1, h2.2, k, n₁, rfl, ?_⟩
  split at h
  · rename_i _ _ plan args hbt
    rcases he : expandOps X decls ren b.id b'.body args plan.inRets (k, []) with e | ⟨k', ops⟩
    · simp [he, except_error_bind] at h
    simp only [he, except_ok_bind] at h
    by_cases h3 : (k' == b'.body.length && decide (b'.term = .base (.ret ops))) = true
    swap
    · simp [h3, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
        except_ok_bind] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    exact .inl ⟨plan, args, k', ops, rfl, hbt, he, h3.1, h3.2⟩
  · rename_i hnr
    by_cases h3 : (k == b'.body.length &&
        decide (b'.term = b.term.mapOps (renOp (S11a.renId ren)))) = true
    swap
    · simp [h3, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
        except_ok_bind] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
    exact .inr ⟨fun plan args hp ht => hnr plan args hp ht, h3.1, h3.2⟩

theorem checkBlocks_head {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {k₀ n : Nat} {b b' : HBlock}
    {bs bs' : List HBlock}
    (h : checkBlocks X decls ren sigMap plan? k₀ true (b :: bs) (b' :: bs') = .ok n) :
    (∃ n₁, checkBlock X decls ren sigMap plan? b b' k₀ = .ok n₁) ∧
      ∃ m, checkBlocks X decls ren sigMap plan? k₀ false bs bs' = .ok m := by
  unfold checkBlocks at h
  rcases h1 : checkBlock X decls ren sigMap plan? b b' k₀ with e | n₁
  · simp [h1, except_error_bind] at h
  simp only [h1, except_ok_bind, ↓reduceIte] at h
  rcases h2 : checkBlocks X decls ren sigMap plan? k₀ false bs bs' with e | m
  · simp [h2, except_error_bind] at h
  exact ⟨⟨n₁, rfl⟩, m, rfl⟩

theorem checkBlock_id {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {b b' : HBlock} {k₀ n : Nat}
    (h : checkBlock X decls ren sigMap plan? b b' k₀ = .ok n) : b.id = b'.id :=
  (checkBlock_spec h).1

theorem checkBlocks_rest {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)}
    {sigMap : List (String × SigPlan)} {plan? : Option SigPlan} {k₀ : Nat} :
    ∀ {bs bs' : List HBlock} {m : Nat},
      checkBlocks X decls ren sigMap plan? k₀ false bs bs' = .ok m →
      ∀ {id : Nat} {ob : HBlock}, bs'.find? (·.id == id) = some ob →
        ∃ bb n₁, bs.find? (·.id == id) = some bb ∧
          checkBlock X decls ren sigMap plan? bb ob 0 = .ok n₁
  | [], [], m, h, id, ob, hf => by simp at hf
  | [], _ :: _, m, h, id, ob, hf => by simp [checkBlocks] at h
  | _ :: _, [], m, h, id, ob, hf => by simp [checkBlocks] at h
  | b :: bs, b' :: bs', m, h, id, ob, hf => by
    unfold checkBlocks at h
    rcases h1' : checkBlock X decls ren sigMap plan? b b' 0 with e | n₁
    · simp [h1', except_error_bind] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h1'] at h
    simp only [except_ok_bind] at h
    rcases h2 : checkBlocks X decls ren sigMap plan? k₀ false bs bs' with e | m'
    · simp [h2, except_error_bind] at h
    have hid := checkBlock_id h1'
    simp only [List.find?_cons] at hf ⊢
    cases hb : (b'.id == id)
    · rw [hb] at hf
      have hb2 : (b.id == id) = false := by rw [hid]; exact hb
      rw [hb2]
      exact checkBlocks_rest h2 hf
    · rw [hb] at hf
      cases hf
      have hb2 : (b.id == id) = true := by rw [hid]; exact hb
      rw [hb2]
      exact ⟨b, n₁, rfl, h1'⟩

theorem matchCall_spec {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)} {blk : Nat}
    {body' : List HStmt} {k : Nat} {s : HStmt} {g : String} {args : List Operand} {plan : SigPlan}
    {k₂ m : Nat} (h : matchCall X decls ren blk body' k s g args plan = .ok (k₂, m)) :
    s.dsts.map (·.2) = plan.inRets ∧ ∃ (k₁ : Nat) (newArgs : List Operand) (dsts' : List (Nat × Ty)),
      expandOps X decls ren blk body' args plan.inParams (k, []) = .ok (k₁, newArgs) ∧
      body'[k₁]? = some ⟨dsts', .base (.call g newArgs)⟩ ∧ dsts'.map (·.2) = plan.outRets ∧
      resultWin X ren body' (k₁ + 1) s.dsts dsts' = .ok (k₂, m) := by
  unfold matchCall at h
  by_cases h1 : (s.dsts.map (·.2) == plan.inRets) = true
  swap
  · simp [h1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
      except_ok_bind] at h
  simp only [h1, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
    except_ok_bind, ↓reduceIte] at h
  rcases he : expandOps X decls ren blk body' args plan.inParams (k, []) with e | ⟨k₁, newArgs⟩
  · simp [he, except_error_bind] at h
  rw [he] at h
  simp only [except_ok_bind] at h
  rcases hs : body'[k₁]? with _ | ⟨dsts', i⟩
  · rw [hs] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
  rw [hs] at h
  cases i with
  | base i =>
    cases i with
    | call g' newArgs' =>
      simp only at h
      by_cases h2 : (g' == g && newArgs' == newArgs) = true
      swap
      · simp [h2, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
          except_ok_bind] at h
      simp only [h2, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      by_cases h3 : (dsts'.map (·.2) == plan.outRets) = true
      swap
      · simp [h3, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
          except_ok_bind] at h
      simp only [h3, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, except_error_bind,
        except_ok_bind, ↓reduceIte] at h
      simp only [beq_iff_eq] at h1 h3
      exact ⟨h1, k₁, newArgs', dsts', rfl, hs, h3, h⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

theorem expandOps_opFits {X : Out} {decls : List (Nat × Ty)} {ren : List (Nat × Nat)} {blk : Nat}
    {body' : List HStmt} :
    ∀ {os : List Operand} {Ts : List Ty} {k : Nat} {acc : List Operand} {r : Nat × List Operand},
      expandOps X decls ren blk body' os Ts (k, acc) = .ok r →
      List.Forall₂ (fun o T => opFits X.structs decls T o = true) os Ts
  | [], [], k, acc, r, h => .nil
  | [], _ :: _, k, acc, r, h => by simp [expandOps] at h
  | _ :: _, [], k, acc, r, h => by simp [expandOps] at h
  | o :: os, T :: Ts, k, acc, r, h => by
    simp only [expandOps] at h
    by_cases hop : (!opFits X.structs decls T o) = true
    · simp only [hop, ↓reduceIte] at h; cases h
    simp only [hop, ↓reduceIte] at h
    refine .cons (by simpa using hop) ?_
    by_cases hval : Ty.value T = true
    · simp only [hval, ↓reduceIte] at h
      exact expandOps_opFits h
    · simp only [hval, ↓reduceIte] at h
      cases o with
      | imm bits n => simp at h
      | var x =>
        cases hls : expandTy X.structs T with
        | none => simp [hls] at h
        | some ls =>
          simp only [hls] at h
          rcases hl : leafOps X blk body' (.var (S11a.renId ren x)) T ls k with _ | ⟨k', ops'⟩
          · rw [hl] at h; cases h
          rw [hl] at h
          exact expandOps_opFits h

theorem resultWin_dsts {X : Out} {ren : List (Nat × Nat)} {body' : List HStmt} :
    ∀ (ds dsts' : List (Nat × Ty)) (k : Nat) (r : Nat × Nat),
      resultWin X ren body' k ds dsts' = .ok r →
      ∀ p ∈ dsts', p.1 ∈ ds.map (fun q => S11a.renId ren q.1) ∨ (X.imgs.find? p.1).isNone = true
  | [], dsts', k, r, h, p, hp => by
    cases dsts' with
    | nil => simp at hp
    | cons q qs => simp [resultWin] at h
  | (d, T) :: ds, dsts', k, r, h, p, hp => by
    by_cases hval : Ty.value T = true
    · cases dsts' with
      | nil => simp [resultWin, hval] at h
      | cons q qs =>
        obtain ⟨d', T'⟩ := q
        simp only [resultWin, hval, ↓reduceIte] at h
        by_cases hc : (T' == T && ren.lookup d == some d') = true
        · simp only [hc, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hr : resultWin X ren body' k ds qs with e | ⟨k', n'⟩
          · simp [hr, except_error_bind] at h
          rcases List.mem_cons.mp hp with rfl | hp
          · exact .inl (List.mem_cons.mpr (.inl (by
              simp [S11a.renId_some (by simpa using hc.2)])))
          · rcases resultWin_dsts ds qs k _ hr p hp with h1 | h1
            · exact .inl (List.mem_cons_of_mem _ h1)
            · exact .inr h1
        · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [resultWin, hval, ↓reduceIte] at h
      cases hls : expandTy X.structs T with
      | none => simp [hls] at h
      | some ls =>
        simp only [hls] at h
        by_cases hc : (((dsts'.take ls.length).length == ls.length &&
              (dsts'.take ls.length).map (·.2) == ls.map (·.ty) &&
              (dsts'.take ls.length).all fun p => (X.imgs.find? p.1).isNone) = true)
        swap
        · simp only [hc, ↓reduceIte] at h; cases h
        simp only [hc, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        rcases hrb : matchRebuild X.structs X.imgs body' sizeFuel T
            (k, (dsts'.take ls.length).map (·.1)) with _ | ⟨k', _ | ⟨i, is⟩, root⟩
        · rw [hrb] at h; cases h
        swap
        · rw [hrb] at h; cases h
        rw [hrb] at h
        by_cases hl : (List.lookup d ren == some root) = true
        swap
        · simp only [hl, ↓reduceIte] at h; cases h
        simp only [hl, ↓reduceIte] at h
        rcases hr : resultWin X ren body' k' ds (dsts'.drop ls.length) with e | ⟨k'', n'⟩
        · simp [hr] at h
        have hpp : p ∈ dsts'.take ls.length ∨ p ∈ dsts'.drop ls.length := by
          rw [← List.mem_append, List.take_append_drop]; exact hp
        rcases hpp with hp1 | hp1
        · exact .inr (by simpa using hc.2 p hp1)
        · rcases resultWin_dsts ds _ k' _ hr p hp1 with h1 | h1
          · exact .inl (List.mem_cons_of_mem _ h1)
          · exact .inr h1

end Fe.Sonatina.Stage3.Place.ExpandAbi
