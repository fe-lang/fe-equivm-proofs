import Fe.Sonatina.Stage3.Steps.ObjByvalBody

/-!
# What the by-value checker's acceptance says (`s3/s4b`)

`whyFn_good` reads the facts of an accepted pair off the checker (`FnFacts`: the hints' aliases, the new ids,
the removed ids); `win_cases`, `block_spec` and `blocks_spec` read the windows, blocks and terminators the
walk compared; `whySec_spec` and `whyPair_spec` split a section into its pairs.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The ids the pass removes: the aliases' inputs, the by-value parameters and the results nobody uses. -/
def goneOf (cx : Cx) (us : List Nat) : List Nat := cx.ren.map (·.1) ++ cx.byvals.map (·.1) ++ us

/-- The ids the pass adds: the hidden outputs, the by-value parameters' blocks and the windows' ids. -/
def extraOf (cx : Cx) (zs : List Nat) : List Nat := cx.hid ++ cx.byvals.map (·.2.1) ++ zs

/-- No call is made before the point `k` of block `b`: the statements of the entry block before it, or, when `b` is
    entered from the entry block alone, the entry block's and `b`'s before it. -/
def NoCallBefore (f : HFunc) (b k : Nat) : Prop :=
  ∃ e, f.blocks.head? = some e ∧
    ((b = e.id ∧ ∀ s ∈ e.body.take k, isCallStmt s = false) ∨
     (b ≠ e.id ∧ (∀ s ∈ e.body, isCallStmt s = false) ∧ predsOf f b = [e.id] ∧
       ∃ blk, f.block? b = some blk ∧ ∀ s ∈ blk.body.take k, isCallStmt s = false))

theorem siteOk_nocall {f : HFunc} {b ia : Nat} (h : siteOk f b ia = true) : NoCallBefore f b ia := by
  unfold siteOk at h
  split at h
  · rename_i e blk he hb
    refine ⟨e, he, ?_⟩
    split at h
    · rename_i hbe
      refine Or.inl ⟨by simpa using hbe, fun s hs => ?_⟩
      have hid : b = e.id := by simpa using hbe
      have hblk : blk = e := by
        have h1 : f.block? e.id = some e := by
          cases hh : f.blocks with
          | nil => simp [hh] at he
          | cons x xs =>
            simp only [hh, List.head?_cons, Option.some.injEq] at he
            subst he
            simp [HFunc.block?, hh]
        rw [hid] at hb
        rw [h1] at hb
        exact (Option.some.inj hb).symm
      subst hblk
      simpa using (List.any_eq_false.mp (by simpa using h)) s hs
    · rename_i hbe
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨hpr, he1⟩, hb1⟩ := h
      refine Or.inr ⟨by simpa using hbe, fun s hs => by simpa using (List.any_eq_false.mp he1) s hs, hpr,
        blk, hb, fun s hs => by simpa using (List.any_eq_false.mp hb1) s hs⟩
  · cases h

theorem rfoldOk_facts {f : HFunc} {outs : List Ty} {hid : List Nat} {R : RFold} (h : rfoldOk f outs hid R = true) :
    (∃ i : Nat, hid[i]? = some R.h ∧ outs[i]? = some R.T) ∧
    (∃ blk, f.block? R.b = some blk ∧ blk.body[R.ia]? = some (allocStmt R.r R.T)) ∧ NoCallBefore f R.b R.ia := by
  unfold rfoldOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, siteOk_nocall h3⟩
  · obtain ⟨⟨h', T'⟩, hm, hq⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    exact ⟨i, hi.1, hi.2⟩
  · cases hb : f.block? R.b with
    | none => rw [hb] at h2; cases h2
    | some blk =>
      rw [hb] at h2
      exact ⟨blk, rfl, of_decide_eq_true h2⟩

/-- What the checker says of a return fold: its root is the hidden output's alias, the hidden output is one of the
    plan's with the root's type, the root is allocated at its site, and no call is made before the site. -/
structure RFoldFacts (f : HFunc) (cx : Cx) (R : RFold) : Prop where
  ren : (R.r, R.h) ∈ cx.ren
  typed : ∃ (p : SigPlan) (i : Nat), cx.plan? = some p ∧ cx.hid[i]? = some R.h ∧ p.outTys[i]? = some R.T
  site : ∃ blk, f.block? R.b = some blk ∧ blk.body[R.ia]? = some (allocStmt R.r R.T)
  nocall : NoCallBefore f R.b R.ia

/-- What the checker says of an entry fold of the entry block `e`: the allocation of its root at `ia` and the
    store of its parameter at `is`, no call before the store and no use of the root before it; the
    parameter is a by-value one and the root an alias of its block. -/
structure FoldFacts (f : HFunc) (cx : Cx) (F : Fold) : Prop where
  lt : F.ia < F.is
  alloc : ∀ e, f.blocks.head? = some e → e.body[F.ia]? = some (allocStmt F.r F.T)
  store : ∀ e, f.blocks.head? = some e → e.body[F.is]? = some (storeStmt F.r F.T (.var F.p))
  nocall : ∀ e, f.blocks.head? = some e → ∀ s ∈ e.body.take F.is, isCallStmt s = false
  unused : ∀ e, f.blocks.head? = some e → ∀ s ∈ e.body.take F.is, ∀ o ∈ s.inst.ops, F.r ∉ o.ids
  byval : (F.p, F.q, F.T) ∈ cx.byvals
  ren : (F.r, F.q) ∈ cx.ren

/-- What the checker's acceptance of a pair says. -/
structure FnFacts (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc)
    (cx : Cx) (a : Nat) (zs us : List Nat) : Prop where
  name : f'.name = f.name
  hP : hPre f = true
  hdr : match sigMap.lookup f.name with
    | none => f'.params = f.params ∧ f'.rets = f.rets ∧ cx.hid = [] ∧ cx.byvals = []
    | some plan => f'.rets = plan.outRetTys ∧ paramsOk plan f.params f'.params = .ok (cx.hid, cx.byvals)
  cxdef : cx = ⟨structs, sigMap, infer sigMap cx.byvals cx.hid f f', (infer sigMap cx.byvals cx.hid f f').ren,
    opIds f, sigMap.lookup f.name, cx.entry, cx.hid, cx.byvals⟩
  blocks : cx.blocks true f.blocks f'.blocks = .ok (a, zs, us)
  byvals : byvalsOk f cx.hints cx.byvals = true
  paramsNd : (f'.params.map (·.1)).Nodup
  domNd : (cx.ren.map (·.1)).Nodup
  imgNd : (cx.ren.map (·.2)).Nodup
  extraNd : (extraOf cx zs).Nodup
  extraFresh : ∀ z ∈ extraOf cx zs, f.decls.lookup z = none
  imgExtra : ∀ p ∈ cx.ren, p.2 ∈ extraOf cx zs
  callRenParams : ∀ p ∈ cx.hints.callRen, ∀ q ∈ f.params, p.1 ≠ q.1
  goneUsed : ∀ x ∈ opIds f, x ∈ goneOf cx us → (∃ p ∈ cx.ren, p.1 = x) ∨ x ∈ cx.hints.foldParams
  entryHead : ∃ e, f.blocks.head? = some e ∧ e.id = cx.entry
  folds : ∀ F ∈ cx.hints.folds, FoldFacts f cx F
  foldPos : (cx.hints.folds.map (·.is) ++ cx.hints.folds.map (·.ia)).Nodup
  rfolds : ∀ R ∈ cx.hints.rfolds, RFoldFacts f cx R
  noStoreV : hasStoreV f = false

/-- No statement of the input is an `obj.store` at a type that holds an enum. -/
theorem FnFacts.not_storeV (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) : ∀ ty o v, s.inst ≠ .objStoreV ty o v := by
  intro ty o v h
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have h0 : f.blocks.any (fun b => b.body.any fun s => match s.inst with | .objStoreV .. => true | _ => false) =
      false := F.noStoreV
  exact List.any_eq_false.mp h0 blk hmem (List.any_eq_true.mpr ⟨s, List.mem_of_getElem? hs, by simp [h]⟩)

theorem not_bnot_all {α : Type} {l : List α} {g : α → Bool} (h : ¬(!l.all g) = true) :
    ∀ x ∈ l, g x = true := by simpa using h

theorem not_bnot_decide {p : Prop} [Decidable p] (h : ¬(!decide p) = true) : p := by simpa using h

/-- What the checks after the walk say. -/
structure ChkFacts (f f' : HFunc) (cx : Cx) (a : Nat) (zs us : List Nat) : Prop where
  hP : hPre f = true
  byvals : byvalsOk f cx.hints cx.byvals = true
  paramsNd : (f'.params.map (·.1)).Nodup
  domNd : (cx.ren.map (·.1)).Nodup
  imgNd : (cx.ren.map (·.2)).Nodup
  extraNd : (extraOf cx zs).Nodup
  extraFresh : ∀ z ∈ extraOf cx zs, f.decls.lookup z = none
  imgExtra : ∀ p ∈ cx.ren, p.2 ∈ extraOf cx zs
  callRenParams : ∀ p ∈ cx.hints.callRen, ∀ q ∈ f.params, p.1 ≠ q.1
  goneUsed : ∀ x ∈ opIds f, x ∈ goneOf cx us → (∃ p ∈ cx.ren, p.1 = x) ∨ x ∈ cx.hints.foldParams
  foldsOk : ∀ F ∈ cx.hints.folds, foldOk f F = true
  foldBv : ∀ F ∈ cx.hints.folds, (F.p, F.q, F.T) ∈ cx.byvals
  foldPos : (cx.hints.folds.map (·.is) ++ cx.hints.folds.map (·.ia)).Nodup
  rfoldsOk : ∀ R ∈ cx.hints.rfolds, rfoldOk f (match cx.plan? with | some p => p.outTys | none => []) cx.hid R = true

/-- What the checker says of the shape of an entry fold. -/
theorem foldOk_shape {f : HFunc} {F : Fold} (h : foldOk f F = true) :
    F.ia < F.is ∧ ∀ e, f.blocks.head? = some e → e.body[F.ia]? = some (allocStmt F.r F.T) ∧
      e.body[F.is]? = some (storeStmt F.r F.T (.var F.p)) ∧ (∀ s ∈ e.body.take F.is, isCallStmt s = false) ∧
      ∀ s ∈ e.body.take F.is, ∀ o ∈ s.inst.ops, F.r ∉ o.ids := by
  unfold foldOk at h
  split at h
  · cases h
  rename_i e₀ hhead
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlt, ha⟩, hs⟩, hc⟩, hu⟩ := h
  refine ⟨by simpa using hlt, fun e he => ?_⟩
  rw [hhead] at he
  obtain rfl := Option.some.inj he
  refine ⟨ha, hs, fun s hs' => by simpa using hc s hs', fun s hs' o ho hr => ?_⟩
  have := hu s hs'
  apply this
  simp only [List.contains_eq_any_beq, List.any_eq_true, List.mem_flatMap, beq_iff_eq]
  exact ⟨F.r, ⟨o, ho, hr⟩, rfl⟩

theorem byvalsOk_folds {f : HFunc} {hints : Hints} {byvals : List (Nat × Nat × Ty)}
    (h : byvalsOk f hints byvals = true) : ∀ F ∈ hints.folds, (F.p, F.q, F.T) ∈ byvals := by
  unfold byvalsOk at h
  simp only [Bool.and_eq_true] at h
  intro F hF
  have := List.all_eq_true.mp h.2 F hF
  obtain ⟨⟨p, q, T⟩, hm, hpq⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, beq_iff_eq] at hpq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpq
  exact hm

theorem whyChecks_good {f f' : HFunc} {cx : Cx} {a : Nat} {zs us : List Nat}
    (h : whyChecks f f' cx a zs us = .ok ()) : ChkFacts f f' cx a zs us := by
  unfold whyChecks at h
  split at h
  · cases h
  rename_i hfind
  have hall : ∀ c ∈ chkList f f' cx a zs us, c.1 = true := by
    intro c hc
    have := List.find?_eq_none.mp hfind c hc
    simpa using this
  simp only [chkList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hall
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hall
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c5 c6
  refine ⟨by simpa using c13, c1, by simpa using c2, c5.1.2, c5.2, c6.1, ?_, ?_, ?_, ?_,
    fun F hF => List.all_eq_true.mp c3 F hF, byvalsOk_folds c1, by simpa using c8,
    fun R hR => List.all_eq_true.mp c4 R hR⟩
  · intro z hz
    simpa using List.all_eq_true.mp c6.2 z hz
  · intro p hp
    have := List.all_eq_true.mp c7 p hp
    simpa [extraOf] using this
  · intro p hp q hq hpq
    have := List.all_eq_true.mp c9 p hp
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this q hq hpq.symm
  · intro x hx hg
    have := List.all_eq_true.mp c10 x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with (h1 | h1) | h1
    · exact absurd hg (by simpa [goneOf] using h1)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      exact Or.inl ⟨(x, y), Steps.mem_of_lookup hy, rfl⟩
    · exact Or.inr (by simpa using h1)

theorem whyFn_good {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)} {f f' : HFunc}
    (h : whyFn structs sigMap f f' = .ok ()) :
    ∃ (cx : Cx) (a : Nat) (zs us : List Nat), FnFacts structs sigMap f f' cx a zs us := by
  rw [whyFn] at h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hsv
  have hsv₁ : hasStoreV f = false := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hsv
    exact hsv.1
  dsimp only at h
  split at h
  · cases h
  rename_i hid byvals hhdr
  rw [whyBody] at h
  split at h
  · cases h
  rename_i e₀ he₀
  dsimp only at h
  split at h
  · cases h
  rename_i a zs us hbl
  have hc := whyChecks_good h
  refine ⟨⟨structs, sigMap, infer sigMap byvals hid f f', (infer sigMap byvals hid f f').ren, opIds f,
    sigMap.lookup f.name, e₀.id, hid, byvals⟩, a, zs, us, ?_⟩
  refine ⟨by simpa using hn, hc.hP, ?hdr, rfl, hbl, hc.byvals, hc.paramsNd, hc.domNd, hc.imgNd, hc.extraNd,
    hc.extraFresh, hc.imgExtra, hc.callRenParams, hc.goneUsed, ⟨e₀, he₀, rfl⟩, fun F hF => ?fold, hc.foldPos,
    fun R hR => ?rfold, hsv₁⟩
  case fold =>
    obtain ⟨hlt, hsh⟩ := foldOk_shape (hc.foldsOk F hF)
    refine ⟨hlt, fun e he => (hsh e he).1, fun e he => (hsh e he).2.1, fun e he => (hsh e he).2.2.1,
      fun e he => (hsh e he).2.2.2, hc.foldBv F hF, ?_⟩
    show (F.r, F.q) ∈ (infer sigMap byvals hid f f').ren
    simp only [Hints.ren, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨F, hF, rfl⟩))
  case rfold =>
    obtain ⟨⟨i, hi1, hi2⟩, hs, hnc⟩ := rfoldOk_facts (hc.rfoldsOk R hR)
    refine ⟨?_, ?_, hs, hnc⟩
    · show (R.r, R.h) ∈ (infer sigMap byvals hid f f').ren
      simp only [Hints.ren, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨R, hR, rfl⟩)
    · cases hpl : sigMap.lookup f.name with
      | none => simp [hpl] at hi2
      | some p => exact ⟨p, i, rfl, hi1, by simpa [hpl] using hi2⟩
  show match sigMap.lookup f.name with
      | none => f'.params = f.params ∧ f'.rets = f.rets ∧ hid = [] ∧ byvals = []
      | some plan => f'.rets = plan.outRetTys ∧ paramsOk plan f.params f'.params = .ok (hid, byvals)
  cases hl : sigMap.lookup f.name with
  | none =>
    rw [hl] at hhdr
    simp only at hhdr
    split at hhdr
    · rename_i hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hhdr
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1, hc.2, hhdr.1.symm, hhdr.2.symm⟩
    · cases hhdr
  | some plan =>
    rw [hl] at hhdr
    simp only at hhdr
    split at hhdr
    · cases hhdr
    · rename_i hc
      exact ⟨by simpa using hc, hhdr⟩

/-! ## The windows -/

theorem keptWin_spec {cx : Cx} {s : HStmt} {out rest : List HStmt} {a : Nat} {z u : List Nat}
    (h : cx.keptWin s out = .ok (rest, a, z, u)) :
    out = s.mapOps cx.rn :: rest ∧ a = 0 ∧ z = [] ∧ u = [] ∧ (∀ d ∈ s.dsts, cx.ren.lookup d.1 = none) ∧
      ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams := by
  unfold Cx.keptWin at h
  split at h
  · rename_i s' rest'
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h1b
        split at h
        · rename_i h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          refine ⟨by rw [of_decide_eq_true h2], rfl, rfl, rfl, fun d hd => ?_, fun o ho x hx hxp => ?_⟩
          · exact Option.isNone_iff_eq_none.mp (not_bnot_all h1 d hd)
          · have := not_bnot_all h1b o ho
            have := List.all_eq_true.mp this x hx
            simp [hxp] at this
        · cases h
  · cases h

theorem win_cases {cx : Cx} {b k : Nat} {s : HStmt}
    {out rest : List HStmt} {a : Nat} {z u : List Nat} (h : cx.win b k s out = .ok (rest, a, z, u)) :
    (∃ F ∈ cx.hints.folds, b = cx.entry ∧ k = F.ia ∧ s = allocStmt F.r F.T ∧ rest = out ∧ a = 0 ∧ z = [] ∧
        u = []) ∨
    (∃ F ∈ cx.hints.folds, b = cx.entry ∧ k = F.is ∧ s = storeStmt F.r F.T (.var F.p) ∧ rest = out ∧ a = 1 ∧
        z = [] ∧ u = []) ∨
    (∃ R ∈ cx.hints.rfolds, b = R.b ∧ k = R.ia ∧ s = allocStmt R.r R.T ∧ rest = out ∧ a = 1 ∧ z = [] ∧ u = [] ∧
        ∀ F ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = F.ia ∨ k = F.is))) ∨
    ((∀ F ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = F.ia ∨ k = F.is))) ∧
      (∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia)) ∧
      ((∃ g args gp hh, s.inst = .base (.call g args) ∧ cx.sigMap.lookup g = some gp ∧
          cx.callWin s g args gp hh out = .ok (rest, a, z, u)) ∨
        (cx.keptWin s out = .ok (rest, a, z, u) ∧ ∀ g args, s.inst = .base (.call g args) →
          cx.sigMap.lookup g = none))) := by
  unfold Cx.win at h
  split at h
  · rename_i F hfind
    have hF := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hp
    obtain ⟨hb, hk⟩ := hp
    split at h
    · rename_i hka
      split at h
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact Or.inl ⟨F, hF, hb, by simpa using hka, of_decide_eq_true hs, rfl, rfl, rfl, rfl⟩
      · cases h
    · rename_i hka
      split at h
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        have hka' : ¬ k = F.ia := fun e => hka (by simpa using e)
        exact Or.inr (Or.inl ⟨F, hF, hb, hk.resolve_left hka', of_decide_eq_true hs, rfl, rfl, rfl, rfl⟩)
      · cases h
  · rename_i hnone
    have hnf : ∀ F ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = F.ia ∨ k = F.is)) := by
      intro F hF ⟨hb, hk⟩
      have := List.find?_eq_none.mp hnone F hF
      apply this
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
      exact ⟨hb, hk⟩
    split at h
    · rename_i R hfind
      have hR := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split at h
      · rename_i hs
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨R, hR, hp.1, hp.2, of_decide_eq_true hs, rfl, rfl, rfl, rfl, hnf⟩))
      · cases h
    · rename_i hnoneR
      have hnr : ∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia) := by
        intro R hR ⟨hb, hk⟩
        have := List.find?_eq_none.mp hnoneR R hR
        apply this
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hb, hk⟩
      refine Or.inr (Or.inr (Or.inr ⟨hnf, hnr, ?_⟩))
      split at h
      · rename_i g args hi
        split at h
        · rename_i gp hl
          split at h
          · rename_i b' k' hh hfind
            exact Or.inl ⟨g, args, gp, hh, hi, hl, h⟩
          · cases h
        · rename_i hl
          exact Or.inr ⟨h, fun g' args' hi' => by rw [hi] at hi'; cases hi'; exact hl⟩
      · rename_i hne
        exact Or.inr ⟨h, fun g args hi => absurd hi (hne g args)⟩

theorem retWin_spec {cx : Cx} {p : SigPlan} {b : HBlock} {ops : List Operand} {rest : List HStmt} {t' : HTerm}
    (h : cx.retWin p b ops rest t' = .ok ()) :
    ops.length = p.rets.length ∧ ∃ stores loads ds, cx.retSplit (p.rets.zip ops) cx.hid = .ok (stores, loads, ds) ∧
      rest = stores ∧ loads.length ≤ b.body.length ∧ b.body.drop (b.body.length - loads.length) = loads ∧
      t' = .base (.ret ds) := by
  unfold Cx.retWin at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i stores loads ds hs
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · rename_i h2
          split at h
          · cases h
          · rename_i h3
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, decide_eq_false_iff_not, not_not,
              Nat.not_lt] at h2
            exact ⟨by simpa using hl, stores, loads, ds, hs, of_decide_eq_true (by simpa using h1),
              (by simpa using h2.1), of_decide_eq_true (by simpa using h2.2), of_decide_eq_true (by simpa using h3)⟩

theorem termWin_spec {cx : Cx} {b b' : HBlock} {rest : List HStmt}
    (h : (match cx.plan?, b.term with
      | some p, .base (.ret ops) => cx.retWin p b ops rest b'.term
      | _, _ =>
        if rest.isEmpty && decide (b'.term = b.term.mapOps cx.rn) then Except.ok ()
        else Except.error "a terminator differs") = Except.ok ()) :
    (∃ p ops, cx.plan? = some p ∧ b.term = .base (.ret ops) ∧ cx.retWin p b ops rest b'.term = .ok ()) ∨
    ((∀ p ops, cx.plan? = some p → b.term ≠ .base (.ret ops)) ∧ rest = [] ∧ b'.term = b.term.mapOps cx.rn) := by
  split at h
  · rename_i p ops hp ht
    exact Or.inl ⟨p, ops, hp, ht, h⟩
  · rename_i hne
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact Or.inr ⟨fun p ops hp ht => hne p ops hp ht, List.isEmpty_iff.mp hc.1, of_decide_eq_true hc.2⟩
    · cases h

/-- What the checker says of a block that it accepts. -/
structure BlockSpec (cx : Cx) (first : Bool) (b b' : HBlock) (z u : List Nat) : Prop where
  id : b.id = b'.id
  phis : b'.phis = b.phis.map (mapPhi cx.rn)
  phisNone : ∀ φ ∈ b.phis, cx.ren.lookup φ.dst = none
  phisNf : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∉ cx.hints.foldParams
  termNf : ∀ o ∈ b.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams
  start : ∃ (pre out₀ rest : List HStmt) (z₀ z₁ : List Nat) (a₁ : Nat),
    (first = true → cx.entryPrefix = .ok pre ∧ b'.body = pre ++ out₀ ∧
      z₀ = pre.filterMap fun s => s.dsts.head?.map (·.1)) ∧
    (first = false → pre = [] ∧ out₀ = b'.body ∧ z₀ = []) ∧
    cx.body b.id 0 b.body out₀ = .ok (rest, a₁, z₁, u) ∧ z = z₀ ++ z₁ ∧
    ((∃ p ops, cx.plan? = some p ∧ b.term = .base (.ret ops) ∧ cx.retWin p b ops rest b'.term = .ok ()) ∨
      ((∀ p ops, cx.plan? = some p → b.term ≠ .base (.ret ops)) ∧ rest = [] ∧ b'.term = b.term.mapOps cx.rn))

theorem block_spec {cx : Cx} {first : Bool} {b b' : HBlock} {a : Nat} {z u : List Nat}
    (h : cx.block first b b' = .ok (a, z, u)) : BlockSpec cx first b b' z u := by
  unfold Cx.block at h
  split at h
  · cases h
  rename_i k1
  split at h
  · cases h
  rename_i k2
  split at h
  · cases h
  rename_i k3
  split at h
  · cases h
  rename_i k3b
  have k3c : (b.phis.all fun φ => φ.incoming.all fun q => q.1.ids.all fun x => !cx.hints.foldParams.contains x) =
      true ∧ (b.term.ops.all fun o => o.ids.all fun x => !cx.hints.foldParams.contains x) = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true'] at k3b
    exact ⟨by simpa using k3b.1, by simpa using k3b.2⟩
  refine ⟨by simpa using k1, by simpa using k2, fun φ hφ => Option.isNone_iff_eq_none.mp (not_bnot_all k3 φ hφ),
    fun φ hφ q hq x hx hxp => ?_, fun o ho x hx hxp => ?_, ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp k3c.1 φ hφ) q hq) x hx
    simp [hxp] at this
  · have := List.all_eq_true.mp (List.all_eq_true.mp k3c.2 o ho) x hx
    simp [hxp] at this
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    rename_i rest a₁ z₁ u₁ hbd
    split at h
    · cases h
    rename_i htm
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨[], b'.body, rest, [], z₁, a₁, by simp, fun _ => ⟨rfl, rfl, rfl⟩, hbd, by simp, termWin_spec htm⟩
  · simp only [↓reduceIte] at h
    split at h
    · cases h
    rename_i out₀ a₀ z₀ hst
    split at hst
    · cases hst
    rename_i pre hpre
    split at hst
    · rename_i hd
      simp only [Except.ok.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      split at h
      · cases h
      rename_i rest a₁ z₁ u₁ hbd
      split at h
      · cases h
      rename_i htm
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hd' := of_decide_eq_true hd
      refine ⟨pre, List.drop pre.length b'.body, rest, _, z₁, a₁, fun _ => ⟨hpre, ?_, rfl⟩,
        fun hh => absurd hh (by simp), hbd, rfl, termWin_spec htm⟩
      conv_lhs => rw [← List.take_append_drop pre.length b'.body]
      rw [hd']
    · cases hst

/-- What the checker says of the blocks it accepts, block by block. -/
inductive BlocksSpec (cx : Cx) : Bool → List HBlock → List HBlock → List Nat → List Nat → Prop
  | nil {first : Bool} : BlocksSpec cx first [] [] [] []
  | cons {first : Bool} {b b' : HBlock} {bs bs' : List HBlock} {z₁ u₁ z₂ u₂ : List Nat} :
      BlockSpec cx first b b' z₁ u₁ → BlocksSpec cx false bs bs' z₂ u₂ →
      BlocksSpec cx first (b :: bs) (b' :: bs') (z₁ ++ z₂) (u₁ ++ u₂)

theorem blocks_spec {cx : Cx} :
    ∀ {first : Bool} {bs bs' : List HBlock} {a : Nat} {z u : List Nat},
      cx.blocks first bs bs' = .ok (a, z, u) → BlocksSpec cx first bs bs' z u
  | first, [], [], a, z, u, h => by
    simp only [Cx.blocks, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact .nil
  | first, b :: bs, b' :: bs', a, z, u, h => by
    unfold Cx.blocks at h
    split at h
    · cases h
    rename_i a₁ z₁ u₁ hb
    split at h
    · cases h
    rename_i a₂ z₂ u₂ hbs
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact .cons (block_spec hb) (blocks_spec hbs)
  | first, [], _ :: _, a, z, u, h => by simp [Cx.blocks] at h
  | first, _ :: _, [], a, z, u, h => by simp [Cx.blocks] at h

/-- A block of the output among the blocks after the entry's: the input's, and what the checker says. -/
theorem blocksSpec_find {cx : Cx} {id : Nat} :
    ∀ {first : Bool} {bs bs' : List HBlock} {z u : List Nat}, BlocksSpec cx first bs bs' z u →
      ∀ {ob : HBlock}, bs'.find? (·.id == id) = some ob →
      ∃ (bb : HBlock) (first' : Bool) (z₁ u₁ : List Nat), bs.find? (·.id == id) = some bb ∧
        BlockSpec cx first' bb ob z₁ u₁ ∧ z₁.Sublist z ∧ u₁.Sublist u ∧
        (first' = true → first = true ∧ bs.head? = some bb)
  | _, _, _, _, _, .nil, ob, h => by simp at h
  | first, b :: bs, b' :: bs', _, _, @BlocksSpec.cons _ _ _ _ _ _ z₁ u₁ z₂ u₂ hb hrest, ob, h => by
    simp only [List.find?_cons] at h ⊢
    have hid : (b.id == id) = (b'.id == id) := by rw [hb.id]
    by_cases hc : (b'.id == id) = true
    · simp only [hc] at h
      obtain rfl := Option.some.inj h
      simp only [hid, hc]
      exact ⟨b, first, z₁, u₁, rfl, hb, List.sublist_append_left _ _, List.sublist_append_left _ _,
        fun hf => ⟨hf, rfl⟩⟩
    · have hc' : (b'.id == id) = false := by simpa using hc
      simp only [hc'] at h
      simp only [hid, hc']
      obtain ⟨bb, first', z₃, u₃, hf, hbs, hz, hu, hfirst⟩ := blocksSpec_find hrest h
      refine ⟨bb, first', z₃, u₃, hf, hbs, hz.trans (List.sublist_append_right _ _),
        hu.trans (List.sublist_append_right _ _), fun hf' => ?_⟩
      have := hfirst hf'
      exact absurd this.1 (by simp)

/-! ## The plans -/

theorem abiTy_spec {structs : List (String × List Ty)} {T : Ty} (h : abiTy structs T = true) :
    ∃ n, H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧ Ty.hType structs sizeFuel T = true := by
  unfold abiTy at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hh⟩, hs⟩ := h
  cases hn : H.sizeOf structs sizeFuel T with
  | none => rw [hn] at hs; simp at hs
  | some n =>
    rw [hn] at hs
    exact ⟨n, rfl, by simpa using hs, hh⟩

theorem planOf_ok {structs : List (String × List Ty)} {f f' : HFunc} {plan : SigPlan}
    (h : planOf structs f f' = .ok (some plan)) : PlanOk structs plan := by
  unfold planOf at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i args rets hargs hrets
    split at h
    · rename_i hc
      simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      refine ⟨fun T hT => ?_, fun T hT => ?_⟩
      · simp only [SigPlan.outTys, List.mem_filterMap] at hT
        obtain ⟨r, hr, hr2⟩ := hT
        cases r with
        | out t =>
          simp only [Option.some.injEq] at hr2
          subst hr2
          have := hc.2 _ hr
          exact abiTy_spec this
        | direct t => simp at hr2
      · have := hc.1 _ hT
        simp only [ArgMode.isByval, Bool.not_true, Bool.false_or] at this
        exact abiTy_spec this
    · cases h
  · cases h

theorem sigMapOf_planOk {structs : List (String × List Ty)} :
    ∀ {ps : List (HFunc × HFunc)} {sigMap : List (String × SigPlan)}, sigMapOf structs ps = .ok sigMap →
      ∀ g gp, sigMap.lookup g = some gp → PlanOk structs gp
  | [], sigMap, h, g, gp, hl => by
    simp only [sigMapOf, Except.ok.injEq] at h
    subst h
    simp at hl
  | (f, f') :: ps, sigMap, h, g, gp, hl => by
    unfold sigMapOf at h
    cases hr : sigMapOf structs ps with
    | error err => simp [hr, Bind.bind, Except.bind] at h
    | ok rest =>
      simp only [hr, Bind.bind, Except.bind] at h
      split at h
      · cases h
      · rename_i hp
        simp only [Except.ok.injEq] at h
        subst h
        exact sigMapOf_planOk hr g gp hl
      · rename_i plan hp
        simp only [Except.ok.injEq] at h
        subst h
        simp only [List.lookup] at hl
        split at hl
        · simp only [Option.some.injEq] at hl
          subst hl
          exact planOf_ok hp
        · exact sigMapOf_planOk hr g gp hl

/-! ## The section -/

theorem whyHead_spec {S S' : HSection} (h : whyHead S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.structs = S.module.structs ∧
      S'.module.globals = S.module.globals ∧ S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) := by
  unfold whyHead at h
  simp only [nodupN_eq] at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  simp_all

theorem whySec_spec {S S' : HSection} (h : whySec S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.structs = S.module.structs ∧
      S'.module.globals = S.module.globals ∧ S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) ∧
      ∃ sigMap : List (String × SigPlan),
        sigMapOf S.module.structs (S.module.funcs.zip S'.module.funcs) = .ok sigMap ∧
        sigMap.lookup S.entry = none ∧
        ∀ p ∈ S.module.funcs.zip S'.module.funcs, whyPair S.module.structs sigMap p.1 p.2 = none := by
  unfold whySec at h
  rcases hh : whyHead S S' with _ | e
  · rw [hh] at h
    simp only [] at h
    obtain ⟨h1, h2, h3, hg, h4⟩ := whyHead_spec hh
    rcases hs : sigMapOf S.module.structs (S.module.funcs.zip S'.module.funcs) with e | sigMap
    · rw [hs] at h; cases h
    rw [hs] at h
    simp only at h
    by_cases h8 : (sigMap.lookup S.entry).isSome = true
    · simp [h8] at h
    simp only [h8] at h
    refine ⟨h1, h2, h3, hg, h4, sigMap, rfl, ?_, ?_⟩
    · cases hl : sigMap.lookup S.entry with
      | none => rfl
      | some x => exact (h8 (by simp [hl])).elim
    · intro p hp
      have := List.findSome?_eq_none_iff.mp h p hp
      simpa using this
  · rw [hh] at h; simp at h

theorem whyPair_spec {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)}
    {f f' : HFunc} (h : whyPair structs sigMap f f' = none) :
    (f' = f ∧ sigMap.lookup f.name = none ∧
        ExpandAbi.callsFunc (fun g => (sigMap.lookup g).isSome) f = false) ∨
      whyFn structs sigMap f f' = .ok () := by
  unfold whyPair at h
  by_cases hd : f' = f
  · left
    refine ⟨hd, ?_, ?_⟩
    · by_cases h1 : (sigMap.lookup f.name).isSome = true
      · simp [hd, h1] at h
      · cases hl : sigMap.lookup f.name with
        | none => rfl
        | some x => exact (h1 (by simp [hl])).elim
    · by_cases h1 : (sigMap.lookup f.name).isSome = true
      · simp [hd, h1] at h
      by_cases h2 : ExpandAbi.callsFunc (fun g => (sigMap.lookup g).isSome) f = true
      · simp [hd, h1, h2] at h
      simpa using h2
  · right
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h1 : ExpandAbi.refsFunc (fun g => (sigMap.lookup g).isSome) f = true
    · simp [h1] at h
    simp only [h1] at h
    rcases hc : whyFn structs sigMap f f' with e | u
    · rw [hc] at h; cases h
    · cases u; rfl

end Fe.Sonatina.Stage3.Place.ObjByval
