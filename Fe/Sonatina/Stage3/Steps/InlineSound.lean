import Fe.Sonatina.Stage3.Steps.InlinePres

/-!
# The inline pass checker and its soundness (`s4/inline`)

- `site_sound`: one site refines the section (`rebuild_funcSimAt` for the caller, the identity for the rest), keeps what
  `ok` claims and changes only the caller.
- `replay_sound`: the sites in order.
- `secOk_sound`: the section before the pass (the dropped functions added, the listed ones put back) is refined by the
  section after it: the replay refines it, and the section after the pass is, by name, a selection of the replayed
  module (each listed function is compared; the others the sites did not touch).
- `stepOk_sound`, `passCheck`: the pass, the entry of `ModOpt.table`.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.Early.Head Fe.Sonatina.Stage3.Place.Group
open OptFacts (IdRun InlineSite InlineShape)

/-- What `ok` holds of the running module: each name is a function's, which `hPreWith` accepts for some `DomTree`. -/
def OkInv (M : HModule) (ok : List String) : Prop :=
  ∀ n ∈ ok, ∃ h, M.func? n = some h ∧ ∃ T, hPreWith h.skel T = true

theorem funcN_name {M : HModule} {n : String} {h : HFunc} (hf : M.funcN n = some h) : h.name = n := by
  have := List.find?_some hf
  simpa [nameEq_eq] using this

theorem ensure_ok {M : HModule} {ok ok' : List String} {h : HFunc} (hinv : OkInv M ok)
    (hm : M.func? h.name = some h) (he : ensure ok h = .ok ok') :
    OkInv M ok' ∧ ∃ T, hPreWith h.skel T = true := by
  unfold ensure at he
  by_cases hin : ok.any (nameEq · h.name) = true
  · rw [if_pos hin] at he
    cases he
    refine ⟨hinv, ?_⟩
    obtain ⟨n, hn, hne⟩ := List.any_eq_true.mp hin
    have : n = h.name := by simpa [nameEq_eq] using hne
    subst this
    obtain ⟨h', hh', hp⟩ := hinv _ hn
    rw [hm] at hh'
    cases hh'
    exact hp
  · rw [if_neg hin] at he
    by_cases hp : hPre h = true
    · rw [if_pos hp] at he
      cases he
      have hpw : ∃ T, hPreWith h.skel T = true := ⟨Steps.domTree h.skel, hp⟩
      refine ⟨fun n hn => ?_, hpw⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨h, hm, hpw⟩
      · exact hinv n hn
    · rw [if_neg hp] at he; cases he

theorem updateF_func? (M : HModule) (f' : HFunc) (n : String) :
    (M.updateF [f']).func? n = (M.func? n).map fun h => if h.name == f'.name then f' else h := by
  rw [HModule.updateF_eq, HModule.update_func?]
  congr 1
  funext h
  by_cases hh : h.name = f'.name
  · simp [List.find?_cons, hh]
  · have h1 : (f'.name == h.name) = false := by simpa using Ne.symm hh
    have h2 : (h.name == f'.name) = false := by simpa using hh
    simp [List.find?_cons, h1, h2]

theorem func?_name {M : HModule} {n : String} {h : HFunc} (hf : M.func? n = some h) : h.name = n := by
  simpa using List.find?_some hf

/-- One site: the section with the module after it refines the section before it; `ok` stays true; only the caller
    changed; the declarations are kept. -/
theorem site_sound {S : HSection} {ok ok' : List String} {s : InlineSite} {M' : HModule}
    (hok : OkInv S.module ok) (h : site S.module ok s = .ok (M', ok')) :
    H.SecRefines S { S with module := M' } ∧ OkInv M' ok' ∧ M'.structs = S.module.structs ∧
      M'.globals = S.module.globals ∧ M'.fixedLimit = S.module.fixedLimit ∧
      ∀ n, n ≠ s.caller → M'.func? n = S.module.func? n := by
  unfold site at h
  cases hf : S.module.funcN s.caller with
  | none => rw [hf] at h; cases h
  | some f =>
  rw [hf] at h
  simp only at h
  cases hg : S.module.funcN s.callee with
  | none => rw [hg] at h; cases h
  | some g =>
  rw [hg] at h
  simp only at h
  obtain ⟨ok₁, he₁, h⟩ := bind_ok h
  obtain ⟨ok₂, he₂, h⟩ := bind_ok h
  have he₂ : ensure ok₁ f = .ok ok₂ := by
    cases hen : ensure ok₁ f with
    | error e => rw [hen] at he₂; cases he₂
    | ok o => rw [hen] at he₂; cases he₂; rfl
  have hfn : f.name = s.caller := funcN_name hf
  have hgn : g.name = s.callee := funcN_name hg
  have hf' : S.module.func? s.caller = some f := (HModule.funcN_eq _ _).symm.trans hf
  have hg' : S.module.func? s.callee = some g := (HModule.funcN_eq _ _).symm.trans hg
  obtain ⟨hok₁, Tg, hpg⟩ := ensure_ok hok (hgn ▸ hg') he₁
  obtain ⟨hok₂, Tf, hpf⟩ := ensure_ok hok₁ (hfn ▸ hf') he₂
  obtain ⟨f', hfull, h⟩ := bind_ok h
  cases h
  have hname : f'.name = f.name := rebuild_nameW hpf hpg hfull
  have hfunc : ∀ n, (S.module.updateF [f']).func? n =
      (S.module.func? n).map fun h => if h.name == f'.name then f' else h := updateF_func? _ _
  refine ⟨?_, fun n hn => ?_, rfl, rfl, rfl, fun n hn => ?_⟩
  · refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang S.ctx I)) (fun _ _ => ()) (fun _ _ => rfl)
      (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun n f'' hn => ?_
    · obtain rfl : out = out₀ := hh
      exact OutRefines.refl out
    · rw [hfunc] at hn
      cases hS : S.module.func? n with
      | none => rw [hS] at hn; cases hn
      | some h₀ =>
        rw [hS] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        refine ⟨h₀, rfl, fun I => ?_⟩
        by_cases hh : h₀.name = f'.name
        · rw [if_pos (by simp [hh])] at hn
          subst hn
          have : n = s.caller := by rw [← func?_name hS, hh, hname, hfn]
          subst this
          rw [hf'] at hS
          cases hS
          exact rebuild_funcSimAtW hg' hpf hpg hfull I
        · rw [if_neg (by simpa using hh)] at hn
          subst hn
          exact FuncSim.refl (Rel.eq_fund _) _ _
  · by_cases hk : (s.shape != .full || s.cont.isSome || noDanglingSuccs f') = true
    · simp only [hk, ↓reduceIte] at hn
      by_cases hnf : n = f.name
      · subst hnf
        refine ⟨f', ?_, rebuild_preserves_hPreWith hpf hpg hk hfull⟩
        rw [hfunc, hfn, hf']
        simp [hname]
      · obtain ⟨h₀, hh₀, hp₀⟩ := hok₂ n hn
        refine ⟨h₀, ?_, hp₀⟩
        rw [hfunc, hh₀]
        have : h₀.name ≠ f'.name := by rw [func?_name hh₀, hname]; exact hnf
        simp [this]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hn
      obtain ⟨hn, hne⟩ := hn
      obtain ⟨h₀, hh₀, hp₀⟩ := hok₂ n hn
      refine ⟨h₀, ?_, hp₀⟩
      rw [hfunc, hh₀]
      have : h₀.name ≠ f'.name := by
        rw [func?_name hh₀, hname]
        intro he
        rw [he, nameEq_eq, beq_self_eq_true] at hne
        cases hne
      simp [this]
  · rw [hfunc]
    cases hS : S.module.func? n with
    | none => rfl
    | some h₀ =>
      have : h₀.name ≠ f'.name := by rw [func?_name hS, hname, hfn]; exact hn
      simp [this]

/-- The sites replayed in order. -/
theorem replay_sound : ∀ {S : HSection} {ok : List String} {i : Nat} {ss : List InlineSite} {M' : HModule},
    OkInv S.module ok → replay S.module ok i ss = .ok M' →
    H.SecRefines S { S with module := M' } ∧ M'.structs = S.module.structs ∧ M'.globals = S.module.globals ∧
      M'.fixedLimit = S.module.fixedLimit ∧ ∀ n, (∀ s ∈ ss, n ≠ s.caller) → M'.func? n = S.module.func? n
  | S, ok, i, [], M', _, h => by
    simp only [replay, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨H.SecRefines.refl S, rfl, rfl, rfl, fun _ _ => rfl⟩
  | S, ok, i, s :: ss, M', hok, h => by
    simp only [replay] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h⟩ := bind_ok h
    have h₁' : site S.module ok s = .ok (M₁, ok₁) := by
      cases hs : site S.module ok s with
      | error e => rw [hs] at h₁; cases h₁
      | ok p => rw [hs] at h₁; cases h₁; rfl
    obtain ⟨hr₁, hok₁, hst₁, hgl₁, hfl₁, hfn₁⟩ := site_sound hok h₁'
    obtain ⟨hr₂, hst₂, hgl₂, hfl₂, hfn₂⟩ := replay_sound (S := { S with module := M₁ }) hok₁ h
    refine ⟨hr₁.trans hr₂, hst₂.trans hst₁, hgl₂.trans hgl₁, hfl₂.trans hfl₁, fun n hn => ?_⟩
    rw [hfn₂ n (fun s' hs' => hn s' (List.mem_cons_of_mem _ hs')), hfn₁ n (hn s (List.mem_cons_self ..))]

/-- Soundness of `ensureWithDoms`: preserves `OkInv` and yields a valid `DomTree` for `h`. -/
theorem ensureWithDoms_ok {doms : List (String × Steps.DomTree)} {M : HModule} {ok ok' : List String} {h : HFunc}
    (hinv : OkInv M ok) (hm : M.func? h.name = some h) (he : ensureWithDoms doms ok h = .ok ok') :
    OkInv M ok' ∧ ∃ T, hPreWith h.skel T = true := by
  unfold ensureWithDoms at he
  by_cases hin : ok.any (nameEq · h.name) = true
  · rw [if_pos hin] at he
    cases he
    refine ⟨hinv, ?_⟩
    obtain ⟨n, hn, hne⟩ := List.any_eq_true.mp hin
    have : n = h.name := by simpa [nameEq_eq] using hne
    subst this
    obtain ⟨h', hh', hp⟩ := hinv _ hn
    rw [hm] at hh'
    cases hh'
    exact hp
  · rw [if_neg hin] at he
    cases hf : doms.find? (fun p => nameEq p.1 h.name) with
    | some p =>
      obtain ⟨_, T⟩ := p
      rw [hf] at he
      dsimp only at he
      by_cases hp : hPreWith h.skel T = true
      · rw [if_pos hp] at he
        cases he
        have hpw : ∃ T, hPreWith h.skel T = true := ⟨T, hp⟩
        refine ⟨fun n hn => ?_, hpw⟩
        rcases List.mem_cons.mp hn with rfl | hn
        · exact ⟨h, hm, hpw⟩
        · exact hinv n hn
      · rw [if_neg hp] at he; cases he
    | none =>
      rw [hf] at he
      by_cases hp : hPre h = true
      · rw [if_pos hp] at he
        cases he
        have hpw : ∃ T, hPreWith h.skel T = true := ⟨Steps.domTree h.skel, hp⟩
        refine ⟨fun n hn => ?_, hpw⟩
        rcases List.mem_cons.mp hn with rfl | hn
        · exact ⟨h, hm, hpw⟩
        · exact hinv n hn
      · rw [if_neg hp] at he; cases he

/-- Soundness of `siteWithDoms`. -/
theorem siteWithDoms_sound {doms : List (String × Steps.DomTree)} {S : HSection} {ok ok' : List String}
    {s : InlineSite} {M' : HModule}
    (hok : OkInv S.module ok) (h : siteWithDoms doms S.module ok s = .ok (M', ok')) :
    H.SecRefines S { S with module := M' } ∧ OkInv M' ok' := by
  unfold siteWithDoms at h
  cases hf : S.module.funcN s.caller with
  | none => rw [hf] at h; cases h
  | some f =>
  rw [hf] at h
  simp only at h
  cases hg : S.module.funcN s.callee with
  | none => rw [hg] at h; cases h
  | some g =>
  rw [hg] at h
  simp only at h
  obtain ⟨ok₁, he₁, h⟩ := bind_ok h
  obtain ⟨ok₂, he₂, h⟩ := bind_ok h
  have he₂ : ensureWithDoms doms ok₁ f = .ok ok₂ := by
    cases hen : ensureWithDoms doms ok₁ f with
    | error e => rw [hen] at he₂; cases he₂
    | ok o => rw [hen] at he₂; cases he₂; rfl
  have hfn : f.name = s.caller := funcN_name hf
  have hgn : g.name = s.callee := funcN_name hg
  have hf' : S.module.func? s.caller = some f := (HModule.funcN_eq _ _).symm.trans hf
  have hg' : S.module.func? s.callee = some g := (HModule.funcN_eq _ _).symm.trans hg
  obtain ⟨hok₁, Tg, hpg⟩ := ensureWithDoms_ok hok (hgn ▸ hg') he₁
  obtain ⟨hok₂, Tf, hpf⟩ := ensureWithDoms_ok hok₁ (hfn ▸ hf') he₂
  obtain ⟨f', hfull, h⟩ := bind_ok h
  cases h
  have hname : f'.name = f.name := rebuild_nameW hpf hpg hfull
  have hfunc : ∀ n, (S.module.updateF [f']).func? n =
      (S.module.func? n).map fun h => if h.name == f'.name then f' else h := updateF_func? _ _
  refine ⟨?_, fun n hn => ?_⟩
  · refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang S.ctx I)) (fun _ _ => ()) (fun _ _ => rfl)
      (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun n f'' hn => ?_
    · obtain rfl : out = out₀ := hh
      exact OutRefines.refl out
    · rw [hfunc] at hn
      cases hS : S.module.func? n with
      | none => rw [hS] at hn; cases hn
      | some h₀ =>
        rw [hS] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        refine ⟨h₀, rfl, fun I => ?_⟩
        by_cases hh : h₀.name = f'.name
        · rw [if_pos (by simp [hh])] at hn
          subst hn
          have : n = s.caller := by rw [← func?_name hS, hh, hname, hfn]
          subst this
          rw [hf'] at hS
          cases hS
          exact rebuild_funcSimAtW hg' hpf hpg hfull I
        · rw [if_neg (by simpa using hh)] at hn
          subst hn
          exact FuncSim.refl (Rel.eq_fund _) _ _
  · by_cases hk : (s.shape != .full || s.cont.isSome || noDanglingSuccs f') = true
    · simp only [hk, ↓reduceIte] at hn
      by_cases hnf : n = f.name
      · subst hnf
        refine ⟨f', ?_, rebuild_preserves_hPreWith hpf hpg hk hfull⟩
        rw [hfunc, hfn, hf']
        simp [hname]
      · obtain ⟨h₀, hh₀, hp₀⟩ := hok₂ n hn
        refine ⟨h₀, ?_, hp₀⟩
        rw [hfunc, hh₀]
        have : h₀.name ≠ f'.name := by rw [func?_name hh₀, hname]; exact hnf
        simp [this]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hn
      obtain ⟨hn, hne⟩ := hn
      obtain ⟨h₀, hh₀, hp₀⟩ := hok₂ n hn
      refine ⟨h₀, ?_, hp₀⟩
      rw [hfunc, hh₀]
      have : h₀.name ≠ f'.name := by
        rw [func?_name hh₀, hname]
        intro he
        rw [he, nameEq_eq, beq_self_eq_true] at hne
        cases hne
      simp [this]

/-- Soundness of `replayOkWithDoms`: preserves `OkInv` and refines the section. -/
theorem replayOkWithDoms_sound {doms : List (String × Steps.DomTree)} :
    ∀ {S : HSection} {ok ok' : List String} {i : Nat} {ss : List InlineSite} {M' : HModule},
    OkInv S.module ok → replayOkWithDoms doms S.module ok i ss = .ok (M', ok') →
    H.SecRefines S { S with module := M' } ∧ OkInv M' ok'
  | S, ok, ok', i, [], M', hok, h => by
    simp only [replayOkWithDoms, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨H.SecRefines.refl S, hok⟩
  | S, ok, ok', i, s :: ss, M', hok, h => by
    simp only [replayOkWithDoms] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok h
    have h₁' : siteWithDoms doms S.module ok s = .ok (M₁, ok₁) := by
      cases hs : siteWithDoms doms S.module ok s with
      | error e => rw [hs] at h₁; cases h₁
      | ok p => rw [hs] at h₁; cases h₁; rfl
    obtain ⟨hr₁, hok₁⟩ := siteWithDoms_sound hok h₁'
    obtain ⟨hr₂, hok₂⟩ := replayOkWithDoms_sound (S := { S with module := M₁ }) hok₁ h₂
    exact ⟨hr₁.trans hr₂, hok₂⟩

/-- Soundness of `ReplaySteps`: a chain of `replayOkWithDoms` chunks refines the section and preserves `OkInv`. -/
theorem replaySteps_sound {M₀ M₁ : HModule} {ok₀ ok₁ : List String}
    (h : ReplaySteps M₀ ok₀ M₁ ok₁) :
    ∀ {S : HSection}, S.module = M₀ → OkInv M₀ ok₀ →
    H.SecRefines S { S with module := M₁ } ∧ OkInv M₁ ok₁ := by
  induction h with
  | nil M ok =>
    intro S hM hok
    subst hM
    exact ⟨H.SecRefines.refl S, hok⟩
  | step h =>
    intro S hM hok
    subst hM
    exact replayOkWithDoms_sound hok h
  | trans _ _ ih₁ ih₂ =>
    intro S hM hok
    obtain ⟨hr₁, hok₁⟩ := ih₁ hM hok
    obtain ⟨hr₂, hok₂⟩ := ih₂ (S := { S with module := _ }) rfl hok₁
    exact ⟨hr₁.trans hr₂, hok₂⟩

/-- Invariant on positional `ok : List Bool`: `M`'s function names are distinct and every `true` position
    in `ok` denotes a function in `M` satisfying `hPreWith` for some `DomTree`. -/
def OkMask (M : HModule) (ok : List Bool) : Prop :=
  (M.funcs.map (·.name)).Nodup ∧
  ∀ i f, M.funcs[i]? = some f → ok.getD i false = true → ∃ T, hPreWith f.skel T = true

private theorem findFuncIdx_spec_zero {nm : String} : ∀ {off : Nat} {fs : List HFunc} {i : Nat} {f : HFunc},
    findFuncIdx nm off fs = some (i, f) → off ≤ i ∧ fs[i - off]? = some f ∧ f.name = nm ∧ fs.find? (·.name == nm) = some f
  | _, [], _, _, h => by cases h
  | off, x :: xs, i, f, h => by
    simp only [findFuncIdx] at h
    by_cases hx : nameEq x.name nm = true
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hnm : x.name = nm := beq_iff_eq.mp (nameEq_eq x.name nm ▸ hx)
      refine ⟨Nat.le_refl _, by simp, hnm, ?_⟩
      simp [List.find?_cons, hnm]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      have hne : x.name ≠ nm := fun heq => hx (by rw [nameEq_eq, heq, beq_self_eq_true])
      obtain ⟨hle, hg, hn, hf⟩ := findFuncIdx_spec_zero h
      refine ⟨by omega, ?_, hn, ?_⟩
      · have heq : i - off = (i - (off + 1)) + 1 := by omega
        rw [heq]; exact hg
      · simp [beq_false_of_ne hne, hf]

private theorem setFuncAt_eq_update_of_nodup : ∀ {i : Nat} {f f' : HFunc} {fs : List HFunc},
    (fs.map (·.name)).Nodup → fs[i]? = some f → f'.name = f.name →
      setFuncAt i f' fs = fs.map (fun g => ([f'].find? (·.name == g.name)).getD g)
  | _, _, _, [], _, h, _ => by simp at h
  | 0, f, f', x :: xs, hnd, h, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [setFuncAt, List.map_cons, List.find?_cons, List.find?_nil, hn, beq_self_eq_true,
      Option.getD_some, List.cons.injEq, true_and]
    symm
    trans xs.map id
    · refine List.map_congr_left fun g hg => ?_
      have hne : x.name ≠ g.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hg)
      simp [beq_false_of_ne hne]
    · exact List.map_id xs
  | n + 1, f, f', x :: xs, hnd, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem : f ∈ xs := List.mem_of_getElem? h
    have hne : f'.name ≠ x.name := fun heq => hnd.1 (heq ▸ hn ▸ List.mem_map_of_mem hmem)
    simp only [setFuncAt, List.map_cons, List.find?_cons, List.find?_nil, beq_false_of_ne hne,
      Option.getD_none, List.cons.injEq, true_and]
    exact setFuncAt_eq_update_of_nodup hnd.2 h hn

private theorem getD_setBoolAt : ∀ (idx i : Nat) (v : Bool) (bs : List Bool),
    (setBoolAt idx v bs).getD i false = if i == idx ∧ idx < bs.length then v else bs.getD i false
  | _, _, _, [] => by simp [setBoolAt]
  | 0, 0, v, _ :: _ => by simp [setBoolAt]
  | 0, i + 1, v, _ :: _ => by simp [setBoolAt]
  | n + 1, 0, v, _ :: _ => by simp [setBoolAt]
  | n + 1, i + 1, v, _ :: bs => by
    simp only [setBoolAt, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.length_cons]
    have ih := getD_setBoolAt n i v bs
    simp only [List.getD_eq_getElem?_getD] at ih
    rw [ih]
    by_cases h : i = n <;> simp [h]

private theorem getElem?_setFuncAt : ∀ (idx i : Nat) (f' : HFunc) (fs : List HFunc),
    (setFuncAt idx f' fs)[i]? = if i = idx ∧ idx < fs.length then some f' else fs[i]?
  | _, _, _, [] => by simp [setFuncAt]
  | 0, 0, f', _ :: _ => by simp [setFuncAt]
  | 0, i + 1, f', _ :: _ => by simp [setFuncAt]
  | n + 1, 0, f', _ :: _ => by simp [setFuncAt]
  | n + 1, i + 1, f', _ :: fs => by
    simp only [setFuncAt, List.getElem?_cons_succ, List.length_cons, getElem?_setFuncAt n i f' fs]
    by_cases h : i = n <;> simp [h]

/-- Soundness of `ensureMaskWithDoms`: preserves `OkMask` and yields a valid `DomTree` for `h`. -/
theorem ensureMaskWithDoms_ok {doms : List (String × Steps.DomTree)} {M : HModule} {ok ok' : List Bool}
    {idx : Nat} {h : HFunc}
    (hinv : OkMask M ok) (hm : M.funcs[idx]? = some h) (he : ensureMaskWithDoms doms ok idx h = .ok ok') :
    OkMask M ok' ∧ ∃ T, hPreWith h.skel T = true := by
  unfold ensureMaskWithDoms at he
  by_cases hin : ok.getD idx false = true
  · simp only [hin, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he
    subst he
    exact ⟨hinv, hinv.2 idx h hm hin⟩
  · simp only [hin, Bool.false_eq_true, ↓reduceIte] at he
    have hupd : ∀ (hp : ∃ T, hPreWith h.skel T = true), OkMask M (setBoolAt idx true ok) := by
      intro hp
      refine ⟨hinv.1, fun i f hfi hgi => ?_⟩
      rw [getD_setBoolAt] at hgi
      by_cases hi : i = idx
      · subst hi; rw [hm] at hfi; cases hfi; exact hp
      · simp [beq_false_of_ne hi] at hgi
        exact hinv.2 i f hfi hgi
    cases hf : doms.find? (fun p => nameEq p.1 h.name) with
    | some p =>
      obtain ⟨_, T⟩ := p
      rw [hf] at he; dsimp only at he
      by_cases hp : hPreWith h.skel T = true
      · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he
        subst he
        exact ⟨hupd ⟨T, hp⟩, ⟨T, hp⟩⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at he; cases he
    | none =>
      rw [hf] at he
      by_cases hp : hPre h = true
      · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at he
        subst he
        exact ⟨hupd ⟨Steps.domTree h.skel, hp⟩, ⟨Steps.domTree h.skel, hp⟩⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at he; cases he

/-- Soundness of `siteMaskWithDoms`. -/
theorem siteMaskWithDoms_sound {doms : List (String × Steps.DomTree)} {S : HSection} {ok ok' : List Bool}
    {s : InlineSite} {M' : HModule}
    (hok : OkMask S.module ok) (h : siteMaskWithDoms doms S.module ok s = .ok (M', ok')) :
    H.SecRefines S { S with module := M' } ∧ OkMask M' ok' := by
  unfold siteMaskWithDoms at h
  cases hf : findFuncIdx s.caller 0 S.module.funcs with
  | none => rw [hf] at h; cases h
  | some p1 =>
    rcases p1 with ⟨ci, f⟩
    rw [hf] at h; dsimp only at h
    cases hg : findFuncIdx s.callee 0 S.module.funcs with
    | none => rw [hg] at h; cases h
    | some p2 =>
      rcases p2 with ⟨gi, g⟩
      rw [hg] at h; dsimp only at h
      obtain ⟨ok₁, he₁, h⟩ := bind_ok h
      obtain ⟨ok₂, he₂, h⟩ := bind_ok h
      obtain ⟨f', hr, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨_, hcg, hcn, hcf⟩ := findFuncIdx_spec_zero hf
      obtain ⟨_, hgg, hgn, hgf⟩ := findFuncIdx_spec_zero hg
      simp only [Nat.sub_zero] at hcg hgg
      obtain ⟨hok₁, Tg, hTg⟩ := ensureMaskWithDoms_ok hok hgg he₁
      obtain ⟨hok₂, Tf, hTf⟩ := ensureMaskWithDoms_ok hok₁ hcg he₂
      have hfn : f'.name = f.name := rebuild_nameW hTf hTg hr
      have hMeq : ({ S.module with funcs := setFuncAt ci f' S.module.funcs } : HModule) = S.module.update [f'] := by
        have hfs := setFuncAt_eq_update_of_nodup hok.1 hcg hfn
        unfold HModule.update
        rw [hfs]
      have hnd' : ((setFuncAt ci f' S.module.funcs).map (·.name)).Nodup := by
        rw [setFuncAt_eq_update_of_nodup hok.1 hcg hfn]
        have : ∀ (xs : List HFunc),
            (xs.map (fun g => ([f'].find? (·.name == g.name)).getD g)).map (·.name) = xs.map (·.name) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons, List.find?_cons, List.find?_nil, List.cons.injEq]
            refine ⟨?_, ih⟩
            cases hb : (f'.name == x.name)
            · simp
            · simp [beq_iff_eq.mp hb]
        rw [this]; exact hok.1
      have hsim : H.SecRefines S { S with module := S.module.update [f'] } := by
        refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang S.ctx I)) (fun _ _ => ()) (fun _ _ => rfl)
          (fun _ out out₀ hh => hh ▸ OutRefines.refl out) rfl rfl rfl rfl fun n f'' hn => ?_
        have hfunc : ∀ n, (S.module.update [f']).func? n =
            (S.module.func? n).map fun h => if h.name == f'.name then f' else h := by
          intro m
          rw [← HModule.updateF_eq]
          exact updateF_func? _ _ m
        rw [hfunc] at hn
        cases hS : S.module.func? n with
        | none => rw [hS] at hn; cases hn
        | some h₀ =>
          rw [hS] at hn
          simp only [Option.map_some, Option.some.injEq] at hn
          refine ⟨h₀, rfl, fun I => ?_⟩
          by_cases hh : h₀.name = f'.name
          · rw [ite_eq_left (by simp [hh])] at hn
            subst hn
            have : n = s.caller := by rw [← func?_name hS, hh, hfn, hcn]
            subst this
            unfold HModule.func? at hS
            rw [hcf] at hS
            cases hS
            exact rebuild_funcSimAtW hgf hTf hTg hr I
          · rw [ite_eq_right (by simpa using hh)] at hn
            subst hn
            exact FuncSim.refl (Rel.eq_fund _) _ _
      refine ⟨hMeq.symm ▸ hsim, hnd', fun i x hxi hgi => ?_⟩
      rw [getElem?_setFuncAt] at hxi
      by_cases hci : i = ci
      · subst hci
        have hlt : i < S.module.funcs.length := List.getElem?_eq_some_iff.mp hcg |>.1
        simp only [hlt, and_self, ↓reduceIte, Option.some.injEq] at hxi
        subst hxi
        by_cases hcond : (s.shape != .full || s.cont.isSome || noDanglingSuccs f') = true
        · exact rebuild_preserves_hPreWith hTf hTg hcond hr
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hgi
          rw [getD_setBoolAt] at hgi
          by_cases hoklen : i < ok₂.length
          · simp [hoklen] at hgi
          · have hnone : ok₂[i]? = none := List.getElem?_eq_none (by omega)
            simp [List.getD_eq_getElem?_getD, hnone] at hgi
      · simp only [hci, false_and, ↓reduceIte] at hxi
        have hgi2 : ok₂.getD i false = true := by
          split at hgi
          · exact hgi
          · rw [getD_setBoolAt] at hgi
            simpa [beq_false_of_ne hci] using hgi
        exact hok₂.2 i x hxi hgi2

/-- Soundness of `replayMaskWithDoms`. -/
theorem replayMaskWithDoms_sound {doms : List (String × Steps.DomTree)} :
    ∀ {S : HSection} {ok ok' : List Bool} {i : Nat} {ss : List InlineSite} {M' : HModule},
    OkMask S.module ok → replayMaskWithDoms doms S.module ok i ss = .ok (M', ok') →
    H.SecRefines S { S with module := M' } ∧ OkMask M' ok'
  | S, ok, ok', i, [], M', hok, h => by
    simp only [replayMaskWithDoms, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨H.SecRefines.refl S, hok⟩
  | S, ok, ok', i, s :: ss, M', hok, h => by
    simp only [replayMaskWithDoms] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok h
    have h₁' : siteMaskWithDoms doms S.module ok s = .ok (M₁, ok₁) := by
      cases hs : siteMaskWithDoms doms S.module ok s with
      | error _ => rw [hs] at h₁; cases h₁
      | ok p => rw [hs] at h₁; cases h₁; rfl
    obtain ⟨hr₁, hok₁⟩ := siteMaskWithDoms_sound hok h₁'
    obtain ⟨hr₂, hok₂⟩ := replayMaskWithDoms_sound (S := { S with module := M₁ }) hok₁ h₂
    exact ⟨hr₁.trans hr₂, hok₂⟩

/-- Soundness of `ReplayMaskSteps`: a chain of `replayMaskWithDoms` chunks refines the section and preserves `OkMask`. -/
theorem replayMaskSteps_sound {M₀ M₁ : HModule} {ok₀ ok₁ : List Bool}
    (h : ReplayMaskSteps M₀ ok₀ M₁ ok₁) :
    ∀ {S : HSection}, S.module = M₀ → OkMask M₀ ok₀ →
    H.SecRefines S { S with module := M₁ } ∧ OkMask M₁ ok₁ := by
  induction h with
  | nil M ok =>
    intro S hM hok
    subst hM
    exact ⟨H.SecRefines.refl S, hok⟩
  | step h =>
    intro S hM hok
    subst hM
    exact replayMaskWithDoms_sound hok h
  | trans _ _ ih₁ ih₂ =>
    intro S hM hok
    obtain ⟨hr₁, hok₁⟩ := ih₁ hM hok
    obtain ⟨hr₂, hok₂⟩ := ih₂ (S := { S with module := _ }) rfl hok₁
    exact ⟨hr₁.trans hr₂, hok₂⟩

/-! ## A section and the pass -/

/-- What `secOk` tests. -/
theorem secOk_spec {S : HSection} {L D : List HFunc} {ss : List InlineSite} (h : secOk S L D ss = true) :
    Prune.secCheck S D = true ∧ (∀ s ∈ ss, (L ++ D).any (nameEq ·.name s.caller) = true) ∧
      ∃ M, replay ((Prune.addFuncs S D).module.updateF L) [] 0 ss = .ok M ∧
        ∀ f ∈ L, ∀ f', S.module.funcN f.name = some f' → M.funcN f.name = some f' := by
  unfold secOk secWhy at h
  by_cases hp : Prune.secCheck S D = true
  swap; · simp [hp] at h
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hf : ss.find? fun s => !(L ++ D).any (nameEq ·.name s.caller) with
  | some s => rw [hf] at h; cases h
  | none =>
  rw [hf] at h
  simp only at h
  cases hr : replay ((Prune.addFuncs S D).module.updateF L) [] 0 ss with
  | error e => rw [hr] at h; cases h
  | ok M =>
  rw [hr] at h
  simp only [Option.isNone_map] at h
  refine ⟨hp, fun s hs => ?_, M, rfl, fun f hf' f' hS => ?_⟩
  · have := List.find?_eq_none.mp hf s hs
    revert this
    cases (L ++ D).any (fun x => nameEq x.name s.caller) <;> simp
  · have := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp h) f hf'
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    rw [hS] at this
    simpa using this

/-- One section: the section before the pass (the dropped functions added, the listed ones put back) is refined by the
    section after it. -/
theorem secOk_sound {S : HSection} {L D : List HFunc} {ss : List InlineSite} (h : secOk S L D ss = true) :
    H.SecRefines ((Prune.addFuncs S D).updateF L) S := by
  obtain ⟨hp, hcallers, M, hrep, hL⟩ := secOk_spec h
  have hrep' : replay ((Prune.addFuncs S D).updateF L).module [] 0 ss = .ok M := hrep
  obtain ⟨hr, hst, hgl, -, hfn⟩ := replay_sound (fun _ hn => by simp at hn) hrep'
  refine hr.trans (secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang _ I)) (fun _ _ => ()) (fun _ _ => rfl)
    (fun _ out out₀ hh => ?_) rfl rfl hst.symm hgl.symm fun n f'' hn => ⟨f'', ?_, fun I => FuncSim.refl (Rel.eq_fund _) _ _⟩)
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  · by_cases hnL : ∃ f ∈ L, f.name = n
    · obtain ⟨f, hf, rfl⟩ := hnL
      have := hL f hf f'' ((HModule.funcN_eq _ _).trans hn)
      rw [HModule.funcN_eq] at this
      exact this
    · have hnc : ∀ s ∈ ss, n ≠ s.caller := by
        intro s hs he
        obtain ⟨f, hf, hfn'⟩ := List.any_eq_true.mp (hcallers s hs)
        have hfn'' : f.name = n := by rw [he]; simpa [nameEq_eq] using hfn'
        rcases List.mem_append.mp hf with hf | hf
        · exact hnL ⟨f, hf, hfn''⟩
        · have := List.all_eq_true.mp hp f hf
          rw [hfn'', hn] at this
          cases this
      rw [hfn n hnc]
      show ((Prune.addFuncs S D).module.updateF L).func? n = some f''
      rw [HModule.updateF_eq, HModule.update_func?]
      have hadd : (Prune.addFuncs S D).module.func? n = some f'' := by
        unfold HModule.func? Prune.addFuncs
        simp only
        rw [List.find?_append]
        unfold HModule.func? at hn
        rw [hn]
        rfl
      rw [hadd]
      simp only [Option.map_some, Option.some.injEq]
      have hn' := func?_name hn
      rw [List.find?_eq_none.mpr]
      · rfl
      · intro f hf he
        exact hnL ⟨f, hf, by rw [← hn']; simpa using he⟩

/-- `secWhy` reads a section through its module only. -/
theorem secWhy_congr {S S' : HSection} (h : S.module = S'.module) (L D : List HFunc) (ss : List InlineSite) :
    secWhy S L D ss = secWhy S' L D ss := by
  unfold secWhy Prune.secCheck Prune.addFuncs
  rw [h]

/-- The pass: the object before it is refined by the object after it. -/
theorem stepOk_sound {h : H.Object} {c : Group.Step} (hc : (stepWhy h c).isNone = true) :
    ObjRefines (c.apply Changed.before h) h := by
  rcases c with ⟨steps, D, A⟩ | r
  · rcases steps with _ | ⟨s, _ | ⟨s', rest⟩⟩
    · simp [stepWhy] at hc
    · simp only [stepWhy] at hc
      by_cases hA : A.isEmpty = true
      swap; · simp [hA] at hc
      by_cases hk : s.kind = "inline"
      swap; · simp [hA, hk] at hc
      simp only [hA, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at hc
      cases hr : secWhy h.runtime s.changed.runtime D.runtime s.facts.sites with
      | some r => rw [hr] at hc; cases hc
      | none =>
      rw [hr] at hc
      simp only at hc
      have hi : secWhy h.init s.changed.init D.init s.facts.sites = none := by
        by_cases heq : (decide (h.init.module = h.runtime.module) && decide (s.changed.init = s.changed.runtime) &&
            decide (D.init = D.runtime)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
          obtain ⟨⟨hm, hl⟩, hd⟩ := heq
          rw [secWhy_congr hm, hl, hd, hr]
        · rw [if_neg heq] at hc
          simpa using hc
      show ObjRefines (Changed.before ⟨[s], D, A⟩ h) h
      simp only [Changed.before, Clone.Added.before_of_isEmpty hA, subsBefore, Pre.Changed.before,
        Prune.Dropped.before]
      exact ObjRefines.of_secs (secOk_sound (ss := s.facts.sites) (by simp [secOk, hi]))
        (secOk_sound (ss := s.facts.sites) (by simp [secOk, hr]))
    · simp [stepWhy] at hc
  · simp [stepWhy] at hc

/-- The checker of the `inline` pass, the entry of `ModOpt.table`. -/
def passCheck : PassCheck where
  name := "inline"
  check h c := (stepWhy h c).isNone
  soundIf _ _ _ _ hc := (stepOk_sound hc).toQ
  globalsRead {h c _ _} _ hr := by
    cases c with
    | unread _ => exact hr
    | step c => exact subsBefore_globalsRead c.steps hr
  why h c := (stepWhy h c).map fun (sec, r) => ("inline", sec, r)

end Fe.Sonatina.Stage3.Place.Inline
