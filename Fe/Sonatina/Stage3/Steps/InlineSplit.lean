import Fe.Sonatina.Stage3.Steps.ModOpt

/-!
# A kernel instance of `ModOpt.check` in parts (`s4/inline`)

One `decide +kernel` of `ModOpt.check` keeps every intermediate value alive for the whole declaration: FeConstant's
record at `Inline, DeadFuncElim` (77 sites) takes 359 s and 24 GB in one theorem, about 130 s and 7 GB in one theorem per
site.  These equations split an instance into declarations that compose by rewriting; the checker is unchanged.

- `replayOk`: `replay` that also returns the names `ensure` accepted; `replayOk_append` composes two runs, and
  `replay_of_replayOk` gives `replay`'s result.
- `secWhy_of_replay`, `stepWhy_of`, `passOk_inline`: an inline pass is accepted given its replay's result and the checks
  around it.
- `checkFrom_cons_of`, `check_of_checkFrom`: the record is accepted given each pass accepted at the object after it.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.Early.Head Fe.Sonatina.Stage3.Place.Group
open OptFacts (InlineSite)

/-- `replay`, with the names `ensure` has accepted after the sites. -/
def replayOk : HModule → List String → Nat → List InlineSite → Except String (HModule × List String)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (site M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayOk M' ok' (i + 1) ss

theorem replay_of_replayOk : ∀ {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite} {M' : HModule}
    {ok' : List String}, replayOk M ok i ss = .ok (M', ok') → replay M ok i ss = .ok M'
  | M, ok, i, [], M', ok', h => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayOk] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok h
    simp only [replay, h₁]
    exact replay_of_replayOk h₂

theorem replayOk_append : ∀ {M : HModule} {ok : List String} {i : Nat} {xs : List InlineSite} {M₁ : HModule}
    {ok₁ : List String}, replayOk M ok i xs = .ok (M₁, ok₁) →
      ∀ ys, replayOk M ok i (xs ++ ys) = replayOk M₁ ok₁ (i + xs.length) ys
  | M, ok, i, [], M₁, ok₁, h, ys => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | M, ok, i, s :: xs, M₁, ok₁, h, ys => by
    simp only [replayOk] at h
    obtain ⟨⟨M₂, ok₂⟩, h₁, h₂⟩ := bind_ok h
    simp only [List.cons_append, replayOk, h₁, List.length_cons]
    show replayOk M₂ ok₂ (i + 1) (xs ++ ys) = replayOk M₁ ok₁ (i + (xs.length + 1)) ys
    rw [replayOk_append h₂ ys, show i + 1 + xs.length = i + (xs.length + 1) by omega]

/-- `secWhy` has nothing to say, given the replay's result and the checks around it. -/
theorem secWhy_of_replay {S : HSection} {L D : List HFunc} {ss : List InlineSite} {Mf : HModule}
    (h₁ : Prune.secCheck S D = true) (h₂ : ss.find? (fun s => !(L ++ D).any (nameEq ·.name s.caller)) = none)
    (h₃ : replay ((Prune.addFuncs S D).module.updateF L) [] 0 ss = .ok Mf)
    (h₄ : L.find? (fun f => !(S.module.funcN f.name).all fun f' => decide (Mf.funcN f.name = some f')) = none) :
    secWhy S L D ss = none := by
  simp only [secWhy, h₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h₂, h₃, h₄, Option.map_none]

/-- An inline pass whose two sections are one has nothing to say, given the runtime section's `secWhy`. -/
theorem stepWhy_of (h : H.Object) {s : Sub} {D : Prune.Dropped} {A : Clone.Added} (hA : A.isEmpty = true)
    (hk : s.kind = "inline") (hr : secWhy h.runtime s.changed.runtime D.runtime s.facts.sites = none)
    (hi : (decide (h.init.module = h.runtime.module) && decide (s.changed.init = s.changed.runtime) &&
      decide (D.init = D.runtime)) = true) :
    stepWhy h (.step ⟨[s], D, A⟩) = none := by
  simp only [stepWhy, hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk, bne_self_eq_false, hr, hi]

/-- The enabled checker of the name `inline` is the inliner's. -/
theorem table_inline : ModOpt.table.find? (·.name == "inline") = some passCheck := rfl

/-- A pass named `inline` whose step `stepWhy` has nothing to say about is accepted. -/
theorem passOk_inline {h : H.Object} {p : ModOpt.Pass} (hn : p.name = "inline") (hw : stepWhy h p.step = none) :
    ModOpt.passOk h p = true := by
  simp only [ModOpt.passOk, hn, table_inline, Bool.or_eq_true]
  exact .inr (by simp [passCheck, hw])

/-- One more pass accepted at the object `checkFrom` found after it. -/
theorem checkFrom_cons_of {p : ModOpt.Pass} {ps : ModOpt.Rec} {h hb : H.Object} (hc : ModOpt.checkFrom ps h = some hb)
    (hp : ModOpt.passOk hb p = true) : ModOpt.checkFrom (p :: ps) h = some (p.step.apply Changed.before hb) := by
  simp [ModOpt.checkFrom, hc, hp]

/-- The record is accepted, given the entries, the objects from the end back and the selection at the start. -/
theorem check_of_checkFrom {U M : Select.Handover} {mo : ModOpt.Rec} {si sr : List (String × Nat × Nat)}
    {top : H.Object} (hi : U.initEntry = M.initEntry) (hr : U.runtimeEntry = M.runtimeEntry)
    (hc : ModOpt.checkFrom mo (ModOpt.objOf M si sr) = some top)
    (hs : Select.check U.module U.initEntry U.runtimeEntry top = true) : ModOpt.check U M mo si sr = true := by
  have hs' : Select.check U.module M.initEntry M.runtimeEntry top = true := hi ▸ hr ▸ hs
  simp [ModOpt.check, hi, hr, hc, hs']

end Fe.Sonatina.Stage3.Place.Inline
