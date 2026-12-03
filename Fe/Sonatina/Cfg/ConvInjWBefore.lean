import Fe.Sonatina.Cfg.ConvInjW

/-!
# Calls that freeze before the call site's allocations; pairing blocks (`s3/s4b`)

Additive lemmas for a pass whose call sites allocate blocks for the callee (`obj_byval_abi`: a hidden
output and a copy of each by-value argument), and whose callee may pair such a block with one of its own.

* `injW_call_conv_before` is `injW_call_conv` with the caller freezing its blocks `S` at the state
  `st'₀` before the allocations of the call site, not at the state of the call: the watermark `nL` is
  then the block count of `st'₀`, so the callee's world may pair the new blocks (`InjW.le.sep`).
  `StRelW.freeze_before` gives the states related at that world.
* `StRelW.allocObj_left`, `StRelW.allocObj_right`: only one run allocates an object.
* `StRelW.pair_unmapped`: two existing blocks of related contents, one of each run, at or above the
  watermarks and in no pair, are paired.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## Allocating one object -/

theorem StRel.allocObj_left {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ (st'.allocObj n addr fresh) st := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h1 := hs.lt_left hxy
  exact ⟨blk', blk, by rw [H.allocObj_get?, ite_eq_right (by omega)]; exact h', h, hb⟩

theorem StRel.allocObj_right {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) (n addr : Nat)
    (fresh : List UInt8) : StRel ρ st' (st.allocObj n addr fresh) := by
  refine ⟨hs.world, hs.heapReq, fun {x' y} hxy => ?_⟩
  obtain ⟨blk', blk, h', h, hb⟩ := hs.blocks hxy
  have h2 := hs.lt_right hxy
  exact ⟨blk', blk, h', by rw [H.allocObj_get?, ite_eq_right (by omega)]; exact h, hb⟩

/-- Only the output allocates an object: the new block is above the watermark, unmapped and not frozen,
    and the states stay related at the same world. -/
theorem StRelW.allocObj_left {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (n addr : Nat)
    (fresh : List UInt8) :
    StRelW w (st'.allocObj n addr fresh) st ∧ w.nL ≤ st'.blocks.size ∧
      w.inj.map st'.blocks.size = none ∧ w.priv st'.blocks.size = none :=
  ⟨{ base := hs.base.allocObj_left n addr fresh
     nL_le := by
       have := hs.nL_le
       have := H.allocObj_size st' n addr fresh
       omega
     nR_le := hs.nR_le
     priv_ok := fun {b' blk'} h => by
       obtain ⟨hn, hbl⟩ := hs.priv_ok h
       refine ⟨hn, ?_⟩
       rw [H.allocObj_get?, ite_eq_right]
       · exact hbl
       · intro e
         rw [e, Array.getElem?_eq_none (Nat.le_refl _)] at hbl
         cases hbl },
   hs.nL_le, hs.dom_fresh, hs.priv_fresh⟩

/-- Only the input allocates an object: the new block is above the watermark and no output block maps to
    it, and the states stay related at the same world. -/
theorem StRelW.allocObj_right {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (n addr : Nat)
    (fresh : List UInt8) :
    StRelW w st' (st.allocObj n addr fresh) ∧ w.nR ≤ st.blocks.size ∧
      ∀ x', w.inj.map x' ≠ some st.blocks.size :=
  ⟨{ base := hs.base.allocObj_right n addr fresh
     nL_le := hs.nL_le
     nR_le := by
       have := hs.nR_le
       have := H.allocObj_size st n addr fresh
       omega
     priv_ok := hs.priv_ok },
   hs.nR_le, hs.rng_fresh⟩

/-! ## Pairing two existing blocks -/

/-- Two existing blocks, one of the output and one of the input, at or above the watermarks and in no
    pair, whose contents are related, are paired: the world grows by the pair, the states stay related. -/
theorem StRelW.pair_unmapped {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b' b : Nat}
    {blk' blk : H.MemBlock} (hb' : st'.blocks[b']? = some blk') (hb : st.blocks[b]? = some blk)
    (hL : w.nL ≤ b') (hR : w.nR ≤ b) (hdom : w.inj.map b' = none)
    (hrng : ∀ x', w.inj.map x' ≠ some b) (hpriv : w.priv b' = none)
    (hrel : BlockRel w.inj blk' blk) :
    ∃ w₁, InjW.le w w₁ ∧ StRelW w₁ st' st ∧ w₁.priv = w.priv ∧ w₁.nL = w.nL ∧ w₁.nR = w.nR ∧
      w₁.inj.map b' = some b ∧ ValRel w₁.inj (.ptr b' 0) (.ptr b 0) ∧
      ∀ x, x ≠ b' → w₁.inj.map x = w.inj.map x := by
  have hle := Inj.le_extend w.inj b' b hdom hrng
  have hm : (w.inj.extend b' b hdom hrng).map b' = some b := by
    rw [Inj.extend_map, ite_eq_left rfl]
  refine ⟨{ w with inj := w.inj.extend b' b hdom hrng }, ⟨Nat.le_refl _, Nat.le_refl _, hle, ?_, fun h => h⟩,
    ⟨⟨hs.base.world, hs.base.heapReq, fun {x' y} hxy => ?_⟩, hs.nL_le, hs.nR_le, fun {p blk₀} h => ?_⟩,
    rfl, rfl, rfl, hm, .ptr hm, fun x hx => ?_⟩
  · intro x y h1 h0
    have h1' : (w.inj.extend b' b hdom hrng).map x = some y := h1
    rw [Inj.extend_map] at h1'
    by_cases hx : x = b'
    · rw [ite_eq_left hx] at h1'
      obtain rfl := Option.some.inj h1'
      subst hx
      exact ⟨hL, hR⟩
    · rw [ite_eq_right hx, h0] at h1'
      cases h1'
  · have hxy' : (w.inj.extend b' b hdom hrng).map x' = some y := hxy
    rw [Inj.extend_map] at hxy'
    by_cases hx : x' = b'
    · rw [ite_eq_left hx] at hxy'
      obtain rfl := Option.some.inj hxy'
      subst hx
      exact ⟨blk', blk, hb', hb, hrel.mono hle⟩
    · rw [ite_eq_right hx] at hxy'
      obtain ⟨k', k, h', h, hr⟩ := hs.base.blocks hxy'
      exact ⟨k', k, h', h, hr.mono hle⟩
  · obtain ⟨hn, hbl⟩ := hs.priv_ok h
    refine ⟨?_, hbl⟩
    show (w.inj.extend b' b hdom hrng).map p = none
    rw [Inj.extend_map]
    by_cases hp : p = b'
    · subst hp
      rw [hpriv] at h
      cases h
    · rw [ite_eq_right hp]
      exact hn
  · show (w.inj.extend b' b hdom hrng).map x = w.inj.map x
    rw [Inj.extend_map, ite_eq_right hx]

/-! ## A call that froze before the call site's allocations -/

/-- The states of a call, with the caller's `S` frozen at the state before the call site's allocations
    `st'₀`: related at that world, if the allocations kept the blocks of `S` and none was lost. -/
theorem StRelW.freeze_before {w : InjW} {st'₀ st' st : H.State} (hs₀ : StRelW w st'₀ st)
    (hs : StRelW w st' st) {S : List Nat}
    (hS : ∀ b' ∈ S, b' < st'₀.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    (hle : st'₀.blocks.size ≤ st'.blocks.size)
    (hsame : ∀ b' ∈ S, st'.blocks[b']? = st'₀.blocks[b']?) :
    StRelW (w.freeze st'₀ st S) st' st := by
  have hp : ∀ b', (w.freeze st'₀ st S).priv b' = if b' ∈ S then st'₀.blocks[b']? else w.priv b' :=
    fun _ => rfl
  refine ⟨hs.base, hle, Nat.le_refl _, fun {p blk₀} h => ?_⟩
  rw [hp] at h
  by_cases hm : p ∈ S
  · rw [ite_eq_left hm] at h
    exact ⟨(hS p hm).2.1, (hsame p hm).trans h⟩
  · rw [ite_eq_right hm] at h
    exact hs.priv_ok h

/-- What a caller that froze `S` at `st₀'` learns of a call through the convention `k` that returned
    (`CallResConv` with the freezing state `st₀'`). -/
def CallResConvAt {c' c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    (k : Conv (Rel2.injWWith c' c I env)) (w : InjW) (S : List Nat) (st₀' : H.State)
    (cl : Call (HLang c' I) (HLang c I)) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ ρ₁, InjW.le (w.freeze st₀' cl.st S) ρ₁ ∧
      k.rv (w.freeze st₀' cl.st S) ρ₁ cl ⟨vs₁', st₁', vs₁, st₁⟩ ∧
      InjW.le w (ρ₁.unfreeze w) ∧ (ρ₁.unfreeze w).priv = w.priv ∧
      StRelW (ρ₁.unfreeze w) st₁' st₁ ∧
      (∀ b', b' < st₀'.blocks.size → w.inj.map b' = none → ρ₁.inj.map b' = none) ∧
      (∀ b, b < cl.st.blocks.size → (∀ x', w.inj.map x' ≠ some b) →
        ∀ x', ρ₁.inj.map x' ≠ some b) ∧
      ∀ b' ∈ S, st₁'.blocks[b']? = st₀'.blocks[b']? ∧ ρ₁.inj.map b' = none
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- `injW_call_conv` for a caller whose call site allocated blocks after the state `st'₀`: its `S` is
    frozen there, so the new blocks are above the callee's watermark. -/
theorem injW_call_conv_before {c' c : H.Ctx} {I : ExecutionEnv}
    {env : InjW → H.HEnv → H.HEnv → Prop}
    {K : String → Conv (Rel2.injWWith c' c I env)} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)} (hC : CallLeConv K C' C) {w : InjW} {st'₀ st' st : H.State}
    (hs₀ : StRelW w st'₀ st) {S : List Nat}
    (hS : ∀ b' ∈ S, b' < st'₀.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    {g : String} {vs' vs : List H.Val}
    (hpre : (K g).pre (w.freeze st'₀ st S) ⟨vs', st', vs, st⟩)
    {o' : (HLang c' I).FO} (hc : C' g vs' st' o') :
    ∃ o, C g vs st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨
      CallResConvAt (K g) w S st'₀ ⟨vs', st', vs, st⟩ o' o) := by
  obtain ⟨o, ho, hr⟩ := hC g _ ⟨vs', st', vs, st⟩ o' hpre hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨ρ₁, hle₁, hs₁, hrv⟩ := hr
      obtain ⟨hle₂, hs₂, hfin⟩ := hs₀.unfreeze hS hle₁ hs₁
      exact ⟨ρ₁, hle₁, hrv, hle₂, rfl, hs₂, fun b' hb hn => InjW.le.unmapped_left hle₁ hb hn,
        fun b hb hn => InjW.le.unmapped_right hle₁ hb hn, hfin⟩
    | halt x => exact hr.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt x => exact hr

end Fe.Sonatina.Cfg
