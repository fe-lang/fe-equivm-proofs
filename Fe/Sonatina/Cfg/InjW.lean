import Fe.Sonatina.Cfg.InjH

/-!
# A block injection with private blocks (`s3/injw/BRIEF.md`, review 53 Part 2)

`Cfg/InjH.lean` relates two H runs by a partial bijection `Inj` of block ids.  An output block
outside its domain (a slot a pass adds) is unrelated, but nothing says what a `call` does to it: the
callee's world extension could map it, and nothing states that its contents are unchanged.  `InjW`
adds that, as a world of the same `Rel` (`Cfg/Sem.lean`), with no change to `Sem`, `Sim`, `HInst` or
`InjH`.

* `nL`, `nR`: watermarks on the block ids of the output and the input.  A world extension
  (`InjW.le`) adds a pair to the injection only at or above both watermarks of the smaller world
  (separation).  Blocks of the output below `nL` that are unmapped stay unmapped, and blocks of
  the input below `nR` that no output block maps to stay out of the range, under every extension,
  so a callee never reaches them: the left one serves output-only blocks (legalization slots,
  S11a's scratch block), the right one input-only blocks (dead slots).
* `priv`: the output-only blocks frozen with their exact contents.  An extension keeps them frozen,
  and `StRelW` says the output state holds those contents, so the contents are what they were when
  the block was frozen at any later world.  The callee's own frozen blocks come and go inside it.

`StRelW` is `StRel` plus the watermark bounds and the frozen blocks.  `fundInjW` is the fundamental
law of `Rel.injW`; `hstep_relW` and `hterm_relW` are its statement and terminator cases for any
environment relation, and `hstep_relW_frame` the statement case with what a pass that holds slots
needs besides (the unmapped blocks unchanged and still unmapped, the frozen blocks kept).  A
terminator keeps the state, so its relation is `stepTerm_rel` of `InjH` at the same world.
`injW_call` is the one lemma a pass calls at a `call`: it freezes the slots the pass names, applies
the hypothesis `CallLe`, and restores the caller's frozen blocks.  `secRefinesH_refl_injW` is the
identity instance.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## The world -/

/-- A world: the block injection of `InjH`, watermarks of the output's and the input's block ids,
    and the frozen output-only blocks with their contents. -/
structure InjW where
  inj : Inj
  nL : Nat
  nR : Nat
  priv : Nat → Option H.MemBlock

/-- The world of two empty states. -/
def InjW.empty : InjW where
  inj := .empty
  nL := 0
  nR := 0
  priv _ := none

/-- World extension: the watermarks grow, the injection grows only by pairs at or above both
    watermarks (separation), and every frozen block stays frozen with its contents. -/
structure InjW.le (w₁ w₂ : InjW) : Prop where
  nL : w₁.nL ≤ w₂.nL
  nR : w₁.nR ≤ w₂.nR
  inj : Inj.le w₁.inj w₂.inj
  sep : ∀ {b' b : Nat}, w₂.inj.map b' = some b → w₁.inj.map b' = none → w₁.nL ≤ b' ∧ w₁.nR ≤ b
  priv : ∀ {b' : Nat} {blk' : H.MemBlock}, w₁.priv b' = some blk' → w₂.priv b' = some blk'

theorem InjW.le_refl (w : InjW) : InjW.le w w where
  nL := Nat.le_refl _
  nR := Nat.le_refl _
  inj := Inj.le_refl _
  sep h₂ h₁ := by rw [h₁] at h₂; cases h₂
  priv h := h

theorem InjW.le_trans {w₁ w₂ w₃ : InjW} (h₁ : InjW.le w₁ w₂) (h₂ : InjW.le w₂ w₃) :
    InjW.le w₁ w₃ where
  nL := Nat.le_trans h₁.nL h₂.nL
  nR := Nat.le_trans h₁.nR h₂.nR
  inj := Inj.le_trans h₁.inj h₂.inj
  sep {b' b} h3 h1 := by
    cases h : w₂.inj.map b' with
    | some b₂ =>
      have h3' := h₂.inj b' b₂ h
      rw [h3] at h3'
      obtain rfl := Option.some.inj h3'
      exact h₁.sep h h1
    | none =>
      have := h₂.sep h3 h
      exact ⟨Nat.le_trans h₁.nL this.1, Nat.le_trans h₁.nR this.2⟩
  priv h := h₂.priv (h₁.priv h)

/-- A block of the output below the watermark that is unmapped stays unmapped. -/
theorem InjW.le.unmapped_left {w w' : InjW} (h : InjW.le w w') {b' : Nat} (hb : b' < w.nL)
    (hn : w.inj.map b' = none) : w'.inj.map b' = none := by
  cases hm : w'.inj.map b' with
  | none => rfl
  | some b => have := (h.sep hm hn).1; omega

/-- A block of the input below the watermark that no output block maps to stays out of the
    range. -/
theorem InjW.le.unmapped_right {w w' : InjW} (h : InjW.le w w') {b : Nat} (hb : b < w.nR)
    (hn : ∀ x', w.inj.map x' ≠ some b) : ∀ x', w'.inj.map x' ≠ some b := by
  intro x' hx
  cases hm : w.inj.map x' with
  | some y =>
    have := h.inj x' y hm
    rw [hx] at this
    exact hn x' (by rw [hm, Option.some.inj this])
  | none => have := (h.sep hx hm).2; omega

/-- Values related at a world are related at an extension. -/
theorem InjW.le.val {w w' : InjW} (h : InjW.le w w') {v' v : H.Val} (hv : ValRel w.inj v' v) :
    ValRel w'.inj v' v := hv.mono h.inj

theorem InjW.le.vals {w w' : InjW} (h : InjW.le w w') {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel w.inj) vs' vs) : List.Forall₂ (ValRel w'.inj) vs' vs :=
  hv.imp fun _ _ h' => h'.mono h.inj

/-- Environments related at a world are related at an extension. -/
theorem InjW.le.env {w w' : InjW} (h : InjW.le w w') {e' e : H.HEnv} (he : EnvRel w.inj e' e) :
    EnvRel w'.inj e' e := he.mono h.inj

/-! ## States -/

/-- Related states at a world: `StRel` of its injection, the watermarks within the block counts,
    and every frozen block unmapped and holding the contents it was frozen with. -/
structure StRelW (w : InjW) (st' st : H.State) : Prop where
  base : StRel w.inj st' st
  nL_le : w.nL ≤ st'.blocks.size
  nR_le : w.nR ≤ st.blocks.size
  priv_ok : ∀ {b' : Nat} {blk' : H.MemBlock}, w.priv b' = some blk' →
    w.inj.map b' = none ∧ st'.blocks[b']? = some blk'

theorem StRelW.init (w : World) : StRelW InjW.empty (H.State.init w) (H.State.init w) where
  base := StRel.init w
  nL_le := Nat.le_refl _
  nR_le := Nat.le_refl _
  priv_ok h := by cases h

namespace StRelW

variable {w : InjW} {st' st : H.State}

theorem dom_fresh (hs : StRelW w st' st) : w.inj.map st'.blocks.size = none := hs.base.dom_fresh

theorem rng_fresh (hs : StRelW w st' st) : ∀ x', w.inj.map x' ≠ some st.blocks.size :=
  hs.base.rng_fresh

/-- The id the output's next block gets is not frozen. -/
theorem priv_fresh (hs : StRelW w st' st) : w.priv st'.blocks.size = none := by
  cases h : w.priv st'.blocks.size with
  | none => rfl
  | some blk =>
    have := (hs.priv_ok h).2
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at this
    cases this

/-- A frozen block is not in the domain of the injection. -/
theorem priv_ne_dom (hs : StRelW w st' st) {p' d' d : Nat} {blk' : H.MemBlock}
    (hp : w.priv p' = some blk') (hd : w.inj.map d' = some d) : d' ≠ p' := by
  rintro rfl
  rw [(hs.priv_ok hp).1] at hd
  cases hd

end StRelW

/-! ## What a step keeps of the blocks -/

/-- `st₁` has the size of `st` and the blocks of `st` that satisfy `U`. -/
def BlockFrame (U : Nat → Prop) (st st₁ : H.State) : Prop :=
  st₁.blocks.size = st.blocks.size ∧ ∀ b, U b → st₁.blocks[b]? = st.blocks[b]?

theorem BlockFrame.refl (U : Nat → Prop) (st : H.State) : BlockFrame U st st :=
  ⟨rfl, fun _ _ => rfl⟩

theorem BlockFrame.trans {U : Nat → Prop} {st₁ st₂ st₃ : H.State} (h₁ : BlockFrame U st₁ st₂)
    (h₂ : BlockFrame U st₂ st₃) : BlockFrame U st₁ st₃ :=
  ⟨h₂.1.trans h₁.1, fun b hb => (h₂.2 b hb).trans (h₁.2 b hb)⟩

theorem BlockFrame.world (U : Nat → Prop) (st : H.State) (w : World) :
    BlockFrame U st { st with world := w } :=
  ⟨rfl, fun _ _ => rfl⟩

/-- A write to a range outside `U` keeps the size and the blocks of `U`. -/
theorem BlockFrame.write (U : Nat → Prop) (st : H.State) {r : H.Range} (cs : List H.MByte)
    (h : ∀ d o, r = .at d o → ¬ U d) : BlockFrame U st (st.write r cs) := by
  cases r with
  | empty => exact BlockFrame.refl U st
  | «at» d o =>
    refine ⟨H.write_blocks_size st d o cs, fun b hb => ?_⟩
    have hbd : b ≠ d := fun e => h d o rfl (e ▸ hb)
    rw [H.write_blocks_get?]
    cases st.blocks[b]? <;> simp [hbd]

theorem BlockFrame.writeBytes (U : Nat → Prop) (st : H.State) {r : H.Range} (bs : ByteArray)
    (h : ∀ d o, r = .at d o → ¬ U d) : BlockFrame U st (st.writeBytes r bs) :=
  BlockFrame.write U st _ h

/-- The output's blocks that are unmapped. -/
def InjW.Unm (w : InjW) (b : Nat) : Prop := w.inj.map b = none

/-- Related states stay related after a step that keeps the output's block count and the contents
    of its unmapped blocks (the frozen ones among them), and the input's block count. -/
theorem StRelW.of_frame {w : InjW} {st' st st₁' st₁ : H.State} (hs : StRelW w st' st)
    (hb : StRel w.inj st₁' st₁) (hf' : BlockFrame w.Unm st' st₁')
    (hf : BlockFrame (fun _ => False) st st₁) : StRelW w st₁' st₁ where
  base := hb
  nL_le := hf'.1 ▸ hs.nL_le
  nR_le := hf.1 ▸ hs.nR_le
  priv_ok {b' blk'} h := by
    obtain ⟨hn, hbl⟩ := hs.priv_ok h
    exact ⟨hn, (hf'.2 b' hn).trans hbl⟩

/-! ## Writes -/

theorem StRelW.write_mapped {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    {r' r : H.Range} (hr : RangeRel w.inj r' r) {cs' cs : List H.MByte}
    (hcs : List.Forall₂ (MByteRel w.inj) cs' cs) :
    StRelW w (st'.write r' cs') (st.write r cs) :=
  hs.of_frame (hs.base.write hr hcs)
    (BlockFrame.write _ st' _ fun d o h hn => by
      subst h
      cases hr with
      | «at» hm => rw [InjW.Unm, hm] at hn; cases hn)
    (BlockFrame.write _ st _ fun _ _ _ h => h)

/-- A write into an output block that is neither mapped nor frozen. -/
theorem StRelW.write_unmapped_left {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    {b' : Nat} (hb : w.inj.map b' = none) (hp : w.priv b' = none) (o : Nat)
    (cs : List H.MByte) : StRelW w (st'.write (.at b' o) cs) st where
  base := hs.base.write_unmapped_left hb o cs
  nL_le := by rw [H.write_blocks_size]; exact hs.nL_le
  nR_le := hs.nR_le
  priv_ok {x blk'} h := by
    obtain ⟨hn, hbl⟩ := hs.priv_ok h
    have hx : x ≠ b' := by rintro rfl; rw [hp] at h; cases h
    refine ⟨hn, ?_⟩
    rw [H.write_blocks_get?, hbl]
    simp [hx]

/-- A write into an input block that no output block maps to. -/
theorem StRelW.write_unmapped_right {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    {b : Nat} (hb : ∀ x', w.inj.map x' ≠ some b) (o : Nat) (cs : List H.MByte) :
    StRelW w st' (st.write (.at b o) cs) where
  base := hs.base.write_unmapped_right hb o cs
  nL_le := hs.nL_le
  nR_le := by rw [H.write_blocks_size]; exact hs.nR_le
  priv_ok := hs.priv_ok

/-! ## Allocation -/

/-- Only the output allocates a block: the new block is above the watermark, unmapped and not
    frozen, and the states stay related at the same world. -/
theorem StRelW.alloc_left {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (k : H.BlockKind)
    (n addr : Nat) (fresh : List UInt8) :
    StRelW w (st'.alloc k n addr fresh) st ∧ w.nL ≤ st'.blocks.size ∧
      w.inj.map st'.blocks.size = none ∧ w.priv st'.blocks.size = none :=
  ⟨{ base := hs.base.alloc_left k n addr fresh
     nL_le := by
       have := hs.nL_le
       have : (st'.alloc k n addr fresh).blocks.size = st'.blocks.size + 1 := by
         simp [H.State.alloc]
       omega
     nR_le := hs.nR_le
     priv_ok := fun {b' blk'} h => by
       obtain ⟨hn, hbl⟩ := hs.priv_ok h
       refine ⟨hn, ?_⟩
       rw [H.alloc_get?, ite_eq_right]
       · exact hbl
       · intro e
         rw [e, Array.getElem?_eq_none (Nat.le_refl _)] at hbl
         cases hbl },
   hs.nL_le, hs.dom_fresh, hs.priv_fresh⟩

/-- Only the input allocates a block: the new block is above the watermark and no output block
    maps to it, and the states stay related at the same world. -/
theorem StRelW.alloc_right {w : InjW} {st' st : H.State} (hs : StRelW w st' st) (k : H.BlockKind)
    (n addr : Nat) (fresh : List UInt8) :
    StRelW w st' (st.alloc k n addr fresh) ∧ w.nR ≤ st.blocks.size ∧
      ∀ x', w.inj.map x' ≠ some st.blocks.size :=
  ⟨{ base := hs.base.alloc_right k n addr fresh
     nL_le := hs.nL_le
     nR_le := by
       have := hs.nR_le
       have : (st.alloc k n addr fresh).blocks.size = st.blocks.size + 1 := by
         simp [H.State.alloc]
       omega
     priv_ok := hs.priv_ok },
   hs.nR_le, hs.rng_fresh⟩

/-- `w` with the pair of the next block ids of the output and the input. -/
def InjW.extend (w : InjW) {st' st : H.State} (hs : StRelW w st' st) : InjW :=
  { w with inj := w.inj.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh }

/-- The pair of the next block ids keeps the frozen blocks. -/
theorem InjW.extend_priv {w : InjW} {st' st : H.State} (hs : StRelW w st' st) :
    (w.extend hs).priv = w.priv := rfl

/-- Output blocks that exist and are unmapped stay unmapped in `w.extend hs`. -/
theorem StRelW.extend_unmapped_left {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b' : Nat}
    (hb : b' < st'.blocks.size) (hn : w.inj.map b' = none) : (w.extend hs).inj.map b' = none := by
  show (w.inj.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh).map b' = none
  rw [Inj.extend_map, ite_eq_right (by omega)]
  exact hn

/-- Input blocks that exist and are outside the range stay outside it in `w.extend hs`. -/
theorem StRelW.extend_unmapped_right {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {b : Nat}
    (hb : b < st.blocks.size) (hn : ∀ x', w.inj.map x' ≠ some b) :
    ∀ x', (w.extend hs).inj.map x' ≠ some b := by
  intro x' hx
  have hx' : (w.inj.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh).map x' =
      some b := hx
  rw [Inj.extend_map] at hx'
  by_cases e : x' = st'.blocks.size
  · rw [ite_eq_left e] at hx'
    have := Option.some.inj hx'
    omega
  · rw [ite_eq_right e] at hx'
    exact hn x' hx'

/-- Both runs allocate a block of the same size, address word and bytes: the world grows by the pair
    of the new ids, at or above both watermarks (`w.extend hs`). -/
theorem StRelW.alloc_both {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    (k' k : H.BlockKind) (n addr : Nat) (fresh : List UInt8) :
    InjW.le w (w.extend hs) ∧
      StRelW (w.extend hs) (st'.alloc k' n addr fresh) (st.alloc k n addr fresh) ∧
      ValRel (w.extend hs).inj (.ptr st'.blocks.size 0) (.ptr st.blocks.size 0) := by
  obtain ⟨hle, hst, hptr⟩ := hs.base.alloc_both k' k n addr fresh
  have hL : (st'.alloc k' n addr fresh).blocks.size = st'.blocks.size + 1 := by
    simp [H.State.alloc]
  have hR : (st.alloc k n addr fresh).blocks.size = st.blocks.size + 1 := by
    simp [H.State.alloc]
  have hL' := hs.nL_le
  have hR' := hs.nR_le
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, hle, fun {b' b} h h0 => ?_, fun h => h⟩,
    ⟨hst, by show w.nL ≤ _; omega, by show w.nR ≤ _; omega, fun {b' blk'} h => ?_⟩, hptr⟩
  · have h' : (w.inj.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh).map b' =
        some b := h
    rw [Inj.extend_map] at h'
    by_cases hb : b' = st'.blocks.size
    · rw [ite_eq_left hb] at h'
      obtain rfl := Option.some.inj h'
      subst hb
      exact ⟨hs.nL_le, hs.nR_le⟩
    · rw [ite_eq_right hb, h0] at h'
      cases h'
  · obtain ⟨hn, hbl⟩ := hs.priv_ok h
    have hlt : b' < st'.blocks.size := (Array.getElem?_eq_some_iff.mp hbl).1
    refine ⟨hs.extend_unmapped_left hlt hn, ?_⟩
    rw [H.alloc_get?, ite_eq_right (by omega)]
    exact hbl

/-- Both runs allocate an object of the same size, address word and bytes: the world grows by the
    pair of the new ids, at or above both watermarks (`w.extend hs`). -/
theorem StRelW.allocObj_both {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    (n addr : Nat) (fresh : List UInt8) :
    InjW.le w (w.extend hs) ∧
      StRelW (w.extend hs) (st'.allocObj n addr fresh) (st.allocObj n addr fresh) ∧
      ValRel (w.extend hs).inj (.ptr st'.blocks.size 0) (.ptr st.blocks.size 0) := by
  obtain ⟨hle, hst, hptr⟩ := hs.base.allocObj_both n addr fresh
  have hL : (st'.allocObj n addr fresh).blocks.size = st'.blocks.size + 1 := H.allocObj_size _ _ _ _
  have hR : (st.allocObj n addr fresh).blocks.size = st.blocks.size + 1 := H.allocObj_size _ _ _ _
  have hL' := hs.nL_le
  have hR' := hs.nR_le
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, hle, fun {b' b} h h0 => ?_, fun h => h⟩,
    ⟨hst, by show w.nL ≤ _; omega, by show w.nR ≤ _; omega, fun {b' blk'} h => ?_⟩, hptr⟩
  · have h' : (w.inj.extend st'.blocks.size st.blocks.size hs.dom_fresh hs.rng_fresh).map b' =
        some b := h
    rw [Inj.extend_map] at h'
    by_cases hb : b' = st'.blocks.size
    · rw [ite_eq_left hb] at h'
      obtain rfl := Option.some.inj h'
      subst hb
      exact ⟨hs.nL_le, hs.nR_le⟩
    · rw [ite_eq_right hb, h0] at h'
      cases h'
  · obtain ⟨hn, hbl⟩ := hs.priv_ok h
    have hlt : b' < st'.blocks.size := (Array.getElem?_eq_some_iff.mp hbl).1
    refine ⟨hs.extend_unmapped_left hlt hn, ?_⟩
    rw [H.allocObj_get?, ite_eq_right (by omega)]
    exact hbl

/-- Allocations that change only the heap request count, equally, keep the states related. -/
theorem StRelW.setHeapReq {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {h' h : Nat}
    (hh : h' = h) : StRelW w { st' with heapReq := h' } { st with heapReq := h } where
  base := ⟨hs.base.world, hh, hs.base.blocks⟩
  nL_le := hs.nL_le
  nR_le := hs.nR_le
  priv_ok := hs.priv_ok

/-! ## Bumping, freezing, unfreezing -/

/-- The watermarks at the block counts: every block of the output and the input so far is below
    them, so a later extension adds no pair for any of them. -/
def InjW.bump (w : InjW) (st' st : H.State) : InjW :=
  { w with nL := st'.blocks.size, nR := st.blocks.size }

theorem StRelW.bump {w : InjW} {st' st : H.State} (hs : StRelW w st' st) :
    InjW.le w (w.bump st' st) ∧ StRelW (w.bump st' st) st' st :=
  ⟨{ nL := hs.nL_le
     nR := hs.nR_le
     inj := Inj.le_refl _
     sep := fun h h0 => absurd (h.symm.trans h0) (Option.some_ne_none _)
     priv := fun h => h },
   { base := hs.base
     nL_le := Nat.le_refl _
     nR_le := Nat.le_refl _
     priv_ok := hs.priv_ok }⟩

/-- `w` bumped, with the blocks of `S` frozen at their contents in `st'`. -/
def InjW.freeze (w : InjW) (st' st : H.State) (S : List Nat) : InjW :=
  { w.bump st' st with priv := fun b' => if b' ∈ S then st'.blocks[b']? else w.priv b' }

/-- Blocks of the output below its block count, unmapped and not frozen, can be frozen at their
    contents: the world grows, the states stay related, and each block of `S` is frozen at the
    block it holds. -/
theorem StRelW.freeze {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {S : List Nat}
    (hS : ∀ b' ∈ S, b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none) :
    InjW.le w (w.freeze st' st S) ∧ StRelW (w.freeze st' st S) st' st ∧
      ∀ b' ∈ S, ∃ blk, st'.blocks[b']? = some blk ∧ (w.freeze st' st S).priv b' = some blk := by
  have hp : ∀ b', (w.freeze st' st S).priv b' = if b' ∈ S then st'.blocks[b']? else w.priv b' :=
    fun _ => rfl
  refine ⟨?_, ?_, fun b' hb => ?_⟩
  · refine ⟨hs.nL_le, hs.nR_le, Inj.le_refl _,
      fun h h0 => absurd (h.symm.trans h0) (Option.some_ne_none _), fun {b' blk'} h => ?_⟩
    rw [hp]
    by_cases hm : b' ∈ S
    · rw [(hS b' hm).2.2] at h
      cases h
    · rw [ite_eq_right hm]
      exact h
  · refine ⟨hs.base, Nat.le_refl _, Nat.le_refl _, fun {b' blk'} h => ?_⟩
    rw [hp] at h
    by_cases hm : b' ∈ S
    · rw [ite_eq_left hm] at h
      exact ⟨(hS b' hm).2.1, h⟩
    · rw [ite_eq_right hm] at h
      exact hs.priv_ok h
  · obtain ⟨hlt, -, -⟩ := hS b' hb
    obtain ⟨blk, hblk⟩ : ∃ blk, st'.blocks[b']? = some blk :=
      ⟨_, Array.getElem?_eq_getElem hlt⟩
    exact ⟨blk, hblk, by rw [hp, ite_eq_left hb, hblk]⟩

/-- `w₁` with the frozen blocks of the caller's world `w` restored, whatever the callee froze. -/
def InjW.unfreeze (w₁ w : InjW) : InjW :=
  { w₁ with priv := w.priv }

/-- The callee's world `w₁`, above the world `w.freeze st' st S` a call was made at, gives back a
    world above the caller's own `w` from before it froze `S`, with the caller's frozen blocks of
    `w` and no others, and with the states related there: the contents of `S` are those of the
    call, and `S` is still unmapped.  The caller's frozen blocks are frozen in `w₁` (the order of
    `InjW.le`), so they hold their contents. -/
theorem StRelW.unfreeze {w w₁ : InjW} {st' st st₁' st₁ : H.State} {S : List Nat}
    (hs : StRelW w st' st)
    (hS : ∀ b' ∈ S, b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    (hle : InjW.le (w.freeze st' st S) w₁) (hs₁ : StRelW w₁ st₁' st₁) :
    InjW.le w (w₁.unfreeze w) ∧ StRelW (w₁.unfreeze w) st₁' st₁ ∧
      ∀ b' ∈ S, st₁'.blocks[b']? = st'.blocks[b']? ∧ (w₁.unfreeze w).inj.map b' = none := by
  obtain ⟨hw, -, hfr⟩ := hs.freeze hS
  have hw₁ := InjW.le_trans hw hle
  refine ⟨⟨hw₁.nL, hw₁.nR, hw₁.inj, hw₁.sep, fun h => h⟩,
    ⟨hs₁.base, hs₁.nL_le, hs₁.nR_le, fun {b' blk'} h => hs₁.priv_ok (hw₁.priv h)⟩,
    fun b' hb => ?_⟩
  obtain ⟨blk, hblk, hf⟩ := hfr b' hb
  obtain ⟨hn, hbl⟩ := hs₁.priv_ok (hle.priv hf)
  exact ⟨hbl.trans hblk.symm, hn⟩

/-! ## The blocks an instruction writes

An instruction writes only through `State.write` at a range `State.range` resolved from one of its
operands, and the world operations change only the world.  So if no range of any operand value is
a block of `U`, the instruction keeps the blocks of `U` and the block count.  For the output this
holds for the unmapped blocks (`StRel.range_rel`: a range resolved from a value related to one of
the input is a mapped block), for the input for none. -/

/-- A value no access through which resolves to a block of `U`. -/
def Safe (U : Nat → Prop) (st : H.State) (a : H.Val) : Prop :=
  ∀ len d o, st.range a len = some (.at d o) → ¬ U d

theorem Safe.range {U : Nat → Prop} {st : H.State} {vs : List H.Val} {a : H.Val} {len : Nat}
    {r : H.Range} (hr : st.range a len = some r) (hm : a ∈ vs) (hvs : ∀ a ∈ vs, Safe U st a) :
    ∀ d o, r = .at d o → ¬ U d :=
  fun d o h => hvs a hm len d o (h ▸ hr)

theorem Safe.range' {U : Nat → Prop} {st : H.State} {a : H.Val} {len : Nat} {r : H.Range}
    (hr : st.range a len = some r) (ha : Safe U st a) : ∀ d o, r = .at d o → ¬ U d :=
  fun d o h => ha len d o (h ▸ hr)

/-- The result of an instruction keeps the blocks of `U`: stuck, a halt, or a state that does. -/
def IFrame (U : Nat → Prop) (st : H.State) : H.IRes → Prop
  | .ok _ st₁ => BlockFrame U st st₁
  | _ => True

theorem IFrame.of_frame {U : Nat → Prop} {st st₂ : H.State} {r : H.IRes}
    (h : BlockFrame U st st₂) (hr : IFrame U st₂ r) : IFrame U st r := by
  cases r <;> first | exact True.intro | exact h.trans hr

theorem liftFe_frame (I : ExecutionEnv) {U : Nat → Prop} {st : H.State} {α : Type} (m : FeM α)
    (k : α → H.State → H.IRes)
    (hk : ∀ a w, IFrame U { st with world := w } (k a { st with world := w })) :
    IFrame U st (H.liftFe I st m k) := by
  unfold H.liftFe
  cases hm : m.exec I st.world with
  | none => exact True.intro
  | some r =>
    cases r with
    | error e => exact True.intro
    | ok p => exact IFrame.of_frame (BlockFrame.world U st p.2) (hk p.1 p.2)

theorem callH_frame (I : ExecutionEnv) {U : Nat → Prop} {st : H.State} {ar rr : H.Range}
    {al : Nat} {rl : UInt256} {fe : ByteArray → FeM (UInt256 × ByteArray)}
    (hrr : ∀ d o, rr = .at d o → ¬ U d) : IFrame U st (H.callH I st ar al rr rl fe) := by
  unfold H.callH
  refine liftFe_frame I _ _ fun a w => ?_
  rcases a with ⟨z, o⟩
  exact BlockFrame.writeBytes U _ _ hrr

set_option hygiene false in
/-- Close a leaf of `evmH_frame`. -/
local macro "fclose" : tactic => `(tactic| first
  | exact True.intro
  | exact BlockFrame.refl _ _
  | exact BlockFrame.write _ _ _ (Safe.range (by assumption) (by simp) hvs)
  | exact callH_frame _ (Safe.range (by assumption) (by simp) hvs)
  | exact BlockFrame.write _ _ _ (Safe.range' (by assumption) (hsafe _ _ (by assumption)))
  | (refine liftFe_frame _ _ _ fun _ w => ?_; first | exact True.intro | exact BlockFrame.refl _ _))

/-- An EVM operation on values that are safe keeps the blocks of `U`. -/
theorem evmH_frame (I : ExecutionEnv) {U : Nat → Prop} {st : H.State} {vs : List H.Val}
    (hvs : ∀ a ∈ vs, Safe U st a) (op : EvmOp) : IFrame U st (H.evmH I st op vs) := by
  unfold H.evmH
  by_cases hari : (Option.map (fun x => x.1) op.arity != some vs.length) = true
  · simp only [hari, ↓reduceIte]
    exact True.intro
  simp only [hari, Bool.false_eq_true, ↓reduceIte]
  by_cases hmf : op.memFree = true
  · simp only [hmf, ↓reduceIte]
    refine liftFe_frame I _ _ fun vals w => ?_
    split
    · exact BlockFrame.refl _ _
    · exact True.intro
  simp only [hmf, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | mload =>
    rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | mstore =>
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | mstore8 =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, vs⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | keccak256 =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, vs⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | mcopy =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, vs⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | log k =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, vs⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | calldataCopy =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, vs⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | codeCopy =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, vs⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | extCodeCopy =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, vs⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | returnDataCopy =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, vs⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | create =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, vs⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | create2 =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, vs⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | call =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, vs⟩⟩⟩⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | staticCall =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, vs⟩⟩⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | delegateCall =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, vs⟩⟩⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | callCode =>
    rcases vs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, vs⟩⟩⟩⟩⟩⟩⟩⟩ <;> try dsimp only
    all_goals (repeat' split)
    all_goals fclose
  | msize =>
    try dsimp only
    exact True.intro
  | _ => exact absurd rfl hmf

theorem mapM_evalOp_safe {U : Nat → Prop} {st : H.State} {env : H.HEnv}
    (hsafe : ∀ (o : Operand) (a : H.Val), H.evalOp env o = some a → Safe U st a) :
    ∀ (os : List Operand) {vs : List H.Val}, os.mapM (H.evalOp env) = some vs →
      ∀ a ∈ vs, Safe U st a
  | [], vs, h => by
    simp at h
    subst h
    intro a ha
    cases ha
  | o :: os, vs, h => by
    rw [List.mapM_cons] at h
    rcases ha : H.evalOp env o with _ | v
    · rw [ha] at h
      simp at h
    rcases hl : os.mapM (H.evalOp env) with _ | ws
    · rw [ha, hl] at h
      simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hsafe o a ha
    · exact mapM_evalOp_safe hsafe os hl a hm

/-- An instruction other than `alloca`, `obj.alloc`, `evm_malloc` and `call` keeps the blocks of
    `U` when its operands' values are safe. -/
theorem stepInst_frame (c : H.Ctx) (I : ExecutionEnv) {U : Nat → Prop} {env : H.HEnv}
    {st : H.State}
    (hsafe : ∀ (o : Operand) (a : H.Val), H.evalOp env o = some a → Safe U st a) (i : H.HInst) :
    IFrame U st (H.stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i with
    | evm eop args =>
      simp only [H.stepInst]
      split
      · rename_i vs hvs
        split
        · exact evmH_frame I (mapM_evalOp_safe hsafe args hvs) eop
        · exact True.intro
      · exact True.intro
    | _ =>
      simp only [H.stepInst]
      repeat' split
      all_goals fclose
  | _ =>
    simp only [H.stepInst]
    repeat' split
    all_goals fclose

/-! ## The relation as a `Rel` -/

/-- Memory-injection `Rel` on H with private blocks, the environment relation a parameter. -/
def Rel.injWWith (c : H.Ctx) (I : ExecutionEnv) (env : InjW → H.HEnv → H.HEnv → Prop) :
    Rel (HLang c I) where
  W := InjW
  le := InjW.le
  le_refl := InjW.le_refl
  le_trans := InjW.le_trans
  val w := ValRel w.inj
  st := StRelW
  halt := Eq
  env := env
  val_mono hle hv := hv.mono hle.inj

/-- The world where the output binds a subset of the input's variables, related values: the
    relation of a pass that drops bindings and adds or removes blocks that no call reaches. -/
abbrev Rel.injW (c : H.Ctx) (I : ExecutionEnv) : Rel (HLang c I) :=
  Rel.injWWith c I (Rel.envSub (L := HLang c I) fun w => ValRel w.inj)

/-! ## Instructions -/

/-- Values the output's environment holds are safe for the unmapped blocks: an access through one
    resolves to a block the input's related value resolves to, so a mapped one. -/
theorem StRelW.safe {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {e' e : H.HEnv}
    (he : EnvRel w.inj e' e) :
    ∀ (o : Operand) (a' : H.Val), H.evalOp e' o = some a' → Safe w.Unm st' a' := by
  intro o a' h len d off hr hn
  obtain ⟨a, -, hva⟩ := evalOp_rel he h
  obtain ⟨r, -, hrr⟩ := hs.base.range_some hva hr
  cases hrr with
  | «at» hm =>
    change w.inj.map d = none at hn
    rw [hm] at hn
    cases hn

/-- An instruction that gives a state of the output keeps its unmapped blocks and block count.
    So it does not touch the frozen blocks (`priv_ok`). -/
theorem stepInst_preserves_unmapped (c : H.Ctx) (I : ExecutionEnv) {w : InjW}
    {st' st st₁' : H.State} {e' e : H.HEnv} {i : H.HInst} {vs' : List H.Val}
    (hs : StRelW w st' st) (he : EnvRel w.inj e' e)
    (hi : H.stepInst c I e' st' i = .ok vs' st₁') :
    st₁'.blocks.size = st'.blocks.size ∧
      ∀ b', w.inj.map b' = none → st₁'.blocks[b']? = st'.blocks[b']? := by
  have := stepInst_frame c I (hs.safe he) i
  rw [hi] at this
  exact this

/-- An instruction that gives a state of the input keeps its block count. -/
theorem stepInst_size (c : H.Ctx) (I : ExecutionEnv) {env : H.HEnv} {st st₁ : H.State}
    {i : H.HInst} {vs : List H.Val} (hi : H.stepInst c I env st i = .ok vs st₁) :
    st₁.blocks.size = st.blocks.size := by
  have := stepInst_frame (U := fun _ => False) c I (env := env) (st := st)
    (fun _ _ _ _ _ _ _ h => h) i
  rw [hi] at this
  exact this.1

/-- The result of an instruction of the output against the input's at one world, as `IResRel`
    with `StRelW`. -/
def IResRelW (w : InjW) : H.IRes → H.IRes → Prop
  | .ok vs' st', .ok vs st => List.Forall₂ (ValRel w.inj) vs' vs ∧ StRelW w st' st
  | .exit e', .exit e => e' = e
  | .ub, .ub => True
  | .stuck _, _ => True
  | .diverge, _ => True
  | _, _ => False

/-- `stepInst_rel` at a world with private blocks: every instruction other than `alloca`,
    `evm_malloc` and `call` of related environments and states ends related at the same world. -/
theorem stepInst_relW (c : H.Ctx) (I : ExecutionEnv) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {e' e : H.HEnv} (he : EnvRel w.inj e' e) (i : H.HInst) :
    IResRelW w (H.stepInst c I e' st' i) (H.stepInst c I e st i) := by
  have key := stepInst_rel c I hs.base he i
  have f' := stepInst_frame c I (hs.safe he) i
  have f := stepInst_frame (U := fun _ => False) c I (env := e) (st := st)
    (fun _ _ _ _ _ _ _ h => h) i
  generalize H.stepInst c I e' st' i = r' at key f' ⊢
  generalize H.stepInst c I e st i = r at key f ⊢
  cases r' <;> cases r <;> simp only [IResRel, IResRelW, IFrame] at key f' f ⊢ <;>
    first
    | exact ⟨key.1, hs.of_frame key.2 f' f⟩
    | exact key

/-! ## Statements and terminators -/

theorem alloc_get?_lt (st : H.State) (k : H.BlockKind) (n a : Nat) (fresh : List UInt8)
    {b : Nat} (hb : b < st.blocks.size) :
    (st.alloc k n a fresh).blocks[b]? = st.blocks[b]? := by
  rw [H.alloc_get?, ite_eq_right (by omega)]

theorem allocObj_get?_lt (st : H.State) (n a : Nat) (fresh : List UInt8) {b : Nat}
    (hb : b < st.blocks.size) : (st.allocObj n a fresh).blocks[b]? = st.blocks[b]? := by
  rw [H.allocObj_get?, ite_eq_right (by omega)]

/-- The result of a statement of the output against the input's, at an extension `w'` of `w` that
    keeps the frozen blocks: the output's blocks that were below its block count and unmapped are
    unchanged and still unmapped, and the input's blocks that were below its block count and out of
    the range are still out of it. -/
def SResFrame (w : InjW) (st' st : H.State) :
    SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vs' st₁', .ok vs st₁ =>
    ∃ w', InjW.le w w' ∧ w'.priv = w.priv ∧ List.Forall₂ (ValRel w'.inj) vs' vs ∧
      StRelW w' st₁' st₁ ∧
      (∀ b', b' < st'.blocks.size → w.inj.map b' = none →
        st₁'.blocks[b']? = st'.blocks[b']? ∧ w'.inj.map b' = none) ∧
      (∀ b, b < st.blocks.size → (∀ x', w.inj.map x' ≠ some b) → ∀ x', w'.inj.map x' ≠ some b)
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem SResFrame.sres {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {w : InjW} {st' st : H.State} {r' r : SRes H.Val H.State H.Outcome}
    (h : SResFrame w st' st r' r) : (Rel.injWWith c I env).sres w r' r := by
  cases r' with
  | ok vs' st₁' =>
    cases r with
    | ok vs st₁ =>
      obtain ⟨w', hle, -, hv, hst, -⟩ := h
      exact ⟨w', hle, hv, hst⟩
    | halt x => exact h.elim
  | halt x' =>
    cases r with
    | ok vs st₁ => exact h.elim
    | halt x => exact h

/-- The store of a value at a type that holds an enum is matched by the same store of the input, at the same
    world: it writes into a mapped block. -/
theorem hstep_objStoreEnum_relW {c : H.Ctx} {I : ExecutionEnv} {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {e' e : H.HEnv} (he : EnvRel w.inj e' e) {s : H.HStmt}
    {ty : Ty} {obj val : Operand} {x' y' : H.Val} {n : Nat} {r' : H.Range} {pad : List UInt8}
    {cs' : List H.MByte}
    (hsi : s.inst = .objStoreV ty obj val) (hx : H.evalOp e' obj = some x') (hxs : x'.isScalar = true)
    (hy : H.evalOp e' val = some y')
    (hty : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
      y'.fitsIn c.structs ty) = true)
    (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (hr : st'.range x' n = some r')
    (hc : H.Val.cellsOf c.structs H.sizeFuel ty y' pad = some (cs', [])) :
    ∃ r, HStep c I e st s r ∧ SResFrame w st' st (.ok [] (st'.write r' cs')) r := by
  obtain ⟨r, cs, hstep, hrr, hcs⟩ := objStoreEnum_data (I := I) hs.base he hsi hx hxs hy hty hn hr hc
  have hf' : BlockFrame w.Unm st' (st'.write r' cs') :=
    BlockFrame.write _ st' _ fun d o h hn => by
      subst h
      cases hrr with
      | «at» hm => rw [InjW.Unm, hm] at hn; cases hn
  exact ⟨_, hstep, w, InjW.le_refl w, rfl, .nil, hs.write_mapped hrr hcs,
    fun b' _ hn => ⟨hf'.2 b' hn, hn⟩, fun _ _ h => h⟩

/-- A statement of the output (not a call) is matched by the same statement of the input, at an
    extension of the world that keeps the frozen blocks and the unmapped blocks (`SResFrame`): a
    non-allocating one at the same world, an allocation at the world grown by the new pair of ids
    (`w.extend hs`).  For every environment relation. -/
theorem hstep_relW_frame {c : H.Ctx} {I : ExecutionEnv} {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {e' e : H.HEnv} (he : EnvRel w.inj e' e) {s : H.HStmt}
    {r' : SRes H.Val H.State H.Outcome} (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ SResFrame w st' st r' r := by
  cases h with
  | ok hi =>
    have key := stepInst_relW c I hs he s.inst
    have hfr := stepInst_preserves_unmapped c I hs he hi
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRelW] at key
    exact ⟨_, .ok hy, w, InjW.le_refl w, rfl, key.1, key.2, fun b' _ hn => ⟨hfr.2 b' hn, hn⟩,
      fun _ _ h => h⟩
  | exit hi =>
    have key := stepInst_relW c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRelW] at key
    subst key
    exact ⟨_, .exit hy, rfl⟩
  | ub hi =>
    have key := stepInst_relW c I hs he s.inst
    rw [hi] at key
    rcases hy : H.stepInst c I e st s.inst with vs | x | _ | _ | _ <;> rw [hy] at key <;>
      simp only [IResRelW] at key
    exact ⟨_, .ub hy, rfl⟩
  | alloca hsi hn ha hf =>
    rename_i n addr fresh
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .alloca .alloca n addr fresh
    exact ⟨_, .alloca hsi hn ha hf, w.extend hs, hle, rfl, .cons hptr .nil, hst,
      fun b' hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => hs.extend_unmapped_right hb hn⟩
  | objAlloc hsi hn ha hf =>
    rename_i n addr fresh
    obtain ⟨hle, hst, hptr⟩ := hs.allocObj_both n addr fresh
    exact ⟨_, .objAlloc hsi hn ha hf, w.extend hs, hle, rfl, .cons hptr .nil, hst,
      fun b' hb hn => ⟨allocObj_get?_lt _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => hs.extend_unmapped_right hb hn⟩
  | objStoreEnum hsi hx hxs hy hty hn hr hc => exact hstep_objStoreEnum_relW hs he hsi hx hxs hy hty hn hr hc
  | malloc hsi hv hsc hbud ha hf =>
    rename_i a₀ v₀ addr fresh
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs.base
    have hbud2 : st.heapReq + H.align32 (st.word v) < H.heapBudget := by
      rw [← hw, ← hs.base.heapReq]
      exact hbud
    refine ⟨_, .malloc hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) hbud2 (hw ▸ ha) (hw ▸ hf), ?_⟩
    rw [hw]
    obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .malloc .malloc (st.word v) addr fresh
    exact ⟨w.extend hs, hle, rfl, .cons hptr .nil, hst.setHeapReq (by rw [hs.base.heapReq]),
      fun b' hb hn => ⟨alloc_get?_lt _ _ _ _ _ hb, hs.extend_unmapped_left hb hn⟩,
      fun b hb hn => hs.extend_unmapped_right hb hn⟩
  | exhausted hsi hv hsc hbud =>
    obtain ⟨v, hv2, hvr⟩ := evalOp_rel he hv
    have hw := hvr.word_eq hs.base
    refine ⟨_, .exhausted hsi hv2 (by rw [← hvr.isScalar_eq]; exact hsc) ?_, rfl⟩
    rw [← hw, ← hs.base.heapReq]
    exact hbud

/-- A statement of the output (not a call) is matched by the same statement of the input, at an
    extension of the world.  For every environment relation. -/
theorem hstep_relW {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {e' e : H.HEnv}
    (he : EnvRel w.inj e' e) {s : H.HStmt} {r' : SRes H.Val H.State H.Outcome}
    (h : HStep c I e' st' s r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injWWith c I env).sres w r' r :=
  let ⟨r, hr, hf⟩ := hstep_relW_frame hs he h
  ⟨r, hr, hf.sres⟩

/-- A terminator of the output is matched by the same terminator of the input, at the same world:
    terminators keep the state. -/
theorem hterm_relW {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {e' e : H.HEnv}
    (he : EnvRel w.inj e' e) {t : H.HTerm} {r' : TRes H.Val H.State H.Outcome}
    (h : hTRes st' (H.stepTerm I e' st' t) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injWWith c I env).tres w r' r := by
  have key := stepTerm_rel I hs.base he t
  rcases hx : H.stepTerm I e' st' t with d' | vs' | o' | why | _ <;> rw [hx] at key h
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨.goto d st, by simp only [hTRes], key, w, InjW.le_refl w, hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨.ret vs st, by simp only [hTRes], w, InjW.le_refl w, key, hs⟩
  · simp only [hTRes, Option.some.injEq] at h
    subst h
    rcases hy : H.stepTerm I e st t with d | vs | o | why | _ <;> rw [hy] at key <;>
      simp only [TResRel] at key
    exact ⟨.halt o, by simp only [hTRes], key⟩
  · simp only [hTRes, reduceCtorEq] at h
  · simp only [hTRes, reduceCtorEq] at h

/-- The fundamental law of H for the injection with private blocks where the output binds less:
    every instruction keeps the frozen blocks, and an allocation extends the world by the pair of
    the new ids. -/
theorem fundInjW (c : H.Ctx) (I : ExecutionEnv) : (Rel.injW c I).Fund where
  env_mono hle he := hle.env he
  env_empty _ := fun k v hk => by simp at hk
  evalOp he h := evalOp_rel he h
  bindV he hv h := bindVals_rel c.structs he hv h
  stmt he hs h := hstep_relW hs he h
  term he hs h := hterm_relW hs he h

/-! ## The start of a run and the identity -/

/-- Related halting outcomes of `Rel.injW` are equal, so the input's refines the output's. -/
theorem Rel.injW_halt (c : H.Ctx) (I : ExecutionEnv) {out out₀ : H.Outcome}
    (h : (Rel.injW c I).halt out out₀) : H.OutRefines out₀ out := by
  obtain rfl : out = out₀ := h
  exact H.OutRefines.refl _

/-- Every section refines itself at its entry through the injection with private blocks
    (`secRefinesH_of_funcSim` with `Rel.injW`, `FuncSim.refl` from `fundInjW` for each function, the
    initial states related by the empty world).  A pass that adds blocks no call reaches replaces
    the `FuncSim.refl` of the functions it changes by its own `FuncSimAt`. -/
theorem secRefinesH_refl_injW (S : H.HSection) : H.SecRefines S S :=
  secRefinesH_of_funcSim (R := fun I => Rel.injW S.ctx I) (fun _ _ => InjW.empty)
    (fun _ w => StRelW.init w) (fun I _ _ h => Rel.injW_halt S.ctx I h) rfl rfl rfl rfl
    fun _ f' hg => ⟨f', hg, fun I => FuncSim.refl (fundInjW S.ctx I) f' _⟩

/-! ## A call

At a `call` the caller names the output blocks `S` it needs to survive: slots it allocated, below
the output's block count, unmapped and not frozen.  `injW_call` freezes them, applies the hypothesis
`CallLe` at the frozen world, and unfreezes them, so the caller learns, besides what `Rel.ref`
says, that each block of `S` holds what it held and is again unmapped and not frozen at the world
the call returns at.  Nothing else about worlds is needed at a call. -/

/-- How the output's call result relates to the input's, for a caller that froze `S` at the states
    `st'`, `st`: as `Rel.fres` at `w` (`w₁` extends `w`), and moreover, as no pair the call adds
    is below the block counts at the call, every block of the output that was unmapped and every
    block of the input that was out of the range still is; the frozen blocks are exactly the
    caller's (`w₁.priv = w.priv`); and each block of `S` holds what it held and is unmapped (it is
    not frozen, as `S` was not in `w.priv`). -/
def CallRes (w : InjW) (S : List Nat) (st' st : H.State) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ w₁, InjW.le w w₁ ∧ w₁.priv = w.priv ∧ List.Forall₂ (ValRel w₁.inj) vs₁' vs₁ ∧
      StRelW w₁ st₁' st₁ ∧
      (∀ b', b' < st'.blocks.size → w.inj.map b' = none → w₁.inj.map b' = none) ∧
      (∀ b, b < st.blocks.size → (∀ x', w.inj.map x' ≠ some b) → ∀ x', w₁.inj.map x' ≠ some b) ∧
      ∀ b' ∈ S, st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem CallRes.fres {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {w : InjW} {S : List Nat} {st' st : H.State} {o' o : FOut H.Val H.State H.Outcome}
    (h : CallRes w S st' st o' o) : (Rel.injWWith c I env).fres w o' o := by
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle, -, hv, hs, -⟩ := h
      exact ⟨w₁, hle, hv, hs⟩
    | halt x => exact h.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact h.elim
    | halt x => exact h

/-- A call, for a caller with output blocks `S` to keep: the arguments and states are related at
    `w`, `S` is below the output's block count, unmapped and not frozen; the output's call `C'`
    is answered by the input's `C` such that the input halts with an excuse, or the call results
    are related at a world above `w` with the caller's frozen blocks, and each block of `S` holds
    what it held. -/
theorem injW_call {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injWWith c I env) C' C)
    {w : InjW} {st' st : H.State} (hs : StRelW w st' st) {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel w.inj) vs' vs) {S : List Nat}
    (hS : ∀ b' ∈ S, b' < st'.blocks.size ∧ w.inj.map b' = none ∧ w.priv b' = none)
    {g : String} {o' : (HLang c I).FO} (hc : C' g vs' st' o') :
    ∃ o, C g vs st o ∧
      ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ CallRes w S st' st o' o) := by
  obtain ⟨-, hs₀, -⟩ := hs.freeze hS
  obtain ⟨o, ho, hr⟩ := hC (w.freeze st' st S) g vs' vs st' st o' hv hs₀ hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle₁, hv₁, hs₁⟩ := hr
      obtain ⟨hle₂, hs₂, hfin⟩ := hs.unfreeze hS hle₁ hs₁
      exact ⟨_, hle₂, rfl, hv₁, hs₂, fun b' hb hn => InjW.le.unmapped_left hle₁ hb hn,
        fun b hb hn => InjW.le.unmapped_right hle₁ hb hn, hfin⟩
    | halt x => exact hr.elim
  | halt x' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt x => exact hr

end Fe.Sonatina.Cfg

/-! ## Loading what was written

Facts about `H.State` that belong in `H/MemoryFacts.lean` (not edited here: another branch edits
`H/*`): the cells of a block depend on that block alone, a write puts its cells where it says, and
a typed load of 32 cells that are a value's cells, at a type the value fits, gives the value. -/

namespace Fe.Sonatina.H

open Ethereum Fe.Sonatina

/-- The cells of a block depend only on the block. -/
theorem cellsAt_congr {st₁ st₂ : H.State} {b : Nat} (h : st₁.blocks[b]? = st₂.blocks[b]?)
    (o len : Nat) : st₁.cellsAt b o len = st₂.cellsAt b o len := by
  simp only [State.cellsAt, h]

/-- After a write of `cs` within a block, the block's cells from the offset are `cs`. -/
theorem cellsAt_write_self (st : H.State) {b o : Nat} (hb : b < st.blocks.size)
    (cs : List MByte) (hsz : o + cs.length ≤ st.blocks[b].bytes.size) :
    (st.write (.at b o) cs).cellsAt b o cs.length = cs := by
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [cell_write st b o cs b (o + i) hb hsz, ite_eq_left ⟨rfl, Nat.le_add_right _ _⟩]
    simp [List.getElem?_eq_getElem h2]

theorem fragsOf_byte (l : List UInt8) : fragsOf (l.map MByte.byte) = none := by
  cases l <;> simp [fragsOf]

theorem word_le_of_value {n : Nat} (h : Ty.value (.int n) = true) : n ≤ 256 := by
  simp [Ty.value, widths] at h
  omega

/-- A typed load of 32 cells that are the cells of a value, at a type the value fits, gives the
    value: at a value type or an object reference type. -/
theorem load_of_cells_leaf {st : H.State} {b o : Nat} {v : H.Val} {ty : Ty}
    (hc : st.cellsAt b o 32 = v.cells) (hv : v.fits ty = true)
    (hty : Ty.value ty = true ∨ ∃ t, ty = .objRef t) : st.load b o ty = some v := by
  have hw : (uInt256OfByteArray ⟨(v.cells.map (·.val st.addrOf)).toArray⟩).toNat =
      st.word v % 2 ^ 256 := by
    rw [cells_val _ _ (Val.isScalar_of_fits hv)]
    have : (⟨(wordBytes (st.word v)).toList.toArray⟩ : ByteArray) = wordBytes (st.word v) := by
      apply ByteArray.ext
      rw [Reasoning.Theory.byteArray_toList_eq]
    rw [this, wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
    rfl
  show Cfg.loadAux (fragsOf (st.cellsAt b o 32))
    (uInt256OfByteArray ⟨((st.cellsAt b o 32).map (·.val st.addrOf)).toArray⟩).toNat ty = some v
  rw [hc, hw]
  cases v with
  | agg _ => simp [Val.fits] at hv
  | cref _ _ _ => simp [Val.fits] at hv
  | ptr b₁ o₁ =>
    rw [Cfg.fragsOf_of_eq (cs := (Val.ptr b₁ o₁).cells) (b := b₁) (o := o₁) rfl]
    cases ty with
    | int n =>
      simp only [Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨rfl, ho⟩ := hv
      simp only [Cfg.loadAux, ho, ↓reduceIte]
    | ptr _ =>
      simp only [Val.fits, decide_eq_true_eq] at hv
      simp only [Cfg.loadAux, hv, ↓reduceIte]
    | objRef _ =>
      simp only [Val.fits, decide_eq_true_eq] at hv
      simp only [Cfg.loadAux, hv, ↓reduceIte]
    | _ => simp [Ty.value] at hty
  | int bits x =>
    obtain ⟨l, hl⟩ : ∃ l : List UInt8, (Val.int bits x).cells = l.map MByte.byte :=
      ⟨_, rfl⟩
    rw [hl, fragsOf_byte]
    cases ty with
    | int n =>
      simp only [Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨rfl, hx⟩ := hv
      have := word_le_of_value (hty.resolve_right fun ⟨t, h⟩ => by cases h)
      have hx' : x < 2 ^ 256 := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) this)
      have : st.word (.int bits x) % 2 ^ 256 = x := Nat.mod_eq_of_lt hx'
      simp only [Cfg.loadAux, this, hx, ↓reduceIte]
    | ptr _ =>
      simp only [Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨rfl, hx⟩ := hv
      have : st.word (.int 256 x) % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
      simp only [Cfg.loadAux, this]
    | objRef _ =>
      simp only [Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      obtain ⟨rfl, hx⟩ := hv
      have : st.word (.int 256 x) % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
      simp only [Cfg.loadAux, this]
    | _ => simp [Ty.value] at hty

/-- A typed load of 32 cells that are the cells of a value, at a value type the value fits, gives
    the value. -/
theorem load_of_cells {st : H.State} {b o : Nat} {v : H.Val} {ty : Ty}
    (hc : st.cellsAt b o 32 = v.cells) (hv : v.fits ty = true) (hty : Ty.value ty = true) :
    st.load b o ty = some v :=
  load_of_cells_leaf hc hv (Or.inl hty)

/-- After a typed store of a value within a block, the 32 cells there are the value's. -/
theorem cellsAt_write_val (st : H.State) {b o : Nat} (hb : b < st.blocks.size)
    (hsz : o + 32 ≤ st.blocks[b].bytes.size) (v : H.Val) (hv : v.isScalar = true) :
    (st.write (.at b o) v.cells).cellsAt b o 32 = v.cells := by
  have h := cellsAt_write_self st hb v.cells (by rw [cells_length v hv]; exact hsz)
  rwa [cells_length v hv] at h

/-- A cell outside the written window is unchanged. -/
theorem cell_write_disjoint (st : H.State) (b o : Nat) (cs : List MByte) {i : Nat}
    (hi : i < o ∨ o + cs.length ≤ i) : (st.write (.at b o) cs).cell b i = st.cell b i := by
  simp only [State.cell, write_blocks_get?, Option.map_map]
  cases st.blocks[b]? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, Function.comp_apply, ↓reduceIte, Option.getD_some]
    rw [foldl_set_getD o (.byte 0) cs 0 _ i]
    split
    · rename_i h
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · rfl

/-- A write to one byte range of a block leaves the cells of a disjoint range of it unchanged
    (the other fields of a slot while one is written). -/
theorem cellsAt_write_disjoint (st : H.State) {b o₁ o₂ len : Nat} (hb : b < st.blocks.size)
    (cs : List MByte) (hd : o₂ + len ≤ o₁ ∨ o₁ + cs.length ≤ o₂) :
    (st.write (.at b o₁) cs).cellsAt b o₂ len = st.cellsAt b o₂ len := by
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb), cellsAt_eq hb]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact cell_write_disjoint st b o₁ cs (by omega)

/-- A write to one block leaves the others alone. -/
theorem write_blocks_get?_ne (st : H.State) {b o b' : Nat} (cs : List MByte) (h : b' ≠ b) :
    (st.write (.at b o) cs).blocks[b']? = st.blocks[b']? := by
  rw [write_blocks_get?]
  cases st.blocks[b']? <;> simp [h]

/-- A write to one block leaves the cells of another unchanged (another slot). -/
theorem cellsAt_write_ne (st : H.State) {b o b' o' len : Nat} (cs : List MByte) (h : b' ≠ b) :
    (st.write (.at b o) cs).cellsAt b' o' len = st.cellsAt b' o' len :=
  cellsAt_congr (write_blocks_get?_ne st cs h) o' len

/-- A write keeps the size of every block's bytes. -/
theorem write_bytes_size_get (st : H.State) (b o : Nat) (cs : List MByte) {b' : Nat}
    (hb : b' < st.blocks.size) (hb₂ : b' < (st.write (.at b o) cs).blocks.size) :
    (st.write (.at b o) cs).blocks[b'].bytes.size = st.blocks[b'].bytes.size := by
  have h := write_bytes_size st b o cs b'
  rw [Array.getElem?_eq_getElem hb₂, Array.getElem?_eq_getElem hb] at h
  simpa using h

/-- After a typed store of a value within a block, a typed load of the same place at a type the
    value fits gives the value. -/
theorem load_write_cells (st : H.State) {b o : Nat} (hb : b < st.blocks.size)
    (hsz : o + 32 ≤ st.blocks[b].bytes.size) {v : H.Val} {ty : Ty} (hv : v.fits ty = true)
    (hty : Ty.value ty = true) : (st.write (.at b o) v.cells).load b o ty = some v :=
  load_of_cells (cellsAt_write_val st hb hsz v (Val.isScalar_of_fits hv)) hv hty

end Fe.Sonatina.H
