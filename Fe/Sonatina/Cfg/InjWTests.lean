import Fe.Sonatina.Cfg.InjW

/-!
# Tests of the injection world with private blocks (`Cfg/InjW.lean`)

The interface is usable at a `call`: the output allocates a slot the input lacks, writes it, and
calls through an abstract `CallLe` (`slot_survives_call`); what a pass proof needs afterwards is
there, the slot holds what was written, at a world above the first.  The slot can be overwritten
and kept across a second call (`slot_overwritten_survives_second_call`); an unchanged `alloca` on
both sides between its allocation and its write leaves it unmapped, unfrozen and writable
(`slot_after_unchanged_alloca`); field writes to one slot leave the other's cells and the other
fields unchanged (`two_slots_field_writes`).  A callee that freezes and unfreezes its own slots
leaves the caller's frozen blocks frozen (`callee_keeps_callers_frozen`).
The separation of an extension rejects a pair below a watermark (`not_le_of_pair_below_nL`,
`not_le_of_pair_below_nR`).
-/

namespace Fe.Sonatina.Cfg.InjWTests

open Ethereum Fe.Sonatina

variable {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}

/-! ## A slot's contents -/

/-- Block `b` exists and has room for `k` bytes. -/
def Room (st : H.State) (b k : Nat) : Prop :=
  ∃ hb : b < st.blocks.size, k ≤ st.blocks[b].bytes.size

theorem Room.congr {st₁ st₂ : H.State} {b k : Nat} (h : st₁.blocks[b]? = st₂.blocks[b]?)
    (hr : Room st₂ b k) : Room st₁ b k := by
  obtain ⟨hb, hs⟩ := hr
  rw [Array.getElem?_eq_getElem hb] at h
  obtain ⟨hb₁, e⟩ := Array.getElem?_eq_some_iff.mp h
  exact ⟨hb₁, by rw [e]; exact hs⟩

theorem Room.write {st : H.State} {b k : Nat} (hr : Room st b k) (d o : Nat)
    (cs : List H.MByte) : Room (st.write (.at d o) cs) b k := by
  have hb : b < (st.write (.at d o) cs).blocks.size := by
    rw [H.write_blocks_size]
    exact hr.1
  exact ⟨hb, by rw [H.write_bytes_size_get st d o cs hr.1 hb]; exact hr.2⟩

theorem Room.alloc {st : H.State} {b k : Nat} (hr : Room st b k) (kind : H.BlockKind)
    (n addr : Nat) (fresh : List UInt8) : Room (st.alloc kind n addr fresh) b k :=
  Room.congr (alloc_get?_lt st kind n addr fresh hr.1) hr

/-- The block a run allocates is as large as it was asked to be. -/
theorem Room.fresh (st : H.State) (kind : H.BlockKind) (n addr : Nat) (fresh : List UInt8)
    (hfl : fresh.length = n) {k : Nat} (hk : k ≤ n) :
    Room (st.alloc kind n addr fresh) st.blocks.size k :=
  ⟨by simp [H.State.alloc], by simp [H.State.alloc, hfl, hk]⟩

/-- Block `b` has room for a value and holds the value's cells at its start. -/
def SlotHolds (st : H.State) (b : Nat) (x : H.Val) : Prop :=
  Room st b 32 ∧ st.cellsAt b 0 32 = x.cells

theorem SlotHolds.congr {st₁ st₂ : H.State} {b : Nat} {x : H.Val}
    (h : st₁.blocks[b]? = st₂.blocks[b]?) (hh : SlotHolds st₂ b x) : SlotHolds st₁ b x :=
  ⟨hh.1.congr h, by rw [H.cellsAt_congr h]; exact hh.2⟩

/-- A store of a value into a block with room for it. -/
theorem Room.write_slot {st : H.State} {b : Nat} (hr : Room st b 32) (x : H.Val)
    (hx : x.isScalar = true) : SlotHolds (st.write (.at b 0) x.cells) b x :=
  ⟨hr.write b 0 _, H.cellsAt_write_val st hr.1 (by have := hr.2; omega) x hx⟩

theorem SlotHolds.load {st : H.State} {b : Nat} {x : H.Val} {ty : Ty} (hh : SlotHolds st b x)
    (hx : x.fits ty = true) (hty : H.Ty.value ty = true) : st.load b 0 ty = some x :=
  H.load_of_cells hh.2 hx hty

/-- What the caller learns of a call that returned, for the slot `b'` it kept: the results related
    at a world above `w` with the caller's frozen blocks, the slot still unmapped and holding `x`. -/
def SlotRes (w : InjW) (b' : Nat) (ty : Ty) (x : H.Val) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ w₁, InjW.le w w₁ ∧ w₁.priv = w.priv ∧ List.Forall₂ (ValRel w₁.inj) vs₁' vs₁ ∧
      StRelW w₁ st₁' st₁ ∧ w₁.inj.map b' = none ∧ SlotHolds st₁' b' x ∧
      st₁'.load b' 0 ty = some x
  | .halt x', .halt x => x' = x
  | _, _ => False

theorem SlotRes.mono {w w₁ : InjW} {b' : Nat} {ty : Ty} {x : H.Val}
    {o' o : FOut H.Val H.State H.Outcome} (hle : InjW.le w w₁) (hpr : w₁.priv = w.priv)
    (h : SlotRes w₁ b' ty x o' o) : SlotRes w b' ty x o' o := by
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₂, hle₂, hpr₂, rest⟩ := h
      exact ⟨w₂, InjW.le_trans hle hle₂, hpr₂.trans hpr, rest⟩
    | halt y => exact h.elim
  | halt y' =>
    cases o with
    | ret vs₁ st₁ => exact h.elim
    | halt y => exact h

/-- One call with a slot kept: the slot holds `x` where the output calls, so after. -/
theorem slot_call {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injWWith c I env) C' C)
    {w : InjW} {sA st : H.State} (hs : StRelW w sA st) {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel w.inj) vs' vs) {b' : Nat} (hn : w.inj.map b' = none)
    (hp : w.priv b' = none) {x : H.Val} (hh : SlotHolds sA b' x) {ty : Ty}
    (hx : x.fits ty = true) (hty : H.Ty.value ty = true) {g : String} {o' : (HLang c I).FO}
    (hc : C' g vs' sA o') :
    ∃ o, C g vs st o ∧ ((∃ y, o = .halt y ∧ (HLang c I).Excuse y) ∨ SlotRes w b' ty x o' o) := by
  obtain ⟨o, ho, hr⟩ := injW_call hC hs hv (S := [b'])
    (fun b'' hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hh.1.1, hn, hp⟩) hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle, hpr, hv₁, hs₁, -, -, hfin⟩ := hr
      obtain ⟨hblk, hn₁⟩ := hfin b' (List.mem_singleton_self _)
      have hh₁ := SlotHolds.congr hblk hh
      exact ⟨w₁, hle, hpr, hv₁, hs₁, hn₁, hh₁, hh₁.load hx hty⟩
    | halt y => exact hr.elim
  | halt y' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt y => exact hr

/-- A slot the output allocates and writes before a call holds what was written after it. -/
theorem slot_survives_call {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injWWith c I env) C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel w.inj) vs' vs)
    (n addr : Nat) (fresh : List UInt8) (hfl : fresh.length = n) (hn : 32 ≤ n) {x : H.Val}
    {ty : Ty} (hx : x.fits ty = true) (hty : H.Ty.value ty = true) {g : String}
    {o' : (HLang c I).FO}
    (hc : C' g vs' ((st'.alloc .alloca n addr fresh).write (.at st'.blocks.size 0) x.cells) o') :
    ∃ o, C g vs st o ∧ ((∃ y, o = .halt y ∧ (HLang c I).Excuse y) ∨
      SlotRes w st'.blocks.size ty x o' o) := by
  obtain ⟨hs₁, -, hdom, hpriv⟩ := hs.alloc_left .alloca n addr fresh
  exact slot_call hC (hs₁.write_unmapped_left hdom hpriv 0 x.cells) hv hdom hpriv
    ((Room.fresh st' .alloca n addr fresh hfl hn).write_slot x
      (H.Val.isScalar_of_fits hx)) hx hty hc

/-- The slot is overwritten after the first call and the second call keeps the new contents. -/
theorem slot_overwritten_survives_second_call {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injWWith c I env) C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel w.inj) vs' vs)
    (n addr : Nat) (fresh : List UInt8) (hfl : fresh.length = n) (hn : 32 ≤ n) {x y : H.Val}
    {ty : Ty} (hx : x.fits ty = true) (hy : y.fits ty = true) (hty : H.Ty.value ty = true)
    {g : String} {vs₁' : List H.Val} {st₁' : H.State}
    (hc₁ : C' g vs'
      ((st'.alloc .alloca n addr fresh).write (.at st'.blocks.size 0) x.cells) (.ret vs₁' st₁'))
    {g₂ : String} {vs₂' vs₂ : List H.Val} (hv₂ : List.Forall₂ (ValRel w.inj) vs₂' vs₂)
    {o₂' : (HLang c I).FO} (hc₂ : C' g₂ vs₂' (st₁'.write (.at st'.blocks.size 0) y.cells) o₂') :
    ∃ o₁, C g vs st o₁ ∧ ((∃ z, o₁ = .halt z ∧ (HLang c I).Excuse z) ∨
      ∃ vs₁ st₁, o₁ = .ret vs₁ st₁ ∧ ∃ o₂, C g₂ vs₂ st₁ o₂ ∧
        ((∃ z, o₂ = .halt z ∧ (HLang c I).Excuse z) ∨ SlotRes w st'.blocks.size ty y o₂' o₂)) := by
  obtain ⟨hs₁, -, hdom, hpriv⟩ := hs.alloc_left .alloca n addr fresh
  obtain ⟨o₁, ho₁, hr₁⟩ := slot_call hC (hs₁.write_unmapped_left hdom hpriv 0 x.cells) hv hdom
    hpriv ((Room.fresh st' .alloca n addr fresh hfl hn).write_slot x
      (H.Val.isScalar_of_fits hx)) hx hty hc₁
  refine ⟨o₁, ho₁, hr₁.imp id fun hr₁ => ?_⟩
  cases o₁ with
  | halt z => exact hr₁.elim
  | ret vs₁ st₁ =>
    obtain ⟨w₁, hle, hpr, hv₁, hs₃, hn₁, hh₁, -⟩ := hr₁
    have hp₁ : w₁.priv st'.blocks.size = none := by rw [hpr]; exact hpriv
    obtain ⟨o₂, ho₂, hr₂⟩ := slot_call hC (hs₃.write_unmapped_left hn₁ hp₁ 0 y.cells)
      (hle.vals hv₂) hn₁ hp₁ (hh₁.1.write_slot y (H.Val.isScalar_of_fits hy)) hy hty hc₂
    exact ⟨vs₁, st₁, rfl, o₂, ho₂, hr₂.imp id (SlotRes.mono hle hpr)⟩

/-- An unchanged `alloca` on both sides between `alloc_left` and the write of the slot: the slot is
    still unmapped and not frozen, so it is writable, and it survives a call. -/
theorem slot_after_unchanged_alloca {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injWWith c I env) C' C) {w : InjW} {st' st : H.State}
    (hs : StRelW w st' st) {e' e : H.HEnv} (he : EnvRel w.inj e' e) {s : H.HStmt} {ty₂ : Ty}
    {n₂ addr₂ : Nat} {fresh₂ : List UInt8} (hsi : s.inst = .base (.alloca ty₂))
    (hn₂ : H.sizeOf c.structs H.sizeFuel ty₂ = some n₂) (ha₂ : H.AddrOk addr₂ n₂)
    (hf₂ : fresh₂.length = n₂) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel w.inj) vs' vs)
    (n addr : Nat) (fresh : List UInt8) (hfl : fresh.length = n) (hn : 32 ≤ n) {x : H.Val}
    {ty : Ty} (hx : x.fits ty = true) (hty : H.Ty.value ty = true) {g : String}
    {o' : (HLang c I).FO}
    (hc : C' g vs'
      (((st'.alloc .alloca n addr fresh).alloc .alloca n₂ addr₂ fresh₂).write
        (.at st'.blocks.size 0) x.cells) o') :
    ∃ vs₂ st₂, HStep c I e st s (.ok vs₂ st₂) ∧ ∃ o, C g vs st₂ o ∧
      ((∃ z, o = .halt z ∧ (HLang c I).Excuse z) ∨ SlotRes w st'.blocks.size ty x o' o) := by
  obtain ⟨hsA, -, hdom, hpriv⟩ := hs.alloc_left .alloca n addr fresh
  obtain ⟨r, hr, hfr⟩ := hstep_relW_frame hsA he (HStep.alloca hsi hn₂ ha₂ hf₂)
  cases r with
  | halt z => exact hfr.elim
  | ok vs₂ st₂ =>
    obtain ⟨w', hle, hpr, hv', hst, hL, -⟩ := hfr
    have hlt : st'.blocks.size < (st'.alloc .alloca n addr fresh).blocks.size := by
      simp [H.State.alloc]
    obtain ⟨-, hn'⟩ := hL st'.blocks.size hlt hdom
    have hp' : w'.priv st'.blocks.size = none := by rw [hpr]; exact hpriv
    obtain ⟨o, ho, hr'⟩ := slot_call hC (hst.write_unmapped_left hn' hp' 0 x.cells)
      (hle.vals hv) hn' hp'
      (((Room.fresh st' .alloca n addr fresh hfl hn).alloc .alloca n₂ addr₂ fresh₂).write_slot x
        (H.Val.isScalar_of_fits hx))
      hx hty hc
    exact ⟨vs₂, st₂, hr, o, ho, hr'.imp id (SlotRes.mono hle hpr)⟩

/-- Two slots: field writes to one leave the cells of the other, and the other field of the same
    slot, unchanged, and the states stay related at the same world. -/
theorem two_slots_field_writes {w : InjW} {st' st : H.State} (hs : StRelW w st' st)
    (n addr : Nat) (fresh : List UInt8) (hfl : fresh.length = n) (hn : 64 ≤ n)
    (x₁ y₁ z : H.Val) (hx₁ : x₁.isScalar = true) (hy₁ : y₁.isScalar = true)
    (hz : z.isScalar = true) {s₀ s₂ : H.State} {b₁ b₂ : Nat} (hb₁ : b₁ = st'.blocks.size)
    (hb₂ : b₂ = (st'.alloc .alloca n addr fresh).blocks.size)
    (h₀ : s₀ = (st'.alloc .alloca n addr fresh).alloc .alloca n addr fresh)
    (h₂ : s₂ = ((s₀.write (.at b₂ 0) z.cells).write (.at b₁ 0) x₁.cells).write (.at b₁ 32)
      y₁.cells) :
    StRelW w s₂ st ∧ s₂.cellsAt b₂ 0 32 = z.cells ∧ s₂.cellsAt b₁ 0 32 = x₁.cells ∧
      s₂.cellsAt b₁ 32 32 = y₁.cells := by
  subst hb₁ hb₂ h₀ h₂
  obtain ⟨hs₁, -, hdom₁, hpriv₁⟩ := hs.alloc_left .alloca n addr fresh
  obtain ⟨hs₂, -, hdom₂, hpriv₂⟩ := hs₁.alloc_left .alloca n addr fresh
  have hne : (st'.alloc .alloca n addr fresh).blocks.size ≠ st'.blocks.size := by
    simp [H.State.alloc]
  have r₁ := (Room.fresh st' .alloca n addr fresh hfl (k := 64) hn).alloc .alloca n addr fresh
  have r₂ := Room.fresh (st'.alloc .alloca n addr fresh) .alloca n addr fresh hfl (k := 32)
    (by omega)
  have t₁ := r₁.write (st'.alloc .alloca n addr fresh).blocks.size 0 z.cells
  have t₂ := (t₁.write st'.blocks.size 0 x₁.cells)
  refine ⟨((hs₂.write_unmapped_left hdom₂ hpriv₂ 0 z.cells).write_unmapped_left hdom₁ hpriv₁ 0
    x₁.cells).write_unmapped_left hdom₁ hpriv₁ 32 y₁.cells, ?_, ?_, ?_⟩
  · rw [H.cellsAt_write_ne _ _ hne, H.cellsAt_write_ne _ _ hne]
    exact H.cellsAt_write_val _ r₂.1 (by have := r₂.2; omega) z hz
  · rw [H.cellsAt_write_disjoint _ (t₂.1) _ (Or.inl (by omega))]
    exact H.cellsAt_write_val _ (t₁.1) (by have := t₁.2; omega) x₁ hx₁
  · exact H.cellsAt_write_val _ t₂.1 (by have := t₂.2; omega) y₁ hy₁

/-- A callee entered at a world where its caller froze `S₁`, which freezes and unfreezes its own
    slots `S₂` around a call, returns above its entry world with the caller's blocks still frozen
    at what they held, and no others frozen. -/
theorem callee_keeps_callers_frozen {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.injWWith c I env) C' C) {we : InjW} {st' st : H.State}
    (hs : StRelW we st' st) {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel we.inj) vs' vs)
    {S₂ : List Nat}
    (hS₂ : ∀ b' ∈ S₂, b' < st'.blocks.size ∧ we.inj.map b' = none ∧ we.priv b' = none)
    {g : String} {o' : (HLang c I).FO} (hc : C' g vs' st' o') {S₁ : List Nat}
    (hS₁ : ∀ b' ∈ S₁, ∃ blk, we.priv b' = some blk) :
    ∃ o, C g vs st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨
      match o', o with
      | .ret _ st₁', .ret _ st₁ =>
        ∃ w₁, InjW.le we w₁ ∧ w₁.priv = we.priv ∧ StRelW w₁ st₁' st₁ ∧
          ∀ b' ∈ S₁, ∃ blk, w₁.priv b' = some blk ∧ st₁'.blocks[b']? = some blk
      | .halt x', .halt x => x' = x
      | _, _ => False) := by
  obtain ⟨o, ho, hr⟩ := injW_call hC hs hv hS₂ hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle, hpr, -, hs₁, -⟩ := hr
      refine ⟨w₁, hle, hpr, hs₁, fun b' hb => ?_⟩
      obtain ⟨blk, hp⟩ := hS₁ b' hb
      exact ⟨blk, hle.priv hp, (hs₁.priv_ok (hle.priv hp)).2⟩
    | halt y => exact hr.elim
  | halt y' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt y => exact hr

/-- A pair below the output's watermark is not an extension. -/
theorem not_le_of_pair_below_nL : ¬ InjW.le { InjW.empty with nL := 5, nR := 5 }
    { inj := Inj.empty.extend 3 7 rfl (fun _ => by simp [Inj.empty]), nL := 5, nR := 8,
      priv := fun _ => none } := by
  intro h
  have := h.sep (b' := 3) (b := 7) (by simp [Inj.extend, Inj.empty]) rfl
  simp at this

/-- A pair below the input's watermark is not an extension. -/
theorem not_le_of_pair_below_nR : ¬ InjW.le { InjW.empty with nL := 5, nR := 5 }
    { inj := Inj.empty.extend 6 3 rfl (fun _ => by simp [Inj.empty]), nL := 7, nR := 5,
      priv := fun _ => none } := by
  intro h
  have := h.sep (b' := 6) (b := 3) (by simp [Inj.extend, Inj.empty]) rfl
  simp at this

/-- A pair at the watermarks is an extension. -/
theorem le_of_pair_at_watermarks : InjW.le { InjW.empty with nL := 5, nR := 5 }
    { inj := Inj.empty.extend 5 5 rfl (fun _ => by simp [Inj.empty]), nL := 6, nR := 6,
      priv := fun _ => none } where
  nL := by decide
  nR := by decide
  inj := fun _ _ h => by simp [InjW.empty, Inj.empty] at h
  sep := fun {b' b} h h0 => by
    by_cases hb : b' = 5
    · subst hb
      simp [Inj.extend, Inj.empty] at h
      subst h
      exact ⟨by decide, by decide⟩
    · simp [Inj.extend, Inj.empty, hb] at h
  priv := fun h => by simp [InjW.empty] at h

/-- The identity refinement through the world with private blocks, for any section. -/
example (S : H.HSection) : H.SecRefines S S := secRefinesH_refl_injW S

end Fe.Sonatina.Cfg.InjWTests
