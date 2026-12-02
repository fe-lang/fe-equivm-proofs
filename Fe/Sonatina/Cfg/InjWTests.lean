import Fe.Sonatina.Cfg.InjW

/-!
# Tests of the injection world with private blocks (`Cfg/InjW.lean`)

The interface is usable at a `call`: the output allocates a slot the input lacks, writes it, and
calls through an abstract `CallLe` (`slot_survives_call`); what a pass proof needs afterwards is
there, the slot holds what was written, at a world above the first.  A callee that freezes and
unfreezes its own slots leaves the caller's frozen blocks frozen (`callee_keeps_callers_frozen`).
The separation of an extension rejects a pair below a watermark (`not_le_of_pair_below_nL`,
`not_le_of_pair_below_nR`).
-/

namespace Fe.Sonatina.Cfg.InjWTests

open Ethereum Fe.Sonatina

variable {c : H.Ctx} {I : ExecutionEnv} {env : InjW → H.HEnv → H.HEnv → Prop}

/-- What the caller learns of the call that returned: the results related at a world above `w`,
    and what the slot holds. -/
def SlotRes (w : InjW) (b' : Nat) (ty : Ty) (x : H.Val) :
    FOut H.Val H.State H.Outcome → FOut H.Val H.State H.Outcome → Prop
  | .ret vs₁' st₁', .ret vs₁ st₁ =>
    ∃ w₁, InjW.le w w₁ ∧ List.Forall₂ (ValRel w₁.inj) vs₁' vs₁ ∧ StRelW w₁ st₁' st₁ ∧
      st₁'.load b' 0 ty = some x
  | .halt x', .halt x => x' = x
  | _, _ => False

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
  have hs₂ := hs₁.write_unmapped_left hdom hpriv 0 x.cells
  have hsize : ((st'.alloc .alloca n addr fresh).write (.at st'.blocks.size 0) x.cells).blocks.size
      = st'.blocks.size + 1 := by
    rw [H.write_blocks_size]
    simp [H.State.alloc]
  have hlt : st'.blocks.size < (st'.alloc .alloca n addr fresh).blocks.size := by
    simp [H.State.alloc]
  obtain ⟨o, ho, hr⟩ := injW_call hC hs₂ hv (S := [st'.blocks.size])
    (fun b' hb => by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨by omega, hdom, hpriv⟩) hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle, hv₁, hs₃, -, -, hfin⟩ := hr
      obtain ⟨hblk, -, -⟩ := hfin st'.blocks.size (List.mem_singleton_self _)
      refine ⟨w₁, hle, hv₁, hs₃, H.load_of_cells ?_ hx hty⟩
      rw [H.cellsAt_congr hblk]
      refine H.cellsAt_write_val _ hlt ?_ x
      simp [H.State.alloc, hfl, hn]
    | halt y => exact hr.elim
  | halt y' =>
    cases o with
    | ret vs₁ st₁ => exact hr.elim
    | halt y => exact hr

/-- A callee entered at a world where its caller froze `S₁`, which freezes and unfreezes its own
    slots `S₂` around a call, returns above its entry world with the caller's blocks still frozen
    at what they held. -/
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
        ∃ w₁, InjW.le we w₁ ∧ StRelW w₁ st₁' st₁ ∧
          ∀ b' ∈ S₁, ∃ blk, w₁.priv b' = some blk ∧ st₁'.blocks[b']? = some blk
      | .halt x', .halt x => x' = x
      | _, _ => False) := by
  obtain ⟨o, ho, hr⟩ := injW_call hC hs hv hS₂ hc
  refine ⟨o, ho, hr.imp id fun hr => ?_⟩
  cases o' with
  | ret vs₁' st₁' =>
    cases o with
    | ret vs₁ st₁ =>
      obtain ⟨w₁, hle, -, hs₁, -⟩ := hr
      refine ⟨w₁, hle, hs₁, fun b' hb => ?_⟩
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
