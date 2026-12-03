import Fe.Sonatina.Stage3.Steps.MemLegStore

/-!
# Filling a slot (`s3/memleg3`)

`fill_slot`: the output runs the window of the leaves of an aggregate into its slot
(`copyWin_run`), from sources that read what the aggregate has: the slot then holds the leaves,
related to the aggregate's, the states stay related (the slot is unmapped and private), the other
blocks, the sizes of all and the environment (but the window's new ids) are as they were.  It is
what the windows of an `agg.make`, a loaded aggregate or a view with a slot, and an aggregate
phi's copy have in common.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

section fill

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps lds : List Nat}

theorem fill_slot (G : Spec c.structs f f' m geps lds) {C' : CallRel (HLang c I)}
    {sl : Nat} {T : Ty} {ls : List Leaf} {srcs : List LeafSrc} {gs lds' : List Nat}
    {body body' : List HStmt} {v : H.Val} {w : InjW} {e' : HEnv} {st' st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (hsl : m.slots.lookup sl = some T) (hlay : aggLayout c.structs T = some ls)
    (hw : copyWin T (.var sl) (m.rn) ls srcs body = some (gs, lds', body'))
    (hgs : ∀ g ∈ gs, g ∈ geps) (hls : ∀ x ∈ lds', x ∈ lds)
    (hslots : SlotsOk c.structs m w st' e') (hstw : StRelW w st' st)
    (hsrcs : ∀ b₀, e'[sl]? = some (.ptr b₀ 0) → SrcsPre c.structs (m.rn) e' st' b₀ 0 0 srcs)
    (hfr : ∀ x ∈ geps ++ lds, ∀ s ∈ srcs, x ∉ s.ids (m.rn))
    (hfit : v.fitsIn c.structs T = true)
    (hrelS : ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us → ValsRel w.inj us v.leaves)
    (h : ExecBodyO (HLang c I) C' e' body st' o') :
    ∃ (b₀ : Nat) (us : List H.Val) (ea : HEnv), e'[sl]? = some (.ptr b₀ 0) ∧
      ValsRel w.inj us v.leaves ∧ (∀ y, y ∉ gs ++ lds' → ea[y]? = e'[y]?) ∧
      ExecBodyO (HLang c I) C' ea body' (writeLeaves st' b₀ 0 us) o' ∧
      StRelW w (writeLeaves st' b₀ 0 us) st ∧
      SlotsOk c.structs m w (writeLeaves st' b₀ 0 us) ea ∧
      (∀ b₂, b₂ ≠ b₀ → (writeLeaves st' b₀ 0 us).blocks[b₂]? = st'.blocks[b₂]?) ∧
      (∀ p ∈ m.slots, p.1 ≠ sl → ∀ b₂, e'[p.1]? = some (.ptr b₂ 0) → b₂ ≠ b₀) ∧
      ∀ j (hj : j < us.length), (writeLeaves st' b₀ 0 us).cellsAt b₀ (32 * j) 32 = us[j].cells := by
  obtain ⟨b₀, blk₀, n, hep, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ :=
    hslots (sl, T) (Steps.mem_of_lookup hsl)
  obtain ⟨-, -, hleaves, hne, hsize, hlk⟩ := aggLayout_spec hlay
  have hn' : n = 32 * ls.length := by
    have h1 : H.sizeOf c.structs sizeFuel T = some n := hn
    rw [hsize] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨hb₀, hbk⟩ := Array.getElem?_eq_some_iff.mp hbl
  have hslid : sl ∈ m.slots.map (·.1) :=
    List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hsl)
  have hdis : ∀ g ∈ gs, g ∉ lds' := fun g hg hm => G.ld_ne_gep (hls _ hm) (hgs g hg) rfl
  have hfr' : ∀ x ∈ gs ++ lds', x ∉ (Operand.var sl).ids ∧ ∀ s ∈ srcs, x ∉ s.ids (m.rn) := by
    intro x hx
    have hxn := Spec.new_of hgs hls hx
    refine ⟨fun hm => ?_, fun s hs' => hfr x hxn s hs'⟩
    have : x = sl := by simpa [Operand.ids] using hm
    exact G.new_ne_slot hxn hslid this
  obtain ⟨us, ea, hfit'', hsrc'', hea, hrest⟩ := copyWin_run (c := c) (I := I) (C := C')
    (T := T) (dst := .var sl) (ren := m.rn) (d := b₀) (off := 0) ls srcs 0 body gs
    lds' body' e' st' blk₀ o' hw (by simpa [H.evalOp] using hep)
    (fun i l hl => by rw [Nat.zero_add]; exact hlk i l hl)
    (hsrcs b₀ hep) hbl (by omega) (by omega) hfr' hdis h
  have hrel := hrelS us hsrc''
  have hlen : us.length = ls.length := hfit''.length_eq
  obtain ⟨v₀, vs₀, rfl⟩ : ∃ v₀ vs₀, us = v₀ :: vs₀ := by
    cases us with
    | nil =>
      exfalso
      apply hne
      cases ls with
      | nil => rfl
      | cons x xs => simp at hlen
    | cons v vs => exact ⟨v, vs, rfl⟩
  simp only [Nat.mul_zero, Nat.zero_add] at hrest
  have hsc : ∀ x ∈ v₀ :: vs₀, x.isScalar = true := forall₂_fits_scalar_leaf hfit''
  refine ⟨b₀, v₀ :: vs₀, ea, hep, hrel, hea, hrest, writeLeaves_private hstw hum hpr 0 v₀ vs₀ hsc,
    ?_, fun b₂ hne₂ => writeLeaves_blocks_ne st' hne₂ 0 v₀ vs₀ hsc, ?_, ?_⟩
  · have hsl' : ∀ p ∈ m.slots, ea[p.1]? = e'[p.1]? := fun p hp =>
      hea _ (fun hx => G.new_ne_slot (Spec.new_of hgs hls hx)
        (List.mem_map_of_mem (f := (·.1)) hp) rfl)
    exact slots_frame hslots hsl' fun _ _ h₂ => writeLeaves_size_get (b := b₀) st' 0 hsc h₂
  · intro p hp hpne b₂ hb₂ hbb
    obtain ⟨b₃, -, -, hep₃, -, -, -, -, -, -, -, -⟩ := hslots p hp
    have hb₃ : b₂ = b₃ := by
      have : e'[p.1]? = some (.ptr b₃ 0) := hep₃
      rw [hb₂] at this
      simpa using this
    have := hdist p hp (by show e'[p.1]? = _; rw [hb₂, hbb])
    exact hpne this
  · intro j hj
    have hsz₂ : 0 + 32 * (v₀ :: vs₀).length ≤ st'.blocks[b₀].bytes.size := by
      rw [hbk, hbs, hlen, hn']
      omega
    have := cellsAt_writeLeaves st' hb₀ v₀ vs₀ hsc hsz₂ hj
    rwa [Nat.zero_add] at this

end fill

end Fe.Sonatina.Stage3.Place.MemLeg
