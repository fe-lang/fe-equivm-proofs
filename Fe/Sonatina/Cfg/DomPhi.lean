import Fe.Sonatina.Cfg.DomFacts

/-!
# Dominance facts for the value a phi defines (`s3/memleg3`)

`Cfg/DomFacts.lean` covers the values statements define; the legalization of an aggregate `phi`
needs the same for a value a phi defines: it has one block (`PhiAt.unique`), no statement defines it
(`PhiAt.not_stmt`), it is in scope at every point of the blocks the phi's block dominates, itself
included (`domAt_phi`), and from the entry of a block that is not its own to the end of any
reachable predecessor (`domAt_edge_phi`).  The entry block has no phis (`cfgOk`), so it has none in
scope there.
-/

namespace Fe.Sonatina.Cfg.DefinedH

open Fe.Sonatina Fe.Sonatina.Steps

section

variable {F : Func}

/-- `v` is the result of a phi of block `b`. -/
def PhiAt (F : Func) (b v : Nat) : Prop :=
  ∃ blk, F.block? b = some blk ∧ v ∈ blk.phis.map (·.dst)

theorem PhiAt.def_mem {b v : Nat} (h : PhiAt F b v) : (v, Def.phi b) ∈ defList F := by
  obtain ⟨blk, hb, hv⟩ := h
  have hmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hv
  have := phi_def hmem hφ
  rwa [hid] at this

theorem PhiAt.unique (hU : UniqueDefs F) {b b' v : Nat} (h : PhiAt F b v) (h' : PhiAt F b' v) :
    b = b' := by
  have := hU.fn h.def_mem h'.def_mem
  injection this

theorem PhiAt.not_stmt (hU : UniqueDefs F) {b b' k v : Nat} (h : PhiAt F b v)
    (hs : StmtAt F b' k v) : False := by
  have := hU.fn h.def_mem hs.def_mem
  cases this

theorem PhiAt.not_param (hU : UniqueDefs F) {b v : Nat} (h : PhiAt F b v) {p : Nat × Ty}
    (hp : p ∈ F.params) (hv : p.1 = v) : False := by
  have := hU.fn h.def_mem (hv ▸ param_def hp)
  cases this

/-- What dominates a point, for a value a phi defines: the phi's block is an ancestor of the
    point's block (or is it). -/
theorem domAt_phi (hU : UniqueDefs F) {T : DomTree} {b k ba v : Nat} (hP : PhiAt F ba v) :
    DomAt F T b k v ↔ T.Anc ba b := by
  constructor
  · rintro (hp | ⟨blk, hblk, hphi | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, hanc, blk, hblk, hdef⟩)
    · obtain ⟨p, hp', hpv⟩ := List.mem_map.mp hp
      exact (hP.not_param hU hp' hpv).elim
    · have h2 : PhiAt F b v := ⟨blk, hblk, hphi⟩
      rw [hP.unique hU h2]
      exact .refl
    · exact (hP.not_stmt hU ⟨blk, s, hblk, hs, hv⟩).elim
    · rcases hdef with hphi | ⟨s, hs, hv⟩
      · have h2 : PhiAt F d v := ⟨blk, hblk, hphi⟩
        rw [hP.unique hU h2]
        exact hanc
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
        exact (hP.not_stmt hU ⟨blk, s, hblk, hj, hv⟩).elim
  · intro hanc
    obtain ⟨blk, hblk, hv⟩ := hP
    by_cases hba : ba = b
    · subst hba
      exact Or.inr (Or.inl ⟨blk, hblk, Or.inl hv⟩)
    · exact Or.inr (Or.inr ⟨ba, hba, hanc, blk, hblk, Or.inl hv⟩)

/-- A value a phi of another block defines is in scope at the end of a reachable predecessor, if it
    is at the entry of the block. -/
theorem domAt_edge_phi (hU : UniqueDefs F) {T : DomTree} (hv : T.valid F = true)
    {p d ba a : Nat} {blkp : Block} (hp : (T.reach.find? p).isSome = true)
    (hedge : Edge F p d) (hP : PhiAt F ba a) (hne : ba ≠ d) (h : DomAt F T d 0 a) :
    DomAt F T p blkp.body.length a := by
  rw [domAt_phi hU hP] at h ⊢
  exact (DomTree.anc_of_edge hv hp hedge h).resolve_left hne

/-- The entry has no phis, so none is in scope at its first point. -/
theorem no_domAt_entry_phi (hU : UniqueDefs F) {T : DomTree} {e ba a : Nat} {blke : Block}
    (hroot : T.idom.find? e = none) (hP : PhiAt F ba a) (he : F.block? e = some blke)
    (hnp : blke.phis = []) : ¬ DomAt F T e 0 a := by
  intro h
  rw [domAt_phi hU hP] at h
  have hba : ba = e := by
    cases h with
    | refl => rfl
    | step hi _ => rw [hroot] at hi; cases hi
  subst hba
  obtain ⟨blk, hblk, hv⟩ := hP
  rw [he] at hblk
  cases hblk
  rw [hnp] at hv
  simp at hv

end

end Fe.Sonatina.Cfg.DefinedH
