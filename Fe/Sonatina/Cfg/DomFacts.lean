import Fe.Sonatina.Cfg.DefinedH

/-!
# Dominance facts for a value an instruction defines (`s3/memleg`)

A pass that moves a read of a value's operands past other code (the legalization's aggregate
`mstore`, which reads an `agg.make`'s operands where the `agg.make` is used) needs: while a value
`a` whose definition dominates a point is in scope, none of the operands `x` it was made from is
redefined.  A redefinition of `x` is a statement or a phi that defines `x`; `x` dominated `a`'s
definition, which dominated the point, so `x`'s definition is before the point and before itself:
`Before` is strict, transitive and, on a tree with a root, irreflexive through the antisymmetry of
`DomTree.Anc` (`DomTree.anc_antisymm`).

* `StmtAt F b k v`: `v` is a result of statement `k` of block `b`; definitions are unique
  (`UniqueDefs`, from `ssa`), so a value has one such place and is no parameter or phi.
* `domAt_stmt`: for such a `v`, `DomAt F T b k v` is `Before T (def) (b, k)`.
* `no_clobber_stmt`, `no_clobber_phi`: the redefinition above is impossible, for a statement of
  the block and for the phis of a block entered.
* `domAt_succ`, `domAt_edge`, `no_domAt_entry`: what is in scope after a statement, at a successor
  from the end of its predecessor, and at the first point of the entry (nothing defined by a
  statement).
-/

namespace Fe.Sonatina.Cfg.DefinedH

open Fe.Sonatina Fe.Sonatina.Steps

section

variable {F : Func}

/-- `v` is a result of statement `k` of block `b`. -/
def StmtAt (F : Func) (b k v : Nat) : Prop :=
  ∃ blk s, F.block? b = some blk ∧ blk.body[k]? = some s ∧ v ∈ s.dsts.map (·.1)

theorem StmtAt.def_mem {b k v : Nat} (h : StmtAt F b k v) : (v, Def.stmt b k) ∈ defList F := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  have hmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
  have := stmt_def hmem hs hd
  rwa [hid] at this

theorem StmtAt.unique (hU : UniqueDefs F) {b k b' k' v : Nat} (h : StmtAt F b k v)
    (h' : StmtAt F b' k' v) : b = b' ∧ k = k' := by
  have := hU.fn h.def_mem h'.def_mem
  simpa using this

theorem StmtAt.not_phi (hU : UniqueDefs F) {b k v : Nat} (h : StmtAt F b k v) {blk : Block}
    (hblk : blk ∈ F.blocks) {φ : Phi} (hφ : φ ∈ blk.phis) (hv : φ.dst = v) : False := by
  have := hU.fn h.def_mem (hv ▸ phi_def hblk hφ)
  cases this

theorem StmtAt.not_param (hU : UniqueDefs F) {b k v : Nat} (h : StmtAt F b k v)
    {p : Nat × Ty} (hp : p ∈ F.params) (hv : p.1 = v) : False := by
  have := hU.fn h.def_mem (hv ▸ param_def hp)
  cases this

/-- What dominates a point, for a value a statement defines: a statement of the block before it,
    or a statement of a strict ancestor. -/
theorem domAt_stmt (hU : UniqueDefs F) {T : DomTree} {b k ba ka v : Nat}
    (hS : StmtAt F ba ka v) :
    DomAt F T b k v ↔ (ba = b ∧ ka < k) ∨ (ba ≠ b ∧ T.Anc ba b) := by
  constructor
  · rintro (hp | ⟨blk, hblk, hphi | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, hanc, blk, hblk, hdef⟩)
    · obtain ⟨p, hp', hpv⟩ := List.mem_map.mp hp
      exact (hS.not_param hU hp' hpv).elim
    · obtain ⟨φ, hφ, hv⟩ := List.mem_map.mp hphi
      exact (hS.not_phi hU (List.mem_of_find?_eq_some hblk) hφ hv).elim
    · have h2 : StmtAt F b j v := ⟨blk, s, hblk, hs, hv⟩
      obtain ⟨h₁, h₂⟩ := hS.unique hU h2
      exact .inl ⟨h₁, h₂ ▸ hj⟩
    · rcases hdef with hphi | ⟨s, hs, hv⟩
      · obtain ⟨φ, hφ, hv⟩ := List.mem_map.mp hphi
        exact (hS.not_phi hU (List.mem_of_find?_eq_some hblk) hφ hv).elim
      · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
        have h2 : StmtAt F d j v := ⟨blk, s, hblk, hj, hv⟩
        obtain ⟨h₁, -⟩ := hS.unique hU h2
        exact .inr ⟨h₁ ▸ hne, h₁ ▸ hanc⟩
  · rintro (⟨h₁, hk⟩ | ⟨hne, hanc⟩)
    · obtain ⟨blk, s, hblk, hs, hv⟩ := hS
      exact Or.inr (Or.inl ⟨blk, h₁ ▸ hblk, Or.inr ⟨ka, hk, s, hs, hv⟩⟩)
    · obtain ⟨blk, s, hblk, hs, hv⟩ := hS
      exact Or.inr (Or.inr ⟨ba, hne, hanc, blk, hblk, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩)

/-- The point `(b₁, k₁)` is strictly before `(b₂, k₂)`: earlier in the block, or in a strict
    ancestor. -/
def Before (T : DomTree) (b₁ k₁ b₂ k₂ : Nat) : Prop :=
  (b₁ = b₂ ∧ k₁ < k₂) ∨ (b₁ ≠ b₂ ∧ T.Anc b₁ b₂)

theorem Before.irrefl {T : DomTree} {b k : Nat} : ¬ Before T b k b k := by
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact Nat.lt_irrefl _ h
  · exact h rfl

/-- `Before` is transitive, below a block reachable from the root. -/
theorem Before.trans {T : DomTree} {e b₃ : Nat} (hroot : T.idom.find? e = none)
    (hre : T.Anc e b₃) {b₁ k₁ b₂ k₂ k₃ : Nat} (h₁ : Before T b₁ k₁ b₂ k₂)
    (h₂ : Before T b₂ k₂ b₃ k₃) : Before T b₁ k₁ b₃ k₃ := by
  rcases h₁ with ⟨e₁, l₁⟩ | ⟨ne₁, a₁⟩ <;> rcases h₂ with ⟨e₂, l₂⟩ | ⟨ne₂, a₂⟩
  · subst e₁; subst e₂; exact .inl ⟨rfl, Nat.lt_trans l₁ l₂⟩
  · subst e₁; exact .inr ⟨ne₂, a₂⟩
  · subst e₂; exact .inr ⟨ne₁, a₁⟩
  · refine .inr ⟨fun h => ?_, a₁.trans a₂⟩
    subst h
    exact ne₁ (DomTree.anc_antisymm hroot hre a₂ a₁).symm

/-- A value cannot be redefined while a value made from it is in scope: if `a`'s definition
    dominates the statement `(b, k)` and the value `x` dominates `a`'s definition, `x` is not a
    result of `(b, k)`.  `b` is below the root. -/
theorem no_clobber_stmt (hU : UniqueDefs F) {T : DomTree} {e b k ba ka a x : Nat}
    (hroot : T.idom.find? e = none) (hre : T.Anc e b) (hSa : StmtAt F ba ka a)
    (hSx : StmtAt F b k x) (ha : DomAt F T b k a) (hxa : DomAt F T ba ka x) : False := by
  have h1 := (domAt_stmt hU hSa).mp ha
  have h2 := (domAt_stmt hU hSx).mp hxa
  exact Before.irrefl (Before.trans hroot hre h2 h1)

/-- The same for the phis of a block `b` entered: a value that dominates a value `a` defined
    before `b` is not a phi of `b`. -/
theorem no_clobber_phi (hU : UniqueDefs F) {T : DomTree} {e b ba ka a x : Nat} {blk : Block}
    (hroot : T.idom.find? e = none) (hre : T.Anc e b) (hb : F.block? b = some blk)
    (hx : x ∈ blk.phis.map (·.dst)) (hSa : StmtAt F ba ka a) (ha : DomAt F T b 0 a)
    (hxa : DomAt F T ba ka x) : False := by
  have hbmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hx
  have hphi : (x, Def.phi b) ∈ defList F := by
    have := phi_def hbmem hφ
    rwa [hφx, hid] at this
  have hba : ba ≠ b ∧ T.Anc ba b := by
    rcases (domAt_stmt hU hSa).mp ha with ⟨-, h⟩ | h
    · exact absurd h (Nat.not_lt_zero _)
    · exact h
  obtain ⟨hne, hanc⟩ := hba
  rcases hxa with hp | ⟨blk', hblk', hphi' | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne', hanc', blk', hblk', hdef⟩
  · obtain ⟨p, hp', hpv⟩ := List.mem_map.mp hp
    have h1 : (x, Def.param) ∈ defList F := by
      have := param_def hp'
      rwa [hpv] at this
    have := hU.fn h1 hphi
    cases this
  · obtain ⟨φ', hφ', hv'⟩ := List.mem_map.mp hphi'
    have hid' : blk'.id = ba := by simpa using List.find?_some hblk'
    have h1 : (x, Def.phi ba) ∈ defList F := by
      have := phi_def (List.mem_of_find?_eq_some hblk') hφ'
      rwa [hv', hid'] at this
    have := hU.fn h1 hphi
    injection this with h
    exact hne h
  · have hS : StmtAt F ba j x := ⟨blk', s, hblk', hs, hv⟩
    have := hU.fn hS.def_mem hphi
    cases this
  · have hid' : blk'.id = d := by simpa using List.find?_some hblk'
    rcases hdef with hphi' | ⟨s, hs, hv⟩
    · obtain ⟨φ', hφ', hv'⟩ := List.mem_map.mp hphi'
      have h1 : (x, Def.phi d) ∈ defList F := by
        have := phi_def (List.mem_of_find?_eq_some hblk') hφ'
        rwa [hv', hid'] at this
      have := hU.fn h1 hphi
      injection this with h
      subst h
      exact hne (DomTree.anc_antisymm hroot hre hanc hanc')
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
      have hS : StmtAt F d j x := ⟨blk', s, hblk', hj, hv⟩
      have := hU.fn hS.def_mem hphi
      cases this

/-- What is in scope after a statement: what was before it, or the statement's results. -/
theorem domAt_succ {T : DomTree} {b k v : Nat} {blk : Block} {s : Stmt}
    (hb : F.block? b = some blk) (hs : blk.body[k]? = some s) (h : DomAt F T b (k + 1) v) :
    DomAt F T b k v ∨ v ∈ s.dsts.map (·.1) := by
  rcases h with hp | ⟨blk', hblk', hphi | ⟨j, hj, s', hs', hv⟩⟩ | hanc
  · exact .inl (.inl hp)
  · exact .inl (.inr (.inl ⟨blk', hblk', .inl hphi⟩))
  · by_cases hjk : j < k
    · exact .inl (.inr (.inl ⟨blk', hblk', .inr ⟨j, hjk, s', hs', hv⟩⟩))
    · have hjk' : j = k := by omega
      subst hjk'
      rw [hb] at hblk'
      cases hblk'
      rw [hs] at hs'
      cases hs'
      exact .inr hv
  · exact .inl (.inr (.inr hanc))

/-- A value a statement defines is in scope at the end of a predecessor of the point after the
    first statements of a block's entry: from the entry `d` (point 0) to the end of its
    predecessor `p`, for a reachable `p`. -/
theorem domAt_edge (hU : UniqueDefs F) {T : DomTree} (hv : T.valid F = true)
    {p d ba ka a : Nat} {blkp : Block} (hp : (T.reach.find? p).isSome = true)
    (hedge : Edge F p d) (hpb : F.block? p = some blkp)
    (hS : StmtAt F ba ka a) (h : DomAt F T d 0 a) : DomAt F T p blkp.body.length a := by
  rcases (domAt_stmt hU hS).mp h with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  · rcases DomTree.anc_of_edge hv hp hedge hanc with hba | hanc'
    · exact absurd hba hne
    · refine (domAt_stmt hU hS).mpr ?_
      by_cases hbp : ba = p
      · subst hbp
        obtain ⟨blk, s, hblk, hs, -⟩ := hS
        rw [hpb] at hblk
        cases hblk
        exact .inl ⟨rfl, (List.getElem?_eq_some_iff.mp hs).1⟩
      · exact .inr ⟨hbp, hanc'⟩

/-- The entry's first point has no value a statement defines in scope. -/
theorem no_domAt_entry (hU : UniqueDefs F) {T : DomTree} {e ba ka a : Nat}
    (hroot : T.idom.find? e = none) (hS : StmtAt F ba ka a) :
    ¬ DomAt F T e 0 a := by
  intro h
  rcases (domAt_stmt hU hS).mp h with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact Nat.not_lt_zero _ hk
  · cases hanc with
    | refl => exact hne rfl
    | step hi _ => rw [hroot] at hi; cases hi

end

end Fe.Sonatina.Cfg.DefinedH
