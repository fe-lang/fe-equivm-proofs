import Fe.Sonatina.Stage3.Steps.ObjLowerCells

/-!
# The folded store (`s3/enumtier`, step 3)

`foldedStore_poison_refines`: the output of a folded `enum.make; obj.store` writes the cells of the active fields and then the
tag, and leaves every other payload cell as it was; the input writes the tag, the fields' cells and, for the rest of the
payload, poison.  The states stay related by `StP`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- A write of poison to the input alone keeps the relation: a poison cell is refined by any cell. -/
theorem StP.write_poison_in {st' st : H.State} (h : StP st' st) (b o : Nat) (pad : List H.MByte)
    (hp : ∀ c ∈ pad, c = .poison) : StP st' (st.write (.at b o) pad) := by
  refine ⟨h.world, h.heapReq, by rw [write_blocks_size]; exact h.size, ?_, h.pf⟩
  intro b' blk hb
  rw [write_blocks_get?] at hb
  cases hb0 : st.blocks[b']? with
  | none => rw [hb0] at hb; cases hb
  | some blk0 =>
    rw [hb0] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    obtain ⟨blk0', hb0', hB⟩ := h.get? hb0
    refine ⟨blk0', hb0', ?_⟩
    by_cases hbb : b' = b
    · simp only [hbb, if_true] at hb
      subst hb
      refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_, fun i => ?_⟩
      · simp only [foldl_set_size, hB.2.2.2.1]
      · simp only [foldl_set_getD o (.byte 0), Nat.add_zero]
        by_cases hi : o ≤ i ∧ i < blk0.bytes.size
        · rw [if_pos hi]
          cases hpi : pad[i - o]? with
          | none => simpa [hpi] using hB.2.2.2.2 i
          | some c =>
            have := hp c (List.mem_of_getElem? hpi)
            simp [hpi, this, MByteP]
        · rw [if_neg hi]
          exact hB.2.2.2.2 i
    · simp only [hbb, if_false] at hb
      subst hb
      exact hB

theorem foldl_set_comm (o₁ o₂ : Nat) (A B : List H.MByte) (h : o₁ + A.length ≤ o₂ ∨ o₂ + B.length ≤ o₁)
    (arr : Array H.MByte) :
    B.zipIdx.foldl (fun a (c, k) => a.set! (o₂ + k) c) (A.zipIdx.foldl (fun a (c, k) => a.set! (o₁ + k) c) arr) =
      A.zipIdx.foldl (fun a (c, k) => a.set! (o₁ + k) c) (B.zipIdx.foldl (fun a (c, k) => a.set! (o₂ + k) c) arr) := by
  apply Array.ext
  · rw [foldl_set_size, foldl_set_size, foldl_set_size, foldl_set_size]
  · intro j h1 h2
    have hsz : j < arr.size := by
      have := h1
      rw [foldl_set_size, foldl_set_size] at this
      exact this
    rw [Array.getElem_eq_getD (MByte.byte 0), Array.getElem_eq_getD (MByte.byte 0)]
    have eA := foldl_set_getD o₁ (MByte.byte 0) A 0 arr j
    have eB := foldl_set_getD o₂ (MByte.byte 0) B 0 arr j
    have eAB := foldl_set_getD o₁ (MByte.byte 0) A 0 (B.zipIdx.foldl (fun a (c, k) => a.set! (o₂ + k) c) arr) j
    have eBA := foldl_set_getD o₂ (MByte.byte 0) B 0 (A.zipIdx.foldl (fun a (c, k) => a.set! (o₁ + k) c) arr) j
    simp only [foldl_set_size, Nat.add_zero] at eA eB eAB eBA
    rw [eBA, eAB, eA, eB]
    simp only [hsz, and_true]
    by_cases hA : o₁ ≤ j ∧ j < o₁ + A.length
    · have hB : ¬ (o₂ ≤ j ∧ j < o₂ + B.length) := by omega
      have hBn : o₂ ≤ j → B[j - o₂]? = none := fun hh => List.getElem?_eq_none (by omega)
      by_cases hc : o₂ ≤ j
      · simp [hA.1, hc, hBn hc]
      · simp [hA.1, hc]
    · have hAn : o₁ ≤ j → A[j - o₁]? = none := fun hh => List.getElem?_eq_none (by omega)
      by_cases hB : o₂ ≤ j ∧ j < o₂ + B.length
      · have hBn : o₁ ≤ j → A[j - o₁]? = none := hAn
        by_cases hc : o₁ ≤ j
        · simp [hB.1, hc, hBn hc]
        · simp [hB.1, hc]
      · have hBn : o₂ ≤ j → B[j - o₂]? = none := fun hh => List.getElem?_eq_none (by omega)
        by_cases hc : o₁ ≤ j <;> by_cases hd : o₂ ≤ j <;> simp [hc, hd, hAn, hBn]

/-- Two writes to disjoint runs of one block commute. -/
theorem write_comm (st : H.State) (b o₁ o₂ : Nat) (A B : List H.MByte)
    (h : o₁ + A.length ≤ o₂ ∨ o₂ + B.length ≤ o₁) :
    (st.write (.at b o₁) A).write (.at b o₂) B = (st.write (.at b o₂) B).write (.at b o₁) A := by
  simp only [State.write]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hi : i = b
    · subst hi
      simp only [Array.getElem_modify_self]
      rw [foldl_set_comm o₁ o₂ A B h]
    · simp [Array.getElem_modify_of_ne (Ne.symm hi)]

/-- The folded store: the output writes the fields' cells after the tag's word, then the tag, and the input writes the tag,
    the fields' cells and poison for the rest of the payload. -/
theorem foldedStore_poison_refines {st' st : H.State} (h : StP st' st) (b o : Nat) {tag' tag Q cf pad : List H.MByte}
    (htag : List.Forall₂ H.MByteP tag' tag) (hQ : List.Forall₂ H.MByteP Q cf) (hnpt : ∀ c ∈ tag', c ≠ .poison)
    (hnpq : ∀ c ∈ Q, c ≠ .poison) (hpad : ∀ c ∈ pad, c = .poison) :
    StP ((st'.write (.at b (o + tag.length)) Q).write (.at b o) tag')
      (st.write (.at b o) (tag ++ cf ++ pad)) := by
  have hl : tag'.length = tag.length := htag.length_eq
  rw [write_comm st' b (o + tag.length) o Q tag' (Or.inr (by omega)), write_append, write_append,
    List.length_append]
  exact StP.write_poison_in ((h.write (.at b o) htag hnpt).write (.at b (o + tag.length)) hQ hnpq) b _ pad hpad

end Fe.Sonatina.Stage3.Place.ObjLower
