import Fe.Sonatina.Stage3.Steps.ObjLowerVT
import Fe.Sonatina.Stage3.Steps.ObjLowerGen
import Fe.Sonatina.Stage3.Steps.ObjLowerCast
import Fe.Sonatina.Steps.SchemasPair

/-!
# Read after write on the part tree of an enum value (`s3/enumtier`, step 3)

The value-level half of the unfolded `enum.make`: `Part.set` writes an operand at a path of a part tree.  The operand is
still held at the path after every later write at an incomparable path (`Part.set_keeps`), the only leaves a write adds are
the written one (`Part.set_leaves`), and the written one is there (`Part.set_at`).  `castWordVal_roundtrip` is the cast
case of reading back a written word.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The node of a part tree at a path of `(index, type)` steps. -/
def Part.at : Part → List (Nat × Ty) → Option Part
  | p, [] => some p
  | .fields fs, (i, _) :: rest => (fs[i]?).bind (Part.at · rest)
  | _, _ :: _ => none

/-- Neither index path is a prefix of the other. -/
def Incomparable (p q : List (Nat × Ty)) : Prop :=
  ¬ p.map (·.1) <+: q.map (·.1) ∧ ¬ q.map (·.1) <+: p.map (·.1)

theorem Part.unset_at_value {q : List (Nat × Ty)} {o : Operand} (h : Part.unset.at q = some (.value o)) : False := by
  cases q with
  | nil => simp [Part.at] at h
  | cons _ _ => simp [Part.at] at h

/-- What a write below a node did: the node's children (made unset first for an unset node), the child written, the
    result. -/
theorem Part.set_cons_inv {structs' : List (String × List Ty)} {P P' : Part} {ty cty : Ty} {i : Nat}
    {rest : List (Nat × Ty)} {o : Operand} (h : P.set structs' ty ((i, cty) :: rest) o = .ok P') :
    ∃ fs child child', (P = .fields fs ∨ (P = .unset ∧ ∃ cs, ty.fieldTys structs' = some cs ∧
        fs = cs.map fun _ => Part.unset)) ∧ fs[i]? = some child ∧ child.set structs' cty rest o = .ok child' ∧
      P' = .fields (fs.set i child') := by
  cases P with
  | value o₀ => exact absurd h (by intro h; cases h)
  | fields l =>
    simp only [Part.set, pure_bind] at h
    cases hc : l[i]? with
    | none => simp only [hc] at h; exact absurd h (by intro h; cases h)
    | some child =>
      simp only [hc] at h
      cases hs : child.set structs' cty rest o with
      | error e => simp only [hs] at h; exact absurd h (by intro h; cases h)
      | ok child' =>
        simp only [hs] at h
        have h' := Except.ok.inj h
        exact ⟨l, child, child', Or.inl rfl, hc, hs, h'.symm⟩
  | unset =>
    simp only [Part.set] at h
    cases hf : ty.fieldTys structs' with
    | none => simp only [hf] at h; exact absurd h (by intro h; cases h)
    | some cs =>
      simp only [hf, pure_bind] at h
      cases hc : (cs.map fun _ => Part.unset)[i]? with
      | none => simp only [hc] at h; exact absurd h (by intro h; cases h)
      | some child =>
        simp only [hc] at h
        cases hs : child.set structs' cty rest o with
        | error e => simp only [hs] at h; exact absurd h (by intro h; cases h)
        | ok child' =>
          simp only [hs] at h
          have h' := Except.ok.inj h
          exact ⟨cs.map fun _ => Part.unset, child, child', Or.inr ⟨rfl, cs, rfl, rfl⟩, hc, hs, h'.symm⟩

theorem Part.unset_child {cs : List Ty} {j : Nat} {c : Part} (h : (cs.map fun _ => Part.unset)[j]? = some c) :
    c = Part.unset := by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  rfl

theorem Part.set_at {structs' : List (String × List Ty)} {P P' : Part} {ty : Ty} {path : List (Nat × Ty)}
    {o : Operand} (h : P.set structs' ty path o = .ok P') : P'.at path = some (.value o) := by
  induction path generalizing P P' ty with
  | nil =>
    simp only [Part.set] at h
    have := Except.ok.inj h
    subst this
    rfl
  | cons step rest ih =>
    obtain ⟨i, cty⟩ := step
    obtain ⟨fs, child, child', hP, hch, hset, rfl⟩ := Part.set_cons_inv h
    have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hch).1
    simp only [Part.at, List.getElem?_set_self hi, Option.bind_some]
    exact ih hset

theorem Part.set_leaves {structs' : List (String × List Ty)} {P P' : Part} {ty : Ty} {path : List (Nat × Ty)}
    {o : Operand} (h : P.set structs' ty path o = .ok P') {q : List (Nat × Ty)} {o' : Operand}
    (hq : P'.at q = some (.value o')) : (q.map (·.1) = path.map (·.1) ∧ o' = o) ∨ P.at q = some (.value o') := by
  induction path generalizing P P' ty q with
  | nil =>
    simp only [Part.set] at h
    have := Except.ok.inj h
    subst this
    cases q with
    | nil =>
      simp only [Part.at, Option.some.injEq, Part.value.injEq] at hq
      exact Or.inl ⟨rfl, hq.symm⟩
    | cons _ _ => simp [Part.at] at hq
  | cons step rest ih =>
    obtain ⟨i, cty⟩ := step
    obtain ⟨fs, child, child', hP, hch, hset, rfl⟩ := Part.set_cons_inv h
    have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hch).1
    cases q with
    | nil => simp [Part.at] at hq
    | cons qj q' =>
      obtain ⟨j, tj⟩ := qj
      by_cases hji : j = i
      · subst hji
        simp only [Part.at, List.getElem?_set_self hi, Option.bind_some] at hq
        rcases ih hset hq with ⟨h1, h2⟩ | hc
        · left
          exact ⟨by simp [h1], h2⟩
        · right
          rcases hP with rfl | ⟨rfl, cs, hcs, rfl⟩
          · simpa [Part.at, hch] using hc
          · exact absurd (by rw [Part.unset_child hch] at hc; exact hc) Part.unset_at_value
      · simp only [Part.at, List.getElem?_set_ne (Ne.symm hji)] at hq
        right
        rcases hP with rfl | ⟨rfl, cs, hcs, rfl⟩
        · simpa [Part.at] using hq
        · simp only [List.getElem?_map, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hq
          obtain ⟨c, ⟨_, _, rfl⟩, hc⟩ := hq
          exact absurd hc Part.unset_at_value

theorem Part.set_keeps {structs' : List (String × List Ty)} {P P' : Part} {ty : Ty} {path : List (Nat × Ty)}
    {o : Operand} (h : P.set structs' ty path o = .ok P') {q : List (Nat × Ty)} {o' : Operand}
    (hinc : Incomparable path q) (hq : P.at q = some (.value o')) : P'.at q = some (.value o') := by
  induction path generalizing P P' ty q with
  | nil => exact absurd (by simp) hinc.1
  | cons step rest ih =>
    obtain ⟨i, cty⟩ := step
    obtain ⟨fs, child, child', hP, hch, hset, rfl⟩ := Part.set_cons_inv h
    have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hch).1
    cases q with
    | nil => exact absurd (by simp) hinc.2
    | cons qj q' =>
      obtain ⟨j, tj⟩ := qj
      rcases hP with rfl | ⟨rfl, cs, hcs, rfl⟩
      · by_cases hji : j = i
        · subst hji
          have hinc' : Incomparable rest q' := by
            simp only [Incomparable, List.map_cons, List.cons_prefix_cons, true_and] at hinc ⊢
            exact hinc
          simp only [Part.at, hch, Option.bind_some] at hq
          simp only [Part.at, List.getElem?_set_self hi, Option.bind_some]
          exact ih hset hinc' hq
        · simp only [Part.at] at hq ⊢
          rw [List.getElem?_set_ne (Ne.symm hji)]
          exact hq
      · simp [Part.at] at hq

/-- Reading back a written word: the cast of a leaf value `x` of type `fromTy` to the part's leaf type `toTy` (`i256` or a
    pointer), cast back, is `x` again, with the same cells.  `fromTy` is a value type (`Ty.value`: an integer of a width of
    the IR or a pointer): at another integer width the cast back is `none`. -/
theorem castWordVal_roundtrip {structs : List (String × List Ty)} {x z : H.Val} {fromTy toTy : Ty}
    (hto : toTy = .int 256 ∨ ∃ U, toTy = .ptr U) (hnc : fromTy.fieldTys structs = none)
    (hw : wordsOf structs fromTy ≠ some 0) (hv : Ty.value fromTy = true) (hx : x.fitsIn structs fromTy = true)
    (h : castWordVal x fromTy toTy = some z) :
    (castWordVal z toTy fromTy).filter (fun y => y.cells == z.cells) = some x := by
  by_cases hft : fromTy = toTy
  · subst hft
    have e : castWordVal x fromTy fromTy = some x := by simp [castWordVal]
    rw [e] at h
    obtain rfl : x = z := Option.some.inj h
    simp [castWordVal]
  · have hne : (fromTy == toTy) = false := by
      rw [Bool.eq_false_iff]; intro h'; exact hft (beq_iff_eq.mp h')
    have hne' : (toTy == fromTy) = false := by
      rw [Bool.eq_false_iff]; intro h'; exact hft (beq_iff_eq.mp h').symm
    rcases hto with rfl | ⟨U, rfl⟩
    · cases fromTy with
      | int n =>
        have hn : n ∈ widths := by simpa [Ty.value] using hv
        have hn256 : n ≠ 256 := fun e => hft (by rw [e])
        have hlt : n < 256 := by simp [widths] at hn; omega
        have hgt : ¬ 256 < n := by omega
        cases x with
        | int bits v =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, hv2⟩ := hx
          have hv256 : v < 2 ^ 256 := lt_of_lt_of_le hv2 (Nat.pow_le_pow_right (by norm_num) hlt.le)
          simp [castWordVal, hne, hlt, castOpVal, Ty.value, CastOp.eval, wrap_of_lt hv256, widths, Ty.bits] at h
          subst h
          simp [castWordVal, hne', hgt, truncNuwVal, hv, hv2, Ty.bits, H.Val.cells]
        | ptr b o => simp [H.Val.fitsIn, hn256] at hx
        | agg _ => simp [H.Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [H.Val.fitsIn] at hx
      | ptr U' =>
        cases x with
        | int bits v =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, hv2⟩ := hx
          simp [castWordVal, hne, castOpVal, Ty.value, CastOp.eval, wrap_of_lt hv2, widths, Ty.bits] at h
          subst h
          simp [castWordVal, hne', castOpVal, Ty.value, H.Val.cells]
        | ptr b o =>
          simp [castWordVal, hne, castOpVal, Ty.value, widths] at h
          subst h
          simp [castWordVal, hne', castOpVal, Ty.value, widths]
        | agg _ => simp [H.Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [H.Val.fitsIn] at hx
      | _ => simp [Ty.value] at hv
    · cases fromTy with
      | int n =>
        have hn : n ∈ widths := by simpa [Ty.value] using hv
        cases x with
        | int bits v =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, hv2⟩ := hx
          simp [castWordVal, hne, castOpVal, Ty.value] at h
          subst h
          simp [castWordVal, hne', castOpVal, CastOp.eval, wrap_of_lt hv2, hv, Ty.bits, H.Val.cells]
        | ptr b o =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, ho⟩ := hx
          simp [castWordVal, hne, castOpVal, Ty.value] at h
          subst h
          simp [castWordVal, hne', castOpVal, Ty.value, widths]
        | agg _ => simp [H.Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [H.Val.fitsIn] at hx
      | ptr U' =>
        cases x with
        | int bits v =>
          simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
          obtain ⟨rfl, hv2⟩ := hx
          simp [castWordVal, hne, castOpVal, Ty.value] at h
          subst h
          simp [castWordVal, hne', castOpVal, Ty.value, H.Val.cells]
        | ptr b o =>
          simp [castWordVal, hne, castOpVal, Ty.value] at h
          subst h
          simp [castWordVal, hne', castOpVal, Ty.value]
        | agg _ => simp [H.Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [H.Val.fitsIn] at hx
      | _ => simp [Ty.value] at hv

end Fe.Sonatina.Stage3.Place.ObjLower
