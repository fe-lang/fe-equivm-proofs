import Fe.Sonatina.Stage3.Steps.ObjLowerWord

/-!
# A field read from a payload word is the field's own load (`s3/enumtier`, step 2)

The leaf of a lowered enum is loaded at `i256` or a pointer; a field of the enum is loaded at its own type.  Where the two
loads read the same cells, the cast `readWordVal` makes of the first gives the second (`cast_load`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- Two loads of the same 32 cells: at a type of a payload word (`i256` or a pointer) and at the type of a field. -/
theorem load_pair {st : H.State} {b off : Nat} {U ty : Ty} {x y : H.Val}
    (hU : U = .int 256 ∨ ∃ V, U = .ptr V) (hty : (∃ k, ty = .int k) ∨ ∃ V, ty = .ptr V)
    (hx : st.load b off U = some x) (hy : st.load b off ty = some y) :
    (∃ b' o', x = .ptr b' o' ∧ y = x ∧ (ty = .int 256 ∨ ∃ V, ty = .ptr V)) ∨
      ∃ w, x = .int 256 w ∧ ((∃ V, ty = .ptr V) ∧ y = x ∨ ∃ k, ty = .int k ∧ w < 2 ^ k ∧ y = .int k w) := by
  unfold State.load at hx hy
  cases hm : (st.cellsAt b off 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => simp [hm] at hx
  | some bs =>
    simp only [hm] at hx hy
    have hlt := uInt256OfByteArray_toNat_lt ⟨bs.toArray⟩
    rcases hf : fragsOf (st.cellsAt b off 32) with _ | ⟨b', o'⟩ <;>
      rcases hU with rfl | ⟨V, rfl⟩ <;> rcases hty with ⟨k, rfl⟩ | ⟨V', rfl⟩ <;>
      (try by_cases hk : k = 256) <;> (try subst hk) <;>
      (first | simp [hf, hk] at hx hy | simp [hf] at hx hy) <;>
      ((try obtain ⟨hxl, rfl⟩ := hx); (try subst hx); (try obtain ⟨hyl, rfl⟩ := hy); (try subst hy);
       first
       | exact Or.inl ⟨_, _, rfl, rfl, Or.inl rfl⟩
       | exact Or.inl ⟨_, _, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
       | exact Or.inr ⟨_, rfl, Or.inl ⟨⟨_, rfl⟩, rfl⟩⟩
       | (refine Or.inr ⟨_, rfl, Or.inr ⟨_, rfl, ?_, rfl⟩⟩; assumption)
       | trace_state)

theorem wrap_of_lt {k w : Nat} (h : w < 2 ^ k) : wrap k (w : Int) = w := by
  unfold wrap
  have : (w : Int) < 2 ^ k := by exact_mod_cast h
  rw [Int.emod_eq_of_lt (by positivity) this]
  simp

theorem loadTy_leaf {structs : List (String × List Ty)} {st : H.State} {b f off : Nat} {ty : Ty} {v : H.Val} {m : Nat}
    (hty : (∃ k, ty = .int k) ∨ (∃ V, ty = .ptr V)) (h : st.loadTy structs b f off ty = some (v, m)) :
    st.load b off ty = some v ∧ m = 32 := by
  rcases hty with ⟨k, rfl⟩ | ⟨V, rfl⟩ <;>
    simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h <;>
    obtain ⟨v', hv, rfl, rfl⟩ := h <;> exact ⟨hv, rfl⟩

/-- A field read from a payload word is the field's own load. -/
theorem cast_load {structs : List (String × List Ty)} {st : H.State} {b f1 f2 off : Nat} {U ty : Ty} {x y : H.Val}
    {mx my : Nat} (hU : U = .int 256 ∨ ∃ V, U = .ptr V)
    (hty : (∃ k, ty = .int k ∧ widths.contains k = true) ∨ ∃ V, ty = .ptr V) (hne : U ≠ ty)
    (hx : st.loadTy structs b f1 off U = some (x, mx)) (hy : st.loadTy structs b f2 off ty = some (y, my)) :
    castWordVal x U ty = some y ∧ y.cells = x.cells := by
  have hU' : (∃ k, U = .int k) ∨ ∃ V, U = .ptr V := by
    rcases hU with rfl | ⟨V, rfl⟩
    · exact Or.inl ⟨256, rfl⟩
    · exact Or.inr ⟨V, rfl⟩
  have hty' : (∃ k, ty = .int k) ∨ ∃ V, ty = .ptr V := by
    rcases hty with ⟨k, rfl, -⟩ | ⟨V, rfl⟩
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨V, rfl⟩
  obtain ⟨hx', -⟩ := loadTy_leaf hU' hx
  obtain ⟨hy', -⟩ := loadTy_leaf hty' hy
  rcases load_pair hU hty' hx' hy' with ⟨b', o', rfl, rfl, hty2⟩ | ⟨w, rfl, (⟨⟨V', hV'⟩, rfl⟩ | ⟨k, hk, hw, rfl⟩)⟩
  · refine ⟨?_, rfl⟩
    rcases hU with rfl | ⟨V, rfl⟩ <;> rcases hty2 with rfl | ⟨V', rfl⟩ <;>
      simp_all [castWordVal, castOpVal, Ty.value]
  · refine ⟨?_, rfl⟩
    subst hV'
    rcases hU with rfl | ⟨V, rfl⟩ <;> simp_all [castWordVal, castOpVal, Ty.value]
  · refine ⟨?_, by simp [H.Val.cells]⟩
    subst hk
    rcases hty with ⟨k', hk', hw'⟩ | ⟨V, hV⟩
    · have := Ty.int.inj hk'
      subst this
      rcases hU with rfl | ⟨V, rfl⟩
      · have hk256 : (256 < k) = False := by
          simp [widths] at hw'; simp; omega
        simp_all [castWordVal, truncNuwVal, Ty.value, Ty.bits, hk256]
      · simp_all [castWordVal, castOpVal, Ty.value, Ty.bits, CastOp.eval, wrap_of_lt hw]
    · cases hV

end Fe.Sonatina.Stage3.Place.ObjLower
