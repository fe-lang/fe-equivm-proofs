import Fe.Sonatina.Stage3.Steps.ObjLowerGoLoad
import Fe.Sonatina.Stage3.Steps.ObjLowerFits

/-!
# Lowering keeps sizes (`s3/enumtier`, step 2)

`sizeOf_lowerTyE`: a type that is lowered consistently (`Ty.live`) has in the table after the pass the size it has in the table
before, at every fuel the first has one (an enum's lowered struct has the enum's size at every fuel, by `sizeAtEveryFuel`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The size of a struct is the sum of its fields' sizes. -/
theorem sizeOf_struct_of {structs : List (String × List Ty)} {f : Nat} {name : String} {tys : List Ty}
    (hT : structs.lookup name = some tys) {ss : List Nat} (h : tys.mapM (H.sizeOf structs f) = some ss) :
    H.sizeOf structs (f + 1) (.struct name) = some ss.sum := by
  have key : ∀ (ts : List Ty) (ss : List Nat) (a : Nat), ts.mapM (H.sizeOf structs f) = some ss →
      ts.foldlM (fun acc t => (acc + ·) <$> H.sizeOf structs f t) a = some (a + ss.sum) := by
    intro ts
    induction ts with
    | nil =>
      intro ss a h
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
    | cons t ts ih =>
      intro ss a h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨s, hs, ss', hss', rfl⟩ := h
      have e : ((fun x => a + x) <$> some s : Option Nat) = some (a + s) := rfl
      simp only [List.foldlM_cons, hs, e, Option.bind_eq_bind, Option.bind_some]
      rw [ih ss' (a + s) hss']
      simp [List.sum_cons]; omega
  simp only [H.sizeOf, hT, Option.bind_eq_bind, Option.bind_some]
  simpa using key tys ss 0 h

theorem mapM_sizeOf_map {structs structs' : List (String × List Ty)} {em : EnumMap} {f : Nat} :
    ∀ (tys : List Ty) (ss : List Nat),
      (∀ t ∈ tys, ∀ s, H.sizeOf structs f t = some s → H.sizeOf structs' f (lowerTyE em t) = some s) →
      tys.mapM (H.sizeOf structs f) = some ss → (tys.map (lowerTyE em)).mapM (H.sizeOf structs' f) = some ss
  | [], ss, _, h => by simpa using h
  | t :: tys, ss, ih, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss', rfl⟩ := h
    have h1 := ih t (List.mem_cons_self ..) s hs
    have h2 := mapM_sizeOf_map tys ss' (fun t' ht' => ih t' (List.mem_cons_of_mem _ ht')) hss'
    simp only [List.map_cons, List.mapM_cons, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem sizeOf_lowerTyE {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat), f ≤ sizeFuel → ∀ (T : Ty) (n : Nat), Ty.live c.structs em dead f T = true →
      H.sizeOf c.structs f T = some n → H.sizeOf c'.structs f (lowerTyE em T) = some n
  | f, _, .int k, n, _, h => by simpa [lowerTyE, H.sizeOf] using h
  | f, _, .ptr U, n, _, h => by simpa [lowerTyE, H.sizeOf] using h
  | f, _, .objRef U, n, _, h => by simpa [lowerTyE, H.sizeOf] using h
  | f, _, .unit, n, _, h => by simpa [lowerTyE, H.sizeOf] using h
  | f, _, .constRef U, n, _, h => by simp [H.sizeOf] at h
  | 0, _, .array _ _, n, hl, _ | 0, _, .struct _, n, hl, _ | 0, _, .enum _, n, hl, _ => by simp [Ty.live] at hl
  | f + 1, hf, .array e k, n, hl, h => by
    simp only [Ty.live] at hl
    simp only [H.sizeOf, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    simp only [lowerTyE, H.sizeOf, Option.map_eq_some_iff]
    exact ⟨s, sizeOf_lowerTyE hT f (by omega) e s hl hs, rfl⟩
  | f + 1, hf, .struct nm, n, hl, h => by
    simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨hd, he⟩, hm⟩ := hl
    cases hlk : c.structs.lookup nm with
    | none => rw [hlk] at hm; cases hm
    | some tys =>
      rw [hlk] at hm
      have hF : (Ty.struct nm).fieldTys c.structs = some tys := hlk
      obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hF h
      have hlow := hT.lower nm tys hlk (by simpa using he) (by simpa using hd)
      have hmap := mapM_sizeOf_map (structs := c.structs) (structs' := c'.structs) (em := em) (f := f) tys ss
        (fun t ht s hs => sizeOf_lowerTyE hT f (by omega) t s (List.all_eq_true.mp hm t ht) hs) hss
      simpa [lowerTyE] using sizeOf_struct_of hlow hmap
  | f + 1, hf, .enum E, n, hl, h => by
    simp only [Ty.live, Bool.and_eq_true] at hl
    obtain ⟨hlk, -⟩ := hl
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hlk
    obtain ⟨le, hle, hE, hL'⟩ := hT.layouts E L hL
    have spec := hT.enums le hle
    subst hE
    have := spec.sizeAtEveryFuel (f + 1) hf n h
    simp only [lowerTyE, hL]
    rw [← hL']
    exact this

/-- The first word of field `k` of a variant is the words of the fields before it. -/
theorem fieldWords_pos {structs : List (String × List Ty)} {fields : List Ty} {r : List (Nat × Ty)}
    (h : fieldWords structs fields = some r) :
    ∀ (k w : Nat) (ty : Ty), r[k]? = some (w, ty) → fields[k]? = some ty ∧
      ∃ ws, (fields.take k).mapM (wordsOf structs) = some ws ∧ w = ws.sum := by
  unfold fieldWords at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨res, hres, rfl⟩ := h
  have key : ∀ (fs : List Ty) (w0 : Nat) (acc : List (Nat × Ty)) (res : Nat × List (Nat × Ty)),
      fs.foldlM (fun (a : Nat × List (Nat × Ty)) ty => do
        let w ← wordsOf structs ty
        return (a.1 + w, a.2 ++ [(a.1, ty)])) (w0, acc) = some res →
      ∀ k w ty, res.2[k]? = some (w, ty) →
        (k < acc.length ∧ acc[k]? = some (w, ty)) ∨
        (acc.length ≤ k ∧ fs[k - acc.length]? = some ty ∧
          ∃ ws, (fs.take (k - acc.length)).mapM (wordsOf structs) = some ws ∧ w = w0 + ws.sum) := by
    intro fs
    induction fs with
    | nil =>
      intro w0 acc res h k w ty hk
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact Or.inl ⟨(List.getElem?_eq_some_iff.mp hk).1, hk⟩
    | cons t fs ih =>
      intro w0 acc res h k w ty hk
      simp only [List.foldlM_cons] at h
      cases hw : wordsOf structs t with
      | none => simp [hw] at h
      | some wt =>
        simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        rcases ih (w0 + wt) (acc ++ [(w0, t)]) res h k w ty hk with ⟨h1, h2⟩ | ⟨h1, h2, ws, hws, rfl⟩
        · simp only [List.length_append, List.length_singleton] at h1
          by_cases hk' : k < acc.length
          · left; refine ⟨hk', ?_⟩; simpa [List.getElem?_append_left hk'] using h2
          · right
            have hk2 : k = acc.length := by omega
            subst hk2
            simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h2 ⊢
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
            exact ⟨le_refl _, rfl, [], by simp, by simp⟩
        · simp only [List.length_append, List.length_singleton] at h1 h2
          right
          refine ⟨by omega, ?_, wt :: ws, ?_, ?_⟩
          · have : k - acc.length = (k - (acc.length + 1)) + 1 := by omega
            rw [this]; simpa using h2
          · have : k - acc.length = (k - (acc.length + 1)) + 1 := by omega
            have hws' : (fs.take (k - (acc.length + 1))).mapM (wordsOf structs) = some ws := by simpa using hws
            rw [this]; simp [List.mapM_cons, hw, hws']
          · simp [List.sum_cons]; omega
  intro k w ty hk
  rcases key fields 0 [] res hres k w ty hk with ⟨h1, -⟩ | ⟨-, h2, ws, hws, rfl⟩
  · simp at h1
  · exact ⟨by simpa using h2, ws, by simpa using hws, by omega⟩

end Fe.Sonatina.Stage3.Place.ObjLower
