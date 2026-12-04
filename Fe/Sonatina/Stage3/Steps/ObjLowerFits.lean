import Fe.Sonatina.Stage3.Steps.ObjLowerWord

/-!
# `VT` and the types values fit (`s3/enumtier`, step 2)

`fitsIn_of_VT`: a value of the output that fits the lowered type, related by `VT` to the input's, makes the input's fit
its type.  The types are `Ty.live`: no dead struct, every enum lowered, no struct that is an enum's entry.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The type is lowered consistently by `tableOk`'s result: no dead struct or enum entry by value, every enum of the map,
    and `constref`'s pointee unchanged. -/
def Ty.live (structs : List (String × List Ty)) (em : EnumMap) (dead : List String) : Nat → Ty → Bool
  | _, .int _ | _, .ptr _ | _, .objRef _ | _, .unit => true
  | _, .constRef U => lowerTyE em U == U
  | 0, _ => false
  | fuel + 1, .array e _ => Ty.live structs em dead fuel e
  | fuel + 1, .struct n =>
    !dead.contains n && !isEnumTableEntry structs n &&
      match structs.lookup n with
      | some fs => fs.all (Ty.live structs em dead fuel)
      | none => false
  | fuel + 1, .enum E =>
    (em.lookup E).isSome &&
      match enumVariants structs E with
      | some vss => vss.all (·.all (Ty.live structs em dead fuel))
      | none => false

theorem fieldWords_spec {structs : List (String × List Ty)} (fields : List Ty) {r : List (Nat × Ty)}
    (h : fieldWords structs fields = some r) : r.map (·.2) = fields := by
  unfold fieldWords at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, rfl⟩ := h
  have key : ∀ (fs : List Ty) (w0 : Nat) (acc : List (Nat × Ty)) (q : Nat × List (Nat × Ty)),
      fs.foldlM (fun (a : Nat × List (Nat × Ty)) ty => do
        let w ← wordsOf structs ty
        return (a.1 + w, a.2 ++ [(a.1, ty)])) (w0, acc) = some q → q.2.map (·.2) = acc.map (·.2) ++ fs := by
    intro fs
    induction fs with
    | nil =>
      intro w0 acc q h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; simp
    | cons ty fs ih =>
      intro w0 acc q h
      simp only [List.foldlM_cons] at h
      cases hw : wordsOf structs ty with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        have := ih (w0 + w) (acc ++ [(w0, ty)]) q h
        simpa using this
  simpa using key fields 0 [] p hp

theorem fields_ty {structs' : List (String × List Ty)} {vss' : List (List Ty)} {fields : List (List (Nat × Ty))}
    (h : vss'.mapM (fieldWords structs') = some fields) {t : Nat} {wfs : List (Nat × Ty)} {tys : List Ty}
    (hv : vss'[t]? = some tys) (hf : fields[t]? = some wfs) : wfs.map (·.2) = tys := by
  obtain ⟨hl, hg⟩ := getElem_of_mapM_some _ h
  have ht : t < vss'.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hv; cases hv
  have h1 := hg t ht
  rw [List.getElem?_eq_getElem ht] at hv
  rw [List.getElem?_eq_getElem (by omega)] at hf
  obtain rfl := Option.some.inj hv
  obtain rfl := Option.some.inj hf
  exact fieldWords_spec _ h1

theorem fitsEach_of_getElem {structs : List (String × List Ty)} :
    ∀ (fs : List H.Val) (tys : List Ty), fs.length = tys.length →
      (∀ (i : Nat) (ty : Ty) (x : H.Val), tys[i]? = some ty → fs[i]? = some x → x.fitsIn structs ty = true) →
      H.Val.fitsEach structs fs tys = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: fs, t :: tys, hl, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true]
    exact ⟨h 0 t x rfl rfl, fitsEach_of_getElem fs tys (by simpa using hl) fun i ty y h1 h2 => h (i + 1) ty y h1 h2⟩

theorem fits_agg_of {structs structs' : List (String × List Ty)} {em : EnumMap} {T : Ty} {tys : List Ty}
    {fs' fs : List H.Val} (hT : T.fieldTys structs = some tys)
    (hlow : (lowerTyE em T).fieldTys structs' = some (tys.map (lowerTyE em)))
    (hl' : fs'.length = tys.length) (hl : fs.length = tys.length)
    (hih : ∀ (i : Nat) (ty : Ty) (x' x : H.Val), tys[i]? = some ty → fs'[i]? = some x' → fs[i]? = some x →
      x'.fitsIn structs' (lowerTyE em ty) = true → x.fitsIn structs ty = true)
    (hf : (H.Val.agg fs').fitsIn structs' (lowerTyE em T) = true) : (H.Val.agg fs).fitsIn structs T = true := by
  rw [H.Val.fitsIn_agg_of_fieldTys hlow] at hf
  obtain ⟨hlen, hz⟩ := fitsEach_spec hf
  rw [H.Val.fitsIn_agg_of_fieldTys hT]
  refine fitsEach_of_getElem fs tys hl fun i ty x h1 h2 => ?_
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp h1
  have hi' : i < fs'.length := by omega
  have h3 : fs'[i]? = some (fs'[i]'hi') := List.getElem?_eq_getElem hi'
  refine hih i ty (fs'[i]'hi') x h1 h3 h2 (hz (lowerTyE em ty, fs'[i]'hi') ?_)
  rw [List.mem_iff_getElem?]
  refine ⟨i, ?_⟩
  simp [List.getElem?_zip_eq_some, h3, h1]

theorem fitsIn_irrel_scalar {structs structs' : List (String × List Ty)} {T : Ty} (v : H.Val)
    (hT : (∃ n, T = .int n) ∨ (∃ U, T = .ptr U) ∨ (∃ U, T = .objRef U) ∨ T = .unit) :
    v.fitsIn structs T = v.fitsIn structs' T := by
  rcases hT with ⟨n, rfl⟩ | ⟨U, rfl⟩ | ⟨U, rfl⟩ | rfl <;> cases v <;> simp [Val.fitsIn, Ty.fieldTys]

/-- A value of the output that fits the lowered type, related by `VT` to the input's, makes the input's value fit. -/
theorem fitsIn_of_VT {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {T : Ty} {v' v : H.Val} (h : VT c' c em les T v' v) :
    ∀ fuel, Ty.live c.structs em dead fuel T = true → v'.fitsIn c'.structs (lowerTyE em T) = true →
      v.fitsIn c.structs T = true := by
  induction h with
  | int n v => intro fuel _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | ptr U v => intro fuel _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | unit v => intro fuel _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | constRef U v =>
    intro fuel hlive hf
    simp only [Ty.live, beq_iff_eq] at hlive
    cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | objRef U hr =>
    intro fuel _ hf
    simp only [lowerTyE] at hf
    have e : ∀ (s s' : List (String × List Ty)) (V : Ty) (x : H.Val),
        x.fitsIn s (.ptr V) = x.fitsIn s' (.objRef U) := by
      intro s s' V x; cases x <;> simp [Val.fitsIn, Ty.fieldTys]
    rcases hr with rfl | ⟨b, o, w, rfl, rfl, hw⟩
    · rw [← e c'.structs c.structs _ _]; exact hf
    · simpa [Val.fitsIn] using hw
  | @agg T tys fs' fs hT' hl' hl hh ih =>
    intro fuel hlive hf
    rcases Ty.fieldTys_cases hT' with ⟨n, rfl⟩ | ⟨e, k, rfl⟩
    · cases fuel with
      | zero => simp [Ty.live] at hlive
      | succ f =>
        simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hlive
        obtain ⟨⟨hd, he⟩, hm⟩ := hlive
        have hl0 : c.structs.lookup n = some tys := hT'
        rw [hl0] at hm
        have hlow := hT.lower n tys hl0 (by simpa using he) (by simpa using hd)
        refine fits_agg_of hT' (by simpa [lowerTyE, Ty.fieldTys] using hlow) hl' hl
          (fun i ty x' x h1 h2 h3 hfit => ih i ty x' x h1 h2 h3 f
            (List.all_eq_true.mp hm ty (List.mem_of_getElem? h1)) hfit) hf
    · cases fuel with
      | zero => simp [Ty.live] at hlive
      | succ f =>
        simp only [Ty.live] at hlive
        have htys : tys = List.replicate k e := by
          simp only [Ty.fieldTys, Option.some.injEq] at hT'; exact hT'.symm
        subst htys
        refine fits_agg_of hT' (by simp [lowerTyE, Ty.fieldTys]) hl' hl
          (fun i ty x' x h1 h2 h3 hfit => ih i ty x' x h1 h2 h3 f ?_ hfit) hf
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? h1)
        exact hlive
  | @enum E le tb t vs vss tys wfs fs parts' hle hE hem hent hvar htys hfs hwfs hwl hread hrel hzero hfit0 ih =>
    intro fuel hlive hf
    subst hE
    obtain ⟨-, ⟨vs0, hent0⟩, ⟨vss0, hvar0, hne, hvt, hallw, hparts, hfields, htag⟩, htable, -, hwt⟩ := hT.enums le hle
    obtain ⟨rfl, -⟩ := enumEntry_unique hent hent0
    have hvss : vss0 = vss := Option.some.inj (hvar0.symm.trans hvar)
    rw [hvss] at hfields
    have hlow : lowerTyE em (.enum le.enumName) = .struct le.loweredName := by simp [lowerTyE, hem]
    rw [hlow] at hf
    have hfld : (Ty.struct le.loweredName).fieldTys c'.structs = some (.int le.tagBits :: le.parts.map (·.2)) :=
      htable
    have hfull := hf
    rw [H.Val.fitsIn_agg_of_fieldTys hfld] at hf
    simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
    have htb : t < 2 ^ le.tagBits := by simpa [Val.fitsIn] using hf.1
    obtain ⟨tb', vs', hent', -, hlen, hvspec⟩ := enumVariants_spec hvar
    have hvs := (enumEntry_unique hent hent').2
    obtain ⟨hlt, hlook⟩ := hvspec t tys htys
    cases fuel with
    | zero => simp [Ty.live] at hlive
    | succ f0 =>
      simp only [Ty.live, Bool.and_eq_true] at hlive
      obtain ⟨-, hm⟩ := hlive
      rw [hvar] at hm
      have hlive_ty : ∀ ty ∈ tys, Ty.live c.structs em dead f0 ty = true := fun ty hty => by
        have := List.all_eq_true.mp hm tys (List.mem_of_getElem? htys)
        exact List.all_eq_true.mp this ty hty
      refine H.Val.fitsIn_enum_of hent (hvs ▸ hlt) htb hlook ?_
      refine fitsEach_of_getElem fs tys hfs fun k ty f hk hfk => ?_
      have hkw : k < wfs.length := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
      obtain ⟨⟨w, lty⟩, hwk⟩ : ∃ p, wfs[k]? = some p := ⟨_, List.getElem?_eq_getElem hkw⟩
      have hmap := fields_ty hfields (by rw [List.getElem?_map, htys]; rfl :
        (vss.map (·.map (lowerTyE em)))[t]? = some (tys.map (lowerTyE em))) hwfs
      have hlty : lty = lowerTyE em ty := by
        have h1 : (wfs.map (·.2))[k]? = some lty := by simp [List.getElem?_map, hwk]
        rw [hmap] at h1
        simpa [List.getElem?_map, hk] using h1.symm
      by_cases hz0 : wordsOf c'.structs lty = some 0
      · exact hzero k w lty ty f hwk hz0 hk hfk
      obtain ⟨fv', hrd⟩ := hread k w lty hwk hz0
      have hfit : fv'.fitsIn c'.structs lty = true :=
        readWordVal_fitsIn htable hwt hfull sizeFuel w lty fv' hrd
      exact ih k w lty ty f fv' hwk hz0 hk hfk hrd f0 (hlive_ty ty (List.mem_of_getElem? hk)) (hlty ▸ hfit)

/-- The converse of `fits_agg_of`: an aggregate of the input fits its type, and its fields' lowered values fit the fields'
    lowered types, so the aggregate of the lowered values fits the lowered type. -/
theorem fits_agg_out {structs structs' : List (String × List Ty)} {em : EnumMap} {T : Ty} {tys : List Ty}
    {fs' fs : List H.Val} (hT : T.fieldTys structs = some tys)
    (hlow : (lowerTyE em T).fieldTys structs' = some (tys.map (lowerTyE em))) (hl' : fs'.length = tys.length)
    (hih : ∀ (i : Nat) (ty : Ty) (x' x : H.Val), tys[i]? = some ty → fs'[i]? = some x' → fs[i]? = some x →
      x.fitsIn structs ty = true → x'.fitsIn structs' (lowerTyE em ty) = true)
    (hf : (H.Val.agg fs).fitsIn structs T = true) : (H.Val.agg fs').fitsIn structs' (lowerTyE em T) = true := by
  rw [H.Val.fitsIn_agg_of_fieldTys hT] at hf
  obtain ⟨hlen, hz⟩ := fitsEach_spec hf
  rw [H.Val.fitsIn_agg_of_fieldTys hlow]
  refine fitsEach_of_getElem fs' (tys.map (lowerTyE em)) (by simp [hl']) fun i ty' x' h1 h2 => ?_
  rw [List.getElem?_map] at h1
  obtain ⟨ty, hty, rfl⟩ := Option.map_eq_some_iff.mp h1
  have hi : i < fs.length := by have := (List.getElem?_eq_some_iff.mp hty).1; omega
  have h3 : fs[i]? = some (fs[i]'hi) := List.getElem?_eq_getElem hi
  refine hih i ty x' (fs[i]'hi) hty h2 h3 (hz (ty, fs[i]'hi) ?_)
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zip_eq_some, h3, hty]⟩

theorem fitsEach_lower {structs structs' : List (String × List Ty)} {em : EnumMap} :
    ∀ (fs : List H.Val) (tys : List Ty),
      (∀ (i : Nat) (ty : Ty) (x : H.Val), tys[i]? = some ty → fs[i]? = some x →
        x.fitsIn structs' (lowerTyE em ty) = x.fitsIn structs ty) →
      H.Val.fitsEach structs' fs (tys.map (lowerTyE em)) = H.Val.fitsEach structs fs tys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: fs, t :: tys, h => by
    simp only [List.map_cons, H.Val.fitsEach]
    rw [h 0 t x rfl rfl, fitsEach_lower fs tys fun i ty y h1 h2 => h (i + 1) ty y h1 h2]

/-- At a type that holds no enum, a value fits the lowered type in the table after the pass as it fits the type in the
    table before. -/
theorem fitsIn_lowerTyE {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (fuel : Nat) (T : Ty) (v : H.Val), Ty.live c.structs em dead fuel T = true →
      Ty.enumFree c.structs fuel T = true → v.fitsIn c'.structs (lowerTyE em T) = v.fitsIn c.structs T
  | _, .int n, v, _, _ => by cases v <;> simp [lowerTyE, Val.fitsIn, Ty.fieldTys]
  | _, .ptr U, v, _, _ => by cases v <;> simp [lowerTyE, Val.fitsIn, Ty.fieldTys]
  | _, .objRef U, v, _, _ => by cases v <;> simp [lowerTyE, Val.fitsIn, Ty.fieldTys]
  | _, .unit, v, _, _ => by cases v <;> simp [lowerTyE, Val.fitsIn, Ty.fieldTys]
  | _, .constRef U, v, h, _ => by
    simp only [Ty.live, beq_iff_eq] at h
    cases v <;> simp [lowerTyE, h, Val.fitsIn, Ty.fieldTys]
  | _, .enum _, _, _, h => by simp [Ty.enumFree] at h
  | 0, .array _ _, _, h, _ | 0, .struct _, _, h, _ => by simp [Ty.live] at h
  | f + 1, .array e k, v, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    cases v with
    | agg fs =>
      have hlow : (lowerTyE em (.array e k)).fieldTys c'.structs = some ((List.replicate k e).map (lowerTyE em)) := by
        simp [lowerTyE, Ty.fieldTys]
      rw [H.Val.fitsIn_agg_of_fieldTys hlow, H.Val.fitsIn_agg_of_fieldTys (show (Ty.array e k).fieldTys c.structs = _ from rfl)]
      refine fitsEach_lower fs _ fun i ty x h1 _ => ?_
      obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? h1)
      exact fitsIn_lowerTyE hT f ty x hl he
    | int _ _ | ptr _ _ | cref _ _ _ => simp [lowerTyE, Val.fitsIn, Ty.fieldTys]
  | f + 1, .struct n, v, hl, he => by
    simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨hd, hen⟩, hm⟩ := hl
    cases hs : c.structs.lookup n with
    | none => rw [hs] at hm; cases hm
    | some tys =>
      rw [hs] at hm
      simp only [Ty.enumFree, hs, Option.getD_some] at he
      have hlow := hT.lower n tys hs (by simpa using hen) (by simpa using hd)
      cases v with
      | agg fs =>
        have hlow' : (lowerTyE em (.struct n)).fieldTys c'.structs = some (tys.map (lowerTyE em)) := by
          simpa [lowerTyE, Ty.fieldTys] using hlow
        rw [H.Val.fitsIn_agg_of_fieldTys hlow', H.Val.fitsIn_agg_of_fieldTys (show (Ty.struct n).fieldTys c.structs = _ from hs)]
        refine fitsEach_lower fs tys fun i ty x h1 _ => ?_
        exact fitsIn_lowerTyE hT f ty x (List.all_eq_true.mp hm ty (List.mem_of_getElem? h1))
          (List.all_eq_true.mp he ty (List.mem_of_getElem? h1))
      | int _ _ | ptr _ _ | cref _ _ _ => simp [lowerTyE, Val.fitsIn, Ty.fieldTys]

end Fe.Sonatina.Stage3.Place.ObjLower
