import Fe.Sonatina.Stage3.Steps.ObjLower
import Fe.Sonatina.Stage3.Steps.ObjLowerFits

/-!
# The converse of `fitsIn_of_VT` (`s3/enumtier`, step 3)

A value of the input that fits its type, related by `VT` to a value of the output, has the output's value fit the lowered
type, at a type that holds no reference.  The enum case is `VT.enum`'s `hfit`: the lowered struct as a whole.  (It is in its
own file because `hasRef` is defined in `ObjLower`, which `ObjLowerFits` does not import.)
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

theorem VT.fitsOut_aux {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {T : Ty} {v' v : H.Val} (h : VT c' c em les T v' v) :
    ∀ fuel, Ty.live c.structs em dead fuel T = true → hasRef c.structs fuel T = false →
      v.fitsIn c.structs T = true → v'.fitsIn c'.structs (lowerTyE em T) = true := by
  induction h with
  | int n v => intro fuel _ _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | ptr U v => intro fuel _ _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | unit v => intro fuel _ _ hf; cases v <;> simp_all [Val.fitsIn, lowerTyE, Ty.fieldTys]
  | constRef U v => intro fuel _ hnr _; simp [hasRef] at hnr
  | objRef U hr => intro fuel _ hnr _; simp [hasRef] at hnr
  | @agg T tys fs' fs hT' hl' hl hh ih =>
    intro fuel hlive hnr hf
    rcases Ty.fieldTys_cases hT' with ⟨n, rfl⟩ | ⟨e, k, rfl⟩
    · cases fuel with
      | zero => simp [Ty.live] at hlive
      | succ f =>
        simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hlive
        obtain ⟨⟨hd, he⟩, hm⟩ := hlive
        have hl0 : c.structs.lookup n = some tys := hT'
        rw [hl0] at hm
        have hlow := hT.lower n tys hl0 (by simpa using he) (by simpa using hd)
        simp only [hasRef, hl0, List.any_eq_false] at hnr
        refine fits_agg_out hT' (by simpa [lowerTyE, Ty.fieldTys] using hlow) hl'
          (fun i ty x' x h1 h2 h3 hfit => ih i ty x' x h1 h2 h3 f
            (List.all_eq_true.mp hm ty (List.mem_of_getElem? h1))
            (by simpa using hnr ty (List.mem_of_getElem? h1)) hfit) hf
    · cases fuel with
      | zero => simp [Ty.live] at hlive
      | succ f =>
        simp only [Ty.live] at hlive
        simp only [hasRef] at hnr
        have htys : tys = List.replicate k e := by
          simp only [Ty.fieldTys, Option.some.injEq] at hT'; exact hT'.symm
        subst htys
        refine fits_agg_out hT' (by simp [lowerTyE, Ty.fieldTys]) hl'
          (fun i ty x' x h1 h2 h3 hfit => ih i ty x' x h1 h2 h3 f ?_ ?_ hfit) hf
        · obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? h1)
          exact hlive
        · obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? h1)
          exact hnr
  | @enum E le tb t vs vss tys wfs fs parts' hle hE hem hent hvar htys hfs hwfs hwl hread hrel hzero hfit0 ih =>
    intro fuel _ _ _
    subst hE
    have hlow : lowerTyE em (.enum le.enumName) = .struct le.loweredName := by simp [lowerTyE, hem]
    rw [hlow]
    exact hfit0

/-- The converse of `fitsIn_of_VT`: a value of the input that fits its type, related by `VT` to an output value, has the
    output value fit the lowered type (at a type that holds no reference). -/
theorem VT.fitsOut {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {F : Ty} (hl : Ty.live c.structs em dead sizeFuel F = true)
    (hnr : hasRef c.structs sizeFuel F = false) {y' x' : H.Val} (hVT : VT c' c em les F y' x')
    (hx : x'.fitsIn c.structs F = true) : y'.fitsIn c'.structs (lowerTyE em F) = true :=
  VT.fitsOut_aux hT hVT sizeFuel hl hnr hx

end Fe.Sonatina.Stage3.Place.ObjLower
