import Fe.Sonatina.H.Inst

/-!
# A path into a constant, one reference at a time (`s3/constdata`)

`evalConstPath_append`: a path is followed one reference at a time; `mapM_mono`: a `mapM` that gives values gives the same for a
function that agrees where the first gives a value.  Below `Group`, which imports the checker of `aggregate_combine` (`AggComb`) that
reads them.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Fe.Sonatina Fe.Sonatina.H

/-! ## Lists -/

theorem mapM_mono {α β : Type} (p q : α → Option β) (l : List α) (h : ∀ a ∈ l, ∀ b, p a = some b → q a = some b) :
    ∀ bs, l.mapM p = some bs → l.mapM q = some bs := by
  induction l with
  | nil => intro bs hb; exact hb
  | cons a l ih =>
    intro bs hb
    rw [List.mapM_cons] at hb ⊢
    cases hpa : p a with
    | none => simp [hpa] at hb
    | some b =>
      cases hl : l.mapM p with
      | none => simp [hpa, hl] at hb
      | some bs' =>
        simp [hpa, hl] at hb
        subst hb
        rw [h a (List.mem_cons_self ..) b hpa, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) bs' hl]
        rfl

/-! ## A path, one reference at a time -/

/-- Follow `g` from where a path ends. -/
def _root_.Fe.Sonatina.H.CPathRes.andThen (r : CPathRes) (g : Ty → GInit → CPathRes) : CPathRes :=
  match r with
  | .ok t i => g t i
  | .oob => .oob
  | .invalid => .invalid

theorem evalConstPath_append (structs : List (String × List Ty)) :
    ∀ (p q : List Nat) (ty : Ty) (init : GInit),
      evalConstPath structs ty init (p ++ q) =
        (evalConstPath structs ty init p).andThen (fun t i => evalConstPath structs t i q)
  | [], q, ty, init => by simp [evalConstPath, CPathRes.andThen]
  | k :: p, q, ty, init => by
    cases ty with
    | struct name =>
      cases init with
      | struct fields =>
        simp only [List.cons_append, evalConstPath]
        cases structs.lookup name with
        | none => rfl
        | some ftys =>
          simp only
          cases ftys[k]? with
          | none => rfl
          | some fty =>
            cases fields[k]? with
            | none => rfl
            | some finit => exact evalConstPath_append structs p q fty finit
      | _ => rfl
    | array e len =>
      cases init with
      | array items =>
        simp only [List.cons_append, evalConstPath]
        split
        · rfl
        · split
          · exact evalConstPath_append structs p q e _
          · rfl
      | _ => rfl
    | _ => cases init <;> rfl

end Fe.Sonatina.Stage3.Place.ConstData
