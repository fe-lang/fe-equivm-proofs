import Fe.Sonatina.H.StepSyntax
import Fe.Sonatina.Stage3.Steps.ObjLowerLayout

/-!
# The value relation of the object lowering at two contexts (`s3/enumtier`, step 2)

`VT c' c em les T v' v`: the output's value `v'` (of the type `lowerTyE em T` in the table of `c'`) is the input's
value `v` (of type `T` in the table of `c`).

* an `objref<_>` is related by `RefRel`: an `objref<T>` that H's lazy `obj.index` has made out of bounds is an integer
  in the input and the pointer `gep` gives in the output;
* the scalars, `unit` and `constref` are equal;
* a struct or array is related field by field, at the input's field types;
* an enum of `em` is the input's `agg [tag, agg fields]` against the output's `agg (tag :: parts)`, the lowered struct
  of its layout (`ActivePayloadRel`): the fields of the active variant are the values read from the parts at the
  words of the layout (`readWordVal`; a field with no word is not read, but the input's fits its type), and **the parts past the active
  variant's words are unconstrained** (they hold zeros from an unfolded `enum.make`, or the words an earlier store
  left).  No other enum is related.

`readWordVal` is the functional mirror of `readWordG` (`ObjLowerGen`): the value of a field read from the lowered enum
by the statements `read_word_value` emits.  `none` where those statements are stuck or `ub`, or where H's cast depends on
the address word of a pointer.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The output's `v'` is the input's `v` at an `objref` type: equal, or a pointer where the input has the
    word of an out-of-bounds index. -/
def RefRel (v' v : H.Val) : Prop :=
  v' = v ∨ ∃ b o w, v' = .ptr b o ∧ v = .int 256 w ∧ w < 2 ^ 256

/-! ## Reading a field of a lowered enum -/

/-- H's `castVal` of an operation, on a value, where it does not depend on the state: a pointer cast to anything but
    a pointer or `i256` is the address word's, which only the state has. -/
def castOpVal (op : CastOp) (x : H.Val) (ty : Ty) : Option H.Val :=
  if !Ty.value ty then none
  else match op, x, ty with
    | .ptrToInt, .ptr .., .int 256 => some x
    | .intToPtr, .ptr .., .ptr _ => some x
    | .bitcast, .ptr .., .ptr _ | .bitcast, .ptr .., .int 256 => some x
    | .intToPtr, .int _ v, .ptr _ | .bitcast, .int _ v, .ptr _ => some (.int 256 v)
    | _, .agg _, _ | _, .cref .., _ => none
    | _, .ptr .., _ => none
    | op, .int bits v, _ => some (.int ty.bits (op.eval bits v ty.bits))

/-- H's `trunc_nuw` of a value to the integer type `ty`: `ub` (`none`) for a pointer to a narrow type and for a word
    that does not fit. -/
def truncNuwVal (x : H.Val) (ty : Ty) : Option H.Val :=
  match x with
  | .int _ v => if ty matches .int _ && Ty.value ty then (if v < 2 ^ ty.bits then some (.int ty.bits v) else none) else none
  | .ptr .. => none
  | .agg _ | .cref .. => none

/-- `cast_word`: a single-word value of type `fromTy` as one of type `toTy`. -/
def castWordVal (x : H.Val) (fromTy toTy : Ty) : Option H.Val :=
  if fromTy == toTy then some x
  else match fromTy, toTy with
    | .ptr _, .ptr _ => castOpVal .bitcast x toTy
    | .ptr _, .int _ => castOpVal .ptrToInt x toTy
    | .int _, .ptr _ => castOpVal .intToPtr x toTy
    | .int a, .int b => if a < b then castOpVal .zext x toTy else truncNuwVal x toTy
    | _, _ => none

/-- The value `extract_value` reaches by the indices of a path. -/
def Val.extractPath : H.Val → List (Nat × Ty) → Option H.Val
  | v, [] => some v
  | .agg fs, (i, _) :: rest => (fs[i]?).bind (Val.extractPath · rest)
  | _, _ :: _ => none

/-- The value of type `ty` at payload word `word` of the lowered enum value `v'` (`read_word_value`, `readWordF`): the
    node the layout's path reaches, cast to `ty` if it is a leaf of another type (a cast that does not keep the cells of the word, a wrapped integer, is no
    read of a field), and the aggregate of its children's
    values if `ty` has children.  A type with no word is `zero.T` (`evalAggArg`). -/
def readWordVal (structs' : List (String × List Ty)) (le : LoweredEnum) :
    Nat → Nat → Ty → H.Val → Option H.Val
  | 0, _, _, _ => none
  | fuel + 1, word, ty, v' => do
    let w ← wordsOf structs' ty
    if w == 0 then
      if Ty.value ty || Ty.isObjRef ty then none else H.Val.zeroOf structs' sizeFuel ty
    else do
      let path ← le.path structs' word ty
      let (_, nodeTy) ← path.getLast?
      if nodeTy == ty then Val.extractPath v' path
      else match ty.fieldTys structs' with
        | none =>
          (Val.extractPath v' path).bind fun leaf =>
            (castWordVal leaf nodeTy ty).filter fun y => y.cells == leaf.cells
        | some children =>
          let r ← children.foldlM (fun (acc : Nat × List H.Val) child => do
            let x ← readWordVal structs' le fuel acc.1 child v'
            let cw ← wordsOf structs' child
            return (acc.1 + cw, acc.2 ++ [x])) (word, [])
          return .agg r.2

/-! ## The relation -/

/-- The output's value `v'` is the input's `v`, as values of the input's type `T` (see the header). -/
inductive VT (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) : Ty → H.Val → H.Val → Prop
  | int (n : Nat) (v : H.Val) : VT c' c em les (.int n) v v
  | ptr (U : Ty) (v : H.Val) : VT c' c em les (.ptr U) v v
  | unit (v : H.Val) : VT c' c em les .unit v v
  | constRef (U : Ty) (v : H.Val) : VT c' c em les (.constRef U) v v
  | objRef (U : Ty) {v' v : H.Val} (h : RefRel v' v) : VT c' c em les (.objRef U) v' v
  /-- A struct or an array: field by field, at the input's field types. -/
  | agg (T : Ty) {tys : List Ty} {fs' fs : List H.Val} (hT : T.fieldTys c.structs = some tys)
      (hl' : fs'.length = tys.length) (hl : fs.length = tys.length)
      (h : ∀ (i : Nat) (ty : Ty) (x' x : H.Val), tys[i]? = some ty → fs'[i]? = some x' → fs[i]? = some x →
        VT c' c em les ty x' x) :
      VT c' c em les T (.agg fs') (.agg fs)
  /-- An enum of the map (`ActivePayloadRel`): the tag, and the fields of the active variant read from the parts at
      their words; a field with no word is not read, but it fits its type; the other words of the parts are not looked at, but the lowered value as a whole fits its struct
      (`hfit`: the loaded or built value). -/
  | enum (E : String) {le : LoweredEnum} {tb t : Nat} {vs : List Ty} {vss : List (List Ty)} {tys : List Ty}
      {wfs : List (Nat × Ty)} {fs parts' : List H.Val}
      (hle : le ∈ les) (hE : le.enumName = E) (hem : em.lookup E = some le.loweredName)
      (hent : enumEntry c.structs E = some (tb, vs)) (hvar : enumVariants c.structs E = some vss)
      (htys : vss[t]? = some tys) (hfs : fs.length = tys.length)
      (hwfs : le.fields[t]? = some wfs) (hwl : wfs.length = tys.length)
      (hread : ∀ (k w : Nat) (lty : Ty), wfs[k]? = some (w, lty) → wordsOf c'.structs lty ≠ some 0 →
        ∃ fv', readWordVal c'.structs le sizeFuel w lty (.agg (.int tb t :: parts')) = some fv')
      (hrel : ∀ (k w : Nat) (lty ty : Ty) (f fv' : H.Val), wfs[k]? = some (w, lty) → wordsOf c'.structs lty ≠ some 0 →
        tys[k]? = some ty → fs[k]? = some f →
        readWordVal c'.structs le sizeFuel w lty (.agg (.int tb t :: parts')) = some fv' →
        VT c' c em les ty fv' f)
      (hzero : ∀ (k w : Nat) (lty ty : Ty) (f : H.Val), wfs[k]? = some (w, lty) → wordsOf c'.structs lty = some 0 →
        tys[k]? = some ty → fs[k]? = some f → f.fitsIn c.structs ty = true)
      (hfit : (H.Val.agg (.int tb t :: parts')).fitsIn c'.structs (.struct le.loweredName) = true) :
      VT c' c em les (.enum E) (.agg (.int tb t :: parts')) (.agg [.int tb t, .agg fs])

/-- Lists of values related, each at the type its place is declared at. -/
inductive VTs (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) :
    List (Nat × Ty) → List H.Val → List H.Val → Prop
  | nil : VTs c' c em les [] [] []
  | cons {d : Nat × Ty} {ds : List (Nat × Ty)} {v' v : H.Val} {vs' vs : List H.Val} :
      VT c' c em les d.2 v' v → VTs c' c em les ds vs' vs → VTs c' c em les (d :: ds) (v' :: vs') (v :: vs)

end Fe.Sonatina.Stage3.Place.ObjLower
