import Fe.Sonatina.Stage3.Steps.ObjLowerRefWins
import Fe.Sonatina.Stage3.Steps.ObjLowerFoldIn
import Fe.Sonatina.Stage3.Steps.ObjLowerFold
import Fe.Sonatina.Stage3.Steps.ObjLowerCells

/-!
# The fold `enum.make; obj.store` (`s3/enumtier`, step 3)

The generator `enumWriteG` emits, for each field of the variant that has words, a pointer to it and an `mstore` of its
value, then the tag's pointer and `mstore`.  `FEmit` is the shape of the fields' part of a run; the run's statements
write the fields' cells one after the other from the payload's first word, and then the tag.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The `gep` of a payload word's path. -/
def gepS (le : LoweredEnum) (obj : Operand) (p : List (Nat × Ty)) (z : Nat) (nodeTy : Ty) : HStmt :=
  ⟨[(z, .ptr nodeTy)], .gep (.ptr (.struct le.loweredName)) obj (.imm 64 0 :: p.map fun q => Operand.imm 64 q.1)⟩

/-- The bitcast of a field's pointer to the field's type. -/
def castS (z₁ z : Nat) (ty : Ty) : HStmt := ⟨[(z, .ptr ty)], .base (.cast .bitcast (.var z₁) (.ptr ty))⟩

/-- The `mstore` of a field. -/
def storeS (z : Nat) (x : Operand) (ty : Ty) : HStmt := ⟨[], .base (.mstore (.var z) x ty)⟩

/-- One field's part of `enumWriteG`. -/
def fieldBodyG (structs' : List (String × List Ty)) (le : LoweredEnum) (obj : Operand) :
    Unit → (Nat × Ty) × AggArg → GM Unit := fun _ ((word, ty), a) => do
  let some w := wordsOf structs' ty | throw "a field with no layout"
  if w != 0 then
    let some v := a.operand? | throw "a zero payload"
    let p ← fieldPtrG structs' le obj word ty
    GM.emit ⟨[], .base (.mstore p v ty)⟩

/-- The statements the fields' part of `enumWriteG` emits on the ids `zs`. -/
inductive FEmit (structs' : List (String × List Ty)) (le : LoweredEnum) (obj : Operand) :
    List ((Nat × Ty) × AggArg) → List Nat → List HStmt → Prop
  | nil : FEmit structs' le obj [] [] []
  | skip {word : Nat} {ty : Ty} {a : AggArg} {l : List ((Nat × Ty) × AggArg)} {zs : List Nat} {stmts : List HStmt}
      (hw : wordsOf structs' ty = some 0) (h : FEmit structs' le obj l zs stmts) :
      FEmit structs' le obj (((word, ty), a) :: l) zs stmts
  | store {word w : Nat} {ty : Ty} {x : Operand} {l : List ((Nat × Ty) × AggArg)} {zs : List Nat} {stmts : List HStmt}
      {p : List (Nat × Ty)} {i : Nat} {z : Nat} (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
      (hp : le.path structs' word ty = some p) (hgl : p.getLast? = some (i, ty))
      (h : FEmit structs' le obj l zs stmts) :
      FEmit structs' le obj (((word, ty), AggArg.op x) :: l) (z :: zs)
        (gepS le obj p z ty :: storeS z x ty :: stmts)
  | storeCast {word w : Nat} {ty nodeTy : Ty} {x : Operand} {l : List ((Nat × Ty) × AggArg)} {zs : List Nat}
      {stmts : List HStmt} {p : List (Nat × Ty)} {i : Nat} {z₁ z : Nat} (hw : wordsOf structs' ty = some w)
      (hw0 : w ≠ 0) (hp : le.path structs' word ty = some p) (hgl : p.getLast? = some (i, nodeTy))
      (hne : nodeTy ≠ ty) (h : FEmit structs' le obj l zs stmts) :
      FEmit structs' le obj (((word, ty), AggArg.op x) :: l) (z₁ :: z :: zs)
        (gepS le obj p z₁ nodeTy :: castS z₁ z ty :: storeS z x ty :: stmts)

theorem gm_bind_apply {α β : Type} (g : GM α) (f : α → GM β) (s : List Nat × List HStmt) :
    (g >>= f) s = Except.bind (g s) (fun r => f r.1 r.2) := rfl

theorem run_body {structs' : List (String × List Ty)} {le : LoweredEnum} {obj : Operand} {word : Nat} {ty : Ty}
    {a : AggArg} {zs zs1 : List Nat} {out out1 : List HStmt}
    (h : fieldBodyG structs' le obj () ((word, ty), a) (zs, out) = .ok ((), (zs1, out1))) :
    (wordsOf structs' ty = some 0 ∧ zs1 = zs ∧ out1 = out) ∨
    ∃ (w : Nat) (x : Operand) (p : List (Nat × Ty)) (i : Nat), wordsOf structs' ty = some w ∧ w ≠ 0 ∧ a = .op x ∧
      le.path structs' word ty = some p ∧
      ((p.getLast? = some (i, ty) ∧ ∃ z, zs = z :: zs1 ∧ out1 = out ++ [gepS le obj p z ty, storeS z x ty]) ∨
       ∃ nodeTy, p.getLast? = some (i, nodeTy) ∧ nodeTy ≠ ty ∧ ∃ z₁ z, zs = z₁ :: z :: zs1 ∧
        out1 = out ++ [gepS le obj p z₁ nodeTy, castS z₁ z ty, storeS z x ty]) := by
  unfold fieldBodyG at h
  dsimp only at h
  cases hww : wordsOf structs' ty with
  | none => simp [hww] at h; exact absurd h (by intro h; cases h)
  | some w =>
    simp only [hww] at h
    by_cases hw0 : w = 0
    · subst hw0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      have h' : (Except.ok ((), (zs, out)) : Except String (Unit × List Nat × List HStmt)) =
          Except.ok ((), (zs1, out1)) := h
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · have hne : (w != 0) = true := by simpa using hw0
      simp only [hne, ↓reduceIte] at h
      right
      cases a with
      | zero t => exact absurd h (by intro h; cases h)
      | op x =>
        simp only [AggArg.operand?] at h
        cases hfp : fieldPtrG structs' le obj word ty (zs, out) with
        | error e => rw [gm_bind_apply, hfp] at h; exact absurd h (by intro h; cases h)
        | ok r =>
          obtain ⟨o, zs2, out2⟩ := r
          have hw' : wordsOf structs' ty ≠ some 0 := by rw [hww]; simpa using hw0
          obtain ⟨p, nodeTy, i, hp, hgl, hc⟩ := run_fieldPtr hfp hw'
          rw [gm_bind_apply, hfp] at h
          rcases hc with ⟨hnt, z, hzs, rfl, rfl⟩ | ⟨hnt, z₁, z, hzs, rfl, rfl⟩
          · subst hnt
            have h' : (Except.ok ((), (zs2, out ++ [gepS le obj p z nodeTy] ++ [storeS z x nodeTy])) :
                Except String (Unit × List Nat × List HStmt)) = Except.ok ((), (zs1, out1)) := h
            simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h'
            obtain ⟨rfl, rfl⟩ := h'
            refine ⟨w, x, p, i, rfl, hw0, rfl, hp, Or.inl ⟨hgl, z, hzs, by simp⟩⟩
          · have h' : (Except.ok ((), (zs2, out ++ [gepS le obj p z₁ nodeTy, castS z₁ z ty] ++ [storeS z x ty])) :
                Except String (Unit × List Nat × List HStmt)) = Except.ok ((), (zs1, out1)) := h
            simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h'
            obtain ⟨rfl, rfl⟩ := h'
            exact ⟨w, x, p, i, rfl, hw0, rfl, hp, Or.inr ⟨nodeTy, hgl, hnt, z₁, z, hzs, by simp⟩⟩

theorem run_fold {structs' : List (String × List Ty)} {le : LoweredEnum} {obj : Operand} :
    ∀ (l : List ((Nat × Ty) × AggArg)) (zs zs1 : List Nat) (out out1 : List HStmt),
      (l.foldlM (fieldBodyG structs' le obj) () : GM Unit) (zs, out) = .ok ((), (zs1, out1)) →
      ∃ zsU stmts, FEmit structs' le obj l zsU stmts ∧ zs = zsU ++ zs1 ∧ out1 = out ++ stmts
  | [], zs, zs1, out, out1, h => by
    have h' : (Except.ok ((), (zs, out)) : Except String (Unit × List Nat × List HStmt)) =
        Except.ok ((), (zs1, out1)) := h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨[], [], .nil, by simp, by simp⟩
  | ⟨⟨word, ty⟩, a⟩ :: l, zs, zs1, out, out1, h => by
    rw [List.foldlM_cons, gm_bind_apply] at h
    cases hb : fieldBodyG structs' le obj () ((word, ty), a) (zs, out) with
    | error e => rw [hb] at h; exact absurd h (by intro h; cases h)
    | ok r =>
      obtain ⟨u, zs2, out2⟩ := r
      rw [hb] at h
      obtain ⟨zsU, stmts, hF, hz, ho⟩ := run_fold l zs2 zs1 out2 out1 h
      rcases run_body hb with ⟨hw, rfl, rfl⟩ | ⟨w, x, p, i, hw, hw0, rfl, hp, hc⟩
      · exact ⟨zsU, stmts, .skip hw hF, hz, ho⟩
      · rcases hc with ⟨hgl, z, hzs, rfl⟩ | ⟨nodeTy, hgl, hne, z₁, z, hzs, rfl⟩
        · refine ⟨z :: zsU, gepS le obj p z ty :: storeS z x ty :: stmts, .store hw hw0 hp hgl hF, ?_, ?_⟩
          · rw [hzs, hz]; rfl
          · rw [ho]; simp
        · refine ⟨z₁ :: z :: zsU, gepS le obj p z₁ nodeTy :: castS z₁ z ty :: storeS z x ty :: stmts,
            .storeCast hw hw0 hp hgl hne hF, ?_, ?_⟩
          · rw [hzs, hz]; rfl
          · rw [ho]; simp

/-- `enumWriteG` with the fields' part named. -/
def enumWriteG' (structs' : List (String × List Ty)) (le : LoweredEnum) (obj : Operand) (variant : Nat)
    (args : List AggArg) : GM Unit := do
  let some fs := le.fields[variant]? | throw "a variant with no fields"
  unless fs.length == args.length do throw "the arguments are not the variant's fields"
  let _ ← (fs.zip args).foldlM (init := ()) (fieldBodyG structs' le obj)
  storeTagG le obj variant

theorem enumWriteG_eq (structs' : List (String × List Ty)) (le : LoweredEnum) (obj : Operand) (variant : Nat)
    (args : List AggArg) : enumWriteG structs' le obj variant args = enumWriteG' structs' le obj variant args := rfl

theorem run_enumWriteG {structs' : List (String × List Ty)} {le : LoweredEnum} {obj : Operand} {V : Nat}
    {args : List AggArg} {zs : List Nat} {out : List HStmt}
    (h : GM.run (enumWriteG structs' le obj V args) zs = .ok ((), out, [])) :
    ∃ fs, le.fields[V]? = some fs ∧ fs.length = args.length ∧ ∃ zsF stmtsF z,
      FEmit structs' le obj (fs.zip args) zsF stmtsF ∧ zs = zsF ++ [z] ∧
      out = stmtsF ++ [⟨[(z, .ptr (.int le.tagBits))], .gep (.ptr (.struct le.loweredName)) obj
          [.imm 64 0, .imm 64 0]⟩, ⟨[], .base (.mstore (.var z) (.imm le.tagBits V) (.int le.tagBits))⟩] := by
  rw [enumWriteG_eq] at h
  unfold GM.run enumWriteG' at h
  cases hfs : le.fields[V]? with
  | none => simp only [hfs] at h; exact absurd h (by intro h; cases h)
  | some fs =>
    simp only [hfs] at h
    by_cases hlen : (fs.length == args.length) = true
    · simp only [hlen, ↓reduceIte] at h
      rw [gm_bind_apply] at h
      cases hf : ((fs.zip args).foldlM (fieldBodyG structs' le obj) () : GM Unit) (zs, []) with
      | error e => rw [hf] at h; exact absurd h (by intro h; cases h)
      | ok r =>
        obtain ⟨u, zs1, out1⟩ := r
        rw [hf] at h
        obtain ⟨zsU, stmts, hF, hz, ho⟩ := run_fold _ zs zs1 [] out1 hf
        cases zs1 with
        | nil => exact absurd h (by intro h; cases h)
        | cons z zs2 =>
          have h' : (Except.ok ((), out1 ++ [⟨[(z, .ptr (.int le.tagBits))], .gep (.ptr (.struct le.loweredName)) obj
              [.imm 64 0, .imm 64 0]⟩] ++ [⟨[], .base (.mstore (.var z) (.imm le.tagBits V) (.int le.tagBits))⟩], zs2) :
              Except String (Unit × List HStmt × List Nat)) = Except.ok ((), out, []) := h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h'
          obtain ⟨h1, rfl⟩ := h'
          refine ⟨fs, rfl, by simpa using hlen, zsU, stmts, z, hF, hz, ?_⟩
          rw [← h1, ho]
          simp
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (by intro h; cases h)


end Fe.Sonatina.Stage3.Place.ObjLower
