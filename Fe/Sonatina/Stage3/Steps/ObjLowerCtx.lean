import Fe.Sonatina.Stage3.Steps.ObjLowerWins

/-!
# The two struct tables agree on a type with no enum (`s3/enumtier`, step 3)

For a type that holds no enum and is live, the lowered type is read in the output's table as the type is in the input's: its
size, whether it is an H type, its zero, what a typed load of it gives, and the offset a path of indices reaches.  This is
what the statements the pass leaves need, whose step in `c'` is the input's in `c`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

theorem live_mono {structs : List (String × List Ty)} {em : EnumMap} {dead : List String} :
    ∀ (g : Nat) (T : Ty) (g' : Nat), g ≤ g' → Ty.live structs em dead g T = true → Ty.live structs em dead g' T = true
  | _, .int _, _, _, _ | _, .ptr _, _, _, _ | _, .objRef _, _, _, _ | _, .unit, _, _, _ | _, .constRef _, _, _, h => by
    simpa [Ty.live] using h
  | 0, .array _ _, _, _, h | 0, .struct _, _, _, h | 0, .enum _, _, _, h => by simp [Ty.live] at h
  | g + 1, T, g', hg, h => by
    obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
    cases T with
    | array e n =>
      simp only [Ty.live] at h ⊢
      exact live_mono g e g'' (by omega) h
    | struct nm =>
      simp only [Ty.live, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases hlk : structs.lookup nm with
      | none => simp [hlk] at h
      | some fs =>
        simp only [hlk, List.all_eq_true] at h ⊢
        exact fun F hF => live_mono g F g'' (by omega) (h.2 F hF)
    | enum E =>
      simp only [Ty.live, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      cases hv : enumVariants structs E with
      | none => simp [hv] at h
      | some vss =>
        simp only [hv, List.all_eq_true] at h ⊢
        exact fun vs hvs F hF => live_mono g F g'' (by omega) (h.2 vs hvs F hF)
    | _ => simpa [Ty.live] using h

theorem enumFree_mono {structs : List (String × List Ty)} :
    ∀ (g : Nat) (T : Ty) (g' : Nat), g ≤ g' → Ty.enumFree structs g T = true → Ty.enumFree structs g' T = true
  | _, .int _, _, _, _ | _, .ptr _, _, _, _ | _, .objRef _, _, _, _ | _, .unit, _, _, _ | _, .constRef _, _, _, _ => by
    simp [Ty.enumFree]
  | _, .enum _, _, _, h => by simp [Ty.enumFree] at h
  | 0, .array _ _, _, _, h | 0, .struct _, _, _, h => by simp [Ty.enumFree] at h
  | g + 1, T, g', hg, h => by
    obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
    cases T with
    | array e n =>
      simp only [Ty.enumFree] at h ⊢
      exact enumFree_mono g e g'' (by omega) h
    | struct nm =>
      simp only [Ty.enumFree, List.all_eq_true] at h ⊢
      exact fun F hF => enumFree_mono g F g'' (by omega) (h F hF)
    | enum _ => simp [Ty.enumFree] at h
    | _ => simp [Ty.enumFree]

theorem struct_data {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {g : Nat} {nm : String}
    (hl : Ty.live c.structs em dead (g + 1) (.struct nm) = true) (he : Ty.enumFree c.structs (g + 1) (.struct nm) = true) :
    ∃ fs, c.structs.lookup nm = some fs ∧ c'.structs.lookup nm = some (fs.map (lowerTyE em)) ∧
      ∀ F ∈ fs, Ty.live c.structs em dead g F = true ∧ Ty.enumFree c.structs g F = true := by
  simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨⟨hd, hen⟩, hm⟩ := hl
  cases hlk : c.structs.lookup nm with
  | none => simp [hlk] at hm
  | some fs =>
    simp only [hlk, List.all_eq_true] at hm
    simp only [Ty.enumFree, hlk, Option.getD_some, List.all_eq_true] at he
    exact ⟨fs, rfl, hT.lower nm fs hlk (by simpa using hen) (by simpa using hd), fun F hF => ⟨hm F hF, he F hF⟩⟩

theorem mapM_lt_eq {α : Type} {em : EnumMap} {g1 g2 : Ty → Option α} :
    ∀ (fs : List Ty), (∀ F ∈ fs, g1 (lowerTyE em F) = g2 F) → (fs.map (lowerTyE em)).mapM g1 = fs.mapM g2
  | [], _ => rfl
  | F :: fs, h => by
    simp only [List.map_cons, List.mapM_cons, h F (List.mem_cons_self ..),
      mapM_lt_eq fs fun F' hF' => h F' (List.mem_cons_of_mem _ hF')]

theorem all_lt_eq {em : EnumMap} {p1 p2 : Ty → Bool} :
    ∀ (fs : List Ty), (∀ F ∈ fs, p1 (lowerTyE em F) = p2 F) → (fs.map (lowerTyE em)).all p1 = fs.all p2
  | [], _ => rfl
  | F :: fs, h => by
    simp only [List.map_cons, List.all_cons, h F (List.mem_cons_self ..),
      all_lt_eq fs fun F' hF' => h F' (List.mem_cons_of_mem _ hF')]

theorem foldlM_lt_eq {em : EnumMap} {s1 s2 : Ty → Option Nat} :
    ∀ (fs : List Ty) (acc : Nat), (∀ F ∈ fs, s1 (lowerTyE em F) = s2 F) →
      (fs.map (lowerTyE em)).foldlM (fun (acc : Nat) t => (acc + ·) <$> s1 t) acc =
        fs.foldlM (fun (acc : Nat) t => (acc + ·) <$> s2 t) acc
  | [], _, _ => rfl
  | F :: fs, acc, h => by
    simp only [List.map_cons, List.foldlM_cons, h F (List.mem_cons_self ..)]
    cases s2 F with
    | none => rfl
    | some n => simp only [Functor.map, Option.map_some, Option.bind_some]; exact foldlM_lt_eq fs _ fun F' hF' => h F' (List.mem_cons_of_mem _ hF')

theorem sizeOf_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.enumFree c.structs f T = true →
      H.sizeOf c'.structs f (lowerTyE em T) = H.sizeOf c.structs f T
  | _, .int _, _, _ | _, .ptr _, _, _ | _, .objRef _, _, _ | _, .unit, _, _ | _, .constRef _, _, _ => by
    simp [lowerTyE, H.sizeOf]
  | _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, .array _ _, hl, _ | 0, .struct _, hl, _ => by simp [Ty.live] at hl
  | f + 1, .array e n, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    simp [lowerTyE, H.sizeOf, sizeOf_lt_eq hT f e hl he]
  | f + 1, .struct nm, hl, he => by
    obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
    simp only [lowerTyE, H.sizeOf, hlk, hlk', Option.bind_some]
    exact foldlM_lt_eq fs 0 fun F hF' => sizeOf_lt_eq hT f F (hF F hF').1 (hF F hF').2

theorem hType_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.enumFree c.structs f T = true →
      Ty.hType c'.structs f (lowerTyE em T) = Ty.hType c.structs f T
  | _, .int _, _, _ | _, .ptr _, _, _ | _, .objRef _, _, _ => by simp [lowerTyE, Ty.hType]
  | f, .unit, _, _ | f, .constRef _, _, _ => by cases f <;> simp [lowerTyE, Ty.hType]
  | _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, .array _ _, hl, _ | 0, .struct _, hl, _ => by simp [Ty.live] at hl
  | f + 1, .array e n, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    simp [lowerTyE, Ty.hType, hType_lt_eq hT f e hl he]
  | f + 1, .struct nm, hl, he => by
    obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
    simp only [lowerTyE, Ty.hType, hlk, hlk']
    exact all_lt_eq fs fun F hF' => hType_lt_eq hT f F (hF F hF').1 (hF F hF').2

theorem vType_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.enumFree c.structs f T = true →
      Ty.vType c'.structs f (lowerTyE em T) = Ty.vType c.structs f T
  | _, .int _, _, _ | _, .ptr _, _, _ | _, .objRef _, _, _ => by simp [lowerTyE, Ty.vType]
  | f, .unit, _, _ | f, .constRef _, _, _ => by cases f <;> simp [lowerTyE, Ty.vType]
  | _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, .array _ _, hl, _ | 0, .struct _, hl, _ => by simp [Ty.live] at hl
  | f + 1, .array e n, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    simp [lowerTyE, Ty.vType, vType_lt_eq hT f e hl he]
  | f + 1, .struct nm, hl, he => by
    obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
    simp only [lowerTyE, Ty.vType, hlk, hlk']
    exact all_lt_eq fs fun F hF' => vType_lt_eq hT f F (hF F hF').1 (hF F hF').2

theorem zeroOf_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.enumFree c.structs f T = true →
      H.Val.zeroOf c'.structs f (lowerTyE em T) = H.Val.zeroOf c.structs f T
  | _, .int _, _, _ | _, .ptr _, _, _ | _, .objRef _, _, _ => by simp [lowerTyE, H.Val.zeroOf]
  | f, .unit, _, _ | f, .constRef _, _, _ => by cases f <;> simp [lowerTyE, H.Val.zeroOf]
  | _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, .array _ _, hl, _ | 0, .struct _, hl, _ => by simp [Ty.live] at hl
  | f + 1, .array e n, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    simp [lowerTyE, H.Val.zeroOf, zeroOf_lt_eq hT f e hl he]
  | f + 1, .struct nm, hl, he => by
    obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
    have hm := mapM_lt_eq (em := em) (g1 := fun t => H.Val.zeroOf c'.structs f t)
      (g2 := fun t => H.Val.zeroOf c.structs f t) fs fun F hF' => zeroOf_lt_eq hT f F (hF F hF').1 (hF F hF').2
    simp [lowerTyE, H.Val.zeroOf, hlk, hlk', hm]

theorem foldlM_load_lt_eq {em : EnumMap} {L1 L2 : Nat → Ty → Option (H.Val × Nat)} (o : Nat) :
    ∀ (fs : List Ty) (acc : List H.Val × Nat), (∀ F ∈ fs, ∀ o', L1 o' (lowerTyE em F) = L2 o' F) →
      (fs.map (lowerTyE em)).foldlM (fun (acc : List H.Val × Nat) t => do
        (L1 (o + acc.2) t).bind fun x => pure (acc.1 ++ [x.1], acc.2 + x.2)) acc =
      fs.foldlM (fun (acc : List H.Val × Nat) t => do
        (L2 (o + acc.2) t).bind fun x => pure (acc.1 ++ [x.1], acc.2 + x.2)) acc
  | [], _, _ => rfl
  | F :: fs, acc, h => by
    simp only [List.map_cons, List.foldlM_cons, h F (List.mem_cons_self ..)]
    cases L2 (o + acc.2) F with
    | none => rfl
    | some r =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_some, Option.pure_def]
      exact foldlM_load_lt_eq o fs _ fun F' hF' => h F' (List.mem_cons_of_mem _ hF')

theorem loadTy_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) (st : H.State) (b : Nat) :
    ∀ (f o : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.enumFree c.structs f T = true →
      st.loadTy c'.structs b f o (lowerTyE em T) = st.loadTy c.structs b f o T
  | f, o, .int _, _, _ => by cases f <;> simp [lowerTyE, H.State.loadTy]
  | f, o, .ptr U, _, _ => by
    cases f <;> simp [lowerTyE, H.State.loadTy, load_ptr_irrel st b o (lowerTyE em U) U]
  | f, o, .objRef U, _, _ => by
    cases f <;> simp [lowerTyE, H.State.loadTy, load_objRef_ptr st b o U (lowerTyE em U)]
  | f, o, .unit, _, _ | f, o, .constRef _, _, _ => by cases f <;> simp [lowerTyE, H.State.loadTy, Ty.fieldTys]
  | _, _, .enum _, _, he => by simp [Ty.enumFree] at he
  | 0, _, .array _ _, hl, _ | 0, _, .struct _, hl, _ => by simp [Ty.live] at hl
  | f + 1, o, .array e n, hl, he => by
    simp only [Ty.live] at hl
    simp only [Ty.enumFree] at he
    have h1 : (Ty.array (lowerTyE em e) n).fieldTys c'.structs =
        some ((List.replicate n e).map (lowerTyE em)) := by simp [Ty.fieldTys, List.map_replicate]
    simp only [lowerTyE, H.State.loadTy, h1, Ty.fieldTys, Option.bind_eq_bind, Option.bind_some]
    rw [← List.map_replicate (f := lowerTyE em), foldlM_load_lt_eq (L1 := fun o' t => st.loadTy c'.structs b f o' t)
      (L2 := fun o' t => st.loadTy c.structs b f o' t) o (List.replicate n e) ([], 0)
      (fun F hF o' => by
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
        exact loadTy_lt_eq hT st b f o' F hl he)]
  | f + 1, o, .struct nm, hl, he => by
    obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
    simp only [lowerTyE, H.State.loadTy, Ty.fieldTys, hlk, hlk', Option.bind_eq_bind, Option.bind_some]
    rw [foldlM_load_lt_eq (L1 := fun o' t => st.loadTy c'.structs b f o' t)
      (L2 := fun o' t => st.loadTy c.structs b f o' t) o fs ([], 0)
      (fun F hF' o' => loadTy_lt_eq hT st b f o' F (hF F hF').1 (hF F hF').2)]

/-- The offset a path of struct and array indices reaches in a live type with no enum is the lowered type's. -/
theorem gepOffset_lt_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {w : H.Val → Nat}
    (hw : ∀ b k, w (.int b k) = k) {env : HEnv} :
    ∀ (g : Nat), g ≤ sizeFuel → ∀ (T : Ty) (ops : List Operand) (is : List H.Val),
      Ty.live c.structs em dead g T = true → Ty.enumFree c.structs g T = true → cx.pathOk g T ops = true →
      ops.mapM (H.evalOp env) = some is →
      gepOffset c'.structs w (lowerTyE em T) is = gepOffset c.structs w T is
  | g, hg, T, [], is, hl, he, hp, hev => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    cases T <;> simp [gepOffset, lowerTyE]
  | 0, hg, T, o :: os, is, hl, he, hp, hev => by simp [Cx.pathOk] at hp
  | g + 1, hg, T, o :: os, is, hl, he, hp, hev => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hev
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hev
    cases T with
    | array e k =>
      simp only [Cx.pathOk, Ty.fieldTys] at hp
      simp only [Ty.live] at hl
      simp only [Ty.enumFree] at he
      have ih := gepOffset_lt_eq hT hcx hw g (by omega) e os xs hl he hp hxs
      have hsz := sizeOf_lt_eq hT sizeFuel e (live_mono g e sizeFuel (by omega) hl)
        (enumFree_mono g e sizeFuel (by omega) he)
      simp only [lowerTyE, gepOffset, hsz, ih, Option.bind_eq_bind]
    | struct nm =>
      obtain ⟨fs, hlk, hlk', hF⟩ := struct_data hT hl he
      cases o with
      | var _ => simp [Cx.pathOk, Ty.fieldTys, hcx, hlk] at hp
      | imm b k0 =>
        simp only [Cx.pathOk, Ty.fieldTys, hcx, hlk] at hp
        cases hfk : fs[k0]? with
        | none => simp [hfk] at hp
        | some F =>
          simp only [hfk] at hp
          have hxv : x = .int b k0 := by simpa [H.evalOp] using hx.symm
          have hwx : w x = k0 := by rw [hxv, hw]
          have hFm := hF F (List.mem_of_getElem? hfk)
          have ih := gepOffset_lt_eq hT hcx hw g (by omega) F os xs hFm.1 hFm.2 hp hxs
          have hfold := foldlM_lt_eq (em := em) (s1 := fun t => H.sizeOf c'.structs sizeFuel t)
            (s2 := fun t => H.sizeOf c.structs sizeFuel t) (fs.take k0) 0 fun F' hF' =>
              sizeOf_lt_eq hT sizeFuel F' (live_mono g F' sizeFuel (by omega) (hF F' (List.mem_of_mem_take hF')).1)
                (enumFree_mono g F' sizeFuel (by omega) (hF F' (List.mem_of_mem_take hF')).2)
          simp only [lowerTyE, gepOffset, hlk, hlk', hwx, List.getElem?_map, hfk, Option.map_some,
            Option.bind_some, ← List.map_take, hfold, ih, Option.bind_eq_bind]
    | _ => simp [Cx.pathOk, Ty.fieldTys] at hp

end Fe.Sonatina.Stage3.Place.ObjLower
