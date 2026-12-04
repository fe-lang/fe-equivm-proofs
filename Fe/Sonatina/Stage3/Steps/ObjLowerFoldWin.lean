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
      out = stmtsF ++ [gepS le obj [(0, .int le.tagBits)] z (.int le.tagBits),
          storeS z (.imm le.tagBits V) (.int le.tagBits)] := by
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
          simp [gepS, storeS]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (by intro h; cases h)


/-! ## State lemmas -/

theorem write_nil_at (st : H.State) (b o : Nat) : st.write (.at b o) [] = st := by
  simp only [State.write, List.zipIdx_nil, List.foldl_nil]
  congr 1
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_modify]
  by_cases h : b = i <;> cases st.blocks[i]? <;> simp [h]

theorem range_write (st : H.State) (r : H.Range) (cs : List H.MByte) (a : H.Val) (len : Nat) :
    (st.write r cs).range a len = st.range a len := by
  cases r with
  | empty => rfl
  | «at» b o =>
    unfold State.range
    by_cases hl : len = 0
    · simp [hl]
    · simp only [hl, ite_false]
      cases a with
      | ptr b' o' =>
        simp only [write_blocks_get?]
        cases st.blocks[b']? with
        | none => rfl
        | some blk => by_cases hb : b' = b <;> simp [hb]
      | int _ _ => rfl
      | agg _ => rfl
      | cref _ _ _ => rfl

theorem range_sub {st : H.State} {b o n k len : Nat} (h : st.range (.ptr b o) n = some (.at b o))
    (hk : k + len ≤ n) (hl : len ≠ 0) : st.range (.ptr b (o + k)) len = some (.at b (o + k)) := by
  have hn : n ≠ 0 := by omega
  unfold State.range at h ⊢
  simp only [hn, hl, ite_false] at h ⊢
  cases hb : st.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h ⊢
    by_cases hc : o + n ≤ blk.size ∧ o + n < 2 ^ 256
    · have : o + k + len ≤ blk.size ∧ o + k + len < 2 ^ 256 := by omega
      rw [if_pos this]
    · rw [if_neg hc] at h
      cases h

mutual
theorem cells_ne_poison : ∀ (v : H.Val) (c : H.MByte), c ∈ v.cells → c ≠ .poison
  | .int _ _, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp
  | .ptr b o, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp
  | .agg fs, c, hc => cellsAll_ne_poison fs c (by simpa [H.Val.cells] using hc)
  | .cref .., c, hc => by simp [H.Val.cells] at hc

theorem cellsAll_ne_poison : ∀ (fs : List H.Val) (c : H.MByte), c ∈ H.Val.cellsAll fs → c ≠ .poison
  | [], c, hc => by simp [H.Val.cellsAll] at hc
  | v :: fs, c, hc => by
    simp only [H.Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact cells_ne_poison v c hc
    · exact cellsAll_ne_poison fs c hc
end

theorem stepInst_mstore_cases {c' : H.Ctx} {I : ExecutionEnv} {envC : HEnv} {stC : H.State} {p x : Operand}
    {ty : Ty} {b q n : Nat} {y : H.Val} (hp : H.evalOp envC p = some (.ptr b q)) (hy : H.evalOp envC x = some y)
    (hsz : H.sizeOf c'.structs sizeFuel ty = some n) (hrg : stC.range (.ptr b q) n = some (.at b q)) :
    (y.fitsIn c'.structs ty = true ∧ y.cells.length = n ∧
      H.stepInst c' I envC stC (.base (.mstore p x ty)) = .ok [] (stC.write (.at b q) y.cells)) ∨
    ∃ msg, H.stepInst c' I envC stC (.base (.mstore p x ty)) = .stuck msg := by
  have hscp : (H.Val.ptr b q).isScalar = true := rfl
  by_cases hv : Ty.value ty = true
  · have hn32 : n = 32 := by rw [Ty.sizeOf_value hv] at hsz; exact (Option.some.inj hsz).symm
    subst hn32
    by_cases hf : y.fits ty = true
    · left
      refine ⟨by rw [Val.fitsIn_eq_fits_of_value hv]; exact hf, cells_length y (Val.isScalar_of_fits hf), ?_⟩
      simp [H.stepInst, hp, hy, hscp, hv, hf, hrg]
    · right
      exact ⟨"a store of a type that is not a value, or of a value not of its type", by simp [H.stepInst, hp, hy, hscp, hv, hf]⟩
  · have hv' : Ty.value ty = false := by simpa using hv
    by_cases hh : Ty.hType c'.structs sizeFuel ty = true
    · by_cases hf : y.fitsIn c'.structs ty = true
      · left
        refine ⟨hf, Val.fitsIn_cells_length c'.structs sizeFuel ty y n hh hsz hf, ?_⟩
        simp [H.stepInst, hp, hy, hscp, hv', hh, hf, hsz, hrg]
      · right
        exact ⟨"a store of a type that is not a value, or of a value not of its type", by simp [H.stepInst, hp, hy, hscp, hv', hh, hf]⟩
    · right
      exact ⟨"a store of a type that is not a value, or of a value not of its type", by simp [H.stepInst, hp, hy, hscp, hv', hh]⟩

/-- A run of an `mstore` whose pointer and value are known and whose range exists: the value fits, its cells fill the
    range, and the run goes on from the state with the cells written. -/
theorem exec_mstore {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {envC : HEnv} {stC : H.State}
    {p x : Operand} {ty : Ty} {b q n : Nat} {y : H.Val} {rest : List HStmt} {bo : (HLang c' I).BO}
    (hff : stC.FragFit) (hEF : EnvFit envC) (hp : H.evalOp envC p = some (.ptr b q))
    (hy : H.evalOp envC x = some y) (hsz : H.sizeOf c'.structs sizeFuel ty = some n)
    (hrg : stC.range (.ptr b q) n = some (.at b q))
    (hrun : ExecBodyO (HLang c' I) C' envC (⟨[], .base (.mstore p x ty)⟩ :: rest) stC bo) :
    y.fitsIn c'.structs ty = true ∧ y.cells.length = n ∧ (stC.write (.at b q) y.cells).FragFit ∧
      ExecBodyO (HLang c' I) C' envC rest (stC.write (.at b q) y.cells) bo := by
  rcases stepInst_mstore_cases (c' := c') (I := I) hp hy hsz hrg with ⟨hfit, hlen, heq⟩ | ⟨msg, heq⟩
  · rcases exec_cons_nocall (by intro g as h; cases h) hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ |
      ⟨x₀, hst', rfl⟩
    · have hffs := HStep.ff hff hEF (by intro ty o v h; cases h) hst'
      cases hst' with
      | ok hi =>
        rw [heq] at hi
        simp only [IRes.ok.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have henv : env₁' = envC := by
          have := (Cfg.AdceH.bindVals_iff.mp hbind').2.2
          simpa using this
        subst henv
        exact ⟨hfit, hlen, hffs, hrest⟩
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
    · cases hst' with
      | exit hi => rw [heq] at hi; cases hi
      | ub hi => rw [heq] at hi; cases hi
      | exhausted hs => cases hs
  · exfalso
    rcases exec_cons_nocall (by intro g as h; cases h) hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ |
      ⟨x₀, hst', rfl⟩
    · cases hst' with
      | ok hi => rw [heq] at hi; cases hi
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
    · cases hst' with
      | exit hi => rw [heq] at hi; cases hi
      | ub hi => rw [heq] at hi; cases hi
      | exhausted hs => cases hs

/-- Where a field of a variant lies: its lowered type, its size, and that it is within the enum's. -/
theorem enumField_data {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {le : LoweredEnum} (hle : le ∈ les) {E : String}
    (hEq : le.enumName = E) {vss : List (List Ty)} (hvss : enumVariants c.structs E = some vss) {V k : Nat}
    {tys : List Ty} (hV : vss[V]? = some tys) {wfs : List (Nat × Ty)} (hwfs : le.fields[V]? = some wfs) {F : Ty}
    (hk : tys[k]? = some F) {word : Nat} {lty : Ty} (hwk : wfs[k]? = some (word, lty))
    (hlv : Ty.live c.structs em dead sizeFuel (.enum E) = true) :
    lty = lowerTyE em F ∧ ∃ n sk, H.sizeOf c.structs sizeFuel (.enum E) = some n ∧
      H.sizeOf c'.structs sizeFuel (.struct le.loweredName) = some n ∧ H.sizeOf c.structs sizeFuel F = some sk ∧
      H.sizeOf c'.structs sizeFuel lty = some sk ∧ 32 + 32 * word + sk ≤ n ∧
      ∀ g, sizeFuel = g + 1 → H.sizeOf c.structs g F = some sk := by
  subst hEq
  have spec := hT.enums le hle
  obtain ⟨n, hsE, hsL⟩ := spec.size
  obtain ⟨tb', vs, hent, -, hlen, hlk⟩ := enumVariants_spec hvss
  obtain ⟨hVlt, hlookup⟩ := hlk V tys hV
  obtain ⟨g, hg⟩ : ∃ g, sizeFuel = g + 1 := ⟨sizeFuel - 1, by simp [sizeFuel]⟩
  have hsE' := hsE
  rw [hg] at hsE'
  obtain ⟨f', ss, hgf, hss, hsum⟩ := enum_variant_sizes hsE' hent hVlt hlookup
  have hssF : tys.mapM (H.sizeOf c.structs sizeFuel) = some ss := mapM_sizeOf_mono (by omega) hss
  have hlvg : ∀ F' ∈ tys, Ty.live c.structs em dead sizeFuel F' = true := by
    intro F' hF'
    have hlv' := hlv
    rw [hg] at hlv'
    simp only [Ty.live, Bool.and_eq_true, hvss] at hlv'
    exact live_mono g F' sizeFuel (by omega)
      (List.all_eq_true.mp (List.all_eq_true.mp hlv'.2 tys (List.mem_of_getElem? hV)) F' hF')
  have hssL : ((tys.take k).map (lowerTyE em)).mapM (H.sizeOf c'.structs sizeFuel) = some (ss.take k) :=
    mapM_sizeOf_lowerTyE hT le_rfl (tys.take k) (ss.take k) (fun F' hF' => hlvg F' (List.mem_of_mem_take hF'))
      (mapM_take hssF k)
  obtain ⟨vss', hvss', -, -, -, -, hfields, -⟩ := spec.variants
  obtain rfl : vss' = vss := Option.some.inj (hvss'.symm.trans hvss)
  have hfw := fieldWords_of_mapM hfields (t := V) (tys := tys.map (lowerTyE em)) (by simp [hV]) hwfs
  obtain ⟨hlt', ws, hws, hwordeq⟩ := fieldWords_pos hfw k word lty hwk
  have hlty : lty = lowerTyE em F := by simpa [hk] using hlt'.symm
  rw [← List.map_take] at hws
  have hsw : (ss.take k).sum = 32 * ws.sum := mapM_sizes_words (le_refl _) _ _ _ hssL hws
  obtain ⟨sk, hsk, hssk⟩ := mapM_getElem?_some hssF hk
  have hsk' : H.sizeOf c'.structs sizeFuel lty = some sk := by
    rw [hlty]; exact sizeOf_lowerTyE hT sizeFuel le_rfl F sk (hlvg F (List.mem_of_getElem? hk)) hsk
  have hsplit := congrArg List.sum (List.take_append_drop (k + 1) ss)
  rw [List.sum_append, List.take_add_one, hssk] at hsplit
  simp only [List.sum_append, Option.toList_some, List.sum_cons, List.sum_nil] at hsplit
  refine ⟨hlty, n, sk, hsE, hsL, hsk, hsk', by omega, fun g' hg' => ?_⟩
  obtain ⟨sk0, hsk0, hssk0⟩ := mapM_getElem?_some hss hk
  have hg'' : g' = g := by omega
  subst hg''
  have : sk0 = sk := by
    rw [hssk0] at hssk; exact Option.some.inj hssk
  subst this
  exact sizeOf_mono c.structs f' F sk0 g' (by omega) hsk0

theorem gep_step_eq {c' : H.Ctx} {I : ExecutionEnv} {stC : H.State} {envC : HEnv} {obj : Operand}
    {le : LoweredEnum} {p : List (Nat × Ty)} {z : Nat} {nodeTy : Ty} {b₀ o₀ off : Nat}
    (hv : H.evalOp envC obj = some (.ptr b₀ o₀))
    (hoff : gepOffset c'.structs stC.word (.ptr (.struct le.loweredName)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) =
      some off) (hlt : o₀ + off < 2 ^ 256) :
    H.stepInst c' I envC stC (gepS le obj p z nodeTy).inst = .ok [.ptr b₀ (o₀ + off)] stC := by
  have hg := stepInst_gep_shift (c' := c') (I := I) (st' := stC) hv rfl hoff
  have hshift : shiftVal (.ptr b₀ o₀) off = .ptr b₀ (o₀ + off) := by
    simp only [shiftVal]; rw [Nat.mod_eq_of_lt hlt]
  rw [hshift] at hg
  exact hg

theorem bind_ptr {c' : H.Ctx} {envC : HEnv} {z : Nat} {T : Ty} {b₀ q : Nat} (hlt : q < 2 ^ 256) :
    H.bindVals c'.structs envC [(z, .ptr T)] [.ptr b₀ q] = some (envC.insert z (.ptr b₀ q)) := by
  refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
  intro r hr
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hr
  subst hr
  simp only [H.Val.fitsIn, decide_eq_true_eq]
  exact hlt

/-- A `gep` along a path to a pointer that fits, as a pure run. -/
theorem prun_gep {c' : H.Ctx} {I : ExecutionEnv} {stC : H.State} {envC : HEnv} {obj : Operand}
    {le : LoweredEnum} {p : List (Nat × Ty)} {z : Nat} {nodeTy : Ty} {b₀ o₀ off : Nat}
    (hv : H.evalOp envC obj = some (.ptr b₀ o₀))
    (hoff : gepOffset c'.structs stC.word (.ptr (.struct le.loweredName)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) =
      some off) (hlt : o₀ + off < 2 ^ 256) :
    PRun c' I stC envC [gepS le obj p z nodeTy] (envC.insert z (.ptr b₀ (o₀ + off))) :=
  .cons (vs := [.ptr b₀ (o₀ + off)]) (by simp [gepS, HInst.noAlloc]) (by intro g as h; cases h)
    (gep_step_eq hv hoff hlt) (bind_ptr (by simpa using hlt)) .nil

/-- The same with the bitcast of the pointer to the field's type. -/
theorem prun_gep_cast {c' : H.Ctx} {I : ExecutionEnv} {stC : H.State} {envC : HEnv} {obj : Operand}
    {le : LoweredEnum} {p : List (Nat × Ty)} {z₁ z : Nat} {nodeTy ty : Ty} {b₀ o₀ off : Nat}
    (hv : H.evalOp envC obj = some (.ptr b₀ o₀))
    (hoff : gepOffset c'.structs stC.word (.ptr (.struct le.loweredName)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) =
      some off) (hlt : o₀ + off < 2 ^ 256) :
    PRun c' I stC envC [gepS le obj p z₁ nodeTy, castS z₁ z ty]
      ((envC.insert z₁ (.ptr b₀ (o₀ + off))).insert z (.ptr b₀ (o₀ + off))) := by
  refine .cons (env₁ := envC.insert z₁ (.ptr b₀ (o₀ + off))) (vs := [.ptr b₀ (o₀ + off)])
    (by simp [gepS, HInst.noAlloc]) (by intro g as h; cases h) (gep_step_eq hv hoff hlt)
    (bind_ptr (by simpa using hlt))
    (.cons (vs := [.ptr b₀ (o₀ + off)]) (by simp [castS, HInst.noAlloc]) (by intro g as h; cases h) ?_
      (bind_ptr (by simpa using hlt)) .nil)
  simp [castS, H.stepInst, H.evalOp, insert_get, H.Val.isScalar, castVal, Ty.value]

/-- The first words of the fields are the words of the fields before, from `w0`. -/
def WChain (structs' : List (String × List Ty)) : List (Nat × Ty) → Nat → Prop
  | [], _ => True
  | (word, ty) :: l, w0 => word = w0 ∧ ∃ wd, wordsOf structs' ty = some wd ∧ WChain structs' l (w0 + wd)

theorem fieldWords_chain {structs : List (String × List Ty)} {fields : List Ty} {r : List (Nat × Ty)}
    (h : fieldWords structs fields = some r) : WChain structs r 0 := by
  unfold fieldWords at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, rfl⟩ := h
  have key : ∀ (fs : List Ty) (w0 : Nat) (acc : List (Nat × Ty)) (q : Nat × List (Nat × Ty)),
      fs.foldlM (fun (a : Nat × List (Nat × Ty)) ty => do
        let w ← wordsOf structs ty
        return (a.1 + w, a.2 ++ [(a.1, ty)])) (w0, acc) = some q →
      ∃ tail, q.2 = acc ++ tail ∧ WChain structs tail w0 := by
    intro fs
    induction fs with
    | nil =>
      intro w0 acc q h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, trivial⟩
    | cons ty fs ih =>
      intro w0 acc q h
      simp only [List.foldlM_cons] at h
      cases hw : wordsOf structs ty with
      | none => simp [hw] at h
      | some w =>
        simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        obtain ⟨tail', hq, hc⟩ := ih (w0 + w) (acc ++ [(w0, ty)]) q h
        exact ⟨(w0, ty) :: tail', by simpa using hq, rfl, w, hw, hc⟩
  obtain ⟨tail, hq, hc⟩ := key fields 0 [] p hp
  simpa [hq] using hc

/-- The fields of a variant of a live enum with no reference and a value type, one fuel level down. -/
theorem enum_field_facts {c : H.Ctx} {em : EnumMap} {dead : List String} {E : String} {vss : List (List Ty)}
    (hvss : enumVariants c.structs E = some vss) {V : Nat} {tys : List Ty} (hV : vss[V]? = some tys) {g : Nat}
    (hg : sizeFuel = g + 1) (hl : Ty.live c.structs em dead sizeFuel (.enum E) = true)
    (hr : hasRef c.structs sizeFuel (.enum E) = false) (hv : Ty.vType c.structs sizeFuel (.enum E) = true) :
    ∀ F ∈ tys, Ty.live c.structs em dead g F = true ∧ hasRef c.structs g F = false ∧
      Ty.vType c.structs g F = true := by
  obtain ⟨tb, vs, hent, -, hlen, hlk⟩ := enumVariants_spec hvss
  obtain ⟨hVlt, hlookup⟩ := hlk V tys hV
  rw [hg] at hl hr hv
  intro F hF
  refine ⟨?_, ?_, ?_⟩
  · simp only [Ty.live, Bool.and_eq_true, hvss] at hl
    exact List.all_eq_true.mp (List.all_eq_true.mp hl.2 tys (List.mem_of_getElem? hV)) F hF
  · simp only [hasRef, hvss, List.any_eq_false] at hr
    have h1 := hr tys (List.mem_of_getElem? hV)
    simp at h1
    simpa using h1 F hF
  · have h2 : 2 ≤ sizeFuel := by simp [sizeFuel]
    obtain ⟨f', hf'⟩ : ∃ f', g = f' + 1 := ⟨g - 1, by omega⟩
    simp only [Ty.vType, hent, List.all_eq_true] at hv
    have := hv _ (List.getElem_mem hVlt)
    rw [enumEntry_getElem hent hVlt] at this
    subst hf'
    simp only [Ty.vType, hlookup, List.all_eq_true] at this
    exact Ty.vType_mono c.structs f' F (f' + 1) (by omega) (this F hF)

/-- The `mstore` of a field: its cells refine the input's cells of the field, and fill the field's range. -/
theorem store_field {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {g : Nat}
    (hg : sizeFuel = g + 1) {n : Nat} {st' stC : H.State} {b₀ o₀ : Nat}
    (hrg : st'.range (.ptr b₀ o₀) n = some (.at b₀ o₀)) {Qacc : List H.MByte}
    (hstC : stC = st'.write (.at b₀ (o₀ + 32)) Qacc) {word : Nat} (hQlen : Qacc.length = 32 * word)
    (hff : stC.FragFit) {env₁ : HEnv} (hEF : EnvFit env₁) {z : Nat} {x : Operand} {ty F : Ty} {y val : H.Val}
    {cs : List H.MByte} {sk : Nat} (hsk0 : sk ≠ 0) (hbound : 32 + 32 * word + sk ≤ n)
    (hp1 : H.evalOp env₁ (.var z) = some (.ptr b₀ (o₀ + (32 + 32 * word)))) (hy1 : H.evalOp env₁ x = some y)
    (hsk' : H.sizeOf c'.structs sizeFuel ty = some sk) (hlty : ty = lowerTyE em F)
    (hl : Ty.live c.structs em dead g F = true) (hr : Ty.refFree c.structs g F = true)
    (hv : Ty.vType c.structs g F = true) (hVT : VT c' c em les F y val) (hfit : val.fitsIn c.structs F = true)
    (hcells : H.Val.cellsOf c.structs g F val = some cs) {R : List HStmt} {bo : (HLang c' I).BO}
    (hrun : ExecBodyO (HLang c' I) C' env₁ (storeS z x ty :: R) stC bo) :
    List.Forall₂ H.MByteP y.cells cs ∧ (∀ c ∈ y.cells, c ≠ .poison) ∧ y.cells.length = sk ∧
      (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ y.cells)).FragFit ∧
      ExecBodyO (HLang c' I) C' env₁ R (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ y.cells)) bo := by
  have hrg1 : stC.range (.ptr b₀ (o₀ + (32 + 32 * word))) sk = some (.at b₀ (o₀ + (32 + 32 * word))) := by
    rw [hstC, range_write]
    exact range_sub hrg (by omega) hsk0
  obtain ⟨hfit', hlen, hff', hrest⟩ := exec_mstore (c' := c') (I := I) (C' := C') hff hEF hp1 hy1 hsk' hrg1 hrun
  have hq : List.Forall₂ H.MByteP y.cells cs :=
    cellsOf_poison_refines hT g (by omega) F y val cs hl hr hv hVT hfit (by rw [← hlty]; exact hfit') hcells
  have hst : stC.write (.at b₀ (o₀ + (32 + 32 * word))) y.cells = st'.write (.at b₀ (o₀ + 32)) (Qacc ++ y.cells) := by
    rw [write_append, hstC]
    have : o₀ + 32 + Qacc.length = o₀ + (32 + 32 * word) := by omega
    rw [this]
  rw [hst] at hff' hrest
  exact ⟨hq, cells_ne_poison y, hlen, hff', hrest⟩

theorem evalOp_insert_ne (env : HEnv) (o : Operand) (z : Nat) (v : H.Val) (h : o ≠ .var z) :
    H.evalOp (env.insert z v) o = H.evalOp env o := by
  cases o with
  | imm _ _ => rfl
  | var u =>
    have hu : z ≠ u := fun e => h (by rw [e])
    simp [H.evalOp, insert_get, hu]

theorem evalOp_agree (env env' : HEnv) (zs₀ : List Nat) (o : Operand) (ho : ∀ u ∈ zs₀, o ≠ .var u)
    (hag : ∀ y, y ∉ zs₀ → env[y]? = env'[y]?) : H.evalOp env o = H.evalOp env' o := by
  cases o with
  | imm _ _ => rfl
  | var u =>
    have : u ∉ zs₀ := fun h => ho u h rfl
    simp [H.evalOp, hag u this]

/-- What the fold needs of a field. -/
def FieldOk (c' c : H.Ctx) (em : EnumMap) (dead : List String) (les : List LoweredEnum) (g n : Nat) (env' : HEnv)
    (zs₀ : List Nat) : (((Nat × Ty) × AggArg) × ((Ty × H.Val) × List H.MByte)) → Prop
  | (((word, lty), a), ((F, val), cs)) =>
    lty = lowerTyE em F ∧
    (∃ sk, H.sizeOf c'.structs sizeFuel lty = some sk ∧ H.sizeOf c.structs g F = some sk ∧
      32 + 32 * word + sk ≤ n) ∧
    Ty.live c.structs em dead g F = true ∧ Ty.refFree c.structs g F = true ∧ Ty.vType c.structs g F = true ∧
    val.fitsIn c.structs F = true ∧ H.Val.cellsOf c.structs g F val = some cs ∧
    ∀ x, a = AggArg.op x → ∃ y, H.evalOp env' x = some y ∧ VT c' c em les F y val ∧ ∀ u ∈ zs₀, x ≠ .var u

theorem fields_exec {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {le : LoweredEnum} (hspec : EnumSpec c.structs c'.structs em le.enumName le) {obj : Operand} {n g : Nat}
    (hg : sizeFuel = g + 1) (hsL : H.sizeOf c'.structs sizeFuel (.struct le.loweredName) = some n)
    {st' : H.State} {b₀ o₀ : Nat} (hrg : st'.range (.ptr b₀ o₀) n = some (.at b₀ o₀)) {env' : HEnv}
    {zs₀ : List Nat} (hobj : ∀ u ∈ zs₀, obj ≠ .var u) :
    ∀ (D : List (((Nat × Ty) × AggArg) × ((Ty × H.Val) × List H.MByte))) (zs : List Nat) (stmts : List HStmt),
      FEmit c'.structs le obj (D.map (·.1)) zs stmts →
      (∀ d ∈ D, FieldOk c' c em dead les g n env' zs₀ d) →
      ∀ (w0 : Nat), WChain c'.structs (D.map (·.1.1)) w0 →
      ∀ (envC : HEnv) (stC : H.State) (Qacc : List H.MByte), (∀ u ∈ zs, u ∈ zs₀) →
        (∀ y, y ∉ zs₀ → envC[y]? = env'[y]?) → EnvFit envC → stC.FragFit →
        stC = st'.write (.at b₀ (o₀ + 32)) Qacc → Qacc.length = 32 * w0 →
        H.evalOp envC obj = some (.ptr b₀ o₀) →
        ∀ (rest : List HStmt) (bo : (HLang c' I).BO),
          ExecBodyO (HLang c' I) C' envC (stmts ++ rest) stC bo →
          ∃ (envN : HEnv) (Qs : List (List H.MByte)), EnvFit envN ∧ (∀ y, y ∉ zs₀ → envN[y]? = env'[y]?) ∧
            H.evalOp envN obj = some (.ptr b₀ o₀) ∧
            (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ Qs.flatten)).FragFit ∧
            ExecBodyO (HLang c' I) C' envN rest (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ Qs.flatten)) bo ∧
            List.Forall₂ (fun q cs => List.Forall₂ H.MByteP q cs) Qs (D.map (·.2.2)) ∧
            ∀ c ∈ Qs.flatten, c ≠ .poison := by
  intro D
  induction D with
  | nil =>
    intro zs stmts hF hok w0 hch envC stC Qacc hsub hag hEF hff hst hQlen hobjv rest bo hrun
    simp only [List.map_nil] at hF
    cases hF
    subst hst
    refine ⟨envC, [], hEF, hag, hobjv, by simpa using hff, by simpa using hrun, .nil, by simp⟩
  | cons d D' ih =>
    obtain ⟨⟨⟨word, lty⟩, a⟩, ⟨⟨F, val⟩, cs⟩⟩ := d
    intro zs stmts hF hok w0 hch envC stC Qacc hsub hag hEF hff hst hQlen hobjv rest bo hrun
    simp only [List.map_cons] at hF hch
    obtain ⟨hword, wd, hwd, hch'⟩ := hch
    obtain ⟨hlty, ⟨sk, hsk', hsk, hbound⟩, hl, hr, hv, hfit, hcells, hop⟩ := hok _ (List.mem_cons_self ..)
    have hok' : ∀ d ∈ D', FieldOk c' c em dead les g n env' zs₀ d := fun d hd => hok d (List.mem_cons_of_mem _ hd)
    cases hF with
    | skip hw hF' =>
      have hsk0 : sk = 0 := by have := wordsOf_mul (le_refl sizeFuel) hsk' hw; omega
      subst hsk0
      obtain ⟨cs0, hcs0, hlen0⟩ := Val.cellsOf_length c.structs g F val 0 hv hsk hfit
      rw [hcells] at hcs0
      have hcs : cs = [] := by
        have := Option.some.inj hcs0
        subst this
        exact List.length_eq_zero_iff.mp hlen0
      obtain rfl : wd = 0 := Option.some.inj (hwd.symm.trans hw)
      obtain ⟨envN, Qs, hEFN, hagN, hobjN, hffN, hexN, hF2, hnp⟩ :=
        ih zs stmts hF' hok' (w0 + 0) hch' envC stC Qacc hsub hag hEF hff hst (by simpa using hQlen) hobjv rest bo hrun
      refine ⟨envN, [] :: Qs, hEFN, hagN, hobjN, by simpa using hffN, by simpa using hexN,
        .cons (by rw [hcs]; exact .nil) hF2, ?_⟩
      intro c hc
      simp only [List.flatten_cons, List.nil_append] at hc
      exact hnp c hc
    | @store word₁ w lty x l zs' stmts' p i z hw hw0 hp hgl hF' =>
      have hsk32 : sk = 32 * w := wordsOf_mul (le_refl sizeFuel) hsk' hw
      obtain rfl : wd = w := Option.some.inj (hwd.symm.trans hw)
      have hsk0 : sk ≠ 0 := by omega
      obtain ⟨y, hy, hVT, hxz⟩ := hop x rfl
      have hzmem : z ∈ zs₀ := hsub z (List.mem_cons_self ..)
      have hn0 : n ≠ 0 := by omega
      have hq : o₀ + (32 + 32 * word) < 2 ^ 256 := by
        have := State.range_no_wrap hn0 hrg
        omega
      have hoff : gepOffset c'.structs stC.word (.ptr (.struct le.loweredName))
          (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) = some (32 + 32 * word) :=
        path_gep (fun _ _ => rfl) hspec.table (fun q hq => WordTy.of_wordType _ _ (hspec.wordType q hq))
          hspec.cumulative (f := g) (by omega) (by rw [← hg]; exact hsL) hp (by omega)
      have hP := prun_gep (I := I) (z := z) (nodeTy := lty) hobjv hoff hq
      have hrun' := hP.exec (rest := storeS z x lty :: (stmts' ++ rest)) hrun
      have hEF1 := hP.fit hEF
      have hp1 : H.evalOp (envC.insert z (.ptr b₀ (o₀ + (32 + 32 * word)))) (.var z) =
          some (.ptr b₀ (o₀ + (32 + 32 * word))) := by simp [H.evalOp, insert_get]
      have hxne : x ≠ .var z := hxz z hzmem
      have hy1 : H.evalOp (envC.insert z (.ptr b₀ (o₀ + (32 + 32 * word)))) x = some y := by
        rw [evalOp_insert_ne _ _ _ _ hxne, evalOp_agree envC env' zs₀ x hxz hag]; exact hy
      have hobjne : obj ≠ .var z := hobj z hzmem
      have hQw : Qacc.length = 32 * word := by omega
      obtain ⟨hq', hnp, hlen, hff1, hrest⟩ := store_field hT hg hrg hst hQw hff hEF1 hsk0 hbound hp1 hy1 hsk' hlty
        hl hr hv hVT hfit hcells hrun'
      obtain ⟨envN, Qs, hEFN, hagN, hobjN, hffN, hexN, hF2, hnp2⟩ :=
        ih zs' stmts' hF' hok' (w0 + wd) hch' (envC.insert z (.ptr b₀ (o₀ + (32 + 32 * word))))
          (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ y.cells)) (Qacc ++ y.cells)
          (fun u hu => hsub u (List.mem_cons_of_mem _ hu))
          (fun y' hy' => by
            have hne : z ≠ y' := fun h => hy' (by rw [← h]; exact hzmem)
            rw [insert_get, if_neg hne]
            exact hag y' hy')
          hEF1 hff1 rfl (by simp [hlen, hsk32, hQlen]; omega)
          (by rw [evalOp_insert_ne _ _ _ _ hobjne]; exact hobjv) rest bo hrest
      refine ⟨envN, y.cells :: Qs, hEFN, hagN, hobjN, ?_, ?_, .cons hq' hF2, ?_⟩
      · simpa [List.append_assoc] using hffN
      · simpa [List.append_assoc] using hexN
      · intro c hc
        simp only [List.flatten_cons, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hnp c hc
        · exact hnp2 c hc
    | @storeCast word₁ w ty₁ nodeTy x l zs' stmts' p i z₁ z hw hw0 hp hgl hne hF' =>
      have hsk32 : sk = 32 * w := wordsOf_mul (le_refl sizeFuel) hsk' hw
      obtain rfl : wd = w := Option.some.inj (hwd.symm.trans hw)
      have hsk0 : sk ≠ 0 := by omega
      obtain ⟨y, hy, hVT, hxz⟩ := hop x rfl
      have hzmem : z ∈ zs₀ := hsub z (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hz1mem : z₁ ∈ zs₀ := hsub z₁ (List.mem_cons_self ..)
      have hn0 : n ≠ 0 := by omega
      have hq : o₀ + (32 + 32 * word) < 2 ^ 256 := by
        have := State.range_no_wrap hn0 hrg
        omega
      have hoff : gepOffset c'.structs stC.word (.ptr (.struct le.loweredName))
          (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) = some (32 + 32 * word) :=
        path_gep (fun _ _ => rfl) hspec.table (fun q hq => WordTy.of_wordType _ _ (hspec.wordType q hq))
          hspec.cumulative (f := g) (by omega) (by rw [← hg]; exact hsL) hp (by omega)
      have hP := prun_gep_cast (I := I) (z₁ := z₁) (z := z) (nodeTy := nodeTy) (ty := lty) hobjv hoff hq
      have hrun' := hP.exec (rest := storeS z x lty :: (stmts' ++ rest)) hrun
      have hEF1 := hP.fit hEF
      have hp1 : H.evalOp ((envC.insert z₁ (.ptr b₀ (o₀ + (32 + 32 * word)))).insert z (.ptr b₀ (o₀ + (32 + 32 * word)))) (.var z) =
          some (.ptr b₀ (o₀ + (32 + 32 * word))) := by simp [H.evalOp, insert_get]
      have hxne : x ≠ .var z := hxz z hzmem
      have hy1 : H.evalOp ((envC.insert z₁ (.ptr b₀ (o₀ + (32 + 32 * word)))).insert z (.ptr b₀ (o₀ + (32 + 32 * word)))) x = some y := by
        rw [evalOp_insert_ne _ _ _ _ hxne, evalOp_insert_ne _ _ _ _ (hxz z₁ hz1mem), evalOp_agree envC env' zs₀ x hxz hag]; exact hy
      have hobjne : obj ≠ .var z := hobj z hzmem
      have hQw : Qacc.length = 32 * word := by omega
      obtain ⟨hq', hnp, hlen, hff1, hrest⟩ := store_field hT hg hrg hst hQw hff hEF1 hsk0 hbound hp1 hy1 hsk' hlty
        hl hr hv hVT hfit hcells hrun'
      obtain ⟨envN, Qs, hEFN, hagN, hobjN, hffN, hexN, hF2, hnp2⟩ :=
        ih zs' stmts' hF' hok' (w0 + wd) hch' ((envC.insert z₁ (.ptr b₀ (o₀ + (32 + 32 * word)))).insert z (.ptr b₀ (o₀ + (32 + 32 * word))))
          (st'.write (.at b₀ (o₀ + 32)) (Qacc ++ y.cells)) (Qacc ++ y.cells)
          (fun u hu => hsub u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
          (fun y' hy' => by
            have hne : z ≠ y' := fun h => hy' (by rw [← h]; exact hzmem)
            have hne1 : z₁ ≠ y' := fun h => hy' (by rw [← h]; exact hz1mem)
            rw [insert_get, if_neg hne, insert_get, if_neg hne1]
            exact hag y' hy')
          hEF1 hff1 rfl (by simp [hlen, hsk32, hQlen]; omega)
          (by rw [evalOp_insert_ne _ _ _ _ hobjne, evalOp_insert_ne _ _ _ _ (hobj z₁ hz1mem)]; exact hobjv) rest bo hrest
      refine ⟨envN, y.cells :: Qs, hEFN, hagN, hobjN, ?_, ?_, .cons hq' hF2, ?_⟩
      · simpa [List.append_assoc] using hffN
      · simpa [List.append_assoc] using hexN
      · intro c hc
        simp only [List.flatten_cons, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hnp c hc
        · exact hnp2 c hc

end Fe.Sonatina.Stage3.Place.ObjLower
