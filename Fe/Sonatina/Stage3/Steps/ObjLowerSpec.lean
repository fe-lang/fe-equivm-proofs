import Fe.Sonatina.Stage3.Steps.ObjLower
import Fe.Sonatina.Cfg.ObjErase
import Fe.Sonatina.Stage3.Steps.MemLegInv

/-!
# What the object lowering check says (`s3/s4d`, `s3/enumtier`)

`whyFn` is a function that compares the two functions and returns an error or the ids it consumed.
The simulation needs the comparison as facts: `Win` is what is known of the output once the window
of one input statement has been matched (`win_spec`), `WinFold` the same for the pair `enum.make; obj.store` the
pass folds, `BodyOk` of a body, `BlockOk` of a block, and `Good` of the whole function (`whyFn_good`).  The input has
been checked to be in strict SSA form (`hPre`).

The windows that emit statements of the output's own (the enum instructions) say that the statements are what a
generator of `ObjLowerGen` emits on some ids, all fresh (`GenRun`), and for a window that ends in a value, that
`ren` names that value for the input's result (`GenAt`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The statement is an object or enum instruction: the pass lowers it. -/
def HInst.isObj : HInst → Bool
  | .objAlloc _ | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objMaterializeStack ..
  | .objStoreV .. | .enumMake .. | .enumTag .. | .enumIsVariant .. | .enumAssertVariant .. | .enumExtract ..
  | .enumGetTag .. | .enumAssertVariantRef .. | .enumProj .. => true
  | _ => false

/-- An id the output may define in a window (`Cx.fresh`): no declaration of the input, no key and no target of `ren`. -/
def Cx.FreshP (cx : Cx) (y : Nat) : Prop :=
  cx.decls.lookup y = none ∧ cx.ren.lookup y = none ∧ ∀ p ∈ cx.ren, p.2 ≠ y

theorem Cx.fresh_iff {cx : Cx} {y : Nat} : cx.fresh y = true ↔ cx.FreshP y := by
  simp only [Cx.fresh, Cx.FreshP, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true,
    bne_iff_ne, ne_eq, and_assoc]

/-- The statements are what the generator `g` emits, with the result `o`, on ids all of which are fresh. -/
def GenRun {α : Type} (fresh : Nat → Prop) (g : GM α) (o : α) (stmts : List HStmt) : Prop :=
  ∃ zs, GM.run g zs = .ok (o, stmts, []) ∧ zs.Nodup ∧ ∀ z ∈ zs, fresh z

/-- The statements are what the generator `g` emits on distinct ids, ending in the value `z` that `ren` names for the
    input's result `v`; the ids but `z` are fresh. -/
def GenAt (cx : Cx) (fresh : Nat → Prop) (v : Nat) (ops : List Operand) (g : GM Operand) (stmts : List HStmt) :
    Prop :=
  ∃ zs z, GM.run g zs = .ok (.var z, stmts, []) ∧ zs.Nodup ∧ (∀ y ∈ zs, y ≠ z → fresh y) ∧ z ∈ zs ∧
    cx.decls.lookup z = none ∧ cx.ren.lookup v = some z ∧ ∀ o ∈ ops, o ≠ .var z

/-- The head of the output once the window of the input statement `s` has been matched: `rest` is what
    follows it.  `fresh` says which ids are new (the results of the statements a window emits). -/
inductive Win (cx : Cx) (fresh : Nat → Prop) : HStmt → List HStmt → List HStmt → Prop
  | alloc {T : Ty} {v : Nat} {rest : List HStmt} (hsz : (H.sizeOf cx.structs sizeFuel T).isSome = true)
      (hl : liveTy cx.structs cx.em cx.dead sizeFuel T = true) :
      Win cx fresh ⟨[(v, .objRef T)], .objAlloc T⟩
        (⟨[(v, .ptr (cx.lt T))], .base (.alloca (cx.lt T))⟩ :: rest) rest
  | proj {baseTy R : Ty} {base : Operand} {idxs : List Operand} {v : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef baseTy)) (hi : idxs.any cx.refOp = false)
      (hm : mentionsRef baseTy = false) (hp : cx.pathOk sizeFuel baseTy idxs = true)
      (hsz : (H.sizeOf cx.structs sizeFuel baseTy).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel baseTy = true) :
      Win cx fresh ⟨[(v, .objRef R)], .objProj baseTy base idxs⟩
        (⟨[(v, .ptr (cx.lt R))], .gep (.ptr (cx.lt baseTy)) (cx.rn base)
          (.imm 64 0 :: idxs.map cx.rn)⟩ :: rest) rest
  | index {e E : Ty} {len : Nat} {base idx : Operand} {v : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef (.array e len))) (hw : cx.opTy' idx = some (.int 256))
      (hsz : (H.sizeOf cx.structs sizeFuel (.array e len)).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.array e len) = true) :
      Win cx fresh ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
        (⟨[(v, .ptr (cx.lt E))], .gep (.ptr (cx.lt (.array e len))) (cx.rn base)
          [.imm 64 0, cx.rn idx]⟩ :: rest) rest
  | indexNarrow {e E : Ty} {len w : Nat} {base idx : Operand} {v z : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef (.array e len))) (hw : cx.opTy' idx = some (.int w))
      (hw256 : w < 256) (hi : cx.idxOk idx w = true) (hz : fresh z)
      (hsz : (H.sizeOf cx.structs sizeFuel (.array e len)).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.array e len) = true) :
      Win cx fresh ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
        (⟨[(z, .int 256)], .base (.cast .zext (cx.rn idx) (.int 256))⟩ ::
          ⟨[(v, .ptr (cx.lt E))], .gep (.ptr (cx.lt (.array e len))) (cx.rn base)
            [.imm 64 0, .var z]⟩ :: rest) rest
  | load {ty : Ty} {obj : Operand} {v : Nat} {rest : List HStmt}
      (ho : cx.opTy' obj = some (.objRef ty)) (hc : hasRef cx.structs sizeFuel ty = false)
      (hvt : Ty.vType cx.structs sizeFuel ty = true) (hs : cx.sizePos ty = true) :
      Win cx fresh ⟨[(v, ty)], .objLoad ty obj⟩
        (⟨[(v, cx.lt ty)], .base (.mload (cx.rn obj) (cx.lt ty))⟩ :: rest) rest
  | store {ty : Ty} {obj val : Operand} {rest : List HStmt}
      (ho : cx.opTy' obj = some (.objRef ty)) (hv : cx.opTy' val = some ty)
      (hc : hasRef cx.structs sizeFuel ty = false) (hs : cx.sizePos ty = true)
      (hh : Ty.hType cx.structs sizeFuel ty = true) :
      Win cx fresh ⟨[], .objStore ty obj val⟩
        (⟨[], .base (.mstore (cx.rn obj) (cx.rn val) (cx.lt ty))⟩ :: rest) rest
  /-- `obj.store` at a type that holds an enum (`objStoreV`): one `mstore` of the lowered type. -/
  | storeV {ty : Ty} {obj val : Operand} {rest : List HStmt}
      (ho : cx.opTy' obj = some (.objRef ty)) (hv : cx.opTy' val = some ty)
      (hc : hasRef cx.structs sizeFuel ty = false) (hvt : Ty.vType cx.structs sizeFuel ty = true)
      (hs : cx.sizePos ty = true) (hnh : Ty.hType cx.structs sizeFuel ty = false) :
      Win cx fresh ⟨[], .objStoreV ty obj val⟩
        (⟨[], .base (.mstore (cx.rn obj) (cx.rn val) (cx.lt ty))⟩ :: rest) rest
  | materialize {ty : Ty} {vO vR : Nat} {out : List HStmt}
      (hd : cx.decls.lookup vO = some (.objRef ty)) (hc : cx.refTy ty = false)
      (hr : cx.ren.lookup vR = some (S11a.renId cx.ren vO))
      (hch : cx.ren.lookup vO = none ∨ vO ∈ cx.fdefs) :
      Win cx fresh ⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩ out out
  /-- `enum.make` unfolded: the value is built from its parts. -/
  | enumMake {E : String} {V : Nat} {args : List AggArg} {v : Nat} {le : LoweredEnum} {tys : List Ty}
      {stmts rest : List HStmt} (hv : cx.variant E V = some (le, tys)) (ha : cx.argsOk args tys = true)
      (hg : GenAt cx fresh v ((args.map cx.rnArg).filterMap AggArg.operand?) (enumMakeG cx.structs' le V (args.map cx.rnArg)) stmts) :
      Win cx fresh ⟨[(v, .enum E)], .enumMake E V args⟩ (stmts ++ rest) rest
  | enumTag {a : Operand} {v : Nat} {E : String} {W : Nat} {le : LoweredEnum} {stmts rest : List HStmt}
      (ha : cx.opTy' a = some (.enum E)) (hl : cx.tagged E W = some le)
      (hg : GenAt cx fresh v [cx.rn a] (enumTagG le (cx.rn a)) stmts) :
      Win cx fresh ⟨[(v, .int W)], .enumTag a⟩ (stmts ++ rest) rest
  | enumIsVariant {a : Operand} {V v : Nat} {E : String} {vss : List (List Ty)} {le : LoweredEnum}
      {stmts rest : List HStmt} (ha : cx.opTy' a = some (.enum E)) (hvs : enumVariants cx.structs E = some vss)
      (hV : V < vss.length) (hl : cx.tagged E ((enumTagBits cx.structs E).getD 0) = some le)
      (hg : GenAt cx fresh v [cx.rn a] (enumIsVariantG le (cx.rn a) V) stmts) :
      Win cx fresh ⟨[(v, .int 1)], .enumIsVariant a V⟩ (stmts ++ rest) rest
  | enumAssertVariant {a : Operand} {V : Nat} {E : String} {vss : List (List Ty)} {out : List HStmt}
      (ha : cx.opTy' a = some (.enum E)) (hvs : enumVariants cx.structs E = some vss) (hV : V < vss.length)
      (hl : (cx.leOf E).isSome = true) :
      Win cx fresh ⟨[], .enumAssertVariant a V⟩ out out
  | enumExtract {a : Operand} {V k v : Nat} {F : Ty} {E : String} {le : LoweredEnum} {tys : List Ty}
      {stmts rest : List HStmt} (ha : cx.opTy' a = some (.enum E)) (hv : cx.variant E V = some (le, tys))
      (hk : tys[k]? = some F) (hw : wordsOf cx.structs' (cx.lt F) ≠ some 0)
      (hg : GenAt cx fresh v [cx.rn a] (enumExtractG cx.structs' le (cx.rn a) V k) stmts) :
      Win cx fresh ⟨[(v, F)], .enumExtract a V k⟩ (stmts ++ rest) rest
  | enumGetTag {o : Operand} {v : Nat} {E : String} {W : Nat} {le : LoweredEnum} {stmts rest : List HStmt}
      (hl : cx.tagged E W = some le) (ho : cx.opTy' o = some (.objRef (.enum E)))
      (hg : GenAt cx fresh v [cx.rn o] (enumGetTagG le (cx.rn o)) stmts)
      (hsz : (H.sizeOf cx.structs sizeFuel (.enum E)).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.enum E) = true) :
      Win cx fresh ⟨[(v, .int W)], .enumGetTag E o⟩ (stmts ++ rest) rest
  /-- `enum.assert_variant_ref`: deleted, its result named by its operand. -/
  | enumAssertVariantRef {E : String} {vO vR V : Nat} {vss : List (List Ty)} {out : List HStmt}
      (hvs : enumVariants cx.structs E = some vss) (hV : V < vss.length) (hl : (cx.leOf E).isSome = true)
      (hd : cx.decls.lookup vO = some (.objRef (.enum E)))
      (hr : cx.ren.lookup vR = some (S11a.renId cx.ren vO))
      (hch : cx.ren.lookup vO = none ∨ vO ∈ cx.fdefs)
      (hsz : (H.sizeOf cx.structs sizeFuel (.enum E)).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.enum E) = true) :
      Win cx fresh ⟨[(vR, .objRef (.enum E))], .enumAssertVariantRef E (.var vO) V⟩ out out
  | enumProj {E : String} {o : Operand} {V k v : Nat} {F : Ty} {le : LoweredEnum} {tys : List Ty}
      {stmts rest : List HStmt} (ho : cx.opTy' o = some (.objRef (.enum E))) (hv : cx.variant E V = some (le, tys))
      (hk : tys[k]? = some F) (hw : wordsOf cx.structs' (cx.lt F) ≠ some 0)
      (hg : GenAt cx fresh v [cx.rn o] (enumProjG cx.structs' le (cx.rn o) V k) stmts)
      (hsz : (H.sizeOf cx.structs sizeFuel (.enum E)).isSome = true)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.enum E) = true) :
      Win cx fresh ⟨[(v, .objRef F)], .enumProj E o V k⟩ (stmts ++ rest) rest
  | plain {s : HStmt} {rest : List HStmt} (hn : HInst.isObj s.inst = false)
      (hinv : cx.needsCheck s = true → cx.refStmtOk s = .ok ())
      (hlive : cx.needsCheck s = false → ∀ T ∈ s.inst.tys, liveTy cx.structs cx.em cx.dead sizeFuel T = true)
      (hgep : ∀ P base i rest', s.inst = .gep (.ptr P) base (i :: rest') →
        liveTy cx.structs cx.em cx.dead sizeFuel P = true ∧ cx.pathOk sizeFuel P rest' = true) :
      Win cx fresh s (lowerStmt cx.em cx.ren s :: rest) rest

/-- The head of the output once the window of the two input statements `enum.make @E #V a₀ …; obj.store o v` has
    been matched, where `v` is read only there: the stores of the variant's fields and tag. -/
inductive WinFold (cx : Cx) (fresh : Nat → Prop) : HStmt → HStmt → List HStmt → List HStmt → Prop
  | fold {E : String} {V : Nat} {args : List AggArg} {v : Nat} {o : Operand} {le : LoweredEnum} {tys : List Ty}
      {stmts rest : List HStmt} (hn : cx.ren.lookup v = none) (hno : cx.noFold [o] = true)
      (ho : cx.opTy' o = some (.objRef (.enum E))) (hv : cx.variant E V = some (le, tys))
      (ha : cx.argsOk args tys = true)
      (hg : GenRun fresh (enumWriteG cx.structs' le (cx.rn o) V (args.map cx.rnArg)) () stmts)
      (hlv : liveTy cx.structs cx.em cx.dead sizeFuel (.enum E) = true)
      (hvt : Ty.vType cx.structs sizeFuel (.enum E) = true) :
      WinFold cx fresh ⟨[(v, .enum E)], .enumMake E V args⟩ ⟨[], .objStoreV (.enum E) o (.var v)⟩
        (stmts ++ rest) rest

theorem take_drop_eq {α : Type} {out stmts : List α} (h : out.take stmts.length = stmts) :
    out = stmts ++ out.drop stmts.length := by
  have := List.take_append_drop stmts.length out
  rw [h] at this
  exact this.symm

theorem gen_spec {α : Type} {g : GM α} {out : List HStmt} {a : α} {stmts rest : List HStmt} {zs : List Nat}
    (h : Cx.gen g out = .ok (a, stmts, rest, zs)) :
    GM.run g zs = .ok (a, stmts, []) ∧ zs.Nodup ∧ out = stmts ++ rest := by
  unfold Cx.gen at h
  simp only [] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i hr
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨ha, hs, hrest, hz⟩ := h
        subst ha hs hrest hz
        obtain ⟨⟨hl, hout⟩, hnd⟩ := hc
        rw [hl] at hr
        exact ⟨hr, hnd, take_drop_eq hout⟩
      · simp at h

theorem freshWin_spec {cx : Cx} {fresh : Nat → Prop} {v : Nat} {ops : List Operand} {g : GM Operand}
    {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (h : cx.freshWin v ops g out = .ok (rest, ks)) :
    ks = [v] ∧ ∃ stmts, out = stmts ++ rest ∧ GenAt cx fresh v ops g stmts := by
  unfold Cx.freshWin at h
  split at h
  · simp at h
  · rename_i o stmts rest' zs hg
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true, List.mem_filter,
        bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hrun, hnd, hout⟩ := gen_spec hg
      obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := hc
      exact ⟨rfl, stmts, hout, _, _, hrun, hnd,
        fun y hy hne => hf y (Cx.fresh_iff.mp (hD y ⟨hy, by simpa using hne⟩)), hB, hC, hA, fun o ho => by
          simpa using hE o ho⟩
    · simp at h
  · simp at h

/-! ## The windows of the object instructions -/

theorem pteeOk_split {cx : Cx} {P : Ty} (h : cx.pteeOk P = true) :
    (H.sizeOf cx.structs sizeFuel P).isSome = true ∧ liveTy cx.structs cx.em cx.dead sizeFuel P = true := by
  simpa only [Cx.pteeOk, Bool.and_eq_true] using h

theorem win_alloc_spec {cx : Cx} {fresh : Nat → Prop} {T : Ty} {dsts : List (Nat × Ty)} {out rest : List HStmt}
    {ks : List Nat} (h : cx.winCore ⟨dsts, .objAlloc T⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objAlloc T⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | objRef T₀ =>
      simp only [Cx.winCore] at h
      rcases out with _ | ⟨s', rest'⟩
      · simp at h
      · simp only [] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          split at h
          · rename_i hsz
            simp only [Bool.and_eq_true] at hsz
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Win.alloc hsz.1 hsz.2
          · simp at h
        · split at h <;> simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_proj_spec {cx : Cx} {fresh : Nat → Prop} {baseTy : Ty} {base : Operand} {idxs : List Operand}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat} (hpt : cx.pteeOk baseTy = true)
    (h : cx.winCore ⟨dsts, .objProj baseTy base idxs⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objProj baseTy base idxs⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | objRef R =>
      simp only [Cx.winCore] at h
      rcases out with _ | ⟨s', rest'⟩
      · simp at h
      · simp only [] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨hb, hi⟩, hm⟩, hp⟩, rfl⟩ := hc
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Win.proj hb hi hm hp (pteeOk_split hpt).1 (pteeOk_split hpt).2
        · simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_index_spec {cx : Cx} {fresh : Nat → Prop} {baseTy : Ty} {base idx : Operand}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (hpt : cx.pteeOk baseTy = true) (h : cx.winCore ⟨dsts, .objIndex baseTy base idx⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objIndex baseTy base idx⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | objRef E =>
      simp only [Cx.winCore] at h
      cases baseTy with
      | array e len =>
        rcases hidx : cx.opTy' idx with _ | ity
        · rw [hidx] at h; simp at h
        · cases ity with
          | int w =>
            rw [hidx] at h
            rcases out with _ | ⟨s₁, rest₁⟩
            · simp at h
            · simp only [] at h
              by_cases hb : (cx.opTy' base == some (.objRef (.array e len))) = true
              · simp only [hb, if_true] at h
                simp only [beq_iff_eq] at hb
                by_cases hw : (w == 256) = true
                · simp only [hw, if_true] at h
                  split at h
                  · rename_i hc
                    simp only [decide_eq_true_eq] at hc
                    subst hc
                    simp only [Except.ok.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, -⟩ := h
                    simp only [beq_iff_eq] at hw
                    subst hw
                    exact Win.index hb hidx (pteeOk_split hpt).1 (pteeOk_split hpt).2
                  · simp at h
                · have hw' : (w == 256) = false := by simpa using hw
                  simp only [hw', Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hlt : (w < 256 && cx.idxOk idx w) = true
                  · simp only [hlt, ↓reduceIte] at h
                    have hlt' := hlt
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt'
                    split at h
                    · rename_i r z s₂ rest₂ hrest
                      split at h
                      · rename_i hc
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                        obtain ⟨h1, h2⟩ := hc
                        split at h
                        · rename_i h3
                          simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, -⟩ := h
                          subst h1 h2
                          exact Win.indexNarrow hb hidx hlt'.1 hlt'.2 (hf z (Cx.fresh_iff.mp h3)) (pteeOk_split hpt).1
                            (pteeOk_split hpt).2
                        · simp at h
                      · simp at h
                    · simp at h
                  · simp [hlt] at h
              · simp only [hb] at h
                simp at h
          | _ => rw [hidx] at h; simp at h
      | _ => simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_load_spec {cx : Cx} {fresh : Nat → Prop} {ty : Ty} {obj : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (h : cx.winCore ⟨dsts, .objLoad ty obj⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objLoad ty obj⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty₀⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · simp only [Cx.winCore] at h
    rcases out with _ | ⟨s', rest'⟩
    · simp at h
    · simp only [] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨⟨rfl, ho⟩, hr⟩, hvt⟩, hsz⟩, rfl⟩ := hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact Win.load ho hr hvt hsz
      · simp at h
  · simp [Cx.winCore] at h

theorem win_store_spec {cx : Cx} {fresh : Nat → Prop} {ty : Ty} {obj val : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (h : cx.winCore ⟨dsts, .objStore ty obj val⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objStore ty obj val⟩ out rest := by
  rcases dsts with _ | ⟨d1, ds⟩
  · simp only [Cx.winCore] at h
    rcases out with _ | ⟨s', rest'⟩
    · simp at h
    · simp only [] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨ho, hv⟩, hr⟩, hsz⟩, rfl⟩ := hc
        split at h
        · rename_i hh
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Win.store ho hv hr hsz hh
        · simp at h
      · simp at h
  · simp [Cx.winCore] at h

theorem win_storeV_spec {cx : Cx} {fresh : Nat → Prop} {ty : Ty} {obj val : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (h : cx.winCore ⟨dsts, .objStoreV ty obj val⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objStoreV ty obj val⟩ out rest := by
  rcases dsts with _ | ⟨d1, ds⟩
  · simp only [Cx.winCore] at h
    rcases out with _ | ⟨s', rest'⟩
    · simp at h
    · simp only [] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨⟨ho, hv⟩, hr⟩, hvt⟩, hsz⟩, rfl⟩ := hc
        split at h
        · simp at h
        · rename_i hh
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Win.storeV ho hv hr hvt hsz (by simpa using hh)
      · simp at h
  · simp [Cx.winCore] at h

theorem win_materialize_spec {cx : Cx} {fresh : Nat → Prop} {ty : Ty} {o : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (h : cx.winCore ⟨dsts, .objMaterializeStack ty o⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .objMaterializeStack ty o⟩ out rest := by
  cases o with
  | var vO =>
    rcases dsts with _ | ⟨⟨vR, ty₁⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.winCore] at h
    · cases ty₁ with
      | ptr ty₀ =>
        simp only [Cx.winCore] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none,
            List.contains_iff_mem] at hc
          obtain ⟨⟨⟨⟨rfl, hd⟩, hc'⟩, hr⟩, hch⟩ := hc
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Win.materialize hd hc' hr hch
        · simp at h
      | _ => simp [Cx.winCore] at h
    · simp [Cx.winCore] at h
  | imm _ _ => simp [Cx.winCore] at h

/-! ## The windows of the enum instructions -/

theorem win_enumMake_spec {cx : Cx} {fresh : Nat → Prop} {E : String} {V : Nat} {args : List AggArg}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (h : cx.winCore ⟨dsts, .enumMake E V args⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumMake E V args⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | enum E₀ =>
      simp only [Cx.winCore] at h
      split at h
      · rename_i hE
        simp only [beq_iff_eq] at hE
        subst hE
        unfold Cx.winMake at h
        split at h
        · simp at h
        · rename_i le tys hv
          split at h
          · rename_i ha
            obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
            subst hout
            exact Win.enumMake hv ha hg
          · simp at h
      · simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_enumTag_spec {cx : Cx} {fresh : Nat → Prop} {a : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (h : cx.winCore ⟨dsts, .enumTag a⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumTag a⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | int W =>
      simp only [Cx.winCore] at h
      split at h
      · rename_i E ha
        split at h
        · rename_i le hl
          obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
          subst hout
          exact Win.enumTag ha hl hg
        · simp at h
      · simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_enumIsVariant_spec {cx : Cx} {fresh : Nat → Prop} {a : Operand} {V : Nat} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (h : cx.winCore ⟨dsts, .enumIsVariant a V⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumIsVariant a V⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | int W =>
      by_cases hW : W = 1
      · subst hW
        simp only [Cx.winCore] at h
        split at h
        · rename_i E ha
          split at h
          · rename_i vss le hvs hl
            split at h
            · rename_i hV
              obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
              subst hout
              exact Win.enumIsVariant ha hvs hV hl hg
            · simp at h
          · simp at h
        · simp at h
      · simp [Cx.winCore, hW] at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_enumAssertVariant_spec {cx : Cx} {fresh : Nat → Prop} {a : Operand} {V : Nat}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat}
    (h : cx.winCore ⟨dsts, .enumAssertVariant a V⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumAssertVariant a V⟩ out rest := by
  rcases dsts with _ | ⟨d1, ds⟩
  · simp only [Cx.winCore] at h
    split at h
    · rename_i E ha
      split at h
      · rename_i vss le hvs hl
        split at h
        · rename_i hV
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Win.enumAssertVariant ha hvs hV (by simp [hl])
        · simp at h
      · simp at h
    · simp at h
  · simp [Cx.winCore] at h

theorem win_enumExtract_spec {cx : Cx} {fresh : Nat → Prop} {a : Operand} {V k : Nat} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (h : cx.winCore ⟨dsts, .enumExtract a V k⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumExtract a V k⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, F⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · simp only [Cx.winCore] at h
    split at h
    · rename_i E ha
      split at h
      · rename_i le tys hv
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨hk, hw⟩ := hc
          obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
          subst hout
          exact Win.enumExtract ha hv hk hw hg
        · simp at h
      · simp at h
    · simp at h
  · simp [Cx.winCore] at h

theorem win_enumGetTag_spec {cx : Cx} {fresh : Nat → Prop} {E : String} {o : Operand} {dsts : List (Nat × Ty)}
    {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y) (hpt : cx.pteeOk (.enum E) = true)
    (h : cx.winCore ⟨dsts, .enumGetTag E o⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumGetTag E o⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | int W =>
      simp only [Cx.winCore] at h
      split at h
      · rename_i le hl
        split at h
        · rename_i ho
          simp only [beq_iff_eq] at ho
          obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
          subst hout
          exact Win.enumGetTag hl ho hg (pteeOk_split hpt).1 (pteeOk_split hpt).2
        · simp at h
      · simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem win_enumAssertVariantRef_spec {cx : Cx} {fresh : Nat → Prop} {E : String} {o : Operand} {V : Nat}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat} (hpt : cx.pteeOk (.enum E) = true)
    (h : cx.winCore ⟨dsts, .enumAssertVariantRef E o V⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumAssertVariantRef E o V⟩ out rest := by
  cases o with
  | var vO =>
    rcases dsts with _ | ⟨⟨vR, ty⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.winCore] at h
    · cases ty with
      | objRef T =>
        cases T with
        | enum E₀ =>
          simp only [Cx.winCore] at h
          split at h
          · rename_i vss hvs
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
                Option.isNone_iff_eq_none, List.contains_iff_mem] at hc
              obtain ⟨⟨⟨⟨⟨rfl, hV⟩, hl⟩, hd⟩, hr⟩, hch⟩ := hc
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact Win.enumAssertVariantRef hvs hV hl hd hr hch (pteeOk_split hpt).1 (pteeOk_split hpt).2
            · simp at h
          · simp at h
        | _ => simp [Cx.winCore] at h
      | _ => simp [Cx.winCore] at h
    · simp [Cx.winCore] at h
  | imm _ _ => simp [Cx.winCore] at h

theorem win_enumProj_spec {cx : Cx} {fresh : Nat → Prop} {E : String} {o : Operand} {V k : Nat}
    {dsts : List (Nat × Ty)} {out rest : List HStmt} {ks : List Nat} (hf : ∀ y, cx.FreshP y → fresh y)
    (hpt : cx.pteeOk (.enum E) = true) (h : cx.winCore ⟨dsts, .enumProj E o V k⟩ out = .ok (rest, ks)) :
    Win cx fresh ⟨dsts, .enumProj E o V k⟩ out rest := by
  rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
  · simp [Cx.winCore] at h
  · cases ty with
    | objRef F =>
      simp only [Cx.winCore] at h
      split at h
      · rename_i E₀ le tys ho hv
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨rfl, hk⟩, hw⟩ := hc
          obtain ⟨-, stmts, hout, hg⟩ := freshWin_spec hf h
          subst hout
          exact Win.enumProj ho hv hk hw hg (pteeOk_split hpt).1 (pteeOk_split hpt).2
        · simp at h
      · simp at h
    | _ => simp [Cx.winCore] at h
  · simp [Cx.winCore] at h

theorem pteeInst_of {cx : Cx} {i : HInst} {P : Ty} (hpi : cx.pteeInst i = true) (hP : i.pointee = some P) :
    cx.pteeOk P = true := by
  simpa [Cx.pteeInst, hP] using hpi

theorem keptOk_spec {cx : Cx} {s : HStmt} (h : cx.keptOk s = true) :
    (cx.needsCheck s = false → ∀ T ∈ s.inst.tys, liveTy cx.structs cx.em cx.dead sizeFuel T = true) ∧
      ∀ P base i rest', s.inst = .gep (.ptr P) base (i :: rest') →
        liveTy cx.structs cx.em cx.dead sizeFuel P = true ∧ cx.pathOk sizeFuel P rest' = true := by
  unfold Cx.keptOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hn T hT => ?_, fun P base i rest' hg => ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1] at hn; cases hn
    · exact h1 T hT
  · rw [hg] at h2
    simpa only [Bool.and_eq_true] using h2

theorem win_spec {cx : Cx} {fresh : Nat → Prop} {s : HStmt} {out rest : List HStmt} {ks : List Nat}
    (hf : ∀ y, cx.FreshP y → fresh y) (h₀ : cx.win s out = .ok (rest, ks)) : Win cx fresh s out rest := by
  have hpi : cx.pteeInst s.inst = true := by
    by_contra hc
    simp [Cx.win, hc] at h₀
  have h : cx.winCore s out = .ok (rest, ks) := by simpa [Cx.win, hpi] using h₀
  clear h₀
  obtain ⟨dsts, inst⟩ := s
  cases inst with
  | objAlloc T => exact win_alloc_spec h
  | objProj baseTy base idxs => exact win_proj_spec (pteeInst_of (P := baseTy) hpi rfl) h
  | objIndex baseTy base idx => exact win_index_spec hf (pteeInst_of (P := baseTy) hpi rfl) h
  | objLoad ty obj => exact win_load_spec h
  | objStore ty obj val => exact win_store_spec h
  | objStoreV ty obj val => exact win_storeV_spec h
  | objMaterializeStack ty o => exact win_materialize_spec h
  | enumMake E V args => exact win_enumMake_spec hf h
  | enumTag a => exact win_enumTag_spec hf h
  | enumIsVariant a V => exact win_enumIsVariant_spec hf h
  | enumAssertVariant a V => exact win_enumAssertVariant_spec h
  | enumExtract a V k => exact win_enumExtract_spec hf h
  | enumGetTag E o => exact win_enumGetTag_spec hf (pteeInst_of (P := .enum E) hpi rfl) h
  | enumAssertVariantRef E o V => exact win_enumAssertVariantRef_spec (pteeInst_of (P := .enum E) hpi rfl) h
  | enumProj E o V k => exact win_enumProj_spec hf (pteeInst_of (P := .enum E) hpi rfl) h
  | _ =>
    simp only [Cx.winCore] at h
    rcases out with _ | ⟨s', rest'⟩
    · simp at h
    · simp only [] at h
      split at h
      · rename_i hc
        simp only [decide_eq_true_eq] at hc
        subst hc
        split at h
        · rename_i hk
          obtain ⟨hlive, hgep⟩ := keptOk_spec hk
          split at h
          · rename_i hinv
            split at h
            · rename_i hok
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact Win.plain rfl (fun _ => hok) hlive hgep
            · simp at h
          · rename_i hinv
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Win.plain rfl (fun h' => absurd h' hinv) hlive hgep
        · simp at h
      · simp at h

/-! ## Bodies, terminators, blocks -/

/-- The statements of an input body against the output's, window by window. -/
inductive BodyOk (cx : Cx) (fresh : Nat → Prop) : List HStmt → List HStmt → Prop
  | nil : BodyOk cx fresh [] []
  | cons {s : HStmt} {ss out rest : List HStmt} :
      Win cx fresh s out rest → cx.noFold s.inst.ops = true → BodyOk cx fresh ss rest →
        BodyOk cx fresh (s :: ss) out
  | fold {s s₂ : HStmt} {ss out rest : List HStmt} :
      WinFold cx fresh s s₂ out rest → cx.noFold s.inst.ops = true → BodyOk cx fresh ss rest →
        BodyOk cx fresh (s :: s₂ :: ss) out

theorem winFold_spec {cx : Cx} {fresh : Nat → Prop} {s s₂ : HStmt} {out rest : List HStmt}
    (hf : ∀ y, cx.FreshP y → fresh y) (h : cx.winFold s s₂ out = .ok rest) : WinFold cx fresh s s₂ out rest := by
  obtain ⟨d1, i1⟩ := s
  obtain ⟨d2, i2⟩ := s₂
  rcases d1 with _ | ⟨⟨v, ty⟩, _ | ⟨e1, ds1⟩⟩
  · simp [Cx.winFold] at h
  · cases ty with
    | enum E₀ =>
      cases i1 with
      | enumMake E V args =>
        rcases d2 with _ | ⟨e2, ds2⟩
        · cases i2 with
          | objStoreV T o val =>
            cases val with
            | var v₂ =>
              simp only [Cx.winFold] at h
              split at h
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
                obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hn⟩, hno⟩, ho⟩ := hc
                split at h
                · simp at h
                · rename_i le tys hv
                  split at h
                  · rename_i ha
                    split at h
                    · rename_i hlvt
                      simp only [Bool.and_eq_true] at hlvt
                      split at h
                      · simp at h
                      · rename_i a stmts rest' zs hg
                        split at h
                        · rename_i hall
                          simp only [Except.ok.injEq] at h
                          subst h
                          obtain ⟨hrun, hnd, hout⟩ := gen_spec hg
                          subst hout
                          cases a
                          exact .fold hn hno ho hv ha ⟨zs, hrun, hnd,
                            fun y hy => hf y (Cx.fresh_iff.mp (List.all_eq_true.mp hall y hy))⟩ hlvt.1 hlvt.2
                        · simp at h
                    · simp at h
                  · simp at h
              · simp at h
            | imm _ _ => simp [Cx.winFold] at h
          | _ => simp [Cx.winFold] at h
        · simp [Cx.winFold] at h
      | _ => simp [Cx.winFold] at h
    | _ => simp [Cx.winFold] at h
  · simp [Cx.winFold] at h

theorem body_spec {cx : Cx} {fresh : Nat → Prop} (hf : ∀ y, cx.FreshP y → fresh y) :
    ∀ {ss out : List HStmt} {ks : List Nat}, cx.body ss out = .ok ks → BodyOk cx fresh ss out
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [Cx.body] at h
  | [s], out, ks, h => by
    simp only [Cx.body] at h
    by_cases hnf : cx.noFold s.inst.ops = true
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnf] at h
      rcases hw : cx.win s out with e | ⟨rest, k⟩
      · rw [hw] at h; simp at h
      · rw [hw] at h
        simp only [] at h
        rcases hb : cx.body [] rest with e | k'
        · rw [hb] at h; simp at h
        · exact .cons (win_spec hf hw) hnf (body_spec hf hb)
    · simp only [Bool.not_eq_true] at hnf
      simp [hnf] at h
  | s :: s₂ :: ss, out, ks, h => by
    simp only [Cx.body] at h
    by_cases hnf : cx.noFold s.inst.ops = true
    · simp only [hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfold : cx.isFold s s₂ = true
      · simp only [hfold, ↓reduceIte] at h
        rcases hw : cx.winFold s s₂ out with e | rest
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [] at h
          exact .fold (winFold_spec hf hw) hnf (body_spec hf h)
      · have hfold' : cx.isFold s s₂ = false := by simpa using hfold
        simp only [hfold', Bool.false_eq_true, ↓reduceIte] at h
        rcases hw : cx.win s out with e | ⟨rest, k⟩
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [] at h
          rcases hb : cx.body (s₂ :: ss) rest with e | k'
          · rw [hb] at h; simp at h
          · exact .cons (win_spec hf hw) hnf (body_spec hf hb)
    · simp only [Bool.not_eq_true] at hnf
      simp [hnf] at h

/-- The terminator of the output against the input's: renamed, or a default-less `br_table` of an integer scrutinee
    and integer keys of one width that the pass turned into a `jump` (one arm) or gave its last arm as default. -/
inductive TermWin (cx : Cx) : HTerm → HTerm → Prop
  | same {t : HTerm} : TermWin cx t (t.mapOps (renOp (S11a.renId cx.ren)))
  | jump {s k : Operand} {b W : Nat} (hs : cx.opTy' s = some (.int W)) (hW : widths.contains W = true)
      (hk : cx.opTy' k = some (.int W)) :
      TermWin cx (.base (.brTable s none [(k, b)])) (.base (.jump b))
  | promote {s kl : Operand} {bl W : Nat} {init : List (Operand × Nat)} (hne : init ≠ [])
      (hs : cx.opTy' s = some (.int W)) (hW : widths.contains W = true) (hkl : cx.opTy' kl = some (.int W))
      (hinit : ∀ p ∈ init, cx.opTy' p.1 = some (.int W)) :
      TermWin cx (.base (.brTable s none (init ++ [(kl, bl)])))
        (.base (.brTable (cx.rn s) (some bl) (init.map fun (k, b) => (cx.rn k, b))))

theorem termMatch_spec {cx : Cx} {t t' : HTerm} (h : cx.termMatch t t' = true) : TermWin cx t t' := by
  unfold Cx.termMatch at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · subst h; exact .same
  · split at h
    · rename_i s k b b'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · rename_i W hs
        simp only [Cx.intOp, Bool.and_eq_true, beq_iff_eq] at h
        exact .jump hs h.1.2 h.2.1
      · simp at h
    · rename_i s cases s' bl cases'
      rcases hl : cases.getLast? with _ | ⟨kl, bl'⟩
      · simp [hl] at h
      · simp only [hl] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨hne, hbl⟩, hs'⟩, hcs⟩, hm⟩ := h
        split at hm
        · rename_i W hs
          simp only [Cx.intOp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
          have hc : cases = cases.dropLast ++ [(kl, bl')] := (List.dropLast_append_getLast? (kl, bl') (Option.mem_def.mpr hl)).symm
          generalize cases.dropLast = init at hc hne hs' hcs hm
          subst hc hbl hs' hcs
          refine .promote (fun h0 => ?_) hs hm.1.1.2 hm.1.2.1 (fun p hp => ?_)
          · simp [h0] at hne
          · obtain ⟨k, b⟩ := p
            have := hm.2 (k, b) hp
            simp only [Cx.intOp, Bool.and_eq_true, beq_iff_eq] at this
            exact this.1
        · simp at hm
    · simp at h

/-- A block of the input against the output's: what `Cx.block` checks. -/
structure BlockOk (cx : Cx) (fresh : Nat → Prop) (b b' : HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = b.phis.map (lowerPhi cx.em cx.ren)
  phiRef : ∀ φ ∈ b.phis, cx.refTy φ.ty = true → ∀ q ∈ φ.incoming, cx.opTy' q.1 = some φ.ty
  phiPlain : ∀ φ ∈ b.phis, cx.refTy φ.ty = false → ∀ q ∈ φ.incoming, cx.refOp q.1 = false
  phiNoFold : ∀ φ ∈ b.phis, cx.noFold (φ.incoming.map (·.1)) = true
  termNoFold : cx.noFold b.term.ops = true
  term : TermWin cx b.term b'.term
  termPlain : (∀ ops, b.term ≠ .base (.ret ops)) → b.term.ops.any cx.refOp = false
  retLen : ∀ ops, b.term = .base (.ret ops) → ops.length = cx.rets.length
  retTy : ∀ ops, b.term = .base (.ret ops) →
    ((∀ o ∈ ops, cx.refOp o = false) ∧ ∀ r ∈ cx.rets, cx.refTy r = false) ∨
      ∀ p ∈ ops.zip cx.rets, cx.opTy' p.1 = some p.2
  body : BodyOk cx fresh b.body b'.body

theorem termOk_spec {cx : Cx} {t : HTerm} (h : cx.termOk t = true) :
    (∀ ops, t ≠ .base (.ret ops)) → t.ops.any cx.refOp = false := by
  intro hne
  cases t with
  | base t' =>
    cases t' with
    | ret os => exact absurd rfl (hne os)
    | _ => simpa [Cx.termOk, HTerm.ops] using h
  | _ => simpa [Cx.termOk, HTerm.ops] using h

theorem termOk_ret {cx : Cx} {ops : List Operand} (h : cx.termOk (.base (.ret ops)) = true) :
    ops.length = cx.rets.length ∧
      (((∀ o ∈ ops, cx.refOp o = false) ∧ ∀ r ∈ cx.rets, cx.refTy r = false) ∨
        ∀ p ∈ ops.zip cx.rets, cx.opTy' p.1 = some p.2) := by
  simp only [Cx.termOk, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  by_cases hc : (ops.any cx.refOp || cx.rets.any cx.refTy) = true
  · right
    have := h.2
    simp only [hc, if_true, List.all_eq_true, beq_iff_eq] at this
    exact this
  · left
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at hc
    exact ⟨fun o ho => by simpa using hc.1 o ho, fun r hr => by simpa using hc.2 r hr⟩

theorem block_spec {cx : Cx} {fresh : Nat → Prop} {b b' : HBlock} {ks : List Nat}
    (hf : ∀ y, cx.FreshP y → fresh y) (h : cx.block b b' = .ok ks) : BlockOk cx fresh b b' := by
  unfold Cx.block at h
  by_cases h1 : (b.id != b'.id) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (b'.phis != b.phis.map (lowerPhi cx.em cx.ren)) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (b.phis.all fun φ =>
      if cx.refTy φ.ty then φ.incoming.all fun q => cx.opTy' q.1 == some φ.ty
      else φ.incoming.all fun q => !cx.refOp q.1) = true
  swap
  · simp [h3] at h
  simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3b : (!(b.phis.all fun φ => cx.noFold (φ.incoming.map (·.1))) || !cx.noFold b.term.ops) = true
  · simp [h3b] at h
  simp only [h3b, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (!cx.termMatch b.term b'.term) = true
  · simp [h4] at h
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (!cx.termOk b.term) = true
  · simp [h5] at h
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  have hok : cx.termOk b.term = true := by simpa using h5
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at h3b
  refine ⟨(by simpa using h1 : b.id = b'.id).symm, by simpa using h2, ?_, ?_,
    fun φ hφ => List.all_eq_true.mp h3b.1 φ hφ, h3b.2, termMatch_spec (by simpa using h4), termOk_spec hok, fun ops hT => ?_, fun ops hT => ?_, body_spec hf h⟩
  · intro φ hφ hr q hq
    have := List.all_eq_true.mp h3 φ hφ
    simp only [hr, if_true, List.all_eq_true, beq_iff_eq] at this
    exact this q hq
  · intro φ hφ hr q hq
    have := List.all_eq_true.mp h3 φ hφ
    simp only [hr, Bool.false_eq_true, if_false, List.all_eq_true, Bool.not_eq_true'] at this
    exact this q hq
  · rw [hT] at hok; exact (termOk_ret hok).1
  · rw [hT] at hok; exact (termOk_ret hok).2

theorem blocks_spec {cx : Cx} {fresh : Nat → Prop} (hf : ∀ y, cx.FreshP y → fresh y) :
    ∀ {bs bs' : List HBlock} {ks : List Nat}, cx.blocks bs bs' = .ok ks → List.Forall₂ (BlockOk cx fresh) bs bs'
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [Cx.blocks] at h
  | _ :: _, [], _, h => by simp [Cx.blocks] at h
  | b :: bs, b' :: bs', ks, h => by
    simp only [Cx.blocks] at h
    rcases hb : cx.block b b' with e | k₁
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [] at h
      rcases hr : cx.blocks bs bs' with e | k₂
      · rw [hr] at h; simp at h
      · exact .cons (block_spec hf hb) (blocks_spec hf hr)

/-- What `whyFn` accepting `(f, f')` says. -/
structure Good (tb : Tab) (f f' : HFunc) : Prop where
  params : f'.params = f.params.map (lowerDst tb.em)
  rets : f'.rets = f.rets.map (lowerTyE tb.em)
  tier : ∀ T ∈ f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2), tierTy tb.structs tb.em tb.dead T = true
  dead : usesDead tb f = false
  imm : immOk f = true
  hP : hPre f = true
  blocks : List.Forall₂ (BlockOk (mkCx tb f f') (mkCx tb f f').FreshP) f.blocks f'.blocks
  renNodup : (((mkCx tb f f').ren).map (·.1)).Nodup
  renTargets : ∀ p ∈ (mkCx tb f f').ren, (mkCx tb f f').ren.lookup p.2 = none
  /-- The walk consumed exactly the keys of `ren`, in order. -/
  walk : ∃ ks, (mkCx tb f f').blocks f.blocks f'.blocks = .ok ks ∧ ((mkCx tb f f').ren).map (·.1) = ks
  /-- The targets of the entries whose key is the result of a window that ends in a value of the output's are
      distinct. -/
  results : ((((mkCx tb f f').ren).filter fun p => (mkCx tb f f').fdefs.contains p.1).map (·.2)).Nodup

theorem whyFn_good {tb : Tab} {f f' : HFunc} (h : whyFn tb f f' = .ok ()) : Good tb f f' := by
  unfold whyFn at h
  by_cases h1 : (f'.name != f.name) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (f'.params != f.params.map (lowerDst tb.em)) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (f'.rets != f.rets.map (lowerTyE tb.em)) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  rename_i h4
  have h4' : (f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2)).all (tierTy tb.structs tb.em tb.dead) = true := by
    simpa using h4
  split at h
  · simp at h
  rename_i h5
  split at h
  · simp at h
  rename_i h6
  rcases hb : (mkCx tb f f').blocks f.blocks f'.blocks with e | ks
  · rw [hb] at h; simp at h
  · rw [hb] at h
    simp only [] at h
    split at h
    · simp at h
    rename_i h7
    split at h
    · simp at h
    rename_i h8
    split at h
    · simp at h
    rename_i h9
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at h7 h8
    refine ⟨by simpa using h2, by simpa using h3, fun T hT => List.all_eq_true.mp h4' T hT, by simpa using h5,
      by simpa using h6, by simpa using h9, blocks_spec (fun y hy => hy) hb, by simpa using h7.1.2, fun p hp => ?_,
      ⟨ks, hb, h7.1.1⟩, by simpa using h8⟩
    simpa using List.all_eq_true.mp h7.2 p hp

theorem block_of_mem {f : HFunc} (hP : hPre f = true) {blk : HBlock} (h : blk ∈ f.blocks) :
    f.block? blk.id = some blk := by
  have hnd : (f.blocks.map (·.id)).Nodup := by
    have := hPre_ids hP
    simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this
  exact MemLeg.find?_of_nodup_mem (fun b : HBlock => b.id) hnd h

theorem whyHead_spec {S S' : HSection} {r : EnumMap × List String × List LoweredEnum}
    (h : whyHead S S' = .ok r) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.fixedLimit = S.module.fixedLimit ∧
      S'.module.globals = S.module.globals ∧ tableOk S.module.structs S'.module.structs = .ok r ∧
      S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) ∧
      (S.module.funcs.map (·.name)).Nodup ∧ (∀ f ∈ S.module.funcs, f.name = S.entry → f.params = []) := by
  unfold whyHead at h
  simp only [nodupN_eq] at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  simp_all

theorem whySec_spec {S S' : HSection} (h : whySec S S' = none) :
    ∃ r, whyHead S S' = .ok r ∧ (Tab.ofHead S S' r).Ok ∧
      ∀ p ∈ S.module.funcs.zip S'.module.funcs, whyFn (Tab.ofHead S S' r) p.1 p.2 = .ok () := by
  unfold whySec at h
  rcases hh : whyHead S S' with e | r
  · rw [hh] at h; simp at h
  · rw [hh] at h
    refine ⟨r, rfl, (whyHead_spec hh).2.2.2.2.1, fun p hp => ?_⟩
    have := List.findSome?_eq_none_iff.mp h p hp
    obtain ⟨f, f'⟩ := p
    rcases hw : whyFn (Tab.ofHead S S' r) f f' with e | u
    · simp only [hw] at this; simp at this
    · cases u; rfl

end Fe.Sonatina.Stage3.Place.ObjLower
