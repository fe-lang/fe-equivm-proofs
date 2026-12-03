import Fe.Sonatina.Stage3.Steps.ObjLower
import Fe.Sonatina.Cfg.ObjErase
import Fe.Sonatina.Stage3.Steps.MemLegInv

/-!
# What the object lowering check says (`s3/s4d`)

`whyFn` is a function that compares the two functions and returns an error or the counts it consumed.
The simulation needs the comparison as facts: `Win` is what is known of the output once the window
of one input statement has been matched (`win_spec`), `BodyOk` of a body, `BlockOk` of a block, and
`Good` of the whole function (`whyFn_good`).  The input has been checked to be in strict SSA form
(`hPre`), and `inferRen`'s aliases are the deleted `obj.materialize.stack`s.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The statement is an object instruction (`enum.get_tag` and `enum.assert_variant_ref` read an object's
    tag as `obj.load` reads its cells: the tier has no window for them yet). -/
def HInst.isObj : HInst → Bool
  | .objAlloc _ | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objMaterializeStack ..
  | .enumGetTag .. | .enumAssertVariantRef .. | .objStoreV .. => true
  | _ => false

/-- The head of the output once the window of the input statement `s` has been matched: `rest` is what
    follows it.  `fresh` says which ids are new (the `zext` results). -/
inductive Win (cx : Cx) (fresh : Nat → Prop) : HStmt → List HStmt → List HStmt → Prop
  | alloc {T : Ty} {v : Nat} {rest : List HStmt} :
      Win cx fresh ⟨[(v, .objRef T)], .objAlloc T⟩
        (⟨[(v, .ptr (lowerTy T))], .base (.alloca (lowerTy T))⟩ :: rest) rest
  | proj {baseTy R : Ty} {base : Operand} {idxs : List Operand} {v : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef baseTy)) (hi : idxs.any cx.refOp = false)
      (hm : mentionsRef baseTy = false) :
      Win cx fresh ⟨[(v, .objRef R)], .objProj baseTy base idxs⟩
        (⟨[(v, .ptr (lowerTy R))], .gep (.ptr (lowerTy baseTy)) (cx.rn base)
          (.imm 64 0 :: idxs.map cx.rn)⟩ :: rest) rest
  | index {e E : Ty} {len : Nat} {base idx : Operand} {v : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef (.array e len))) (hw : cx.opTy' idx = some (.int 256)) :
      Win cx fresh ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
        (⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy (.array e len))) (cx.rn base)
          [.imm 64 0, cx.rn idx]⟩ :: rest) rest
  | indexNarrow {e E : Ty} {len w : Nat} {base idx : Operand} {v z : Nat} {rest : List HStmt}
      (hb : cx.opTy' base = some (.objRef (.array e len))) (hw : cx.opTy' idx = some (.int w))
      (hw256 : w < 256) (hi : cx.idxOk idx w = true) (hz : fresh z) :
      Win cx fresh ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
        (⟨[(z, .int 256)], .base (.cast .zext (cx.rn idx) (.int 256))⟩ ::
          ⟨[(v, .ptr (lowerTy E))], .gep (.ptr (lowerTy (.array e len))) (cx.rn base)
            [.imm 64 0, .var z]⟩ :: rest) rest
  | load {ty : Ty} {obj : Operand} {v : Nat} {rest : List HStmt}
      (ho : cx.opTy' obj = some (.objRef ty)) (hc : cx.refTy ty = false) (hs : cx.sizePos ty = true) :
      Win cx fresh ⟨[(v, ty)], .objLoad ty obj⟩ (⟨[(v, ty)], .base (.mload (cx.rn obj) ty)⟩ :: rest) rest
  | store {ty : Ty} {obj val : Operand} {rest : List HStmt}
      (ho : cx.opTy' obj = some (.objRef ty)) (hv : cx.opTy' val = some ty) (hc : cx.refTy ty = false)
      (hs : cx.sizePos ty = true) :
      Win cx fresh ⟨[], .objStore ty obj val⟩
        (⟨[], .base (.mstore (cx.rn obj) (cx.rn val) ty)⟩ :: rest) rest
  | materialize {ty : Ty} {vO vR : Nat} {out : List HStmt}
      (hd : cx.decls.lookup vO = some (.objRef ty)) (hc : cx.refTy ty = false)
      (hr : cx.ren.lookup vR = some vO) :
      Win cx fresh ⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩ out out
  | plain {s : HStmt} {rest : List HStmt} (hn : HInst.isObj s.inst = false)
      (hinv : cx.needsCheck s = true → cx.refStmtOk s = .ok ()) :
      Win cx fresh s (lowerStmt cx.ren s :: rest) rest

theorem win_spec {cx : Cx} {fresh : Nat → Prop} {s : HStmt} {out rest : List HStmt} {a : Nat}
    {zl : List Nat} (hf : ∀ z ∈ zl, fresh z) (h : cx.win s out = .ok (rest, a, zl)) :
    Win cx fresh s out rest := by
  obtain ⟨dsts, inst⟩ := s
  cases inst with
  | objAlloc T =>
    rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.win] at h
    · cases ty with
      | objRef T₀ =>
        simp only [Cx.win] at h
        rcases out with _ | ⟨s', rest'⟩
        · simp at h
        · simp only [] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact Win.alloc
          · split at h <;> simp at h
      | _ => simp [Cx.win] at h
    · simp [Cx.win] at h
  | objProj baseTy base idxs =>
    rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.win] at h
    · cases ty with
      | objRef R =>
        simp only [Cx.win] at h
        rcases out with _ | ⟨s', rest'⟩
        · simp at h
        · simp only [] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
            obtain ⟨⟨⟨hb, hi⟩, hm⟩, rfl⟩ := hc
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact Win.proj hb hi hm
          · simp at h
      | _ => simp [Cx.win] at h
    · simp [Cx.win] at h
  | objIndex baseTy base idx =>
    rcases dsts with _ | ⟨⟨v, ty⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.win] at h
    · cases ty with
      | objRef E =>
        simp only [Cx.win] at h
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
                      obtain ⟨rfl, -, -⟩ := h
                      simp only [beq_iff_eq] at hw
                      subst hw
                      exact Win.index hb hidx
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
                          simp only [Except.ok.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, -, rfl⟩ := h
                          subst h1 h2
                          exact Win.indexNarrow hb hidx hlt'.1 hlt'.2 (hf z (by simp))
                        · simp at h
                      · simp at h
                    · simp [hlt] at h
                · simp only [hb] at h
                  simp at h
            | _ => rw [hidx] at h; simp at h
        | _ => simp at h
      | _ => simp [Cx.win] at h
    · simp [Cx.win] at h
  | objLoad ty obj =>
    rcases dsts with _ | ⟨⟨v, ty₀⟩, _ | ⟨d2, ds⟩⟩
    · simp [Cx.win] at h
    · simp only [Cx.win] at h
      rcases out with _ | ⟨s', rest'⟩
      · simp at h
      · simp only [] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨rfl, ho⟩, hr⟩, hsz⟩, rfl⟩ := hc
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact Win.load ho hr hsz
        · simp at h
    · simp [Cx.win] at h
  | objStore ty obj val =>
    rcases dsts with _ | ⟨d1, ds⟩
    · simp only [Cx.win] at h
      rcases out with _ | ⟨s', rest'⟩
      · simp at h
      · simp only [] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨⟨⟨ho, hv⟩, hr⟩, hsz⟩, rfl⟩ := hc
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact Win.store ho hv hr hsz
        · simp at h
    · simp [Cx.win] at h
  | objMaterializeStack ty o =>
    cases o with
    | var vO =>
      rcases dsts with _ | ⟨⟨vR, ty₁⟩, _ | ⟨d2, ds⟩⟩
      · simp [Cx.win] at h
      · cases ty₁ with
        | ptr ty₀ =>
          simp only [Cx.win] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            obtain ⟨⟨⟨rfl, hd⟩, hr⟩, hl⟩ := hc
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact Win.materialize hd hr hl
          · simp at h
        | _ => simp [Cx.win] at h
      · simp [Cx.win] at h
    | imm _ _ => simp [Cx.win] at h
  | enumGetTag n o => simp [Cx.win] at h
  | enumAssertVariantRef n o v => simp [Cx.win] at h
  | objStoreV t o v => simp [Cx.win] at h
  | _ =>
    simp only [Cx.win] at h
    rcases out with _ | ⟨s', rest'⟩
    · simp at h
    · simp only [] at h
      split at h
      · rename_i hc
        simp only [decide_eq_true_eq] at hc
        subst hc
        split at h
        · rename_i hinv
          split at h
          · rename_i hok
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            exact Win.plain rfl (fun _ => hok)
          · simp at h
        · rename_i hinv
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact Win.plain rfl (fun h' => absurd h' hinv)
      · simp at h

/-- The statements of an input body against the output's, window by window. -/
inductive BodyOk (cx : Cx) (fresh : Nat → Prop) : List HStmt → List HStmt → Prop
  | nil : BodyOk cx fresh [] []
  | cons {s : HStmt} {ss out rest : List HStmt} :
      Win cx fresh s out rest → BodyOk cx fresh ss rest → BodyOk cx fresh (s :: ss) out

theorem body_spec {cx : Cx} {fresh : Nat → Prop} :
    ∀ {ss out : List HStmt} {a : Nat} {zl : List Nat}, (∀ z ∈ zl, fresh z) →
      cx.body ss out = .ok (a, zl) → BodyOk cx fresh ss out
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h => by simp [Cx.body] at h
  | s :: ss, out, a, zl, hf, h => by
    simp only [Cx.body] at h
    rcases hw : cx.win s out with e | ⟨rest, a₁, z₁⟩
    · rw [hw] at h; simp at h
    · rw [hw] at h
      simp only [] at h
      rcases hb : cx.body ss rest with e | ⟨a₂, z₂⟩
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .cons (win_spec (fun z hz => hf z (List.mem_append_left _ hz)) hw)
          (body_spec (fun z hz => hf z (List.mem_append_right _ hz)) hb)

/-- A block of the input against the output's: what `Cx.block` checks. -/
structure BlockOk (cx : Cx) (fresh : Nat → Prop) (b b' : HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = b.phis.map (lowerPhi cx.ren)
  phiRef : ∀ φ ∈ b.phis, cx.refTy φ.ty = true → ∀ q ∈ φ.incoming, cx.opTy' q.1 = some φ.ty
  phiPlain : ∀ φ ∈ b.phis, cx.refTy φ.ty = false → ∀ q ∈ φ.incoming, cx.refOp q.1 = false
  term : b'.term = b.term.mapOps (renOp (S11a.renId cx.ren))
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

theorem block_spec {cx : Cx} {fresh : Nat → Prop} {b b' : HBlock} {a : Nat} {zl : List Nat}
    (hf : ∀ z ∈ zl, fresh z) (h : cx.block b b' = .ok (a, zl)) : BlockOk cx fresh b b' := by
  unfold Cx.block at h
  by_cases h1 : (b.id != b'.id) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (b'.phis != b.phis.map (lowerPhi cx.ren)) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (b.phis.all fun φ =>
      if cx.refTy φ.ty then φ.incoming.all fun q => cx.opTy' q.1 == some φ.ty
      else φ.incoming.all fun q => !cx.refOp q.1) = true
  swap
  · simp [h3] at h
  simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h4 : (!decide (b'.term = b.term.mapOps (renOp (S11a.renId cx.ren)))) = true
  · simp [h4] at h
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h5 : (!cx.termOk b.term) = true
  · simp [h5] at h
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
  have hok : cx.termOk b.term = true := by simpa using h5
  refine ⟨(by simpa using h1 : b.id = b'.id).symm, by simpa using h2, ?_, ?_, by simpa using h4,
    termOk_spec hok, fun ops hT => ?_, fun ops hT => ?_, body_spec hf h⟩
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

theorem blocks_spec {cx : Cx} {fresh : Nat → Prop} :
    ∀ {bs bs' : List HBlock} {a : Nat} {zl : List Nat}, (∀ z ∈ zl, fresh z) →
      cx.blocks bs bs' = .ok (a, zl) → List.Forall₂ (BlockOk cx fresh) bs bs'
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h => by simp [Cx.blocks] at h
  | _ :: _, [], _, _, _, h => by simp [Cx.blocks] at h
  | b :: bs, b' :: bs', a, zl, hf, h => by
    simp only [Cx.blocks] at h
    rcases hb : cx.block b b' with e | ⟨a₁, z₁⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [] at h
      rcases hr : cx.blocks bs bs' with e | ⟨a₂, z₂⟩
      · rw [hr] at h; simp at h
      · rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .cons (block_spec (fun z hz => hf z (List.mem_append_left _ hz)) hb)
          (blocks_spec (fun z hz => hf z (List.mem_append_right _ hz)) hr)

/-- The checker's context for the function `f`. -/
def mkCx (structs : List (String × List Ty)) (sigs : List (String × (List Ty × List Ty))) (f : HFunc) : Cx :=
  ⟨structs, sigs, f.decls, inferRen f, f.rets⟩

/-- An id the output defines that the input does not: no declaration, no alias. -/
def Fresh (f : HFunc) (z : Nat) : Prop :=
  f.decls.lookup z = none ∧ (inferRen f).lookup z = none ∧ ∀ p ∈ inferRen f, p.2 ≠ z

/-- What `whyFn` accepting `(f, f')` says. -/
structure Good (structs : List (String × List Ty)) (sigs : List (String × (List Ty × List Ty)))
    (f f' : HFunc) : Prop where
  params : f'.params = f.params.map lowerDst
  rets : f'.rets = f.rets.map lowerTy
  tier : ∀ T ∈ f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2), tierTy structs T = true
  hP : hPre f = true
  blocks : List.Forall₂ (BlockOk (mkCx structs sigs f) (Fresh f)) f.blocks f'.blocks
  renNodup : ((inferRen f).map (·.1)).Nodup
  renTargets : ∀ p ∈ inferRen f, (inferRen f).lookup p.2 = none

theorem whyFn_good {structs : List (String × List Ty)} {sigs : List (String × (List Ty × List Ty))}
    {f f' : HFunc} (h : whyFn structs sigs f f' = .ok ()) : Good structs sigs f f' := by
  unfold whyFn at h
  by_cases h1 : (f'.name != f.name) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (f'.params != f.params.map lowerDst) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (f'.rets != f.rets.map lowerTy) = true
  · simp [h3] at h
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  rename_i h4
  have h4' : (f.params.map (·.2) ++ f.rets ++ f.decls.map (·.2)).all (tierTy structs) = true := by
    simpa using h4
  rcases hb : (mkCx structs sigs f).blocks f.blocks f'.blocks with e | ⟨a, zs⟩
  · simp only [mkCx] at hb; rw [hb] at h; simp at h
  · simp only [mkCx] at hb h
    rw [hb] at h
    simp only [] at h
    split at h
    · simp at h
    rename_i h5
    split at h
    · simp at h
    rename_i h6
    split at h
    · simp at h
    rename_i h7
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at h5 h6
    have hz : ∀ z ∈ zs, Fresh f z := by
      intro z hz
      have := List.all_eq_true.mp h6.2 z hz
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true,
        bne_iff_ne, ne_eq] at this
      exact ⟨this.1.1, this.1.2, fun p hp hpz => this.2 p hp hpz⟩
    refine ⟨by simpa using h2, by simpa using h3, fun T hT => List.all_eq_true.mp h4' T hT, by simpa using h7,
      blocks_spec hz hb, by simpa using h5.1.2, fun p hp => ?_⟩
    simpa using List.all_eq_true.mp h5.2 p hp

theorem block_of_mem {f : HFunc} (hP : hPre f = true) {blk : HBlock} (h : blk ∈ f.blocks) :
    f.block? blk.id = some blk := by
  have hnd : (f.blocks.map (·.id)).Nodup := by
    have := hPre_ids hP
    simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this
  exact MemLeg.find?_of_nodup_mem (fun b : HBlock => b.id) hnd h

/-- Each alias is the result of an `obj.materialize.stack` of its operand, in a block the entry reaches. -/
theorem ren_spec {f : HFunc} (hP : hPre f = true) {vR vO : Nat} (h : (vR, vO) ∈ inferRen f) :
    ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), f.block? b = some blk ∧ (f.dom.reach.find? b).isSome = true ∧ blk.body[k]? = some s ∧
      s.dsts.map (·.1) = [vR] ∧ s.inst = .objMaterializeStack ty (.var vO) := by
  simp only [inferRen, List.mem_flatMap, List.mem_filter, List.mem_filterMap] at h
  obtain ⟨blk, ⟨hblk, hr⟩, s, hs, hm⟩ := h
  obtain ⟨dsts, inst⟩ := s
  simp only [] at hm
  rcases dsts with _ | ⟨⟨x, xt⟩, _ | ⟨d2, ds⟩⟩ <;> try (simp at hm; done)
  cases inst <;> try (simp at hm; done)
  rename_i ty o
  cases o <;> try (simp at hm; done)
  rename_i y
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
  refine ⟨blk.id, k, blk, _, ty, block_of_mem hP hblk, hr, hk, ?_, ?_⟩ <;> rfl

theorem whyHead_spec {S S' : HSection} (h : whyHead S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.structs = S.module.structs ∧
      S'.module.globals = S.module.globals ∧ lowerTable S.module.structs = S.module.structs ∧
      S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) ∧
      (S.module.funcs.map (·.name)).Nodup ∧ (∀ f ∈ S.module.funcs, f.name = S.entry → f.params = []) := by
  unfold whyHead at h
  simp only [nodupN_eq] at h
  repeat' split at h
  all_goals first | (simp at h; done) | skip
  simp_all

theorem whySec_spec {S S' : HSection} (h : whySec S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.structs = S.module.structs ∧
      S'.module.globals = S.module.globals ∧ lowerTable S.module.structs = S.module.structs ∧
      S'.module.funcs.map (·.name) = S.module.funcs.map (·.name) ∧
      (S.module.funcs.map (·.name)).Nodup ∧ (∀ f ∈ S.module.funcs, f.name = S.entry → f.params = []) ∧
      ∀ p ∈ S.module.funcs.zip S'.module.funcs, whyFn S.module.structs (sigsOf S) p.1 p.2 = .ok () := by
  unfold whySec at h
  rcases hh : whyHead S S' with _ | e
  · rw [hh] at h
    simp only [] at h
    obtain ⟨h1, h2, h3, h3', h4, h5, h6, h7⟩ := whyHead_spec hh
    refine ⟨h1, h2, h3, h3', h4, h5, h6, h7, fun p hp => ?_⟩
    have := List.findSome?_eq_none_iff.mp h p hp
    rcases hw : whyFn S.module.structs (sigsOf S) p.1 p.2 with e | u
    · rw [hw] at this; simp at this
    · cases u; rfl
  · rw [hh] at h; simp at h

end Fe.Sonatina.Stage3.Place.ObjLower
