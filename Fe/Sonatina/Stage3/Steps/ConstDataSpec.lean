import Fe.Sonatina.Stage3.Steps.ConstDataLin

/-!
# What an accepted step of the walk says (`s3/constdata`, stage 3)

The checker's functions return `Except` values built by `do` blocks; the lemmas here read them back: a step that succeeded has the
shape of its window, with each condition it checked.  `stepRef_spec` for the three reference statements, `stepLoadScalar_spec`,
`stepLoadAgg_spec`, `stepStore_spec`, `stepCall_spec` for the windows.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## References -/

/-- `projWalk` followed the indices `idxs` from `ty`: through struct fields at non-negative immediates, adding their words. -/
inductive ProjSpec (structs : List (String × List Ty)) : Ty → Nat → List Nat → List Operand → Ty → Nat → List Nat → Prop
  | nil {ty off path} : ProjSpec structs ty off path [] ty off path
  | cons {name off path b k rest fty w ty' off' path'} : k < 2 ^ (b - 1) → fieldOff structs name k = some (fty, w) →
      ProjSpec structs fty (off + w) (path ++ [k]) rest ty' off' path' →
      ProjSpec structs (.struct name) off path (.imm b k :: rest) ty' off' path'

theorem projWalk_spec (structs : List (String × List Ty)) :
    ∀ (idxs : List Operand) (ty : Ty) (off : Nat) (path : List Nat) (ty' : Ty) (off' : Nat) (path' : List Nat),
      projWalk structs ty off path idxs = .ok (ty', off', path') → ProjSpec structs ty off path idxs ty' off' path'
  | [], ty, off, path, ty', off', path', h => by
    simp only [projWalk] at h
    cases h
    exact .nil
  | i :: rest, ty, off, path, ty', off', path', h => by
    cases ty with
    | struct name =>
      cases i with
      | imm b k =>
        simp only [projWalk] at h
        split at h
        · next hk =>
          cases hf : fieldOff structs name k with
          | none => simp [hf] at h
          | some p =>
            obtain ⟨fty, w⟩ := p
            simp only [hf] at h
            exact .cons hk hf (projWalk_spec structs rest fty (off + w) (path ++ [k]) ty' off' path' h)
        · cases h
      | var x => simp [projWalk] at h
    | _ => simp [projWalk] at h

theorem isNone_of_not {α : Type} {o : Option α} (h : ¬ o.isSome = true) : o.isNone = true := by
  cases o <;> simp_all

/-- A reference statement the walk took, and the state after it. -/
inductive RefSpec (fx : Fx) (st : St) (rest : List HStmt) : HStmt → St → Prop
  | ref {d g ty gl} : fx.cx.globals.find? (·.name == g) = some gl → gl.ty = ty →
      Ty.constData fx.cx.structs sizeFuel ty = true → st.newKey d = true →
      RefSpec fx st rest ⟨[(d, .constRef ty)], .constRef ty g⟩
        (st.addOrg d (mkOrigin fx.cx st (.global g) ty [] 0 []))
  | proj {d T baseTy base idxs o ty off path} : originOf st base = some o → o.ty = baseTy → idxs.isEmpty = false →
      ProjSpec fx.cx.structs baseTy o.off o.path idxs ty off path → T = .constRef ty → st.newKey d = true →
      RefSpec fx st rest ⟨[(d, T)], .constProj baseTy base idxs⟩
        (st.addOrg d (mkOrigin fx.cx st o.root ty path off o.dyn (o.projPin path)))
  | index {d T e len base b k o w} : originOf st base = some o → o.ty = .array e len →
      words fx.cx.structs sizeFuel e = some w → T = .constRef e → st.newKey d = true →
      RefSpec fx st rest ⟨[(d, T)], .constIndex (.array e len) base (.imm b k)⟩
        (st.addOrg d (mkOrigin fx.cx st o.root e (o.path ++ [k]) (o.off + k * w) o.dyn))
  | indexVar {d T e len base x o w} : originOf st base = some o → o.ty = .array e len →
      words fx.cx.structs sizeFuel e = some w → T = .constRef e → st.newKey d = true →
      fx.decls.lookup x = some (.int 256) → (st.org.lookup x).isNone = true → (st.agg.lookup x).isNone = true →
      (st.sub.lookup x).isNone = true → st.fz.contains x = true →
      RefSpec fx st rest ⟨[(d, T)], .constIndex (.array e len) base (.var x)⟩
        (st.addOrg d (mkOrigin fx.cx st o.root e o.path o.off (o.dyn ++ [(x, w)]) o.pinOf))

theorem stepRef_spec {fx : Fx} {st : St} {rest : List HStmt} {s : HStmt} {st' : St}
    (h : stepRef fx st rest s = .ok (some st')) : RefSpec fx st rest s st' := by
  unfold stepRef at h
  split at h
  · next d T ty g =>
    split at h
    · next gl hgl =>
      split at h
      · next hc =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hgty, hT⟩, hcd⟩, hnk⟩ := hc
        subst hT
        exact .ref hgl hgty hcd hnk
      · cases h
    · cases h
  · next d T baseTy base idxs =>
    split at h
    · next o ho =>
      split at h
      · cases h
      · next hne =>
        split at h
        · cases h
        · next hie =>
          split at h
          · next ty off path hw =>
            split at h
            · next hT =>
              simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
              subst h
              simp only [Bool.and_eq_true, beq_iff_eq] at hT
              have hne' : o.ty = baseTy := by simpa using hne
              exact .proj ho hne' (by simpa using hie) (projWalk_spec _ _ _ _ _ _ _ _ hw) hT.1 hT.2
            · cases h
          · cases h
    · split at h <;> cases h
  · next d T baseTy base idx =>
    split at h
    · next o ho =>
      split at h
      · next e len =>
        split at h
        · cases h
        · next hne =>
          split at h
          · next w hw =>
            split at h
            · cases h
            · next hT =>
              cases idx with
              | imm b k =>
                simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
                subst h
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true'] at hT
                have hne' : o.ty = .array e len := by simpa using hne
                exact .index ho hne' hw (by simpa using hT.1) (by simpa using hT.2)
              | var x =>
                simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
                split at h
                · cases h
                · next hdecl =>
                  split at h
                  · cases h
                  · next hrefs =>
                    split at h
                    · cases h
                    · next hfz =>
                      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
                      subst h
                      have hne' : o.ty = .array e len := by simpa using hne
                      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_true'] at hT
                      simp only [Bool.or_eq_true, not_or] at hrefs
                      exact .indexVar ho hne' hw (by simpa using hT.1) (by simpa using hT.2) (by simpa using hdecl)
                        (isNone_of_not hrefs.1.1) (isNone_of_not hrefs.1.2) (isNone_of_not hrefs.2) (by simpa using hfz)
          · cases h
      · cases h
    · split at h <;> cases h
  · cases h

end Fe.Sonatina.Stage3.Place.ConstData
