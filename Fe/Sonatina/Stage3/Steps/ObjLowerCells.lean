import Fe.Sonatina.Stage3.Steps.ObjLowerSlice
import Fe.Sonatina.Stage3.Steps.ObjLowerTypes
import Fe.Sonatina.Cfg.ObjPoison

/-!
# The output's cells refine the input's (`s3/enumtier`, step 2)

`cellsOf_poison_refines`: for related values `v'` (output) and `v` (input) of a type with no object reference, the cells
of `v'` refine the cells the input stores for `v` (`Val.cellsOf`): equal, where the input's cell is a written cell, and
anything where it is the poison of an enum's unused payload.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- No object reference by value: the types `cellsOf_poison_refines` is about. -/
abbrev Ty.refFree (structs : List (String × List Ty)) (fuel : Nat) (T : Ty) : Bool := !hasRef structs fuel T

mutual
theorem cells_init_self : ∀ (v : H.Val) (c : H.MByte), c ∈ v.cells → c.init = c
  | .int _ _, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    rfl
  | .ptr b o, c, hc => by
    simp only [H.Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    rfl
  | .agg fs, c, hc => cellsAll_init_self fs c (by simpa [H.Val.cells] using hc)
  | .cref .., c, hc => by simp [H.Val.cells] at hc

theorem cellsAll_init_self : ∀ (fs : List H.Val) (c : H.MByte), c ∈ H.Val.cellsAll fs → c.init = c
  | [], c, hc => by simp [H.Val.cellsAll] at hc
  | v :: fs, c, hc => by
    simp only [H.Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact cells_init_self v c hc
    · exact cellsAll_init_self fs c hc
end

theorem forall₂_P_self : ∀ (l : List H.MByte), (∀ c ∈ l, c.init = c) → List.Forall₂ H.MByteP l l
  | [], _ => .nil
  | c :: l, h => .cons (Or.inr (h c (List.mem_cons_self ..)).symm)
    (forall₂_P_self l fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem cellsAll_length : ∀ (fs : List H.Val), (H.Val.cellsAll fs).length = (fs.map (·.cells.length)).sum
  | [] => rfl
  | v :: fs => by simp [H.Val.cellsAll, cellsAll_length fs]

theorem hasRef_children {structs : List (String × List Ty)} {f : Nat} {T : Ty} {tys : List Ty}
    (hF : T.fieldTys structs = some tys) (h : hasRef structs (f + 1) T = false) : ∀ x ∈ tys, hasRef structs f x = false := by
  cases T with
  | struct nm =>
    have hl : structs.lookup nm = some tys := hF
    simp only [hasRef, hl, List.any_eq_false] at h
    intro x hx
    simpa using h x hx
  | array e k =>
    simp only [Ty.fieldTys, Option.some.injEq] at hF
    subst hF
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    simpa [hasRef] using h
  | _ => simp [Ty.fieldTys] at hF

/-- The cells a `cellsFold` gives are those of the fields one after the other. -/
theorem cellsFold_spec {G : Ty → H.Val → Option (List H.MByte)} {tys : List Ty} {fs : List H.Val}
    {cs : List H.MByte} (h : cellsFold G tys fs = some cs) :
    ∃ css : List (List H.MByte), tys.length = fs.length ∧ css.length = tys.length ∧ cs = css.flatten ∧
      ∀ (k : Nat) (ty : Ty) (x : H.Val), tys[k]? = some ty → fs[k]? = some x → ∃ c, css[k]? = some c ∧ G ty x = some c := by
  unfold cellsFold at h
  split at h
  · rename_i hl
    have key : ∀ (ps : List (Ty × H.Val)) (acc res : List H.MByte),
        ps.foldlM (fun (acc : List H.MByte) (p : Ty × H.Val) => do
          let c ← G p.1 p.2
          return acc ++ c) acc = some res →
        ∃ css : List (List H.MByte), css.length = ps.length ∧ res = acc ++ css.flatten ∧
          ∀ (k : Nat) (p : Ty × H.Val), ps[k]? = some p → ∃ c, css[k]? = some c ∧ G p.1 p.2 = some c := by
      intro ps
      induction ps with
      | nil =>
        intro acc res h
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
        subst h
        exact ⟨[], rfl, by simp, fun k p hp => by simp at hp⟩
      | cons p ps ih =>
        intro acc res h
        simp only [List.foldlM_cons] at h
        cases hg : G p.1 p.2 with
        | none => simp [hg] at h
        | some c =>
          simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
          obtain ⟨css, hlen, hres, hk⟩ := ih (acc ++ c) res h
          refine ⟨c :: css, by simp [hlen], by simp [hres], fun k q hq => ?_⟩
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            exact ⟨c, rfl, hg⟩
          | succ k => exact hk k q (by simpa using hq)
    obtain ⟨css, hlen, hres, hk⟩ := key _ [] cs h
    refine ⟨css, hl, by simpa using hlen.trans (by simp [hl]), by simpa using hres, fun k ty x hty hx => ?_⟩
    have hz : (tys.zip fs)[k]? = some (ty, x) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨hty, hx⟩
    exact hk k (ty, x) hz
  · cases h

theorem CellsAt.tail {A P Y : List H.MByte} {k : Nat} (h : CellsAt (A ++ P) Y (A.length + k)) : CellsAt P Y k := by
  obtain ⟨a, b⟩ := CellsAt.iff.mp h
  refine CellsAt.iff.mpr ⟨by simp at a; omega, ?_⟩
  have e : List.drop (A.length + k) A = [] := List.drop_of_length_le (by omega)
  simpa [List.drop_append, e] using b

/-- A value that fits a lowered enum's struct has as many cells as the struct has bytes. -/
theorem lowered_cells_length {structs' : List (String × List Ty)} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true) {f : Nat} {X : H.Val}
    {n : Nat} (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    (hfit : X.fitsIn structs' (.struct le.loweredName) = true) : X.cells.length = n := by
  have hLf : (Ty.struct le.loweredName).fieldTys structs' = some (.int le.tagBits :: le.parts.map (·.2)) := hL
  obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hLf hsz
  have hwt' : ∀ p ∈ le.parts, WordTy structs' p.2 := fun p hp => WordTy.of_wordType _ _ (hwt p hp)
  cases X with
  | int _ _ | ptr _ _ | cref _ _ _ => simp [H.Val.fitsIn, Ty.fieldTys] at hfit
  | agg fs =>
    rw [H.Val.fitsIn_agg_of_fieldTys hLf] at hfit
    obtain ⟨hlen, -⟩ := fitsEach_getElem hfit
    have hcl : ∀ c ∈ (Ty.int le.tagBits :: le.parts.map (·.2)), ∀ (n' : Nat) (v : H.Val),
        H.sizeOf structs' f c = some n' → v.fitsIn structs' c = true → v.cells.length = n' := by
      intro c hc n' v hs' hf'
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [H.sizeOf, Option.some.injEq] at hs'
        subst hs'
        exact scalar_cells_length hf'
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact (hwt' q hq).cells_length f n' v hs' hf'
    have := take_cells_sum _ _ fs hcl hss hfit fs.length
    simp only [List.take_length] at this
    have hssl : ss.length = fs.length := by
      have := (getElem_of_mapM_some _ hss).1
      simp at this hlen
      omega
    simp only [H.Val.cells, cellsAll_length]
    rw [this, List.take_of_length_le (by omega)]

theorem forall₂_append' {R : H.MByte → H.MByte → Prop} {a b c d : List H.MByte} :
    List.Forall₂ R a b → List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | .nil, h => by simpa using h
  | .cons h1 h2, h => .cons h1 (forall₂_append' h2 h)

theorem forall₂_cellsAll_flatten : ∀ (fs' : List H.Val) (css : List (List H.MByte)), fs'.length = css.length →
    (∀ (k : Nat) (x : H.Val) (c : List H.MByte), fs'[k]? = some x → css[k]? = some c →
      List.Forall₂ H.MByteP x.cells c) → List.Forall₂ H.MByteP (H.Val.cellsAll fs') css.flatten
  | [], [], _, _ => by simpa [H.Val.cellsAll] using List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: fs', c :: css, h, hk => by
    simp only [H.Val.cellsAll, List.flatten_cons]
    exact forall₂_append' (hk 0 x c rfl rfl)
      (forall₂_cellsAll_flatten fs' css (by simpa using h) fun k y d hy hd => hk (k + 1) y d (by simpa using hy)
        (by simpa using hd))

theorem cellsOf_agg_eq {structs : List (String × List Ty)} {f : Nat} {T : Ty} {tys : List Ty} {fs : List H.Val}
    (hF : T.fieldTys structs = some tys) :
    H.Val.cellsOf structs (f + 1) T (.agg fs) = cellsFold (H.Val.cellsOf structs f) tys fs := by
  rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.Val.cellsOf, hF]

/-- A struct or an array: the cells are those of the fields. -/
theorem cellsOf_agg_refines {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {f : Nat}
    (ih : ∀ (T : Ty) (v' v : H.Val) (cs : List H.MByte), Ty.live c.structs em dead f T = true →
      Ty.refFree c.structs f T = true → Ty.vType c.structs f T = true → VT c' c em les T v' v →
      v.fitsIn c.structs T = true → v'.fitsIn c'.structs (lowerTyE em T) = true →
      H.Val.cellsOf c.structs f T v = some cs → List.Forall₂ H.MByteP v'.cells cs)
    {T : Ty} {tys : List Ty} {fs' fs : List H.Val} {cs : List H.MByte}
    (hF : T.fieldTys c.structs = some tys) (hl : Ty.live c.structs em dead (f + 1) T = true)
    (hr : Ty.refFree c.structs (f + 1) T = true) (hv : Ty.vType c.structs (f + 1) T = true)
    (hl' : fs'.length = tys.length) (hlen : fs.length = tys.length)
    (hrel : ∀ (i : Nat) (ty : Ty) (x' x : H.Val), tys[i]? = some ty → fs'[i]? = some x' → fs[i]? = some x →
      VT c' c em les ty x' x)
    (hfit : (H.Val.agg fs).fitsIn c.structs T = true)
    (hfit' : (H.Val.agg fs').fitsIn c'.structs (lowerTyE em T) = true)
    (h : H.Val.cellsOf c.structs (f + 1) T (.agg fs) = some cs) : List.Forall₂ H.MByteP (H.Val.agg fs').cells cs := by
  rw [cellsOf_agg_eq hF] at h
  obtain ⟨css, -, hcl, rfl, hcs⟩ := cellsFold_spec h
  rw [H.Val.fitsIn_agg_of_fieldTys hF] at hfit
  rw [H.Val.fitsIn_agg_of_fieldTys (lower_fieldTys hT hF hl)] at hfit'
  obtain ⟨-, helem⟩ := fitsEach_getElem hfit
  obtain ⟨-, helem'⟩ := fitsEach_getElem hfit'
  have hr' : hasRef c.structs (f + 1) T = false := by simpa using hr
  simp only [H.Val.cells]
  refine forall₂_cellsAll_flatten fs' css (by omega) fun k x' cc hx' hcc => ?_
  have hkl : k < tys.length := by
    have := (List.getElem?_eq_some_iff.mp hx').1
    omega
  have hty : tys[k]? = some (tys[k]'hkl) := List.getElem?_eq_getElem _
  have hxk : fs[k]? = some (fs[k]'(by omega)) := List.getElem?_eq_getElem _
  obtain ⟨c0, hc0, hcell⟩ := hcs k _ _ hty hxk
  rw [hc0] at hcc
  obtain rfl := Option.some.inj hcc
  have hmem : tys[k]'hkl ∈ tys := List.getElem_mem hkl
  exact ih (tys[k]'hkl) x' _ c0 (Ty.live_children hF hl _ hmem) (by simpa using hasRef_children hF hr' _ hmem)
    (Ty.vType_children hF hv _ hmem) (hrel k _ x' _ hty hx' hxk) (helem k _ _ hty hxk)
    (helem' k _ x' (by simp [List.getElem?_map, hty]) hx') hcell

theorem forall₂_poison : ∀ (R : List H.MByte) (m : Nat), R.length = m → List.Forall₂ H.MByteP R (enumPad m)
  | [], 0, _ => .nil
  | [], m + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | r :: R, m + 1, h => .cons (Or.inl rfl) (forall₂_poison R m (by simpa using h))

/-- An enum: the tag's cells, the active fields' cells at their words, and poison where the input's payload is unused. -/
theorem cellsOf_enum_refines {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {f : Nat} (hf : f + 1 ≤ sizeFuel)
    (ih : ∀ (T : Ty) (v' v : H.Val) (cs : List H.MByte), Ty.live c.structs em dead f T = true →
      Ty.refFree c.structs f T = true → Ty.vType c.structs f T = true → VT c' c em les T v' v →
      v.fitsIn c.structs T = true → v'.fitsIn c'.structs (lowerTyE em T) = true →
      H.Val.cellsOf c.structs f T v = some cs → List.Forall₂ H.MByteP v'.cells cs)
    {E : String} {v' v : H.Val} {cs : List H.MByte}
    (hl : Ty.live c.structs em dead (f + 1) (.enum E) = true) (hr : Ty.refFree c.structs (f + 1) (.enum E) = true)
    (hv : Ty.vType c.structs (f + 1) (.enum E) = true) (hvt : VT c' c em les (.enum E) v' v)
    (hfit : v.fitsIn c.structs (.enum E) = true) (hfit' : v'.fitsIn c'.structs (lowerTyE em (.enum E)) = true)
    (h : H.Val.cellsOf c.structs (f + 1) (.enum E) v = some cs) : List.Forall₂ H.MByteP v'.cells cs := by
  cases hvt with
  | agg _ hF => simp [Ty.fieldTys] at hF
  | @enum E le tb t vs vss tys wfs fs parts' hle hE hem hent hvar htys hfs hwfs hwl hread hrel hzero hfit0 =>
  obtain ⟨tb2, vs2, tys2, cf, n, hent2, hlt, hlk, hfold, hsn, rfl⟩ := H.Val.cellsOf_enum_inv h
  rw [hent] at hent2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hent2)
  simp only [Ty.live, Bool.and_eq_true] at hl
  obtain ⟨hlk0, hlv⟩ := hl
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hlk0
  have hL' : em.lookup E = some le.loweredName := hem
  have spec : EnumSpec c.structs c'.structs em E le := hE ▸ hT.enums le hle
  obtain ⟨vs0, hent0⟩ := spec.entry
  rw [hent] at hent0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hent0)
  obtain ⟨vss0, hvar0, hne, hvt0, hwords, hparts, hfields, htb⟩ := spec.variants
  rw [hvar] at hvar0
  obtain rfl := Option.some.inj hvar0
  obtain ⟨tb3, vs3, hent3, htb3, hlen3, hvarl⟩ := enumVariants_spec hvar
  have hlk2 := (hvarl t tys htys).2
  rw [hlk] at hlk2
  obtain rfl := (Option.some.inj hlk2).symm
  simp only [hvar] at hlv
  have hlive : ∀ F ∈ tys, Ty.live c.structs em dead f F = true := fun F hF =>
    List.all_eq_true.mp (List.all_eq_true.mp hlv tys (List.mem_of_getElem? htys)) F hF
  have hr' : hasRef c.structs (f + 1) (.enum E) = false := by simpa using hr
  simp only [hasRef, hvar, List.any_eq_false] at hr'
  have hnoref : ∀ F ∈ tys, Ty.refFree c.structs f F = true := fun F hF => by
    have h1 := hr' tys (List.mem_of_getElem? htys)
    simp at h1
    simpa using h1 F hF
  obtain ⟨f', ss, hff', hss, hsum⟩ := enum_variant_sizes hsn hent hlt hlk
  have hssf : tys.mapM (H.sizeOf c.structs f) = some ss := mapM_sizeOf_mono (by omega) hss
  have hvtF : ∀ F ∈ tys, Ty.vType c.structs f F = true := by
    simp only [Ty.vType, hent, List.all_eq_true] at hv
    have := hv _ (List.getElem_mem hlt)
    rw [enumEntry_getElem hent hlt] at this
    subst hff'
    simp only [Ty.vType, hlk, List.all_eq_true] at this
    exact fun F hF => Ty.vType_mono c.structs f' F (f' + 1) (by omega) (this F hF)
  -- the input's fields fit, the output fits the lowered struct
  obtain ⟨tb', vs', t', fs0, tys', hent', hlt', -, hveq, hlk', hfe⟩ := H.Val.fitsIn_enum_inv hfit
  simp only [H.Val.agg.injEq, List.cons.injEq, H.Val.int.injEq, and_true] at hveq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hveq
  rw [hlk] at hlk'
  obtain rfl := Option.some.inj hlk'
  obtain ⟨-, hfitF⟩ := fitsEach_getElem hfe
  simp only [lowerTyE, hem] at hfit'
  have hsz' : H.sizeOf c'.structs (f + 1) (.struct le.loweredName) = some n := spec.sizeAtEveryFuel (f + 1) hf n hsn
  have hXlen := lowered_cells_length spec.table spec.wordType hsz' hfit'
  have hXcells : (H.Val.agg (H.Val.int le.tagBits t :: parts')).cells =
      (H.Val.int le.tagBits t).cells ++ H.Val.cellsAll parts' := by simp [H.Val.cells, H.Val.cellsAll]
  have hTag : (H.Val.int le.tagBits t).cells.length = 32 := H.cells_length _ rfl
  rw [hXcells, List.length_append, hTag] at hXlen
  -- the cells of the input's fields
  obtain ⟨css, hlenT, hlenC, hcf, hcs⟩ := cellsFold_spec hfold
  -- the layout of the fields
  obtain ⟨hlenF, hgetF⟩ := getElem_of_mapM_some _ hfields
  obtain ⟨hlt2, hvt2⟩ := List.getElem?_eq_some_iff.mp htys
  have ht' : t < (vss.map (·.map (lowerTyE em))).length := by simpa using hlt2
  have hfw := hgetF t ht'
  have hwfs' : le.fields[t]'(hlenF ▸ ht') = wfs := by
    have := List.getElem?_eq_getElem (hlenF ▸ ht' : t < le.fields.length)
    rw [hwfs] at this
    exact (Option.some.inj this).symm
  have hfwf : fieldWords c'.structs (tys.map (lowerTyE em)) = some wfs := by
    rw [← hwfs']
    simpa [hvt2] using hfw
  have hsfuel : sizeFuel - 1 + 1 = sizeFuel := by simp [sizeFuel]
  have hK : tys.length = fs.length := hfs.symm
  have hssl : ss.length = tys.length := (getElem_of_mapM_some _ hss).1
  have hfieldCells : ∀ k, k < tys.length → ∃ (A ck : List H.MByte) (mk : Nat), css[k]? = some ck ∧ ss[k]? = some mk ∧
      ck.length = mk ∧ CellsAt (H.Val.cellsAll parts') A (ss.take k).sum ∧ A.length = mk ∧
      List.Forall₂ H.MByteP A ck := by
    intro k hk
    have hty : tys[k]? = some (tys[k]'hk) := List.getElem?_eq_getElem _
    have hxk : fs[k]? = some (fs[k]'(by omega)) := List.getElem?_eq_getElem _
    have hmem : tys[k]'hk ∈ tys := List.getElem_mem hk
    obtain ⟨ck, hck, hcell⟩ := hcs k _ _ hty hxk
    obtain ⟨sk, hsk, hsk'⟩ := mapM_getElem?_some hssf hty
    have hfk := hfitF k _ _ hty hxk
    obtain ⟨cs0, hcs0, hlen0⟩ := H.Val.cellsOf_length c.structs f _ _ sk (hvtF _ hmem) hsk hfk
    rw [hcell] at hcs0
    obtain rfl := Option.some.inj hcs0
    have hb := take_sum_le ss k sk hsk'
    have hmod := sizeOf_mod32 c.structs f _ sk hsk
    by_cases hz : sk = 0
    · refine ⟨[], ck, sk, hck, hsk', hlen0, CellsAt.nil (by omega), by simp [hz], ?_⟩
      have : ck = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this]
      exact .nil
    · -- the field has words: read it from the parts
      have hwk : k < wfs.length := by omega
      obtain ⟨⟨w, lty⟩, hwkk⟩ : ∃ p : Nat × Ty, wfs[k]? = some p := ⟨_, List.getElem?_eq_getElem hwk⟩
      obtain ⟨hlty, ws, hws, hwpos⟩ := fieldWords_pos hfwf k w lty hwkk
      rw [List.getElem?_map, hty, Option.map_some] at hlty
      obtain rfl := (Option.some.inj hlty).symm
      have hsl : H.sizeOf c'.structs f (lowerTyE em (tys[k]'hk)) = some sk :=
        sizeOf_lowerTyE hT f (by omega) _ sk (hlive _ hmem) hsk
      have hwk' : wordsOf c'.structs (lowerTyE em (tys[k]'hk)) = some (sk / 32) := wordsOf_eq (by omega) hsl
      have hnz : wordsOf c'.structs (lowerTyE em (tys[k]'hk)) ≠ some 0 := by
        rw [hwk']
        intro h0
        have := Option.some.inj h0
        omega
      have h1 : (tys.take k).mapM (H.sizeOf c.structs f) = some (ss.take k) := mapM_take hssf k
      have h2 : ((tys.take k).map (lowerTyE em)).mapM (H.sizeOf c'.structs f) = some (ss.take k) :=
        mapM_sizeOf_map (tys.take k) _
          (fun x hx s' hs' => sizeOf_lowerTyE hT f (by omega) x s' (hlive x (List.mem_of_mem_take hx)) hs') h1
      rw [← List.map_take] at hws
      have hpos : (ss.take k).sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ h2 hws
      have hbound : w + sk / 32 ≤ (n - 32) / 32 := by omega
      obtain ⟨fv', hrw⟩ := hread k w _ hwkk hnz
      have hrelk := hrel k w _ _ _ fv' hwkk hnz hty hxk hrw
      have hfv' : fv'.fitsIn c'.structs (lowerTyE em (tys[k]'hk)) = true :=
        readWordVal_fitsIn spec.table spec.wordType hfit' sizeFuel w _ fv' hrw
      have hAW : allWords c'.structs (sizeFuel - 1) (lowerTyE em (tys[k]'hk)) = true := by
        rcases hwords tys (List.mem_of_getElem? htys) _ hmem with h0 | h0
        · exact absurd h0 hnz
        · exact h0
      have hLf := Leaves_lowerTyE hT f _ (hlive _ hmem) (hvtF _ hmem)
      obtain ⟨hca, hlen'⟩ := readWordVal_cells spec.table spec.wordType spec.cumulative hf hsz' hfit'
        (sizeFuel - 1) w _ f fv' sk (by omega) hLf hAW hsl hbound (by rw [hsfuel]; exact hrw)
      refine ⟨fv'.cells, ck, sk, hck, hsk', hlen0, ?_, hlen',
        ih _ fv' _ ck (hlive _ hmem) (hnoref _ hmem) (hvtF _ hmem) hrelk hfk hfv' hcell⟩
      rw [hXcells] at hca
      have e : 32 + 32 * w = (H.Val.int le.tagBits t).cells.length + (ss.take k).sum := by rw [hTag]; omega
      rw [e] at hca
      exact hca.tail

  have hprefix : ∀ k, k ≤ tys.length → ∃ Q : List H.MByte, CellsAt (H.Val.cellsAll parts') Q 0 ∧
      Q.length = (ss.take k).sum ∧ List.Forall₂ H.MByteP Q (css.take k).flatten := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], CellsAt.nil (Nat.zero_le _), by simp, .nil⟩
    | succ k ihk =>
      intro hk
      obtain ⟨Q, hQ, hQl, hQF⟩ := ihk (by omega)
      obtain ⟨A, ck, mk, hck, hmk, hcl, hAc, hAl, hAF⟩ := hfieldCells k (by omega)
      refine ⟨Q ++ A, CellsAt.append hQ (by rw [hQl, Nat.zero_add]; exact hAc), ?_, ?_⟩
      · rw [List.take_succ, hmk]
        simp [hQl, hAl]
      · rw [List.take_succ, hck, Option.toList_some, List.flatten_append]
        simpa using forall₂_append' hQF hAF
  obtain ⟨Q, hQ, hQl, hQF⟩ := hprefix tys.length le_rfl
  rw [List.take_of_length_le (by omega), ← hcf] at hQF
  have hQc : Q.length = cf.length := hQF.length_eq
  obtain ⟨pre, post, hP, hpre⟩ := hQ
  have hpre' : pre = [] := List.length_eq_zero_iff.mp hpre
  subst hpre'
  rw [hXcells, List.append_assoc]
  refine forall₂_append' (forall₂_P_self _ (cells_init_self _)) ?_
  rw [hP]
  simp only [List.nil_append]
  refine forall₂_append' hQF (forall₂_poison post _ ?_)
  have := congrArg List.length hP
  simp only [List.nil_append, List.length_append] at this
  omega

theorem cellsOf_poison_refines {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (fuel : Nat), fuel ≤ sizeFuel → ∀ (T : Ty) (v' v : H.Val) (cs : List H.MByte),
      Ty.live c.structs em dead fuel T = true → Ty.refFree c.structs fuel T = true →
      Ty.vType c.structs fuel T = true → VT c' c em les T v' v → v.fitsIn c.structs T = true →
      v'.fitsIn c'.structs (lowerTyE em T) = true → H.Val.cellsOf c.structs fuel T v = some cs →
      List.Forall₂ H.MByteP v'.cells cs
  | 0, _, T, v', v, cs, hl, hr, hv, hvt, hfit, hfit', h => by
    cases hvt with
    | int n x =>
      simp only [H.Val.cellsOf, Option.some.injEq] at h
      subst h
      exact forall₂_P_self _ (cells_init_self _)
    | ptr U x =>
      simp only [H.Val.cellsOf, Option.some.injEq] at h
      subst h
      exact forall₂_P_self _ (cells_init_self _)
    | unit x => cases v' <;> simp [H.Val.cellsOf] at h
    | constRef U x => simp [Ty.refFree, hasRef] at hr
    | objRef U hh => simp [Ty.refFree, hasRef] at hr
    | agg T hF => rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.Val.cellsOf] at h
    | enum E => simp [H.Val.cellsOf] at h
  | f + 1, hf, T, v', v, cs, hl, hr, hv, hvt, hfit, hfit', h => by
    have ih := cellsOf_poison_refines hT f (by omega)
    have hvt0 := hvt
    cases hvt with
    | int n x =>
      simp only [H.Val.cellsOf, Option.some.injEq] at h
      subst h
      exact forall₂_P_self _ (cells_init_self _)
    | ptr U x =>
      simp only [H.Val.cellsOf, Option.some.injEq] at h
      subst h
      exact forall₂_P_self _ (cells_init_self _)
    | unit x => cases v' <;> simp [H.Val.cellsOf, Ty.fieldTys] at h
    | constRef U x => simp [Ty.refFree, hasRef] at hr
    | objRef U hh => simp [Ty.refFree, hasRef] at hr
    | agg T hF hl' hlen hrel => exact cellsOf_agg_refines hT ih hF hl hr hv hl' hlen hrel hfit hfit' h
    | enum E => exact cellsOf_enum_refines hT hf ih hl hr hv hvt0 hfit hfit' h

end Fe.Sonatina.Stage3.Place.ObjLower
