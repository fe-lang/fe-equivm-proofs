import Fe.Sonatina.Stage3.Steps.ObjLowerLoadV

/-!
# Cells of the parts of a lowered enum (`s3/enumtier`, step 2)

`readWordVal_cells`: the cells of a field read from a lowered enum are a slice of the cells of the enum, at the field's
word.  This is what `cellsOf_poison_refines` needs of `ActivePayloadRel`: the output's cells for a field are the cells
the input stores for it.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- The cells `Y` are the cells `X` has from offset `k`. -/
def CellsAt (X Y : List H.MByte) (k : Nat) : Prop := ∃ pre post, X = pre ++ Y ++ post ∧ pre.length = k

theorem CellsAt.refl (X : List H.MByte) : CellsAt X X 0 := ⟨[], [], by simp, rfl⟩

theorem CellsAt.trans {X Y Z : List H.MByte} {a b : Nat} (h1 : CellsAt X Y a) (h2 : CellsAt Y Z b) :
    CellsAt X Z (a + b) := by
  obtain ⟨p1, q1, rfl, rfl⟩ := h1
  obtain ⟨p2, q2, rfl, rfl⟩ := h2
  exact ⟨p1 ++ p2, q2 ++ q1, by simp, by simp⟩

theorem cellsAll_slice : ∀ (fs : List H.Val) (k : Nat) (x : H.Val), fs[k]? = some x →
    CellsAt (H.Val.cellsAll fs) x.cells ((fs.take k).map (·.cells.length)).sum
  | [], k, x, h => by simp at h
  | v :: fs, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], H.Val.cellsAll fs, by simp [H.Val.cellsAll], by simp⟩
  | v :: fs, k + 1, x, h => by
    obtain ⟨pre, post, he, hl⟩ := cellsAll_slice fs k x (by simpa using h)
    refine ⟨v.cells ++ pre, post, by simp [H.Val.cellsAll, he], ?_⟩
    simp [hl, List.take_succ_cons]

theorem cellsAll_append : ∀ (fs gs : List H.Val), H.Val.cellsAll (fs ++ gs) = H.Val.cellsAll fs ++ H.Val.cellsAll gs
  | [], gs => by simp [H.Val.cellsAll]
  | v :: fs, gs => by simp [H.Val.cellsAll, cellsAll_append fs gs]

theorem fitsEach_getElem {structs : List (String × List Ty)} :
    ∀ {fs : List H.Val} {tys : List Ty}, H.Val.fitsEach structs fs tys = true →
      tys.length = fs.length ∧ ∀ (i : Nat) (ty : Ty) (x : H.Val), tys[i]? = some ty → fs[i]? = some x →
        x.fitsIn structs ty = true
  | [], [], _ => ⟨rfl, fun i ty x h => by simp at h⟩
  | [], _ :: _, h => by simp [H.Val.fitsEach] at h
  | _ :: _, [], h => by simp [H.Val.fitsEach] at h
  | v :: fs, t :: tys, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := fitsEach_getElem h.2
    refine ⟨by simp [hl], fun i ty x hi hx => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst hi; subst hx; exact h.1
    | succ i => exact hr i ty x (by simpa using hi) (by simpa using hx)

/-- A value that fits a word type has as many cells as the type has bytes. -/
theorem WordTy.cells_length {structs' : List (String × List Ty)} {T : Ty} (hW : WordTy structs' T) :
    ∀ (g n : Nat) (v : H.Val), H.sizeOf structs' g T = some n → v.fitsIn structs' T = true → v.cells.length = n := by
  induction hW with
  | int =>
    intro g n v hs hf
    simp only [H.sizeOf, Option.some.injEq] at hs
    subst hs
    cases v with
    | int _ _ => exact H.cells_length _ rfl
    | ptr _ _ => exact H.cells_length _ rfl
    | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at hf
    | cref _ _ _ => simp [H.Val.fitsIn] at hf
  | ptr U =>
    intro g n v hs hf
    simp only [H.sizeOf, Option.some.injEq] at hs
    subst hs
    cases v with
    | int _ _ => exact H.cells_length _ rfl
    | ptr _ _ => exact H.cells_length _ rfl
    | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at hf
    | cref _ _ _ => simp [H.Val.fitsIn] at hf
  | @node T cs hF hc ih =>
    intro g n v hs hf
    cases g with
    | zero => rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
    | succ g' =>
      obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hF hs
      cases v with
      | int _ _ | ptr _ _ | cref _ _ _ =>
        rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.Val.fitsIn] at hf
      | agg fs =>
        rw [H.Val.fitsIn_agg_of_fieldTys hF] at hf
        obtain ⟨hlen, helem⟩ := fitsEach_getElem hf
        have key : ∀ (cs : List Ty) (ss : List Nat) (fs : List H.Val), (∀ c ∈ cs, ∀ (n : Nat) (v : H.Val), H.sizeOf structs' g' c = some n →
            v.fitsIn structs' c = true → v.cells.length = n) → cs.mapM (H.sizeOf structs' g') = some ss →
            cs.length = fs.length → (∀ (i : Nat) (ty : Ty) (x : H.Val), cs[i]? = some ty → fs[i]? = some x →
              x.fitsIn structs' ty = true) → (H.Val.cellsAll fs).length = ss.sum := by
          intro cs
          induction cs with
          | nil =>
            intro ss fs _ hss hl _
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hss
            subst hss
            cases fs with
            | nil => rfl
            | cons _ _ => simp at hl
          | cons c cs ihc =>
            intro ss fs hh hss hl hfit
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at hss
            obtain ⟨s, hs0, ss', hss', rfl⟩ := hss
            cases fs with
            | nil => simp at hl
            | cons x fs =>
              simp only [H.Val.cellsAll, List.length_append, List.sum_cons]
              rw [hh c (List.mem_cons_self ..) s x hs0 (hfit 0 c x rfl rfl),
                ihc ss' fs (fun c' hc' => hh c' (List.mem_cons_of_mem _ hc')) hss' (by simpa using hl)
                  (fun i ty y hi hy => hfit (i + 1) ty y (by simpa using hi) (by simpa using hy))]
        simpa [H.Val.cells] using key cs ss fs (fun c hc' n v hs' hf' => ih c hc' g' n v hs' hf') hss hlen helem

/-- The cells of the first `k` fields of an aggregate value are as many as the first `k` sizes. -/
theorem take_cells_sum {structs' : List (String × List Ty)} {g : Nat} :
    ∀ (cs : List Ty) (ss : List Nat) (fs : List H.Val),
      (∀ c ∈ cs, ∀ (n : Nat) (v : H.Val), H.sizeOf structs' g c = some n → v.fitsIn structs' c = true →
        v.cells.length = n) →
      cs.mapM (H.sizeOf structs' g) = some ss → H.Val.fitsEach structs' fs cs = true →
      ∀ k, ((fs.take k).map (·.cells.length)).sum = (ss.take k).sum
  | [], ss, fs, _, hss, hf, k => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hss
    subst hss
    cases fs with
    | nil => simp
    | cons _ _ => simp [H.Val.fitsEach] at hf
  | c :: cs, ss, fs, hh, hss, hf, k => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
    obtain ⟨s, hs, ss', hss', rfl⟩ := hss
    cases fs with
    | nil => simp [H.Val.fitsEach] at hf
    | cons x fs =>
      simp only [H.Val.fitsEach, Bool.and_eq_true] at hf
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [hh c (List.mem_cons_self ..) s x hs hf.1,
          take_cells_sum cs ss' fs (fun c' hc' => hh c' (List.mem_cons_of_mem _ hc')) hss' hf.2 k]

theorem scalar_cells_length {structs : List (String × List Ty)} {n : Nat} {v : H.Val}
    (h : v.fitsIn structs (.int n) = true) : v.cells.length = 32 := by
  cases v with
  | int _ _ => exact H.cells_length _ rfl
  | ptr _ _ => exact H.cells_length _ rfl
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at h
  | cref _ _ _ => simp [H.Val.fitsIn] at h

/-- The node `LoweredEnum.path.go` reaches is a slice of the cells of the tree it starts from. -/
theorem go_cells {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} :
    ∀ (fuel pos : Nat) (node : Ty) (path p : List (Nat × Ty)),
      LoweredEnum.path.go structs' word ty fuel pos node path = some p →
      ∀ (f : Nat), f ≤ sizeFuel → ∀ (X : H.Val) (n : Nat), WordTy structs' node →
        H.sizeOf structs' f node = some n → X.fitsIn structs' node = true →
        pos ≤ word → word < pos + n / 32 →
        ∃ suf U x, p = path ++ suf ∧ PathTy structs' node suf U ∧ (U = ty ∨ U.fieldTys structs' = none) ∧
          Val.extractPath X suf = some x ∧ CellsAt X.cells x.cells (32 * (word - pos))
  | 0, pos, node, path, p, h, f, hf, X, n, hW, hs, hfit, hpos, hword => by simp [LoweredEnum.path.go] at h
  | fuel + 1, pos, node, path, p, h, f, hf, X, n, hW, hs, hfit, hpos, hword => by
    rw [LoweredEnum.path.go] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, hnt⟩ := he
      exact ⟨[], node, X, by simp, .nil, Or.inl hnt, by simp [Val.extractPath], by simpa using CellsAt.refl _⟩
    · cases hF : node.fieldTys structs' with
      | none =>
        simp only [hF] at h
        obtain rfl := Option.some.inj h
        have h32 := WordTy.leaf_size hW hF hs
        have : pos = word := by omega
        subst this
        exact ⟨[], node, X, by simp, .nil, Or.inr hF, by simp [Val.extractPath], by simpa using CellsAt.refl _⟩
      | some cs =>
        simp only [hF] at h
        cases hp : LoweredEnum.path.go.pick structs' word 0 pos cs with
        | none => simp [hp] at h
        | some r =>
          obtain ⟨i, pos', c⟩ := r
          simp only [hp] at h
          obtain ⟨k, ws, w, hik, hk, hws, hpos', hwc, hle, hlt⟩ := pick_pos cs 0 pos hpos hp
          have hik' : k = i := by omega
          subst hik'
          cases f with
          | zero =>
            rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
          | succ f0 =>
            obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hF hs
            have hWc : ∀ c' ∈ cs, WordTy structs' c' := by
              cases hW with
              | int => simp [Ty.fieldTys] at hF
              | ptr U => simp [Ty.fieldTys] at hF
              | node h1 h2 => rw [hF] at h1; obtain rfl := Option.some.inj h1; exact h2
            cases X with
            | int _ _ | ptr _ _ | cref _ _ _ =>
              rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.Val.fitsIn] at hfit
            | agg fs =>
              rw [H.Val.fitsIn_agg_of_fieldTys hF] at hfit
              obtain ⟨hlen, helem⟩ := fitsEach_getElem hfit
              have hkl : k < cs.length := (List.getElem?_eq_some_iff.mp hk).1
              have hxk : fs[k]? = some (fs[k]'(by omega)) := List.getElem?_eq_getElem _
              have hcW : WordTy structs' c := hWc c (List.mem_of_getElem? hk)
              obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hk
              have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwc
              have hsumk : ((fs.take k).map (·.cells.length)).sum = 32 * ws.sum := by
                rw [take_cells_sum cs ss fs (fun c' hc' n' v hs' hf' => (hWc c' hc').cells_length f0 n' v hs' hf') hss hfit k]
                have := mapM_sizes_words (by omega) (cs.take k) (ss.take k) ws (mapM_take hss k) hws
                exact this
              obtain ⟨suf, U, x, hp', hPT, hU, hex, hcl⟩ :=
                go_cells fuel pos' c (path ++ [(k, c)]) p h f0 (by omega) (fs[k]'(by omega)) sk hcW hsk
                  (helem k c _ hk hxk) hle (by rw [hskw]; omega)
              refine ⟨(k, c) :: suf, U, x, by simpa using hp', .cons hF hk hPT, hU, ?_, ?_⟩
              · simp only [Val.extractPath, hxk, Option.bind_some]
                exact hex
              · have h1 := cellsAll_slice fs k _ hxk
                rw [hsumk] at h1
                have h2 := h1.trans hcl
                have : 32 * ws.sum + 32 * (word - pos') = 32 * (word - pos) := by omega
                rw [this] at h2
                simpa [H.Val.cells] using h2

/-- The node the path to a payload word of a lowered enum reaches is a slice of the cells of the enum, at the word. -/
theorem path_cells {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, WordTy structs' p.2) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {X : H.Val} {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    (hfit : X.fitsIn structs' (.struct le.loweredName) = true)
    {p : List (Nat × Ty)} (hp : le.path structs' word ty = some p) (hw : word < (n - 32) / 32) :
    ∃ U x, Val.extractPath X p = some x ∧ PathTy structs' (.struct le.loweredName) p U ∧
      (U = ty ∨ U.fieldTys structs' = none) ∧ CellsAt X.cells x.cells (32 + 32 * word) := by
  have hLf : (Ty.struct le.loweredName).fieldTys structs' = some (.int le.tagBits :: le.parts.map (·.2)) := hL
  obtain ⟨ss, hss, rfl⟩ := sizeOf_agg_inv hLf hsz
  have hss0 := hss
  obtain ⟨ws, hws, hcov⟩ := parts_cover le.parts 0 hcum
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
  obtain ⟨s0, hs0, sss, hsss, rfl⟩ := hss
  have hs0' : s0 = 32 := by simp [H.sizeOf] at hs0; omega
  subst hs0'
  have hsumw : sss.sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ hsss hws
  have hwtot : word < 0 + ws.sum := by
    simp only [List.sum_cons] at hw
    have : (32 + sss.sum - 32) / 32 = ws.sum := by omega
    omega
  cases X with
  | int _ _ | ptr _ _ | cref _ _ _ => simp [H.Val.fitsIn, Ty.fieldTys] at hfit
  | agg fs =>
    rw [H.Val.fitsIn_agg_of_fieldTys hLf] at hfit
    obtain ⟨hlen, helem⟩ := fitsEach_getElem hfit
    have hcl : ∀ c ∈ (Ty.int le.tagBits :: le.parts.map (·.2)), ∀ (n' : Nat) (v : H.Val),
        H.sizeOf structs' f c = some n' → v.fitsIn structs' c = true → v.cells.length = n' := by
      intro c hc n' v hs' hf'
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [H.sizeOf, Option.some.injEq] at hs'
        subst hs'
        exact scalar_cells_length hf'
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        exact (hwt q hq).cells_length f n' v hs' hf'
    unfold LoweredEnum.path at hp
    try simp only at hp
    split at hp
    · cases hp
    · cases hp
    · rename_i part start node hpart hget
      obtain ⟨k, start', node', w, hk, hgetk, hwn, h1, h2, h3⟩ := hcov word (by omega) hwtot
      rw [hk] at hpart hp
      simp only [Nat.add_sub_cancel] at hpart
      rw [hgetk] at hpart
      obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hpart)
      subst e1 e2
      have hpk : (Ty.int le.tagBits :: le.parts.map (·.2))[k + 1]? = some node' := by simp [hgetk]
      have hpath' : LoweredEnum.path.go structs' word ty (sizeFuel + 2) start' node' [(k + 1, node')] = some p := hp
      have hkl : k + 1 < (Ty.int le.tagBits :: le.parts.map (·.2)).length := (List.getElem?_eq_some_iff.mp hpk).1
      have hxk : fs[k + 1]? = some (fs[k + 1]'(by omega)) := List.getElem?_eq_getElem _
      obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hsss (k := k) (c := node') (by simp [hgetk])
      have hskw : sk = 32 * w := wordsOf_mul (by omega) hsk hwn
      have hsumk : ((fs.take (k + 1)).map (·.cells.length)).sum = 32 + 32 * (ws.take k).sum := by
        rw [take_cells_sum _ _ fs hcl hss0 hfit (k + 1)]
        have := mapM_sizes_words (by omega) (le.parts.map (·.2)) sss ws hsss hws
        have h5 := mapM_sizes_words (by omega : f ≤ sizeFuel) ((le.parts.map (·.2)).take k) (sss.take k) (ws.take k)
          (mapM_take hsss k) (mapM_take hws k)
        simp [List.take_succ_cons, h5]
      obtain ⟨suf, U, x, hp', hPT, hU, hex, hcl'⟩ :=
        go_cells (word := word) (ty := ty) _ start' node' [(k + 1, node')] p hpath' f (by omega) (fs[k + 1]'(by omega)) sk
          (hwt _ (List.mem_of_getElem? hgetk)) hsk (helem (k + 1) node' _ hpk hxk) h1 (by rw [hskw]; omega)
      refine ⟨U, x, ?_, ?_, hU, ?_⟩
      · rw [hp']; simp [Val.extractPath, hxk, hex]
      · rw [hp']; exact .cons hLf hpk hPT
      · have h1' := cellsAll_slice fs (k + 1) _ hxk
        rw [hsumk] at h1'
        have h2' := h1'.trans hcl'
        have : 32 + 32 * (ws.take k).sum + 32 * (word - start') = 32 + 32 * word := by
          have : start' = (ws.take k).sum := by simpa using h3
          omega
        rw [this] at h2'
        simpa [H.Val.cells] using h2'

theorem CellsAt.iff {X Y : List H.MByte} {k : Nat} :
    CellsAt X Y k ↔ k + Y.length ≤ X.length ∧ (X.drop k).take Y.length = Y := by
  constructor
  · rintro ⟨pre, post, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨X.take k, X.drop (k + Y.length), ?_, by simp; omega⟩
    have h3 : X = X.take k ++ X.drop k := (List.take_append_drop k X).symm
    have h4 : X.drop k = Y ++ X.drop (k + Y.length) := by
      conv_lhs => rw [← List.take_append_drop Y.length (X.drop k)]
      rw [h2, List.drop_drop, Nat.add_comm]
    rw [List.append_assoc, ← h4]
    exact h3

theorem CellsAt.nil {X : List H.MByte} {k : Nat} (h : k ≤ X.length) : CellsAt X [] k :=
  CellsAt.iff.mpr ⟨by simpa using h, by simp⟩

theorem CellsAt.append {X Y1 Y2 : List H.MByte} {k : Nat} (h1 : CellsAt X Y1 k) (h2 : CellsAt X Y2 (k + Y1.length)) :
    CellsAt X (Y1 ++ Y2) k := by
  obtain ⟨a1, b1⟩ := CellsAt.iff.mp h1
  obtain ⟨a2, b2⟩ := CellsAt.iff.mp h2
  refine CellsAt.iff.mpr ⟨by simp; omega, ?_⟩
  rw [List.length_append, List.take_add, b1, List.drop_drop, b2]

theorem foldlM_read_inv {structs' : List (String × List Ty)} {F : Nat → Ty → Option H.Val} :
    ∀ (cs : List Ty) (pos : Nat) (vals0 : List H.Val) (res : Nat × List H.Val),
      cs.foldlM (fun (acc : Nat × List H.Val) c => do
        let x ← F acc.1 c
        let cw ← wordsOf structs' c
        return (acc.1 + cw, acc.2 ++ [x])) (pos, vals0) = some res →
      ∃ (ws : List Nat) (ys : List H.Val), cs.mapM (wordsOf structs') = some ws ∧ ys.length = cs.length ∧
        res = (pos + ws.sum, vals0 ++ ys) ∧
        ∀ (j : Nat) (c : Ty) (y : H.Val), cs[j]? = some c → ys[j]? = some y → F (pos + (ws.take j).sum) c = some y
  | [], pos, vals0, res, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], [], by simp, rfl, by simp, fun j c y hc => by simp at hc⟩
  | c :: cs, pos, vals0, res, h => by
    simp only [List.foldlM_cons] at h
    cases hx : F pos c with
    | none => simp [hx] at h
    | some x =>
      cases hcw : wordsOf structs' c with
      | none => simp [hx, hcw] at h
      | some cw =>
        simp only [hx, hcw, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        obtain ⟨ws', ys', hws', hlen, hres, hF⟩ := foldlM_read_inv cs (pos + cw) (vals0 ++ [x]) res h
        refine ⟨cw :: ws', x :: ys', by simp [List.mapM_cons, hcw, hws'], by simp [hlen], ?_, fun j c' y hc hy => ?_⟩
        · rw [hres]; simp [Nat.add_assoc]
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hy
            subst hc; subst hy
            simpa using hx
          | succ j =>
            have := hF j c' y (by simpa using hc) (by simpa using hy)
            simpa [Nat.add_assoc] using this

theorem cellsAll_combine {X : List H.MByte} :
    ∀ (ys : List H.Val) (ws : List Nat) (base : Nat), ys.length = ws.length → base ≤ X.length →
      (∀ (j : Nat) (y : H.Val) (wj : Nat), ys[j]? = some y → ws[j]? = some wj →
        CellsAt X y.cells (base + 32 * (ws.take j).sum) ∧ y.cells.length = 32 * wj) →
      CellsAt X (H.Val.cellsAll ys) base ∧ (H.Val.cellsAll ys).length = 32 * ws.sum
  | [], ws, base, hl, hb, _ => by
    obtain rfl : ws = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    exact ⟨by simpa [H.Val.cellsAll] using CellsAt.nil hb, by simp [H.Val.cellsAll]⟩
  | y :: ys, ws, base, hl, hb, h => by
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      obtain ⟨h0, hl0⟩ := h 0 y w rfl rfl
      simp only [List.take_zero, List.sum_nil, Nat.mul_zero, Nat.add_zero] at h0
      have hb' : base + 32 * w ≤ X.length := by
        obtain ⟨a, b⟩ := CellsAt.iff.mp h0
        omega
      obtain ⟨hc, hlen⟩ := cellsAll_combine ys ws (base + 32 * w) (by simpa using hl) hb' (fun j y' wj hy hw => by
        have := h (j + 1) y' wj (by simpa using hy) (by simpa using hw)
        simp only [List.take_succ_cons, List.sum_cons] at this
        refine ⟨?_, this.2⟩
        have e : base + 32 * (w + (ws.take j).sum) = base + 32 * w + 32 * (ws.take j).sum := by ring
        rw [e] at this
        exact this.1)
      refine ⟨?_, by simp [H.Val.cellsAll, hl0, hlen]; ring⟩
      simp only [H.Val.cellsAll]
      refine CellsAt.append h0 ?_
      rw [hl0]
      exact hc

/-- The cells of a field read from the parts of a lowered enum are a slice of the enum's cells, at the field's word. -/
theorem readWordVal_cells {structs' : List (String × List Ty)} {le : LoweredEnum}
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {X : H.Val} {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    (hfit : X.fitsIn structs' (.struct le.loweredName) = true) :
    ∀ (R word : Nat) (ty : Ty) (g : Nat) (y : H.Val) (m : Nat), g ≤ sizeFuel → Leaves structs' ty →
      allWords structs' R ty = true → H.sizeOf structs' g ty = some m → word + m / 32 ≤ (n - 32) / 32 →
      readWordVal structs' le (R + 1) word ty X = some y →
      CellsAt X.cells y.cells (32 + 32 * word) ∧ y.cells.length = m := by
  have hwt' : ∀ p ∈ le.parts, WordTy structs' p.2 := fun p hp => WordTy.of_wordType _ _ (hwt p hp)
  intro R
  induction R using Nat.strong_induction_on with
  | _ R ih =>
  intro word ty g y m hg hLv hAW hs hword hrd
  obtain ⟨w, hwo, hwpos⟩ := allWords_pos hAW
  have hwe : wordsOf structs' ty = some (m / 32) := wordsOf_eq hg hs
  rw [hwe] at hwo
  obtain rfl := Option.some.inj hwo
  have hw_lt : word < (n - 32) / 32 := by omega
  obtain ⟨p, hp⟩ := path_exists (ty := ty) hL hwt hcum hf hsz hw_lt
  obtain ⟨U, x, hex, hPT, hU, hcl⟩ := path_cells hL hwt' hcum hf hsz hfit hp hw_lt
  obtain ⟨U0, hPT0, hne, -, part, hpart, suf, hsuf⟩ := path_ty hL hp
  have hUU : U0 = U := PathTy.det hPT0 hPT
  subst hUU
  obtain ⟨i, hlast⟩ := hPT.last hne
  have hWU : WordTy structs' U0 := PathTy.wordTy hsuf (hwt' part hpart)
  have hxfit : x.fitsIn structs' U0 = true := extractPath_fitsIn hPT hfit hex
  unfold readWordVal at hrd
  have hm0 : ¬ (m / 32 == 0) = true := by simp; omega
  simp only [hwe, Option.bind_eq_bind, Option.bind_some, hm0, Bool.false_eq_true, ↓reduceIte, hp, hlast] at hrd
  by_cases hUt : (U0 == ty) = true
  · simp only [hUt, ↓reduceIte, hex] at hrd
    obtain rfl := Option.some.inj hrd
    have hUt' : U0 = ty := beq_iff_eq.mp hUt
    subst hUt'
    exact ⟨hcl, WordTy.cells_length hWU g m _ hs hxfit⟩
  · simp only [hUt, Bool.false_eq_true, ↓reduceIte] at hrd
    have hUne : U0 ≠ ty := fun h => hUt (by simp [h])
    cases hF : ty.fieldTys structs' with
    | none =>
      simp only [hF, hex, Option.bind_some] at hrd
      have hU' : U0.fieldTys structs' = none := by
        rcases hU with h | h
        · exact absurd h hUne
        · exact h
      cases hc : castWordVal x U0 ty with
      | none => simp [hc] at hrd
      | some y' =>
        simp only [hc, Option.filter] at hrd
        split at hrd
        · rename_i hy
          obtain rfl := Option.some.inj hrd
          have hy' : y'.cells = x.cells := by simpa using hy
          have hm32 : m = 32 := by
            rcases Leaves.scalar hLv hF with ⟨k, rfl, -⟩ | ⟨V, rfl⟩ <;> simp [H.sizeOf] at hs <;> omega
          have h32 : H.sizeOf structs' g U0 = some 32 := by
            rcases WordTy.leaf hWU hU' with rfl | ⟨V, rfl⟩ <;> simp [H.sizeOf]
          rw [hy']
          exact ⟨hcl, by rw [hm32]; exact WordTy.cells_length hWU g 32 _ h32 hxfit⟩
        · cases hrd
    | some children =>
      simp only [hF] at hrd
      cases R with
      | zero => simp [allWords, hwe, hF] at hAW
      | succ R' =>
        simp only [allWords, hwe, hF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hAW
        obtain ⟨-, hAWc⟩ := hAW
        cases g with
        | zero =>
          rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
        | succ g0 =>
          obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hF hs
          obtain ⟨ws, hws, hws'⟩ := mapM_wordsOf_of_sizeOf (by omega : g0 ≤ sizeFuel) children ss hss
          have hLc : ∀ c ∈ children, Leaves structs' c := by
            cases hLv with
            | int => simp [Ty.fieldTys] at hF
            | ptr U => simp [Ty.fieldTys] at hF
            | node h1 h2 => rw [hF] at h1; obtain rfl := Option.some.inj h1; exact h2
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrd
          obtain ⟨res, hfold, rfl⟩ := hrd
          obtain ⟨ws2, ys, hws2, hlen, rfl, hrel⟩ := foldlM_read_inv (structs' := structs')
            (F := fun pos c => readWordVal structs' le (R' + 1) pos c X) children word [] _ hfold
          rw [hws] at hws2
          obtain rfl := Option.some.inj hws2
          have hwl : ws.length = children.length := (getElem_of_mapM_some _ hws).1
          have hcomb := cellsAll_combine (X := X.cells) ys ws (32 + 32 * word) (by rw [hlen, hwl]) (by
            obtain ⟨a, b⟩ := CellsAt.iff.mp hcl
            omega) (fun j y' wj hy hwj => by
            have hjl : j < children.length := by
              have := (List.getElem?_eq_some_iff.mp hwj).1
              omega
            have hcj : children[j]? = some (children[j]'hjl) := List.getElem?_eq_getElem _
            obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hcj
            obtain ⟨wj', hwj', hwj''⟩ := mapM_getElem?_some hws hcj
            rw [hwj] at hwj''
            obtain rfl := Option.some.inj hwj''
            have hskw : sk = 32 * wj := wordsOf_mul (by omega) hsk hwj'
            have hb := take_sum_le ws j wj hwj
            obtain ⟨h1, h2⟩ := ih R' (by omega) (word + (ws.take j).sum) (children[j]'hjl) g0 y' sk (by omega)
              (hLc _ (List.mem_of_getElem? hcj)) (hAWc _ (List.mem_of_getElem? hcj)) hsk (by omega)
              (hrel j _ y' hcj hy)
            have e : 32 + 32 * (word + (ws.take j).sum) = 32 + 32 * word + 32 * (ws.take j).sum := by ring
            rw [e] at h1
            exact ⟨h1, by rw [h2, hskw]⟩)
          have hm : m = 32 * ws.sum := by omega
          refine ⟨?_, ?_⟩
          · simpa [H.Val.cells, List.nil_append] using hcomb.1
          · simp only [H.Val.cells, List.nil_append]
            rw [hcomb.2, hm]

end Fe.Sonatina.Stage3.Place.ObjLower
