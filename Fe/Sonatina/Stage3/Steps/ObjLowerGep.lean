import Fe.Sonatina.Stage3.Steps.ObjLowerSlice
import Fe.Sonatina.Stage3.Steps.ObjLowerWins

/-!
# The pointer to a payload word of a lowered enum (`s3/enumtier`, step 3)

`go_gep`: `gepOffset` of the path `LoweredEnum.path.go` reaches is the word's offset, `32 * (word - pos)` below the node it starts
from.  A field pointer (`fieldPtrG`) is the enum's pointer moved by it.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

theorem foldlM_sizeFuel_sum {structs' : List (String × List Ty)} {g : Nat} (hg : g ≤ sizeFuel) :
    ∀ (ts : List Ty) (ss : List Nat) (acc : Nat), ts.mapM (H.sizeOf structs' g) = some ss →
      ts.foldlM (fun (acc : Nat) t => (acc + ·) <$> H.sizeOf structs' sizeFuel t) acc = some (acc + ss.sum)
  | [], ss, acc, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | t :: ts, ss, acc, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss', rfl⟩ := h
    have h1 : H.sizeOf structs' sizeFuel t = some s := sizeOf_mono structs' g t s sizeFuel hg hs
    rw [List.foldlM_cons, h1]
    show List.foldlM _ (acc + s) ts = _
    rw [foldlM_sizeFuel_sum hg ts ss' _ hss']
    simp only [List.sum_cons]
    congr 1
    omega

theorem mapM_replicate_some {α : Type} {g : Ty → Option α} {e : Ty} {s : α} (hs : g e = some s) :
    ∀ (n : Nat) (ss : List α), (List.replicate n e).mapM g = some ss → ss = List.replicate n s
  | 0, ss, h => by simp at h; subst h; rfl
  | n + 1, ss, h => by
    simp only [List.replicate_succ, List.mapM_cons, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨ss', hss', rfl⟩ := h
    simp [mapM_replicate_some hs n ss' hss', List.replicate_succ]

theorem go_gep {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} {w : H.Val → Nat}
    (hw : ∀ b k, w (.int b k) = k) :
    ∀ (fuel pos : Nat) (node : Ty) (path p : List (Nat × Ty)),
      LoweredEnum.path.go structs' word ty fuel pos node path = some p →
      ∀ (f : Nat), f ≤ sizeFuel → ∀ (n : Nat), WordTy structs' node → H.sizeOf structs' f node = some n →
        pos ≤ word → word < pos + n / 32 →
        ∃ suf, p = path ++ suf ∧
          gepOffset structs' w node (suf.map fun q => H.Val.int 64 q.1) = some (32 * (word - pos))
  | 0, pos, node, path, p, h, f, hf, n, hW, hs, hpos, hword => by simp [LoweredEnum.path.go] at h
  | fuel + 1, pos, node, path, p, h, f, hf, n, hW, hs, hpos, hword => by
    rw [LoweredEnum.path.go] at h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, hnt⟩ := he
      exact ⟨[], by simp, by cases node <;> simp [gepOffset]⟩
    · cases hF : node.fieldTys structs' with
      | none =>
        simp only [hF] at h
        obtain rfl := Option.some.inj h
        have h32 := WordTy.leaf_size hW hF hs
        have : pos = word := by omega
        subst this
        exact ⟨[], by simp, by cases node <;> simp [gepOffset]⟩
      | some cs =>
        simp only [hF] at h
        cases hp : LoweredEnum.path.go.pick structs' word 0 pos cs with
        | none => simp [hp] at h
        | some r =>
          obtain ⟨i, pos', c⟩ := r
          simp only [hp] at h
          obtain ⟨k, ws, w0, hik, hk, hws, hpos', hwc, hle, hlt⟩ := pick_pos cs 0 pos hpos hp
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
            have hcW : WordTy structs' c := hWc c (List.mem_of_getElem? hk)
            obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hss hk
            have hskw : sk = 32 * w0 := wordsOf_mul (by omega) hsk hwc
            obtain ⟨suf, hp', hoff⟩ := go_gep hw fuel pos' c (path ++ [(k, c)]) p h f0 (by omega) sk hcW hsk hle
              (by rw [hskw]; omega)
            have hpre : (ss.take k).sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ (mapM_take hss k) hws
            refine ⟨(k, c) :: suf, by simpa using hp', ?_⟩
            rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩
            · have hlk : structs'.lookup nm = some cs := hF
              have hfold := foldlM_sizeFuel_sum (structs' := structs') (g := f0) (by omega) (cs.take k) (ss.take k) 0
                (mapM_take hss k)
              simp only [List.map_cons, gepOffset, hlk, hw, hk, hfold, hoff, Option.bind_some, Option.bind_eq_bind]
              congr 1
              omega
            · simp only [Ty.fieldTys, Option.some.injEq] at hF
              subst hF
              obtain ⟨-, rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? hk)
              simp only [H.sizeOf, Option.map_eq_some_iff] at hs
              obtain ⟨se, hse, -⟩ := hs
              have hss' := mapM_replicate_some hse kk ss hss
              have hse1 : H.sizeOf structs' sizeFuel c = some se := sizeOf_mono structs' f0 c se sizeFuel (by omega) hse
              have hpre' : (ss.take k).sum = k * se := by
                rw [hss', List.take_replicate]
                have : min k kk = k := by
                  have := (List.getElem?_eq_some_iff.mp hk).1
                  simp at this; omega
                simp [this]
              simp only [List.map_cons, gepOffset, hw, hse1, hoff, Option.bind_some, Option.bind_eq_bind]
              congr 1
              omega

/-- The offset of the pointer to a payload word of a lowered enum is `32 + 32 * word`. -/
theorem path_gep {structs' : List (String × List Ty)} {word : Nat} {ty : Ty} {le : LoweredEnum} {w : H.Val → Nat}
    (hw : ∀ b k, w (.int b k) = k)
    (hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2)))
    (hwt : ∀ p ∈ le.parts, WordTy structs' p.2) (hcum : partsCumulative structs' 0 le.parts = true)
    {f : Nat} (hf : f + 1 ≤ sizeFuel) {n : Nat}
    (hsz : H.sizeOf structs' (f + 1) (.struct le.loweredName) = some n)
    {p : List (Nat × Ty)} (hp : le.path structs' word ty = some p) (hword : word < (n - 32) / 32) :
    gepOffset structs' w (.ptr (.struct le.loweredName)) (.int 64 0 :: p.map fun q => H.Val.int 64 q.1) =
      some (32 + 32 * word) := by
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
    simp only [List.sum_cons] at hword
    have : (32 + sss.sum - 32) / 32 = ws.sum := by omega
    omega
  unfold LoweredEnum.path at hp
  try simp only at hp
  split at hp
  · cases hp
  · cases hp
  · rename_i part start node hpart hget
    obtain ⟨k, start', node', w0, hk, hgetk, hwn, h1, h2, h3⟩ := hcov word (by omega) hwtot
    rw [hk] at hpart hp
    simp only [Nat.add_sub_cancel] at hpart
    rw [hgetk] at hpart
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj hpart)
    subst e1 e2
    have hpk : (Ty.int le.tagBits :: le.parts.map (·.2))[k + 1]? = some node' := by simp [hgetk]
    have hpath' : LoweredEnum.path.go structs' word ty (sizeFuel + 2) start' node' [(k + 1, node')] = some p := hp
    obtain ⟨sk, hsk, -⟩ := mapM_getElem?_some hsss (k := k) (c := node') (by simp [hgetk])
    have hskw : sk = 32 * w0 := wordsOf_mul (by omega) hsk hwn
    obtain ⟨suf, hp', hoff⟩ := go_gep (word := word) (ty := ty) hw _ start' node' [(k + 1, node')] p hpath' f (by omega) sk
      (hwt _ (List.mem_of_getElem? hgetk)) hsk h1 (by rw [hskw]; omega)
    have hn : H.sizeOf structs' sizeFuel (.struct le.loweredName) = some (32 + sss.sum) :=
      sizeOf_mono structs' (f + 1) _ _ sizeFuel hf hsz
    have hfold := foldlM_sizeFuel_sum (structs' := structs') (g := f) (by omega) ((Ty.int le.tagBits :: le.parts.map (·.2)).take (k + 1))
      ((32 :: sss).take (k + 1)) 0 (mapM_take hss0 (k + 1))
    have hstart : start' = (ws.take k).sum := by simpa using h3
    have hpre : ((32 :: sss).take (k + 1)).sum = 32 + 32 * start' := by
      have := mapM_sizes_words (by omega : f ≤ sizeFuel) (le.parts.map (·.2)) sss ws hsss hws
      have h5 := mapM_sizes_words (by omega : f ≤ sizeFuel) ((le.parts.map (·.2)).take k) (sss.take k) (ws.take k)
        (mapM_take hsss k) (mapM_take hws k)
      simp [List.take_succ_cons, h5, hstart]
    rw [hp']
    simp only [List.cons_append, List.map_cons, List.nil_append]
    simp only [gepOffset, hn, hw, hL, hpk, hfold, hoff, Option.bind_some, Option.bind_eq_bind, Nat.zero_mul, Nat.zero_add]
    have hle : start' ≤ word := h1
    have hpre2 : (sss.take k).sum = 32 * start' := by simp at hpre; omega
    simp
    omega

end Fe.Sonatina.Stage3.Place.ObjLower
