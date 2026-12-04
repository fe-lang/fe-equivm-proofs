import Fe.Sonatina.Stage3.Steps.ConstDataRel

/-!
# The reference to a part of a constant (`s3/constdata`, stage 2)

`const.proj` and `const.index` give a reference to a field or an element of the data a reference points at; the output has the
address of the part, the address of the whole plus the words before the part.  Here the relation `ConstRel` passes from the
whole to the part:

- `words`, `encodeConstWords` and the fuel: the words of a part are those of the whole at less nesting, so at the full nesting too
  (`encodeConstWords_mono`), and a leaf has `32 * words` bytes (`encodeConstWords_words`);
- `evalConstPath_append`: a path is followed one reference at a time;
- `constRel_index`, `constRel_proj`: the element `k` of an array is `32 * w * k` bytes on (`w` its words), the field `k` of a struct is
  `32 * (fieldOff ..).2` bytes on, whether or not the part exists (an index past the array's length is `oob`);
- `constRel_root`: the reference to a whole global is at the symbol of the blob that holds its words.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Fe.Sonatina Fe.Sonatina.H

/-! ## Lists -/

theorem mapM_mono {α β : Type} (p q : α → Option β) (l : List α) (h : ∀ a ∈ l, ∀ b, p a = some b → q a = some b) :
    ∀ bs, l.mapM p = some bs → l.mapM q = some bs := by
  induction l with
  | nil => intro bs hb; exact hb
  | cons a l ih =>
    intro bs hb
    rw [List.mapM_cons] at hb ⊢
    cases hpa : p a with
    | none => simp [hpa] at hb
    | some b =>
      cases hl : l.mapM p with
      | none => simp [hpa, hl] at hb
      | some bs' =>
        simp [hpa, hl] at hb
        subst hb
        rw [h a (List.mem_cons_self ..) b hpa, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) bs' hl]
        rfl

/-- What `mapM` gives, element by element. -/
theorem mapM_getElem {α β : Type} (p : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM p = some bs →
      bs.length = l.length ∧ ∀ (j : Nat) (hj : j < l.length) (hj' : j < bs.length), p l[j] = some bs[j]
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun j hj => by simp at hj⟩
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    cases hpa : p a with
    | none => simp [hpa] at h
    | some b =>
      cases hl : l.mapM p with
      | none => simp [hpa, hl] at h
      | some bs' =>
        simp [hpa, hl] at h
        subst h
        obtain ⟨hlen, hj⟩ := mapM_getElem p l bs' hl
        refine ⟨by simp [hlen], fun j hj' hj'' => ?_⟩
        cases j with
        | zero => simpa using hpa
        | succ j => simpa using hj j (by simpa using hj') (by simpa using hj'')

theorem drop_length_add_append {α : Type} (a F : List α) (i : Nat) : (a ++ F).drop (a.length + i) = F.drop i := by
  simp

/-- The `k`-th of equally long lists, in their flattening. -/
theorem flatten_slice {α : Type} (n : Nat) :
    ∀ (bss : List (List α)), (∀ b ∈ bss, b.length = n) → ∀ (k : Nat) (hk : k < bss.length),
      ((bss.flatten).drop (n * k)).take n = bss[k]
  | [], _, k, hk => by simp at hk
  | b :: bss, h, k, hk => by
    have hb : b.length = n := h b (List.mem_cons_self ..)
    cases k with
    | zero =>
      rw [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero, ← hb, List.take_left]
    | succ k =>
      have hk' : k < bss.length := by simpa using hk
      have := flatten_slice n bss (fun x hx => h x (List.mem_cons_of_mem _ hx)) k hk'
      have hn : n * (k + 1) = b.length + n * k := by rw [hb, Nat.mul_succ, Nat.add_comm]
      rw [hn, List.flatten_cons, drop_length_add_append, List.getElem_cons_succ]
      exact this

/-- The `k`-th of any lists, in their flattening: after the lengths of those before it. -/
theorem flatten_slice' {α : Type} :
    ∀ (bss : List (List α)) (k : Nat) (hk : k < bss.length),
      ((bss.flatten).drop ((bss.take k).map List.length).sum).take (bss[k]).length = bss[k]
  | [], k, hk => by simp at hk
  | b :: bss, k, hk => by
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < bss.length := by simpa using hk
      have := flatten_slice' bss k hk'
      rw [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        drop_length_add_append]
      exact this

/-! ## The words of a constant, at more nesting -/

/-- The words at less nesting are the words at more. -/
theorem encodeConstWords_succ (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (bs : List UInt8),
      encodeConstWords structs f ty init = some bs → encodeConstWords structs (f + 1) ty init = some bs := by
  intro f
  induction f with
  | zero =>
    intro ty init bs h
    cases ty <;> cases init <;> simp_all [encodeConstWords]
  | succ f ih =>
    intro ty init bs h
    cases ty with
    | int bits => cases init <;> simp_all [encodeConstWords]
    | array e len =>
      cases init with
      | array items =>
        simp only [encodeConstWords] at h ⊢
        split at h
        · next hl =>
          rw [if_pos hl]
          simp only [Functor.map, Option.map_eq_some_iff] at h ⊢
          obtain ⟨bss, hbss, rfl⟩ := h
          exact ⟨bss, mapM_mono _ _ items (fun a _ b hb => ih e a b hb) bss hbss, rfl⟩
        · cases h
      | _ => simp [encodeConstWords] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [encodeConstWords] at h ⊢
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then
            ((tys.zip fields).mapM fun p => encodeConstWords structs f p.1 p.2).map List.flatten else none) = some bs at h
          change (if (tys.length == fields.length) = true then
            ((tys.zip fields).mapM fun p => encodeConstWords structs (f + 1) p.1 p.2).map List.flatten else none) = some bs
          split at h
          · next hl =>
            rw [if_pos hl]
            simp only [Functor.map, Option.map_eq_some_iff] at h ⊢
            obtain ⟨bss, hbss, rfl⟩ := h
            exact ⟨bss, mapM_mono _ _ _ (fun a _ b hb => ih a.1 a.2 b hb) bss hbss, rfl⟩
          · cases h
      | _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h


theorem sum_map_mul (ws : List Nat) (c : Nat) : (ws.map (c * ·)).sum = c * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [Nat.mul_add, ih]

/-- The lengths of the words of fields, from the words of their types. -/
theorem encode_lengths (structs : List (String × List Ty)) (f f' : Nat)
    (ih : ∀ (ty : Ty) (init : GInit) (bs : List UInt8) (w : Nat), encodeConstWords structs f ty init = some bs →
      words structs f' ty = some w → bs.length = 32 * w) :
    ∀ (tys : List Ty) (fields : List GInit) (bss : List (List UInt8)) (ws : List Nat),
      tys.length = fields.length → (tys.zip fields).mapM (fun p => encodeConstWords structs f p.1 p.2) = some bss →
      tys.mapM (words structs f') = some ws → bss.map List.length = ws.map (32 * ·)
  | [], fields, bss, ws, hl, hm, hw => by
    cases fields with
    | cons _ _ => simp at hl
    | nil =>
      simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm hw
      subst hm hw
      rfl
  | t :: tys, fields, bss, ws, hl, hm, hw => by
    cases fields with
    | nil => simp at hl
    | cons g fields =>
      rw [List.zip_cons_cons, List.mapM_cons] at hm
      rw [List.mapM_cons] at hw
      cases he : encodeConstWords structs f t g with
      | none => simp [he] at hm
      | some b =>
        cases hr : (tys.zip fields).mapM (fun p => encodeConstWords structs f p.1 p.2) with
        | none => simp [he, hr] at hm
        | some bs' =>
          simp [he, hr] at hm
          subst hm
          cases hwt : words structs f' t with
          | none => simp [hwt] at hw
          | some w =>
            cases hws : tys.mapM (words structs f') with
            | none => simp [hwt, hws] at hw
            | some ws' =>
              simp [hwt, hws] at hw
              subst hw
              have := encode_lengths structs f f' ih tys fields bs' ws' (by simpa using hl) hr hws
              simp [ih t g b w he hwt, this]

/-- A leaf has `32 * w` bytes, `w` the words of its type (at the same nesting or more). -/
theorem encodeConstWords_len (structs : List (String × List Ty)) :
    ∀ (f f' : Nat) (ty : Ty) (init : GInit) (bs : List UInt8) (w : Nat),
      encodeConstWords structs f ty init = some bs → f ≤ f' → words structs f' ty = some w → bs.length = 32 * w := by
  intro f
  induction f with
  | zero =>
    intro f' ty init bs w h _ hw
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [encodeConstWords] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have : words structs f' (.int bits) = some 1 := by cases f' <;> simp [words]
          rw [this] at hw
          simp only [Option.some.injEq] at hw
          subst hw
          simp [toList_length, wordBytes_size]
        · cases h
      | _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h
  | succ f ih =>
    intro f' ty init bs w h hf hw
    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
    have hf'' : f ≤ f'' := by omega
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        simp only [encodeConstWords] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp only [words, Option.some.injEq] at hw
          subst hw
          simp [toList_length, wordBytes_size]
        · cases h
      | _ => simp [encodeConstWords] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [encodeConstWords] at h
        split at h
        · next hl =>
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨bss, hbss, rfl⟩ := h
          simp only [words, Option.map_eq_some_iff] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          obtain ⟨hlen, hj⟩ := mapM_getElem _ items bss hbss
          have hall : ∀ b ∈ bss, b.length = 32 * w' := by
            intro b hb
            obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hb
            exact ih f'' e items[j] _ w' (hj j (by omega) hjl) hf'' hw'
          rw [List.length_flatten, List.map_congr_left hall, List.map_const', List.sum_replicate, hlen]
          have := beq_iff_eq.mp hl
          simp [this, Nat.mul_left_comm]
        · cases h
      | _ => simp [encodeConstWords] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [encodeConstWords] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then
            ((tys.zip fields).mapM fun p => encodeConstWords structs f p.1 p.2).map List.flatten else none) = some bs at h
          split at h
          · next hl =>
            simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨bss, hbss, rfl⟩ := h
            simp only [words, hs, Option.bind_some] at hw
            cases hm : tys.mapM (words structs f'') with
            | none => simp [hm] at hw
            | some ws =>
              simp [hm] at hw
              subst hw
              have hl' : tys.length = fields.length := beq_iff_eq.mp hl
              have := encode_lengths structs f f'' (fun t i b w h hw => ih f'' t i b w h hf'' hw) tys fields bss ws hl' hbss hm
              rw [List.length_flatten, this, sum_map_mul]
          · cases h
      | _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h


/-! ## A path, one reference at a time -/

/-- Follow `g` from where a path ends. -/
def _root_.Fe.Sonatina.H.CPathRes.andThen (r : CPathRes) (g : Ty → GInit → CPathRes) : CPathRes :=
  match r with
  | .ok t i => g t i
  | .oob => .oob
  | .invalid => .invalid

theorem evalConstPath_append (structs : List (String × List Ty)) :
    ∀ (p q : List Nat) (ty : Ty) (init : GInit),
      evalConstPath structs ty init (p ++ q) =
        (evalConstPath structs ty init p).andThen (fun t i => evalConstPath structs t i q)
  | [], q, ty, init => by simp [evalConstPath, CPathRes.andThen]
  | k :: p, q, ty, init => by
    cases ty with
    | struct name =>
      cases init with
      | struct fields =>
        simp only [List.cons_append, evalConstPath]
        cases structs.lookup name with
        | none => rfl
        | some ftys =>
          simp only
          cases ftys[k]? with
          | none => rfl
          | some fty =>
            cases fields[k]? with
            | none => rfl
            | some finit => exact evalConstPath_append structs p q fty finit
      | _ => rfl
    | array e len =>
      cases init with
      | array items =>
        simp only [List.cons_append, evalConstPath]
        split
        · rfl
        · split
          · exact evalConstPath_append structs p q e _
          · rfl
      | _ => rfl
    | _ => cases init <;> rfl

/-! ## Slices -/

theorem flatten_length_const {α : Type} (n : Nat) (bss : List (List α)) (h : ∀ b ∈ bss, b.length = n) :
    bss.flatten.length = n * bss.length := by
  rw [List.length_flatten, List.map_congr_left h, List.map_const', List.sum_replicate, Nat.mul_comm]
  rfl

/-- A slice of a slice. -/
theorem slice_slice {α : Type} (L F x : List α) (r m n : Nat) (h : (L.drop r).take F.length = F)
    (hx : (F.drop m).take n = x) (hmn : m + n ≤ F.length) : (L.drop (r + m)).take n = x := by
  rw [← hx, ← h, List.drop_take, List.take_take, List.drop_drop]
  have : min n (F.length - m) = n := by omega
  rw [this]

/-! ## The reference to an element, and to a field -/

/-- The element `k` of an array, `w` the words of an element: `32 * w * k` bytes on, past the array's length too (the relation then
    excuses everything: a load there is `ub`). -/
theorem constRel_index {c' c : H.Ctx} {e : Ty} {len : Nat} {g : String} {path : List Nat} {addr w : Nat}
    (hrel : ConstRel c' c (.array e len) g path addr) (hw : words c.structs sizeFuel e = some w) (k : Nat) :
    ConstRel c' c e g (path ++ [k]) ((addr + 32 * w * k) % 2 ^ 256) := by
  obtain ⟨-, gl, hgl, hres⟩ := hrel
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), gl, hgl, ?_⟩
  rw [evalConstPath_append]
  cases hp : evalConstPath c.structs gl.ty gl.init path with
  | oob => trivial
  | invalid => rw [hp] at hres; exact hres.elim
  | ok ty' init' =>
    rw [hp] at hres
    obtain ⟨hty, blob, hblob, off, N, rel, bs, leaf, hsym, hoff, hbs, hsz, hleaf, hrelN, haddr, hbytes⟩ := hres
    subst hty
    cases init' with
    | int _ => simp [sizeFuel, encodeConstWords] at hleaf
    | struct _ => simp [sizeFuel, encodeConstWords] at hleaf
    | array items =>
      have hleaf' : (if items.length == len then ((items.mapM (encodeConstWords c.structs 63 e)).map List.flatten)
          else none) = some leaf := hleaf
      split at hleaf'
      swap
      · cases hleaf'
      next hl =>
      have hlen : items.length = len := beq_iff_eq.mp hl
      simp only [Functor.map, Option.map_eq_some_iff] at hleaf'
      obtain ⟨bss, hbss, rfl⟩ := hleaf'
      obtain ⟨hbl, hj⟩ := mapM_getElem _ items bss hbss
      have hall : ∀ b ∈ bss, b.length = 32 * w := by
        intro b hb
        obtain ⟨j, hjl, rfl⟩ := List.getElem_of_mem hb
        exact encodeConstWords_len c.structs 63 sizeFuel e items[j] _ w (hj j (by omega) hjl) (by decide) hw
      simp only [CPathRes.andThen, evalConstPath]
      rw [if_neg (by simp [hlen])]
      by_cases hk : k < items.length
      · rw [dif_pos hk]
        have hk' : k < bss.length := by omega
        have hflat := flatten_length_const (32 * w) bss hall
        have hb1 : 32 * w * (k + 1) ≤ 32 * w * bss.length := Nat.mul_le_mul_left _ hk'
        have hb2 : 32 * w * (k + 1) = 32 * w * k + 32 * w := Nat.mul_succ ..
        have hlk : bss[k].length = 32 * w := hall _ (List.getElem_mem hk')
        refine ⟨rfl, blob, hblob, off, N, rel + 32 * w * k, bs, bss[k], hsym, hoff, hbs, hsz, ?_, ?_, ?_, ?_⟩
        · exact encodeConstWords_succ c.structs 63 e items[k] _ (hj k hk hk')
        · omega
        · rw [haddr, ← Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
        · refine slice_slice _ _ _ rel (32 * w * k) bss[k].length hbytes ?_ (by omega)
          rw [hlk]
          exact flatten_slice (32 * w) bss hall k hk'
      · rw [dif_neg hk]
        trivial

/-- The field `k` of a struct, `wo` the words before it: `32 * wo` bytes on. -/
theorem constRel_proj {c' c : H.Ctx} {name : String} {fty : Ty} {wo : Nat} {g : String} {path : List Nat} {addr k : Nat}
    (hrel : ConstRel c' c (.struct name) g path addr) (hf : fieldOff c.structs name k = some (fty, wo)) :
    ConstRel c' c fty g (path ++ [k]) ((addr + 32 * wo) % 2 ^ 256) := by
  obtain ⟨-, gl, hgl, hres⟩ := hrel
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), gl, hgl, ?_⟩
  rw [evalConstPath_append]
  cases hp : evalConstPath c.structs gl.ty gl.init path with
  | oob => trivial
  | invalid => rw [hp] at hres; exact hres.elim
  | ok ty' init' =>
    rw [hp] at hres
    obtain ⟨hty, blob, hblob, off, N, rel, bs, leaf, hsym, hoff, hbs, hsz, hleaf, hrelN, haddr, hbytes⟩ := hres
    subst hty
    cases init' with
    | int _ => simp [sizeFuel, encodeConstWords] at hleaf
    | array _ => simp [sizeFuel, encodeConstWords] at hleaf
    | struct fields =>
      unfold fieldOff at hf
      simp [Option.bind_eq_some_iff] at hf
      obtain ⟨tys, hs, hfty, ws, hm, hwo⟩ := hf
      subst hwo
      have hleaf' : (do
          let tys ← c.structs.lookup name
          if tys.length == fields.length then
            ((tys.zip fields).mapM fun p => encodeConstWords c.structs 63 p.1 p.2).map List.flatten
          else none) = some leaf := hleaf
      rw [hs] at hleaf'
      change (if (tys.length == fields.length) = true then
        ((tys.zip fields).mapM fun p => encodeConstWords c.structs 63 p.1 p.2).map List.flatten else none) = some leaf at hleaf'
      split at hleaf'
      swap
      · cases hleaf'
      next hl =>
      have hl' : tys.length = fields.length := beq_iff_eq.mp hl
      simp only [Functor.map, Option.map_eq_some_iff] at hleaf'
      obtain ⟨bss, hbss, rfl⟩ := hleaf'
      obtain ⟨hbl, hj⟩ := mapM_getElem _ _ bss hbss
      have hkt : k < tys.length := (List.getElem?_eq_some_iff.mp hfty).1
      have hkf : k < fields.length := hl' ▸ hkt
      have hkb : k < bss.length := by simp [hbl, hl']; omega
      have hfk : fields[k]? = some fields[k] := List.getElem?_eq_getElem hkf
      have hz : (tys.zip fields)[k]'(by simp [hl']; omega) = (tys[k], fields[k]) := by simp
      have hbk : encodeConstWords c.structs 63 fty fields[k] = some bss[k] := by
        have := hj k (by simp [hl']; omega) hkb
        rw [hz] at this
        have hg : tys[k] = fty := by simpa [List.getElem?_eq_getElem hkt] using hfty
        rw [hg] at this
        exact this
      -- the words before the field
      obtain ⟨hwl, hwj⟩ := mapM_getElem _ _ ws hm
      have hlen_take : (tys.take k).length = k := by simp [List.length_take]; omega
      have hsum : ((bss.take k).map List.length).sum = 32 * ws.sum := by
        rw [← sum_map_mul]
        congr 1
        apply List.ext_getElem
        · simp [hwl, hlen_take, List.length_take]; omega
        · intro j h1 h2
          have hjw : j < ws.length := by simpa using h2
          have hjk : j < k := by omega
          have hjt : j < tys.length := by omega
          have hjb : j < bss.length := by omega
          have hw1 := hwj j (by simp [hlen_take]; omega) (by omega)
          simp only [List.getElem_take] at hw1
          have hj1 := hj j (by simp [hl']; omega) hjb
          have hz1 : (tys.zip fields)[j]'(by simp [hl']; omega) = (tys[j], fields[j]'(by omega)) := by simp
          rw [hz1] at hj1
          simp only [List.getElem_map, List.getElem_take]
          exact encodeConstWords_len c.structs 63 sizeFuel tys[j] _ _ _ hj1 (by decide) hw1
      have hsl := flatten_slice' bss k hkb
      have hpre : ((bss.take k).map List.length).sum ≤ bss.flatten.length := by
        rw [List.length_flatten]
        have := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop k bss)
        simp only [List.map_append, List.sum_append] at this
        omega
      rw [hsum] at hsl hpre
      have hlen' : 32 * ws.sum + bss[k].length ≤ bss.flatten.length := by
        have := congrArg List.length hsl
        simp only [List.length_take, List.length_drop] at this
        omega
      simp only [CPathRes.andThen, evalConstPath, hs, hfty, hfk]
      refine ⟨trivial, blob, hblob, off, N, rel + 32 * ws.sum, bs, bss[k], hsym, hoff, hbs, hsz, ?_, ?_, ?_, ?_⟩
      · exact encodeConstWords_succ c.structs 63 fty fields[k] _ hbk
      · omega
      · rw [haddr, ← Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
      · exact slice_slice _ _ _ rel _ _ hbytes hsl hlen'

/-- The reference to a whole global is at the symbol of the blob that holds its words. -/
theorem constRel_root {c' c : H.Ctx} {gl : HGlobal} {g : String} (hgl : c.global? g = some gl) {blob : HGlobal}
    (hblob : blob ∈ c'.globals) {off N : Nat} (hsym : c'.symbol blob.name = some (off, N)) (hoff : off + N < 2 ^ 256)
    {bs : ByteArray} (hbs : encodeGlobal c'.structs blob.ty blob.init = some bs) (hsz : bs.size = N)
    (hw : encodeConstWords c.structs sizeFuel gl.ty gl.init = some bs.data.toList) :
    ConstRel c' c gl.ty g [] off := by
  refine ⟨by omega, gl, hgl, ?_⟩
  have he : evalConstPath c.structs gl.ty gl.init [] = .ok gl.ty gl.init := rfl
  rw [he]
  refine ⟨rfl, blob, hblob, off, N, 0, bs, bs.data.toList, hsym, hoff, hbs, hsz, hw, ?_, by omega, ?_⟩
  · simp [← hsz, ByteArray.size_data]
  · simp

end Fe.Sonatina.Stage3.Place.ConstData
