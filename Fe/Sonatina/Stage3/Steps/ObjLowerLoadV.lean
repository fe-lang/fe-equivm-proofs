import Fe.Sonatina.Stage3.Steps.ObjLowerSizes
import Fe.Sonatina.Stage3.Steps.ObjLowerWordLoad
import Fe.Sonatina.Cfg.ObjFragFit
import Fe.Sonatina.Cfg.ObjPoison
import Fe.Sonatina.Stage3.Steps.ObjLowerLoadVSeq

/-!
# The output's load of a lowered enum (`s3/enumtier`, step 2)

`loadTy_of_loadV`: if the input loads a value of type `T` (`State.loadV`), the output loads the lowered type from the related
state, and the two are related by `VT`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Fe.Sonatina Fe.Sonatina.H

/-- A load at `i256` or a pointer succeeds in a state with no poison and no out-of-range fragment. -/
theorem load_isSome {st : H.State} (hpf : st.PoisonFree) (hff : st.FragFit) (b off : Nat) {ty : Ty}
    (hty : ty = .int 256 ∨ ∃ V, ty = .ptr V) : ∃ v, st.load b off ty = some v := by
  rw [State.PoisonFree.load hpf]
  have hfit := hff.cellsAt b off 32
  have hlt := uInt256OfByteArray_toNat_lt ⟨((st.cellsAt b off 32).map (·.valD st.addrOf)).toArray⟩
  rcases hf : fragsOf (st.cellsAt b off 32) with _ | ⟨b', o'⟩
  · rcases hty with rfl | ⟨V, rfl⟩
    · simp only [hf]; exact ⟨_, if_pos hlt⟩
    · simp only [hf]; exact ⟨_, rfl⟩
  · have hc := fragsOf_some hf
    have hmem : MByte.frag b' o' ⟨0, by decide⟩ ∈ st.cellsAt b off 32 := by
      rw [hc]; exact List.mem_map.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, rfl⟩
    have ho : o' < 2 ^ 256 := hfit _ hmem
    rcases hty with rfl | ⟨V, rfl⟩ <;> simp only [hf] <;> exact ⟨_, if_pos ho⟩

/-- A word type loads from a state with no poison and no out-of-range fragment, wherever it is. -/
theorem loadTy_isSome {structs' : List (String × List Ty)} {st' : H.State} (hpf : st'.PoisonFree)
    (hff : st'.FragFit) {b : Nat} :
    ∀ (f : Nat) (T : Ty), WordTy structs' T → (∃ n, H.sizeOf structs' f T = some n) → ∀ o : Nat,
      ∃ v m, st'.loadTy structs' b f o T = some (v, m) := by
  intro f
  induction f with
  | zero =>
    intro T hW hs o
    cases hW with
    | int =>
      obtain ⟨v, hv⟩ := load_isSome hpf hff b o (ty := .int 256) (Or.inl rfl)
      exact ⟨v, 32, by simp [State.loadTy, hv]⟩
    | ptr U =>
      obtain ⟨v, hv⟩ := load_isSome hpf hff b o (ty := .ptr U) (Or.inr ⟨U, rfl⟩)
      exact ⟨v, 32, by simp [State.loadTy, hv]⟩
    | node hF _ =>
      obtain ⟨n, hs⟩ := hs
      rcases Ty.fieldTys_cases hF with ⟨nm, rfl⟩ | ⟨e, kk, rfl⟩ <;> simp [H.sizeOf] at hs
  | succ f ih =>
    intro T hW hs o
    cases hW with
    | int =>
      obtain ⟨v, hv⟩ := load_isSome hpf hff b o (ty := .int 256) (Or.inl rfl)
      exact ⟨v, 32, by simp [State.loadTy, hv]⟩
    | ptr U =>
      obtain ⟨v, hv⟩ := load_isSome hpf hff b o (ty := .ptr U) (Or.inr ⟨U, rfl⟩)
      exact ⟨v, 32, by simp [State.loadTy, hv]⟩
    | @node _ cs hF hc =>
      obtain ⟨n, hs⟩ := hs
      obtain ⟨ss, hss, -⟩ := sizeOf_agg_inv hF hs
      have hseq : ∀ (cs : List Ty) (ss : List Nat), (∀ c ∈ cs, WordTy structs' c) →
          cs.mapM (H.sizeOf structs' f) = some ss → ∀ o : Nat, ∃ vs ms, LoadSeq structs' st' b f o cs vs ms := by
        intro cs
        induction cs with
        | nil => intro ss _ _ o; exact ⟨[], [], .nil⟩
        | cons c cs ihc =>
          intro ss hW hss o
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hss
          obtain ⟨s, hs, ss', hss', rfl⟩ := hss
          obtain ⟨v, m, hv⟩ := ih c (hW c (List.mem_cons_self ..)) ⟨s, hs⟩ o
          obtain ⟨vs, ms, hrest⟩ := ihc ss' (fun c' hc' => hW c' (List.mem_cons_of_mem _ hc')) hss' (o + m)
          exact ⟨v :: vs, m :: ms, .cons hv hrest⟩
      obtain ⟨vs, ms, hs'⟩ := hseq cs ss hc hss o
      exact ⟨.agg vs, ms.sum, State.loadTy_agg_of hF hs'⟩

theorem Ty.live_children {structs : List (String × List Ty)} {em : EnumMap} {dead : List String} {f : Nat}
    {T : Ty} {tys : List Ty} (hF : T.fieldTys structs = some tys) (h : Ty.live structs em dead (f + 1) T = true) :
    ∀ x ∈ tys, Ty.live structs em dead f x = true := by
  cases T with
  | struct nm =>
    simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨-, hm⟩ := h
    have hl : structs.lookup nm = some tys := hF
    rw [hl] at hm
    exact fun x hx => List.all_eq_true.mp hm x hx
  | array e k =>
    simp only [Ty.fieldTys, Option.some.injEq] at hF
    subst hF
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    simpa [Ty.live] using h
  | _ => simp [Ty.fieldTys] at hF

theorem Ty.vType_children {structs : List (String × List Ty)} {f : Nat} {T : Ty} {tys : List Ty}
    (hF : T.fieldTys structs = some tys) (h : Ty.vType structs (f + 1) T = true) :
    ∀ x ∈ tys, Ty.vType structs f x = true := by
  cases T with
  | struct nm =>
    have hl : structs.lookup nm = some tys := hF
    simp only [Ty.vType, hl, List.all_eq_true] at h
    exact h
  | array e k =>
    simp only [Ty.fieldTys, Option.some.injEq] at hF
    subst hF
    intro x hx
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hx
    simpa [Ty.vType] using h
  | _ => simp [Ty.fieldTys] at hF

/-- The input's loads of the fields of an aggregate give the output's, related. -/
theorem seq_lower {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {st' st : H.State} {b f : Nat}
    {dead : List String}
    (ih : ∀ (T : Ty) (o : Nat) (v : H.Val) (n : Nat), Ty.live c.structs em dead f T = true →
      Ty.vType c.structs f T = true → H.sizeOf c.structs f T = some n → st.loadV c.structs b f o T = some (v, n) →
      ∃ v', st'.loadTy c'.structs b f o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v) :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadVSeq c.structs st b f o tys vs ms →
      ∀ {ss : List Nat}, tys.mapM (H.sizeOf c.structs f) = some ss →
      (∀ t ∈ tys, Ty.live c.structs em dead f t = true ∧ Ty.vType c.structs f t = true) →
      ms = ss ∧ ∃ vs', H.LoadSeq c'.structs st' b f o (tys.map (lowerTyE em)) vs' ms ∧ vs'.length = vs.length ∧
        ∀ (j : Nat) (ty : Ty) (x x' : H.Val), tys[j]? = some ty → vs[j]? = some x → vs'[j]? = some x' →
          VT c' c em les ty x' x
  | _, _, _, _, .nil, ss, hss, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hss
    subst hss
    exact ⟨rfl, [], .nil, rfl, fun j ty x x' h => by simp at h⟩
  | _, _, _, _, .cons (t := t) (v := v) (m := m) h1 h2, ss, hss, hlv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
    obtain ⟨s, hs, ss', hss', rfl⟩ := hss
    have hm : m = s := State.loadV_size c.structs st b f t _ v m s h1 hs
    subst hm
    obtain ⟨v', hv', hvt⟩ := ih t _ v m (hlv t (List.mem_cons_self ..)).1 (hlv t (List.mem_cons_self ..)).2 hs h1
    obtain ⟨hms, vs', hseq, hlen, hrel⟩ := seq_lower ih h2 hss' (fun t' ht' => hlv t' (List.mem_cons_of_mem _ ht'))
    refine ⟨by rw [hms], v' :: vs', .cons hv' hseq, by simp [hlen], fun j ty x x' hj hx hx' => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx hx'
      subst hj; subst hx; subst hx'; exact hvt
    | succ j => exact hrel j ty x x' (by simpa using hj) (by simpa using hx) (by simpa using hx')

theorem LoadVSeq.length {structs : List (String × List Ty)} {st : H.State} {b f : Nat} :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadVSeq structs st b f o tys vs ms →
      vs.length = tys.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ h => by simp [LoadVSeq.length h]

theorem lower_fieldTys {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {f : Nat} {T : Ty} {tys : List Ty}
    (hF : T.fieldTys c.structs = some tys) (hl : Ty.live c.structs em dead (f + 1) T = true) :
    (lowerTyE em T).fieldTys c'.structs = some (tys.map (lowerTyE em)) := by
  cases T with
  | struct nm =>
    simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨hd, he⟩, -⟩ := hl
    have := hT.lower nm tys hF (by simpa using he) (by simpa using hd)
    simpa [lowerTyE, Ty.fieldTys] using this
  | array e k =>
    simp only [Ty.fieldTys, Option.some.injEq] at hF
    subst hF
    simp [lowerTyE, Ty.fieldTys, List.map_replicate]
  | _ => simp [Ty.fieldTys] at hF

theorem load_ptr_irrel (st : H.State) (b o : Nat) (U V : Ty) : st.load b o (.ptr U) = st.load b o (.ptr V) := by
  unfold State.load
  dsimp only
  cases hm : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => rfl
  | some bs =>
    dsimp only
    cases hf : fragsOf (st.cellsAt b o 32) with
    | none => rfl
    | some p => obtain ⟨b', o'⟩ := p; rfl

theorem load_objRef_ptr (st : H.State) (b o : Nat) (U V : Ty) : st.load b o (.objRef U) = st.load b o (.ptr V) := by
  unfold State.load
  dsimp only
  cases hm : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => rfl
  | some bs =>
    dsimp only
    cases hf : fragsOf (st.cellsAt b o 32) with
    | none => rfl
    | some p => obtain ⟨b', o'⟩ := p; rfl

theorem leaf_case {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {st' st : H.State} (hP : H.StP st' st)
    {b fuel o : Nat} {T : Ty} {v : H.Val} {n : Nat}
    (hT : (∃ k, T = .int k) ∨ (∃ U, T = .ptr U) ∨ ∃ U, T = .objRef U)
    (h : st.loadV c.structs b fuel o T = some (v, n)) :
    ∃ v', st'.loadTy c'.structs b fuel o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v := by
  rcases hT with ⟨k, rfl⟩ | ⟨U, rfl⟩ | ⟨U, rfl⟩
  · simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v0, hv0, rfl, rfl⟩ := h
      exact ⟨v0, by simp only [lowerTyE, State.loadTy]; rw [hP.load hv0]; rfl, .int k v0⟩
    · cases h
  · simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v0, hv0, rfl, rfl⟩ := h
      refine ⟨v0, ?_, .ptr U v0⟩
      simp only [lowerTyE, State.loadTy]
      rw [load_ptr_irrel st' b o (lowerTyE em U) U, hP.load hv0]; rfl
    · cases h
  · simp only [State.loadV] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨v0, hv0, rfl, rfl⟩ := h
      refine ⟨v0, ?_, .objRef U (Or.inl rfl)⟩
      simp only [lowerTyE, State.loadTy]
      rw [← load_objRef_ptr st' b o U (lowerTyE em U), hP.load hv0]; rfl
    · cases h

theorem Leaves_of_WordTy {structs' : List (String × List Ty)} : ∀ {T : Ty}, WordTy structs' T → Leaves structs' T
  | _, .int => .int 256 (by decide)
  | _, .ptr U => .ptr U
  | _, .node h1 h2 => .node h1 fun c hc => Leaves_of_WordTy (h2 c hc)

/-- A load of the cells of a word at an integer type has that type's width. -/
theorem load_int_bits {st : H.State} {b o n bits t : Nat} (h : st.load b o (.int n) = some (.int bits t)) :
    bits = n := by
  unfold State.load at h
  dsimp only at h
  cases hm : (st.cellsAt b o 32).mapM (fun c : MByte => c.val? st.addrOf) with
  | none => simp [hm] at h
  | some bs =>
    simp only [hm] at h
    cases hf : fragsOf (st.cellsAt b o 32) with
    | none =>
      simp only [hf] at h
      split at h <;> first | (split at h <;> simp_all) | simp_all
    | some p =>
      obtain ⟨b', o'⟩ := p
      simp only [hf] at h
      split at h <;> simp_all <;> split at h <;> simp_all

theorem loadSeq_exists {structs' : List (String × List Ty)} {st' : H.State} (hpf : st'.PoisonFree) (hff : st'.FragFit)
    {b f : Nat} : ∀ (cs : List Ty) (ss : List Nat), (∀ c ∈ cs, WordTy structs' c) →
      cs.mapM (H.sizeOf structs' f) = some ss → ∀ o : Nat, ∃ vs ms, H.LoadSeq structs' st' b f o cs vs ms := by
  intro cs
  induction cs with
  | nil => intro ss _ _ o; exact ⟨[], [], .nil⟩
  | cons c cs ihc =>
    intro ss hW hss o
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
    obtain ⟨s, hs, ss', hss', rfl⟩ := hss
    obtain ⟨v, m, hv⟩ := loadTy_isSome hpf hff f c (hW c (List.mem_cons_self ..)) ⟨s, hs⟩ o
    obtain ⟨vs, ms, hrest⟩ := ihc ss' (fun c' hc' => hW c' (List.mem_cons_of_mem _ hc')) hss' (o + m)
    exact ⟨v :: vs, m :: ms, .cons hv hrest⟩

theorem Leaves_lowerTyE {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) :
    ∀ (f : Nat) (T : Ty), Ty.live c.structs em dead f T = true → Ty.vType c.structs f T = true →
      Leaves c'.structs (lowerTyE em T)
  | _, .int k, _, hv => by
    simp only [Ty.vType] at hv
    exact .int k hv
  | _, .ptr U, _, _ => .ptr _
  | _, .objRef U, _, _ => .ptr _
  | f, .unit, _, hv => by cases f <;> simp [Ty.vType] at hv
  | f, .constRef U, _, hv => by cases f <;> simp [Ty.vType] at hv
  | 0, .array _ _, hl, _ | 0, .struct _, hl, _ | 0, .enum _, hl, _ => by simp [Ty.live] at hl
  | f + 1, .array e k, hl, hv => by
    have hF : (Ty.array e k).fieldTys c.structs = some (List.replicate k e) := rfl
    have hlow := lower_fieldTys hT hF hl
    refine .node hlow fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Leaves_lowerTyE hT f y (Ty.live_children hF hl y hy) (Ty.vType_children hF hv y hy)
  | f + 1, .struct nm, hl, hv => by
    cases hlk : c.structs.lookup nm with
    | none => simp [Ty.live, hlk] at hl
    | some tys =>
      have hF : (Ty.struct nm).fieldTys c.structs = some tys := hlk
      have hlow := lower_fieldTys hT hF hl
      refine .node hlow fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Leaves_lowerTyE hT f y (Ty.live_children hF hl y hy) (Ty.vType_children hF hv y hy)
  | f + 1, .enum E, hl, hv => by
    simp only [Ty.live, Bool.and_eq_true] at hl
    obtain ⟨hlk, -⟩ := hl
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hlk
    obtain ⟨le, hle, hE, hL'⟩ := hT.layouts E L hL
    have spec := hT.enums le hle
    subst hE
    simp only [lowerTyE, hL]
    rw [← hL']
    have htab : (Ty.struct le.loweredName).fieldTys c'.structs = some (.int le.tagBits :: le.parts.map (·.2)) :=
      spec.table
    refine .node htab fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨vss, -, -, -, -, -, -, htag⟩ := spec.variants
      rw [htag]
      exact .int _ (tagBits_mem _)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Leaves_of_WordTy (WordTy.of_wordType _ _ (spec.wordType p hp))

theorem mapM_sizeOf_mono {structs : List (String × List Ty)} {f g : Nat} (hfg : f ≤ g) :
    ∀ {tys : List Ty} {ss : List Nat}, tys.mapM (H.sizeOf structs f) = some ss → tys.mapM (H.sizeOf structs g) = some ss
  | [], ss, h => by simpa using h
  | t :: tys, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss', rfl⟩ := h
    simp only [List.mapM_cons, sizeOf_mono structs f t s g hfg hs, mapM_sizeOf_mono hfg hss', Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

/-- The loads of the fields of an aggregate have the sizes of the types. -/
theorem LoadVSeq.sizes {structs : List (String × List Ty)} {st : H.State} {b f : Nat} :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadVSeq structs st b f o tys vs ms →
      ∀ {ss : List Nat}, tys.mapM (H.sizeOf structs f) = some ss → ms = ss
  | _, _, _, _, .nil, ss, h => by simpa using h.symm
  | _, _, _, _, .cons (m := m) h1 h2, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss', rfl⟩ := h
    rw [State.loadV_size _ _ _ _ _ _ _ _ _ h1 hs, LoadVSeq.sizes h2 hss']

/-- The load of field `k` of an aggregate, at the offset the sizes of the fields before it make. -/
theorem LoadVSeq.elem {structs : List (String × List Ty)} {st : H.State} {b f : Nat} :
    ∀ {o : Nat} {tys : List Ty} {vs : List H.Val} {ms : List Nat}, H.LoadVSeq structs st b f o tys vs ms →
      ∀ (k : Nat) {c : Ty}, tys[k]? = some c →
        ∃ x m, vs[k]? = some x ∧ ms[k]? = some m ∧ st.loadV structs b f (o + (ms.take k).sum) c = some (x, m)
  | _, _, _, _, .nil, k, _, hk => by simp at hk
  | o, _, _, _, .cons (t := t) (v := v) (m := m) h1 h2, k, c, hk => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨v, m, rfl, rfl, by simpa using h1⟩
    | succ k =>
      obtain ⟨x, mk, hx, hm, hl⟩ := LoadVSeq.elem h2 k (by simpa using hk)
      refine ⟨x, mk, by simpa using hx, by simpa using hm, ?_⟩
      simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hl

/-- The sizes of the fields of variant `t` of a sized enum: fields at one fuel less, no bigger than the payload. -/
theorem enum_variant_sizes {structs : List (String × List Ty)} {f : Nat} {E : String} {n tb : Nat} {vs : List Ty}
    {t : Nat} {tys : List Ty} (hs : H.sizeOf structs (f + 1) (.enum E) = some n)
    (he : enumEntry structs E = some (tb, vs)) (ht : t < vs.length)
    (hl : structs.lookup (variantName E t) = some tys) :
    ∃ f' ss, f = f' + 1 ∧ tys.mapM (H.sizeOf structs f') = some ss ∧ 32 + ss.sum ≤ n := by
  obtain ⟨tb', vs', sizes, he', hm, hn⟩ := sizeOf_enum_spec hs
  rw [he] at he'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he')
  obtain ⟨hlen, hget⟩ := getElem_of_mapM_some _ hm
  have hsz := hget t ht
  rw [enumEntry_getElem he ht] at hsz
  cases f with
  | zero => simp [H.sizeOf] at hsz
  | succ f' =>
    have hF : (Ty.struct (variantName E t)).fieldTys structs = some tys := hl
    obtain ⟨ss, hss, hsum⟩ := sizeOf_agg_inv hF hsz
    refine ⟨f', ss, rfl, hss, ?_⟩
    have hle : sizes[t]'(hlen ▸ ht) ≤ sizes.foldl max 0 := le_foldl_max _ _ _ (Or.inr (List.getElem_mem _))
    omega

theorem loadTy_of_loadV_enum {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {st' st : H.State} (hP : H.StP st' st) (hff : st'.FragFit)
    {b f : Nat} (hf : f + 1 ≤ sizeFuel)
    (ih : ∀ (T : Ty) (o : Nat) (v : H.Val) (n : Nat), Ty.live c.structs em dead f T = true →
      Ty.vType c.structs f T = true → H.sizeOf c.structs f T = some n → st.loadV c.structs b f o T = some (v, n) →
      ∃ v', st'.loadTy c'.structs b f o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v)
    {E : String} {o : Nat} {v : H.Val} {n : Nat}
    (hl : Ty.live c.structs em dead (f + 1) (.enum E) = true) (hv : Ty.vType c.structs (f + 1) (.enum E) = true)
    (hs : H.sizeOf c.structs (f + 1) (.enum E) = some n) (h : st.loadV c.structs b (f + 1) o (.enum E) = some (v, n)) :
    ∃ v', st'.loadTy c'.structs b (f + 1) o (lowerTyE em (.enum E)) = some (v', n) ∧
      VT c' c em les (.enum E) v' v := by
  obtain ⟨tb, vs, bits, t, tys, fs, ms, hent, htag, hlt, hlk, hseq, -, rfl⟩ := State.loadV_enum_inv h
  simp only [Ty.live, Bool.and_eq_true] at hl
  obtain ⟨hlk0, hlv⟩ := hl
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hlk0
  obtain ⟨le, hle, hE, hL'⟩ := hT.layouts E L hL
  have spec : EnumSpec c.structs c'.structs em E le := hE ▸ hT.enums le hle
  obtain ⟨vs0, hent0⟩ := spec.entry
  rw [hent] at hent0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hent0)
  obtain ⟨vss, hvar, hne, hvt, hwords, hparts, hfields, htb⟩ := spec.variants
  obtain ⟨tb2, vs2, hent2, htb2, hlen2, hvarl⟩ := enumVariants_spec hvar
  rw [hent] at hent2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hent2)
  obtain ⟨tys2, htys2⟩ : ∃ tys2, vss[t]? = some tys2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hlk2 := (hvarl t tys2 htys2).2
  rw [hlk] at hlk2
  obtain rfl := Option.some.inj hlk2
  simp only [hvar] at hlv
  have hlive : ∀ F ∈ tys, Ty.live c.structs em dead f F = true := fun F hF =>
    List.all_eq_true.mp (List.all_eq_true.mp hlv tys (List.mem_of_getElem? htys2)) F hF
  obtain ⟨f', ss, hff', hss, hsum⟩ := enum_variant_sizes hs hent hlt hlk
  have hssf : tys.mapM (H.sizeOf c.structs f) = some ss := mapM_sizeOf_mono (by omega) hss
  have hms : ms = ss := LoadVSeq.sizes hseq hssf
  subst hms
  have hvtF : ∀ F ∈ tys, Ty.vType c.structs f F = true := by
    simp only [Ty.vType, hent, List.all_eq_true] at hv
    have := hv _ (List.getElem_mem hlt)
    rw [enumEntry_getElem hent hlt] at this
    subst hff'
    simp only [Ty.vType, hlk, List.all_eq_true] at this
    exact fun F hF => Ty.vType_mono c.structs f' F (f' + 1) (by omega) (this F hF)
  have hsz' : H.sizeOf c'.structs (f + 1) (.struct le.loweredName) = some n := spec.sizeAtEveryFuel (f + 1) hf n hs
  have hF' : (Ty.struct le.loweredName).fieldTys c'.structs = some (.int le.tagBits :: le.parts.map (·.2)) :=
    spec.table
  obtain ⟨ss', hss', hn'⟩ := sizeOf_agg_inv hF' hsz'
  simp only [List.mapM_cons, H.sizeOf, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hss'
  obtain ⟨ss'', hss'', rfl⟩ := hss'
  have hWT : ∀ p ∈ le.parts.map (·.2), WordTy c'.structs p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact WordTy.of_wordType _ _ (spec.wordType q hq)
  obtain ⟨pvs, pms, hLS⟩ := loadSeq_exists (b := b) hP.pf hff (le.parts.map (·.2)) ss'' hWT hss'' (o + 32)
  obtain ⟨hld, -⟩ := State.loadV_leaf_inv (Or.inl ⟨le.tagBits, rfl⟩) htag
  have hbits : bits = le.tagBits := load_int_bits hld
  subst hbits
  have htagT : st'.loadTy c'.structs b f o (.int le.tagBits) = some (.int le.tagBits t, 32) := by
    simp only [State.loadTy, hP.load hld]; rfl
  have hLS' : H.LoadSeq c'.structs st' b f o (.int le.tagBits :: le.parts.map (·.2)) (.int le.tagBits t :: pvs) (32 :: pms) :=
    .cons htagT hLS
  have hld' := State.loadTy_agg_of hF' hLS'
  have hsize : (32 :: pms).sum = n := State.loadTy_size c'.structs st' b (f + 1) o _ _ _ n hld' hsz'
  rw [hsize] at hld'
  obtain ⟨hlenF, hgetF⟩ := getElem_of_mapM_some _ hfields
  obtain ⟨hlt2, hvt2⟩ := List.getElem?_eq_some_iff.mp htys2
  have ht' : t < (vss.map (·.map (lowerTyE em))).length := by simp; omega
  have hfw := hgetF t ht'
  have hfwf : fieldWords c'.structs (tys.map (lowerTyE em)) = some (le.fields[t]'(hlenF ▸ ht')) := by
    simpa [hvt2] using hfw
  have hwfs : le.fields[t]? = some (le.fields[t]'(hlenF ▸ ht')) := List.getElem?_eq_getElem _
  have hwl : (le.fields[t]'(hlenF ▸ ht')).length = tys.length := by
    have := congrArg List.length (fieldWords_spec _ hfwf)
    simpa using this
  have hfs : fs.length = tys.length := by
    have := LoadVSeq.length hseq
    exact this
  have key : ∀ (k w : Nat) (lty : Ty), (le.fields[t]'(hlenF ▸ ht'))[k]? = some (w, lty) →
      ∃ ty fk mk, tys[k]? = some ty ∧ lty = lowerTyE em ty ∧ fs[k]? = some fk ∧ H.sizeOf c.structs f ty = some mk ∧
        st.loadV c.structs b f (o + 32 + 32 * w) ty = some (fk, mk) ∧ w + mk / 32 ≤ (n - 32) / 32 := by
    intro k w lty hk
    obtain ⟨hty, ws, hws, rfl⟩ := fieldWords_pos hfwf k w lty hk
    rw [List.getElem?_map] at hty
    obtain ⟨ty, hty', rfl⟩ := Option.map_eq_some_iff.mp hty
    obtain ⟨fk, mk, hfk, hmk, hldk⟩ := LoadVSeq.elem hseq k hty'
    obtain ⟨s, hsk, hsk'⟩ := mapM_getElem?_some hssf hty'
    rw [hmk] at hsk'
    obtain rfl := Option.some.inj hsk'
    have h1 : (tys.take k).mapM (H.sizeOf c.structs f) = some (ms.take k) := mapM_take hssf k
    have h2 : ((tys.take k).map (lowerTyE em)).mapM (H.sizeOf c'.structs f) = some (ms.take k) :=
      mapM_sizeOf_map (tys.take k) _
        (fun x hx s' hs' => sizeOf_lowerTyE hT f (by omega) x s' (hlive x (List.mem_of_mem_take hx)) hs') h1
    rw [← List.map_take] at hws
    have hpos : (ms.take k).sum = 32 * ws.sum := mapM_sizes_words (by omega) _ _ _ h2 hws
    have hb := take_sum_le ms k mk hmk
    have hmod := sizeOf_mod32 c.structs f ty mk hsk
    refine ⟨ty, fk, mk, hty', rfl, hfk, hsk, by rw [← hpos]; exact hldk, by omega⟩
  have hsfuel : sizeFuel - 1 + 1 = sizeFuel := by simp [sizeFuel]
  have hrw := readWordVal_load spec.table spec.wordType spec.cumulative hf hsz' hld'
  have hread : ∀ (k w : Nat) (lty : Ty), (le.fields[t]'(hlenF ▸ ht'))[k]? = some (w, lty) →
      wordsOf c'.structs lty ≠ some 0 →
      ∃ fv', readWordVal c'.structs le sizeFuel w lty (.agg (.int le.tagBits t :: pvs)) = some fv' ∧
        ∃ ty fk, tys[k]? = some ty ∧ fs[k]? = some fk ∧ VT c' c em les ty fv' fk := by
    intro k w lty hk hnz
    obtain ⟨ty, fk, mk, hty, rfl, hfk, hsk, hldk, hbnd⟩ := key k w lty hk
    have hmem : ty ∈ tys := List.mem_of_getElem? hty
    obtain ⟨vk, hvk, hrel⟩ := ih ty _ fk mk (hlive ty hmem) (hvtF ty hmem) hsk hldk
    have hAW : allWords c'.structs (sizeFuel - 1) (lowerTyE em ty) = true := by
      rcases hwords tys (List.mem_of_getElem? htys2) ty hmem with h0 | h0
      · exact absurd h0 hnz
      · exact h0
    have hlf := Leaves_lowerTyE hT f ty (hlive ty hmem) (hvtF ty hmem)
    have := hrw (sizeFuel - 1) w (lowerTyE em ty) f vk mk (by omega) hlf hAW (sizeOf_lowerTyE hT f (by omega) ty mk (hlive ty hmem) hsk) hbnd hvk
    rw [hsfuel] at this
    exact ⟨vk, this, ty, fk, hty, hfk, hrel⟩
  refine ⟨.agg (.int le.tagBits t :: pvs), ?_, ?_⟩
  · simp only [lowerTyE, hL]
    rw [← hL']
    exact hld'
  · refine VT.enum E hle hE spec.name hent hvar htys2 hfs hwfs hwl ?_ ?_ ?_ ?_
    · intro k w lty hk hnz
      obtain ⟨fv', h1, -⟩ := hread k w lty hk hnz
      exact ⟨fv', h1⟩
    · intro k w lty ty fk fv' hk hnz hty hfk hfv
      obtain ⟨fv'', h1, ty', fk', hty', hfk', hrel⟩ := hread k w lty hk hnz
      rw [hfv] at h1
      obtain rfl := Option.some.inj h1
      rw [hty] at hty'; rw [hfk] at hfk'
      obtain rfl := Option.some.inj hty'
      obtain rfl := Option.some.inj hfk'
      exact hrel
    · intro k w lty ty fk hk hz hty hfk
      obtain ⟨ty', fk', mk, hty', -, hfk', hsk, hldk, -⟩ := key k w lty hk
      rw [hty] at hty'; rw [hfk] at hfk'
      obtain rfl := Option.some.inj hty'
      obtain rfl := Option.some.inj hfk'
      exact State.loadV_fitsIn c.structs st b f ty _ fk mk hldk
    · exact State.loadTy_fitsIn c'.structs st' b (f + 1) (.struct le.loweredName) o _ n hld'

/-- A struct or an array: the lowered type's fields are the lowered types of the fields. -/
theorem agg_case {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {st' st : H.State} {b f o : Nat} {T : Ty} {tys : List Ty}
    {v : H.Val} {n : Nat} (hF : T.fieldTys c.structs = some tys) (hl : Ty.live c.structs em dead (f + 1) T = true)
    (hv : Ty.vType c.structs (f + 1) T = true) (hs : H.sizeOf c.structs (f + 1) T = some n)
    (h : st.loadV c.structs b (f + 1) o T = some (v, n))
    (ih : ∀ (T : Ty) (o : Nat) (v : H.Val) (n : Nat), Ty.live c.structs em dead f T = true →
      Ty.vType c.structs f T = true → H.sizeOf c.structs f T = some n → st.loadV c.structs b f o T = some (v, n) →
      ∃ v', st'.loadTy c'.structs b f o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v) :
    ∃ v', st'.loadTy c'.structs b (f + 1) o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v := by
  obtain ⟨vs, ms, rfl, rfl, hseq⟩ := State.loadV_agg_inv hF h
  obtain ⟨ss, hss, -⟩ := sizeOf_agg_inv hF hs
  have hch : ∀ t ∈ tys, Ty.live c.structs em dead f t = true ∧ Ty.vType c.structs f t = true := fun t ht =>
    ⟨Ty.live_children hF hl t ht, Ty.vType_children hF hv t ht⟩
  obtain ⟨hms, vs', hLS, hlen, hrel⟩ := seq_lower ih hseq hss hch
  refine ⟨.agg vs', State.loadTy_agg_of (lower_fieldTys hT hF hl) hLS, ?_⟩
  exact VT.agg T hF (by rw [LoadSeq.length hLS]; simp) (LoadVSeq.length hseq)
    (fun i ty x' x hty hx' hx => hrel i ty x x' hty hx hx')

theorem loadTy_of_loadV {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {st' st : H.State} (hP : H.StP st' st) (hff : st'.FragFit)
    {b : Nat} :
    ∀ (fuel : Nat), fuel ≤ sizeFuel → ∀ (T : Ty) (o : Nat) (v : H.Val) (n : Nat),
      Ty.live c.structs em dead fuel T = true → Ty.vType c.structs fuel T = true →
      H.sizeOf c.structs fuel T = some n → st.loadV c.structs b fuel o T = some (v, n) →
      ∃ v', st'.loadTy c'.structs b fuel o (lowerTyE em T) = some (v', n) ∧ VT c' c em les T v' v
  | 0, _, T, o, v, n, hl, hv, hs, h => by
    cases T with
    | int k => exact leaf_case hP (Or.inl ⟨k, rfl⟩) h
    | ptr U => exact leaf_case hP (Or.inr (Or.inl ⟨U, rfl⟩)) h
    | objRef U => exact leaf_case hP (Or.inr (Or.inr ⟨U, rfl⟩)) h
    | _ => simp [Ty.vType] at hv
  | f + 1, hf, T, o, v, n, hl, hv, hs, h => by
    have ih := loadTy_of_loadV hT hP hff (b := b) f (by omega)
    cases T with
    | int k => exact leaf_case hP (Or.inl ⟨k, rfl⟩) h
    | ptr U => exact leaf_case hP (Or.inr (Or.inl ⟨U, rfl⟩)) h
    | objRef U => exact leaf_case hP (Or.inr (Or.inr ⟨U, rfl⟩)) h
    | unit => simp [Ty.vType] at hv
    | constRef U => simp [Ty.vType] at hv
    | enum E => exact loadTy_of_loadV_enum hT hP hff hf ih hl hv hs h
    | struct nm =>
      cases hlk : c.structs.lookup nm with
      | none => simp [Ty.vType, hlk] at hv
      | some tys => exact agg_case hT (show (Ty.struct nm).fieldTys c.structs = some tys from hlk) hl hv hs h ih
    | array e k => exact agg_case hT (show (Ty.array e k).fieldTys c.structs = some (List.replicate k e) from rfl) hl hv hs h ih

end Fe.Sonatina.Stage3.Place.ObjLower
