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

end Fe.Sonatina.Stage3.Place.ObjLower
