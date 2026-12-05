import Fe.Sonatina.Stage3.Steps.ConstDataKeep

/-!
# The reference statements run in the input only (`s3/constdata`, stage 3)

`const.ref`, `const.proj` and `const.index` have no output statements: the input binds a reference, and the relation records, for its
origin, the address the output's form of it holds (`ref_sim`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## The sections -/

/-- What the section pair gives the simulation of a changed function (from `secCheck`). -/
structure SecGood (c' c : H.Ctx) (cx : Cx) : Prop where
  structs : c'.structs = c.structs
  cxStructs : cx.structs = c.structs
  cxGlobals : cx.globals = c.globals
  blob : ∀ g b, cx.blobMap.lookup g = some b → ∃ (gl blob : HGlobal) (off N : Nat) (bs : ByteArray),
    c.global? g = some gl ∧ blob ∈ c'.globals ∧ blob.name = b ∧ c'.symbol b = some (off, N) ∧ off + N < 2 ^ 256 ∧
    encodeGlobal c'.structs blob.ty blob.init = some bs ∧ bs.size = N ∧
    encodeConstWords c.structs sizeFuel gl.ty gl.init = some bs.data.toList
  blobSym : ∀ b ∈ cx.blobs, ∃ off N, c'.symbol b = some (off, N) ∧ off + N < 2 ^ 256

/-- A reference `v` of the input has the origin's type, root and path, and its address is what the output's form of it holds. -/
def OrgOk (c' c : H.Ctx) (σ' : H.State) (e' : HEnv) (o : COrigin) (v : H.Val) : Prop :=
  ∃ g P, v = .cref o.ty g P ∧ (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧ PinOk o g P σ' e' ∧
    ∀ l, o.exp = .ok l → ConstRel c' c o.ty g P (l.val c' σ' e')

/-! ## The forms of static references -/

theorem expLin_static {cx : Cx} {st : St} {root : CRoot} {off : Nat} {l : Lin} (h : expLin cx st root off [] = .ok l) :
    (∃ g b, root = .global g ∧ cx.blobMap.lookup g = some b ∧ l = ⟨some b, 32 * off, []⟩) ∨
      (∃ p, root = .param p ∧ l = ⟨none, 32 * off, [(p, 1)]⟩) := by
  cases root with
  | global g =>
    unfold expLin at h
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      simp only [expDyn, pure, Except.pure, Except.ok.injEq] at h
      exact .inl ⟨g, b, rfl, hb, h.symm⟩
  | param p =>
    unfold expLin at h
    simp only [expDyn, pure, Except.pure, Except.ok.injEq] at h
    exact .inr ⟨p, rfl, h.symm⟩

/-! ## The forms of dynamic references -/

/-- The form of a dynamic reference adds each index, scaled, to the form of its static part: the same base and offset, the terms of
    the static part and the indices, and the value the sum of the static part's and the scaled words of the indices. -/
theorem expDyn_spec {st : St} : ∀ (dyn : List (Nat × Nat)) (l l' : Lin), expDyn st l dyn = .ok l' →
    l'.base = l.base ∧ l'.off = l.off ∧ (∀ t ∈ l'.terms, t.1 ∈ l.terms.map (·.1) ∨ ∃ w, (t.1, w) ∈ dyn) ∧
      (∀ t ∈ l.terms, t.1 ∈ l'.terms.map (·.1)) ∧
      ∀ (sym : String → Nat) (wd : Nat → Nat), l'.eval sym wd = l.eval sym wd + (dyn.map fun y => 32 * y.2 * wd y.1).sum
  | [], l, l', h => by
    simp only [expDyn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun t ht => .inl (List.mem_map.mpr ⟨t, ht, rfl⟩), fun t ht => List.mem_map.mpr ⟨t, ht, rfl⟩,
      fun _ _ => by simp⟩
  | (x, w) :: rest, l, l', h => by
    unfold expDyn at h
    have hadd : Lin.add l ⟨none, 0, [(x, 32 * w)]⟩ = some ⟨l.base, l.off + 0, addTerms l.terms [(x, 32 * w)]⟩ := by
      unfold Lin.add
      cases hb : l.base <;> simp
    simp only [hadd] at h
    obtain ⟨hb, ho, ht, hk, he⟩ := expDyn_spec rest _ l' h
    refine ⟨hb, by simp [ho], fun t htm => ?_, fun t htl => ?_, fun sym wd => ?_⟩
    · rcases ht t htm with h1 | ⟨w', hw'⟩
      · simp only [List.mem_map] at h1
        obtain ⟨u, hu, hu1⟩ := h1
        have hu' : u.1 ∈ (addTerms l.terms [(x, 32 * w)]).map (·.1) := List.mem_map.mpr ⟨u, hu, rfl⟩
        rw [mem_addTerms] at hu'
        simp only [List.mem_map, List.mem_singleton] at hu'
        rcases hu' with ⟨v, hv, hv1⟩ | ⟨v, hv, hv1⟩
        · exact .inl (List.mem_map.mpr ⟨v, hv, by rw [hv1, hu1]⟩)
        · exact .inr ⟨w, by rw [← hu1, ← hv1, hv]; simp⟩
      · exact .inr ⟨w', List.mem_cons_of_mem _ hw'⟩
    · obtain ⟨u, hu, hu1⟩ := List.mem_map.mp (show t.1 ∈ (addTerms l.terms [(x, 32 * w)]).map (·.1) by
        rw [mem_addTerms]
        exact .inl (List.mem_map.mpr ⟨t, htl, rfl⟩))
      have := hk u hu
      rwa [hu1] at this
    · have h1 : Lin.eval sym wd ⟨l.base, l.off + 0, addTerms l.terms [(x, 32 * w)]⟩ =
          Lin.eval sym wd l + 32 * w * wd x := by
        unfold Lin.eval
        dsimp only
        simp only [addTerms_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        ring
      rw [he sym wd, h1]
      simp only [List.map_cons, List.sum_cons]
      ring

theorem expDyn_ok {st : St} : ∀ (dyn : List (Nat × Nat)) (l : Lin), ∃ l', expDyn st l dyn = .ok l'
  | [], l => ⟨l, by simp [expDyn, pure, Except.pure]⟩
  | (x, w) :: rest, l => by
    unfold expDyn
    have hadd : Lin.add l ⟨none, 0, [(x, 32 * w)]⟩ = some ⟨l.base, l.off + 0, addTerms l.terms [(x, 32 * w)]⟩ := by
      unfold Lin.add
      cases hb : l.base <;> simp
    simp only [hadd]
    exact expDyn_ok rest _

theorem expDyn_append {st : St} : ∀ (d₁ d₂ : List (Nat × Nat)) (l l₁ : Lin), expDyn st l d₁ = .ok l₁ →
    expDyn st l (d₁ ++ d₂) = expDyn st l₁ d₂
  | [], d₂, l, l₁, h => by
    simp only [expDyn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | (x, w) :: rest, d₂, l, l₁, h => by
    rw [List.cons_append]
    unfold expDyn at h
    conv_lhs => unfold expDyn
    have hadd : Lin.add l ⟨none, 0, [(x, 32 * w)]⟩ = some ⟨l.base, l.off + 0, addTerms l.terms [(x, 32 * w)]⟩ := by
      unfold Lin.add
      cases hb : l.base <;> simp
    simp only [hadd] at h ⊢
    exact expDyn_append rest d₂ _ l₁ h

/-- The form of a dynamic reference exists for any other offset or walk state. -/
theorem expLin_dyn_ok {cx : Cx} {st st' : St} {root : CRoot} {off off' : Nat} {dyn : List (Nat × Nat)} {l : Lin}
    (h : expLin cx st root off dyn = .ok l) : ∃ l', expLin cx st' root off' dyn = .ok l' := by
  cases root with
  | global g =>
    unfold expLin at h ⊢
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb]
      exact expDyn_ok dyn _
  | param p =>
    unfold expLin at ⊢
    exact expDyn_ok dyn _

/-- The walk state plays no part in the form of a reference. -/
theorem expDyn_st {st st' : St} : ∀ (dyn : List (Nat × Nat)) (l : Lin), expDyn st l dyn = expDyn st' l dyn
  | [], _ => rfl
  | (x, w) :: rest, l => by
    unfold expDyn
    cases Lin.add l ⟨none, 0, [(x, 32 * w)]⟩ with
    | none => rfl
    | some l' => exact expDyn_st rest l'

theorem expLin_st {cx : Cx} {st st' : St} {root : CRoot} {off : Nat} {dyn : List (Nat × Nat)} :
    expLin cx st root off dyn = expLin cx st' root off dyn := by
  cases root with
  | global g =>
    unfold expLin
    dsimp only
    cases cx.blobMap.lookup g with
    | none => rfl
    | some b => exact expDyn_st dyn _
  | param p =>
    unfold expLin
    dsimp only
    exact expDyn_st dyn _

/-- The form of a reference with the indices `d₁ ++ d₂` is that of the one with `d₁` with the indices `d₂` added. -/
theorem expLin_append {cx : Cx} {st : St} {root : CRoot} {off : Nat} {d₁ d₂ : List (Nat × Nat)} {l : Lin}
    (h : expLin cx st root off (d₁ ++ d₂) = .ok l) :
    ∃ l₀, expLin cx st root off d₁ = .ok l₀ ∧ expDyn st l₀ d₂ = .ok l := by
  cases root with
  | global g =>
    unfold expLin at h ⊢
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h ⊢
      obtain ⟨l₀, hl₀⟩ := expDyn_ok (st := st) d₁ ⟨some b, 32 * off, []⟩
      refine ⟨l₀, hl₀, ?_⟩
      have := expDyn_append (st := st) d₁ d₂ _ l₀ hl₀
      rw [this] at h
      exact h
  | param p =>
    unfold expLin at h ⊢
    dsimp only at h ⊢
    obtain ⟨l₀, hl₀⟩ := expDyn_ok (st := st) d₁ ⟨none, 32 * off, [(p, 1)]⟩
    refine ⟨l₀, hl₀, ?_⟩
    have := expDyn_append (st := st) d₁ d₂ _ l₀ hl₀
    rw [this] at h
    exact h

/-- Moving the offset of a dynamic reference moves its value. -/
theorem expLin_shift_dyn {c' : H.Ctx} {σ' : H.State} {e' : HEnv} {cx : Cx} {st st' : St} {root : CRoot} {off wo : Nat}
    {dyn : List (Nat × Nat)} {l l' : Lin} (h : expLin cx st root off dyn = .ok l) (h' : expLin cx st' root (off + wo) dyn = .ok l') :
    l'.val c' σ' e' = (l.val c' σ' e' + 32 * wo) % 2 ^ 256 := by
  cases root with
  | global g =>
    unfold expLin at h h'
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h h'
      obtain ⟨-, -, -, -, he⟩ := expDyn_spec dyn _ l h
      obtain ⟨-, -, -, -, he'⟩ := expDyn_spec dyn _ l' h'
      unfold Lin.val
      rw [he, he']
      unfold Lin.eval
      dsimp only
      simp only [List.map_nil, List.sum_nil]
      omega
  | param p =>
    unfold expLin at h h'
    obtain ⟨-, -, -, -, he⟩ := expDyn_spec dyn _ l h
    obtain ⟨-, -, -, -, he'⟩ := expDyn_spec dyn _ l' h'
    unfold Lin.val
    rw [he, he']
    unfold Lin.eval
    dsimp only
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The form of a reference has a base or a term: it is no plain number. -/
theorem expLin_shape {cx : Cx} {st : St} {root : CRoot} {off : Nat} {dyn : List (Nat × Nat)} {l : Lin}
    (h : expLin cx st root off dyn = .ok l) : l.base.isSome = true ∨ l.terms ≠ [] := by
  cases root with
  | global g =>
    unfold expLin at h
    dsimp only at h
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      obtain ⟨hb', -, -, -, -⟩ := expDyn_spec dyn _ l h
      exact .inl (by simp [hb'])
  | param p =>
    unfold expLin at h
    dsimp only at h
    obtain ⟨-, -, -, hk, -⟩ := expDyn_spec dyn _ l h
    refine .inr fun hnil => ?_
    have := hk (p, 1) (by simp)
    rw [hnil] at this
    simp at this

/-- The terms of the form of a reference are its root parameter and its indices. -/
theorem expLin_within {cx : Cx} {st : St} {root : CRoot} {off : Nat} {dyn : List (Nat × Nat)} {l : Lin} {rp : List Nat}
    (hroot : ∀ p, root = .param p → p ∈ rp) (h : expLin cx st root off dyn = .ok l) :
    ∀ t ∈ l.terms, t.1 ∈ rp ∨ ∃ w, (t.1, w) ∈ dyn := by
  cases root with
  | global g =>
    unfold expLin at h
    dsimp only at h
    cases hb : cx.blobMap.lookup g with
    | none => simp [hb] at h
    | some b =>
      simp only [hb] at h
      obtain ⟨-, -, ht, -, -⟩ := expDyn_spec dyn _ l h
      intro t htm
      rcases ht t htm with h1 | h2
      · simp at h1
      · exact .inr h2
  | param p =>
    unfold expLin at h
    dsimp only at h
    obtain ⟨-, -, ht, -, -⟩ := expDyn_spec dyn _ l h
    intro t htm
    rcases ht t htm with h1 | h2
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1
      exact .inl (h1 ▸ hroot p rfl)
    · exact .inr h2

theorem expLin_ok_of_ok {cx : Cx} {st st' : St} {root : CRoot} {off off' : Nat} {l : Lin}
    (h : expLin cx st root off [] = .ok l) : ∃ l', expLin cx st' root off' [] = .ok l' := by
  rcases expLin_static h with ⟨g, b, rfl, hb, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact ⟨⟨some b, 32 * off', []⟩, by simp [expLin, hb, expDyn, pure, Except.pure]⟩
  · exact ⟨⟨none, 32 * off', [(p, 1)]⟩, by simp [expLin, expDyn, pure, Except.pure]⟩

/-- Moving the offset moves the value. -/
theorem expLin_shift {c' : H.Ctx} {σ' : H.State} {e' : HEnv} {cx : Cx} {st st' : St} {root : CRoot} {off wo : Nat} {l l' : Lin}
    (h : expLin cx st root off [] = .ok l) (h' : expLin cx st' root (off + wo) [] = .ok l') :
    l'.val c' σ' e' = (l.val c' σ' e' + 32 * wo) % 2 ^ 256 := by
  rcases expLin_static h with ⟨g, b, rfl, hb, rfl⟩ | ⟨p, rfl, rfl⟩
  · rcases expLin_static h' with ⟨g', b', hr, hb', rfl⟩ | ⟨p', hr, _⟩
    · cases hr
      rw [hb] at hb'
      cases hb'
      simp [Lin.val, Lin.eval, Nat.mul_add, Nat.add_mod, Nat.add_assoc]
      omega
    · cases hr
  · rcases expLin_static h' with ⟨g', b', hr, hb', _⟩ | ⟨p', hr, rfl⟩
    · cases hr
    · cases hr
      simp [Lin.val, Lin.eval, Nat.mul_add]
      omega


/-! ## `const.proj`: the fields reached -/

/-- The field indices of immediates. -/
def idxKs : List Operand → List Nat
  | [] => []
  | .imm _ k :: rest => k :: idxKs rest
  | .var _ :: rest => idxKs rest

theorem projSpec_path {structs : List (String × List Ty)} {ty ty' : Ty} {off off' : Nat} {path path' : List Nat}
    {idxs : List Operand} (h : ProjSpec structs ty off path idxs ty' off' path') : path' = path ++ idxKs idxs := by
  induction h with
  | nil => simp [idxKs]
  | cons _ _ _ ih => simp [idxKs, ih, List.append_assoc]

theorem projSpec_ty {structs : List (String × List Ty)} {ty ty' : Ty} {off off' : Nat} {path path' : List Nat}
    {idxs : List Operand} (h : ProjSpec structs ty off path idxs ty' off' path') :
    constProjTy structs ty (idxKs idxs) = some ty' := by
  induction h with
  | nil => simp [idxKs, constProjTy]
  | @cons name off path b k rest fty w ty' off' path' hk hf _ ih =>
    simp only [idxKs, constProjTy]
    unfold fieldOff at hf
    simp [Option.bind_eq_some_iff] at hf
    obtain ⟨tys, hs, hfty, ws, hm, hw⟩ := hf
    simp [hs, hfty, ih]

theorem projSpec_idx {structs : List (String × List Ty)} {ty ty' : Ty} {off off' : Nat} {path path' : List Nat}
    {idxs : List Operand} (h : ProjSpec structs ty off path idxs ty' off' path') :
    ∀ i ∈ idxs, ∃ b k, i = .imm b k ∧ k < 2 ^ (b - 1) := by
  induction h with
  | nil => intro i hi; cases hi
  | cons hk _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, _, rfl, hk⟩
    · exact ih i hi

theorem projSpec_wo {structs : List (String × List Ty)} {ty ty' : Ty} {off off' : Nat} {path path' : List Nat}
    {idxs : List Operand} (h : ProjSpec structs ty off path idxs ty' off' path') :
    ∀ {c' c : H.Ctx} (hst : structs = c.structs) {g : String} {P : List Nat} {addr : Nat}, ConstRel c' c ty g P addr →
      ∃ wo, off' = off + wo ∧ ConstRel c' c ty' g (P ++ idxKs idxs) ((addr + 32 * wo) % 2 ^ 256) := by
  induction h with
  | nil =>
    intro c' c hst g P addr hrel
    refine ⟨0, by simp, ?_⟩
    show ConstRel c' c _ g (P ++ []) ((addr + 32 * 0) % 2 ^ 256)
    rw [List.append_nil, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hrel.1]
    exact hrel
  | @cons name off path b k rest fty w ty' off' path' hk hf hrest ih =>
    intro c' c hst g P addr hrel
    have hf' : fieldOff c.structs name k = some (fty, w) := by rw [← hst]; exact hf
    obtain ⟨wo, hwo, hr⟩ := ih hst (constRel_proj hrel hf')
    refine ⟨w + wo, by omega, ?_⟩
    have : (P ++ [k]) ++ idxKs rest = P ++ idxKs (.imm b k :: rest) := by simp [idxKs]
    rw [← this]
    have e : ((addr + 32 * w) % 2 ^ 256 + 32 * wo) % 2 ^ 256 = (addr + 32 * (w + wo)) % 2 ^ 256 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add, Nat.add_assoc]
    rw [← e]
    exact hr


/-- A deferred aggregate `v` of the input is the constant at a reference of the origin, whose address the output's form holds. -/
def AggOk (c' c : H.Ctx) (σ' : H.State) (e' : HEnv) (ty : Ty) (o : COrigin) (v : H.Val) : Prop :=
  ∃ g P init, (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
    (∀ l, o.exp = .ok l → ConstRel c' c ty g P (l.val c' σ' e')) ∧
    (∃ gl, c.global? g = some gl ∧ evalConstPath c.structs gl.ty gl.init P = .ok ty init) ∧
    ginitToVal c.structs sizeFuel ty init = some v

/-- The input binds a key of the removed values: the clause of its table says what the new value is.  The walk state may then grow
    its table of references that can be used here by the key. -/
theorem Inv.insert_in {fx : Fx} {c' c : H.Ctx} {S st st₂ : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {d : Nat} {v : H.Val}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hd : S.erased d) (hlin : st₂.lin = st.lin) (hfz : st₂.fz = st.fz)
    (hloc : ∀ x ∈ st₂.loc, x = d ∨ x ∈ st.loc)
    (hlocd : d ∈ st₂.loc → (∀ o, S.org.lookup d = some o → ∀ y ∈ o.dyn, y.1 ∈ st.fz) ∧
      (∀ ty o, S.agg.lookup d = some (ty, o) → ∀ y ∈ o.dyn, y.1 ∈ st.fz))
    (horg : ∀ o, S.org.lookup d = some o → OrgOk c' c σ' e' o v)
    (hagg : ∀ ty o, S.agg.lookup d = some (ty, o) → AggOk c' c σ' e' ty o v)
    (hsub : ∀ op, S.sub.lookup d = some op → ∀ v', H.evalOp e' op = some v' → ValRel ρ.inj v' v) :
    Inv fx c' c S st₂ ρ e' (e.insert d v) σ' σ where
  rel := hinv.rel
  kept x v' hx hf hp := by
    by_cases hxd : x = d
    · subst hxd
      rw [hinv.hide x hd hp] at hx
      cases hx
    · obtain ⟨w, hw, hr⟩ := hinv.kept x v' hx hf hp
      exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxd)]; exact hw, hr⟩
  keptRev x w hw hf hp hn := by
    have hxd : x ≠ d := fun h => hn (h ▸ hd)
    rw [insert_get, if_neg (Ne.symm hxd)] at hw
    exact hinv.keptRev x w hw hf hp hn
  hide := hinv.hide
  sub x op hop v' hv' := by
    by_cases hxd : x = d
    · subst hxd
      exact ⟨v, by rw [insert_get, if_pos rfl], hsub op hop v' hv'⟩
    · obtain ⟨w, hw, hr⟩ := hinv.sub x op hop v' hv'
      exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxd)]; exact hw, hr⟩
  org x o hx hg w hw := by
    by_cases hxd : x = d
    · subst hxd
      rw [insert_get, if_pos rfl] at hw
      cases hw
      exact horg o hx
    · rw [insert_get, if_neg (Ne.symm hxd)] at hw
      refine hinv.org x o hx (hg.imp id fun h => ?_) w hw
      exact (hloc x h).resolve_left hxd
  agg x ty o hx hg w hw := by
    by_cases hxd : x = d
    · subst hxd
      rw [insert_get, if_pos rfl] at hw
      cases hw
      exact hagg ty o hx
    · rw [insert_get, if_neg (Ne.symm hxd)] at hw
      refine hinv.agg x ty o hx (hg.imp id fun h => ?_) w hw
      exact (hloc x h).resolve_left hxd
  lin := by rw [hlin, hfz]; exact hinv.lin
  locFz x hx := by
    rcases hloc x hx with rfl | h
    · rw [hfz]; exact hlocd hx
    · rw [hfz]; exact hinv.locFz x h


section refs

variable {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {S st st' : St} {rest : List HStmt}

/-- The reference to a whole global: the symbol of its blob. -/
theorem orgOk_ref {σ' : H.State} {e' : HEnv} {g : String} {ty : Ty} {gl : HGlobal} (hsg : SecGood c' c fx.cx) (hglob : c.global? g = some gl)
    (hgl : gl.ty = ty) :
    OrgOk c' c σ' e' (mkOrigin fx.cx st (.global g) ty [] 0 []) (.cref ty g []) := by
  refine ⟨g, [], rfl, fun g0 h _ => ?_, (fun p tl hp => by simp [mkOrigin] at hp), fun l hl => ?_⟩
  · cases h
    exact ⟨rfl, rfl⟩
  · have hl' : expLin fx.cx st (.global g) 0 [] = .ok l := hl
    rcases expLin_static hl' with ⟨g', b, hr, hb, rfl⟩ | ⟨p, hr, _⟩
    · cases hr
      obtain ⟨gl', blob, off, N, bs, hgl', hblob, hname, hsym, hoff, hbs, hsz, hw⟩ := hsg.blob g b hb
      rw [hglob] at hgl'
      cases hgl'
      have hv : (⟨some b, 32 * 0, []⟩ : Lin).val c' σ' e' = off := by
        simp [Lin.val, Lin.eval, Lin.sym, hsym]
        omega
      show ConstRel c' c ty g [] _
      rw [hv, ← hgl]
      exact constRel_root hglob hblob (by rw [hname]; exact hsym) hoff hbs hsz hw
    · cases hr


/-- The reference to fields of a struct reference. -/
theorem orgOk_proj {σ' : H.State} {e' : HEnv} {o : COrigin} {baseTy ty : Ty} {off : Nat} {path : List Nat} {idxs : List Operand}
    {v : H.Val} (hsg : SecGood c' c fx.cx) (hexp : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn)
    (hp : OrgOk c' c σ' e' o v) (hty : o.ty = baseTy) (hs : ProjSpec fx.cx.structs baseTy o.off o.path idxs ty off path) :
    ∃ g P, v = .cref baseTy g P ∧
      OrgOk c' c σ' e' (mkOrigin fx.cx st o.root ty path off o.dyn (o.projPin path)) (.cref ty g (P ++ idxKs idxs)) := by
  obtain ⟨g, P, hv, hroot, hpin, hrel⟩ := hp
  refine ⟨g, P, hty ▸ hv, g, P ++ idxKs idxs, rfl, fun g0 h0 hd => ?_, fun p tl hp => ?_, fun l hl => ?_⟩
  · obtain ⟨rfl, hP⟩ := hroot g0 h0 hd
    exact ⟨rfl, by rw [hP, projSpec_path hs]; rfl⟩
  · have hp' : o.projPin path = some (p, tl) := hp
    unfold COrigin.projPin at hp'
    obtain ⟨⟨p₀, tl₀⟩, hp₀, hpe⟩ := Option.map_eq_some_iff.mp hp'
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨hg, x, w, v', hd, hx, hs', hP⟩ := hpin p₀ tl₀ hp₀
    refine ⟨fun g0 h0 => hg g0 h0, x, w, v', hd, hx, hs', ?_⟩
    rw [hP, projSpec_path hs, List.drop_left, List.append_assoc]
  · have hl' : expLin fx.cx st o.root off o.dyn = .ok l := hl
    obtain ⟨st₀, hst₀⟩ := hexp
    obtain ⟨l₀, hl₀⟩ := expLin_dyn_ok (st' := st₀) (off' := o.off) hl'
    have hol₀ : o.exp = .ok l₀ := by rw [hst₀]; exact hl₀
    have hr₀ := hrel l₀ hol₀
    rw [hty] at hr₀
    obtain ⟨wo, hwo, hr⟩ := projSpec_wo hs hsg.cxStructs hr₀
    rw [hwo] at hl'
    have hv := expLin_shift_dyn (c' := c') (σ' := σ') (e' := e') hl₀ hl'
    show ConstRel c' c ty g (P ++ idxKs idxs) (l.val c' σ' e')
    rw [hv]
    exact hr


/-- The reference to an element of an array reference, at an immediate index. -/
theorem orgOk_index {σ' : H.State} {e' : HEnv} {o : COrigin} {el : Ty} {len w k : Nat} {v : H.Val} (hsg : SecGood c' c fx.cx)
    (hexp : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn) (hp : OrgOk c' c σ' e' o v)
    (hty : o.ty = .array el len) (hw : words fx.cx.structs sizeFuel el = some w) :
    ∃ g P, v = .cref (.array el len) g P ∧
      OrgOk c' c σ' e' (mkOrigin fx.cx st o.root el (o.path ++ [k]) (o.off + k * w) o.dyn) (.cref el g (P ++ [k])) := by
  obtain ⟨g, P, hv, hroot, -, hrel⟩ := hp
  refine ⟨g, P, hty ▸ hv, g, P ++ [k], rfl, fun g0 h0 hd => ?_, (fun p tl hp => by simp [mkOrigin] at hp), fun l hl => ?_⟩
  · obtain ⟨rfl, hP⟩ := hroot g0 h0 hd
    exact ⟨rfl, by rw [hP]; rfl⟩
  · have hl' : expLin fx.cx st o.root (o.off + k * w) o.dyn = .ok l := hl
    obtain ⟨st₀, hst₀⟩ := hexp
    obtain ⟨l₀, hl₀⟩ := expLin_dyn_ok (st' := st₀) (off' := o.off) hl'
    have hol₀ : o.exp = .ok l₀ := by rw [hst₀]; exact hl₀
    have hr₀ := hrel l₀ hol₀
    rw [hty] at hr₀
    have hr := constRel_index hr₀ (by rw [← hsg.cxStructs]; exact hw) k
    have hv := expLin_shift_dyn (c' := c') (σ' := σ') (e' := e') hl₀ hl'
    show ConstRel c' c el g (P ++ [k]) (l.val c' σ' e')
    rw [hv, show 32 * (k * w) = 32 * w * k by ring]
    exact hr


/-- A word that fits `i256` and is related to another is a word of 256 bits. -/
theorem isW256_of_rel {structs : List (String × List Ty)} {ρ : Inj} {v' v : H.Val} (hf : v.fitsIn structs (.int 256) = true)
    (hr : ValRel ρ v' v) : IsW256 v' := by
  cases hr with
  | int =>
    rename_i bits n
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hf
    exact .inl ⟨n, by rw [hf.1]⟩
  | ptr h => exact .inr ⟨_, _, rfl⟩
  | agg h => simp [H.Val.fitsIn, Ty.fieldTys] at hf
  | cref => simp [H.Val.fitsIn] at hf

/-- The reference to an element of an array reference, at an index held in a variable `x` whose value in the output is the word `v'`,
    the index the input reads. -/
theorem orgOk_indexVar {σ' : H.State} {e' : HEnv} {o : COrigin} {el : Ty} {len w k x : Nat} {v v' : H.Val} (hsg : SecGood c' c fx.cx)
    (hexp : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn) (hp : OrgOk c' c σ' e' o v)
    (hty : o.ty = .array el len) (hw : words fx.cx.structs sizeFuel el = some w) (hv' : e'[x]? = some v') (hW : IsW256 v')
    (hk : σ'.word v' = k) :
    ∃ g P, v = .cref (.array el len) g P ∧
      OrgOk c' c σ' e' (mkOrigin fx.cx st o.root el o.path o.off (o.dyn ++ [(x, w)]) o.pinOf) (.cref el g (P ++ [k])) := by
  obtain ⟨g, P, hv, hroot, -, hrel⟩ := hp
  refine ⟨g, P, hty ▸ hv, g, P ++ [k], rfl, fun g0 h0 hd => ?_, fun p tl hp => ?_, fun l hl => ?_⟩
  · simp [mkOrigin] at hd
  · have hp' : o.pinOf = some (p, tl) := hp
    unfold COrigin.pinOf at hp'
    cases hr : o.root with
    | param q => simp [hr] at hp'
    | global g1 =>
      simp only [hr] at hp'
      split at hp'
      · next hne =>
        have hd : o.dyn = [] := List.isEmpty_iff.mp hne
        obtain ⟨rfl, hP⟩ := hroot g1 hr hd
        obtain ⟨hpp, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
        refine ⟨fun g0 h0 => ?_, x, w, v', ?_, hv', hW, ?_⟩
        · have h1 : CRoot.global g = .global g0 := h0
          cases h1
          rfl
        · simp [mkOrigin, hd]
        · rw [hP, hpp, hk]
          simp
      · cases hp'
  · have hl' : expLin fx.cx st o.root o.off (o.dyn ++ [(x, w)]) = .ok l := hl
    obtain ⟨l₁, hl₁, hl₂⟩ := expLin_append hl'
    obtain ⟨st₀, hst₀⟩ := hexp
    have hol₀ : o.exp = .ok l₁ := by rw [hst₀, expLin_st (st' := st)]; exact hl₁
    have hr₀ := hrel l₁ hol₀
    rw [hty] at hr₀
    have hr := constRel_index hr₀ (by rw [← hsg.cxStructs]; exact hw) k
    obtain ⟨-, -, -, -, he⟩ := expDyn_spec [(x, w)] l₁ l hl₂
    have hv : l.val c' σ' e' = (l₁.val c' σ' e' + 32 * w * k) % 2 ^ 256 := by
      unfold Lin.val
      rw [he, ← hk]
      simp only [wordOf, hv', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.mod_add_mod]
    show ConstRel c' c el g (P ++ [k]) (l.val c' σ' e')
    rw [hv]
    exact hr


/-! ## The input's step -/

/-- The values of the immediate indices. -/
def idxVals : List Operand → List H.Val
  | [] => []
  | .imm b k :: rest => .int b k :: idxVals rest
  | .var _ :: rest => idxVals rest

theorem mapM_evalOp_imm (e : HEnv) :
    ∀ idxs : List Operand, (∀ i ∈ idxs, ∃ b k, i = .imm b k) → idxs.mapM (H.evalOp e) = some (idxVals idxs)
  | [], _ => rfl
  | i :: rest, h => by
    obtain ⟨b, k, rfl⟩ := h i (List.mem_cons_self ..)
    rw [List.mapM_cons, mapM_evalOp_imm e rest (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [idxVals, H.evalOp]

theorem mapM_nonneg :
    ∀ idxs : List Operand, (∀ i ∈ idxs, ∃ b k, i = .imm b k ∧ k < 2 ^ (b - 1)) →
      (idxVals idxs).mapM H.Val.nonnegIdx = some (idxKs idxs)
  | [], _ => rfl
  | i :: rest, h => by
    obtain ⟨b, k, rfl, hk⟩ := h i (List.mem_cons_self ..)
    rw [idxVals, List.mapM_cons, mapM_nonneg rest (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [idxKs, H.Val.nonnegIdx, hk]

theorem stepInst_constProj_imm {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {baseTy fty : Ty} {g : String}
    {idxs : List Operand} {P : List Nat} {b : Nat} (hb : H.evalOp e (.var b) = some (.cref baseTy g P))
    (hidx : ∀ i ∈ idxs, ∃ b k, i = .imm b k ∧ k < 2 ^ (b - 1)) (hne : idxs.isEmpty = false)
    (hty : constProjTy c.structs baseTy (idxKs idxs) = some fty) :
    H.stepInst c I e σ (.constProj baseTy (.var b) idxs) = .ok [.cref fty g (P ++ idxKs idxs)] σ := by
  have hks : idxKs idxs ≠ [] := by
    intro h
    cases idxs with
    | nil => simp at hne
    | cons i rest =>
      obtain ⟨b', k, rfl, -⟩ := hidx i (List.mem_cons_self ..)
      simp [idxKs] at h
  have hks' : (idxKs idxs).isEmpty = false := by simpa using hks
  have hb' : e[b]? = some (.cref baseTy g P) := hb
  simp [H.stepInst, hb', H.evalOp, mapM_evalOp_imm e idxs (fun i hi => (hidx i hi).imp fun _ h => h.imp fun _ h => h.1),
    mapM_nonneg idxs hidx, hks', hty]

theorem stepInst_constIndex_imm {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {el : Ty} {len : Nat} {g : String}
    {P : List Nat} {b k bits : Nat} (hb : e[b]? = some (.cref (.array el len) g P)) :
    H.stepInst c I e σ (.constIndex (.array el len) (.var b) (.imm bits k)) = .ok [.cref el g (P ++ [k])] σ := by
  simp [H.stepInst, hb, H.evalOp, H.Val.isScalar, H.State.word, H.Val.word]


theorem bindVals_single_fitsIn {structs : List (String × List Ty)} {e : HEnv} {d : Nat} {T : Ty} {v : H.Val}
    (h : v.fitsIn structs T = true) : H.bindVals structs e [(d, T)] [v] = some (e.insert d v) := by
  simp [H.bindVals, h]

/-- A reference statement of the input binds the new key to the reference; the output does nothing. -/
theorem stepOut_ref {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {s : HStmt} {d : Nat} {T : Ty} {o : COrigin} {v : H.Val}
    {bo : List HStmt} {o' : BOut H.Val H.State H.Outcome} (hinv : Inv fx c' c S st ρ e' e σ' σ) (hok : WalkOk fx S st')
    (hlin : st'.lin = st.lin) (hfz : st'.fz = st.fz) (hloc : ∀ x ∈ st'.loc, x = d ∨ x ∈ st.loc)
    (hdyn : ∀ y ∈ o.dyn, y.1 ∈ st.fz)
    (hd : st'.org.lookup d = some o) (horg : OrgOk c' c σ' e' o v) (hs : s.dsts = [(d, T)])
    (hstep : H.stepInst c I e σ s.inst = .ok [v] σ) (hfits : v.fitsIn c.structs T = true)
    (h : ExecBodyO (HLang c' I) C' e' bo σ' o') : StepOut fx c' c I C' S st' e σ s ρ bo o' := by
  have hS := hok.orgExt d o hd
  have hdis := hok.final.disjOrg d (by simp [hS])
  refine .inr (.inr ⟨[v], σ, e.insert d v, e', ρ, σ', .ok hstep, ?_, InjW.le_refl ρ, ?_, h⟩)
  · rw [hs]
    exact bindVals_single_fitsIn hfits
  · refine hinv.insert_in (.inl (by simp [hS])) hlin hfz hloc (fun _ => ⟨fun o₁ ho₁ y hy => ?_, fun ty o₁ ho₁ => ?_⟩)
      (fun o₁ ho₁ => ?_) (fun ty o₁ ho₁ => ?_) (fun op hop => ?_)
    · rw [hS] at ho₁
      cases ho₁
      exact hdyn y hy
    · simp [ho₁] at hdis
    · rw [hS] at ho₁
      cases ho₁
      exact horg
    · simp [ho₁] at hdis
    · simp [hop] at hdis


theorem originOf_lookup {st : St} {x : Nat} {o : COrigin} (h : originOf st (.var x) = some o) : st.org.lookup x = some o := by
  simp only [originOf] at h
  cases hl : st.org.lookup x with
  | none => simp [hl] at h
  | some o₀ =>
    simp only [hl] at h
    split at h
    · simp only [Option.some.injEq] at h
      rw [h]
    · cases h

/-- A reference the walk may use has no dynamic index or was made in this block. -/
theorem originOf_guard {st : St} {x : Nat} {o : COrigin} (h : originOf st (.var x) = some o) : o.dyn = [] ∨ x ∈ st.loc := by
  simp only [originOf] at h
  cases hl : st.org.lookup x with
  | none => simp [hl] at h
  | some o₀ =>
    simp only [hl] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hc
      exact hc
    · cases h

theorem lookup_addOrg_ne {st : St} {d x : Nat} {o₀ o : COrigin} (hnk : st.newKey d = true) (h : st.org.lookup x = some o) :
    (st.addOrg d o₀).org.lookup x = some o := by
  have hx : x ≠ d := by
    intro hxd
    subst hxd
    simp only [St.newKey, Bool.and_eq_true] at hnk
    rw [h] at hnk
    simp at hnk
  have : (x == d) = false := by simp [hx]
  simp [St.addOrg, List.lookup, this, h]

theorem stepInst_constIndex_var {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {el : Ty} {len : Nat} {g : String}
    {P : List Nat} {b x : Nat} {i : H.Val} (hb : e[b]? = some (.cref (.array el len) g P)) (hx : e[x]? = some i)
    (hs : i.isScalar = true) :
    H.stepInst c I e σ (.constIndex (.array el len) (.var b) (.var x)) = .ok [.cref el g (P ++ [σ.word i])] σ := by
  simp [H.stepInst, hb, hx, H.evalOp, hs]

/-- What a reference statement does to the walk state `addOrg d o`: forms, frozen ids and the references usable here. -/
theorem addOrg_facts (st : St) (d : Nat) (o : COrigin) :
    (st.addOrg d o).lin = st.lin ∧ (st.addOrg d o).fz = st.fz ∧ ∀ x ∈ (st.addOrg d o).loc, x = d ∨ x ∈ st.loc := by
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [St.addOrg] at hx
  split at hx
  · exact .inr hx
  · rcases List.mem_cons.mp hx with h | h
    · exact .inl h
    · exact .inr h

/-- A scalar value: an integer or a pointer. -/
theorem fitsIn_int256_isScalar {structs : List (String × List Ty)} {v : H.Val} (h : v.fitsIn structs (.int 256) = true) :
    v.isScalar = true := by
  cases v <;> simp_all [H.Val.fitsIn, H.Val.isScalar, Ty.fieldTys]

/-- A reference statement of the input (`const.ref`, `const.proj`, `const.index`) against the output, which has nothing for it. -/
theorem ref_sim {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {s : HStmt} {bo : List HStmt}
    {o' : BOut H.Val H.State H.Outcome} (hspec : RefSpec fx st rest s st') (hinv : Inv fx c' c S st ρ e' e σ' σ)
    (hok : WalkOk fx S st') (hsg : SecGood c' c fx.cx)
    (hbound : ∀ x, Operand.var x ∈ s.inst.ops → ∃ v, e[x]? = some v ∧ ∀ ty, (x, ty) ∈ fx.decls → v.fitsIn c.structs ty = true)
    (h : ExecBodyO (HLang c' I) C' e' bo σ' o') : StepOut fx c' c I C' S st' e σ s ρ bo o' := by
  cases hspec with
  | @ref d g ty gl hfind hgl hcd hnk =>
    have hglob : c.global? g = some gl := by
      rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
    have hcd' : Ty.constData c.structs sizeFuel ty = true := by rw [← hsg.cxStructs]; exact hcd
    obtain ⟨hl, hf, hloc⟩ := addOrg_facts st d (mkOrigin fx.cx st (.global g) ty [] 0 [])
    refine stepOut_ref hinv hok hl hf hloc (fun y hy => by simp [mkOrigin] at hy) (d := d) (by simp [St.addOrg])
      (orgOk_ref (st := st) hsg hglob hgl) rfl ?_ ?_ h
    · simp [H.stepInst, hglob, hgl, hcd']
    · simp [H.Val.fitsIn]
  | @proj d T baseTy base idxs o ty off path hbo hty hne hs hT hnk =>
    cases base with
    | imm b n => simp [originOf] at hbo
    | var x =>
      have hlk := originOf_lookup hbo
      have hS := hok.orgExt x o (lookup_addOrg_ne hnk hlk)
      obtain ⟨v, hv, -⟩ := hbound x (by simp [H.HInst.ops])
      have hp := hinv.org x o hS (originOf_guard hbo) v hv
      obtain ⟨g, P, hvv, hch⟩ := orgOk_proj (st := st) hsg (hok.final.expOf x o hS) hp hty hs
      subst hvv
      subst hT
      obtain ⟨hl, hf, hloc⟩ := addOrg_facts st d (mkOrigin fx.cx st o.root ty path off o.dyn (o.projPin path))
      refine stepOut_ref hinv hok hl hf hloc (fun y hy => ?_) (d := d) (by simp [St.addOrg]) hch rfl ?_ ?_ h
      · rcases originOf_guard hbo with hd | hd
        · simp [mkOrigin, hd] at hy
        · exact (hinv.locFz x hd).1 o hS y hy
      · show H.stepInst c I e σ (.constProj baseTy (.var x) idxs) = _
        have := stepInst_constProj_imm (c := c) (I := I) (e := e) (σ := σ) (b := x) (idxs := idxs) (g := g) (P := P)
          (baseTy := baseTy) (fty := ty) hv (projSpec_idx hs) (by simpa using hne)
          (by rw [← hsg.cxStructs]; exact projSpec_ty hs)
        simpa using this
      · simp [H.Val.fitsIn]
  | @index d T e₀ len base b k o w hbo hty hw hT hnk =>
    cases base with
    | imm b' n => simp [originOf] at hbo
    | var x =>
      have hlk := originOf_lookup hbo
      have hS := hok.orgExt x o (lookup_addOrg_ne hnk hlk)
      obtain ⟨v, hv, -⟩ := hbound x (by simp [H.HInst.ops])
      have hp := hinv.org x o hS (originOf_guard hbo) v hv
      obtain ⟨g, P, hvv, hch⟩ := orgOk_index (st := st) (k := k) hsg (hok.final.expOf x o hS) hp hty hw
      subst hvv
      subst hT
      obtain ⟨hl, hf, hloc⟩ := addOrg_facts st d (mkOrigin fx.cx st o.root e₀ (o.path ++ [k]) (o.off + k * w) o.dyn)
      refine stepOut_ref hinv hok hl hf hloc (fun y hy => ?_) (d := d) (by simp [St.addOrg]) hch rfl ?_ ?_ h
      · rcases originOf_guard hbo with hd | hd
        · simp [mkOrigin, hd] at hy
        · exact (hinv.locFz x hd).1 o hS y hy
      · exact stepInst_constIndex_imm hv
      · simp [H.Val.fitsIn]
  | @indexVar d T e₀ len base x o w hbo hty hw hT hnk hdecl hxo hxa hxs hfz =>
    cases base with
    | imm b' n => simp [originOf] at hbo
    | var b =>
      have hlk := originOf_lookup hbo
      have hS := hok.orgExt b o (lookup_addOrg_ne hnk hlk)
      obtain ⟨v, hv, -⟩ := hbound b (by simp [H.HInst.ops])
      obtain ⟨i, hi, hfit⟩ := hbound x (by simp [H.HInst.ops])
      have hscalar : i.isScalar = true := fitsIn_int256_isScalar (hfit _ (mem_of_lookup hdecl))
      have hp := hinv.org b o hS (originOf_guard hbo) v hv
      have hxfz : x ∈ st.fz := List.contains_iff_mem.mp hfz
      have hxfresh : fx.fresh x = false := hok.fzFresh x hxfz
      have hSd : S.org.lookup d = some (mkOrigin fx.cx st o.root e₀ o.path o.off (o.dyn ++ [(x, w)]) o.pinOf) :=
        hok.orgExt d _ (by simp [St.addOrg])
      have hdn := hok.dyn.dynKept d _ hSd (x, w) (by simp [mkOrigin])
      -- the output's word of the index is the input's
      obtain ⟨v', hv', hrel⟩ := hinv.keptRev x i hi hxfresh hdn.2 hdn.1
      have hk : σ'.word v' = σ.word i := valRel_word_eq hinv.rel hrel
      obtain ⟨g, P, hvv, hch⟩ := orgOk_indexVar (st := st) hsg (hok.final.expOf b o hS) hp hty hw hv'
        (isW256_of_rel (hfit _ (mem_of_lookup hdecl)) hrel) hk
      subst hvv
      subst hT
      obtain ⟨hl, hf, hloc⟩ := addOrg_facts st d (mkOrigin fx.cx st o.root e₀ o.path o.off (o.dyn ++ [(x, w)]) o.pinOf)
      refine stepOut_ref hinv hok hl hf hloc (fun y hy => ?_) (d := d) (by simp [St.addOrg]) hch rfl ?_ ?_ h
      · simp only [mkOrigin, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · rcases originOf_guard hbo with hd | hd
          · rw [hd] at hy; simp at hy
          · exact (hinv.locFz b hd).1 o hS y hy
        · exact hxfz
      · exact stepInst_constIndex_var hv hi hscalar
      · simp [H.Val.fitsIn]

end refs

end Fe.Sonatina.Stage3.Place.ConstData
