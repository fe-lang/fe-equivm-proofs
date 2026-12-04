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
  ∃ g P, v = .cref o.ty g P ∧ (∀ g0, o.root = .global g0 → o.dyn = [] → g = g0 ∧ P = o.path) ∧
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

theorem linOf_free {st : St} {x : Nat} (hs : st.sub.lookup x = none) (hl : st.lin.lookup x = none) :
    linOf st.lin (st.subOp (.var x)) = ⟨none, 0, [(x, 1)]⟩ := by
  simp [St.subOp, hs, linOf, hl]

/-- The form of a dynamic reference adds each index, scaled, to the form of its static part: the same base and offset, the terms of
    the static part and the indices, and the value the sum of the static part's and the scaled words of the indices. -/
theorem expDyn_spec {st : St} : ∀ (dyn : List (Nat × Nat)) (l l' : Lin), expDyn st l dyn = .ok l' →
    (∀ y ∈ dyn, st.sub.lookup y.1 = none ∧ st.lin.lookup y.1 = none) →
    l'.base = l.base ∧ l'.off = l.off ∧ (∀ t ∈ l'.terms, t.1 ∈ l.terms.map (·.1) ∨ ∃ w, (t.1, w) ∈ dyn) ∧
      ∀ (sym : String → Nat) (wd : Nat → Nat), l'.eval sym wd = l.eval sym wd + (dyn.map fun y => 32 * y.2 * wd y.1).sum
  | [], l, l', h, _ => by
    simp only [expDyn, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun t ht => .inl (List.mem_map.mpr ⟨t, ht, rfl⟩), fun _ _ => by simp⟩
  | (x, w) :: rest, l, l', h, hy => by
    have hx := hy (x, w) (by simp)
    unfold expDyn at h
    rw [linOf_free hx.1 hx.2] at h
    simp only [Lin.scale] at h
    have hadd : Lin.add l ⟨none, 32 * w * 0, [(x, 32 * w * 1)]⟩ =
        some ⟨l.base, l.off + 32 * w * 0, addTerms l.terms [(x, 32 * w * 1)]⟩ := by
      unfold Lin.add
      cases hb : l.base <;> simp
    simp only [Lin.map, hadd] at h
    obtain ⟨hb, ho, ht, he⟩ := expDyn_spec rest _ l' h (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))
    refine ⟨hb, by simp [ho], fun t htm => ?_, fun sym wd => ?_⟩
    · rcases ht t htm with h1 | ⟨w', hw'⟩
      · simp only [List.mem_map] at h1
        obtain ⟨u, hu, hu1⟩ := h1
        have hu' : u.1 ∈ (addTerms l.terms [(x, 32 * w * 1)]).map (·.1) := List.mem_map.mpr ⟨u, hu, rfl⟩
        rw [mem_addTerms] at hu'
        simp only [List.mem_map, List.mem_singleton] at hu'
        rcases hu' with ⟨v, hv, hv1⟩ | ⟨v, hv, hv1⟩
        · exact .inl (List.mem_map.mpr ⟨v, hv, by rw [hv1, hu1]⟩)
        · exact .inr ⟨w, by rw [← hu1, ← hv1, hv]; simp⟩
      · exact .inr ⟨w', List.mem_cons_of_mem _ hw'⟩
    · rw [he sym wd]
      unfold Lin.eval
      simp only [addTerms_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.sum_cons]
      omega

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

/-- The input binds a key of the removed values: the clause of its table says what the new value is. -/
theorem Inv.insert_in {fx : Fx} {c' c : H.Ctx} {S st : St} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {d : Nat} {v : H.Val}
    (hinv : Inv fx c' c S st ρ e' e σ' σ) (hF : Final fx S) (hd : S.erased d)
    (horg : ∀ o, S.org.lookup d = some o → OrgOk c' c σ' e' o v)
    (hagg : ∀ ty o, S.agg.lookup d = some (ty, o) → AggOk c' c σ' e' ty o v)
    (hsub : ∀ op, S.sub.lookup d = some op → ∀ v', H.evalOp e' op = some v' → ValRel ρ.inj v' v) :
    Inv fx c' c S st ρ e' (e.insert d v) σ' σ where
  rel := hinv.rel
  kept x v' hx hf hp := by
    by_cases hxd : x = d
    · subst hxd
      rw [hinv.hide x hd hp] at hx
      cases hx
    · obtain ⟨w, hw, hr⟩ := hinv.kept x v' hx hf hp
      exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxd)]; exact hw, hr⟩
  hide := hinv.hide
  sub x op hop v' hv' := by
    by_cases hxd : x = d
    · subst hxd
      exact ⟨v, by rw [insert_get, if_pos rfl], hsub op hop v' hv'⟩
    · obtain ⟨w, hw, hr⟩ := hinv.sub x op hop v' hv'
      exact ⟨w, by rw [insert_get, if_neg (Ne.symm hxd)]; exact hw, hr⟩
  org x o hx w hw := by
    by_cases hxd : x = d
    · subst hxd
      rw [insert_get, if_pos rfl] at hw
      cases hw
      exact horg o hx
    · rw [insert_get, if_neg (Ne.symm hxd)] at hw
      exact hinv.org x o hx w hw
  agg x ty o hx w hw := by
    by_cases hxd : x = d
    · subst hxd
      rw [insert_get, if_pos rfl] at hw
      cases hw
      exact hagg ty o hx
    · rw [insert_get, if_neg (Ne.symm hxd)] at hw
      exact hinv.agg x ty o hx w hw
  lin := hinv.lin


section refs

variable {fx : Fx} {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {S st st' : St} {rest : List HStmt}

/-- The reference to a whole global: the symbol of its blob. -/
theorem orgOk_ref {σ' : H.State} {e' : HEnv} {g : String} {ty : Ty} {gl : HGlobal} (hsg : SecGood c' c fx.cx) (hglob : c.global? g = some gl)
    (hgl : gl.ty = ty) :
    OrgOk c' c σ' e' (mkOrigin fx.cx st (.global g) ty [] 0 []) (.cref ty g []) := by
  refine ⟨g, [], rfl, fun g0 h _ => ?_, fun l hl => ?_⟩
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
    {v : H.Val} (hsg : SecGood c' c fx.cx) (hdyn : o.dyn = []) (hexp : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn)
    (hp : OrgOk c' c σ' e' o v) (hty : o.ty = baseTy) (hs : ProjSpec fx.cx.structs baseTy o.off o.path idxs ty off path) :
    ∃ g P, v = .cref baseTy g P ∧ OrgOk c' c σ' e' (mkOrigin fx.cx st o.root ty path off o.dyn) (.cref ty g (P ++ idxKs idxs)) := by
  obtain ⟨g, P, hv, hroot, hrel⟩ := hp
  refine ⟨g, P, hty ▸ hv, g, P ++ idxKs idxs, rfl, fun g0 h0 _ => ?_, fun l hl => ?_⟩
  · obtain ⟨rfl, hP⟩ := hroot g0 h0 hdyn
    exact ⟨rfl, by rw [hP, projSpec_path hs]; rfl⟩
  · have hl' : expLin fx.cx st o.root off [] = .ok l := by rw [hdyn] at hl; exact hl
    obtain ⟨st₀, hst₀⟩ := hexp
    obtain ⟨l₀, hl₀⟩ := expLin_ok_of_ok (st' := st₀) (off' := o.off) hl'
    rw [hdyn] at hst₀
    have hol₀ : o.exp = .ok l₀ := by rw [hst₀]; exact hl₀
    have hr₀ := hrel l₀ hol₀
    rw [hty] at hr₀
    obtain ⟨wo, hwo, hr⟩ := projSpec_wo hs hsg.cxStructs hr₀
    rw [hwo] at hl'
    have hv := expLin_shift (c' := c') (σ' := σ') (e' := e') hl₀ hl'
    show ConstRel c' c ty g (P ++ idxKs idxs) (l.val c' σ' e')
    rw [hv]
    exact hr


/-- The reference to an element of an array reference, at an immediate index. -/
theorem orgOk_index {σ' : H.State} {e' : HEnv} {o : COrigin} {el : Ty} {len w k : Nat} {v : H.Val} (hsg : SecGood c' c fx.cx)
    (hdyn : o.dyn = []) (hexp : ∃ st₀, o.exp = expLin fx.cx st₀ o.root o.off o.dyn) (hp : OrgOk c' c σ' e' o v)
    (hty : o.ty = .array el len) (hw : words fx.cx.structs sizeFuel el = some w) :
    ∃ g P, v = .cref (.array el len) g P ∧
      OrgOk c' c σ' e' (mkOrigin fx.cx st o.root el (o.path ++ [k]) (o.off + k * w) o.dyn) (.cref el g (P ++ [k])) := by
  obtain ⟨g, P, hv, hroot, hrel⟩ := hp
  refine ⟨g, P, hty ▸ hv, g, P ++ [k], rfl, fun g0 h0 _ => ?_, fun l hl => ?_⟩
  · obtain ⟨rfl, hP⟩ := hroot g0 h0 hdyn
    exact ⟨rfl, by rw [hP]; rfl⟩
  · have hl' : expLin fx.cx st o.root (o.off + k * w) [] = .ok l := by rw [hdyn] at hl; exact hl
    obtain ⟨st₀, hst₀⟩ := hexp
    obtain ⟨l₀, hl₀⟩ := expLin_ok_of_ok (st' := st₀) (off' := o.off) hl'
    rw [hdyn] at hst₀
    have hol₀ : o.exp = .ok l₀ := by rw [hst₀]; exact hl₀
    have hr₀ := hrel l₀ hol₀
    rw [hty] at hr₀
    have hr := constRel_index hr₀ (by rw [← hsg.cxStructs]; exact hw) k
    have hv := expLin_shift (c' := c') (σ' := σ') (e' := e') hl₀ hl'
    show ConstRel c' c el g (P ++ [k]) (l.val c' σ' e')
    rw [hv, show 32 * (k * w) = 32 * w * k by ring]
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

theorem Inv.lin_eq {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {st₂ : St} (h : Inv fx c' c S st ρ e' e σ' σ)
    (hl : st₂.lin = st.lin) : Inv fx c' c S st₂ ρ e' e σ' σ := by
  refine ⟨h.rel, h.kept, h.hide, h.sub, h.org, h.agg, ?_⟩
  rw [hl]
  exact h.lin

/-- A reference statement of the input binds the new key to the reference; the output does nothing. -/
theorem stepOut_ref {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {s : HStmt} {d : Nat} {T : Ty} {o : COrigin} {v : H.Val}
    {bo : List HStmt} {o' : BOut H.Val H.State H.Outcome} (hinv : Inv fx c' c S st' ρ e' e σ' σ) (hok : WalkOk fx S st')
    (hd : st'.org.lookup d = some o) (horg : OrgOk c' c σ' e' o v) (hs : s.dsts = [(d, T)])
    (hstep : H.stepInst c I e σ s.inst = .ok [v] σ) (hfits : v.fitsIn c.structs T = true)
    (h : ExecBodyO (HLang c' I) C' e' bo σ' o') : StepOut fx c' c I C' S st' e σ s ρ bo o' := by
  have hS := hok.orgExt d o hd
  have hdis := hok.final.disjOrg d (by simp [hS])
  refine .inr (.inr ⟨[v], σ, e.insert d v, e', ρ, σ', .ok hstep, ?_, InjW.le_refl ρ, ?_, h⟩)
  · rw [hs]
    exact bindVals_single_fitsIn hfits
  · refine hinv.insert_in hok.final (.inl (by simp [hS])) (fun o₁ ho₁ => ?_) (fun ty o₁ ho₁ => ?_) (fun op hop => ?_)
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

/-- A reference statement of the input (`const.ref`, `const.proj`, `const.index`) against the output, which has nothing for it. -/
theorem ref_sim {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {s : HStmt} {bo : List HStmt}
    {o' : BOut H.Val H.State H.Outcome} (hspec : RefSpec fx st rest s st') (hinv : Inv fx c' c S st ρ e' e σ' σ)
    (hok : WalkOk fx S st') (hsg : SecGood c' c fx.cx) (hbound : ∀ x, Operand.var x ∈ s.inst.ops → ∃ v, e[x]? = some v)
    (h : ExecBodyO (HLang c' I) C' e' bo σ' o') : StepOut fx c' c I C' S st' e σ s ρ bo o' := by
  have hinv' : Inv fx c' c S st' ρ e' e σ' σ := hinv.lin_eq (by cases hspec <;> rfl)
  cases hspec with
  | @ref d g ty gl hfind hgl hcd hnk =>
    have hglob : c.global? g = some gl := by
      rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
    have hcd' : Ty.constData c.structs sizeFuel ty = true := by rw [← hsg.cxStructs]; exact hcd
    refine stepOut_ref hinv' hok (d := d) (by simp [St.addOrg]) (orgOk_ref (st := st) hsg hglob hgl) rfl ?_ ?_ h
    · simp [H.stepInst, hglob, hgl, hcd']
    · simp [H.Val.fitsIn]
  | @proj d T baseTy base idxs o ty off path hbo hty hne hs hT hnk =>
    cases base with
    | imm b n => simp [originOf] at hbo
    | var x =>
      have hlk := originOf_lookup hbo
      have hS := hok.orgExt x o (lookup_addOrg_ne hnk hlk)
      obtain ⟨v, hv⟩ := hbound x (by simp [H.HInst.ops])
      have hp := hinv.org x o hS v hv
      obtain ⟨g, P, hvv, hch⟩ := orgOk_proj (st := st) hsg (hok.final.noDyn x o hS) (hok.final.expOf x o hS) hp hty hs
      subst hvv
      subst hT
      refine stepOut_ref hinv' hok (d := d) (by simp [St.addOrg]) hch rfl ?_ ?_ h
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
      obtain ⟨v, hv⟩ := hbound x (by simp [H.HInst.ops])
      have hp := hinv.org x o hS v hv
      obtain ⟨g, P, hvv, hch⟩ := orgOk_index (st := st) (k := k) hsg (hok.final.noDyn x o hS) (hok.final.expOf x o hS) hp hty hw
      subst hvv
      subst hT
      refine stepOut_ref hinv' hok (d := d) (by simp [St.addOrg]) hch rfl ?_ ?_ h
      · exact stepInst_constIndex_imm hv
      · simp [H.Val.fitsIn]

end refs

end Fe.Sonatina.Stage3.Place.ConstData
