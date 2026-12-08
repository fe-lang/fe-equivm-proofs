import Fe.Sonatina.Stage3.Steps.InlineRaw

/-!
# The call and its results (`s4/inline`)

- `call_unique`: in a caller `hPre` accepts, the call's results are distinct and defined by no other parameter, phi or
  statement.
- `subst_var_other`, `subst_var_res`, `Raw.Ok.subOk`: what the results stand for.
- `bindEnv_get_nodup`, `bind_phis`: a binding's values at distinct keys.
- `stepTerm_ret`: only a `return` returns.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-- The declarations of a block. -/
def blockDecls (B : HBlock) : List (Nat × Ty) := B.phis.map (fun p => (p.dst, p.ty)) ++ B.body.flatMap (·.dsts)

theorem decls_eq (f : HFunc) : f.decls = f.params ++ f.blocks.flatMap blockDecls := rfl

theorem mem_blockDecls_phi {B : HBlock} {φ : Phi} (h : φ ∈ B.phis) : (φ.dst, φ.ty) ∈ blockDecls B :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_blockDecls_dst {B : HBlock} {s : HStmt} (h : s ∈ B.body) {d : Nat × Ty} (hd : d ∈ s.dsts) :
    d ∈ blockDecls B :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, h, hd⟩)

/-- In a caller `hPre` accepts, the call's results are distinct and defined nowhere else. -/
theorem call_unique {f : HFunc} (hpf : hPre f = true) {b : HBlock} (hb : b ∈ f.blocks)
    {pre post : List HStmt} {rs : List (Nat × Ty)} {i : HInst} (hbody : b.body = pre ++ ⟨rs, i⟩ :: post) :
    (rs.map (·.1)).Nodup ∧ (∀ p ∈ f.params, p.1 ∉ rs.map (·.1)) ∧
    (∀ B ∈ f.blocks, ∀ φ ∈ B.phis, φ.dst ∉ rs.map (·.1)) ∧
    (∀ B ∈ f.blocks, B.id ≠ b.id → ∀ s ∈ B.body, ∀ d ∈ s.dsts, d.1 ∉ rs.map (·.1)) ∧
    (∀ s ∈ pre ++ post, ∀ d ∈ s.dsts, d.1 ∉ rs.map (·.1)) := by
  have hn := hPre_decls_nodup hpf
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hb
  let X := f.params ++ l₁.flatMap blockDecls ++ b.phis.map (fun p => (p.dst, p.ty)) ++ pre.flatMap (·.dsts)
  let Y := post.flatMap (·.dsts) ++ l₂.flatMap blockDecls
  have hdecl : f.decls = X ++ rs ++ Y := by
    rw [decls_eq, hsplit]
    simp only [X, Y, List.flatMap_append, List.flatMap_cons, blockDecls, hbody, List.append_assoc,
      List.flatMap_nil, List.cons_append, List.nil_append, List.flatMap_cons]
  rw [hdecl, List.map_append, List.map_append] at hn
  obtain ⟨hXr, hY, hXrY⟩ := List.nodup_append.mp hn
  obtain ⟨-, hr, hXr'⟩ := List.nodup_append.mp hXr
  have notX : ∀ d ∈ X, d.1 ∉ rs.map (·.1) := fun d hd hr' =>
    hXr' d.1 (List.mem_map_of_mem hd) d.1 hr' rfl
  have notY : ∀ d ∈ Y, d.1 ∉ rs.map (·.1) := fun d hd hr' =>
    hXrY d.1 (List.mem_append_right _ hr') d.1 (List.mem_map_of_mem hd) rfl
  have inBlocks : ∀ B ∈ f.blocks, B.id ≠ b.id → ∀ d ∈ blockDecls B, d.1 ∉ rs.map (·.1) := by
    intro B hB hne d hd
    rw [hsplit] at hB
    rcases List.mem_append.mp hB with hB | hB
    · exact notX d (by simp only [X]; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, hd⟩))))
    · rcases List.mem_cons.mp hB with rfl | hB
      · exact absurd rfl hne
      · exact notY d (by simp only [Y]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨B, hB, hd⟩))
  refine ⟨hr, fun p hp => notX p (by simp only [X]; exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hp))), fun B hB φ hφ => ?_, fun B hB hne s hs d hd =>
      inBlocks B hB hne d (mem_blockDecls_dst hs hd), fun s hs d hd => ?_⟩
  · by_cases hBb : B.id = b.id
    · have hBe : B = b := by
        have hids := hPre_ids hpf
        rw [skel_blocks, List.map_map] at hids
        exact nodup_map_inj (g := fun B => B.id) (by simpa [H.HBlock.skel, Function.comp_def] using hids) hB hb hBb
      subst hBe
      exact notX (φ.dst, φ.ty) (by simp only [X]; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hφ)))
    · exact inBlocks B hB hBb _ (mem_blockDecls_phi hφ)
  · rcases List.mem_append.mp hs with hs | hs
    · exact notX d (by simp only [X]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, hd⟩))
    · exact notY d (by simp only [Y]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, hd⟩))

/-! ## What the results stand for -/

theorem subst_var (rs : List (Nat × Ty)) (res : List Operand) (y : Nat) : subst rs res (.var y) =
    match (rs.zip res).find? (·.1.1 == y) with
    | some (_, o) => o
    | none => .var y := rfl

theorem subst_var_other {rs : List (Nat × Ty)} {res : List Operand} {y : Nat} (hy : y ∉ rs.map (·.1)) :
    subst rs res (.var y) = .var y := by
  rw [subst_var, List.find?_eq_none.mpr]
  intro q hq hqy
  have : q.1.1 = y := by simpa using hqy
  exact hy (this ▸ List.mem_map_of_mem (List.of_mem_zip hq).1)

theorem subst_var_res : ∀ {rs : List (Nat × Ty)} {res : List Operand}, (rs.map (·.1)).Nodup →
    ∀ (hl : rs.length = res.length) {i : Nat} (hi : i < rs.length),
      subst rs res (.var (rs[i]).1) = res[i]'(by omega)
  | [], _, _, _, i, hi => nomatch hi
  | d :: rs, [], _, hl, _, _ => by simp at hl
  | d :: rs, o :: res, hn, hl, i, hi => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases i with
    | zero => simp [subst]
    | succ i =>
      have ih := subst_var_res hn.2 (by simpa using hl) (i := i) (by simpa using hi)
      have hne : d.1 ≠ (rs[i]'(by simpa using hi)).1 := fun he =>
        hn.1 (he ▸ List.mem_map_of_mem (List.getElem_mem _))
      rw [subst_var] at ih ⊢
      have hb : (d.1 == (rs[i]'(by simpa using hi)).1) = false := by simpa using hne
      simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hb] at ih ⊢
      exact ih

theorem subst_imm (rs : List (Nat × Ty)) (res : List Operand) (n v : Nat) : subst rs res (.imm n v) = .imm n v := rfl

theorem Raw.Ok.subOk {structs : List (String × List Ty)} {f g : HFunc} {R : Raw} (h : R.Ok structs f g) :
    SubOk f.ids R.rsIds R.sub := by
  refine ⟨fun y hy => subst_var_other hy, fun n v => rfl, fun r hr x hx hk => ?_⟩
  have hlt := lt_nextVal hk
  unfold Raw.sub at hx
  rw [subst_var] at hx
  cases hf : (R.rs.zip R.res).find? (·.1.1 == r) with
  | none => rw [hf] at hx; simp [Operand.ids] at hx; rw [hx]; exact hr
  | some q =>
    rw [hf] at hx
    have hq : q.2 ∈ R.res := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
    have := h.resFresh q.2 hq x hx
    omega

/-! ## Bindings at distinct keys -/

theorem fold_get_nodup : ∀ (l : List ((Nat × Ty) × H.Val)) (e : H.HEnv), (l.map (·.1.1)).Nodup →
    ∀ p ∈ l, (l.foldl (fun env (d, v) => env.insert d.1 v) e)[p.1.1]? = some p.2
  | [], _, _, p, hp => nomatch hp
  | q :: l, e, hn, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [fold_insert_other _ l _ hn.1, insert_get, if_pos rfl]
    · exact fold_get_nodup l _ hn.2 p hp

/-- The value a binding gives a key `ds[i]`, when the keys are distinct. -/
theorem bindEnv_get_nodup {e : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} (hn : (ds.map (·.1)).Nodup)
    (hl : ds.length = vs.length) {i : Nat} (hi : i < ds.length) :
    (bindEnv e ds vs)[(ds[i]).1]? = some (vs[i]'(by omega)) := by
  have hz : (ds.zip vs).map (fun x : (Nat × Ty) × H.Val => x.1.1) = ds.map (·.1) := by
    rw [show (fun x : (Nat × Ty) × H.Val => x.1.1) = (fun x : Nat × Ty => x.1) ∘ Prod.fst from rfl,
      ← List.map_map, List.map_fst_zip (by omega)]
  have hmem : (ds[i], vs[i]'(by omega)) ∈ ds.zip vs := by
    have : (ds.zip vs)[i]'(by simp; omega) = (ds[i], vs[i]'(by omega)) := List.getElem_zip
    rw [← this]; exact List.getElem_mem _
  exact fold_get_nodup _ e (hz ▸ hn) _ hmem

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM f = some vs →
    ∀ {i : Nat} (hi : i < l.length), ∃ v, vs[i]? = some v ∧ f l[i] = some v
  | [], _, _, _, hi => nomatch hi
  | a :: l, vs, h, i, hi => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    cases i with
    | zero => exact ⟨v, rfl, hv⟩
    | succ i => exact mapM_get hvs' (by simpa using hi)

/-- A binding of the values of a list of phis, at distinct keys: each phi's value is bound, and fits its type. -/
theorem bind_phis {structs : List (String × List Ty)} {f : Phi → Option H.Val} :
    ∀ {l : List Phi} {vs : List H.Val} {e e₁ : H.HEnv}, l.mapM f = some vs → (l.map (·.dst)).Nodup →
      H.bindVals structs e (l.map fun φ => (φ.dst, φ.ty)) vs = some e₁ →
      ∀ φ ∈ l, ∃ v, f φ = some v ∧ e₁[φ.dst]? = some v ∧ v.fitsIn structs φ.ty = true := by
  intro l vs e e₁ hm hn hb φ hφ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hφ
  have hlen := bindVals_length hb
  have hlv : l.length = vs.length := by simpa using hlen
  obtain ⟨rfl, -⟩ := bindVals_any hb e
  obtain ⟨v, hvi, hf⟩ := mapM_get hm hi
  have hvi' : vs[i]'(by omega) = v := (List.getElem?_eq_some_iff.mp hvi).2
  refine ⟨v, hf, ?_, ?_⟩
  · have hn' : ((l.map fun φ => (φ.dst, φ.ty)).map (·.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hn
    have := bindEnv_get_nodup (e := e) hn' hlen (i := i) (by simpa using hi)
    simp only [List.getElem_map] at this
    rw [this, hvi']
  · unfold H.bindVals at hb
    split at hb
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hmem : ((l[i].dst, l[i].ty), vs[i]'(by omega)) ∈ (l.map fun φ => (φ.dst, φ.ty)).zip vs := by
        have : ((l.map fun φ => (φ.dst, φ.ty)).zip vs)[i]'(by simp; omega) =
            ((l.map fun φ => (φ.dst, φ.ty))[i]'(by simpa using hi), vs[i]'(by omega)) := List.getElem_zip
        rw [List.getElem_map] at this
        rw [← this]; exact List.getElem_mem _
      have := hc.2 _ hmem
      rw [hvi'] at this
      exact this
    · cases hb

/-- Only a `return` returns. -/
theorem stepTerm_ret {I : Ethereum.ExecutionEnv} {env : H.HEnv} {st : H.State} {t : HTerm} {vs : List H.Val}
    (h : H.stepTerm I env st t = .ret vs) : ∃ os, t = .base (.ret os) := by
  cases t with
  | base t =>
    cases t
    case ret os => exact ⟨os, rfl⟩
    all_goals (simp only [H.stepTerm] at h; repeat' split at h)
    all_goals exact absurd h (fun h' => H.TRes.noConfusion h')
  | _ =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals exact absurd h (fun h' => H.TRes.noConfusion h')

/-- In a caller `hPre` accepts, a block is the one its id finds. -/
theorem block_of_mem {f : HFunc} (hpf : hPre f = true) {b : HBlock} (hb : b ∈ f.blocks) : f.block? b.id = some b := by
  have hids := hPre_ids hpf
  rw [skel_blocks, List.map_map] at hids
  have hids' : (f.blocks.map (·.id)).Nodup := by simpa [H.HBlock.skel, Function.comp_def] using hids
  unfold HFunc.block?
  have hsome : (f.blocks.find? (·.id == b.id)).isSome = true :=
    List.find?_isSome.mpr ⟨b, hb, by simp⟩
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hb']
  have hm := List.mem_of_find?_eq_some hb'
  have hid : b'.id = b.id := by simpa using List.find?_some hb'
  rw [nodup_map_inj (g := fun B => B.id) hids' hm hb hid]

/-- No argument of the call is one of its results: the arguments' definitions dominate the call. -/
theorem args_not_results {f : HFunc} (hpf : hPre f = true) {b : HBlock} (hb : b ∈ f.blocks)
    {pre post : List HStmt} {rs : List (Nat × Ty)} {n : String} {args : List Operand}
    (hbody : b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post) (hr : (f.dom.reach.find? b.id).isSome = true) :
    ∀ a ∈ args, ∀ x ∈ a.ids, x ∉ rs.map (·.1) := by
  obtain ⟨hnd, hpar, hphi, hother, hpp⟩ := call_unique hpf hb hbody
  have hbl := block_of_mem hpf hb
  have hs : b.body[pre.length]? = some ⟨rs, .base (.call n args)⟩ := by rw [hbody]; simp
  intro a ha x hx hxr
  cases a with
  | imm => simp [Operand.ids] at hx
  | var y =>
    simp only [Operand.ids, List.mem_singleton] at hx
    subst hx
    have hdom := MemLeg.ops_domAt hpf hbl hr hs (.var x)
      (by simp [HInst.args, HInst.skel, Inst.args, ha]) x rfl
    rcases hdom with hp | ⟨blk, hblk, hph | ⟨j, hj, s, hs', hd⟩⟩ | ⟨d, hne, -, blk, hblk, hdef⟩
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      exact hpar p hp' hxr
    · rw [skel_block?, hbl] at hblk
      cases hblk
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
      exact hphi b hb φ hφ hxr
    · rw [skel_block?, hbl] at hblk
      cases hblk
      simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
      obtain ⟨s₀, hs₀, rfl⟩ := hs'
      have hs₀' : s₀ ∈ pre := by
        rw [hbody, List.getElem?_append_left (by omega)] at hs₀
        exact List.mem_of_getElem? hs₀
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
      exact hpp s₀ (List.mem_append_left _ hs₀') d hd' hxr
    · rw [skel_block?] at hblk
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hblk
      have hBm := List.mem_of_find?_eq_some hB
      have hBid : B.id = d := by simpa using List.find?_some hB
      rcases hdef with hph | ⟨s, hs, hd⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact hphi B hBm φ hφ hxr
      · simp only [H.HBlock.skel, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hd
        exact hother B hBm (by rw [hBid]; exact hne) s₀ hs₀ dd hdd hxr

end Fe.Sonatina.Stage3.Place.Inline
