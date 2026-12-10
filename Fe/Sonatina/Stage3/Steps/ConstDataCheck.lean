import Fe.Sonatina.Stage3.Steps.ConstDataSec

/-!
# What `checkFunc` establishes of a changed function (`s3/constdata`, stage 3)

`checkFunc_ok`: when `checkFunc cx f f'` accepts, the walk's final state `S` and the pair of functions satisfy `FuncFacts` (and every
block pair of the function `BlockFacts`): the parameters of the output are the input's, `constref` ones `i256`; the walk's tables are `Final`;
the phis and terminators are the input's with the renaming; the output defines none of the ids the pass removed.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem org0_mem {f : HFunc} {p : Nat} {o : COrigin} (h : (p, o) ∈ org0Of f) :
    ∃ t, (p, Ty.constRef t) ∈ f.params ∧ o = ⟨.param p, t, [], 0, [], .ok ⟨none, 0, [(p, 1)]⟩, none⟩ := by
  unfold org0Of at h
  obtain ⟨⟨p', T⟩, hp, ho⟩ := List.mem_filterMap.mp h
  cases T with
  | constRef t =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨t, hp, rfl⟩
  | _ => simp at ho

/-- The walk's initial state: the parameters that are references, each its own origin. -/
theorem good_init {cx : Cx} {f : HFunc}
    (hcd : ∀ p t, (p, Ty.constRef t) ∈ f.params → Ty.constData cx.structs sizeFuel t = true) :
    Good (fxOf cx f) { org := org0Of f } := by
  have hkey : ∀ x, ((org0Of f).lookup x).isSome = true → ∃ t, (x, Ty.constRef t) ∈ f.params := fun x hx => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨t, ht, -⟩ := org0_mem (mem_of_lookup ho)
    exact ⟨t, ht⟩
  have hfresh : ∀ x, (∃ t, (x, Ty.constRef t) ∈ f.params) → (fxOf cx f).fresh x = false := fun x ⟨t, ht⟩ => by
    have : x ∈ f.ids := by
      simp only [H.HFunc.ids, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨(x, Ty.constRef t), ht, rfl⟩)
    show ((f.idSet.find? x).isNone) = false
    rw [HFunc.not_in_idSet]; simp [this]
  have hrefs : ∀ x, (∃ t, (x, Ty.constRef t) ∈ f.params) → x ∈ (fxOf cx f).refParams := fun x hx =>
    mem_refParams.mpr hx
  refine ⟨?_, fun k hk => by simp at hk, List.nodup_nil, fun q hq => by simp at hq⟩
  exact
    { ownedFresh := fun x hx => by simp [St.ids] at hx
      keysFresh := fun x hx => by
        rcases hx with hx | hx | hx
        · exact hfresh x (hkey x hx)
        · simp at hx
        · simp at hx
      paramsOrg := fun p hp => lookup_isSome_of_key hp
      paramsStatic := fun p hp o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        rfl
      expWithin := fun x o l ho hl t ht' => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        cases hl
        simp only [List.mem_singleton] at ht'
        subst ht'
        exact .inl (hrefs x ⟨t, ht⟩)
      aggWithin := fun x ty o l ho _ => by simp at ho
      dynOk := fun x o ho y hy => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        simp at hy
      aggDynOk := fun x ty o ho => by simp at ho
      expOf := fun x o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        exact ⟨{}, rfl⟩
      aggExpOf := fun x ty o ho => by simp at ho
      disjOrg := fun x hx => by simp
      subTagged := fun k y hk => by simp at hk
      ownedND := List.nodup_nil
      paramsFresh := fun p hp => hfresh p (mem_refParams.mp hp)
      orgData := fun x o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        exact hcd x t ht
      rootOk := fun x o ho p hp => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        cases hp
        exact hrefs x ⟨t, ht⟩
      keysStmt := fun x hx hnp => by
        rcases hx with hx | hx | hx
        · exact absurd (hrefs x (hkey x hx)) hnp
        · simp at hx
        · simp at hx
      aggData := fun x ty o ho => by simp at ho
      subVar := fun k op hk => by simp at hk }

/-! ## The blocks in the walk's order -/

theorem insertDepth_mem (key : Nat → Nat) (x : HBlock × HBlock) :
    ∀ (acc : List (HBlock × HBlock)) (pr : HBlock × HBlock), pr ∈ byDepth.insertDepth key x acc ↔ pr = x ∨ pr ∈ acc
  | [], pr => by simp [byDepth.insertDepth]
  | y :: ys, pr => by
    unfold byDepth.insertDepth
    split
    · simp
    · simp only [List.mem_cons, insertDepth_mem key x ys pr]
      tauto

theorem byDepth_mem (key : Nat → Nat) :
    ∀ (l acc : List (HBlock × HBlock)) (pr : HBlock × HBlock), pr ∈ byDepth key acc l ↔ pr ∈ acc ∨ pr ∈ l
  | [], acc, pr => by simp [byDepth]
  | x :: rest, acc, pr => by
    unfold byDepth
    rw [byDepth_mem key rest, insertDepth_mem]
    simp only [List.mem_cons]
    tauto

theorem ids_of_zip : ∀ (l l' : List HBlock), l.length = l'.length → ((l.zip l').all fun (b, b') => b.id == b'.id) = true →
    l.map (·.id) = l'.map (·.id)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: l, b' :: l', h, ha => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ha.1, ids_of_zip l l' (by simpa using h) ha.2⟩

/-! ## The ends of the blocks -/

theorem not_erased_var {st : St} {ops : List Operand} (hnv : ∀ x, ops.find? (erasedOp st) = some (.var x) → False) :
    ∀ o ∈ ops, ∀ x, o = .var x → (st.org.lookup x).isNone = true := by
  intro o ho x hx
  subst hx
  by_contra hcon
  have hp : erasedOp st (Operand.var x) = true := by
    cases h1 : st.org.lookup x with
    | some _ => simp [erasedOp, h1]
    | none => exact absurd (by simp [h1]) hcon
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨Operand.var x, ho, hp⟩)
  have hpo := List.find?_some ho'
  cases o' with
  | imm b n => exact absurd hpo (by simp [erasedOp])
  | var y => exact hnv y ho'

theorem checkEnds_ok {st : St} : ∀ {l : List (HBlock × HBlock)}, checkEnds st l = .ok () → ∀ pr ∈ l,
    pr.2.phis = pr.1.phis.map (mapPhi st.subOp) ∧
    (∀ φ ∈ pr.1.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x →
      (st.org.lookup x).isNone = true) ∧
    pr.2.term = pr.1.term.mapOps st.subOp ∧
    ∀ o ∈ pr.1.term.ops, ∀ x, o = .var x → (st.org.lookup x).isNone = true
  | [], _, pr, hpr => by simp at hpr
  | (b, b') :: rest, h, pr, hpr => by
    unfold checkEnds at h
    split at h
    · cases h
    next h1 =>
    split at h
    · cases h
    next hph =>
    split at h
    · cases h
    next h2 =>
    split at h
    · cases h
    next hnv =>
    split at h
    · cases h
    next h3 =>
    rcases List.mem_cons.mp hpr with rfl | hpr
    · refine ⟨by simpa using h2, fun φ hφ q hq x hx => ?_, by simpa using h3, not_erased_var hnv⟩
      have h1 := List.findSome?_eq_none_iff.mp hph φ hφ
      have h2 := List.findSome?_eq_none_iff.mp h1 q hq
      rw [hx] at h2
      dsimp only at h2
      have h2' : ¬ erasedOp st (Operand.var x) = true := fun hc => by
        rw [if_pos hc] at h2
        cases h2
      cases ho : st.org.lookup x with
      | some _ => exact absurd (by simp [erasedOp, ho]) h2'
      | none => simp
    · exact checkEnds_ok h pr hpr


theorem insertDepth_perm (key : Nat → Nat) (x : HBlock × HBlock) :
    ∀ acc : List (HBlock × HBlock), (byDepth.insertDepth key x acc).Perm (x :: acc)
  | [] => by simp [byDepth.insertDepth]
  | y :: ys => by
    unfold byDepth.insertDepth
    split
    · exact List.Perm.refl _
    · exact ((insertDepth_perm key x ys).cons y).trans (List.Perm.swap x y ys)

theorem byDepth_perm (key : Nat → Nat) : ∀ (l acc : List (HBlock × HBlock)), (byDepth key acc l).Perm (acc ++ l)
  | [], acc => by simp [byDepth]
  | x :: rest, acc => by
    unfold byDepth
    exact (byDepth_perm key rest _).trans (((insertDepth_perm key x acc).append_right rest).trans
      (List.perm_middle (l₁ := acc) (a := x) (l₂ := rest)).symm)

theorem find_zip_left {α κ : Type} [BEq κ] [LawfulBEq κ] (kf : α → κ) : ∀ (l l' : List α), l.map kf = l'.map kf →
    ∀ {k : κ} {x : α}, l.find? (fun a => kf a == k) = some x →
      ∃ x', l'.find? (fun a => kf a == k) = some x' ∧ (x, x') ∈ l.zip l'
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, a' :: l', h, k, x, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hb : (kf a == k) = true
    · simp only [List.find?_cons, hb] at hf
      cases hf
      refine ⟨a', ?_, by simp⟩
      simp only [List.find?_cons, ← h.1, hb]
    · simp only [List.find?_cons, hb] at hf
      obtain ⟨x', hx, hmem⟩ := find_zip_left kf l l' h.2 hf
      refine ⟨x', ?_, by simp [hmem]⟩
      simp only [List.find?_cons, ← h.1, hb]
      exact hx

/-- A successor of a reachable block, other than the entry, has the block's dominator-tree ancestor as its immediate dominator. -/
theorem valid_edge {f : Func} {T : Steps.DomTree} {e : Block} (hv : T.valid f = true) (he : f.blocks.head? = some e) {a d : Nat}
    {blk : Block} (hb : f.block? a = some blk) (hr : (T.reach.find? a).isSome = true) (hd : d ∈ blk.term.succs)
    (hne : d ≠ e.id) : ∃ p, T.idom.find? d = some p ∧ T.Anc p a :=
  Steps.DomTree.valid_edge_ne hv he hr ⟨blk, hb, hd⟩ hne

/-- A successor of a block is a block, and no block is the entry's. -/
theorem succ_block {f : HFunc} (hP : hPre f = true) {a d : Nat} {blk e : HBlock} (he : f.blocks.head? = some e)
    (hb : f.block? a = some blk) (hd : d ∈ blk.term.succs) : (∃ b, f.block? d = some b) ∧ d ≠ e.id := by
  have hc := hPre_cfgOk hP
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  unfold Func.cfgOk at hc
  rw [skel_head f he] at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have h1 := (hc.2 blk.skel hmem).1 d (by simpa [H.HBlock.skel, skel_succs] using hd)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h1
  refine ⟨?_, by simpa [H.HBlock.skel] using h1.1⟩
  have h2 := h1.2
  rw [Steps.NatMap.find?_ofListBy] at h2
  have h3 : (f.skel.block? d).isSome = true := h2
  rw [skel_block?] at h3
  exact Option.isSome_iff_exists.mp (by simpa using h3)

/-- The edges the check walked: a reachable block's every successor starts with forms and references the block ends with. -/
theorem checkEdges_ok {reach : Nat → Bool} {E : Ends} : ∀ {l : List (HBlock × HBlock)}, checkEdges reach E l = .ok () →
    ∀ pr ∈ l, reach pr.1.id = true → ∃ eb, E.lookup pr.1.id = some eb ∧
      ∀ d ∈ pr.1.term.succs, ∃ ed, E.lookup d = some ed ∧ edgeOk eb ed = true
  | [], _, pr, hpr, _ => by simp at hpr
  | (b, b') :: rest, h, pr, hpr, hr => by
    unfold checkEdges at h
    split at h
    · next hn =>
      rcases List.mem_cons.mp hpr with rfl | hpr
      · simp [hr] at hn
      · exact checkEdges_ok h pr hpr hr
    · split at h
      · cases h
      · next eb hlk =>
        split at h
        · cases h
        · next hfind =>
          rcases List.mem_cons.mp hpr with rfl | hpr
          · refine ⟨eb, hlk, fun d hd => ?_⟩
            have := List.find?_eq_none.mp hfind d hd
            cases hed : E.lookup d with
            | none => simp [hed] at this
            | some ed =>
              refine ⟨ed, rfl, ?_⟩
              simpa [hed] using this
          · exact checkEdges_ok h pr hpr hr

theorem startOk_of {fx : Fx} {b : HBlock} {S st : St} (hg : Good fx st) (hfz : st.fz = fzOf fx b)
    (hloc : ∀ x ∈ st.loc, (∀ o, S.org.lookup x = some o → ∀ y ∈ o.dyn, y.1 ∈ st.fz) ∧
      (∀ ty o, S.agg.lookup x = some (ty, o) → ∀ y ∈ o.dyn, y.1 ∈ st.fz)) : StartOk fx S st :=
  ⟨hg.fzFresh, fun p hp => by rw [hfz]; exact List.mem_append_left _ hp, hloc⟩

theorem fzOf_disj {fx : Fx} {b : HBlock} (hrp : ∀ p ∈ fx.refParams, p ∉ blockDefs b) :
    ∀ q ∈ blockDefs b, q ∉ fzOf fx b := by
  intro q hq hz
  simp only [fzOf, List.mem_append, List.mem_filter] at hz
  rcases hz with hz | ⟨-, hz⟩
  · exact hrp q hz hq
  · simp [hq] at hz

/-- An accepted pair of functions: the walk's final state, with the facts the simulation reads. -/
theorem checkFunc_ok {cx : Cx} {f f' : HFunc}
    (hsym : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) →
      n ∉ cx.blobs)
    (h : checkFunc cx f f' = .ok ()) : f'.name = f.name ∧ ∃ S, FuncFacts (fxOf cx f) S f f' := by
  unfold checkFunc at h
  split at h
  · cases h
  next hP =>
  split at h
  · cases h
  next hP' =>
  split at h
  · cases h
  next hname =>
  split at h
  · cases h
  next hrets =>
  split at h
  · cases h
  next hparams =>
  split at h
  · cases h
  next hlen =>
  split at h
  · cases h
  next hcd =>
  split at h
  · cases h
  next hids =>
  dsimp only at h
  split at h
  · cases h
  next stF idx E' EM hw =>
  split at h
  · cases h
  next hedgeOkF =>
  split at h
  · cases h
  next hceF =>
  split at h
  · cases h
  next hob =>
  split at h
  · cases h
  next hdiF =>
  split at h
  · cases h
  next hsc =>
  have hlen' : f.blocks.length = f'.blocks.length := by simpa using hlen
  have hidsEq : f.blocks.map (·.id) = f'.blocks.map (·.id) := ids_of_zip _ _ hlen' (by simpa using hids)
  have hcd' : ∀ p t, (p, Ty.constRef t) ∈ f.params → Ty.constData cx.structs sizeFuel t = true := fun p t ht => by
    have hall : f.params.all (refParamOk cx) = true := by simpa using hcd
    have := List.all_eq_true.mp hall (p, Ty.constRef t) ht
    simpa [refParamOk] using this
  have hdst : ∀ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), ∀ s ∈ pr.1.body, ∀ d ∈ s.dsts,
      DstOk (fxOf cx f) d.1 := by
    intro pr hpr s hs d hd
    have hpr' : pr ∈ f.blocks.zip f'.blocks := by
      rcases (byDepth_mem _ _ _ pr).mp hpr with h0 | h0
      · simp at h0
      · exact h0
    have hb : pr.1 ∈ f.blocks := (List.of_mem_zip hpr').1
    refine ⟨?_, pr.1, hb, s, hs, d, hd, rfl⟩
    have : d.1 ∈ f.ids := (HFunc.blockIn hb).dsts s hs d hd
    show ((f.idSet.find? d.1).isNone) = false
    rw [HFunc.not_in_idSet]; simp [this]
  have hPf : hPre f = true := by simpa using hP
  have hident : (f.blocks.zip f'.blocks).map (·.1.id) = f.blocks.map (·.id) := by
    rw [show (f.blocks.zip f'.blocks).map (·.1.id) = ((f.blocks.zip f'.blocks).map Prod.fst).map (·.id) from by
      rw [List.map_map]; rfl, List.map_fst_zip hlen'.le]
  have hnd : ((byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks)).map (·.1.id)).Nodup := by
    have h1 := (byDepth_perm ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) (f.blocks.zip f'.blocks) []).map (·.1.id)
    rw [List.nil_append, hident] at h1
    refine h1.nodup_iff.mpr ?_
    simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using hPre_ids hPf
  obtain ⟨st, hwalk0, hstEq, hidxM, hEM⟩ := walkBlocksF_ok (fxOf cx f)
    (Steps.NatMap.ofList f.decls) (natSet f.ids) (natSet ((org0Of f).map fun x : Nat × COrigin => x.1))
    (fun b => (Steps.domTree f.skel).idom.find? b)
    (Steps.NatMap.find?_ofList f.decls) (natSet_find?_isSome f.ids)
    (natSet_find?_isSome ((org0Of f).map fun x : Nat × COrigin => x.1)) { org := org0Of f } _ hw
  have horgEq : stF.org = st.org := by rw [hstEq]
  have hsubEq : stF.sub = st.sub := by rw [hstEq]
  have haggEq : stF.agg = st.agg := by rw [hstEq]
  have hscrEq : stF.scratch = st.scratch := by rw [hstEq]
  have hedgeOk : checkEdges (fun b => ((Steps.domTree f.skel).reach.find? b).isSome) E' (f.blocks.zip f'.blocks) = .ok () := by
    rwa [← checkEdgesF_eq _ E' EM hEM]
  have hce : checkEnds st (f.blocks.zip f'.blocks) = .ok () := by
    rwa [← checkEndsF_eq idx st hidxM]
  rw [horgEq, hsubEq, haggEq] at hob
  rw [horgEq, haggEq] at hdiF
  rw [hscrEq] at hsc
  have hdi : (st.org.flatMap (·.2.dyn) ++ st.agg.flatMap (·.2.2.dyn)).find? (fun y => !dynIndexOk (fxOf cx f) st y.1) = none := by
    have hdynEq : (fun y : Nat × Nat => !dynIndexOkF (natSet ((org0Of f).map (·.1))) idx y.1) =
        (fun y : Nat × Nat => !dynIndexOk (fxOf cx f) st y.1) := by
      funext y; rw [dynIndexOkF_eq (fxOf cx f) _ idx st (natSet_find?_isSome ((org0Of f).map (·.1))) hidxM]
    rwa [← hdynEq]
  obtain ⟨hgS, hext0, hES, -, -, hpairs⟩ := walkBlocks_spec (idom := fun b => (Steps.domTree f.skel).idom.find? b) (fx := fxOf cx f)
    (fun x => HFunc.not_in_idSet f x) _ _ _ []
    _ hwalk0 (good_init hcd') (fun k l hk => by simp [List.lookup] at hk) hdst
    (fun pr hpr φ hφ => by
      have hpr' : pr ∈ f.blocks.zip f'.blocks := by
        rcases (byDepth_mem _ _ _ pr).mp hpr with h0 | h0
        · simp at h0
        · exact h0
      have hb : pr.1 ∈ f.blocks := (List.of_mem_zip hpr').1
      have : φ.dst ∈ f.ids := (HFunc.blockIn hb).phiDst φ hφ
      show ((f.idSet.find? φ.dst).isNone) = false
      rw [HFunc.not_in_idSet]; simp [this])
    hnd (fun _ _ => rfl)
  have : Nonempty St := ⟨{}⟩
  choose! sIn sOut hgin hgout hxin hxout hwalk hEout hnone hstab hfzIn hintsIn hlocFz using hpairs
  have huniq : ∀ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks),
      ∀ pr' ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), pr.1.id = pr'.1.id → pr = pr' :=
    fun pr hpr pr' hpr' h => List.inj_on_of_nodup_map hnd hpr hpr' h
  let stIn : Nat → St := fun id =>
    if h : ∃ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), pr.1.id = id then sIn h.choose else {}
  let stOut : Nat → St := fun id =>
    if h : ∃ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), pr.1.id = id then sOut h.choose else {}
  have hIn : ∀ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), stIn pr.1.id = sIn pr := by
    intro pr hpr
    have h : ∃ pr' ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), pr'.1.id = pr.1.id := ⟨pr, hpr, rfl⟩
    simp only [stIn, dif_pos h]
    rw [huniq _ h.choose_spec.1 _ hpr h.choose_spec.2]
  have hOut : ∀ pr ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), stOut pr.1.id = sOut pr := by
    intro pr hpr
    have h : ∃ pr' ∈ byDepth ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) [] (f.blocks.zip f'.blocks), pr'.1.id = pr.1.id := ⟨pr, hpr, rfl⟩
    simp only [stOut, dif_pos h]
    rw [huniq _ h.choose_spec.1 _ hpr h.choose_spec.2]
  have hnot : ∀ x, st.erased x → outputBinds f' x = false := by
    intro x hx
    have hnone' := List.find?_eq_none.mp hob
    have hmem : x ∈ (st.org.map (·.1)) ++ (st.sub.map (·.1)) ++ (st.agg.map (·.1)) := by
      rcases hx with hx | hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec))
      · exact List.mem_append_left _ (List.mem_append_right _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec))
      · exact List.mem_append_right _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec)
    simpa [in_outputBindsSet] using hnone' x hmem
  have hdyn : FinalDyn (fxOf cx f) st := by
    have hall := List.find?_eq_none.mp hdi
    have key : ∀ y ∈ st.org.flatMap (·.2.dyn) ++ st.agg.flatMap (·.2.2.dyn), ¬ st.erased y.1 ∧ y.1 ∉ (fxOf cx f).refParams := by
      intro y hy
      have h1 : dynIndexOk (fxOf cx f) st y.1 = true := by simpa [fxOf, HFunc.idSet] using hall y hy
      simp only [dynIndexOk, Bool.and_eq_true] at h1
      obtain ⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩ := h1
      refine ⟨?_, fun hm => ?_⟩
      · rintro (h | h | h)
        · rw [Option.isNone_iff_eq_none.mp h1a] at h; cases h
        · rw [Option.isNone_iff_eq_none.mp h1c] at h; cases h
        · rw [Option.isNone_iff_eq_none.mp h1b] at h; cases h
      · simp [List.contains_iff_mem, hm] at h1d
    exact ⟨fun x o ho y hy => key y (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, o), mem_of_lookup ho, hy⟩)),
      fun x ty o ho y hy => key y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(x, (ty, o)), mem_of_lookup ho, hy⟩))⟩
  have hfr : ∀ x, x ∈ f.ids → (fxOf cx f).fresh x = false := fun x hx => by
    show ((f.idSet.find? x).isNone) = false
    rw [HFunc.not_in_idSet]; simp [hx]
  have hrpDef : ∀ blk ∈ f.blocks, ∀ p ∈ (fxOf cx f).refParams, p ∉ blockDefs blk := by
    intro blk hb p hp hdef
    obtain ⟨t, ht⟩ := mem_refParams.mp hp
    obtain ⟨-, hpd⟩ := hPre_params hPf
    simp only [blockDefs, List.mem_append, List.mem_map, List.mem_flatMap] at hdef
    rcases hdef with ⟨φ, hφ, rfl⟩ | ⟨s, hs, d, hd, rfl⟩
    · exact hPre_params_phis hPf blk hb φ hφ _ ht rfl
    · exact hpd blk hb s hs d hd _ ht rfl
  have hblocks : ∀ blk blk', (blk, blk') ∈ f.blocks.zip f'.blocks →
      BlockFacts (fxOf cx f) st blk blk' (stIn blk.id) (stOut blk.id) := by
    intro blk blk' hmem
    have hb : blk ∈ f.blocks := (List.of_mem_zip hmem).1
    have hb' : blk' ∈ f'.blocks := (List.of_mem_zip hmem).2
    have hmem' := (byDepth_mem ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) (f.blocks.zip f'.blocks) [] (blk, blk')).mpr (.inr hmem)
    obtain ⟨hphis, hphiNo, hterm, htermNo⟩ := checkEnds_ok hce (blk, blk') hmem
    rw [show blk.id = (blk, blk').1.id from rfl, hIn _ hmem', hOut _ hmem']
    exact
      { good := hgin _ hmem', goodOut := hgout _ hmem', extIn := hxin _ hmem', extOut := hxout _ hmem'
        fzIn := hfzIn _ hmem'
        intsIn := hintsIn _ hmem'
        phiFz := fun φ hφ => fzOf_disj (hrpDef blk hb) _ (List.mem_append_left _ (List.mem_map_of_mem hφ))
        walk := hwalk _ hmem', phis := hphis, term := hterm
        phiFr := fun φ hφ q hq x hx => hfr x ((HFunc.blockIn hb).phiOps φ hφ q hq x (by rw [hx]; simp [Operand.ids]))
        phiNo := hphiNo
        phiDst := fun φ hφ => ⟨hfr _ ((HFunc.blockIn hb).phiDst φ hφ), fun hE => by
          have h0 := hnot φ.dst hE
          have h1 : outputBinds f' φ.dst = true := by
            unfold outputBinds
            refine List.any_eq_true.mpr ⟨blk', hb', ?_⟩
            simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
            left
            rw [show blk'.phis = blk.phis.map (mapPhi st.subOp) from hphis]
            exact ⟨mapPhi st.subOp φ, List.mem_map_of_mem hφ, rfl⟩
          rw [h0] at h1
          cases h1⟩
        termFr := fun o ho x hx => hfr x ((HFunc.blockIn hb).term o ho x (by rw [hx]; simp [Operand.ids]))
        termNo := htermNo
        stmts := fun s hs => ⟨fun d hd => hdst (blk, blk') hmem' s hs d hd,
          fun o ho x hx => hfr x ((HFunc.blockIn hb).ops s hs o ho x (by rw [hx]; simp [Operand.ids])),
          hsym blk hb s hs⟩
        bodyFz := fun s hs d hd hz => by
          have hnd := hPre_blockDefs_nodup hPf blk hb
          have hdef : d.1 ∈ blockDefs blk :=
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hd⟩)
          rcases List.mem_append.mp hz with hz | hz
          · exact (List.nodup_append.mp hnd).2.2 _ hz _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hd⟩) rfl
          · exact fzOf_disj (hrpDef blk hb) _ hdef hz
        bodyNd := (List.nodup_append.mp (hPre_blockDefs_nodup hPf blk hb)).2.1
        out := fun s' hs' d hd hE => by
          have h0 := hnot d.1 hE
          have h1 : outputBinds f' d.1 = true := by
            unfold outputBinds
            refine List.any_eq_true.mpr ⟨blk', hb', ?_⟩
            simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
            right
            exact ⟨s', hs', d, hd, rfl⟩
          rw [h0] at h1
          cases h1 }
  have hpairOf : ∀ x blk, f.block? x = some blk → ∃ blk', (blk, blk') ∈ f.blocks.zip f'.blocks := fun x blk hb => by
    obtain ⟨blk', -, hmem⟩ := find_zip_left (fun b : HBlock => b.id) f.blocks f'.blocks hidsEq (k := x) (x := blk) hb
    exact ⟨blk', hmem⟩
  have hentry : ∀ e, f.blocks.head? = some e → (stIn e.id).lin = [] ∧ (stIn e.id).loc = [] ∧ StartOk (fxOf cx f) st (stIn e.id) := by
    intro e he
    have hbe : f.block? e.id = some e := by
      cases hf : f.blocks with
      | nil => rw [hf] at he; cases he
      | cons b bs =>
        rw [hf] at he
        cases he
        simp [H.HFunc.block?, hf, List.find?_cons]
    obtain ⟨e', hmem⟩ := hpairOf e.id e hbe
    have hmem' := (byDepth_mem ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) (f.blocks.zip f'.blocks) [] (e, e')).mpr (.inr hmem)
    rw [show e.id = (e, e').1.id from rfl, hIn _ hmem']
    have hn := hnone _ hmem' (Steps.DomTree.valid_entry (hPre_valid hPf) (skel_head f he)).2
    exact ⟨hn.1, hn.2, startOk_of (hgin _ hmem') (hfzIn _ hmem') (hlocFz _ hmem')⟩
  have hedge : ∀ a d blk, f.block? a = some blk → (f.dom.reach.find? a).isSome = true → Steps.Edge f.skel a d →
      (∀ k l, (stIn d).lin.lookup k = some l → (stOut a).lin.lookup k = some l ∧ l.stable (stIn d).fz = true) ∧
        (∀ x ∈ (stIn d).loc, x ∈ (stOut a).loc) ∧ StartOk (fxOf cx f) st (stIn d) := by
    intro a d blk hb hr hed
    obtain ⟨blk₂, hb₂, hd⟩ := edge_skel.mp hed
    rw [hb] at hb₂
    cases hb₂
    obtain ⟨e, he⟩ : ∃ e, f.blocks.head? = some e := by
      cases hf : f.blocks with
      | nil => exact absurd (List.mem_of_find?_eq_some hb) (by rw [hf]; simp)
      | cons e _ => exact ⟨e, rfl⟩
    obtain ⟨⟨bd, hbd⟩, -⟩ := succ_block hPf he hb (by simpa [H.HBlock.skel, skel_succs] using hd)
    obtain ⟨bd', hmemd⟩ := hpairOf d bd hbd
    obtain ⟨ba', hmema⟩ := hpairOf a blk hb
    have hmemd' := (byDepth_mem ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) (f.blocks.zip f'.blocks) [] (bd, bd')).mpr (.inr hmemd)
    have hmema' := (byDepth_mem ((fun b => ((depthMap (Steps.domTree f.skel) (f.blocks.zip f'.blocks)).find? b).getD 0)) (f.blocks.zip f'.blocks) [] (blk, ba')).mpr (.inr hmema)
    have hidd : bd.id = d := by simpa using List.find?_some hbd
    have hida : blk.id = a := by simpa using List.find?_some hb
    have hrr : ((Steps.domTree f.skel).reach.find? (blk, ba').1.id).isSome = true := by rw [show (blk, ba').1.id = a from hida]; exact hr
    obtain ⟨eb, hlkb, hsucc⟩ := checkEdges_ok hedgeOk (blk, ba') hmema hrr
    obtain ⟨ed, hlkd, hok⟩ := hsucc d (by simpa [H.HBlock.skel, skel_succs] using hd)
    have hEb := hEout _ hmema'
    have hEd := hEout _ hmemd'
    rw [hlkb] at hEb
    rw [show (bd, bd').1.id = d from hidd] at hEd
    rw [hlkd] at hEd
    obtain rfl := Option.some.inj hEb
    obtain rfl := Option.some.inj hEd
    simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    rw [← hidd, ← hida, hIn _ hmemd', hOut _ hmema']
    refine ⟨fun k l hk => ⟨hok.1 (k, l) (mem_of_lookup hk), ?_⟩, fun x hx => List.contains_iff_mem.mp (hok.2 x hx),
      startOk_of (hgin _ hmemd') (hfzIn _ hmemd') (hlocFz _ hmemd')⟩
    rw [hfzIn _ hmemd']
    exact hstab _ hmemd' k l hk
  refine ⟨by simpa using hname, st, ?_⟩
  exact
    { fx_f := rfl
      fresh := fun x => HFunc.not_in_idSet f x
      refs := rfl
      hP := hPf
      params := by simpa using hparams
      ids := hidsEq
      decls := rfl
      final := hgS.final
      dyn := hdyn
      org := fun p o ho hp => by
        have hS0 : ((org0Of f).lookup p).isSome = true := lookup_isSome_of_key hp
        obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp hS0
        have h1 := hext0.org p o₀ ho₀
        rw [ho] at h1
        obtain rfl := Option.some.inj h1
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho₀)
        exact ⟨t, ht, rfl, rfl, rfl, rfl⟩
      recs := ⟨stIn, stOut, hblocks, hentry, hedge⟩ }

end Fe.Sonatina.Stage3.Place.ConstData
