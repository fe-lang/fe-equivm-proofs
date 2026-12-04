import Fe.Sonatina.Stage3.Steps.ObjByvalFold
import Fe.Sonatina.Stage3.Steps.MemLegFunc

/-!
# The return folds in the simulation (`s3/s4b2`, mode R)

The facts of an accepted pair about its return folds read as the points they bear on (`beforeR_call`,
`beforeR_edge`, `dst_ne_r`), and the window of the allocation of a return fold's root: the input allocates the
root with the address and the bytes of the output's block of the hidden output, and the two blocks are paired
(`win_ralloc`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

section facts

variable {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)} {f f' : HFunc} {cx : Cx}
  {a : Nat} {zs us : List Nat}

theorem FnFacts.rfoldH_mem (F : FnFacts structs sigMap f f' cx a zs us) {R : RFold} (hR : R ∈ cx.hints.rfolds) :
    R.h ∈ cx.hid := by
  obtain ⟨p, i, -, hi, -⟩ := (F.rfolds R hR).typed
  exact List.mem_of_getElem? hi

theorem FnFacts.rfoldR_nd (F : FnFacts structs sigMap f f' cx a zs us) : (cx.hints.rfolds.map (·.r)).Nodup := by
  have h := F.domNd
  have hren : cx.ren = cx.hints.ren := by
    rw [congrArg Cx.hints F.cxdef]
    exact congrArg Cx.ren F.cxdef
  rw [hren] at h
  have hsub : (cx.hints.rfolds.map fun R => (R.r, R.h)).Sublist cx.hints.ren := by
    unfold Hints.ren
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have := (hsub.map Prod.fst).nodup h
  simpa [List.map_map, Function.comp_def] using this

theorem FnFacts.rfoldH_nd (F : FnFacts structs sigMap f f' cx a zs us) : (cx.hints.rfolds.map (·.h)).Nodup := by
  have h := F.imgNd
  have hren : cx.ren = cx.hints.ren := by
    rw [congrArg Cx.hints F.cxdef]
    exact congrArg Cx.ren F.cxdef
  rw [hren] at h
  have hsub : (cx.hints.rfolds.map fun R => (R.r, R.h)).Sublist cx.hints.ren := by
    unfold Hints.ren
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have := (hsub.map Prod.snd).nodup h
  simpa [List.map_map, Function.comp_def] using this

/-- Two return folds have two roots and two hidden outputs. -/
theorem FnFacts.rfold_ne (F : FnFacts structs sigMap f f' cx a zs us) {R R' : RFold} (hR : R ∈ cx.hints.rfolds)
    (hR' : R' ∈ cx.hints.rfolds) (hne : R' ≠ R) : R'.r ≠ R.r ∧ R'.h ≠ R.h :=
  ⟨fun h => hne (List.inj_on_of_nodup_map F.rfoldR_nd hR' hR h),
   fun h => hne (List.inj_on_of_nodup_map F.rfoldH_nd hR' hR h)⟩

/-- A statement that binds a return fold's root is the allocation of the root. -/
theorem FnFacts.dst_eq_r (F : FnFacts structs sigMap f f' cx a zs us) {R : RFold} (hR : R ∈ cx.hints.rfolds)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {d : Nat × Ty} (hd : d ∈ s.dsts) (hdr : d.1 = R.r) : b = R.b ∧ k = R.ia := by
  obtain ⟨blkR, hbR, haR⟩ := (F.rfolds R hR).site
  have hSd : StmtAt f.skel b k d.1 := stmtAt_of_hblock hb hs (List.mem_map_of_mem hd)
  have hSa : StmtAt f.skel R.b R.ia d.1 := stmtAt_of_hblock hbR haR (by simp [allocStmt, hdr])
  obtain ⟨h1, h2⟩ := hSd.unique (uniqueDefs_of F.hP) hSa
  exact ⟨h1, h2⟩

/-- A statement other than the allocation of a return fold's root does not bind the root. -/
theorem FnFacts.dsts_rfold (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hnr : ∀ R ∈ cx.hints.rfolds, ¬(b = R.b ∧ k = R.ia)) :
    ∀ d ∈ s.dsts, ∀ R ∈ cx.hints.rfolds, d.1 ≠ R.r :=
  fun d hd R hR h => hnr R hR (F.dst_eq_r hR hb hs hd h)

theorem isCallStmt_of_inst {s : HStmt} {g : String} {args : List Operand} (h : s.inst = .base (.call g args)) :
    isCallStmt s = true := by
  obtain ⟨d, i⟩ := s
  simp only at h
  subst h
  rfl

theorem block_head {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  cases hb : f.blocks with
  | nil => simp [hb] at h
  | cons x xs =>
    simp only [hb, List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?, hb]

theorem NoCallBefore.stmt {f : HFunc} {b n k : Nat} {blk : HBlock} {s : HStmt} (h : NoCallBefore f b n)
    (hkn : k < n) (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) : isCallStmt s = false := by
  have hmem : ∀ l : List HStmt, l = blk.body.take n → (∀ s' ∈ l, isCallStmt s' = false) → isCallStmt s = false := by
    intro l hl hc
    exact hc s (hl ▸ List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_take_of_lt hkn]; exact hs⟩)
  obtain ⟨e, he, hh⟩ := h
  rcases hh with ⟨hbe, hc⟩ | ⟨-, -, -, blk', hb', hc⟩
  · have : blk = e := by
      rw [hbe, block_head he] at hb
      exact (Option.some.inj hb).symm
    subst this
    exact hc s (List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_take_of_lt hkn]; exact hs⟩)
  · have : blk' = blk := by
      rw [hb] at hb'
      exact (Option.some.inj hb').symm
    subst this
    exact hc s (List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_take_of_lt hkn]; exact hs⟩)

/-- The statement at a point before a return fold's root is allocated is no call. -/
theorem FnFacts.beforeR_call (F : FnFacts structs sigMap f f' cx a zs us) {R : RFold} (hR : R ∈ cx.hints.rfolds)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hbef : BeforeR cx R b (k + 1)) : isCallStmt s = false := by
  rcases hbef with ⟨hbb, hk⟩ | ⟨hne, hbe⟩
  · subst hbb
    exact (F.rfolds R hR).nocall.stmt (by omega) hb hs
  · obtain ⟨e, he, hee⟩ := F.block_entry
    obtain ⟨e', he', hid⟩ := F.entryHead
    rw [he] at he'
    obtain rfl := Option.some.inj he'
    obtain ⟨e₂, he₂, hh⟩ := (F.rfolds R hR).nocall
    rw [he] at he₂
    obtain rfl := Option.some.inj he₂
    rcases hh with ⟨hbe', -⟩ | ⟨-, hc, -⟩
    · exact absurd (hbe'.trans hid) hne
    · have : blk = e := by
        rw [hbe, ← hid, block_head he] at hb
        exact (Option.some.inj hb).symm
      subst this
      exact hc s (List.mem_of_getElem? hs)

/-- The edges into the allocation's block come from the entry block, which is then before the allocation. -/
theorem FnFacts.beforeR_edge (F : FnFacts structs sigMap f f' cx a zs us) {R : RFold} (hR : R ∈ cx.hints.rfolds)
    {p d : Nat} {pblk : HBlock} (hpb : f.block? p = some pblk) (hd : d ∈ pblk.term.succs)
    (hbef : BeforeR cx R d 0) : BeforeR cx R p pblk.body.length := by
  obtain ⟨e, he, hid⟩ := F.entryHead
  have hmem : pblk ∈ f.blocks := List.mem_of_find?_eq_some hpb
  have hne : d ≠ cx.entry := hid ▸ MemLeg.no_entry_edge F.hP he hmem hd
  rcases hbef with ⟨hdR, -⟩ | ⟨-, hde⟩
  · subst hdR
    obtain ⟨e₂, he₂, hh⟩ := (F.rfolds R hR).nocall
    rw [he] at he₂
    obtain rfl := Option.some.inj he₂
    rcases hh with ⟨hbe, -⟩ | ⟨-, -, hp, -⟩
    · exact absurd (hbe.trans hid) hne
    · have hpid : pblk.id ∈ predsOf f R.b :=
        List.mem_map.mpr ⟨pblk, List.mem_filter.mpr ⟨hmem, by simpa using hd⟩, rfl⟩
      rw [hp] at hpid
      have hp1 : pblk.id = p := by simpa using List.find?_some hpb
      have hp2 : p = cx.entry := by
        rw [← hp1, ← hid]
        simpa using hpid
      exact Or.inr ⟨hne, hp2⟩
  · exact absurd hde hne

end facts

section windows

variable {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)} {f f' : HFunc} {cx : Cx} {a : Nat}
  {zs us : List Nat}

/-- The window of the allocation of a return fold's root: the input allocates the root with the address and the
    bytes of the output's block of the hidden output, and the two blocks are paired. -/
theorem win_ralloc (F : FnFacts c.structs sigMap f f' cx a zs us) {pd outBs : List Nat} {outTys : List Ty}
    {w : InjW} {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State} {R : RFold} {s : HStmt}
    (hb : f.block? b = some blk) (hsk : blk.body[k]? = some s) (hR : R ∈ cx.hints.rfolds) (hbR : b = R.b)
    (hk : k = R.ia) (hs : s = allocStmt R.r R.T) (hpd : ∀ bh, env'[R.h]? = some (.ptr bh 0) → bh ∈ pd)
    (hnofold : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = G.ia ∨ k = G.is)))
    (hs₀ : StRelW w st' st) (hid : HidInv c.structs pd outBs outTys w st')
    (hFA : FoldsAt c cx outBs w b k env' env st' st) :
    ∃ (st₁ : H.State) (w₁ : InjW) (bh br : Nat), HStep c I env st s (.ok [.ptr st.blocks.size 0] st₁) ∧
      H.bindVals c.structs env s.dsts [.ptr st.blocks.size 0] = some (env.insert R.r (.ptr st.blocks.size 0)) ∧
      InjW.le w w₁ ∧ w₁.priv = w.priv ∧ w₁.nL = w.nL ∧ w₁.nR = w.nR ∧ StRelW w₁ st' st₁ ∧
      HidInv c.structs pd outBs outTys w₁ st' ∧ env'[R.h]? = some (.ptr bh 0) ∧ br = st.blocks.size ∧
      w₁.inj.map bh = some br ∧
      FoldsAt c cx outBs w₁ b (k + 1) env' (env.insert R.r (.ptr st.blocks.size 0)) st' st₁ := by
  obtain ⟨hFF, hRA⟩ := hFA
  obtain ⟨hnone, bh, blkh, hq, hbh, hFr, hum, hp, hnL, hbo, hpos⟩ := hRA.1 R hR (Or.inl ⟨hbR, by omega⟩)
  have hFr' := hFr
  obtain ⟨n, hn, hsz, hbs, hkd, hA, hunw⟩ := hFr
  set fresh : List UInt8 := blkh.bytes.toList.map (MByte.valD fun _ => 0) with hfresh
  have hflen : fresh.length = n := by simp [hfresh, hbs]
  obtain ⟨hs₁, hnR, hrng⟩ := hs₀.allocObj_right n blkh.addr fresh
  have hbytes : (fresh.map MByte.unw).toArray = blkh.bytes := by
    apply Array.ext
    · simp [hflen, hbs]
    · intro i h1 h2
      obtain ⟨x, hx⟩ := hunw i h2
      simp [hfresh, hx, MByte.valD, MByte.val?]
  have hrel : BlockRel w.inj blkh ⟨n, (fresh.map MByte.unw).toArray, blkh.addr, .obj⟩ := by
    refine ⟨hsz, rfl, by simp [hflen, hbs], fun i h' h => ?_⟩
    obtain ⟨x, hx⟩ := hunw i h'
    have := (Array.ext_iff.mp hbytes).2 i h h'
    show MByteRel w.inj blkh.bytes[i] ((fresh.map MByte.unw).toArray)[i]
    rw [this, hx]
    exact .unw
  have hbr₁ : (st.allocObj n blkh.addr fresh).blocks[st.blocks.size]? =
      some ⟨n, (fresh.map MByte.unw).toArray, blkh.addr, .obj⟩ := by
    rw [H.allocObj_get?, if_pos rfl]
  obtain ⟨w₁, hle, hs₂, hpr, hnL₁, hnR₁, hmap, -, hother⟩ :=
    hs₁.pair_unmapped hbh hbr₁ hnL hnR hum hrng hp hrel
  have hbhd : bh ∈ pd := hpd bh hq
  have hdp : ∀ G' ∈ cx.hints.folds, (env.insert R.r (.ptr st.blocks.size 0))[G'.p]? = env[G'.p]? := by
    intro G' hG'
    obtain ⟨ty, hty⟩ := F.fold_param G' hG'
    rw [insert_get, if_neg]
    exact F.dst_ne_param hb hsk (d := (R.r, Ty.objRef R.T)) (by subst hs; simp [allocStmt]) hty
  have hdr : ∀ G' ∈ cx.hints.folds, (env.insert R.r (.ptr st.blocks.size 0))[G'.r]? = env[G'.r]? := by
    intro G' hG'
    rw [insert_get, if_neg]
    exact fun h => F.foldr_ne_rfoldr hG' hR h.symm
  have hdR : ∀ R' ∈ cx.hints.rfolds, R' ≠ R →
      (env.insert R.r (.ptr st.blocks.size 0))[R'.r]? = env[R'.r]? := by
    intro R' hR' hne
    rw [insert_get, if_neg]
    exact fun h => (F.rfold_ne hR hR' hne).1 h.symm
  refine ⟨_, w₁, bh, st.blocks.size, ?_, ?_, hle, hpr, hnL₁, hnR₁, hs₂, ?_, hq, rfl, hmap, ?_, ?_⟩
  · subst hs
    exact .objAlloc rfl hn hA (by simpa using hflen)
  · subst hs
    have := bindVals_of_fitsEach (structs := c.structs) (env := env) (ds := [(R.r, Ty.objRef R.T)])
      (vs := [H.Val.ptr st.blocks.size 0]) rfl (by simp [H.Val.fitsEach, H.Val.fitsIn])
    simpa [allocStmt] using this
  · exact { fresh := hid.fresh, unm := fun b' hb' hnp => ⟨by
              rw [hother b' (fun e => hnp (e ▸ hbhd))]; exact (hid.unm b' hb' hnp).1,
            by rw [hpr]; exact (hid.unm b' hb' hnp).2⟩ }
  · intro hbe
    obtain ⟨hQ, hB, hF⟩ := hFF hbe
    have hfk : ∀ G ∈ cx.hints.folds, G.ia ≠ k ∧ G.is ≠ k := fun G hG =>
      ⟨fun h => hnofold G hG ⟨hbe, Or.inl h.symm⟩, fun h => hnofold G hG ⟨hbe, Or.inr h.symm⟩⟩
    refine ⟨hQ, ?_, fun G hG => ?_⟩
    · intro G hG G' hG' hne hia hle1 hia' hle1' br₁ br₂ h1 h2
      have n1 := (hfk G hG).1
      have n2 := (hfk G' hG').1
      exact hB G hG G' hG' hne (by omega) (by omega) (by omega) (by omega) br₁ br₂
        (by rw [← hdr G hG]; exact h1) (by rw [← hdr G' hG']; exact h2)
    · obtain ⟨hPre, hAl⟩ := hF G hG
      refine ⟨fun hk1 => ?_, fun hia hk1 => ?_⟩
      · obtain ⟨bq, blkq, a₀, hqv, hbq, hH, hp', hnL', hunm, hpriv, hnout, hpos'⟩ := hPre (by omega)
        exact ⟨bq, blkq, a₀, hqv, hbq, hH.mono hle.inj, by rw [hdp G hG]; exact hp', by rw [hnL₁]; exact hnL',
          by rw [hother bq (fun e => hnout (by rw [e]; exact hbo))]; exact hunm, by rw [hpr]; exact hpriv,
          hnout, hpos'⟩
      · have hn1 := (hfk G hG).1
        obtain ⟨bq', blkq', br', blkr', hq', hbq', hr', hbr', hshape, haddr, hnR', hunr'⟩ :=
          hAl (by omega) (by omega)
        have hlt := (Array.getElem?_eq_some_iff.mp hbr').1
        refine ⟨bq', blkq', br', blkr', hq', hbq', by rw [hdr G hG]; exact hr', ?_, hshape, haddr,
          by rw [hnR₁]; exact hnR', ?_⟩
        · rw [allocObj_get?_lt _ _ _ _ hlt]
          exact hbr'
        · intro x' hx'
          by_cases hxb : x' = bh
          · subst hxb
            rw [hmap] at hx'
            have := Option.some.inj hx'
            omega
          · rw [hother x' hxb] at hx'
            exact hunr' x' hx'
  · refine ⟨fun R' hR' hbef' => ?_, fun R' hR' v hv => ?_, hRA.2.2⟩
    · by_cases hRR : R' = R
      · subst hRR
        rcases hbef' with ⟨hb1, hk1⟩ | ⟨hne, hbe⟩
        · omega
        · exact absurd (hbR ▸ hbe) hne
      · obtain ⟨hn', bh', blkh', hq', hbl', hF', hum', hp', hnL', hbo', hpos'⟩ := hRA.1 R' hR' hbef'.pred
        have hne : bh' ≠ bh := fun e => (F.rfold_ne hR hR' hRR).2 (hRA.2.2 R' hR' R hR bh (e ▸ hq') hq)
        exact ⟨by rw [hdR R' hR' hRR]; exact hn', bh', blkh', hq', hbl', hF', by rw [hother bh' hne]; exact hum',
          by rw [hpr]; exact hp', by rw [hnL₁]; exact hnL', hbo', hpos'⟩
    · by_cases hRR : R' = R
      · subst hRR
        rw [insert_get, if_pos rfl] at hv
        exact ⟨bh, st.blocks.size, (Option.some.inj hv).symm, hq, hmap⟩
      · rw [hdR R' hR' hRR] at hv
        obtain ⟨bh', br', rfl, hq', hm'⟩ := hRA.2.1 R' hR' v hv
        exact ⟨bh', br', rfl, hq', hle.inj _ _ hm'⟩

/-- A call at a point before no return fold's root is allocated: the return folds hold at the next point. -/
theorem RAt.call (F : FnFacts c.structs sigMap f f' cx a zs us) {outBs : List Nat} {w w₁ : InjW} {b k : Nat}
    {blk : HBlock} {s : HStmt} {g : String} {args : List Operand} {env' env₁' env env₁ : HEnv}
    {st' st₁' : H.State} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hsi : s.inst = .base (.call g args)) (hRA : RAt c cx outBs w b k env' env st') (hle : InjW.le w w₁)
    (hr : ∀ R ∈ cx.hints.rfolds, env₁[R.r]? = env[R.r]?)
    (hh : ∀ R ∈ cx.hints.rfolds, env₁'[R.h]? = env'[R.h]?) :
    RAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' :=
  hRA.step hle (fun R hR hbef => absurd (F.beforeR_call hR hb hs hbef) (by rw [isCallStmt_of_inst hsi]; simp))
    (fun R hR hbef _ => absurd (F.beforeR_call hR hb hs hbef) (by rw [isCallStmt_of_inst hsi]; simp)) hr hh

end windows

end Fe.Sonatina.Stage3.Place.ObjByval
