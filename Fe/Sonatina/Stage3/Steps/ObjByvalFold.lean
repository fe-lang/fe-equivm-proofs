import Fe.Sonatina.Stage3.Steps.ObjByvalStep

/-!
# The entry folds in the simulation (`s3/s4b2`, mode F)

What an entry fold's windows need.  The facts of an accepted pair about its folds read as the points of the entry
block they bear on: from which statement an alias holds (`act`), what the statements before the store may and may not
be (`hact_stmt`, `call_after`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

section facts

variable {structs : List (String × List Ty)} {sigMap : List (String × SigPlan)} {f f' : HFunc} {cx : Cx}
  {a : Nat} {zs us : List Nat}

theorem FnFacts.block_entry (F : FnFacts structs sigMap f f' cx a zs us) :
    ∃ e, f.blocks.head? = some e ∧ f.block? cx.entry = some e := by
  obtain ⟨e, he, hid⟩ := F.entryHead
  refine ⟨e, he, ?_⟩
  rw [← hid]
  cases hb : f.blocks with
  | nil => simp [hb] at he
  | cons x xs =>
    simp only [hb, List.head?_cons, Option.some.injEq] at he
    subst he
    simp [HFunc.block?, hb]

theorem FnFacts.foldR_nd (F : FnFacts structs sigMap f f' cx a zs us) : (cx.hints.folds.map (·.r)).Nodup := by
  have h := F.domNd
  have hren : cx.ren = cx.hints.ren := by
    rw [congrArg Cx.hints F.cxdef]
    exact congrArg Cx.ren F.cxdef
  rw [hren] at h
  have hsub : (cx.hints.folds.map fun G => (G.r, G.q)).Sublist cx.hints.ren := by
    unfold Hints.ren
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  have := (hsub.map Prod.fst).nodup h
  simpa [List.map_map, Function.comp_def] using this

theorem FnFacts.foldr_ne_rfoldr (F : FnFacts structs sigMap f f' cx a zs us) {G : Fold} {R : RFold}
    (hG : G ∈ cx.hints.folds) (hR : R ∈ cx.hints.rfolds) : G.r ≠ R.r := by
  intro h
  have hd := F.domNd
  have hren : cx.ren = cx.hints.ren := by
    rw [congrArg Cx.hints F.cxdef]
    exact congrArg Cx.ren F.cxdef
  rw [hren] at hd
  simp only [Hints.ren, List.map_append, List.map_map, List.nodup_append] at hd
  obtain ⟨⟨⟨-, -, h1⟩, -, h2⟩, -, h3⟩ := hd
  exact h2 G.r (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨G, hG, rfl⟩))) R.r
    (List.mem_map.mpr ⟨R, hR, rfl⟩) h

theorem FnFacts.foldIs_nd (F : FnFacts structs sigMap f f' cx a zs us) : (cx.hints.folds.map (·.is)).Nodup :=
  (List.nodup_append.mp F.foldPos).1

theorem FnFacts.foldIa_nd (F : FnFacts structs sigMap f f' cx a zs us) : (cx.hints.folds.map (·.ia)).Nodup :=
  (List.nodup_append.mp F.foldPos).2.1

theorem FnFacts.foldIsIa (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ G ∈ cx.hints.folds, ∀ G' ∈ cx.hints.folds, G.is ≠ G'.ia := by
  intro G hG G' hG' h
  exact (List.nodup_append.mp F.foldPos).2.2 G.is (List.mem_map.mpr ⟨G, hG, rfl⟩) G'.ia
    (List.mem_map.mpr ⟨G', hG', rfl⟩) h

theorem FnFacts.act_fold (F : FnFacts structs sigMap f f' cx a zs us) {G : Fold} (hG : G ∈ cx.hints.folds) :
    cx.hints.act G.r = G.is + 1 := by
  unfold Hints.act
  split
  · rename_i G' hfind
    have hG' := List.mem_of_find?_eq_some hfind
    have hr : G'.r = G.r := by simpa using List.find?_some hfind
    have : G' = G := List.inj_on_of_nodup_map F.foldR_nd hG' hG hr
    subst this
    rfl
  · rename_i hfind
    have := List.find?_eq_none.mp hfind G hG
    simp at this

theorem FnFacts.act_spec (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ p ∈ cx.ren, cx.hints.act p.1 = 0 ∨
      ∃ G ∈ cx.hints.folds, p = (G.r, G.q) ∧ cx.hints.act p.1 = G.is + 1 := by
  intro p hp
  by_cases hex : ∃ G ∈ cx.hints.folds, G.r = p.1
  · obtain ⟨G, hG, hr⟩ := hex
    right
    have hmem : (G.r, G.q) ∈ cx.ren := (F.folds G hG).ren
    have hpG : (G.r, G.q) = p := List.inj_on_of_nodup_map F.domNd hmem hp hr
    refine ⟨G, hG, hpG.symm, ?_⟩
    rw [← hr]
    exact F.act_fold hG
  · left
    unfold Hints.act
    split
    · rename_i G hfind
      exact absurd ⟨G, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩ hex
    · rfl

/-- At a point of the entry block that is no fold's store, no alias becomes active at the next. -/
theorem FnFacts.hna (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat}
    (hk : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is)) :
    ∀ p ∈ cx.ren, b = cx.entry → cx.hints.act p.1 ≠ k + 1 := by
  intro p hp hb h
  rcases F.act_spec p hp with h0 | ⟨G, hG, rfl, hGa⟩
  · omega
  · exact hk G hG ⟨hb, by omega⟩

/-- The block of the entry is the head of the input's blocks. -/
theorem FnFacts.entry_blk (F : FnFacts structs sigMap f f' cx a zs us) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hbe : b = cx.entry) : f.blocks.head? = some blk := by
  obtain ⟨e, he, hee⟩ := F.block_entry
  rw [hbe, hee] at hb
  obtain rfl := Option.some.inj hb
  exact he

/-- At the end of the entry block, every alias is active. -/
theorem FnFacts.hend (F : FnFacts structs sigMap f f' cx a zs us) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) : b = cx.entry → ∀ p ∈ cx.ren, cx.hints.act p.1 ≤ blk.body.length := by
  intro hbe p hp
  have he := F.entry_blk hb hbe
  rcases F.act_spec p hp with h0 | ⟨G, hG, rfl, hGa⟩
  · omega
  · have := (F.folds G hG).store blk he
    have := (List.getElem?_eq_some_iff.mp this).1
    omega

/-- The input does not bind a parameter in a statement. -/
theorem FnFacts.dst_ne_param (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {d : Nat × Ty} (hd : d ∈ s.dsts)
    {p : Nat × Ty} (hp : p ∈ f.params) : d.1 ≠ p.1 := by
  intro e
  have hS : StmtAt f.skel b k d.1 := stmtAt_of_hblock hb hs (List.mem_map_of_mem hd)
  exact (hS.not_param (uniqueDefs_of F.hP) hp e.symm).elim

/-- An operand of a statement at a point of the entry block that is no store of a fold: the aliases it names are
    active there. -/
theorem FnFacts.hact_stmt (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hk : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is)) :
    ∀ o ∈ s.inst.ops, ∀ x, o = .var x → ∀ p ∈ cx.ren, p.1 = x → (b = cx.entry → cx.hints.act p.1 ≤ k) := by
  intro o ho x hox p hp hpx hbe
  rcases F.act_spec p hp with h0 | ⟨G, hG, rfl, hGa⟩
  · omega
  · by_cases hlt : k < G.is
    · exfalso
      have he := F.entry_blk hb hbe
      have hmem : s ∈ blk.body.take G.is := by
        refine List.mem_iff_getElem?.mpr ⟨k, ?_⟩
        rw [List.getElem?_take_of_lt hlt]
        exact hs
      refine (F.folds G hG).unused blk he s hmem o ho ?_
      subst hox
      simpa [Operand.ids] using hpx
    · have : k ≠ G.is := fun h => hk G hG ⟨hbe, h⟩
      omega

/-- A call at a point of the entry block that is no store of a fold comes after every fold's store. -/
theorem FnFacts.call_after (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hcall : ∃ g args, s.inst = .base (.call g args))
    (hk : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ k = G.is)) (hbe : b = cx.entry) :
    ∀ G ∈ cx.hints.folds, G.is < k := by
  intro G hG
  by_contra hlt
  have hlt' : k < G.is := by
    have : k ≠ G.is := fun h => hk G hG ⟨hbe, h⟩
    omega
  have he := F.entry_blk hb hbe
  have hmem : s ∈ blk.body.take G.is := by
    refine List.mem_iff_getElem?.mpr ⟨k, ?_⟩
    rw [List.getElem?_take_of_lt hlt']
    exact hs
  have h1 := (F.folds G hG).nocall blk he s hmem
  obtain ⟨g, args, hg⟩ := hcall
  obtain ⟨ds, i⟩ := s
  simp only at hg
  subst hg
  simp [isCallStmt] at h1

theorem paramsOk_spec {plan : SigPlan} {ps ps' : List (Nat × Ty)} {hid : List Nat}
    {byvals : List (Nat × Nat × Ty)} (h : paramsOk plan ps ps' = .ok (hid, byvals)) :
    hid = (ps'.take plan.outTys.length).map (·.1) ∧ (ps'.take plan.outTys.length).map (·.2) = plan.hiddenTys ∧
      ps.map (·.2) = plan.inParams ∧ (ps'.drop plan.outTys.length).length = ps.length ∧
      paramsOk.go plan.args ps (ps'.drop plan.outTys.length) = .ok byvals := by
  unfold paramsOk at h
  simp only at h
  split at h
  · cases h
  rename_i k1
  split at h
  · cases h
  rename_i k2
  split at h
  · rename_i bv hgo
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq, bne_iff_ne, ne_eq, not_not] at k1 k2
    exact ⟨rfl, k1, k2.1, k2.2, hgo⟩
  · cases h

/-- The by-value parameters the plan reads off are parameters of the input. -/
theorem paramsOk_go_mem : ∀ (ms : List ArgMode) (ps ps' : List (Nat × Ty)) (bv : List (Nat × Nat × Ty)),
    paramsOk.go ms ps ps' = .ok bv → ∀ p q T, (p, q, T) ∈ bv → ∃ ty, (p, ty) ∈ ps
  | [], ps, ps', bv, hgo, p, q, T, hm => by
    cases ps <;> cases ps' <;> simp [paramsOk.go] at hgo
    subst hgo
    simp at hm
  | .direct _ :: ms, ps, ps', bv, hgo, p, q, T, hm => by
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p₀ ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p₀' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · obtain ⟨ty, h⟩ := paramsOk_go_mem ms ps₀ ps₀' bv hgo p q T hm
      exact ⟨ty, List.mem_cons_of_mem _ h⟩
    · cases hgo
  | .byval T₀ :: ms, ps, ps', bv, hgo, p, q, T, hm => by
    cases ps with
    | nil => cases ps' <;> simp [paramsOk.go] at hgo
    | cons p₀ ps₀ =>
    cases ps' with
    | nil => simp [paramsOk.go] at hgo
    | cons p₀' ps₀' =>
    simp only [paramsOk.go] at hgo
    split at hgo
    · split at hgo
      · rename_i r hr
        simp only [Except.ok.injEq] at hgo
        subst hgo
        rcases List.mem_cons.mp hm with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact ⟨p₀.2, List.mem_cons_self ..⟩
        · obtain ⟨ty, h'⟩ := paramsOk_go_mem ms ps₀ ps₀' r hr p q T h
          exact ⟨ty, List.mem_cons_of_mem _ h'⟩
      · cases hgo
    · cases hgo

theorem FnFacts.fold_param (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ G ∈ cx.hints.folds, ∃ ty, (G.p, ty) ∈ f.params := by
  intro G hG
  have hbv := (F.folds G hG).byval
  have hdr := F.hdr
  cases hl : sigMap.lookup f.name with
  | none =>
    simp only [hl] at hdr
    rw [hdr.2.2.2] at hbv
    simp at hbv
  | some plan =>
    simp only [hl] at hdr
    obtain ⟨-, -, -, -, hgo⟩ := paramsOk_spec hdr.2
    exact paramsOk_go_mem _ _ _ _ hgo G.p G.q G.T hbv


/-- The ids the output's run keeps as they are: the hidden outputs and the by-value parameters' blocks. -/
def Cx.keepIds (cx : Cx) : List Nat := cx.hid ++ cx.byvals.map (·.2.1)

theorem FnFacts.keep_fresh (F : FnFacts structs sigMap f f' cx a zs us) :
    ∀ x ∈ cx.keepIds, ∀ T, ¬ f.Decl x T := fun x hx T =>
  ObjLower.not_decl_of_lookup_none (F.extraFresh x (List.mem_append.mpr (Or.inl hx))) T

theorem FnFacts.keep_not_zs (F : FnFacts structs sigMap f f' cx a zs us) : ∀ x ∈ cx.keepIds, x ∉ zs := by
  intro x hx hxz
  have := F.extraNd
  simp only [extraOf, List.nodup_append] at this
  exact this.2.2 x (by simpa [Cx.keepIds] using hx) x hxz rfl

theorem FnFacts.keep_q (F : FnFacts structs sigMap f f' cx a zs us) {G : Fold} (hG : G ∈ cx.hints.folds) :
    G.q ∈ cx.keepIds :=
  List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(G.p, G.q, G.T), (F.folds G hG).byval, rfl⟩))

theorem Cx.keepIds_hid {cx : Cx} {x : Nat} (h : x ∈ cx.hid) : x ∈ cx.keepIds := List.mem_append.mpr (Or.inl h)

/-- The results of a statement the pass keeps are no fold's root or parameter. -/
theorem FnFacts.dsts_fold (F : FnFacts structs sigMap f f' cx a zs us) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hsk : blk.body[k]? = some s) (hnone : ∀ d ∈ s.dsts, cx.ren.lookup d.1 = none) :
    ∀ d ∈ s.dsts, ∀ G ∈ cx.hints.folds, d.1 ≠ G.r ∧ d.1 ≠ G.p := by
  intro d hd G hG
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := lookup_of_mem F.domNd (F.folds G hG).ren
    rw [← h, hnone d hd] at this
    cases this
  · obtain ⟨ty, hty⟩ := F.fold_param G hG
    exact F.dst_ne_param hb hsk hd hty h

end facts

/-! ## What an entry fold still has to do -/

section inv

variable {c : H.Ctx} {I : ExecutionEnv}

/-- Before the store of the fold `F`: the output's block `bq` of the by-value parameter holds the copy `a₀` of the
    input's argument, unmapped and not frozen above the watermark; the input still has the argument. -/
def FoldPre (c : H.Ctx) (F : Fold) (outBs : List Nat) (w : InjW) (env' env : HEnv) (st' : H.State) : Prop :=
  ∃ (bq : Nat) (blkq : H.MemBlock) (a₀ : H.Val),
    env'[F.q]? = some (.ptr bq 0) ∧ st'.blocks[bq]? = some blkq ∧ HoldsBlk c.structs w.inj F.T a₀ blkq ∧
    env[F.p]? = some a₀ ∧ w.nL ≤ bq ∧ w.inj.map bq = none ∧ w.priv bq = none ∧ bq ∉ outBs ∧
    (∀ n, H.sizeOf c.structs sizeFuel F.T = some n → 0 < n)

/-- After the allocation of the fold `F`'s root: the input's block `br` is above the watermark, no output block maps
    to it, and it has the size and address of the output's block `bq`. -/
def FoldAlloc (c : H.Ctx) (F : Fold) (w : InjW) (env' env : HEnv) (st' st : H.State) : Prop :=
  ∃ (bq : Nat) (blkq : H.MemBlock) (br : Nat) (blkr : H.MemBlock),
    env'[F.q]? = some (.ptr bq 0) ∧ st'.blocks[bq]? = some blkq ∧
    env[F.r]? = some (.ptr br 0) ∧ st.blocks[br]? = some blkr ∧
    (∃ n, H.sizeOf c.structs sizeFuel F.T = some n ∧ blkr.size = n ∧ blkr.bytes.size = n) ∧
    blkr.addr = blkq.addr ∧ w.nR ≤ br ∧ (∀ x', w.inj.map x' ≠ some br)

theorem ptr_inj {a b o : Nat} (h : H.Val.ptr a o = H.Val.ptr b o) : a = b := by injection h

/-- The blocks, among `bs`, of the hidden outputs `hs` that a return fold names. -/
def rfBlocksOf (rfh : List Nat) : List Nat → List Nat → List Nat
  | h :: hs, b :: bs => if rfh.contains h then b :: rfBlocksOf rfh hs bs else rfBlocksOf rfh hs bs
  | _, _ => []

/-- The blocks of the hidden outputs the return folds name. -/
def rfBlocks (cx : Cx) (outBs : List Nat) : List Nat := rfBlocksOf (cx.hints.rfolds.map (·.h)) cx.hid outBs

theorem rfBlocksOf_sub (rfh : List Nat) : ∀ (hs bs : List Nat) {b : Nat}, b ∈ rfBlocksOf rfh hs bs → b ∈ bs
  | h :: hs, b₀ :: bs, b, hb => by
    simp only [rfBlocksOf] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (rfBlocksOf_sub rfh hs bs hb)
    · exact List.mem_cons_of_mem _ (rfBlocksOf_sub rfh hs bs hb)
  | [], _, _, hb => by simp [rfBlocksOf] at hb
  | _ :: _, [], _, hb => by simp [rfBlocksOf] at hb

theorem forall₂_exists_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_exists_mem hs a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- A hidden output's block is among the return folds' exactly when a return fold names the hidden output. -/
theorem rfBlocksOf_iff {env' : HEnv} (rfh : List Nat) {hs bs : List Nat}
    (hA : List.Forall₂ (fun h b => env'[h]? = some (.ptr b 0)) hs bs) :
    bs.Nodup → ∀ h ∈ hs, ∀ b, env'[h]? = some (.ptr b 0) → (b ∈ rfBlocksOf rfh hs bs ↔ rfh.contains h = true) := by
  induction hA with
  | nil => intro _ h hh; simp at hh
  | @cons h₀ b₀ hs₀ bs₀ hh₀ hrest ih =>
    intro hnd h hh b hb
    have hnd' := List.nodup_cons.mp hnd
    by_cases hhh : h = h₀
    · subst hhh
      have hbb : b = b₀ := ptr_inj (Option.some.inj (hb.symm.trans hh₀))
      subst hbb
      simp only [rfBlocksOf]
      split
      · rename_i hc
        exact ⟨fun _ => hc, fun _ => List.mem_cons_self ..⟩
      · rename_i hc
        simp only [hc]
        constructor
        · intro hm
          exact absurd (rfBlocksOf_sub rfh hs₀ bs₀ hm) hnd'.1
        · intro h; cases h
    · have hh' : h ∈ hs₀ := by
        rcases List.mem_cons.mp hh with h1 | h1
        · exact absurd h1 hhh
        · exact h1
      obtain ⟨b', hb'm, hb'⟩ := forall₂_exists_mem hrest h hh'
      have hbb : b = b' := ptr_inj (Option.some.inj (hb.symm.trans hb'))
      subst hbb
      have hne : b ≠ b₀ := fun e => hnd'.1 (e ▸ hb'm)
      have := ih hnd'.2 h hh' b hb
      simp only [rfBlocksOf]
      split
      · rw [List.mem_cons]
        constructor
        · rintro (h1 | h1)
          · exact absurd h1 hne
          · exact this.mp h1
        · intro h1
          exact Or.inr (this.mpr h1)
      · exact this

/-! ## What a return fold still has to do -/

/-- The point `(b, k)` of the input is before the allocation of the return fold's root: the allocation's block up to
    its statement, or, when that block is not the entry block, the entry block. -/
def BeforeR (cx : Cx) (R : RFold) (b k : Nat) : Prop :=
  (b = R.b ∧ k ≤ R.ia) ∨ (R.b ≠ cx.entry ∧ b = cx.entry)

/-- Before the allocation of the root `R.r`: the output's block of the hidden output is a fresh object of the root's
    type, unmapped and not frozen, above the watermark. -/
def RPre (c : H.Ctx) (R : RFold) (outBs : List Nat) (w : InjW) (env' : HEnv) (st' : H.State) : Prop :=
  ∃ (bh : Nat) (blkh : H.MemBlock), env'[R.h]? = some (.ptr bh 0) ∧ st'.blocks[bh]? = some blkh ∧
    FreshBlk c.structs R.T blkh ∧ w.inj.map bh = none ∧ w.priv bh = none ∧ w.nL ≤ bh ∧ bh ∈ outBs ∧
    (∀ n, H.sizeOf c.structs sizeFuel R.T = some n → 0 < n)

/-- The return folds at the point `(b, k)`: before the root's allocation it is unbound and the hidden output's block
    is as `RPre` says; once bound, the root is the input's block paired with the output's block of the hidden
    output.  Two folds have two hidden outputs' blocks. -/
def RAt (c : H.Ctx) (cx : Cx) (outBs : List Nat) (w : InjW) (b k : Nat) (env' env : HEnv)
    (st' : H.State) : Prop :=
  (∀ R ∈ cx.hints.rfolds, BeforeR cx R b k → env[R.r]? = none ∧ RPre c R outBs w env' st') ∧
  (∀ R ∈ cx.hints.rfolds, ∀ v, env[R.r]? = some v →
    ∃ bh br, v = .ptr br 0 ∧ env'[R.h]? = some (.ptr bh 0) ∧ w.inj.map bh = some br) ∧
  (∀ R ∈ cx.hints.rfolds, ∀ R' ∈ cx.hints.rfolds, ∀ bh,
    env'[R.h]? = some (.ptr bh 0) → env'[R'.h]? = some (.ptr bh 0) → R.h = R'.h)

theorem BeforeR.pred {cx : Cx} {R : RFold} {b k : Nat} (h : BeforeR cx R b (k + 1)) : BeforeR cx R b k := by
  rcases h with ⟨hb, hk⟩ | h
  · exact Or.inl ⟨hb, by omega⟩
  · exact Or.inr h

/-- The output's block of a hidden output stays as it was, unmapped and not frozen, through a step that frames the
    unmapped blocks. -/
theorem RPre.frame {c : H.Ctx} {R : RFold} {outBs : List Nat} {w w₁ : InjW} {env' env₁' : HEnv}
    {st' st₁' : H.State} (h : RPre c R outBs w env' st') (hpr : w₁.priv = w.priv) (hnL : w₁.nL = w.nL)
    (hh : env₁'[R.h]? = env'[R.h]?)
    (hout : ∀ b', b' < st'.blocks.size → w.inj.map b' = none →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none) :
    RPre c R outBs w₁ env₁' st₁' := by
  obtain ⟨bh, blkh, hq, hbl, hF, hum, hp, hnL', hbo, hpos⟩ := h
  obtain ⟨hbl', hum'⟩ := hout bh (Array.getElem?_eq_some_iff.mp hbl).1 hum
  exact ⟨bh, blkh, by rw [hh]; exact hq, by rw [hbl']; exact hbl, hF, hum', by rw [hpr]; exact hp,
    by rw [hnL]; exact hnL', hbo, hpos⟩

/-- A step that binds no return fold's root, leaves the hidden outputs' ids as they were and keeps the
    return folds' pre-states: the return folds hold at the next point. -/
theorem RAt.step {c : H.Ctx} {cx : Cx} {outBs : List Nat} {w w₁ : InjW} {b k b₁ k₁ : Nat}
    {env' env₁' env env₁ : HEnv} {st' st₁' : H.State}
    (hRA : RAt c cx outBs w b k env' env st') (hle : InjW.le w w₁)
    (hbef : ∀ R ∈ cx.hints.rfolds, BeforeR cx R b₁ k₁ → BeforeR cx R b k)
    (hpre : ∀ R ∈ cx.hints.rfolds, BeforeR cx R b₁ k₁ → RPre c R outBs w env' st' → RPre c R outBs w₁ env₁' st₁')
    (hr : ∀ R ∈ cx.hints.rfolds, env₁[R.r]? = env[R.r]?)
    (hh : ∀ R ∈ cx.hints.rfolds, env₁'[R.h]? = env'[R.h]?) :
    RAt c cx outBs w₁ b₁ k₁ env₁' env₁ st₁' := by
  obtain ⟨h1, h2, h3⟩ := hRA
  refine ⟨fun R hR hb => ?_, fun R hR v hv => ?_, fun R hR R' hR' bh h1' h2' => ?_⟩
  · obtain ⟨hn, hp⟩ := h1 R hR (hbef R hR hb)
    exact ⟨by rw [hr R hR]; exact hn, hpre R hR hb hp⟩
  · rw [hr R hR] at hv
    obtain ⟨bh, br, rfl, hq, hm⟩ := h2 R hR v hv
    exact ⟨bh, br, rfl, by rw [hh R hR]; exact hq, hle.inj _ _ hm⟩
  · rw [hh R hR] at h1'
    rw [hh R' hR'] at h2'
    exact h3 R hR R' hR' bh h1' h2'

/-- The blocks of two folds' by-value parameters are two. -/
def QDistinct (cx : Cx) (env' : HEnv) : Prop :=
  ∀ F ∈ cx.hints.folds, ∀ F' ∈ cx.hints.folds, ∀ bq,
    env'[F.q]? = some (.ptr bq 0) → env'[F'.q]? = some (.ptr bq 0) → F.q = F'.q

/-- The roots of two folds that are allocated and not yet stored are two blocks. -/
def BDistinct (cx : Cx) (k : Nat) (env : HEnv) : Prop :=
  ∀ G ∈ cx.hints.folds, ∀ G' ∈ cx.hints.folds, G ≠ G' → G.ia < k → k ≤ G.is → G'.ia < k → k ≤ G'.is →
    ∀ br br', env[G.r]? = some (.ptr br 0) → env[G'.r]? = some (.ptr br' 0) → br ≠ br'

/-- The folds at the point `k` of block `b` of the input: in the entry block, a fold whose store is not behind
    still has its parameter's block (`FoldPre`), and from its allocation on the root (`FoldAlloc`). -/
def FoldsAt (c : H.Ctx) (cx : Cx) (outBs : List Nat) (w : InjW) (b k : Nat) (env' env : HEnv)
    (st' st : H.State) : Prop :=
  (b = cx.entry → QDistinct cx env' ∧ BDistinct cx k env ∧ ∀ F ∈ cx.hints.folds,
    (k ≤ F.is → FoldPre c F outBs w env' env st') ∧
    (F.ia < k → k ≤ F.is → FoldAlloc c F w env' env st' st)) ∧
  RAt c cx outBs w b k env' env st'

/-- After the last store of a fold, a point of the entry block has nothing pending: only the blocks of the
    output's parameters stay as they were. -/
theorem FoldsAt.after {c : H.Ctx} {cx : Cx} {outBs : List Nat} {w w₁ : InjW} {b k : Nat}
    {env' env₁' env env₁ : HEnv} {st' st₁' st st₁ : H.State}
    (hFA : FoldsAt c cx outBs w b k env' env st' st) (hlast : ∀ G ∈ cx.hints.folds, G.is < k)
    (hq : ∀ G ∈ cx.hints.folds, env₁'[G.q]? = env'[G.q]?) (hRA : RAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁') :
    FoldsAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' st₁ := by
  refine ⟨fun hbe => ?_, hRA⟩
  obtain ⟨hQ, -⟩ := hFA.1 hbe
  refine ⟨fun G hG G' hG' bq h1 h2 => hQ G hG G' hG' bq (by rw [← hq G hG]; exact h1)
    (by rw [← hq G' hG']; exact h2), fun G hG G' hG' _ _ h => absurd h (by have := hlast G hG; omega),
    fun G hG => ⟨fun h => ?_, fun _ h => ?_⟩⟩
  · have := hlast G hG; omega
  · have := hlast G hG; omega

/-- The input stores a value in a block of the size of the value's type: the store succeeds. -/
theorem hstep_store_ok {env : HEnv} {st : H.State} {cc : Nat} {T : Ty} {v : Operand} {b n : Nat} {y : H.Val}
    {blk : H.MemBlock} {cs : List MByte} (hc : env[cc]? = some (.ptr b 0)) (hv : H.evalOp env v = some y)
    (hn : H.sizeOf c.structs sizeFuel T = some n) (hn0 : n ≠ 0) (hblk : st.blocks[b]? = some blk)
    (hsz : n ≤ blk.size) (hlt : n < 2 ^ 256) (hvt : Ty.vType c.structs sizeFuel T = true)
    (hfit : y.fitsIn c.structs T = true) (hcs : Val.cellsOf c.structs sizeFuel T y = some cs) :
    HStep c I env st (storeStmt c.structs cc T v) (.ok [] (st.write (.at b 0) cs)) := by
  have hc' : H.evalOp env (.var cc) = some (.ptr b 0) := hc
  have hrange := range_ptr_zero hblk hsz hlt hn0
  by_cases hht : Ty.hType c.structs sizeFuel T = true
  · have := Val.cellsOf_hType c.structs sizeFuel T y hht hfit
    rw [hcs] at this
    obtain rfl := Option.some.inj this
    exact .ok (by simp [storeStmt, storeInst, hht, H.stepInst, hc', hv, hn, hrange, hfit, H.Val.isScalar])
  · exact .ok (by simp [storeStmt, storeInst, hht, hvt, H.stepInst, hc', hv, hn, hrange, hfit, hcs, H.Val.isScalar])

theorem MByteRel.getD {inj : Inj} {cs' cs : List H.MByte} (h : List.Forall₂ (MByteRel inj) cs' cs) {i : Nat}
    (hi : i < cs'.length) : MByteRel inj (cs'.getD i (.byte 0)) (cs.getD i (.byte 0)) := by
  obtain ⟨hl, hr⟩ := List.forall₂_iff_get.mp h
  have h1 := hr i hi (hl ▸ hi)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] using h1

/-- A block of the size and address of one that holds a copy of `a₀`, written with `a₀`'s cells, is related to it. -/
theorem blockRel_written {structs : List (String × List Ty)} {inj : Inj} {T : Ty} {a₀ : H.Val}
    {cs₀ : List MByte} {blkq blkr : H.MemBlock} (hH : HoldsBlk structs inj T a₀ blkq) {n : Nat}
    (hcs₀ : Val.cellsOf structs sizeFuel T a₀ = some cs₀)
    (hn : H.sizeOf structs sizeFuel T = some n) (hsz : blkr.size = n) (hbs : blkr.bytes.size = n)
    (haddr : blkr.addr = blkq.addr) : BlockRel inj blkq (writeBlk 0 cs₀ blkr) := by
  obtain ⟨n', a', cs', hn', hvt, hsz', hbs', hk, hA, hfit, hv, hcs', hcells⟩ := hH
  have hnn : n' = n := by rw [hn] at hn'; exact (Option.some.inj hn').symm
  subst hnn
  have hfit₀ : a₀.fitsIn structs T = true := by rw [← ValRel.fitsIn_eq structs hv T]; exact hfit
  obtain ⟨c₀, hc₀, hlen₀⟩ := Val.cellsOf_length structs sizeFuel T a₀ n' hvt hn' hfit₀
  rw [hcs₀] at hc₀
  obtain rfl := Option.some.inj hc₀
  obtain ⟨c₁, hc₁, hlen'⟩ := Val.cellsOf_length structs sizeFuel T a' n' hvt hn' hfit
  rw [hcs'] at hc₁
  obtain rfl := Option.some.inj hc₁
  have hF : List.Forall₂ (MByteRel inj) cs' cs₀ := by
    have := ValRel.cellsOf_rel structs sizeFuel T hv
    rw [hcs', hcs₀] at this
    cases this with
    | some h => exact h
  have hrel : ∀ i, i < cs'.length → MByteRel inj (cs'.getD i (.byte 0)) (cs₀.getD i (.byte 0)) :=
    fun i hi => MByteRel.getD hF hi
  refine ⟨by simp [writeBlk, hsz, hsz'], haddr.symm, ?_, fun i h' h => ?_⟩
  · show blkq.bytes.size = (cs₀.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blkr.bytes).size
    rw [H.foldl_set_size]
    omega
  · have hi : i < n' := by omega
    have e1 : blkq.bytes[i] = blkq.bytes.getD i (.byte 0) := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h']
    have e2 : (writeBlk 0 cs₀ blkr).bytes[i] = cs₀.getD i (.byte 0) := by
      have hh : (writeBlk 0 cs₀ blkr).bytes[i] = (writeBlk 0 cs₀ blkr).bytes.getD i (.byte 0) := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
      rw [hh]
      show (cs₀.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) blkr.bytes).getD i (.byte 0) = _
      rw [H.foldl_set_getD 0 (.byte 0) cs₀ 0 blkr.bytes i, if_pos ⟨by omega, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cs₀.length)]
    rw [e1, e2, hcells i hi]
    exact hrel i (by omega)

end inv

/-! ## The statements around the folds -/

section windows

variable {c : H.Ctx} {I : ExecutionEnv} {sigMap : List (String × SigPlan)} {f f' : HFunc} {cx : Cx} {a : Nat}
  {zs us : List Nat}

/-- A statement the pass keeps, before a store of a fold: the folds stay as they were. -/
theorem FoldsAt.keep {outBs : List Nat} {w w₁ : InjW}
    {b k : Nat} {env' env₁' env env₁ : HEnv} {st' st₁' st st₁ : H.State}
    (hnofold : ∀ G ∈ cx.hints.folds, ¬(b = cx.entry ∧ (k = G.ia ∨ k = G.is)))
    (hFA : FoldsAt c cx outBs w b k env' env st' st) (hle : InjW.le w w₁) (hpr : w₁.priv = w.priv)
    (hnL : w₁.nL = w.nL) (hnR : w₁.nR = w.nR)
    (hout : ∀ b', b' < st'.blocks.size → w.inj.map b' = none →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none)
    (hin : ∀ b, b < st.blocks.size → (∀ x', w.inj.map x' ≠ some b) →
      st₁.blocks[b]? = st.blocks[b]? ∧ ∀ x', w₁.inj.map x' ≠ some b)
    (hq : ∀ G ∈ cx.hints.folds, env₁'[G.q]? = env'[G.q]?)
    (hdn : ∀ G ∈ cx.hints.folds, env₁[G.p]? = env[G.p]? ∧ env₁[G.r]? = env[G.r]?)
    (hrr : ∀ R ∈ cx.hints.rfolds, env₁[R.r]? = env[R.r]?)
    (hrh : ∀ R ∈ cx.hints.rfolds, env₁'[R.h]? = env'[R.h]?) :
    FoldsAt c cx outBs w₁ b (k + 1) env₁' env₁ st₁' st₁ := by
  refine ⟨fun hbe => ?_, hFA.2.step hle (fun R hR hb => hb.pred)
    (fun R hR hb hp => RPre.frame hp hpr hnL (hrh R hR) hout) hrr hrh⟩
  obtain ⟨hQ, hB, hF⟩ := hFA.1 hbe
  refine ⟨fun G hG G' hG' bq h1 h2 => hQ G hG G' hG' bq (by rw [← hq G hG]; exact h1)
    (by rw [← hq G' hG']; exact h2), ?_, fun G hG => ?_⟩
  · intro G hG G' hG' hne hia hle1 hia' hle1' br br' h1 h2
    have hn1 : G.ia ≠ k := fun h => hnofold G hG ⟨hbe, Or.inl h.symm⟩
    have hn2 : G'.ia ≠ k := fun h => hnofold G' hG' ⟨hbe, Or.inl h.symm⟩
    exact hB G hG G' hG' hne (by omega) (by omega) (by omega) (by omega) br br'
      (by rw [← (hdn G hG).2]; exact h1) (by rw [← (hdn G' hG').2]; exact h2)
  · obtain ⟨hPre, hAl⟩ := hF G hG
    refine ⟨fun hk1 => ?_, fun hia hk1 => ?_⟩
    · obtain ⟨bq, blkq, a₀, hqv, hbq, hH, hp, hnL', hunm, hpriv, hnout, hpos⟩ := hPre (by omega)
      have hlt := (Array.getElem?_eq_some_iff.mp hbq).1
      obtain ⟨hbl, hum⟩ := hout bq hlt hunm
      exact ⟨bq, blkq, a₀, by rw [hq G hG]; exact hqv, by rw [hbl]; exact hbq, hH.mono hle.inj,
        by rw [(hdn G hG).1]; exact hp, by rw [hnL]; exact hnL', hum, by rw [hpr]; exact hpriv, hnout, hpos⟩
    · have hne : G.ia ≠ k := fun h => hnofold G hG ⟨hbe, Or.inl h.symm⟩
      obtain ⟨bq, blkq, a₀, hqv, hbq, hH, hp, hnL', hunm, hpriv, hnout, hpos⟩ := hPre (by omega)
      obtain ⟨bq', blkq', br, blkr, hq', hbq', hr, hbr, hshape, haddr, hnR', hunr⟩ :=
        hAl (by omega) (by omega)
      have hbb : bq' = bq := by
        have := Option.some.inj (hq'.symm.trans hqv)
        injection this
      subst hbb
      have hlt := (Array.getElem?_eq_some_iff.mp hbq).1
      have hlt' := (Array.getElem?_eq_some_iff.mp hbr).1
      obtain ⟨hbl, -⟩ := hout bq' hlt hunm
      obtain ⟨hbl', hunr'⟩ := hin br hlt' hunr
      exact ⟨bq', blkq', br, blkr, by rw [hq G hG]; exact hq', by rw [hbl]; exact hbq',
        by rw [(hdn G hG).2]; exact hr, by rw [hbl']; exact hbr, hshape, haddr, by rw [hnR]; exact hnR', hunr'⟩

/-- The window of an entry fold's allocation: the input allocates its root, the output does nothing. -/
theorem win_falloc (F : FnFacts c.structs sigMap f f' cx a zs us) {outBs : List Nat} {w : InjW} {b k : Nat}
    {blk : HBlock} {env' env : HEnv} {st' st : H.State} {G : Fold} {s : HStmt}
    (hb : f.block? b = some blk) (hsk : blk.body[k]? = some s) (hG : G ∈ cx.hints.folds) (hbe : b = cx.entry)
    (hk : k = G.ia) (hs : s = allocStmt G.r G.T) (hs₀ : StRelW w st' st)
    (hFA : FoldsAt c cx outBs w b k env' env st' st) :
    ∃ st₁ : H.State, HStep c I env st s (.ok [.ptr st.blocks.size 0] st₁) ∧
      H.bindVals c.structs env s.dsts [.ptr st.blocks.size 0] =
        some (env.insert G.r (.ptr st.blocks.size 0)) ∧
      StRelW w st' st₁ ∧
      FoldsAt c cx outBs w b (k + 1) env' (env.insert G.r (.ptr st.blocks.size 0)) st' st₁ := by
  obtain ⟨hQ, hB, hF⟩ := hFA.1 hbe
  have hlt := (F.folds G hG).lt
  obtain ⟨hpre, -⟩ := hF G hG
  obtain ⟨bq, blkq, a₀, hqv, hbq, hH, hp, hnL, hunm, hpriv, hnout, hpos⟩ := hpre (by omega)
  have hH' := hH
  obtain ⟨n, a', cs', hn, hvt, hsz, hbs, hkd, hA, hfit, hv, hcs', hcells⟩ := hH
  obtain ⟨hs₁, hnR, hrng⟩ := hs₀.allocObj_right n blkq.addr (List.replicate n 0)
  have hRA' : RAt c cx outBs w b (k + 1) env' (env.insert G.r (.ptr st.blocks.size 0)) st' :=
    hFA.2.step (InjW.le_refl w) (fun R hR hb => hb.pred) (fun R hR hb hp => hp)
      (fun R hR => by rw [insert_get, if_neg (F.foldr_ne_rfoldr hG hR)]) (fun R hR => rfl)
  have hdp : ∀ G' ∈ cx.hints.folds, (env.insert G.r (.ptr st.blocks.size 0))[G'.p]? = env[G'.p]? := by
    intro G' hG'
    obtain ⟨ty, hty⟩ := F.fold_param G' hG'
    rw [insert_get, if_neg]
    exact F.dst_ne_param hb hsk (d := (G.r, Ty.objRef G.T)) (by subst hs; simp [allocStmt]) hty
  have hdr : ∀ G' ∈ cx.hints.folds, G' ≠ G →
      (env.insert G.r (.ptr st.blocks.size 0))[G'.r]? = env[G'.r]? := by
    intro G' hG' hne
    rw [insert_get, if_neg]
    exact fun h => hne (List.inj_on_of_nodup_map F.foldR_nd hG' hG h.symm)
  refine ⟨st.allocObj n blkq.addr (List.replicate n 0), ?_, ?_, hs₁, ?_⟩
  · subst hs
    exact .objAlloc rfl hn hA (by simp)
  · subst hs
    have := bindVals_of_fitsEach (structs := c.structs) (env := env) (ds := [(G.r, Ty.objRef G.T)])
      (vs := [H.Val.ptr st.blocks.size 0]) rfl (by simp [H.Val.fitsEach, H.Val.fitsIn])
    simpa [allocStmt] using this
  · refine ⟨fun hbe' => ?_, hRA'⟩
    refine ⟨hQ, ?_, fun G' hG' => ?_⟩
    · intro G₁ hG₁ G₂ hG₂ hne hia₁ hle₁ hia₂ hle₂ br₁ br₂ h₁ h₂
      by_cases e₁ : G₁ = G
      · subst e₁
        have e₂ : G₂ ≠ G₁ := fun h => hne h.symm
        have hia₂' : G₂.ia ≠ G₁.ia := fun h => e₂ (List.inj_on_of_nodup_map F.foldIa_nd hG₂ hG₁ h)
        obtain ⟨-, hAl₂⟩ := hF G₂ hG₂
        obtain ⟨bq₂, blkq₂, br₂', blkr₂, -, -, hr₂, hbr₂, -⟩ := hAl₂ (by omega) (by omega)
        rw [hdr G₂ hG₂ e₂, hr₂] at h₂
        have h₂' := ptr_inj (Option.some.inj h₂)
        rw [insert_get, if_pos rfl] at h₁
        have h₁' := ptr_inj (Option.some.inj h₁)
        have := (Array.getElem?_eq_some_iff.mp hbr₂).1
        omega
      · by_cases e₂ : G₂ = G
        · subst e₂
          obtain ⟨-, hAl₁⟩ := hF G₁ hG₁
          have hia₁' : G₁.ia ≠ G₂.ia := fun h => e₁ (List.inj_on_of_nodup_map F.foldIa_nd hG₁ hG₂ h)
          obtain ⟨bq₁, blkq₁, br₁', blkr₁, -, -, hr₁, hbr₁, -⟩ := hAl₁ (by omega) (by omega)
          rw [hdr G₁ hG₁ e₁, hr₁] at h₁
          have h₁' := ptr_inj (Option.some.inj h₁)
          rw [insert_get, if_pos rfl] at h₂
          have h₂' := ptr_inj (Option.some.inj h₂)
          have := (Array.getElem?_eq_some_iff.mp hbr₁).1
          omega
        · have n₁ : G₁.ia ≠ G.ia := fun h => e₁ (List.inj_on_of_nodup_map F.foldIa_nd hG₁ hG h)
          have n₂ : G₂.ia ≠ G.ia := fun h => e₂ (List.inj_on_of_nodup_map F.foldIa_nd hG₂ hG h)
          exact hB G₁ hG₁ G₂ hG₂ hne (by omega) (by omega) (by omega) (by omega) br₁ br₂
            (by rw [← hdr G₁ hG₁ e₁]; exact h₁) (by rw [← hdr G₂ hG₂ e₂]; exact h₂)
    · obtain ⟨hPre', hAl'⟩ := hF G' hG'
      refine ⟨fun hk1 => ?_, fun hia hk1 => ?_⟩
      · obtain ⟨bq', blkq', a₀', hq', hbq', hH'', hp', hnL', hunm', hpriv', hnout', hpos'⟩ := hPre' (by omega)
        exact ⟨bq', blkq', a₀', hq', hbq', hH'', by rw [hdp G' hG']; exact hp', hnL', hunm', hpriv', hnout',
          hpos'⟩
      · by_cases hGG : G' = G
        · subst hGG
          refine ⟨bq, blkq, st.blocks.size, ⟨n, ((List.replicate n 0).map MByte.unw).toArray, blkq.addr, .obj⟩,
            hqv, hbq, by rw [insert_get, if_pos rfl], by rw [H.allocObj_get?, if_pos rfl],
            ⟨n, hn, rfl, by simp⟩, rfl, hnR, hrng⟩
        · have hia' : G'.ia ≠ G.ia := fun h => hGG (List.inj_on_of_nodup_map F.foldIa_nd hG' hG h)
          obtain ⟨bq', blkq', br', blkr', hq', hbq', hr', hbr', hshape, haddr, hnR', hunr'⟩ :=
            hAl' (by omega) (by omega)
          refine ⟨bq', blkq', br', blkr', hq', hbq', by rw [hdr G' hG' hGG]; exact hr', ?_, hshape, haddr, hnR',
            hunr'⟩
          rw [allocObj_get?_lt _ _ _ _ (Array.getElem?_eq_some_iff.mp hbr').1]
          exact hbr'

/-- The window of an entry fold's store: the input stores the argument in its root and the root is paired with the
    output's block of the parameter. -/
theorem win_fstore (F : FnFacts c.structs sigMap f f' cx a zs us) {pd outBs : List Nat} {outTys : List Ty}
    {w : InjW} {b k : Nat} {env' env : HEnv} {st' st : H.State} {G : Fold} {s : HStmt}
    (hG : G ∈ cx.hints.folds) (hbe : b = cx.entry) (hk : k = G.is) (hs : s = storeStmt c.structs G.r G.T (.var G.p))
    (hs₀ : StRelW w st' st) (hid : HidInv c.structs pd outBs outTys w st')
    (hFA : FoldsAt c cx outBs w b k env' env st' st) :
    ∃ (st₁ : H.State) (w₁ : InjW) (bq br : Nat), HStep c I env st s (.ok [] st₁) ∧ InjW.le w w₁ ∧
      w₁.priv = w.priv ∧ w₁.nL = w.nL ∧ w₁.nR = w.nR ∧ StRelW w₁ st' st₁ ∧
      HidInv c.structs pd outBs outTys w₁ st' ∧ env'[G.q]? = some (.ptr bq 0) ∧ env[G.r]? = some (.ptr br 0) ∧
      w₁.inj.map bq = some br ∧ FoldsAt c cx outBs w₁ b (k + 1) env' env st' st₁ := by
  obtain ⟨hQ, hB, hF⟩ := hFA.1 hbe
  have hlt := (F.folds G hG).lt
  obtain ⟨hPre, hAl⟩ := hF G hG
  obtain ⟨bq, blkq, a₀, hqv, hbq, hH, hp, hnL, hunm, hpriv, hnout, hpos⟩ := hPre (by omega)
  obtain ⟨bq', blkq', br, blkr, hq', hbq', hr, hbr, ⟨n, hn, hsz, hbs⟩, haddr, hnR, hrng⟩ :=
    hAl (by omega) (by omega)
  obtain rfl : bq = bq' := (ptr_inj (Option.some.inj (hq'.symm.trans hqv))).symm
  obtain rfl : blkq = blkq' := Option.some.inj (hbq.symm.trans hbq')
  subst hs
  have hH' := hH
  obtain ⟨n₀, a', cs', hn₀, hvt, hsz₀, hbs₀, hkd, hA, hfit, hv, hcs', hcells⟩ := hH
  have hnn : n₀ = n := by rw [hn] at hn₀; exact (Option.some.inj hn₀).symm
  subst hnn
  have hfit₀ : a₀.fitsIn c.structs G.T = true := by rw [← ValRel.fitsIn_eq c.structs hv G.T]; exact hfit
  have hlt2 : n₀ < 2 ^ 256 := by have := hA.2; omega
  obtain ⟨cs₀, hcs₀, -⟩ := Val.cellsOf_length c.structs sizeFuel G.T a₀ n₀ hvt hn₀ hfit₀
  have hstep : HStep c I env st (storeStmt c.structs G.r G.T (.var G.p)) (.ok [] (st.write (.at br 0) cs₀)) :=
    hstep_store_ok hr hp hn (Nat.pos_iff_ne_zero.mp (hpos n₀ hn)) hbr (by omega) hlt2 hvt hfit₀ hcs₀
  have hs₁ := hs₀.write_unmapped_right hrng 0 cs₀
  have hbr₁ : (st.write (.at br 0) cs₀).blocks[br]? = some (writeBlk 0 cs₀ blkr) := by
    rw [write_get?, hbr]
    simp
  have hrel : BlockRel w.inj blkq (writeBlk 0 cs₀ blkr) := blockRel_written hH' hcs₀ hn hsz hbs haddr
  obtain ⟨w₁, hle, hs₂, hpr, hnL₁, hnR₁, hmap, -, hother⟩ :=
    hs₁.pair_unmapped hbq hbr₁ hnL hnR hunm hrng hpriv hrel
  have hneq : ∀ G' ∈ cx.hints.folds, G' ≠ G → ∀ bq', env'[G'.q]? = some (.ptr bq' 0) → bq' ≠ bq := by
    intro G' hG' hne bq' h1 h2
    subst h2
    have hqq := hQ G' hG' G hG bq' h1 hqv
    have := List.inj_on_of_nodup_map F.imgNd (F.folds G' hG').ren (F.folds G hG).ren hqq
    exact hne (List.inj_on_of_nodup_map F.foldR_nd hG' hG (by simpa using congrArg Prod.fst this))
  refine ⟨_, w₁, bq, br, hstep, hle, hpr, hnL₁, hnR₁, hs₂, ?_, hqv, hr, hmap, ?_⟩
  · exact { fresh := hid.fresh, unm := fun b' hb' hp => ⟨by
              rw [hother b' (fun h => hnout (h ▸ hb'))]; exact (hid.unm b' hb' hp).1,
            by rw [hpr]; exact (hid.unm b' hb' hp).2⟩ }
  · refine ⟨fun hbe' => ?_, hFA.2.step hle (fun R hR hb => hb.pred) (fun R hR hb hp => ?_)
      (fun R hR => rfl) (fun R hR => rfl)⟩
    swap
    · obtain ⟨bh, blkh, hq, hbl, hF, hum, hp', hnL', hbo, hpos⟩ := hp
      exact ⟨bh, blkh, hq, hbl, hF, by rw [hother bh (fun e => hnout (e ▸ hbo))]; exact hum,
        by rw [hpr]; exact hp', by rw [hnL₁]; exact hnL', hbo, hpos⟩
    refine ⟨hQ, ?_, fun G' hG' => ?_⟩
    · intro G₁ hG₁ G₂ hG₂ hne hia₁ hle₁ hia₂ hle₂ br₁ br₂ h₁ h₂
      have e₁ : G₁ ≠ G := fun h => by subst h; omega
      have e₂ : G₂ ≠ G := fun h => by subst h; omega
      have n₁ : G.is ≠ G₁.ia := (F.foldIsIa G hG G₁ hG₁)
      have n₂ : G.is ≠ G₂.ia := (F.foldIsIa G hG G₂ hG₂)
      exact hB G₁ hG₁ G₂ hG₂ hne (by omega) (by omega) (by omega) (by omega) br₁ br₂ h₁ h₂
    · have hne : G' ≠ G → True := fun _ => trivial
      refine ⟨fun hk1 => ?_, fun hia hk1 => ?_⟩
      · have hG'G : G' ≠ G := fun h => by subst h; omega
        obtain ⟨hPre', -⟩ := hF G' hG'
        obtain ⟨bq', blkq', a₀', hq₁, hbq₁, hH₁, hp₁, hnL₁', hunm₁, hpriv₁, hnout₁, hpos₁⟩ := hPre' (by omega)
        exact ⟨bq', blkq', a₀', hq₁, hbq₁, hH₁.mono hle.inj, hp₁, by rw [hnL₁]; exact hnL₁',
          by rw [hother bq' (hneq G' hG' hG'G bq' hq₁)]; exact hunm₁, by rw [hpr]; exact hpriv₁, hnout₁, hpos₁⟩
      · have hG'G : G' ≠ G := fun h => by subst h; omega
        have hia' : G'.ia ≠ G.is := fun h => F.foldIsIa G hG G' hG' h.symm
        obtain ⟨hPre', hAl'⟩ := hF G' hG'
        obtain ⟨bq₁, blkq₁, a₀₁, hq₁, hbq₁, hH₁, hp₁, hnL₁', hunm₁, hpriv₁, hnout₁, hpos₁⟩ := hPre' (by omega)
        obtain ⟨bq', blkq', br', blkr', hq', hbq', hr', hbr', ⟨n', hn', hsz', hbs'⟩, haddr', hnR', hunr'⟩ :=
          hAl' (by omega) (by omega)
        have hbr'ne : br' ≠ br :=
          hB G' hG' G hG hG'G (by omega) (by omega) (by omega) (by omega) br' br hr' hr
        have hbq'ne : bq' ≠ bq := hneq G' hG' hG'G bq' hq'
        refine ⟨bq', blkq', br', blkr', hq', hbq', hr', ?_, ⟨n', hn', hsz', hbs'⟩, haddr', ?_, ?_⟩
        · rw [write_get?, hbr']
          simp [hbr'ne]
        · rw [hnR₁]; exact hnR'
        · intro x' hx'
          by_cases hxb : x' = bq
          · subst hxb
            rw [hmap] at hx'
            exact hbr'ne (Option.some.inj hx').symm
          · rw [hother x' hxb] at hx'
            exact hunr' x' hx'

end windows

end Fe.Sonatina.Stage3.Place.ObjByval
