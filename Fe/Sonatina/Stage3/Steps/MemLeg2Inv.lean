import Fe.Sonatina.Stage3.Steps.MemLeg2Spec

/-!
# The simulation invariant of the memory legalization (`s3/memleg2a`)

`Inv c f m w b k e' e st' st`: the output's environment `e'` and state `st'` against the input's
`e` and `st` at the point before statement `k` of block `b` of the input `f`, in the world `w`
(`Cfg/InjW.lean`: the output's slots are unmapped and unfrozen blocks):

* `stw`, `env`, `pt`: the states are related, the output's environment read through the
  renaming is related to the input's (`EnvM`), and the input's operands are bound and typed
  (`DefinedH.PointInv`);
* `noAgg`: the output never binds the result of an `agg.make` or aggregate `extract_value`;
* `slots`: each slot is bound to a block of the right size, unmapped and unfrozen, no two to one
  block;
* `virt`: every such aggregate in scope is bound to an aggregate: an `agg.make`'s is its
  operands' values, which still are the operands' values (`DomFacts.no_clobber_*`), an
  `extract_value`'s fits its type;
* `cont`: for such an aggregate with a slot, the slot holds the cells of the runtime leaves of
  values related to the leaves of the aggregate (`Val.leaves`), one word each.

`inv_next` carries an invariant over one statement of the input, given what the statement did
to the two environments and states.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg2

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-- None of the ids is bound. -/
abbrev NoAgg (ids : List Nat) (e : HEnv) : Prop := ∀ a ∈ ids, e[a]? = none

theorem NoAgg.bind {ids : List Nat} {e e₁ : HEnv} (h : NoAgg ids e)
    {structs : List (String × List Ty)} {ds : List (Nat × Ty)} {vs : List H.Val}
    (hb : H.bindVals structs e ds vs = some e₁) (hd : ∀ d ∈ ds, d.1 ∉ ids) : NoAgg ids e₁ := by
  intro a ha
  rw [(bindVals_get hb).1 a (fun hm => by
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hm
    exact hd d hd' ha)]
  exact h a ha

theorem NoAgg.insert {ids : List Nat} {e : HEnv} (h : NoAgg ids e) {x : Nat} {v : H.Val}
    (hx : x ∉ ids) : NoAgg ids (e.insert x v) := by
  intro a ha
  rw [insert_get, ite_eq_right (fun hh => hx (by rw [hh]; exact ha))]
  exact h a ha

/-- The slots of `ss` are bound in the output's environment to blocks it has. -/
abbrev SlotsOkFor (structs : List (String × List Ty)) (ss : List (Nat × Ty)) (w : InjW)
    (st' : H.State) (e' : HEnv) : Prop :=
  ∀ p ∈ ss, ∃ b' blk n, e'[p.1]? = some (.ptr b' 0) ∧ st'.blocks[b']? = some blk ∧
    H.sizeOf structs sizeFuel p.2 = some n ∧ blk.size = n ∧ blk.bytes.size = n ∧
    n < 2 ^ 256 ∧ w.inj.map b' = none ∧ w.priv b' = none ∧
    ∀ q ∈ ss, e'[q.1]? = some (.ptr b' 0) → q.1 = p.1

abbrev SlotsOk (structs : List (String × List Ty)) (m : LegMap) (w : InjW) (st' : H.State)
    (e' : HEnv) : Prop := SlotsOkFor structs m.slots w st' e'

/-- The operands an aggregate's definition uses. -/
def AggDef.ops : AggDef → List Operand
  | .make _ args => args.filterMap AggArg.operand?
  | .ext .. => []

/-- An aggregate `a` in scope: bound to an aggregate that fits its type.  An `agg.make`'s is its
    operands' values now (an aggregate operand is another such result, `zero.T` is the zero value),
    and the operands were in scope where it is defined. -/
def VirtAt (c : H.Ctx) (f : HFunc) (e : HEnv) (a : Nat) : AggDef → Prop
  | .make T args => ∃ vs ba ka, e[a]? = some (.agg vs) ∧ args.mapM (H.evalAggArg c e) = some vs ∧
      (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a ∧
      ∀ o ∈ args.filterMap AggArg.operand?, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x
  | .ext T _ _ => ∃ vs ba ka, e[a]? = some (.agg vs) ∧
      (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a

/-- Its slot holds the cells of the leaves of values related to its leaves. -/
abbrev ContAt (w : InjW) (e' e : HEnv) (st' : H.State) (a sl : Nat) : Prop :=
  ∃ b' us' v, e'[sl]? = some (.ptr b' 0) ∧ e[a]? = some v ∧ ValsRel w.inj us' v.leaves ∧
    ∀ k (hk : k < us'.length), st'.cellsAt b' (32 * k) 32 = us'[k].cells

/-- The simulation invariant at the point before statement `k` of block `b`. -/
structure Inv (c : H.Ctx) (f : HFunc) (m : LegMap) (w : InjW) (b k : Nat) (e' e : HEnv)
    (st' st : H.State) : Prop where
  stw : StRelW w st' st
  env : EnvM f.ids (S11a.renId m.ren) w.inj e' e
  noAgg : NoAgg ((aggDefs f).map (·.1)) e'
  pt : PointInv f c.structs b k e
  slots : SlotsOk c.structs m w st' e'
  virt : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b k a → VirtAt c f e a d
  cont : ∀ a d sl, (aggDefs f).lookup a = some d → m.slotOf.lookup a = some sl →
    DomAt f.skel f.dom b k a → ContAt w e' e st' a sl
  reach : (f.dom.reach.find? b).isSome = true

/-! ## Facts about the function -/

theorem uniqueDefs_of {f : HFunc} (hP : hPre f = true) : UniqueDefs f.skel :=
  UniqueDefs.of_ssa (hPre_ssa hP)

theorem stmtAt_of_hblock {f : HFunc} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {x : Nat}
    (hx : x ∈ s.dsts.map (·.1)) : StmtAt f.skel b k x :=
  ⟨blk.skel, ⟨s.dsts, s.inst.skel⟩, by rw [skel_block?, hb]; rfl, by simp [H.HBlock.skel, hs], hx⟩

theorem root_anc {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∃ e, f.dom.idom.find? e = none ∧ f.dom.Anc e b := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨e, he⟩ : ∃ e, f.skel.blocks.head? = some e := by
    cases hh : f.skel.blocks with
    | nil => rw [hh] at hmem; simp at hmem
    | cons e es => exact ⟨e, rfl⟩
  obtain ⟨_, hroot⟩ := Steps.DomTree.valid_entry (hPre_valid hP) he
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  refine ⟨e.id, hroot, ?_⟩
  have := Steps.DomTree.valid_root (hPre_valid hP) he hmem hr'
  simpa [H.HBlock.skel, hid] using this

theorem mapM_evalOp_agree {e e₁ : HEnv} :
    ∀ {os : List Operand}, (∀ o ∈ os, ∀ x ∈ o.ids, e₁[x]? = e[x]?) →
      os.mapM (H.evalOp e₁) = os.mapM (H.evalOp e)
  | [], _ => rfl
  | o :: os, h => by
    have ho : H.evalOp e₁ o = H.evalOp e o := by
      cases o with
      | var x => exact h _ (List.mem_cons_self ..) x (by simp [Operand.ids])
      | imm b n => rfl
    rw [List.mapM_cons, List.mapM_cons, ho,
      mapM_evalOp_agree (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem mapM_evalAggArg_agree {c : H.Ctx} {e e₁ : HEnv} :
    ∀ {args : List AggArg}, (∀ o ∈ args.filterMap AggArg.operand?, ∀ x ∈ o.ids, e₁[x]? = e[x]?) →
      args.mapM (H.evalAggArg c e₁) = args.mapM (H.evalAggArg c e)
  | [], _ => rfl
  | .op o :: args, h => by
    have ho : H.evalAggArg c e₁ (.op o) = H.evalAggArg c e (.op o) := by
      cases o with
      | var x => exact h (.var x) (by simp [AggArg.operand?]) x (by simp [Operand.ids])
      | imm b n => rfl
    rw [List.mapM_cons, List.mapM_cons, ho, mapM_evalAggArg_agree (c := c) (e := e) (e₁ := e₁)
      (fun p hp => h p (by simp [AggArg.operand?, hp]))]
  | .zero T :: args, h => by
    rw [List.mapM_cons, List.mapM_cons]
    have : H.evalAggArg c e₁ (.zero T) = H.evalAggArg c e (.zero T) := rfl
    rw [this, mapM_evalAggArg_agree (c := c) (e := e) (e₁ := e₁)
      (fun p hp => h p (by simpa [AggArg.operand?] using hp))]

theorem find?_of_nodup_mem {α : Type} (g : α → Nat) :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {x : α}, x ∈ l → l.find? (fun y => g y == g x) = some x
  | [], _, _, hx => by simp at hx
  | y :: l, hnd, x, hx => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : g y ≠ g x := fun h => hy (List.mem_map.mpr ⟨x, hx, h.symm⟩)
      have : (g y == g x) = false := by simpa using hne
      rw [this]
      exact find?_of_nodup_mem g hl hx

theorem aggDefs_stmtAt {f : HFunc} (hP : hPre f = true) {a : Nat} {d : AggDef}
    (h : (aggDefs f).lookup a = some d) : ∃ ba ka, StmtAt f.skel ba ka a := by
  obtain ⟨blk, hblk, k, s, hk, hd⟩ := aggDefs_mem (Steps.mem_of_lookup h)
  have hsk : (∃ T args, d = .make T args ∧ s = ⟨[(a, T)], .aggMake T args⟩) ∨
      ∃ τ src j, d = .ext τ src j ∧ s = ⟨[(a, τ)], .extractConst (.var src) j⟩ ∧
        Ty.value τ = false := hd
  have hdsts : a ∈ s.dsts.map (·.1) := by
    rcases hsk with ⟨T, args, -, rfl⟩ | ⟨τ, src, j, -, rfl, -⟩ <;> simp
  refine ⟨blk.id, k, blk.skel, ⟨s.dsts, s.inst.skel⟩, ?_, ?_, by simpa using hdsts⟩
  · exact find?_of_nodup_mem (fun b : Block => b.id) (hPre_ids hP)
      (x := blk.skel) (List.mem_map_of_mem hblk)
  · simp [H.HBlock.skel, hk]

/-- What is in scope where an aggregate is defined is in scope wherever the aggregate is. -/
theorem domAt_trans {f : HFunc} (hP : hPre f = true) {b k ba ka by' ky a y : Nat}
    (hreach : (f.dom.reach.find? b).isSome = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hSa : StmtAt f.skel ba ka a) (hSy : StmtAt f.skel by' ky y)
    (hy : DomAt f.skel f.dom ba ka y) (ha : DomAt f.skel f.dom b k a) : DomAt f.skel f.dom b k y := by
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hreach
  exact (domAt_stmt hU hSy).mpr (Before.trans hroot hre ((domAt_stmt hU hSy).mp hy)
    ((domAt_stmt hU hSa).mp ha))

/-! ## Carrying the invariant over a statement -/

/-- The input's statement `k` of block `b` has run: `e₁` binds its results (`hB`), the output has
    run its window (`env`, `slots`, `hsl`, `hcellsOld`), the worlds extend, and `hnewv`, `hnewc`
    give the facts of an aggregate the statement defines. -/
theorem inv_next {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {w w₁ : InjW} {e' e e₁' e₁ : HEnv} {st' st st₁' st₁ : H.State}
    (hinv : Inv c f m w b k e' e st' st) (hle : InjW.le w w₁) (stw : StRelW w₁ st₁' st₁)
    (env : EnvM f.ids (S11a.renId m.ren) w₁.inj e₁' e₁)
    (noAgg : NoAgg ((aggDefs f).map (·.1)) e₁') (pt : PointInv f c.structs b (k + 1) e₁)
    (slots : SlotsOk c.structs m w₁ st₁' e₁')
    (hB : ∀ x, x ∉ s.dsts.map (·.1) → e₁[x]? = e[x]?)
    (hsl : ∀ p ∈ m.slots, e₁'[p.1]? = e'[p.1]?)
    (hcellsOld : ∀ a₂ d₂ sl₂ b₂', (aggDefs f).lookup a₂ = some d₂ →
      m.slotOf.lookup a₂ = some sl₂ → DomAt f.skel f.dom b k a₂ →
      e'[sl₂]? = some (.ptr b₂' 0) → st₁'.blocks[b₂']? = st'.blocks[b₂']?)
    (hnewv : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b (k + 1) a →
      a ∈ s.dsts.map (·.1) → VirtAt c f e₁ a d)
    (hnewc : ∀ a d sl, (aggDefs f).lookup a = some d → m.slotOf.lookup a = some sl →
      DomAt f.skel f.dom b (k + 1) a → a ∈ s.dsts.map (·.1) → ContAt w₁ e₁' e₁ st₁' a sl) :
    Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ := by
  have hU := uniqueDefs_of G.hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc G.hP hb hinv.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  -- an aggregate in scope before the statement is not one of its results, and its operands are
  -- not either
  have hold : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b k a →
      a ∉ s.dsts.map (·.1) ∧ ∀ o ∈ d.ops, ∀ x ∈ o.ids, x ∉ s.dsts.map (·.1) := by
    intro a d hlk hdom
    refine ⟨fun haB => Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs haB)).mp hdom), ?_⟩
    cases d with
    | ext T src j => intro o ho; simp [AggDef.ops] at ho
    | make T args =>
      obtain ⟨vs, ba, ka, -, -, -, hSa, hopsd⟩ := hinv.virt a (.make T args) hlk hdom
      intro o ho x hx hxB
      have hxo : o = .var x := by
        cases o with
        | var y =>
          have hxy : x = y := by simpa [Operand.ids] using hx
          rw [hxy]
        | imm bb nn => simp [Operand.ids] at hx
      exact no_clobber_stmt hU hroot hre hSa (stmtAt_of_hblock hb hs hxB) hdom
        (hopsd o ho x hxo)
  refine ⟨stw, env, noAgg, pt, slots, ?_, ?_, hinv.reach⟩
  · intro a d hlk hdom
    rcases domAt_succ hbs hss hdom with hd | hn
    · obtain ⟨haB, hoB⟩ := hold a d hlk hd
      have hv := hinv.virt a d hlk hd
      cases d with
      | make T args =>
        obtain ⟨vs, ba, ka, hea, hos, hfit, hSa, hopsd⟩ := hv
        refine ⟨vs, ba, ka, by rw [hB a haB]; exact hea, ?_, hfit, hSa, hopsd⟩
        rw [mapM_evalAggArg_agree (e := e) (fun o ho x hx => hB x (hoB o ho x hx))]
        exact hos
      | ext T src j =>
        obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hv
        exact ⟨vs, ba, ka, by rw [hB a haB]; exact hea, hfit, hSa⟩
    · exact hnewv a d hlk hdom hn
  · intro a d sl hlk hso hdom
    rcases domAt_succ hbs hss hdom with hd | hn
    · obtain ⟨haB, -⟩ := hold a d hlk hd
      obtain ⟨b', us', v, hsl', hea, hr, hcells⟩ := hinv.cont a d sl hlk hso hd
      obtain ⟨d', hlk', hsT⟩ := G.slotOf_slots (a, sl) (Steps.mem_of_lookup hso)
      have hmem : (sl, d'.ty) ∈ m.slots := Steps.mem_of_lookup hsT
      refine ⟨b', us', v, ?_, by rw [hB a haB]; exact hea, hr.mono hle.inj, ?_⟩
      · rw [hsl (sl, d'.ty) hmem]; exact hsl'
      · intro j hj
        rw [H.cellsAt_congr (hcellsOld a d sl b' hlk hso hd hsl')]
        exact hcells j hj
    · exact hnewc a d sl hlk hso hdom hn

end Fe.Sonatina.Stage3.Place.MemLeg2
