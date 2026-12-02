import Fe.Sonatina.Stage3.Steps.MemLegSpec

/-!
# The simulation invariant of the memory legalization (`s3/memleg`)

`Inv c f m w b k e' e st' st`: the output's environment `e'` and state `st'` against the input's
`e` and `st` at the point before statement `k` of block `b` of the input `f`, in the world `w`
(`Cfg/InjW.lean`: the output's slots are unmapped and unfrozen blocks):

* `stw`, `env`, `pt`: the states are related, the output's environment read through the
  renaming is related to the input's (`EnvM`), and the input's operands are bound and typed
  (`DefinedH.PointInv`);
* `noAgg`: the output never binds an `agg.make` result;
* `slots`: each slot is bound to a block of the right size, unmapped and unfrozen, no two to one
  block;
* `virt`: every `agg.make` result in scope is bound, to an aggregate of its operands' values,
  which still are the operands' values (`DomFacts.no_clobber_*`);
* `cont`: for such a result with a slot, the slot holds the cells of values related to the fields.

`inv_next` carries an invariant over one statement of the input, given what the statement did
to the two environments and states.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-- What an aggregate `mstore` needs of `State.range`: a resolved access of `len > 0` bytes at
    a pointer does not reach `2 ^ 256`, so a `gep` that adds a field's offset to the pointer
    does not wrap.  H states a run reaches have it (`AddrOk`); `State.range` is to give it
    (`State.range_no_wrap`). -/
def NoWrap : Prop :=
  ∀ (st : H.State) (b o len : Nat) (r : H.Range), len ≠ 0 → st.range (.ptr b o) len = some r →
    o + len < 2 ^ 256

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

/-- An `agg.make` result `a` in scope: bound to an aggregate that is its operands' values now and
    fits its type; the operands were in scope where it is defined. -/
abbrev VirtAt (c : H.Ctx) (f : HFunc) (e : HEnv) (a : Nat) (T : Ty) (os : List Operand) : Prop :=
  ∃ vs ba ka, e[a]? = some (.agg vs) ∧ os.mapM (H.evalOp e) = some vs ∧
    (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a ∧
    ∀ o ∈ os, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x

/-- Its slot holds the cells of values related to its fields. -/
abbrev ContAt (w : InjW) (e' e : HEnv) (st' : H.State) (a sl : Nat) : Prop :=
  ∃ b' vs' vs, e'[sl]? = some (.ptr b' 0) ∧ e[a]? = some (.agg vs) ∧ ValsRel w.inj vs' vs ∧
    ∀ j (hj : j < vs'.length), st'.cellsAt b' (32 * j) 32 = vs'[j].cells

/-- The simulation invariant at the point before statement `k` of block `b`. -/
structure Inv (c : H.Ctx) (f : HFunc) (m : LegMap) (w : InjW) (b k : Nat) (e' e : HEnv)
    (st' st : H.State) : Prop where
  stw : StRelW w st' st
  env : EnvM f.ids (S11a.renId m.ren) w.inj e' e
  noAgg : NoAgg ((aggTable f).map (·.1)) e'
  pt : PointInv f c.structs b k e
  slots : SlotsOk c.structs m w st' e'
  virt : ∀ a T os, (aggTable f).lookup a = some (T, os) → DomAt f.skel f.dom b k a →
    VirtAt c f e a T os
  cont : ∀ a T os sl, (aggTable f).lookup a = some (T, os) → m.slotOf.lookup a = some sl →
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

/-! ## Carrying the invariant over a statement -/

/-- The input's statement `k` of block `b` has run: `e₁` binds its results (`hB`), the output has
    run its window (`env`, `slots`, `hsl`, `hcellsOld`), the worlds extend, and `hnewv`, `hnewc`
    give the facts of an `agg.make` the statement defines. -/
theorem inv_next {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps : List Nat} (G : Spec structs f f' m geps) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {w w₁ : InjW} {e' e e₁' e₁ : HEnv} {st' st st₁' st₁ : H.State}
    (hinv : Inv c f m w b k e' e st' st) (hle : InjW.le w w₁) (stw : StRelW w₁ st₁' st₁)
    (env : EnvM f.ids (S11a.renId m.ren) w₁.inj e₁' e₁)
    (noAgg : NoAgg ((aggTable f).map (·.1)) e₁') (pt : PointInv f c.structs b (k + 1) e₁)
    (slots : SlotsOk c.structs m w₁ st₁' e₁')
    (hB : ∀ x, x ∉ s.dsts.map (·.1) → e₁[x]? = e[x]?)
    (hsl : ∀ p ∈ m.slots, e₁'[p.1]? = e'[p.1]?)
    (hcellsOld : ∀ a₂ T₂ os₂ sl₂ b₂', (aggTable f).lookup a₂ = some (T₂, os₂) →
      m.slotOf.lookup a₂ = some sl₂ → DomAt f.skel f.dom b k a₂ →
      e'[sl₂]? = some (.ptr b₂' 0) → st₁'.blocks[b₂']? = st'.blocks[b₂']?)
    (hnewv : ∀ a T os, (aggTable f).lookup a = some (T, os) → DomAt f.skel f.dom b (k + 1) a →
      a ∈ s.dsts.map (·.1) → VirtAt c f e₁ a T os)
    (hnewc : ∀ a T os sl, (aggTable f).lookup a = some (T, os) → m.slotOf.lookup a = some sl →
      DomAt f.skel f.dom b (k + 1) a → a ∈ s.dsts.map (·.1) → ContAt w₁ e₁' e₁ st₁' a sl) :
    Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ := by
  have hU := uniqueDefs_of G.hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc G.hP hb hinv.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  -- an `agg.make` result in scope before the statement is not one of its results, and its
  -- operands are not either
  have hold : ∀ a T os, (aggTable f).lookup a = some (T, os) → DomAt f.skel f.dom b k a →
      a ∉ s.dsts.map (·.1) ∧ ∀ o ∈ os, ∀ x ∈ o.ids, x ∉ s.dsts.map (·.1) := by
    intro a T os hlk hdom
    obtain ⟨vs, ba, ka, -, -, -, hSa, hopsd⟩ := hinv.virt a T os hlk hdom
    refine ⟨fun haB => ?_, fun o ho x hx hxB => ?_⟩
    · exact Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs haB)).mp hdom)
    · have hxo : o = .var x := by
        cases o with
        | var y =>
          have hxy : x = y := by simpa [Operand.ids] using hx
          rw [hxy]
        | imm bb nn => simp [Operand.ids] at hx
      exact no_clobber_stmt hU hroot hre hSa (stmtAt_of_hblock hb hs hxB) hdom
        (hopsd o ho x hxo)
  refine ⟨stw, env, noAgg, pt, slots, ?_, ?_, hinv.reach⟩
  · intro a T os hlk hdom
    rcases domAt_succ hbs hss hdom with hd | hn
    · obtain ⟨haB, hoB⟩ := hold a T os hlk hd
      obtain ⟨vs, ba, ka, hea, hos, hfit, hSa, hopsd⟩ := hinv.virt a T os hlk hd
      refine ⟨vs, ba, ka, by rw [hB a haB]; exact hea, ?_, hfit, hSa, hopsd⟩
      rw [mapM_evalOp_agree (e := e) (fun o ho x hx => hB x (hoB o ho x hx))]
      exact hos
    · exact hnewv a T os hlk hdom hn
  · intro a T os sl hlk hso hdom
    rcases domAt_succ hbs hss hdom with hd | hn
    · obtain ⟨haB, -⟩ := hold a T os hlk hd
      obtain ⟨b', vs', vs, hsl', hea, hr, hcells⟩ := hinv.cont a T os sl hlk hso hd
      obtain ⟨T', os', hlk', hsT⟩ := G.slotOf_slots (a, sl) (Steps.mem_of_lookup hso)
      have hmem : (sl, T') ∈ m.slots := Steps.mem_of_lookup hsT
      refine ⟨b', vs', vs, ?_, by rw [hB a haB]; exact hea, hr.mono hle.inj, ?_⟩
      · rw [hsl (sl, T') hmem]; exact hsl'
      · intro j hj
        rw [H.cellsAt_congr (hcellsOld a T os sl b' hlk hso hd hsl')]
        exact hcells j hj
    · exact hnewc a T os sl hlk hso hdom hn

end Fe.Sonatina.Stage3.Place.MemLeg
